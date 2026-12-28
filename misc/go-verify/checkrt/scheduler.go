package checkrt

import (
	"fmt"
	"runtime"
	"slices"
	"sync"
	"sync/atomic"
	"unsafe"
)

var activeSchedulerPtr atomic.Pointer[Scheduler]

// ActiveScheduler returns the currently executing Scheduler, if any.
func ActiveScheduler() *Scheduler {
	return activeSchedulerPtr.Load()
}

// abortRunSentinel is panicked inside blocked/running goroutines when a
// schedule is aborted (e.g., on deadlock, race, panic, or assertion failure)
// so that all goroutines unwind cleanly and exit before the next schedule.
type abortRunSentinel struct{}

// ChanInfo mirrors runtime.VerifyCheckChanInfo without requiring the verifycheck
// build tag in core scheduler code.
type ChanInfo struct {
	Ptr    uintptr
	Cap    int
	QCount int
	Closed bool
	IsSend bool
}

type gState int

const (
	stateRunnable gState = iota
	stateBlocked
	stateRendezvous
	stateDone
)

type chanWaiter struct {
	gid     uint64
	chPtr   uintptr
	isSend  bool
	caseIdx int // -1 for direct send/recv, >=0 for select arm
}

type lastBufferedOp struct {
	valid  bool
	chPtr  uintptr
	isSend bool
}

type schedG struct {
	gid          uint64
	state        gState
	lastSite     uint32
	vc           VClock
	wakeCh       chan struct{}
	waiters      []*chanWaiter
	selectedCase int
	inRendezvous bool
	bufOp        lastBufferedOp
}

type mutexState struct {
	id       uint64
	locked   bool
	owner    uint64
	waiters  []uint64
	unlockVC VClock
}

type rwMutexState struct {
	id             uint64
	readers        int
	writer         bool
	writerOwner    uint64
	readWaiters    []uint64
	writeWaiters   []uint64
	unlockVC       VClock
	readerUnlockVC VClock
}

type condWaiter struct {
	gid      uint64
	signaled bool
}

type condState struct {
	id       uint64
	waiters  []*condWaiter
	signalVC VClock
}

type wgState struct {
	id      uint64
	counter int
	waiters []uint64
	doneVC  VClock
}

type onceState struct {
	id      uint64
	done    bool
	running bool
	waiters []uint64
	doneVC  VClock
}

type chanState struct {
	id          uint64
	ptr         uintptr
	cap         int
	closed      bool
	sendCount   int
	closeVC     VClock
	bufSendVCs  []VClock
	bufRecvVCs  []VClock
	sendWaiters []*chanWaiter
	recvWaiters []*chanWaiter
}

// RunFailure describes the first failure encountered during a single scheduled execution.
type RunFailure struct {
	Kind    string
	Message string
	GID     uint64
}

// Scheduler implements a deterministic single-token turn-based concurrency
// scheduler with virtualized sync primitives, atomic 2-party unbuffered channel
// & select-vs-select rendezvous, vector-clock race detection, and clean
// Abort()-and-drain goroutine teardown.
type Scheduler struct {
	mu       sync.Mutex
	cfg      ExploreConfig
	explorer *Explorer
	races    *RaceDetector

	nextGID          uint64
	nextSyncID       uint64
	currentGID       uint64
	currentGIDAtomic atomic.Uint64
	steps            int

	goroutines map[uint64]*schedG
	mutexes    map[uintptr]*mutexState
	rwMutexes  map[uintptr]*rwMutexState
	conds      map[uintptr]*condState
	wgs        map[uintptr]*wgState
	onces      map[uintptr]*onceState
	chans      map[uintptr]*chanState
	atomicVCs  map[uintptr]VClock

	rendezvousPending int

	aborted bool
	abortCh chan struct{}
	failure *RunFailure

	trace       []TraceEvent
	allocCount  int64
	memAccesses []memAccessRec
	siteTrace   []uint32
	liveWG      sync.WaitGroup
}

type memAccessRec struct {
	write  bool
	objID  uint64
	offset uintptr
	size   uintptr
}

// NewScheduler creates a new Scheduler for a single execution using exp and rd.
func NewScheduler(cfg ExploreConfig, exp *Explorer, rd *RaceDetector) *Scheduler {
	cfg = cfg.normalized()
	if rd == nil {
		rd = NewRaceDetector()
	}
	return &Scheduler{
		cfg:        cfg,
		explorer:   exp,
		races:      rd,
		nextGID:    1,
		nextSyncID: 1,
		goroutines: make(map[uint64]*schedG),
		mutexes:    make(map[uintptr]*mutexState),
		rwMutexes:  make(map[uintptr]*rwMutexState),
		conds:      make(map[uintptr]*condState),
		wgs:        make(map[uintptr]*wgState),
		onces:      make(map[uintptr]*onceState),
		chans:      make(map[uintptr]*chanState),
		atomicVCs:  make(map[uintptr]VClock),
		abortCh:    make(chan struct{}),
	}
}

// Run executes fn under deterministic single-token scheduling and drains all
// spawned goroutines before returning.
func (s *Scheduler) Run(fn func()) *RunFailure {
	s.races.Reset()

	rootGID := s.nextGID
	s.nextGID++
	rootVC := NewVClock()
	rootVC.Tick(rootGID)
	rootG := &schedG{
		gid:    rootGID,
		state:  stateRunnable,
		vc:     rootVC,
		wakeCh: make(chan struct{}, 1),
	}
	s.goroutines[rootGID] = rootG
	s.currentGID = rootGID
	s.currentGIDAtomic.Store(rootGID)

	activeSchedulerPtr.Store(s)
	defer activeSchedulerPtr.Store(nil)
	installSchedulerHooks(s)
	defer uninstallSchedulerHooks()

	s.liveWG.Add(1)
	go func() {
		defer func() {
			if r := recover(); r != nil {
				if _, isAbort := r.(abortRunSentinel); !isAbort {
					s.recordFailure("panic", fmt.Sprintf("panic in G%d: %v", rootGID, r), rootGID)
				}
			}
			untrackCurrentGoroutine()
			s.onGoroutineExit(rootGID)
			s.liveWG.Done()
		}()
		trackCurrentGoroutine(rootGID)
		fn()
	}()

	s.liveWG.Wait()

	s.mu.Lock()
	defer s.mu.Unlock()
	return s.failure
}

// Abort signals all goroutines in the current run to unwind via abortRunSentinel.
func (s *Scheduler) Abort() {
	s.mu.Lock()
	s.abortLocked()
	s.mu.Unlock()
}

func (s *Scheduler) abortLocked() {
	if s.aborted {
		return
	}
	s.aborted = true
	close(s.abortCh)
}

func (s *Scheduler) recordFailure(kind, msg string, gid uint64) {
	s.mu.Lock()
	s.recordFailureLocked(kind, msg, gid)
	s.mu.Unlock()
}

func (s *Scheduler) recordFailureLocked(kind, msg string, gid uint64) {
	if s.failure == nil {
		s.failure = &RunFailure{
			Kind:    kind,
			Message: msg,
			GID:     gid,
		}
		s.appendTraceLocked(TraceEvent{
			Step:   s.steps,
			GID:    gid,
			Kind:   kind,
			Detail: msg,
		})
	}
	s.abortLocked()
}

// FailWithKind records a failure with the given counterexample kind and aborts
// the current schedule cleanly.
func (s *Scheduler) FailWithKind(kind, msg string) {
	if enterHook() {
		defer exitHook()
	}
	gid, _ := currentTrackedGID()
	s.recordFailure(kind, msg, gid)
	panic(abortRunSentinel{})
}

// FailAssertion records an assertion failure from verify.Run.Assert(false) and
// aborts the current schedule cleanly.
func (s *Scheduler) FailAssertion(msg string) {
	s.FailWithKind("assertion_failed", msg)
}

// Trace returns a copy of the recorded trace events.
func (s *Scheduler) Trace() []TraceEvent {
	s.mu.Lock()
	defer s.mu.Unlock()
	out := make([]TraceEvent, len(s.trace))
	copy(out, s.trace)
	return out
}

// SiteTrace returns a copy of the recorded control-flow site sequence.
func (s *Scheduler) SiteTrace() []uint32 {
	s.mu.Lock()
	defer s.mu.Unlock()
	out := make([]uint32, len(s.siteTrace))
	copy(out, s.siteTrace)
	return out
}

// Steps returns the number of scheduling steps executed.
func (s *Scheduler) Steps() int {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.steps
}

// DirtyGlobals reports whether any static package global write occurred.
func (s *Scheduler) DirtyGlobals() bool {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.races.DirtyGlobals()
}

// RunnableGIDs returns a sorted slice of currently runnable goroutine IDs.
func (s *Scheduler) RunnableGIDs() []uint64 {
	s.mu.Lock()
	defer s.mu.Unlock()
	ready := s.readyGIDsLocked()
	slices.Sort(ready)
	return ready
}

// SnapshotStateHash returns a deterministic FNV-1a 64-bit hash of the current
// goroutine states and last executed sites for liveness state fingerprinting.
func (s *Scheduler) SnapshotStateHash() uint64 {
	s.mu.Lock()
	defer s.mu.Unlock()
	gids := make([]uint64, 0, len(s.goroutines))
	for gid := range s.goroutines {
		gids = append(gids, gid)
	}
	slices.Sort(gids)
	const (
		offset64 = 14695981039346656037
		prime64  = 1099511628211
	)
	h := uint64(offset64)
	mix := func(v uint64) {
		h ^= v
		h *= prime64
	}
	for _, gid := range gids {
		g := s.goroutines[gid]
		mix(gid)
		mix(uint64(g.state))
		mix(uint64(g.lastSite))
	}
	return h
}

// ParkCurrent cooperatively blocks the currently running tracked goroutine on
// waiters under single-token scheduling and yields to another runnable
// goroutine. Used by internal virtualized transports (e.g., VirtualNetwork)
// whose package is excluded from -verifycheck compiler instrumentation.
func (s *Scheduler) ParkCurrent(waiters *[]uint64) {
	if enterHook() {
		defer exitHook()
	}
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	g, ok := s.currentG()
	if !ok {
		s.mu.Unlock()
		return
	}
	*waiters = append(*waiters, g.gid)
	g.state = stateBlocked
	s.scheduleNextLocked(g.gid, 0)
	aborted := s.aborted
	s.mu.Unlock()
	if aborted {
		panic(abortRunSentinel{})
	}
	s.waitForTurn(g)
}

// WakeWaiters marks all tracked goroutines parked in waiters as runnable and
// propagates a happens-before vector-clock edge from the caller.
func (s *Scheduler) WakeWaiters(waiters *[]uint64) {
	if enterHook() {
		defer exitHook()
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.aborted {
		return
	}
	var curVC VClock
	if cur, ok := s.currentG(); ok {
		curVC = cur.vc.Clone()
		cur.vc.Tick(cur.gid)
	}
	for _, gid := range *waiters {
		if wg, ok := s.goroutines[gid]; ok {
			if curVC != nil {
				wg.vc.Join(curVC)
			}
			if wg.state == stateBlocked {
				wg.state = stateRunnable
			}
		}
	}
	*waiters = (*waiters)[:0]
}

func (s *Scheduler) appendTraceLocked(ev TraceEvent) {
	const maxTraceEvents = 2048
	if len(s.trace) < maxTraceEvents {
		s.trace = append(s.trace, ev)
	}
}

func (s *Scheduler) currentG() (*schedG, bool) {
	gid, ok := currentTrackedGID()
	if !ok {
		return nil, false
	}
	g, ok := s.goroutines[gid]
	return g, ok
}

func (s *Scheduler) wakeGoroutineLocked(g *schedG) {
	select {
	case g.wakeCh <- struct{}{}:
	default:
	}
}

func (s *Scheduler) readyGIDsLocked() []uint64 {
	var ready []uint64
	for gid, g := range s.goroutines {
		if g.state == stateRunnable {
			ready = append(ready, gid)
		}
	}
	return ready
}

func (s *Scheduler) hasBlockedGoroutinesLocked() bool {
	for _, g := range s.goroutines {
		if g.state == stateBlocked {
			return true
		}
	}
	return false
}

// scheduleNextLocked picks the next runnable goroutine and wakes it (if it is
// not selfGID). If no goroutine is runnable while at least one is blocked, it
// immediately detects deadlock and aborts the run.
// Returns true if selfGID was chosen to continue immediately without waiting.
func (s *Scheduler) scheduleNextLocked(selfGID uint64, site uint32) bool {
	if s.aborted {
		return false
	}
	if s.rendezvousPending > 0 {
		return false
	}

	ready := s.readyGIDsLocked()
	if len(ready) == 0 {
		if s.hasBlockedGoroutinesLocked() {
			s.recordFailureLocked("deadlock", "all tracked goroutines are blocked (deadlock)", selfGID)
		}
		return false
	}

	var nextGID uint64
	if len(ready) == 1 {
		nextGID = ready[0]
		s.explorer.RecordForcedStep(nextGID)
	} else {
		nextGID = s.explorer.ChooseGoroutineAtSite(ready, site)
	}
	s.currentGID = nextGID
	s.currentGIDAtomic.Store(nextGID)
	if nextGID == selfGID {
		return true
	}
	if nextG, ok := s.goroutines[nextGID]; ok {
		s.wakeGoroutineLocked(nextG)
	}
	return false
}

// waitForTurn waits until g holds the scheduler token, enters a rendezvous,
// or the run is aborted, looping so spurious wakeups cannot break single-token
// execution.
func (s *Scheduler) waitForTurn(g *schedG) {
	for {
		select {
		case <-g.wakeCh:
		case <-s.abortCh:
		}
		s.mu.Lock()
		if s.aborted {
			s.mu.Unlock()
			panic(abortRunSentinel{})
		}
		if s.currentGID == g.gid || g.inRendezvous {
			select {
			case <-g.wakeCh:
			default:
			}
			s.mu.Unlock()
			return
		}
		s.mu.Unlock()
	}
}

func (s *Scheduler) waitForFirstTurn(gid uint64) bool {
	if enterHook() {
		defer exitHook()
	}

	for {
		s.mu.Lock()
		g, ok := s.goroutines[gid]
		if !ok || s.aborted {
			s.mu.Unlock()
			return false
		}
		if s.currentGID == gid || g.inRendezvous {
			select {
			case <-g.wakeCh:
			default:
			}
			s.mu.Unlock()
			return true
		}
		s.mu.Unlock()

		select {
		case <-g.wakeCh:
		case <-s.abortCh:
		}
	}
}

func (s *Scheduler) onGoroutineExit(gid uint64) {
	enterHook()
	defer exitHook()

	s.mu.Lock()
	if g, ok := s.goroutines[gid]; ok {
		g.state = stateDone
		s.removeWaitersLocked(g)
		s.appendTraceLocked(TraceEvent{Step: s.steps, GID: gid, Kind: "exit"})
	}
	// If this goroutine held the token, hand off to the next runnable goroutine.
	if s.currentGID == gid && !s.aborted {
		s.scheduleNextLocked(0, 0)
	}
	s.mu.Unlock()
}

// yieldAtPoint yields execution at a scheduling point when multiple goroutines
// are runnable and enforces the step limit.
func (s *Scheduler) yieldAtPoint(site uint32) {
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	g, ok := s.currentG()
	if !ok {
		s.mu.Unlock()
		return
	}
	s.steps++
	if s.steps > s.cfg.MaxSteps {
		s.recordFailureLocked("step_limit", fmt.Sprintf("exceeded max steps (%d)", s.cfg.MaxSteps), g.gid)
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	if s.scheduleNextLocked(g.gid, site) {
		s.mu.Unlock()
		return
	}
	aborted := s.aborted
	s.mu.Unlock()
	if aborted {
		panic(abortRunSentinel{})
	}
	s.waitForTurn(g)
}

// --- Compiler Hook Handlers ---

func (s *Scheduler) OnPoint(site uint32) {
	s.mu.Lock()
	s.explorer.RecordSite(site)
	if len(s.siteTrace) < 4096 {
		s.siteTrace = append(s.siteTrace, site)
	}
	if g, ok := s.currentG(); ok {
		g.lastSite = site
	}
	s.mu.Unlock()
	s.yieldAtPoint(site)
}

func (s *Scheduler) OnBlock() {
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	g, ok := s.currentG()
	if !ok {
		s.mu.Unlock()
		return
	}
	g.state = stateBlocked
	s.appendTraceLocked(TraceEvent{Step: s.steps, GID: g.gid, Kind: "select", Detail: "select{}"})
	s.scheduleNextLocked(g.gid, 0)
	aborted := s.aborted
	s.mu.Unlock()
	if aborted {
		panic(abortRunSentinel{})
	}
	s.waitForTurn(g)
	// select{} can never unblock except via abort.
	panic(abortRunSentinel{})
}

func (s *Scheduler) OnGo(fn func()) func() {
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		return func() {}
	}
	parent, ok := s.currentG()
	if !ok {
		s.mu.Unlock()
		return fn
	}
	childGID := s.nextGID
	s.nextGID++
	childVC := parent.vc.Clone()
	childVC.Tick(childGID)
	parent.vc.Tick(parent.gid)

	childG := &schedG{
		gid:    childGID,
		state:  stateRunnable,
		vc:     childVC,
		wakeCh: make(chan struct{}, 1),
	}
	s.goroutines[childGID] = childG
	s.liveWG.Add(1)
	s.appendTraceLocked(TraceEvent{Step: s.steps, GID: parent.gid, Kind: "spawn", Detail: fmt.Sprintf("G%d", childGID)})
	s.mu.Unlock()

	return func() {
		defer func() {
			if r := recover(); r != nil {
				if _, isAbort := r.(abortRunSentinel); !isAbort {
					s.recordFailure("panic", fmt.Sprintf("panic in G%d: %v", childGID, r), childGID)
				}
			}
			untrackCurrentGoroutine()
			s.onGoroutineExit(childGID)
			s.liveWG.Done()
		}()
		trackCurrentGoroutine(childGID)
		if !s.waitForFirstTurn(childGID) {
			return
		}
		fn()
	}
}

func purgeAddrMap[V any](m map[uintptr]V, start, end uintptr) {
	if len(m) == 0 {
		return
	}
	for k := range m {
		if k >= start && k < end {
			delete(m, k)
		}
	}
}

func (s *Scheduler) OnAlloc(ptr, size uintptr) {
	s.mu.Lock()
	if !s.aborted {
		s.races.Alloc(ptr, size)
		if ptr != 0 {
			sz := size
			if sz == 0 {
				sz = 1
			}
			end := ptr + sz
			purgeAddrMap(s.mutexes, ptr, end)
			purgeAddrMap(s.rwMutexes, ptr, end)
			purgeAddrMap(s.conds, ptr, end)
			purgeAddrMap(s.wgs, ptr, end)
			purgeAddrMap(s.onces, ptr, end)
			purgeAddrMap(s.chans, ptr, end)
			purgeAddrMap(s.atomicVCs, ptr, end)
		}
		s.allocCount++
	}
	s.mu.Unlock()
}

// isCurrentStackAddr reports whether addr lies in the calling goroutine's own
// stack frame just above sp. Go's escape analysis moves any variable shared
// across goroutines to the heap, so accesses on the current goroutine's private
// stack cannot race and must be ignored to avoid phantom races when the runtime
// recycles a dead goroutine's stack from stackpool.
func isCurrentStackAddr(addr, sp uintptr) bool {
	if addr < sp {
		return false
	}
	// Stack spans are 8 KiB-aligned mSpanManual pages; caller frames for
	// verifycheckRead/Write are within a few hundred bytes above sp.
	return addr-sp < 4096 && (addr&^8191) == (sp&^8191)
}

func (s *Scheduler) OnRead(addr, size uintptr) {
	var stackMarker uintptr
	if isCurrentStackAddr(addr, uintptr(unsafe.Pointer(&stackMarker))) {
		return
	}
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	g, ok := s.currentG()
	if !ok {
		s.mu.Unlock()
		return
	}
	objID, off, isGlobal := s.races.Normalize(addr)
	s.explorer.RecordAccess(g.gid, AccessKey{ObjID: objID, Offset: off}, false)
	if (objID != 0 || isGlobal) && len(s.memAccesses) < 4096 {
		s.memAccesses = append(s.memAccesses, memAccessRec{write: false, objID: objID, offset: off, size: size})
	}
	if rep := s.races.RecordRead(g.gid, g.vc, addr, size); rep != nil {
		msg := rep.Message
		if _, file, line, ok := runtime.Caller(2); ok {
			msg = fmt.Sprintf("%s at %s:%d", msg, file, line)
		}
		s.recordFailureLocked("data_race", msg, g.gid)
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	s.mu.Unlock()
}

func (s *Scheduler) OnWrite(addr, size uintptr) {
	var stackMarker uintptr
	if isCurrentStackAddr(addr, uintptr(unsafe.Pointer(&stackMarker))) {
		return
	}
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	g, ok := s.currentG()
	if !ok {
		s.mu.Unlock()
		return
	}
	objID, off, isGlobal := s.races.Normalize(addr)
	s.explorer.RecordAccess(g.gid, AccessKey{ObjID: objID, Offset: off}, true)
	if (objID != 0 || isGlobal) && len(s.memAccesses) < 4096 {
		s.memAccesses = append(s.memAccesses, memAccessRec{write: true, objID: objID, offset: off, size: size})
	}
	if rep := s.races.RecordWrite(g.gid, g.vc, addr, size); rep != nil {
		msg := rep.Message
		if _, file, line, ok := runtime.Caller(2); ok {
			msg = fmt.Sprintf("%s at %s:%d", msg, file, line)
		}
		s.recordFailureLocked("data_race", msg, g.gid)
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	s.mu.Unlock()
}

func (s *Scheduler) OnMapIterStart(mapPtr uintptr) (uint64, uint64, bool) {
	s.OnRead(mapPtr, 8)
	s.mu.Lock()
	seed := s.explorer.NextMapSeed()
	s.mu.Unlock()
	return seed, seed >> 17, true
}

func (s *Scheduler) OnMapRead(mapPtr uintptr) {
	s.OnRead(mapPtr, 8)
}

func (s *Scheduler) OnMapWrite(mapPtr uintptr) {
	s.OnWrite(mapPtr, 8)
}

func (s *Scheduler) OnAtomicPre(addr uintptr, op uint32) {
	s.yieldAtPoint(0)
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	g, ok := s.currentG()
	if !ok {
		s.mu.Unlock()
		return
	}
	isWrite := op != 1 // op 1 == Load*
	objID, off, _ := s.races.Normalize(addr)
	s.explorer.RecordAccess(g.gid, AccessKey{ObjID: objID, Offset: off, SyncKind: "atomic"}, isWrite)
	s.mu.Unlock()
}

func (s *Scheduler) OnAtomicPost(addr uintptr, op uint32) {
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	g, ok := s.currentG()
	if !ok {
		s.mu.Unlock()
		return
	}
	// op 1: Load (acquire), op 2: Store (release), others: RMW (acq-rel)
	if op != 2 {
		if vc, ok := s.atomicVCs[addr]; ok {
			g.vc.Join(vc)
		}
	}
	if op != 1 {
		if s.atomicVCs[addr] == nil {
			s.atomicVCs[addr] = NewVClock()
		}
		s.atomicVCs[addr].Join(g.vc)
		g.vc.Tick(g.gid)
	}
	s.mu.Unlock()
}

// --- Virtualized sync Primitives ---

func (s *Scheduler) getMutexLocked(addr uintptr) *mutexState {
	m, ok := s.mutexes[addr]
	if !ok {
		m = &mutexState{id: s.nextSyncID, unlockVC: NewVClock()}
		s.nextSyncID++
		s.mutexes[addr] = m
	}
	return m
}

func (s *Scheduler) OnMutexLock(addr uintptr) bool {
	s.yieldAtPoint(0)
	for {
		s.mu.Lock()
		if s.aborted {
			s.mu.Unlock()
			panic(abortRunSentinel{})
		}
		g, ok := s.currentG()
		if !ok {
			s.mu.Unlock()
			return false
		}
		m := s.getMutexLocked(addr)
		s.explorer.RecordAccess(g.gid, AccessKey{SyncKind: "mutex", SyncID: m.id}, true)
		if !m.locked {
			m.locked = true
			m.owner = g.gid
			g.vc.Join(m.unlockVC)
			g.vc.Tick(g.gid)
			s.mu.Unlock()
			return true
		}
		m.waiters = append(m.waiters, g.gid)
		g.state = stateBlocked
		s.scheduleNextLocked(g.gid, 0)
		aborted := s.aborted
		s.mu.Unlock()
		if aborted {
			panic(abortRunSentinel{})
		}
		s.waitForTurn(g)
	}
}

func (s *Scheduler) OnMutexTryLock(addr uintptr) (bool, bool) {
	s.yieldAtPoint(0)
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	g, ok := s.currentG()
	if !ok {
		s.mu.Unlock()
		return false, false
	}
	m := s.getMutexLocked(addr)
	s.explorer.RecordAccess(g.gid, AccessKey{SyncKind: "mutex", SyncID: m.id}, true)
	if !m.locked {
		m.locked = true
		m.owner = g.gid
		g.vc.Join(m.unlockVC)
		g.vc.Tick(g.gid)
		s.mu.Unlock()
		return true, true
	}
	s.mu.Unlock()
	return false, true
}

func (s *Scheduler) OnMutexUnlock(addr uintptr) bool {
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	g, ok := s.currentG()
	if !ok {
		s.mu.Unlock()
		return false
	}
	m := s.getMutexLocked(addr)
	if !m.locked {
		s.recordFailureLocked("panic", "sync: unlock of unlocked mutex", g.gid)
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	m.unlockVC = g.vc.Clone()
	g.vc.Tick(g.gid)
	m.locked = false
	m.owner = 0
	if len(m.waiters) > 0 {
		wGID := m.waiters[0]
		m.waiters = m.waiters[1:]
		if wg, ok := s.goroutines[wGID]; ok && wg.state == stateBlocked {
			wg.state = stateRunnable
		}
	}
	s.mu.Unlock()
	return true
}

func (s *Scheduler) getRWMutexLocked(addr uintptr) *rwMutexState {
	m, ok := s.rwMutexes[addr]
	if !ok {
		m = &rwMutexState{
			id:             s.nextSyncID,
			unlockVC:       NewVClock(),
			readerUnlockVC: NewVClock(),
		}
		s.nextSyncID++
		s.rwMutexes[addr] = m
	}
	return m
}

func (s *Scheduler) OnRWMutexRLock(addr uintptr) bool {
	s.yieldAtPoint(0)
	for {
		s.mu.Lock()
		if s.aborted {
			s.mu.Unlock()
			panic(abortRunSentinel{})
		}
		g, ok := s.currentG()
		if !ok {
			s.mu.Unlock()
			return false
		}
		m := s.getRWMutexLocked(addr)
		s.explorer.RecordAccess(g.gid, AccessKey{SyncKind: "rwmutex", SyncID: m.id}, false)
		if !m.writer && len(m.writeWaiters) == 0 {
			m.readers++
			g.vc.Join(m.unlockVC)
			g.vc.Tick(g.gid)
			s.mu.Unlock()
			return true
		}
		m.readWaiters = append(m.readWaiters, g.gid)
		g.state = stateBlocked
		s.scheduleNextLocked(g.gid, 0)
		aborted := s.aborted
		s.mu.Unlock()
		if aborted {
			panic(abortRunSentinel{})
		}
		s.waitForTurn(g)
	}
}

func (s *Scheduler) OnRWMutexTryRLock(addr uintptr) (bool, bool) {
	s.yieldAtPoint(0)
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	g, ok := s.currentG()
	if !ok {
		s.mu.Unlock()
		return false, false
	}
	m := s.getRWMutexLocked(addr)
	if !m.writer && len(m.writeWaiters) == 0 {
		m.readers++
		g.vc.Join(m.unlockVC)
		g.vc.Tick(g.gid)
		s.mu.Unlock()
		return true, true
	}
	s.mu.Unlock()
	return false, true
}

func (s *Scheduler) OnRWMutexRUnlock(addr uintptr) bool {
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	g, ok := s.currentG()
	if !ok {
		s.mu.Unlock()
		return false
	}
	m := s.getRWMutexLocked(addr)
	if m.readers <= 0 {
		s.recordFailureLocked("panic", "sync: RUnlock of unlocked RWMutex", g.gid)
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	m.readerUnlockVC.Join(g.vc)
	g.vc.Tick(g.gid)
	m.readers--
	if m.readers == 0 && len(m.writeWaiters) > 0 {
		wGID := m.writeWaiters[0]
		m.writeWaiters = m.writeWaiters[1:]
		if wg, ok := s.goroutines[wGID]; ok && wg.state == stateBlocked {
			wg.state = stateRunnable
		}
	}
	s.mu.Unlock()
	return true
}

func (s *Scheduler) OnRWMutexLock(addr uintptr) bool {
	s.yieldAtPoint(0)
	for {
		s.mu.Lock()
		if s.aborted {
			s.mu.Unlock()
			panic(abortRunSentinel{})
		}
		g, ok := s.currentG()
		if !ok {
			s.mu.Unlock()
			return false
		}
		m := s.getRWMutexLocked(addr)
		s.explorer.RecordAccess(g.gid, AccessKey{SyncKind: "rwmutex", SyncID: m.id}, true)
		if !m.writer && m.readers == 0 {
			m.writer = true
			m.writerOwner = g.gid
			g.vc.Join(m.unlockVC)
			g.vc.Join(m.readerUnlockVC)
			g.vc.Tick(g.gid)
			s.mu.Unlock()
			return true
		}
		m.writeWaiters = append(m.writeWaiters, g.gid)
		g.state = stateBlocked
		s.scheduleNextLocked(g.gid, 0)
		aborted := s.aborted
		s.mu.Unlock()
		if aborted {
			panic(abortRunSentinel{})
		}
		s.waitForTurn(g)
	}
}

func (s *Scheduler) OnRWMutexTryLock(addr uintptr) (bool, bool) {
	s.yieldAtPoint(0)
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	g, ok := s.currentG()
	if !ok {
		s.mu.Unlock()
		return false, false
	}
	m := s.getRWMutexLocked(addr)
	if !m.writer && m.readers == 0 {
		m.writer = true
		m.writerOwner = g.gid
		g.vc.Join(m.unlockVC)
		g.vc.Join(m.readerUnlockVC)
		g.vc.Tick(g.gid)
		s.mu.Unlock()
		return true, true
	}
	s.mu.Unlock()
	return false, true
}

func (s *Scheduler) OnRWMutexUnlock(addr uintptr) bool {
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	g, ok := s.currentG()
	if !ok {
		s.mu.Unlock()
		return false
	}
	m := s.getRWMutexLocked(addr)
	if !m.writer {
		s.recordFailureLocked("panic", "sync: Unlock of unlocked RWMutex", g.gid)
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	m.unlockVC = g.vc.Clone()
	g.vc.Tick(g.gid)
	m.writer = false
	m.writerOwner = 0
	if len(m.writeWaiters) > 0 {
		wGID := m.writeWaiters[0]
		m.writeWaiters = m.writeWaiters[1:]
		if wg, ok := s.goroutines[wGID]; ok && wg.state == stateBlocked {
			wg.state = stateRunnable
		}
	} else if len(m.readWaiters) > 0 {
		for _, rGID := range m.readWaiters {
			if rg, ok := s.goroutines[rGID]; ok && rg.state == stateBlocked {
				rg.state = stateRunnable
			}
		}
		m.readWaiters = m.readWaiters[:0]
	}
	s.mu.Unlock()
	return true
}

func (s *Scheduler) getCondLocked(addr uintptr) *condState {
	c, ok := s.conds[addr]
	if !ok {
		c = &condState{id: s.nextSyncID, signalVC: NewVClock()}
		s.nextSyncID++
		s.conds[addr] = c
	}
	return c
}

func (s *Scheduler) OnCondWait(addr uintptr, unlock, lock func()) bool {
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	g, ok := s.currentG()
	if !ok {
		s.mu.Unlock()
		return false
	}
	c := s.getCondLocked(addr)
	cw := &condWaiter{gid: g.gid}
	c.waiters = append(c.waiters, cw)
	s.mu.Unlock()

	// Release the associated Locker while registered as a waiter.
	unlock()

	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	if !cw.signaled {
		g.state = stateBlocked
		s.scheduleNextLocked(g.gid, 0)
		aborted := s.aborted
		s.mu.Unlock()
		if aborted {
			panic(abortRunSentinel{})
		}
		s.waitForTurn(g)
		s.mu.Lock()
	}
	g.vc.Join(c.signalVC)
	g.vc.Tick(g.gid)
	s.mu.Unlock()

	// Re-acquire the associated Locker before returning.
	lock()
	return true
}

func (s *Scheduler) OnCondSignal(addr uintptr) bool {
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	g, ok := s.currentG()
	if !ok {
		s.mu.Unlock()
		return false
	}
	c := s.getCondLocked(addr)
	c.signalVC.Join(g.vc)
	g.vc.Tick(g.gid)
	if len(c.waiters) > 0 {
		cw := c.waiters[0]
		c.waiters = c.waiters[1:]
		cw.signaled = true
		if wg, ok := s.goroutines[cw.gid]; ok && wg.state == stateBlocked {
			wg.state = stateRunnable
		}
	}
	s.mu.Unlock()
	return true
}

func (s *Scheduler) OnCondBroadcast(addr uintptr) bool {
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	g, ok := s.currentG()
	if !ok {
		s.mu.Unlock()
		return false
	}
	c := s.getCondLocked(addr)
	c.signalVC.Join(g.vc)
	g.vc.Tick(g.gid)
	for _, cw := range c.waiters {
		cw.signaled = true
		if wg, ok := s.goroutines[cw.gid]; ok && wg.state == stateBlocked {
			wg.state = stateRunnable
		}
	}
	c.waiters = c.waiters[:0]
	s.mu.Unlock()
	return true
}

func (s *Scheduler) getWGLocked(addr uintptr) *wgState {
	w, ok := s.wgs[addr]
	if !ok {
		w = &wgState{id: s.nextSyncID, doneVC: NewVClock()}
		s.nextSyncID++
		s.wgs[addr] = w
	}
	return w
}

func (s *Scheduler) OnWaitGroupAdd(addr uintptr, delta int) bool {
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	g, ok := s.currentG()
	if !ok {
		s.mu.Unlock()
		return false
	}
	w := s.getWGLocked(addr)
	w.counter += delta
	if w.counter < 0 {
		s.recordFailureLocked("panic", "sync: negative WaitGroup counter", g.gid)
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	if delta < 0 {
		w.doneVC.Join(g.vc)
		g.vc.Tick(g.gid)
	}
	if w.counter == 0 {
		for _, wGID := range w.waiters {
			if wg, ok := s.goroutines[wGID]; ok && wg.state == stateBlocked {
				wg.state = stateRunnable
			}
		}
		w.waiters = w.waiters[:0]
	}
	s.mu.Unlock()
	return true
}

func (s *Scheduler) OnWaitGroupWait(addr uintptr) bool {
	s.yieldAtPoint(0)
	for {
		s.mu.Lock()
		if s.aborted {
			s.mu.Unlock()
			panic(abortRunSentinel{})
		}
		g, ok := s.currentG()
		if !ok {
			s.mu.Unlock()
			return false
		}
		w := s.getWGLocked(addr)
		if w.counter == 0 {
			g.vc.Join(w.doneVC)
			g.vc.Tick(g.gid)
			s.mu.Unlock()
			return true
		}
		w.waiters = append(w.waiters, g.gid)
		g.state = stateBlocked
		s.scheduleNextLocked(g.gid, 0)
		aborted := s.aborted
		s.mu.Unlock()
		if aborted {
			panic(abortRunSentinel{})
		}
		s.waitForTurn(g)
	}
}

func (s *Scheduler) OnWaitGroupGo(addr uintptr, fn func()) bool {
	if !s.OnWaitGroupAdd(addr, 1) {
		return false
	}
	wrapped := s.OnGo(func() {
		defer func() {
			enterHook()
			defer exitHook()
			s.OnWaitGroupAdd(addr, -1)
		}()
		fn()
	})
	go wrapped()
	return true
}

func (s *Scheduler) getOnceLocked(addr uintptr) *onceState {
	o, ok := s.onces[addr]
	if !ok {
		o = &onceState{id: s.nextSyncID, doneVC: NewVClock()}
		s.nextSyncID++
		s.onces[addr] = o
	}
	return o
}

func (s *Scheduler) OnOnceDo(addr uintptr, fn func()) bool {
	s.yieldAtPoint(0)
	for {
		s.mu.Lock()
		if s.aborted {
			s.mu.Unlock()
			panic(abortRunSentinel{})
		}
		g, ok := s.currentG()
		if !ok {
			s.mu.Unlock()
			return false
		}
		o := s.getOnceLocked(addr)
		if o.done {
			g.vc.Join(o.doneVC)
			g.vc.Tick(g.gid)
			s.mu.Unlock()
			return true
		}
		if o.running {
			o.waiters = append(o.waiters, g.gid)
			g.state = stateBlocked
			s.scheduleNextLocked(g.gid, 0)
			aborted := s.aborted
			s.mu.Unlock()
			if aborted {
				panic(abortRunSentinel{})
			}
			s.waitForTurn(g)
			continue
		}
		o.running = true
		s.mu.Unlock()

		// Execute fn() (wrapped by AST-spliced sync/once.go with ExitHook/EnterHook).
		func() {
			defer func() {
				s.mu.Lock()
				o.running = false
				o.done = true
				o.doneVC = g.vc.Clone()
				g.vc.Tick(g.gid)
				for _, wGID := range o.waiters {
					if wg, ok := s.goroutines[wGID]; ok && wg.state == stateBlocked {
						wg.state = stateRunnable
					}
				}
				o.waiters = o.waiters[:0]
				s.mu.Unlock()
			}()
			fn()
		}()
		return true
	}
}

// --- Channel & Select Virtualization + Atomic 2-Party Rendezvous ---

func (s *Scheduler) getChanLocked(info ChanInfo) *chanState {
	c, ok := s.chans[info.Ptr]
	if !ok {
		c = &chanState{
			id:      s.nextSyncID,
			ptr:     info.Ptr,
			cap:     info.Cap,
			closed:  info.Closed,
			closeVC: NewVClock(),
		}
		s.nextSyncID++
		s.chans[info.Ptr] = c
	} else {
		c.cap = info.Cap
		if info.Closed {
			c.closed = true
		}
	}
	return c
}

func (s *Scheduler) removeWaitersLocked(g *schedG) {
	if len(g.waiters) == 0 {
		return
	}
	for _, w := range g.waiters {
		c, ok := s.chans[w.chPtr]
		if !ok {
			continue
		}
		if w.isSend {
			c.sendWaiters = removeChanWaiter(c.sendWaiters, w)
		} else {
			c.recvWaiters = removeChanWaiter(c.recvWaiters, w)
		}
	}
	g.waiters = g.waiters[:0]
}

func removeChanWaiter(list []*chanWaiter, target *chanWaiter) []*chanWaiter {
	for i, w := range list {
		if w == target {
			copy(list[i:], list[i+1:])
			return list[:len(list)-1]
		}
	}
	return list
}

func (s *Scheduler) startRendezvousLocked(curG *schedG, partnerW *chanWaiter) {
	partnerG := s.goroutines[partnerW.gid]
	s.removeWaitersLocked(partnerG)
	partnerG.selectedCase = partnerW.caseIdx

	// Mutual happens-before for unbuffered channel rendezvous.
	curG.vc.Tick(curG.gid)
	partnerG.vc.Tick(partnerG.gid)
	curG.vc.Join(partnerG.vc)
	partnerG.vc.Join(curG.vc)

	curG.state = stateRendezvous
	partnerG.state = stateRendezvous
	curG.inRendezvous = true
	partnerG.inRendezvous = true
	s.rendezvousPending = 2

	s.wakeGoroutineLocked(partnerG)
}

func (s *Scheduler) finishRendezvousOrBufferedPost(g *schedG) {
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	if g.inRendezvous {
		g.inRendezvous = false
		g.state = stateRunnable
		s.rendezvousPending--
		if s.rendezvousPending > 0 {
			// Wait for the other partner to finish its runtime channel op.
			s.mu.Unlock()
			s.waitForTurn(g)
			return
		}
		// Both partners finished; resume single-token scheduling.
		if s.scheduleNextLocked(g.gid, 0) {
			s.mu.Unlock()
			return
		}
		aborted := s.aborted
		s.mu.Unlock()
		if aborted {
			panic(abortRunSentinel{})
		}
		s.waitForTurn(g)
		return
	}

	// Buffered op post-processing: wake one opposite waiter if any.
	if g.bufOp.valid {
		op := g.bufOp
		g.bufOp = lastBufferedOp{}
		if c, ok := s.chans[op.chPtr]; ok {
			if op.isSend {
				if len(c.recvWaiters) > 0 {
					w := c.recvWaiters[0]
					if wg, ok := s.goroutines[w.gid]; ok {
						s.removeWaitersLocked(wg)
						if wg.state == stateBlocked {
							wg.state = stateRunnable
						}
					}
				}
			} else {
				if len(c.sendWaiters) > 0 {
					w := c.sendWaiters[0]
					if wg, ok := s.goroutines[w.gid]; ok {
						s.removeWaitersLocked(wg)
						if wg.state == stateBlocked {
							wg.state = stateRunnable
						}
					}
				}
			}
		}
	}
	s.mu.Unlock()
}

func (s *Scheduler) OnChanSendPre(info ChanInfo) {
	s.yieldAtPoint(0)
	curInfo := info
	if curInfo.Ptr != 0 && isVerifyCheckBuild() {
		curInfo = inspectChan(curInfo.Ptr, true)
	}
	for {
		s.mu.Lock()
		if s.aborted {
			s.mu.Unlock()
			panic(abortRunSentinel{})
		}
		g, ok := s.currentG()
		if !ok {
			s.mu.Unlock()
			return
		}
		if curInfo.Ptr == 0 {
			// Send on nil channel blocks forever.
			g.state = stateBlocked
			s.scheduleNextLocked(g.gid, 0)
			aborted := s.aborted
			s.mu.Unlock()
			if aborted {
				panic(abortRunSentinel{})
			}
			s.waitForTurn(g)
			continue
		}
		c := s.getChanLocked(curInfo)
		s.explorer.RecordAccess(g.gid, AccessKey{SyncKind: "chan", SyncID: c.id}, true)
		if curInfo.Closed {
			// Sending on closed channel will panic in Go runtime.
			s.mu.Unlock()
			return
		}
		if curInfo.Cap > 0 {
			if curInfo.QCount < curInfo.Cap {
				// Non-blocking buffered send: k-th recv HB (k+Cap)-th send.
				c.sendCount++
				if c.sendCount > curInfo.Cap && len(c.bufRecvVCs) > 0 {
					g.vc.Join(c.bufRecvVCs[0])
					c.bufRecvVCs = c.bufRecvVCs[1:]
				}
				c.bufSendVCs = append(c.bufSendVCs, g.vc.Clone())
				g.vc.Tick(g.gid)
				g.bufOp = lastBufferedOp{valid: true, chPtr: curInfo.Ptr, isSend: true}
				s.mu.Unlock()
				return
			}
		} else {
			// Unbuffered channel: check for waiting receiver.
			if len(c.recvWaiters) > 0 {
				partner := c.recvWaiters[0]
				s.startRendezvousLocked(g, partner)
				s.mu.Unlock()
				return
			}
		}

		// Must block until space / partner / close.
		w := &chanWaiter{gid: g.gid, chPtr: curInfo.Ptr, isSend: true, caseIdx: -1}
		c.sendWaiters = append(c.sendWaiters, w)
		g.waiters = append(g.waiters, w)
		g.state = stateBlocked
		s.scheduleNextLocked(g.gid, 0)
		aborted := s.aborted
		s.mu.Unlock()
		if aborted {
			panic(abortRunSentinel{})
		}
		s.waitForTurn(g)

		s.mu.Lock()
		if g.inRendezvous {
			s.mu.Unlock()
			return
		}
		s.removeWaitersLocked(g)
		s.mu.Unlock()
		if isVerifyCheckBuild() {
			curInfo = inspectChan(curInfo.Ptr, true)
		}
	}
}

func (s *Scheduler) OnChanSendPost(info ChanInfo) {
	s.mu.Lock()
	g, ok := s.currentG()
	s.mu.Unlock()
	if !ok {
		return
	}
	s.finishRendezvousOrBufferedPost(g)
}

func (s *Scheduler) OnChanRecvPre(info ChanInfo) {
	s.yieldAtPoint(0)
	curInfo := info
	if curInfo.Ptr != 0 && isVerifyCheckBuild() {
		curInfo = inspectChan(curInfo.Ptr, false)
	}
	for {
		s.mu.Lock()
		if s.aborted {
			s.mu.Unlock()
			panic(abortRunSentinel{})
		}
		g, ok := s.currentG()
		if !ok {
			s.mu.Unlock()
			return
		}
		if curInfo.Ptr == 0 {
			// Recv on nil channel blocks forever.
			g.state = stateBlocked
			s.scheduleNextLocked(g.gid, 0)
			aborted := s.aborted
			s.mu.Unlock()
			if aborted {
				panic(abortRunSentinel{})
			}
			s.waitForTurn(g)
			continue
		}
		c := s.getChanLocked(curInfo)
		s.explorer.RecordAccess(g.gid, AccessKey{SyncKind: "chan", SyncID: c.id}, true)
		if curInfo.Cap > 0 && curInfo.QCount > 0 {
			if len(c.bufSendVCs) > 0 {
				g.vc.Join(c.bufSendVCs[0])
				c.bufSendVCs = c.bufSendVCs[1:]
			}
			c.bufRecvVCs = append(c.bufRecvVCs, g.vc.Clone())
			g.vc.Tick(g.gid)
			g.bufOp = lastBufferedOp{valid: true, chPtr: curInfo.Ptr, isSend: false}
			s.mu.Unlock()
			return
		}
		if curInfo.Closed {
			g.vc.Join(c.closeVC)
			g.vc.Tick(g.gid)
			s.mu.Unlock()
			return
		}
		if curInfo.Cap == 0 && len(c.sendWaiters) > 0 {
			partner := c.sendWaiters[0]
			s.startRendezvousLocked(g, partner)
			s.mu.Unlock()
			return
		}

		// Must block until sender / data / close.
		w := &chanWaiter{gid: g.gid, chPtr: curInfo.Ptr, isSend: false, caseIdx: -1}
		c.recvWaiters = append(c.recvWaiters, w)
		g.waiters = append(g.waiters, w)
		g.state = stateBlocked
		s.scheduleNextLocked(g.gid, 0)
		aborted := s.aborted
		s.mu.Unlock()
		if aborted {
			panic(abortRunSentinel{})
		}
		s.waitForTurn(g)

		s.mu.Lock()
		if g.inRendezvous {
			s.mu.Unlock()
			return
		}
		s.removeWaitersLocked(g)
		s.mu.Unlock()
		if isVerifyCheckBuild() {
			curInfo = inspectChan(curInfo.Ptr, false)
		}
	}
}

func (s *Scheduler) OnChanRecvPost(info ChanInfo) {
	s.mu.Lock()
	g, ok := s.currentG()
	s.mu.Unlock()
	if !ok {
		return
	}
	s.finishRendezvousOrBufferedPost(g)
}

func (s *Scheduler) OnChanClosePre(info ChanInfo) {
	s.yieldAtPoint(0)
	s.mu.Lock()
	if s.aborted {
		s.mu.Unlock()
		panic(abortRunSentinel{})
	}
	g, ok := s.currentG()
	if !ok || info.Ptr == 0 {
		s.mu.Unlock()
		return
	}
	c := s.getChanLocked(info)
	s.explorer.RecordAccess(g.gid, AccessKey{SyncKind: "chan", SyncID: c.id}, true)
	c.closed = true
	c.closeVC.Join(g.vc)
	g.vc.Tick(g.gid)
	s.mu.Unlock()
}

func (s *Scheduler) OnChanClosePost(info ChanInfo) {
	s.mu.Lock()
	if s.aborted || info.Ptr == 0 {
		s.mu.Unlock()
		return
	}
	c, ok := s.chans[info.Ptr]
	if !ok {
		s.mu.Unlock()
		return
	}
	// Wake all waiting receivers and senders (receivers observe close; senders panic).
	waiters := append([]*chanWaiter(nil), c.recvWaiters...)
	waiters = append(waiters, c.sendWaiters...)
	for _, w := range waiters {
		if wg, ok := s.goroutines[w.gid]; ok {
			s.removeWaitersLocked(wg)
			wg.vc.Join(c.closeVC)
			if wg.state == stateBlocked {
				wg.state = stateRunnable
			}
		}
	}
	s.mu.Unlock()
}

func (s *Scheduler) OnSelect(cases []ChanInfo, hasDefault bool) int {
	s.yieldAtPoint(0)
	curCases := make([]ChanInfo, len(cases))
	for i, ci := range cases {
		if ci.Ptr != 0 && isVerifyCheckBuild() {
			curCases[i] = inspectChan(ci.Ptr, ci.IsSend)
		} else {
			curCases[i] = ci
		}
	}

	for {
		s.mu.Lock()
		if s.aborted {
			s.mu.Unlock()
			panic(abortRunSentinel{})
		}
		g, ok := s.currentG()
		if !ok {
			s.mu.Unlock()
			return -2
		}

		var ready []int
		for i, ci := range curCases {
			if ci.Ptr == 0 {
				continue
			}
			c := s.getChanLocked(ci)
			if ci.IsSend {
				if ci.Closed || (ci.Cap > 0 && ci.QCount < ci.Cap) || (ci.Cap == 0 && len(c.recvWaiters) > 0) {
					ready = append(ready, i)
				}
			} else {
				if (ci.Cap > 0 && ci.QCount > 0) || ci.Closed || (ci.Cap == 0 && len(c.sendWaiters) > 0) {
					ready = append(ready, i)
				}
			}
		}

		if len(ready) > 0 {
			chosen := s.explorer.ChooseSelect(g.gid, ready)
			ci := curCases[chosen]
			c := s.getChanLocked(ci)
			s.explorer.RecordAccess(g.gid, AccessKey{SyncKind: "chan", SyncID: c.id}, true)

			if ci.IsSend {
				if ci.Closed {
					s.mu.Unlock()
					return chosen
				}
				if ci.Cap > 0 {
					c.sendCount++
					if c.sendCount > ci.Cap && len(c.bufRecvVCs) > 0 {
						g.vc.Join(c.bufRecvVCs[0])
						c.bufRecvVCs = c.bufRecvVCs[1:]
					}
					c.bufSendVCs = append(c.bufSendVCs, g.vc.Clone())
					g.vc.Tick(g.gid)
					g.bufOp = lastBufferedOp{valid: true, chPtr: ci.Ptr, isSend: true}
					s.mu.Unlock()
					return chosen
				}
				// Unbuffered send rendezvous with waiting receiver.
				partner := c.recvWaiters[0]
				s.startRendezvousLocked(g, partner)
				s.mu.Unlock()
				return chosen
			}

			// Receive case chosen.
			if ci.Cap > 0 && ci.QCount > 0 {
				if len(c.bufSendVCs) > 0 {
					g.vc.Join(c.bufSendVCs[0])
					c.bufSendVCs = c.bufSendVCs[1:]
				}
				c.bufRecvVCs = append(c.bufRecvVCs, g.vc.Clone())
				g.vc.Tick(g.gid)
				g.bufOp = lastBufferedOp{valid: true, chPtr: ci.Ptr, isSend: false}
				s.mu.Unlock()
				return chosen
			}
			if ci.Closed {
				g.vc.Join(c.closeVC)
				g.vc.Tick(g.gid)
				s.mu.Unlock()
				return chosen
			}
			// Unbuffered recv rendezvous with waiting sender.
			partner := c.sendWaiters[0]
			s.startRendezvousLocked(g, partner)
			s.mu.Unlock()
			return chosen
		}

		if hasDefault {
			s.explorer.ChooseSelect(g.gid, []int{-1})
			s.mu.Unlock()
			return -1
		}

		// No arm ready and no default: register waiters on all non-nil arms and block.
		for i, ci := range curCases {
			if ci.Ptr == 0 {
				continue
			}
			c := s.getChanLocked(ci)
			w := &chanWaiter{gid: g.gid, chPtr: ci.Ptr, isSend: ci.IsSend, caseIdx: i}
			if ci.IsSend {
				c.sendWaiters = append(c.sendWaiters, w)
			} else {
				c.recvWaiters = append(c.recvWaiters, w)
			}
			g.waiters = append(g.waiters, w)
		}
		g.state = stateBlocked
		s.scheduleNextLocked(g.gid, 0)
		aborted := s.aborted
		s.mu.Unlock()
		if aborted {
			panic(abortRunSentinel{})
		}
		s.waitForTurn(g)

		s.mu.Lock()
		if g.inRendezvous {
			chosen := g.selectedCase
			s.mu.Unlock()
			return chosen
		}
		s.removeWaitersLocked(g)
		s.mu.Unlock()

		// Re-inspect all channels before retrying.
		if isVerifyCheckBuild() {
			for i := range curCases {
				if curCases[i].Ptr != 0 {
					curCases[i] = inspectChan(curCases[i].Ptr, curCases[i].IsSend)
				}
			}
		}
	}
}

func (s *Scheduler) OnSelectDone(chosen int, recvOK bool) {
	s.mu.Lock()
	g, ok := s.currentG()
	s.mu.Unlock()
	if !ok {
		return
	}
	s.finishRendezvousOrBufferedPost(g)
}
