package checkrt

import (
	"slices"
	"sync"
	"sync/atomic"
)

// ExploreConfig configures the concurrency/input exploration strategy.
type ExploreConfig struct {
	MaxSchedules int       `json:"max_schedules"`
	Seed         uint64    `json:"seed"`
	PCTDepth     int       `json:"pct_depth"`
	MaxSteps     int       `json:"max_steps"`
	EnableDPOR   bool      `json:"enable_dpor"`
	Replay       *Schedule `json:"replay,omitempty"`
}

func (c ExploreConfig) normalized() ExploreConfig {
	if c.MaxSchedules <= 0 {
		c.MaxSchedules = 50
	}
	if c.Seed == 0 {
		c.Seed = 1
	}
	if c.PCTDepth <= 0 {
		c.PCTDepth = 2
	}
	if c.MaxSteps <= 0 {
		c.MaxSteps = 10000
	}
	return c
}

// AccessKey uniquely identifies a shared memory location (normalized to logical
// object ID + offset) or synchronization primitive for DPOR conflict detection.
type AccessKey struct {
	ObjID    uint64
	Offset   uintptr
	SyncKind string
	SyncID   uint64
}

type dporAccess struct {
	gid     uint64
	key     AccessKey
	isWrite bool
}

type dporNode struct {
	ready     []uint64
	chosen    uint64
	done      map[uint64]bool
	backtrack map[uint64]bool
	sleep     map[uint64]bool
	accesses  []dporAccess
}

// splitMix64 is a fast, deterministic 64-bit PRNG (zero external deps).
type splitMix64 struct {
	state uint64
}

func newSplitMix64(seed uint64) *splitMix64 {
	if seed == 0 {
		seed = 0x9e3779b97f4a7c15
	}
	return &splitMix64{state: seed}
}

func (r *splitMix64) Uint64() uint64 {
	r.state += 0x9e3779b97f4a7c15
	z := r.state
	z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9
	z = (z ^ (z >> 27)) * 0x94d049bb133111eb
	return z ^ (z >> 31)
}

func (r *splitMix64) Intn(n int) int {
	if n <= 1 {
		return 0
	}
	return int(r.Uint64() % uint64(n))
}

// Explorer drives schedule selection across multiple runs using Replay, DPOR,
// or PCT depth-d priority-change scheduling, plus seeded PBT PRNG and site
// coverage bitmap tracking.
type Explorer struct {
	cfg      ExploreConfig
	pureDPOR bool

	schedIndex int
	maxLenSeen int

	// Current run state
	curSeed      uint64
	curInputSeed uint64
	curPRNG      *splitMix64
	inputPRNG    *splitMix64
	choices      []SchedChoice
	mapSeeds     []uint64
	faultMu      sync.Mutex
	faultEvents  []FaultEvent
	step         int
	atomicStep   atomic.Int64
	replayIdx    int
	mapSeedIdx   int
	usedInputs   bool

	// PCT state for current run
	pctPriorities   map[uint64]int
	pctChangePoints []int
	pctNextLowPrio  int

	// DPOR state across runs
	dporStack      []*dporNode
	dporPrefix     []uint64
	dporHasNext    bool
	dporExhausted  bool
	dporDepth      int
	dporCurStepIdx int

	// Coverage bitmap from verifycheckPoint(site)
	covBitmap [1024]uint64 // 65536 bits
	covHits   int
}

// NewExplorer creates an Explorer configured by cfg.
func NewExplorer(cfg ExploreConfig) *Explorer {
	cfg = cfg.normalized()
	return &Explorer{
		cfg:         cfg,
		dporHasNext: true,
	}
}

// NewDPORExplorer creates an Explorer in pure DPOR mode that stops as soon as
// all DPOR backtrack points are exhausted (or MaxSchedules is reached).
func NewDPORExplorer(cfg ExploreConfig) *Explorer {
	cfg.EnableDPOR = true
	e := NewExplorer(cfg)
	e.pureDPOR = true
	return e
}

// NextSchedule advances to the next schedule to explore. Returns false when
// exploration is complete.
func (e *Explorer) NextSchedule() bool {
	if e.cfg.Replay != nil {
		if e.schedIndex >= 1 {
			return false
		}
		e.startRun(e.cfg.Replay.Seed, e.cfg.Replay.InputSeed)
		e.schedIndex++
		return true
	}

	if e.schedIndex >= e.cfg.MaxSchedules {
		return false
	}

	if e.cfg.EnableDPOR && e.pureDPOR && !e.dporHasNext {
		return false
	}

	// If DPOR exhausted all backtrack points for this input seed:
	// - in pureDPOR mode we already returned false above;
	// - in hybrid mode, reset DPOR stack and switch to PCT / fresh seed for
	//   remaining schedules (if MaxSchedules not yet reached).
	runSeed := e.cfg.Seed + uint64(e.schedIndex)*0x9e3779b97f4a7c15
	inputSeed := runSeed ^ 0x517cc1b727220a95
	if e.cfg.EnableDPOR && e.dporHasNext {
		// Keep inputSeed stable while DPOR explores interleavings of the same input.
		inputSeed = e.cfg.Seed ^ 0x517cc1b727220a95
	}
	e.startRun(runSeed, inputSeed)
	e.schedIndex++
	return true
}

func (e *Explorer) startRun(seed, inputSeed uint64) {
	e.curSeed = seed
	e.curInputSeed = inputSeed
	e.curPRNG = newSplitMix64(seed)
	e.inputPRNG = newSplitMix64(inputSeed)
	e.choices = e.choices[:0]
	e.mapSeeds = e.mapSeeds[:0]
	e.faultMu.Lock()
	e.faultEvents = e.faultEvents[:0]
	e.faultMu.Unlock()
	e.step = 0
	e.atomicStep.Store(0)
	e.replayIdx = 0
	e.mapSeedIdx = 0
	e.usedInputs = false
	e.dporDepth = 0
	e.dporCurStepIdx = -1

	// Initialize PCT priorities and priority-change points for this schedule.
	e.pctPriorities = make(map[uint64]int)
	e.pctNextLowPrio = -1
	estLen := e.maxLenSeen
	if estLen <= 0 {
		estLen = 12
	}
	e.pctChangePoints = e.pctChangePoints[:0]
	numChanges := e.cfg.PCTDepth
	if numChanges < 1 {
		numChanges = 1
	}
	for i := 0; i < numChanges; i++ {
		if estLen > 1 {
			e.pctChangePoints = append(e.pctChangePoints, e.curPRNG.Intn(estLen-1))
		} else {
			e.pctChangePoints = append(e.pctChangePoints, 0)
		}
	}
}

// CurrentSeed returns the current schedule's seed.
func (e *Explorer) CurrentSeed() uint64 { return e.curSeed }

// CurrentInputSeed returns the current schedule's PBT input seed.
func (e *Explorer) CurrentInputSeed() uint64 { return e.curInputSeed }

// SchedulesRun returns the number of schedules started so far.
func (e *Explorer) SchedulesRun() int { return e.schedIndex }

// UsedInputs reports whether any PBT input helper was called in the current run.
func (e *Explorer) UsedInputs() bool { return e.usedInputs }

// RecordSite records a compiler verifycheckPoint(site) hit in the coverage bitmap.
func (e *Explorer) RecordSite(site uint32) {
	bit := site & 0xFFFF
	word := bit >> 6
	mask := uint64(1) << (bit & 63)
	if e.covBitmap[word]&mask == 0 {
		e.covBitmap[word] |= mask
		e.covHits++
	}
}

// CoverageHits returns the number of distinct instrumentation sites observed.
func (e *Explorer) CoverageHits() int { return e.covHits }

// NextMapSeed returns a deterministic seed for map iteration offset randomization.
func (e *Explorer) NextMapSeed() uint64 {
	if e.cfg.Replay != nil && e.mapSeedIdx < len(e.cfg.Replay.MapSeeds) {
		s := e.cfg.Replay.MapSeeds[e.mapSeedIdx]
		e.mapSeedIdx++
		e.mapSeeds = append(e.mapSeeds, s)
		return s
	}
	s := e.curPRNG.Uint64()
	e.mapSeeds = append(e.mapSeeds, s)
	return s
}

// RecordFault appends a FaultEvent to the current schedule.
func (e *Explorer) RecordFault(ev FaultEvent) {
	if enterHook() {
		defer exitHook()
	}
	e.faultMu.Lock()
	ev.Step = int(e.atomicStep.Load())
	e.faultEvents = append(e.faultEvents, ev)
	e.faultMu.Unlock()
}

// InputInt returns a deterministic PBT int in [min, max].
func (e *Explorer) InputInt(min, max int) int {
	e.usedInputs = true
	if max <= min {
		return min
	}
	span := uint64(max - min)
	return min + int(e.inputPRNG.Uint64()%(span+1))
}

// InputBool returns a deterministic PBT bool.
func (e *Explorer) InputBool() bool {
	e.usedInputs = true
	return e.inputPRNG.Uint64()&1 == 1
}

// InputBytes returns a deterministic PBT byte slice of length in [0, maxLen].
func (e *Explorer) InputBytes(maxLen int) []byte {
	e.usedInputs = true
	if maxLen <= 0 {
		return nil
	}
	n := e.inputPRNG.Intn(maxLen + 1)
	b := make([]byte, n)
	for i := range b {
		b[i] = byte(e.inputPRNG.Uint64())
	}
	return b
}

// ChooseGoroutine picks which ready goroutine runs next, recording the choice.
func (e *Explorer) ChooseGoroutine(ready []uint64) uint64 {
	return e.ChooseGoroutineAtSite(ready, 0)
}

// ChooseGoroutineAtSite picks which ready goroutine runs next at a given site.
func (e *Explorer) ChooseGoroutineAtSite(ready []uint64, site uint32) uint64 {
	if len(ready) == 0 {
		return 0
	}

	sorted := slices.Clone(ready)
	slices.Sort(sorted)

	var chosen uint64

	// 1. Replay mode takes highest priority.
	if e.cfg.Replay != nil && e.replayIdx < len(e.cfg.Replay.Choices) {
		c := e.cfg.Replay.Choices[e.replayIdx]
		if c.Kind == "goroutine" && slices.Contains(sorted, c.ChosenGID) {
			chosen = c.ChosenGID
			e.replayIdx++
		}
	}

	// 2. DPOR mode (while backtrack tree is active).
	if chosen == 0 && e.cfg.EnableDPOR && e.dporHasNext {
		depth := e.dporDepth
		if depth < len(e.dporPrefix) && slices.Contains(sorted, e.dporPrefix[depth]) {
			chosen = e.dporPrefix[depth]
		} else {
			// Pick first ready goroutine not in sleep set (if node exists).
			chosen = sorted[0]
			if depth < len(e.dporStack) {
				node := e.dporStack[depth]
				for _, g := range sorted {
					if !node.done[g] && !node.sleep[g] {
						chosen = g
						break
					}
				}
			}
		}

		// Ensure dporStack has a node at depth.
		if depth < len(e.dporStack) {
			node := e.dporStack[depth]
			node.ready = sorted
			node.chosen = chosen
			node.accesses = node.accesses[:0]
		} else {
			node := &dporNode{
				ready:     sorted,
				chosen:    chosen,
				done:      make(map[uint64]bool),
				backtrack: make(map[uint64]bool),
				sleep:     make(map[uint64]bool),
			}
			e.dporStack = append(e.dporStack, node)
		}
		e.dporCurStepIdx = depth
		e.dporDepth++
	}

	// 3. PCT depth-d priority-change scheduler.
	if chosen == 0 {
		chosen = e.choosePCT(sorted)
	}

	e.choices = append(e.choices, SchedChoice{
		Step:      e.step,
		Kind:      "goroutine",
		Site:      site,
		ChosenGID: chosen,
		NumReady:  len(sorted),
	})
	e.step++
	e.atomicStep.Store(int64(e.step))
	return chosen
}

// RecordForcedStep records a non-branching single-ready scheduling transition
// so DPOR attributes subsequent accesses to gid rather than the previous GID.
func (e *Explorer) RecordForcedStep(gid uint64) {
	if !e.cfg.EnableDPOR || !e.dporHasNext || gid == 0 {
		return
	}
	if e.dporCurStepIdx >= 0 && e.dporCurStepIdx < len(e.dporStack) && e.dporStack[e.dporCurStepIdx].chosen == gid {
		return
	}
	depth := e.dporDepth
	if depth < len(e.dporStack) {
		node := e.dporStack[depth]
		node.ready = []uint64{gid}
		node.chosen = gid
		node.accesses = node.accesses[:0]
	} else {
		node := &dporNode{
			ready:     []uint64{gid},
			chosen:    gid,
			done:      make(map[uint64]bool),
			backtrack: make(map[uint64]bool),
			sleep:     make(map[uint64]bool),
		}
		e.dporStack = append(e.dporStack, node)
	}
	e.dporCurStepIdx = depth
	e.dporDepth++
}

func (e *Explorer) choosePCT(sorted []uint64) uint64 {
	// Assign random initial priority to any unseen goroutine.
	for _, g := range sorted {
		if _, ok := e.pctPriorities[g]; !ok {
			// Positive random priority in [1, 1<<30).
			e.pctPriorities[g] = 1 + int(e.curPRNG.Uint64()&0x3fffffff)
		}
	}

	// Pick ready goroutine with highest priority (tie-break by smallest GID).
	bestGID := sorted[0]
	bestPrio := e.pctPriorities[bestGID]
	for _, g := range sorted[1:] {
		if p := e.pctPriorities[g]; p > bestPrio {
			bestPrio = p
			bestGID = g
		}
	}

	// If this step is a PCT priority-change point, demote bestGID so another
	// goroutine can preempt it on subsequent steps.
	for _, cp := range e.pctChangePoints {
		if cp == e.step {
			e.pctPriorities[bestGID] = e.pctNextLowPrio
			e.pctNextLowPrio--
			break
		}
	}

	return bestGID
}

// ChooseSelect picks one of the ready select case indices (where -1 represents
// the default case).
func (e *Explorer) ChooseSelect(gid uint64, readyCases []int) int {
	if len(readyCases) == 0 {
		return -1
	}

	chosen := readyCases[0]
	usedReplay := false
	if e.cfg.Replay != nil && e.replayIdx < len(e.cfg.Replay.Choices) {
		c := e.cfg.Replay.Choices[e.replayIdx]
		if c.Kind == "select" && slices.Contains(readyCases, c.ChosenCase) {
			chosen = c.ChosenCase
			e.replayIdx++
			usedReplay = true
		}
	}
	if !usedReplay && len(readyCases) > 1 {
		chosen = readyCases[e.curPRNG.Intn(len(readyCases))]
	}

	e.choices = append(e.choices, SchedChoice{
		Step:       e.step,
		Kind:       "select",
		ChosenGID:  gid,
		ChosenCase: chosen,
		NumReady:   len(readyCases),
	})
	e.step++
	e.atomicStep.Store(int64(e.step))
	return chosen
}

// RecordAccess records a normalized memory or sync access by gid during the
// current DPOR step so dependent transitions can be backtracked.
func (e *Explorer) RecordAccess(gid uint64, key AccessKey, isWrite bool) {
	if !e.cfg.EnableDPOR || !e.dporHasNext || e.dporCurStepIdx < 0 || e.dporCurStepIdx >= len(e.dporStack) {
		return
	}
	cur := e.dporStack[e.dporCurStepIdx]
	cur.accesses = append(cur.accesses, dporAccess{gid: gid, key: key, isWrite: isWrite})

	// Scan backward for the nearest conflicting transition executed by a different goroutine.
	for j := e.dporCurStepIdx - 1; j >= 0; j-- {
		prev := e.dporStack[j]
		conflict := false
		for _, a := range prev.accesses {
			if a.gid != gid && a.key == key && (isWrite || a.isWrite) {
				conflict = true
				break
			}
		}
		if !conflict {
			continue
		}

		// Add gid to prev.backtrack if enabled at step j; otherwise add all
		// ready goroutines at step j not yet done (conservative DPOR closure).
		if slices.Contains(prev.ready, gid) {
			if !prev.done[gid] && !prev.sleep[gid] {
				prev.backtrack[gid] = true
			}
		} else {
			for _, q := range prev.ready {
				if q != prev.chosen && !prev.done[q] && !prev.sleep[q] {
					prev.backtrack[q] = true
				}
			}
		}
		break
	}
}

// FinishSchedule finalizes the current run, updates DPOR backtrack state for
// the next run, and returns the recorded Schedule.
func (e *Explorer) FinishSchedule() Schedule {
	if e.step > e.maxLenSeen {
		e.maxLenSeen = e.step
	}

	e.faultMu.Lock()
	faults := slices.Clone(e.faultEvents)
	e.faultMu.Unlock()

	sched := Schedule{
		Seed:        e.curSeed,
		InputSeed:   e.curInputSeed,
		Choices:     slices.Clone(e.choices),
		MapSeeds:    slices.Clone(e.mapSeeds),
		FaultEvents: faults,
	}

	if e.cfg.EnableDPOR && e.dporHasNext {
		// Trim stack to actual DPOR depth of this run.
		if e.dporDepth < len(e.dporStack) {
			e.dporStack = e.dporStack[:e.dporDepth]
		}
		// Mark the leaf's chosen gid as done and backtrack up the stack.
		e.dporHasNext = false
		for len(e.dporStack) > 0 {
			top := e.dporStack[len(e.dporStack)-1]
			top.done[top.chosen] = true
			delete(top.backtrack, top.chosen)

			// Pick smallest unexplored GID in top.backtrack.
			var nextGID uint64
			for g := range top.backtrack {
				if !top.done[g] && !top.sleep[g] {
					if nextGID == 0 || g < nextGID {
						nextGID = g
					}
				}
			}
			if nextGID != 0 {
				// Build prefix for next schedule: 0..len-2 chosen, len-1 -> nextGID.
				e.dporPrefix = e.dporPrefix[:0]
				for i := 0; i < len(e.dporStack)-1; i++ {
					e.dporPrefix = append(e.dporPrefix, e.dporStack[i].chosen)
				}
				e.dporPrefix = append(e.dporPrefix, nextGID)
				e.dporHasNext = true
				break
			}
			// No more backtrack choices at this level; pop.
			e.dporStack = e.dporStack[:len(e.dporStack)-1]
		}
		if !e.dporHasNext {
			e.dporExhausted = true
		}
	}

	return sched
}
