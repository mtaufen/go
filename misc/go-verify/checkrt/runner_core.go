package checkrt

import (
	"fmt"
	"runtime"
	"slices"
	"sync"

	verify "github.com/mtaufen/go-verify"
)

// Runner implements verify.CheckDriver and executes Verify* functions under
// deterministic scheduling, race detection, virtual disk/network fault
// injection, cost tracking, bounded lasso liveness, and coupled k-safety.
type Runner struct {
	mu            sync.Mutex
	cfg           ExploreConfig
	currentName   string
	results       []PropertyResult
	auditResults  []AuditResult
	pendingAudits []auditSpec
	assumedFalse  bool
	activeRun     *runDriver
}

// NewRunner creates a Runner configured by cfg.
func NewRunner(cfg ExploreConfig) *Runner {
	return &Runner{cfg: cfg.normalized()}
}

// RunVerifyFunc invokes fn with a verify.V bound to r and returns the collected
// PropertyResult entries for all properties declared inside fn. Any
// AssumeContract, AssumeRelContract, or RefModel directives registered during
// fn are audited and exposed via AuditResults.
func (r *Runner) RunVerifyFunc(name string, fn func(*verify.V)) []PropertyResult {
	r.currentName = name
	r.results = nil
	r.auditResults = nil
	r.pendingAudits = nil
	r.assumedFalse = false

	prev := verify.SetCheckDriver(r)
	defer verify.SetCheckDriver(prev)

	v := verify.NewV(r)
	fn(v)

	r.mu.Lock()
	pending := slices.Clone(r.pendingAudits)
	r.mu.Unlock()

	for _, spec := range pending {
		r.auditResults = append(r.auditResults, r.runAudit(spec))
	}
	return slices.Clone(r.results)
}

// AuditResults returns the AuditResult entries collected during the most recent
// RunVerifyFunc call.
func (r *Runner) AuditResults() []AuditResult {
	return slices.Clone(r.auditResults)
}

func (r *Runner) runAudit(spec auditSpec) AuditResult {
	switch spec.kind {
	case "assume_contract":
		return AuditContract(r.cfg, spec.fn, spec.contract)
	case "assume_rel_contract":
		return AuditRelContract(r.cfg, spec.fn, spec.relContract)
	case "ref_model":
		return AuditRefModel(r.cfg, spec.fn, spec.modelFn)
	default:
		return AuditResult{
			Kind:   spec.kind,
			Status: "audit_skipped",
			Note:   fmt.Sprintf("unknown audit kind %q", spec.kind),
		}
	}
}

func (r *Runner) setActiveRun(drv *runDriver) {
	if enterHook() {
		defer exitHook()
	}
	r.mu.Lock()
	r.activeRun = drv
	r.mu.Unlock()
}

// --- verify.CheckDriver implementation ---

func (r *Runner) Assume(cond bool) {
	if !cond {
		r.assumedFalse = true
	}
}

func (r *Runner) Declassify(v any) {
	if enterHook() {
		defer exitHook()
	}
	r.mu.Lock()
	drv := r.activeRun
	r.mu.Unlock()
	if drv != nil {
		drv.recordDeclassify(v)
	}
}

func (r *Runner) AssumeContract(fn any, c verify.Contract) {
	if enterHook() {
		defer exitHook()
	}
	r.mu.Lock()
	defer r.mu.Unlock()
	r.pendingAudits = append(r.pendingAudits, auditSpec{
		kind:     "assume_contract",
		fn:       fn,
		contract: c,
	})
}

func (r *Runner) AssumeRelContract(fn any, c verify.RelContract) {
	if enterHook() {
		defer exitHook()
	}
	r.mu.Lock()
	defer r.mu.Unlock()
	r.pendingAudits = append(r.pendingAudits, auditSpec{
		kind:        "assume_rel_contract",
		fn:          fn,
		relContract: c,
	})
}

func (r *Runner) RefModel(realFn, modelFn any) {
	if enterHook() {
		defer exitHook()
	}
	r.mu.Lock()
	defer r.mu.Unlock()
	r.pendingAudits = append(r.pendingAudits, auditSpec{
		kind:    "ref_model",
		fn:      realFn,
		modelFn: modelFn,
	})
}

func (r *Runner) Check(spec verify.PropSpec) {
	propName := r.currentName
	if propName == "" {
		propName = spec.Kind.String()
	}

	if r.assumedFalse {
		r.results = append(r.results, PropertyResult{
			Name:     propName,
			PropKind: spec.Kind.String(),
			Status:   "skipped",
			Note:     "precondition Assume(false) skipped property",
		})
		return
	}

	switch spec.Kind {
	case verify.PropSafety, verify.PropForAll:
		r.results = append(r.results, r.checkSingleTrace(propName, spec))
	case verify.PropForAll2:
		r.results = append(r.results, r.checkForAll2(propName, spec))
	case verify.PropForAllK:
		r.results = append(r.results, r.checkForAllK(propName, spec))
	case verify.PropNonInterference:
		r.results = append(r.results, r.checkNonInterference(propName, spec))
	case verify.PropEventually:
		r.results = append(r.results, r.checkEventually(propName, spec))
	case verify.PropRefines:
		r.results = append(r.results, r.checkRefines(propName, spec))
	case verify.PropIdempotent:
		r.results = append(r.results, r.checkIdempotent(propName, spec))
	case verify.PropZeroAlloc:
		r.results = append(r.results, r.checkZeroAlloc(propName, spec))
	case verify.PropConstantTime:
		r.results = append(r.results, r.checkConstantTime(propName, spec))
	case verify.PropExists:
		r.results = append(r.results, PropertyResult{
			Name:     propName,
			PropKind: spec.Kind.String(),
			Status:   "skipped",
			Note:     "oracle-less Exists property requires witness search (skipped in Rung 1)",
		})
	default:
		r.results = append(r.results, PropertyResult{
			Name:     propName,
			PropKind: spec.Kind.String(),
			Status:   "skipped",
			Note:     fmt.Sprintf("property kind %s not supported", spec.Kind.String()),
		})
	}
}

// runDriver implements verify.RunDriver for a single scheduled run.
type runDriver struct {
	mu           sync.Mutex
	sched        *Scheduler
	exp          *Explorer
	env          verify.Env
	inputSeed    uint64
	ownInputPRNG *splitMix64 // non-nil for secondary coupled runs (ForAll2 / ForAllK)
	secretPRNG   *splitMix64
	replayFaults []FaultEvent

	disk        *VirtualDisk
	vnet        *VirtualNetwork
	liveness    *LivenessMonitor
	reqMonitors []*LivenessMonitor
	runRef      *verify.Run

	observations []string
	declassified []string
	stateHashes  []uint64
	reqPreds     []verify.Pred
	extraAllocs  int64
}

func newRunDriver(sched *Scheduler, exp *Explorer, env verify.Env, secretSeed uint64, replayFaults []FaultEvent) *runDriver {
	d := &runDriver{
		sched:        sched,
		exp:          exp,
		env:          env,
		inputSeed:    exp.CurrentInputSeed(),
		secretPRNG:   newSplitMix64(secretSeed),
		replayFaults: replayFaults,
	}
	if env.IsCrashable() {
		d.disk = NewVirtualDisk(env.DiskModel(), exp, exp.CurrentSeed()^0x4449534b, replayFaults)
	}
	if env.IsAdversarialNet() {
		d.vnet = NewVirtualNetwork(env.NetModel(), exp, exp.CurrentSeed()^0x4e455457, replayFaults)
		d.vnet.setScheduler(sched)
	}
	return d
}

func newCoupledRunDriver(sched *Scheduler, exp *Explorer, env verify.Env, inputSeed, secretSeed uint64) *runDriver {
	d := &runDriver{
		sched:        sched,
		exp:          exp,
		env:          env,
		inputSeed:    inputSeed,
		ownInputPRNG: newSplitMix64(inputSeed),
		secretPRNG:   newSplitMix64(secretSeed),
	}
	if env.IsCrashable() {
		d.disk = NewVirtualDisk(env.DiskModel(), nil, inputSeed^0x4449534b, nil)
	}
	if env.IsAdversarialNet() {
		d.vnet = NewVirtualNetwork(env.NetModel(), nil, inputSeed^0x4e455457, nil)
		d.vnet.setScheduler(sched)
	}
	return d
}

func (d *runDriver) Assert(cond bool) {
	if !cond {
		d.sched.FailAssertion("assertion failed")
	}
}

func (d *runDriver) Observe(vals ...any) {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()
	d.observations = append(d.observations, fmt.Sprint(vals...))
}

func (d *runDriver) recordDeclassify(v any) {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()
	d.declassified = append(d.declassified, fmt.Sprint(v))
}

func (d *runDriver) Requires(pred verify.Pred) {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()
	if pred != nil {
		d.reqPreds = append(d.reqPreds, pred)
		d.reqMonitors = append(d.reqMonitors, NewLivenessMonitor(pred, d.env.Fairness()))
	}
}

func (d *runDriver) Int(min, max int) int {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()
	if d.ownInputPRNG != nil {
		if max <= min {
			return min
		}
		span := uint64(max - min)
		return min + int(d.ownInputPRNG.Uint64()%(span+1))
	}
	return d.exp.InputInt(min, max)
}

func (d *runDriver) Bool() bool {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()
	if d.ownInputPRNG != nil {
		return d.ownInputPRNG.Uint64()&1 == 1
	}
	return d.exp.InputBool()
}

func (d *runDriver) Bytes(maxLen int) []byte {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()
	if d.ownInputPRNG != nil {
		if maxLen <= 0 {
			return nil
		}
		n := d.ownInputPRNG.Intn(maxLen + 1)
		b := make([]byte, n)
		for i := range b {
			b[i] = byte(d.ownInputPRNG.Uint64())
		}
		return b
	}
	return d.exp.InputBytes(maxLen)
}

func (d *runDriver) SecretInt(min, max int) int {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()
	if max <= min {
		return min
	}
	span := uint64(max - min)
	return min + int(d.secretPRNG.Uint64()%(span+1))
}

func (d *runDriver) SecretBytes(maxLen int) []byte {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()
	if maxLen <= 0 {
		return nil
	}
	n := d.secretPRNG.Intn(maxLen + 1)
	b := make([]byte, n)
	for i := range b {
		b[i] = byte(d.secretPRNG.Uint64())
	}
	return b
}

func (d *runDriver) Disk() verify.VirtualFS {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()
	if d.disk == nil {
		seed := uint64(0x4449534b)
		if d.exp != nil {
			seed ^= d.exp.CurrentSeed()
		}
		d.disk = NewVirtualDisk(d.env.DiskModel(), d.exp, seed, d.replayFaults)
	}
	return d.disk
}

func (d *runDriver) Net() verify.VirtualNet {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()
	if d.vnet == nil {
		seed := uint64(0x4e455457)
		if d.exp != nil {
			seed ^= d.exp.CurrentSeed()
		}
		d.vnet = NewVirtualNetwork(d.env.NetModel(), d.exp, seed, d.replayFaults)
		d.vnet.setScheduler(d.sched)
	}
	return d.vnet
}

func (d *runDriver) Metrics() verify.TraceMetrics {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	extra := d.extraAllocs
	d.mu.Unlock()

	d.sched.mu.Lock()
	defer d.sched.mu.Unlock()
	m := verify.TraceMetrics{
		Steps:  int64(d.sched.steps),
		Allocs: d.sched.allocCount + extra,
	}
	if len(d.sched.memAccesses) > 0 {
		m.MemAddrs = make([]verify.MemAccess, len(d.sched.memAccesses))
		for i, a := range d.sched.memAccesses {
			m.MemAddrs[i] = verify.MemAccess{
				Write:  a.write,
				ObjID:  a.objID,
				Offset: a.offset,
				Size:   a.size,
			}
		}
	}
	return m
}

func (d *runDriver) obsHashLocked() uint64 {
	const (
		offset64 = 14695981039346656037
		prime64  = 1099511628211
	)
	h := uint64(offset64)
	for _, s := range d.observations {
		for i := 0; i < len(s); i++ {
			h ^= uint64(s[i])
			h *= prime64
		}
		h ^= 0xff
		h *= prime64
	}
	return h
}

func (d *runDriver) StepState(hash uint64) {
	var (
		obsHash uint64
		disk    *VirtualDisk
		vnet    *VirtualNetwork
		lm      *LivenessMonitor
		reqs    []*LivenessMonitor
		run     *verify.Run
	)
	entered := enterHook()
	d.mu.Lock()
	d.stateHashes = append(d.stateHashes, hash)
	obsHash = d.obsHashLocked()
	disk = d.disk
	vnet = d.vnet
	lm = d.liveness
	if len(d.reqMonitors) > 0 {
		reqs = slices.Clone(d.reqMonitors)
	}
	run = d.runRef
	d.mu.Unlock()
	if entered {
		exitHook()
	}

	if lm != nil {
		if failed, kind, msg := lm.OnStepState(run, hash, d.sched, obsHash, disk, vnet); failed {
			d.sched.FailWithKind(kind, msg)
		}
	}
	for _, rm := range reqs {
		if failed, kind, msg := rm.OnStepState(run, hash, d.sched, obsHash, disk, vnet); failed {
			d.sched.FailWithKind(kind, msg)
		}
	}
}

func replayFaultsFromConfig(cfg ExploreConfig) []FaultEvent {
	if cfg.Replay == nil {
		return nil
	}
	if cfg.Replay.FaultEvents == nil {
		// Non-nil empty slice signals replay mode with zero faults.
		return []FaultEvent{}
	}
	return cfg.Replay.FaultEvents
}

func (r *Runner) checkSingleTrace(propName string, spec verify.PropSpec) PropertyResult {
	exp := NewExplorer(r.cfg)
	rd := NewRaceDetector()
	dirtyGlobals := false
	replayFaults := replayFaultsFromConfig(r.cfg)

	for exp.NextSchedule() {
		sched := NewScheduler(r.cfg, exp, rd)
		drv := newRunDriver(sched, exp, spec.Env, exp.CurrentInputSeed()^0xdeadbeef, replayFaults)
		run := verify.NewRun(drv)
		drv.runRef = run

		r.setActiveRun(drv)
		fail := sched.Run(func() {
			if spec.Fn != nil {
				spec.Fn(run)
			}
		})
		r.setActiveRun(nil)
		recorded := exp.FinishSchedule()
		if sched.DirtyGlobals() {
			dirtyGlobals = true
		}

		if fail != nil {
			return PropertyResult{
				Name:         propName,
				PropKind:     spec.Kind.String(),
				Status:       "failed",
				Schedules:    exp.SchedulesRun(),
				DirtyGlobals: dirtyGlobals,
				Counterexample: &Counterexample{
					Kind:     fail.Kind,
					Message:  fail.Message,
					Property: propName,
					Schedule: recorded,
					Trace:    sched.Trace(),
				},
			}
		}

		// Finalize any temporal predicates registered via r.Requires(...).
		for _, rm := range drv.reqMonitors {
			if failed, kind, msg := rm.Finalize(run, sched.Steps()); failed {
				return PropertyResult{
					Name:         propName,
					PropKind:     spec.Kind.String(),
					Status:       "failed",
					Schedules:    exp.SchedulesRun(),
					DirtyGlobals: dirtyGlobals,
					Counterexample: &Counterexample{
						Kind:     kind,
						Message:  msg,
						Property: propName,
						Schedule: recorded,
						Trace:    sched.Trace(),
					},
				}
			}
		}
	}

	return PropertyResult{
		Name:         propName,
		PropKind:     spec.Kind.String(),
		Status:       "checked",
		Schedules:    exp.SchedulesRun(),
		DirtyGlobals: dirtyGlobals,
	}
}

func (r *Runner) checkForAll2(propName string, spec verify.PropSpec) PropertyResult {
	exp := NewExplorer(r.cfg)
	rd := NewRaceDetector()
	dirtyGlobals := false
	replayFaults := replayFaultsFromConfig(r.cfg)

	for exp.NextSchedule() {
		sched := NewScheduler(r.cfg, exp, rd)
		drv1 := newRunDriver(sched, exp, spec.Env, exp.CurrentInputSeed()^0x1111111111111111, replayFaults)
		seed2 := exp.CurrentInputSeed() ^ 0x5555555555555555
		drv2 := newCoupledRunDriver(sched, exp, spec.Env, seed2, seed2^0x2222222222222222)
		run1 := verify.NewRun(drv1)
		run2 := verify.NewRun(drv2)
		drv1.runRef = run1
		drv2.runRef = run2

		r.setActiveRun(drv1)
		fail := sched.Run(func() {
			if spec.Fn2 != nil {
				spec.Fn2(run1, run2)
			}
		})
		r.setActiveRun(nil)
		recorded := exp.FinishSchedule()
		if sched.DirtyGlobals() {
			dirtyGlobals = true
		}

		if fail != nil {
			return PropertyResult{
				Name:         propName,
				PropKind:     spec.Kind.String(),
				Status:       "failed",
				Schedules:    exp.SchedulesRun(),
				DirtyGlobals: dirtyGlobals,
				Counterexample: &Counterexample{
					Kind:     fail.Kind,
					Message:  fail.Message,
					Property: propName,
					Schedule: recorded,
					Trace:    sched.Trace(),
					SecondRun: &RunSummary{
						Seed:         recorded.Seed,
						InputSeed:    drv2.inputSeed,
						Steps:        sched.Steps(),
						Observations: slices.Clone(drv2.observations),
					},
				},
			}
		}
	}

	return PropertyResult{
		Name:         propName,
		PropKind:     spec.Kind.String(),
		Status:       "checked",
		Schedules:    exp.SchedulesRun(),
		DirtyGlobals: dirtyGlobals,
	}
}

func (r *Runner) checkForAllK(propName string, spec verify.PropSpec) PropertyResult {
	if spec.K <= 0 {
		return PropertyResult{
			Name:     propName,
			PropKind: spec.Kind.String(),
			Status:   "skipped",
			Note:     fmt.Sprintf("ForAllK requires k > 0 (got %d)", spec.K),
		}
	}

	exp := NewExplorer(r.cfg)
	rd := NewRaceDetector()
	dirtyGlobals := false
	replayFaults := replayFaultsFromConfig(r.cfg)

	for exp.NextSchedule() {
		sched := NewScheduler(r.cfg, exp, rd)
		drvs := make([]*runDriver, spec.K)
		runs := make([]*verify.Run, spec.K)
		drvs[0] = newRunDriver(sched, exp, spec.Env, exp.CurrentInputSeed()^0x1111111111111111, replayFaults)
		runs[0] = verify.NewRun(drvs[0])
		drvs[0].runRef = runs[0]
		for i := 1; i < spec.K; i++ {
			inSeed := exp.CurrentInputSeed() ^ (uint64(i+1) * 0x9e3779b97f4a7c15)
			drvs[i] = newCoupledRunDriver(sched, exp, spec.Env, inSeed, inSeed^0x2222222222222222)
			runs[i] = verify.NewRun(drvs[i])
			drvs[i].runRef = runs[i]
		}

		r.setActiveRun(drvs[0])
		fail := sched.Run(func() {
			if spec.FnK != nil {
				spec.FnK(runs)
			}
		})
		r.setActiveRun(nil)
		recorded := exp.FinishSchedule()
		if sched.DirtyGlobals() {
			dirtyGlobals = true
		}

		if fail != nil {
			var second *RunSummary
			if len(drvs) >= 2 {
				second = &RunSummary{
					Seed:         recorded.Seed,
					InputSeed:    drvs[1].inputSeed,
					Steps:        sched.Steps(),
					Observations: slices.Clone(drvs[1].observations),
				}
			}
			return PropertyResult{
				Name:         propName,
				PropKind:     spec.Kind.String(),
				Status:       "failed",
				Schedules:    exp.SchedulesRun(),
				DirtyGlobals: dirtyGlobals,
				Counterexample: &Counterexample{
					Kind:      fail.Kind,
					Message:   fail.Message,
					Property:  propName,
					Schedule:  recorded,
					Trace:     sched.Trace(),
					SecondRun: second,
				},
			}
		}
	}

	return PropertyResult{
		Name:         propName,
		PropKind:     spec.Kind.String(),
		Status:       "checked",
		Schedules:    exp.SchedulesRun(),
		DirtyGlobals: dirtyGlobals,
	}
}

func (r *Runner) checkNonInterference(propName string, spec verify.PropSpec) PropertyResult {
	exp := NewExplorer(r.cfg)
	rd := NewRaceDetector()
	dirtyGlobals := false
	replayFaults := replayFaultsFromConfig(r.cfg)

	for exp.NextSchedule() {
		// Run 1 with secret seed A.
		sched1 := NewScheduler(r.cfg, exp, rd)
		drv1 := newRunDriver(sched1, exp, spec.Env, exp.CurrentInputSeed()^0x1111111111111111, replayFaults)
		run1 := verify.NewRun(drv1)
		drv1.runRef = run1

		r.setActiveRun(drv1)
		fail1 := sched1.Run(func() {
			if spec.Fn != nil {
				spec.Fn(run1)
			}
		})
		r.setActiveRun(nil)
		rec1 := exp.FinishSchedule()
		if sched1.DirtyGlobals() {
			dirtyGlobals = true
		}
		if fail1 != nil {
			return PropertyResult{
				Name:         propName,
				PropKind:     spec.Kind.String(),
				Status:       "failed",
				Schedules:    exp.SchedulesRun(),
				DirtyGlobals: dirtyGlobals,
				Counterexample: &Counterexample{
					Kind:     fail1.Kind,
					Message:  fail1.Message,
					Property: propName,
					Schedule: rec1,
					Trace:    sched1.Trace(),
				},
			}
		}

		// Run 2 replays the exact same public inputs & schedule with a different secret seed B.
		replayCfg := r.cfg
		replayCfg.Replay = &rec1
		replayCfg.MaxSchedules = 1
		exp2 := NewExplorer(replayCfg)
		exp2.NextSchedule()
		sched2 := NewScheduler(replayCfg, exp2, rd)
		drv2 := newRunDriver(sched2, exp2, spec.Env, exp.CurrentInputSeed()^0x2222222222222222, replayFaultsFromConfig(replayCfg))
		run2 := verify.NewRun(drv2)
		drv2.runRef = run2

		r.setActiveRun(drv2)
		fail2 := sched2.Run(func() {
			if spec.Fn != nil {
				spec.Fn(run2)
			}
		})
		r.setActiveRun(nil)
		exp2.FinishSchedule()
		if sched2.DirtyGlobals() {
			dirtyGlobals = true
		}
		if fail2 != nil {
			return PropertyResult{
				Name:         propName,
				PropKind:     spec.Kind.String(),
				Status:       "failed",
				Schedules:    exp.SchedulesRun(),
				DirtyGlobals: dirtyGlobals,
				Counterexample: &Counterexample{
					Kind:     fail2.Kind,
					Message:  fail2.Message,
					Property: propName,
					Schedule: rec1,
					Trace:    sched2.Trace(),
				},
			}
		}

		// Delimited non-interference: if explicitly declassified values match
		// between Run 1 and Run 2, their public observations must match.
		if slices.Equal(drv1.declassified, drv2.declassified) && !slices.Equal(drv1.observations, drv2.observations) {
			return PropertyResult{
				Name:         propName,
				PropKind:     spec.Kind.String(),
				Status:       "failed",
				Schedules:    exp.SchedulesRun(),
				DirtyGlobals: dirtyGlobals,
				Counterexample: &Counterexample{
					Kind:     "non_interference",
					Message:  fmt.Sprintf("public observations diverged under different secrets: %v vs %v", drv1.observations, drv2.observations),
					Property: propName,
					Schedule: rec1,
					Trace:    sched1.Trace(),
					SecondRun: &RunSummary{
						Seed:         rec1.Seed,
						InputSeed:    rec1.InputSeed,
						Steps:        sched2.Steps(),
						Observations: drv2.observations,
						Trace:        sched2.Trace(),
					},
				},
			}
		}
	}

	return PropertyResult{
		Name:         propName,
		PropKind:     spec.Kind.String(),
		Status:       "checked",
		Schedules:    exp.SchedulesRun(),
		DirtyGlobals: dirtyGlobals,
	}
}

func (r *Runner) checkEventually(propName string, spec verify.PropSpec) PropertyResult {
	exp := NewExplorer(r.cfg)
	rd := NewRaceDetector()
	dirtyGlobals := false
	replayFaults := replayFaultsFromConfig(r.cfg)

	for exp.NextSchedule() {
		sched := NewScheduler(r.cfg, exp, rd)
		drv := newRunDriver(sched, exp, spec.Env, exp.CurrentInputSeed()^0x3333333333333333, replayFaults)
		if spec.Pred != nil {
			drv.liveness = NewLivenessMonitor(spec.Pred, spec.Env.Fairness())
		}
		run := verify.NewRun(drv)
		drv.runRef = run

		r.setActiveRun(drv)
		fail := sched.Run(func() {
			if spec.Fn != nil {
				spec.Fn(run)
			}
		})
		r.setActiveRun(nil)
		rec := exp.FinishSchedule()
		if sched.DirtyGlobals() {
			dirtyGlobals = true
		}
		if fail != nil {
			return PropertyResult{
				Name:         propName,
				PropKind:     spec.Kind.String(),
				Status:       "failed",
				Schedules:    exp.SchedulesRun(),
				Bounded:      true,
				DirtyGlobals: dirtyGlobals,
				Counterexample: &Counterexample{
					Kind:     fail.Kind,
					Message:  fail.Message,
					Property: propName,
					Schedule: rec,
					Trace:    sched.Trace(),
				},
			}
		}

		if drv.liveness != nil {
			if failed, kind, msg := drv.liveness.Finalize(run, sched.Steps()); failed {
				return PropertyResult{
					Name:         propName,
					PropKind:     spec.Kind.String(),
					Status:       "failed",
					Schedules:    exp.SchedulesRun(),
					Bounded:      true,
					DirtyGlobals: dirtyGlobals,
					Counterexample: &Counterexample{
						Kind:     kind,
						Message:  msg,
						Property: propName,
						Schedule: rec,
						Trace:    sched.Trace(),
					},
				}
			}
		}
	}

	return PropertyResult{
		Name:         propName,
		PropKind:     spec.Kind.String(),
		Status:       "bounded_check",
		Schedules:    exp.SchedulesRun(),
		Bounded:      true,
		Note:         fmt.Sprintf("bounded liveness check passed across %d schedules (max_steps=%d)", exp.SchedulesRun(), r.cfg.MaxSteps),
		DirtyGlobals: dirtyGlobals,
	}
}

func (r *Runner) checkRefines(propName string, spec verify.PropSpec) PropertyResult {
	exp := NewExplorer(r.cfg)
	rd := NewRaceDetector()
	dirtyGlobals := false
	replayFaults := replayFaultsFromConfig(r.cfg)

	for exp.NextSchedule() {
		// Execute implementation.
		schedImpl := NewScheduler(r.cfg, exp, rd)
		drvImpl := newRunDriver(schedImpl, exp, spec.Env, exp.CurrentInputSeed()^0x4444444444444444, replayFaults)
		runImpl := verify.NewRun(drvImpl)
		drvImpl.runRef = runImpl

		r.setActiveRun(drvImpl)
		failImpl := schedImpl.Run(func() {
			if spec.Fn != nil {
				spec.Fn(runImpl)
			}
		})
		r.setActiveRun(nil)
		rec := exp.FinishSchedule()
		if schedImpl.DirtyGlobals() {
			dirtyGlobals = true
		}
		if failImpl != nil {
			return PropertyResult{
				Name:         propName,
				PropKind:     spec.Kind.String(),
				Status:       "failed",
				Schedules:    exp.SchedulesRun(),
				DirtyGlobals: dirtyGlobals,
				Counterexample: &Counterexample{
					Kind:     failImpl.Kind,
					Message:  failImpl.Message,
					Property: propName,
					Schedule: rec,
					Trace:    schedImpl.Trace(),
				},
			}
		}

		// Execute executable reference model with identical input seed.
		modelCfg := r.cfg
		modelCfg.Replay = &rec
		modelCfg.MaxSchedules = 1
		expModel := NewExplorer(modelCfg)
		expModel.NextSchedule()
		schedModel := NewScheduler(modelCfg, expModel, rd)
		drvModel := newRunDriver(schedModel, expModel, spec.Env, exp.CurrentInputSeed()^0x4444444444444444, replayFaultsFromConfig(modelCfg))
		runModel := verify.NewRun(drvModel)
		drvModel.runRef = runModel

		r.setActiveRun(drvModel)
		failModel := schedModel.Run(func() {
			if spec.ModelFn != nil {
				spec.ModelFn(runModel)
			}
		})
		r.setActiveRun(nil)
		expModel.FinishSchedule()
		if failModel != nil {
			return PropertyResult{
				Name:         propName,
				PropKind:     spec.Kind.String(),
				Status:       "failed",
				Schedules:    exp.SchedulesRun(),
				DirtyGlobals: dirtyGlobals,
				Counterexample: &Counterexample{
					Kind:     failModel.Kind,
					Message:  "reference model failed: " + failModel.Message,
					Property: propName,
					Schedule: rec,
					Trace:    schedModel.Trace(),
				},
			}
		}

		if !slices.Equal(drvImpl.observations, drvModel.observations) {
			return PropertyResult{
				Name:         propName,
				PropKind:     spec.Kind.String(),
				Status:       "failed",
				Schedules:    exp.SchedulesRun(),
				DirtyGlobals: dirtyGlobals,
				Counterexample: &Counterexample{
					Kind:     "refinement_failed",
					Message:  fmt.Sprintf("implementation observations %v diverged from model %v", drvImpl.observations, drvModel.observations),
					Property: propName,
					Schedule: rec,
					Trace:    schedImpl.Trace(),
					SecondRun: &RunSummary{
						Seed:         rec.Seed,
						InputSeed:    rec.InputSeed,
						Steps:        schedModel.Steps(),
						Observations: drvModel.observations,
						Trace:        schedModel.Trace(),
					},
				},
			}
		}
	}

	return PropertyResult{
		Name:         propName,
		PropKind:     spec.Kind.String(),
		Status:       "checked",
		Schedules:    exp.SchedulesRun(),
		DirtyGlobals: dirtyGlobals,
	}
}

func (r *Runner) checkIdempotent(propName string, spec verify.PropSpec) PropertyResult {
	exp := NewExplorer(r.cfg)
	rd := NewRaceDetector()
	dirtyGlobals := false
	replayFaults := replayFaultsFromConfig(r.cfg)

	for exp.NextSchedule() {
		// Invocation 1: apply operation once.
		sched1 := NewScheduler(r.cfg, exp, rd)
		drv1 := newRunDriver(sched1, exp, spec.Env, exp.CurrentInputSeed()^0x6666666666666666, replayFaults)
		run1 := verify.NewRun(drv1)
		drv1.runRef = run1

		r.setActiveRun(drv1)
		fail1 := sched1.Run(func() {
			if spec.Fn != nil {
				spec.Fn(run1)
			}
		})
		r.setActiveRun(nil)
		rec1 := exp.FinishSchedule()
		if sched1.DirtyGlobals() {
			dirtyGlobals = true
		}
		if fail1 != nil {
			return PropertyResult{
				Name:         propName,
				PropKind:     spec.Kind.String(),
				Status:       "failed",
				Schedules:    exp.SchedulesRun(),
				DirtyGlobals: dirtyGlobals,
				Counterexample: &Counterexample{
					Kind:     fail1.Kind,
					Message:  fail1.Message,
					Property: propName,
					Schedule: rec1,
					Trace:    sched1.Trace(),
				},
			}
		}

		// Invocation 2: apply the same operation a second time with identical
		// inputs on the same virtual disk/net & closure state.
		replayCfg := r.cfg
		replayCfg.Replay = &rec1
		replayCfg.MaxSchedules = 1
		exp2 := NewExplorer(replayCfg)
		exp2.NextSchedule()
		sched2 := NewScheduler(replayCfg, exp2, rd)
		drv2 := newRunDriver(sched2, exp2, spec.Env, exp.CurrentInputSeed()^0x6666666666666666, replayFaultsFromConfig(replayCfg))
		// Share disk/net state from invocation 1 so f(f(state, x), x) == f(state, x) is tested.
		if drv1.disk != nil {
			drv1.disk.setExplorer(exp2)
			drv2.disk = drv1.disk
		}
		if drv1.vnet != nil {
			drv1.vnet.setExplorer(exp2)
			drv1.vnet.setScheduler(sched2)
			drv2.vnet = drv1.vnet
		}
		run2 := verify.NewRun(drv2)
		drv2.runRef = run2

		r.setActiveRun(drv2)
		fail2 := sched2.Run(func() {
			if spec.Fn != nil {
				spec.Fn(run2)
			}
		})
		r.setActiveRun(nil)
		exp2.FinishSchedule()
		if sched2.DirtyGlobals() {
			dirtyGlobals = true
		}
		if fail2 != nil {
			return PropertyResult{
				Name:         propName,
				PropKind:     spec.Kind.String(),
				Status:       "failed",
				Schedules:    exp.SchedulesRun(),
				DirtyGlobals: dirtyGlobals,
				Counterexample: &Counterexample{
					Kind:     fail2.Kind,
					Message:  fail2.Message,
					Property: propName,
					Schedule: rec1,
					Trace:    sched2.Trace(),
				},
			}
		}

		if !slices.Equal(drv1.observations, drv2.observations) {
			return PropertyResult{
				Name:         propName,
				PropKind:     spec.Kind.String(),
				Status:       "failed",
				Schedules:    exp.SchedulesRun(),
				DirtyGlobals: dirtyGlobals,
				Counterexample: &Counterexample{
					Kind:     "idempotence_failed",
					Message:  fmt.Sprintf("second execution diverged from first: %v vs %v", drv1.observations, drv2.observations),
					Property: propName,
					Schedule: rec1,
					Trace:    sched1.Trace(),
					SecondRun: &RunSummary{
						Seed:         rec1.Seed,
						InputSeed:    rec1.InputSeed,
						Steps:        sched2.Steps(),
						Observations: drv2.observations,
						Trace:        sched2.Trace(),
					},
				},
			}
		}
	}

	return PropertyResult{
		Name:         propName,
		PropKind:     spec.Kind.String(),
		Status:       "checked",
		Schedules:    exp.SchedulesRun(),
		DirtyGlobals: dirtyGlobals,
	}
}

func (r *Runner) checkZeroAlloc(propName string, spec verify.PropSpec) PropertyResult {
	exp := NewExplorer(r.cfg)
	rd := NewRaceDetector()
	dirtyGlobals := false
	replayFaults := replayFaultsFromConfig(r.cfg)

	for exp.NextSchedule() {
		sched := NewScheduler(r.cfg, exp, rd)
		drv := newRunDriver(sched, exp, spec.Env, exp.CurrentInputSeed()^0x7777777777777777, replayFaults)
		run := verify.NewRun(drv)
		drv.runRef = run

		var memStatsDelta int64
		r.setActiveRun(drv)
		fail := sched.Run(func() {
			if spec.Fn == nil {
				return
			}
			if !isVerifyCheckBuild() {
				prevProcs := runtime.GOMAXPROCS(1)
				defer runtime.GOMAXPROCS(prevProcs)
				var m1, m2 runtime.MemStats
				runtime.ReadMemStats(&m1)
				spec.Fn(run)
				runtime.ReadMemStats(&m2)
				if m2.Mallocs > m1.Mallocs {
					memStatsDelta = int64(m2.Mallocs - m1.Mallocs)
				}
			} else {
				spec.Fn(run)
			}
		})
		r.setActiveRun(nil)
		recorded := exp.FinishSchedule()
		if sched.DirtyGlobals() {
			dirtyGlobals = true
		}

		if fail != nil {
			return PropertyResult{
				Name:         propName,
				PropKind:     spec.Kind.String(),
				Status:       "failed",
				Schedules:    exp.SchedulesRun(),
				DirtyGlobals: dirtyGlobals,
				Counterexample: &Counterexample{
					Kind:     fail.Kind,
					Message:  fail.Message,
					Property: propName,
					Schedule: recorded,
					Trace:    sched.Trace(),
				},
			}
		}

		drv.extraAllocs = memStatsDelta
		allocs := drv.Metrics().Allocs
		if allocs > 0 {
			return PropertyResult{
				Name:         propName,
				PropKind:     spec.Kind.String(),
				Status:       "failed",
				Schedules:    exp.SchedulesRun(),
				DirtyGlobals: dirtyGlobals,
				Counterexample: &Counterexample{
					Kind:     "zero_alloc_violation",
					Message:  fmt.Sprintf("ZeroAlloc violated: observed %d heap allocation(s)", allocs),
					Property: propName,
					Schedule: recorded,
					Trace:    sched.Trace(),
				},
			}
		}
	}

	return PropertyResult{
		Name:         propName,
		PropKind:     spec.Kind.String(),
		Status:       "checked",
		Schedules:    exp.SchedulesRun(),
		DirtyGlobals: dirtyGlobals,
	}
}

func (r *Runner) checkConstantTime(propName string, spec verify.PropSpec) PropertyResult {
	exp := NewExplorer(r.cfg)
	rd := NewRaceDetector()
	dirtyGlobals := false
	replayFaults := replayFaultsFromConfig(r.cfg)

	for exp.NextSchedule() {
		// Run 1 with secret seed A.
		sched1 := NewScheduler(r.cfg, exp, rd)
		drv1 := newRunDriver(sched1, exp, spec.Env, exp.CurrentInputSeed()^0x1111111111111111, replayFaults)
		run1 := verify.NewRun(drv1)
		drv1.runRef = run1

		r.setActiveRun(drv1)
		fail1 := sched1.Run(func() {
			if spec.Fn != nil {
				spec.Fn(run1)
			}
		})
		r.setActiveRun(nil)
		rec1 := exp.FinishSchedule()
		if sched1.DirtyGlobals() {
			dirtyGlobals = true
		}
		if fail1 != nil {
			return PropertyResult{
				Name:         propName,
				PropKind:     spec.Kind.String(),
				Status:       "failed",
				Schedules:    exp.SchedulesRun(),
				DirtyGlobals: dirtyGlobals,
				Counterexample: &Counterexample{
					Kind:     fail1.Kind,
					Message:  fail1.Message,
					Property: propName,
					Schedule: rec1,
					Trace:    sched1.Trace(),
				},
			}
		}

		// Run 2 replays the exact same public inputs & schedule with distinct secret seed B.
		replayCfg := r.cfg
		replayCfg.Replay = &rec1
		replayCfg.MaxSchedules = 1
		exp2 := NewExplorer(replayCfg)
		exp2.NextSchedule()
		sched2 := NewScheduler(replayCfg, exp2, rd)
		drv2 := newRunDriver(sched2, exp2, spec.Env, exp.CurrentInputSeed()^0x2222222222222222, replayFaultsFromConfig(replayCfg))
		run2 := verify.NewRun(drv2)
		drv2.runRef = run2

		r.setActiveRun(drv2)
		fail2 := sched2.Run(func() {
			if spec.Fn != nil {
				spec.Fn(run2)
			}
		})
		r.setActiveRun(nil)
		exp2.FinishSchedule()
		if sched2.DirtyGlobals() {
			dirtyGlobals = true
		}
		if fail2 != nil {
			return PropertyResult{
				Name:         propName,
				PropKind:     spec.Kind.String(),
				Status:       "failed",
				Schedules:    exp.SchedulesRun(),
				DirtyGlobals: dirtyGlobals,
				Counterexample: &Counterexample{
					Kind:     fail2.Kind,
					Message:  fail2.Message,
					Property: propName,
					Schedule: rec1,
					Trace:    sched2.Trace(),
				},
			}
		}

		sites1 := sched1.SiteTrace()
		sites2 := sched2.SiteTrace()
		mem1 := drv1.Metrics().MemAddrs
		mem2 := drv2.Metrics().MemAddrs

		var mismatch string
		switch {
		case !slices.Equal(sites1, sites2):
			mismatch = fmt.Sprintf("control-flow branch trace diverged under different secrets (%d sites vs %d sites)", len(sites1), len(sites2))
		case !slices.Equal(mem1, mem2):
			mismatch = fmt.Sprintf("normalized memory access trace diverged under different secrets (%d accesses vs %d accesses)", len(mem1), len(mem2))
		case !slices.Equal(drv1.stateHashes, drv2.stateHashes):
			mismatch = fmt.Sprintf("step-state trace diverged under different secrets (%d states vs %d states)", len(drv1.stateHashes), len(drv2.stateHashes))
		}

		if mismatch != "" {
			return PropertyResult{
				Name:         propName,
				PropKind:     spec.Kind.String(),
				Status:       "failed",
				Schedules:    exp.SchedulesRun(),
				DirtyGlobals: dirtyGlobals,
				Counterexample: &Counterexample{
					Kind:     "constant_time_violation",
					Message:  mismatch,
					Property: propName,
					Schedule: rec1,
					Trace:    sched1.Trace(),
					SecondRun: &RunSummary{
						Seed:         rec1.Seed,
						InputSeed:    rec1.InputSeed,
						Steps:        sched2.Steps(),
						Observations: drv2.observations,
						Trace:        sched2.Trace(),
					},
				},
			}
		}
	}

	return PropertyResult{
		Name:         propName,
		PropKind:     spec.Kind.String(),
		Status:       "checked",
		Schedules:    exp.SchedulesRun(),
		DirtyGlobals: dirtyGlobals,
	}
}
