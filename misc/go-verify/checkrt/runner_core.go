package checkrt

import (
	"fmt"
	"slices"
	"sync"

	verify "github.com/mtaufen/go-verify"
)

// Runner implements verify.CheckDriver and executes Verify* functions under
// deterministic scheduling, race detection, and PCT/DPOR exploration.
type Runner struct {
	cfg          ExploreConfig
	currentName  string
	results      []PropertyResult
	assumedFalse bool
}

// NewRunner creates a Runner configured by cfg.
func NewRunner(cfg ExploreConfig) *Runner {
	return &Runner{cfg: cfg.normalized()}
}

// RunVerifyFunc invokes fn with a verify.V bound to r and returns the collected
// PropertyResult entries for all properties declared inside fn.
func (r *Runner) RunVerifyFunc(name string, fn func(*verify.V)) []PropertyResult {
	r.currentName = name
	r.results = nil
	r.assumedFalse = false

	prev := verify.SetCheckDriver(r)
	defer verify.SetCheckDriver(prev)

	v := verify.NewV(r)
	fn(v)
	return slices.Clone(r.results)
}

// --- verify.CheckDriver implementation ---

func (r *Runner) Assume(cond bool) {
	if !cond {
		r.assumedFalse = true
	}
}

func (r *Runner) Declassify(v any) {}

func (r *Runner) AssumeContract(fn any, c verify.Contract) {}

func (r *Runner) AssumeRelContract(fn any, c verify.RelContract) {}

func (r *Runner) RefModel(realFn, modelFn any) {}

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
	case verify.PropNonInterference:
		r.results = append(r.results, r.checkNonInterference(propName, spec))
	case verify.PropEventually:
		r.results = append(r.results, r.checkEventually(propName, spec))
	case verify.PropRefines:
		r.results = append(r.results, r.checkRefines(propName, spec))
	case verify.PropExists:
		r.results = append(r.results, PropertyResult{
			Name:     propName,
			PropKind: spec.Kind.String(),
			Status:   "skipped",
			Note:     "oracle-less Exists property requires witness search (skipped in Phase 2A Rung 1)",
		})
	default:
		r.results = append(r.results, PropertyResult{
			Name:     propName,
			PropKind: spec.Kind.String(),
			Status:   "skipped",
			Note:     fmt.Sprintf("property kind %s not yet supported in Phase 2A core runner", spec.Kind.String()),
		})
	}
}

// runDriver implements verify.RunDriver for a single scheduled run.
type runDriver struct {
	mu           sync.Mutex
	sched        *Scheduler
	exp          *Explorer
	secretPRNG   *splitMix64
	observations []string
	stateHashes  []uint64
	reqPreds     []verify.Pred
}

func newRunDriver(sched *Scheduler, exp *Explorer, secretSeed uint64) *runDriver {
	return &runDriver{
		sched:      sched,
		exp:        exp,
		secretPRNG: newSplitMix64(secretSeed),
	}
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

func (d *runDriver) Requires(pred verify.Pred) {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()
	if pred != nil {
		d.reqPreds = append(d.reqPreds, pred)
	}
}

func (d *runDriver) Int(min, max int) int {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()
	return d.exp.InputInt(min, max)
}

func (d *runDriver) Bool() bool {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()
	return d.exp.InputBool()
}

func (d *runDriver) Bytes(maxLen int) []byte {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()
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

func (d *runDriver) Disk() verify.VirtualFS { return nil }
func (d *runDriver) Net() verify.VirtualNet { return nil }

func (d *runDriver) Metrics() verify.TraceMetrics {
	if enterHook() {
		defer exitHook()
	}
	d.sched.mu.Lock()
	defer d.sched.mu.Unlock()
	m := verify.TraceMetrics{
		Steps:  int64(d.sched.steps),
		Allocs: d.sched.allocCount,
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

func (d *runDriver) StepState(hash uint64) {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()
	d.stateHashes = append(d.stateHashes, hash)
}

func (r *Runner) checkSingleTrace(propName string, spec verify.PropSpec) PropertyResult {
	exp := NewExplorer(r.cfg)
	rd := NewRaceDetector()
	dirtyGlobals := false

	for exp.NextSchedule() {
		sched := NewScheduler(r.cfg, exp, rd)
		drv := newRunDriver(sched, exp, exp.CurrentInputSeed()^0xdeadbeef)
		run := verify.NewRun(drv)

		fail := sched.Run(func() {
			if spec.Fn != nil {
				spec.Fn(run)
			}
		})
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

	for exp.NextSchedule() {
		// Run 1 with secret seed A.
		sched1 := NewScheduler(r.cfg, exp, rd)
		drv1 := newRunDriver(sched1, exp, exp.CurrentInputSeed()^0x1111111111111111)
		fail1 := sched1.Run(func() {
			if spec.Fn != nil {
				spec.Fn(verify.NewRun(drv1))
			}
		})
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
		drv2 := newRunDriver(sched2, exp2, exp.CurrentInputSeed()^0x2222222222222222)
		fail2 := sched2.Run(func() {
			if spec.Fn != nil {
				spec.Fn(verify.NewRun(drv2))
			}
		})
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

	for exp.NextSchedule() {
		sched := NewScheduler(r.cfg, exp, rd)
		drv := newRunDriver(sched, exp, exp.CurrentInputSeed()^0x3333333333333333)
		run := verify.NewRun(drv)

		fail := sched.Run(func() {
			if spec.Fn != nil {
				spec.Fn(run)
			}
		})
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

		if spec.Pred != nil {
			meta := verify.InspectPred(spec.Pred)
			holds := true
			switch meta.Kind {
			case verify.PredCustom:
				holds = spec.Pred(run)
			case verify.PredWithin:
				if meta.Steps > 0 && sched.Steps() > meta.Steps {
					holds = false
				} else if len(meta.Children) > 0 && meta.Children[0] != nil {
					holds = meta.Children[0](run)
				}
			case verify.PredEventually:
				if len(meta.Children) > 0 && meta.Children[0] != nil {
					holds = meta.Children[0](run)
				}
			}
			if !holds {
				return PropertyResult{
					Name:         propName,
					PropKind:     spec.Kind.String(),
					Status:       "failed",
					Schedules:    exp.SchedulesRun(),
					Bounded:      true,
					DirtyGlobals: dirtyGlobals,
					Counterexample: &Counterexample{
						Kind:     "liveness_failed",
						Message:  "Eventually predicate did not hold within bounded execution",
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

	for exp.NextSchedule() {
		// Execute implementation.
		schedImpl := NewScheduler(r.cfg, exp, rd)
		drvImpl := newRunDriver(schedImpl, exp, exp.CurrentInputSeed()^0x4444444444444444)
		failImpl := schedImpl.Run(func() {
			if spec.Fn != nil {
				spec.Fn(verify.NewRun(drvImpl))
			}
		})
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
		drvModel := newRunDriver(schedModel, expModel, exp.CurrentInputSeed()^0x4444444444444444)
		failModel := schedModel.Run(func() {
			if spec.ModelFn != nil {
				spec.ModelFn(verify.NewRun(drvModel))
			}
		})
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
