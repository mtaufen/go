package checkrt

import (
	"fmt"
	"slices"
	"sync"

	verify "github.com/mtaufen/go-verify"
)

type livenessStep struct {
	fingerprint uint64
	stepNum     int
	goalHolds   bool
	readyGIDs   []uint64
	currentGID  uint64
}

// LivenessMonitor tracks temporal predicates (Eventually, LeadsTo, Always,
// Until, Within) across StepState checkpoints and detects repeating state
// cycles (lassos: stem + cycle) where a liveness goal is never satisfied.
type LivenessMonitor struct {
	mu       sync.Mutex
	pred     verify.Pred
	meta     verify.PredMeta
	fairness verify.Fairness

	steps []livenessStep
	seen  map[uint64][]int

	goalEverHeld  bool
	triggerActive bool // for LeadsTo(p, q)
	untilDone     bool // for Until(p, q)

	violated      bool
	violationKind string
	violationMsg  string
}

// NewLivenessMonitor constructs a LivenessMonitor for pred under fairness.
func NewLivenessMonitor(pred verify.Pred, fairness verify.Fairness) *LivenessMonitor {
	return &LivenessMonitor{
		pred:     pred,
		meta:     verify.InspectPred(pred),
		fairness: fairness,
		seen:     make(map[uint64][]int),
	}
}

func evalLeafPred(p verify.Pred, run *verify.Run) bool {
	if p == nil {
		return true
	}
	meta := verify.InspectPred(p)
	switch meta.Kind {
	case verify.PredCustom:
		return p(run)
	case verify.PredEventually, verify.PredAlways, verify.PredWithin:
		if len(meta.Children) > 0 && meta.Children[0] != nil {
			return evalLeafPred(meta.Children[0], run)
		}
		return true
	case verify.PredNeverPanics, verify.PredRaceFree:
		return true
	default:
		return true
	}
}

func computeStateFingerprint(userHash uint64, sched *Scheduler, obsHash uint64, disk *VirtualDisk, vnet *VirtualNetwork) uint64 {
	const (
		offset64 = 14695981039346656037
		prime64  = 1099511628211
	)
	h := uint64(offset64)
	mix := func(v uint64) {
		h ^= v
		h *= prime64
	}
	mix(userHash)
	if sched != nil {
		mix(sched.SnapshotStateHash())
	}
	mix(obsHash)
	if disk != nil {
		mix(disk.StateHash())
	}
	if vnet != nil {
		mix(vnet.StateHash())
	}
	return h
}

// OnStepState evaluates the monitored temporal predicate at a StepState
// boundary, records the canonical state fingerprint, and checks for immediate
// safety violations (Always/Until/Within) or repeating lasso cycles.
func (lm *LivenessMonitor) OnStepState(run *verify.Run, userHash uint64, sched *Scheduler, obsHash uint64, disk *VirtualDisk, vnet *VirtualNetwork) (failed bool, kind, msg string) {
	if lm == nil || lm.pred == nil {
		return false, "", ""
	}

	// Evaluate user predicate closures outside lm.mu so closures can safely
	// read run state or metrics without deadlocking.
	var pVal, qVal bool
	switch lm.meta.Kind {
	case verify.PredCustom:
		pVal = lm.pred(run)
	case verify.PredEventually, verify.PredAlways, verify.PredWithin:
		if len(lm.meta.Children) > 0 && lm.meta.Children[0] != nil {
			pVal = evalLeafPred(lm.meta.Children[0], run)
		} else {
			pVal = true
		}
	case verify.PredLeadsTo, verify.PredUntil:
		if len(lm.meta.Children) > 0 && lm.meta.Children[0] != nil {
			pVal = evalLeafPred(lm.meta.Children[0], run)
		}
		if len(lm.meta.Children) > 1 && lm.meta.Children[1] != nil {
			qVal = evalLeafPred(lm.meta.Children[1], run)
		}
	case verify.PredNeverPanics, verify.PredRaceFree:
		return false, "", ""
	}

	if enterHook() {
		defer exitHook()
	}

	fp := computeStateFingerprint(userHash, sched, obsHash, disk, vnet)
	var ready []uint64
	var stepNum int
	if sched != nil {
		ready = sched.RunnableGIDs()
		stepNum = sched.Steps()
	}
	curGID, _ := currentTrackedGID()

	lm.mu.Lock()
	defer lm.mu.Unlock()

	if lm.violated {
		return true, lm.violationKind, lm.violationMsg
	}

	goalHoldsNow := false
	needsLivenessGoal := false

	switch lm.meta.Kind {
	case verify.PredCustom, verify.PredEventually:
		needsLivenessGoal = true
		if pVal {
			lm.goalEverHeld = true
			goalHoldsNow = true
		}
	case verify.PredAlways:
		if !pVal {
			lm.violated = true
			lm.violationKind = "liveness_failed"
			lm.violationMsg = fmt.Sprintf("Always predicate violated at step %d", len(lm.steps))
			return true, lm.violationKind, lm.violationMsg
		}
		goalHoldsNow = true
	case verify.PredLeadsTo:
		needsLivenessGoal = true
		if pVal && !qVal {
			lm.triggerActive = true
		}
		if qVal {
			lm.triggerActive = false
			lm.goalEverHeld = true
			goalHoldsNow = true
		}
	case verify.PredUntil:
		needsLivenessGoal = true
		if !lm.untilDone {
			if qVal {
				lm.untilDone = true
				lm.goalEverHeld = true
				goalHoldsNow = true
			} else if !pVal {
				lm.violated = true
				lm.violationKind = "liveness_failed"
				lm.violationMsg = fmt.Sprintf("Until invariant p violated before q held at step %d", len(lm.steps))
				return true, lm.violationKind, lm.violationMsg
			}
		} else {
			goalHoldsNow = true
		}
	case verify.PredWithin:
		needsLivenessGoal = true
		// Use whichever step counter is larger: scheduler steps or StepState count.
		effectiveStep := stepNum
		if len(lm.steps) > effectiveStep {
			effectiveStep = len(lm.steps)
		}
		if pVal && (lm.meta.Steps <= 0 || effectiveStep <= lm.meta.Steps) {
			lm.goalEverHeld = true
			goalHoldsNow = true
		} else if !lm.goalEverHeld && lm.meta.Steps > 0 && effectiveStep > lm.meta.Steps {
			lm.violated = true
			lm.violationKind = "liveness_failed"
			lm.violationMsg = fmt.Sprintf("Within(%d) predicate did not hold within step bound (step=%d)", lm.meta.Steps, effectiveStep)
			return true, lm.violationKind, lm.violationMsg
		}
	}

	curIdx := len(lm.steps)
	lm.steps = append(lm.steps, livenessStep{
		fingerprint: fp,
		stepNum:     stepNum,
		goalHolds:   goalHoldsNow,
		readyGIDs:   ready,
		currentGID:  curGID,
	})

	prevIndices := lm.seen[fp]
	lm.seen[fp] = append(prevIndices, curIdx)

	if needsLivenessGoal && len(prevIndices) > 0 {
		// Determine whether the liveness obligation is currently unsatisfied.
		unsatisfied := false
		switch lm.meta.Kind {
		case verify.PredCustom, verify.PredEventually, verify.PredWithin:
			unsatisfied = !lm.goalEverHeld
		case verify.PredLeadsTo:
			unsatisfied = lm.triggerActive
		case verify.PredUntil:
			unsatisfied = !lm.untilDone
		}

		if unsatisfied {
			stemIdx := prevIndices[len(prevIndices)-1]
			// Check that the goal never held anywhere along [stemIdx..curIdx].
			goalHeldInCycle := false
			for i := stemIdx; i <= curIdx; i++ {
				if lm.steps[i].goalHolds {
					goalHeldInCycle = true
					break
				}
			}
			if !goalHeldInCycle && lm.cycleRespectsFairnessLocked(stemIdx, curIdx, len(prevIndices)) {
				cycleLen := curIdx - stemIdx
				lm.violated = true
				lm.violationKind = "lasso"
				lm.violationMsg = fmt.Sprintf("lasso cycle detected (stem=%d, cycle=%d): %s goal never satisfied along repeating cycle", stemIdx, cycleLen, lm.meta.Kind.String())
				return true, lm.violationKind, lm.violationMsg
			}
		}
	}

	return false, "", ""
}

func (lm *LivenessMonitor) cycleRespectsFairnessLocked(stemIdx, curIdx, repeatCount int) bool {
	stemReady := lm.steps[stemIdx].readyGIDs
	// Deterministic single-goroutine cycle: always a genuine lasso.
	if len(stemReady) <= 1 {
		return true
	}
	// Under NoFairness, any repeating state cycle is a valid counterexample.
	if lm.fairness == verify.NoFairness {
		return true
	}
	// Under WeakFair / StrongFair, require that every goroutine runnable at
	// stemIdx executed at least one step in the cycle [stemIdx..curIdx], OR
	// that the same state repeated >= 3 times without making progress.
	stepped := make(map[uint64]bool)
	for i := stemIdx; i <= curIdx; i++ {
		if lm.steps[i].currentGID != 0 {
			stepped[lm.steps[i].currentGID] = true
		}
	}
	allStepped := true
	for _, gid := range stemReady {
		if !stepped[gid] {
			allStepped = false
			break
		}
	}
	if allStepped {
		return true
	}
	// If the exact same ready set repeated >= 3 times, treat as bounded livelock.
	return repeatCount >= 3 && slices.Equal(stemReady, lm.steps[curIdx].readyGIDs)
}

// Finalize evaluates the monitored temporal predicate at the end of a finite
// execution trace.
func (lm *LivenessMonitor) Finalize(run *verify.Run, totalSteps int) (failed bool, kind, msg string) {
	if lm == nil || lm.pred == nil {
		return false, "", ""
	}

	entered := enterHook()
	lm.mu.Lock()
	if lm.violated {
		k, m := lm.violationKind, lm.violationMsg
		lm.mu.Unlock()
		if entered {
			exitHook()
		}
		return true, k, m
	}
	hasSteps := len(lm.steps) > 0
	meta := lm.meta
	goalEverHeld := lm.goalEverHeld
	triggerActive := lm.triggerActive
	untilDone := lm.untilDone
	lm.mu.Unlock()
	if entered {
		exitHook()
	}

	// Evaluate final state outside lm.mu.
	switch meta.Kind {
	case verify.PredCustom:
		if goalEverHeld || lm.pred(run) {
			return false, "", ""
		}
		return true, "liveness_failed", "Eventually predicate did not hold within bounded execution"
	case verify.PredEventually:
		if goalEverHeld {
			return false, "", ""
		}
		if len(meta.Children) > 0 && meta.Children[0] != nil && evalLeafPred(meta.Children[0], run) {
			return false, "", ""
		}
		return true, "liveness_failed", "Eventually predicate did not hold within bounded execution"
	case verify.PredAlways:
		if len(meta.Children) > 0 && meta.Children[0] != nil && !evalLeafPred(meta.Children[0], run) {
			return true, "liveness_failed", "Always predicate did not hold at final state"
		}
		return false, "", ""
	case verify.PredLeadsTo:
		if !hasSteps {
			pVal := len(meta.Children) > 0 && meta.Children[0] != nil && evalLeafPred(meta.Children[0], run)
			qVal := len(meta.Children) > 1 && meta.Children[1] != nil && evalLeafPred(meta.Children[1], run)
			if pVal && !qVal {
				return true, "liveness_failed", "LeadsTo trigger held without goal ever holding"
			}
			return false, "", ""
		}
		if triggerActive {
			qVal := len(meta.Children) > 1 && meta.Children[1] != nil && evalLeafPred(meta.Children[1], run)
			if !qVal {
				return true, "liveness_failed", "LeadsTo trigger held without goal ever holding"
			}
		}
		return false, "", ""
	case verify.PredUntil:
		if untilDone {
			return false, "", ""
		}
		qVal := len(meta.Children) > 1 && meta.Children[1] != nil && evalLeafPred(meta.Children[1], run)
		if qVal {
			return false, "", ""
		}
		return true, "liveness_failed", "Until goal q never held within bounded execution"
	case verify.PredWithin:
		if goalEverHeld {
			return false, "", ""
		}
		if meta.Steps > 0 && totalSteps > meta.Steps {
			return true, "liveness_failed", fmt.Sprintf("Within(%d) predicate exceeded step bound (steps=%d)", meta.Steps, totalSteps)
		}
		if len(meta.Children) > 0 && meta.Children[0] != nil && !evalLeafPred(meta.Children[0], run) {
			return true, "liveness_failed", fmt.Sprintf("Within(%d) predicate did not hold within bounded execution", meta.Steps)
		}
		return false, "", ""
	case verify.PredNeverPanics, verify.PredRaceFree:
		return false, "", ""
	default:
		return false, "", ""
	}
}
