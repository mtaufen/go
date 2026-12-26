package verify

import (
	"reflect"
	"slices"
	"sync"
)

// PropKind identifies the verification property helper or quantifier invoked on V.
type PropKind int

const (
	PropForAll PropKind = iota
	PropForAll2
	PropForAllK
	PropExists
	PropSafety
	PropNonInterference
	PropEventually
	PropRefines
	PropIdempotent
	PropZeroAlloc
	PropConstantTime
)

// String returns the canonical name of k.
func (k PropKind) String() string {
	switch k {
	case PropForAll:
		return "ForAll"
	case PropForAll2:
		return "ForAll2"
	case PropForAllK:
		return "ForAllK"
	case PropExists:
		return "Exists"
	case PropSafety:
		return "Safety"
	case PropNonInterference:
		return "NonInterference"
	case PropEventually:
		return "Eventually"
	case PropRefines:
		return "Refines"
	case PropIdempotent:
		return "Idempotent"
	case PropZeroAlloc:
		return "ZeroAlloc"
	case PropConstantTime:
		return "ConstantTime"
	default:
		return "Unknown"
	}
}

// PropSpec describes a verification property invocation dispatched to a
// CheckDriver.
type PropSpec struct {
	Kind    PropKind
	Env     Env
	K       int
	Fn      func(*Run)
	Fn2     func(r1, r2 *Run)
	FnK     func([]*Run)
	ModelFn func(*Run)
	Pred    Pred
}

// PredKind identifies the structural kind of a trace predicate.
type PredKind int

const (
	PredCustom PredKind = iota
	PredNeverPanics
	PredRaceFree
	PredAlways
	PredEventually
	PredLeadsTo
	PredUntil
	PredWithin
)

// String returns the canonical name of k.
func (k PredKind) String() string {
	switch k {
	case PredCustom:
		return "Custom"
	case PredNeverPanics:
		return "NeverPanics"
	case PredRaceFree:
		return "RaceFree"
	case PredAlways:
		return "Always"
	case PredEventually:
		return "Eventually"
	case PredLeadsTo:
		return "LeadsTo"
	case PredUntil:
		return "Until"
	case PredWithin:
		return "Within"
	default:
		return "Unknown"
	}
}

// PredMeta describes the structure of a Pred constructed by verify combinators.
type PredMeta struct {
	Kind     PredKind
	Children []Pred
	Steps    int
}

type predBox struct {
	meta PredMeta
}

func (b *predBox) eval(r *Run) bool {
	if r != nil && r.predSink != nil {
		*r.predSink = PredMeta{
			Kind:     b.meta.Kind,
			Children: slices.Clone(b.meta.Children),
			Steps:    b.meta.Steps,
		}
		return true
	}
	return true
}

var combinatorPredPC = reflect.ValueOf((&predBox{}).eval).Pointer()

func makePred(meta PredMeta) Pred {
	b := &predBox{
		meta: PredMeta{
			Kind:     meta.Kind,
			Children: slices.Clone(meta.Children),
			Steps:    meta.Steps,
		},
	}
	return b.eval
}

// InspectPred returns the structural metadata for p without executing user
// predicate closures. For nil or user-defined Pred closures, Kind is PredCustom.
func InspectPred(p Pred) PredMeta {
	if p == nil {
		return PredMeta{Kind: PredCustom}
	}
	if reflect.ValueOf(p).Pointer() != combinatorPredPC {
		return PredMeta{Kind: PredCustom}
	}
	var meta PredMeta
	p(&Run{predSink: &meta})
	return meta
}

// RunDriver is the runtime backend for a single verification Run.
type RunDriver interface {
	Assert(cond bool)
	Observe(vals ...any)
	Requires(pred Pred)
	Int(min, max int) int
	Bool() bool
	Bytes(maxLen int) []byte
	SecretInt(min, max int) int
	SecretBytes(maxLen int) []byte
	Disk() VirtualFS
	Net() VirtualNet
	Metrics() TraceMetrics
	StepState(hash uint64)
}

// CheckDriver is the runtime backend for verification properties and
// package-level verification directives.
type CheckDriver interface {
	Check(spec PropSpec)
	Assume(cond bool)
	Declassify(v any)
	AssumeContract(fn any, c Contract)
	AssumeRelContract(fn any, c RelContract)
	RefModel(realFn, modelFn any)
}

var (
	driverMu     sync.RWMutex
	globalDriver CheckDriver
)

// SetCheckDriver installs d as the process-wide CheckDriver and returns the
// previously installed driver. Passing nil clears the active driver.
func SetCheckDriver(d CheckDriver) (prev CheckDriver) {
	driverMu.Lock()
	prev = globalDriver
	globalDriver = d
	driverMu.Unlock()
	return prev
}

func activeCheckDriver() CheckDriver {
	driverMu.RLock()
	d := globalDriver
	driverMu.RUnlock()
	return d
}

// NewV returns a V bound directly to driver d. If d is nil, the returned V
// falls back to the process-wide CheckDriver (if any) or no-ops.
func NewV(d CheckDriver) *V {
	return &V{driver: d}
}

// NewRun returns a Run bound directly to driver d. If d is nil, Run methods
// perform deterministic no-op defaults.
func NewRun(d RunDriver) *Run {
	return &Run{driver: d}
}
