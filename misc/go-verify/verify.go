// Package verify provides the zero-dependency specification shim for Go-native
// formal verification. All runtime bodies are no-ops or lightweight data
// recorders; native semantics are recognized by cmd/verify during static
// lowering.
package verify

// V is the verification harness receiver passed to formal verification
// properties.
type V struct {
	driver CheckDriver
}

func (v *V) resolveDriver() CheckDriver {
	if v != nil && v.driver != nil {
		return v.driver
	}
	return activeCheckDriver()
}

// Run represents a single symbolic execution trace within a verification
// quantifier.
type Run struct {
	driver   RunDriver
	predSink *PredMeta
}

// Pred is a predicate evaluated over an execution trace.
type Pred func(*Run) bool

// ForAll quantifies universally over single traces executing fn in env.
func (v *V) ForAll(env Env, fn func(*Run)) {
	if d := v.resolveDriver(); d != nil {
		d.Check(PropSpec{Kind: PropForAll, Env: env, Fn: fn})
	}
}

// ForAll2 quantifies universally over pairs of traces executing fn in env.
func (v *V) ForAll2(env Env, fn func(r1, r2 *Run)) {
	if d := v.resolveDriver(); d != nil {
		d.Check(PropSpec{Kind: PropForAll2, Env: env, Fn2: fn})
	}
}

// ForAllK quantifies universally over k-tuples of traces executing fn in env.
func (v *V) ForAllK(k int, env Env, fn func([]*Run)) {
	if d := v.resolveDriver(); d != nil {
		d.Check(PropSpec{Kind: PropForAllK, Env: env, K: k, FnK: fn})
	}
}

// Exists quantifies existentially over traces executing fn in env.
func (v *V) Exists(env Env, fn func(*Run)) {
	if d := v.resolveDriver(); d != nil {
		d.Check(PropSpec{Kind: PropExists, Env: env, Fn: fn})
	}
}

// Assert states a condition that must hold at the current trace point.
func (r *Run) Assert(cond bool) {
	if r != nil && r.driver != nil {
		r.driver.Assert(cond)
	}
}

// Observe records values into the trace observation projection.
func (r *Run) Observe(vals ...any) {
	if r != nil && r.driver != nil {
		r.driver.Observe(vals...)
	}
}

// Requires restricts quantified traces to those satisfying pred.
func (r *Run) Requires(pred Pred) {
	if r != nil && r.driver != nil {
		r.driver.Requires(pred)
	}
}

// Int returns a public nondeterministic integer in [min, max].
// When no RunDriver is attached, it returns min.
func (r *Run) Int(min, max int) int {
	if r != nil && r.driver != nil {
		return r.driver.Int(min, max)
	}
	return min
}

// Bool returns a public nondeterministic boolean.
// When no RunDriver is attached, it returns false.
func (r *Run) Bool() bool {
	if r != nil && r.driver != nil {
		return r.driver.Bool()
	}
	return false
}

// Bytes returns a public nondeterministic byte slice of length at most maxLen.
// When no RunDriver is attached, it returns nil.
func (r *Run) Bytes(maxLen int) []byte {
	if r != nil && r.driver != nil {
		return r.driver.Bytes(maxLen)
	}
	return nil
}

// SecretInt returns a secret nondeterministic integer in [min, max].
// When no RunDriver is attached, it returns min.
func (r *Run) SecretInt(min, max int) int {
	if r != nil && r.driver != nil {
		return r.driver.SecretInt(min, max)
	}
	return min
}

// SecretBytes returns a secret nondeterministic byte slice of length at most
// maxLen. When no RunDriver is attached, it returns nil.
func (r *Run) SecretBytes(maxLen int) []byte {
	if r != nil && r.driver != nil {
		return r.driver.SecretBytes(maxLen)
	}
	return nil
}

// Disk returns the virtual filesystem for this run.
// When no RunDriver is attached (or the driver returns nil), it returns a
// no-op VirtualFS.
func (r *Run) Disk() VirtualFS {
	if r != nil && r.driver != nil {
		if d := r.driver.Disk(); d != nil {
			return d
		}
	}
	return defaultNoopFS
}

// Net returns the virtual network for this run.
// When no RunDriver is attached (or the driver returns nil), it returns a
// no-op VirtualNet.
func (r *Run) Net() VirtualNet {
	if r != nil && r.driver != nil {
		if n := r.driver.Net(); n != nil {
			return n
		}
	}
	return defaultNoopNet
}

// Metrics returns the collected trace metrics for this run.
// When no RunDriver is attached, it returns a zero TraceMetrics.
func (r *Run) Metrics() TraceMetrics {
	if r != nil && r.driver != nil {
		return r.driver.Metrics()
	}
	return TraceMetrics{}
}

// StepState reports a state hash at a trace step boundary for state-space
// deduplication and liveness checking.
func (r *Run) StepState(hash uint64) {
	if r != nil && r.driver != nil {
		r.driver.StepState(hash)
	}
}

// NeverPanics returns a trace predicate asserting the trace does not panic.
func NeverPanics() Pred {
	return makePred(PredMeta{Kind: PredNeverPanics})
}

// RaceFree returns a trace predicate asserting the trace has no data races.
func RaceFree() Pred {
	return makePred(PredMeta{Kind: PredRaceFree})
}

// Always lifts p to hold at every state along a trace.
func Always(p Pred) Pred {
	return makePred(PredMeta{Kind: PredAlways, Children: []Pred{p}})
}

// Eventually lifts p to hold at some future state along a trace.
func Eventually(p Pred) Pred {
	return makePred(PredMeta{Kind: PredEventually, Children: []Pred{p}})
}

// LeadsTo asserts that whenever p holds, q eventually holds.
func LeadsTo(p, q Pred) Pred {
	return makePred(PredMeta{Kind: PredLeadsTo, Children: []Pred{p, q}})
}

// Until asserts that p holds continuously until q holds.
func Until(p, q Pred) Pred {
	return makePred(PredMeta{Kind: PredUntil, Children: []Pred{p, q}})
}

// Within asserts that p holds within the given number of steps.
func Within(steps int, p Pred) Pred {
	return makePred(PredMeta{Kind: PredWithin, Steps: steps, Children: []Pred{p}})
}

// Declassify marks v as intentionally released across an observation boundary.
func Declassify[T any](v T) T {
	if d := activeCheckDriver(); d != nil {
		d.Declassify(v)
	}
	return v
}

// Assume introduces a verification assumption at the current program point.
func Assume(cond bool) {
	if d := activeCheckDriver(); d != nil {
		d.Assume(cond)
	}
}

// Transparent directs the verifier to analyze pkgPath transparently rather
// than abstracting it behind an assumed contract.
func Transparent(pkgPath string) {
	_ = pkgPath
}
