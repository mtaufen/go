// Package verify provides the zero-dependency specification shim for Go-native
// formal verification. All runtime bodies are no-ops or lightweight data
// recorders; native semantics are recognized by cmd/verify during static
// lowering.
package verify

// V is the verification harness receiver passed to formal verification
// properties.
type V struct{}

// Run represents a single symbolic execution trace within a verification
// quantifier.
type Run struct{}

// Pred is a predicate evaluated over an execution trace.
type Pred func(*Run) bool

// ForAll quantifies universally over single traces executing fn in env.
func (*V) ForAll(env Env, fn func(*Run)) {
	_, _ = env, fn
}

// ForAll2 quantifies universally over pairs of traces executing fn in env.
func (*V) ForAll2(env Env, fn func(r1, r2 *Run)) {
	_, _ = env, fn
}

// ForAllK quantifies universally over k-tuples of traces executing fn in env.
func (*V) ForAllK(k int, env Env, fn func([]*Run)) {
	_, _, _ = k, env, fn
}

// Exists quantifies existentially over traces executing fn in env.
func (*V) Exists(env Env, fn func(*Run)) {
	_, _ = env, fn
}

// Assert states a condition that must hold at the current trace point.
func (*Run) Assert(cond bool) {
	_ = cond
}

// Observe records values into the trace observation projection.
func (*Run) Observe(vals ...any) {
	_ = vals
}

// Requires restricts quantified traces to those satisfying pred.
func (*Run) Requires(pred Pred) {
	_ = pred
}

func truePred(*Run) bool { return true }

// NeverPanics returns a trace predicate asserting the trace does not panic.
func NeverPanics() Pred { return truePred }

// RaceFree returns a trace predicate asserting the trace has no data races.
func RaceFree() Pred { return truePred }

// Always lifts p to hold at every state along a trace.
func Always(p Pred) Pred {
	_ = p
	return truePred
}

// Eventually lifts p to hold at some future state along a trace.
func Eventually(p Pred) Pred {
	_ = p
	return truePred
}

// LeadsTo asserts that whenever p holds, q eventually holds.
func LeadsTo(p, q Pred) Pred {
	_, _ = p, q
	return truePred
}

// Until asserts that p holds continuously until q holds.
func Until(p, q Pred) Pred {
	_, _ = p, q
	return truePred
}

// Within asserts that p holds within the given number of steps.
func Within(steps int, p Pred) Pred {
	_, _ = steps, p
	return truePred
}

// Declassify marks v as intentionally released across an observation boundary.
func Declassify[T any](v T) T {
	return v
}

// Assume introduces a verification assumption at the current program point.
func Assume(cond bool) {
	_ = cond
}

// Transparent directs the verifier to analyze pkgPath transparently rather
// than abstracting it behind an assumed contract.
func Transparent(pkgPath string) {
	_ = pkgPath
}
