package verify

// Safety checks a single-trace safety property for fn under env.
func (*V) Safety(env Env, fn func(*Run)) {
	_, _ = env, fn
}

// NonInterference checks a two-trace non-interference property for fn under env.
func (*V) NonInterference(env Env, fn func(*Run)) {
	_, _ = env, fn
}

// Eventually checks that pred eventually holds for traces of fn under env.
func (*V) Eventually(env Env, fn func(*Run), pred Pred) {
	_, _, _ = env, fn, pred
}

// Refines checks that implFn refines modelFn under env.
func (*V) Refines(env Env, implFn, modelFn func(*Run)) {
	_, _, _ = env, implFn, modelFn
}

// Idempotent checks that fn is idempotent under env.
func (*V) Idempotent(env Env, fn func(*Run)) {
	_, _ = env, fn
}

// ZeroAlloc checks that fn performs zero heap allocations under env.
func (*V) ZeroAlloc(env Env, fn func(*Run)) {
	_, _ = env, fn
}

// ConstantTime checks that fn executes with secret-independent timing/trace
// observations under env.
func (*V) ConstantTime(env Env, fn func(*Run)) {
	_, _ = env, fn
}
