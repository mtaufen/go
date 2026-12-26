package verify

// Safety checks a single-trace safety property for fn under env.
func (v *V) Safety(env Env, fn func(*Run)) {
	if d := v.resolveDriver(); d != nil {
		d.Check(PropSpec{Kind: PropSafety, Env: env, Fn: fn})
	}
}

// NonInterference checks a two-trace non-interference property for fn under env.
func (v *V) NonInterference(env Env, fn func(*Run)) {
	if d := v.resolveDriver(); d != nil {
		d.Check(PropSpec{Kind: PropNonInterference, Env: env, Fn: fn})
	}
}

// Eventually checks that pred eventually holds for traces of fn under env.
func (v *V) Eventually(env Env, fn func(*Run), pred Pred) {
	if d := v.resolveDriver(); d != nil {
		d.Check(PropSpec{Kind: PropEventually, Env: env, Fn: fn, Pred: pred})
	}
}

// Refines checks that implFn refines modelFn under env.
func (v *V) Refines(env Env, implFn, modelFn func(*Run)) {
	if d := v.resolveDriver(); d != nil {
		d.Check(PropSpec{Kind: PropRefines, Env: env, Fn: implFn, ModelFn: modelFn})
	}
}

// Idempotent checks that fn is idempotent under env.
func (v *V) Idempotent(env Env, fn func(*Run)) {
	if d := v.resolveDriver(); d != nil {
		d.Check(PropSpec{Kind: PropIdempotent, Env: env, Fn: fn})
	}
}

// ZeroAlloc checks that fn performs zero heap allocations under env.
func (v *V) ZeroAlloc(env Env, fn func(*Run)) {
	if d := v.resolveDriver(); d != nil {
		d.Check(PropSpec{Kind: PropZeroAlloc, Env: env, Fn: fn})
	}
}

// ConstantTime checks that fn executes with secret-independent timing/trace
// observations under env.
func (v *V) ConstantTime(env Env, fn func(*Run)) {
	if d := v.resolveDriver(); d != nil {
		d.Check(PropSpec{Kind: PropConstantTime, Env: env, Fn: fn})
	}
}
