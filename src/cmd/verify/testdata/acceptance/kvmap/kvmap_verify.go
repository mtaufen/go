//go:build verify

package kvmap

import verify "github.com/mtaufen/go-verify"

// VerifyKVRefinesModel specifies that concurrent KVMap refines the executable
// sequential AtomicKVModel reference implementation.
func VerifyKVRefinesModel(v *verify.V) {
	verify.RefModel(RunImplScenario, RunModelScenario)
	v.Refines(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
		got, ok, n := RunImplScenario(7, 42)
		r.Observe(got, ok, n)
	}, func(r *verify.Run) {
		got, ok, n := RunModelScenario(7, 42)
		r.Observe(got, ok, n)
	})
}
