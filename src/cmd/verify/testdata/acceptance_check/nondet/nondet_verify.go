//go:build verify

package nondet

import verify "github.com/mtaufen/go-verify"

// VerifyOrderIndependence checks that map iteration order, multi-case select
// selection, and goroutine interleavings never alter the routing result.
func VerifyOrderIndependence(v *verify.V) {
	v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
		r.Requires(verify.NeverPanics())
		r.Requires(verify.RaceFree())
		got := RunRoutingPipeline()
		r.Assert(got == 45)
	})
}
