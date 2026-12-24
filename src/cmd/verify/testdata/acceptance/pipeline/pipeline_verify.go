//go:build verify

package pipeline

import verify "github.com/mtaufen/go-verify"

// VerifyPipelineDelivers specifies that under WeakFair scheduling, the
// producer/consumer channel pipeline eventually delivers all n items.
func VerifyPipelineDelivers(v *verify.V) {
	v.Eventually(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
		got := RunPipeline(3)
		r.Assert(got == 3)
	}, verify.Eventually(verify.RaceFree()))
}
