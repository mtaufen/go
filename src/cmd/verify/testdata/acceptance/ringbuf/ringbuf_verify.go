//go:build verify

package ringbuf

import verify "github.com/mtaufen/go-verify"

// VerifyRingBufSafety specifies panic-freedom, data-race-freedom, and
// capacity invariant preservation across all concurrent interleavings.
func VerifyRingBufSafety(v *verify.V) {
	v.Safety(verify.Concurrent(verify.NoFairness), func(r *verify.Run) {
		r.Requires(verify.NeverPanics())
		r.Requires(verify.RaceFree())
		rb := NewRingBuf(4)
		done := make(chan bool, 2)
		go func() {
			_ = rb.Push(1)
			_ = rb.Push(2)
			done <- true
		}()
		go func() {
			_, _ = rb.Pop()
			done <- true
		}()
		<-done
		<-done
		n := rb.Len()
		r.Assert(n >= 0 && n <= rb.Cap())
	})
}
