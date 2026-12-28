//go:build verify

package syncbugs

import verify "github.com/mtaufen/go-verify"

// VerifySyncDataStructures verifies race-freedom, deadlock-freedom, and
// balance conservation across Once, RWMutex, Mutex, Cond, WaitGroup, and select.
func VerifySyncDataStructures(v *verify.V) {
	v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
		r.Requires(verify.NeverPanics())
		r.Requires(verify.RaceFree())
		total := RunConcurrentWorkload()
		r.Assert(total == 200)
	})
}

// VerifyTransferLedger verifies deadlock-freedom and balance conservation under
// concurrent bidirectional transfers.
func VerifyTransferLedger(v *verify.V) {
	v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
		r.Requires(verify.NeverPanics())
		r.Requires(verify.RaceFree())
		ledger := NewTransferLedger(100, 100)
		done := make(chan struct{}, 2)
		go func() {
			ledger.TransferAToB(15)
			done <- struct{}{}
		}()
		go func() {
			ledger.TransferBToA(10)
			done <- struct{}{}
		}()
		<-done
		<-done
		r.Assert(ledger.Total() == 200)
	})
}
