//go:build verify

package faultcost

import verify "github.com/mtaufen/go-verify"

// VerifyDiskCrashConsistency verifies that CommitRecord + Fsync persists across CrashAndRestart.
func VerifyDiskCrashConsistency(v *verify.V) {
	env := verify.Crashable(verify.CrashOnFsyncDisk())
	v.Safety(env, func(r *verify.Run) {
		d := r.Disk()
		r.Assert(CommitRecord(d, "txn-42") == nil)
		d.CrashAndRestart()
		got, ok := RecoverRecord(d)
		r.Assert(ok && got == "txn-42")
	})
}

// VerifyNetEventualDelivery verifies that DeliverWithRetry succeeds under an
// adversarial network with EventualDelivery.
func VerifyNetEventualDelivery(v *verify.V) {
	env := verify.AdversarialNet(verify.NetModel{
		Drop:             true,
		Reorder:          true,
		Duplicate:        true,
		Partition:        true,
		EventualDelivery: true,
	})
	v.Safety(env, func(r *verify.Run) {
		n := r.Net()
		ok := DeliverWithRetry(n, "client", "server", "heartbeat", 20)
		r.Assert(ok)
	})
}

// VerifyZeroAllocChecksum verifies that ChecksumNoAlloc performs zero heap allocations.
func VerifyZeroAllocChecksum(v *verify.V) {
	v.ZeroAlloc(verify.CostTracked(verify.ObserveAllocs), func(r *verify.Run) {
		a := r.Int(0, 100)
		b := r.Int(0, 100)
		c1 := ChecksumNoAlloc(a, b)
		c2 := ChecksumNoAlloc(a, b)
		r.Assert(c1 == c2)
	})
}

// VerifyConstantTimeLookup verifies that ConstantTimeLookup has secret-independent
// control flow and normalized memory access traces.
func VerifyConstantTimeLookup(v *verify.V) {
	v.ConstantTime(verify.CostTracked(verify.ObserveMemAddrs, verify.ObserveSteps), func(r *verify.Run) {
		sec := r.SecretInt(0, 7)
		got := ConstantTimeLookup(DefaultLookupTable[:], sec)
		r.Assert(got >= 11 && got <= 88)
	})
}
