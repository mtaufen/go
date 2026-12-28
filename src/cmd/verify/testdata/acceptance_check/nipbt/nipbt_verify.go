//go:build verify

package nipbt

import verify "github.com/mtaufen/go-verify"

// VerifyNonInterferenceWithDeclassify checks that ComputePublicView only reveals
// pubID and the explicitly declassified parity bit of secretToken.
func VerifyNonInterferenceWithDeclassify(v *verify.V) {
	v.NonInterference(verify.Sequential(), func(r *verify.Run) {
		pub := r.Int(0, 20)
		sec := r.SecretInt(0, 100)
		tag, parity := ComputePublicView(pub, sec)
		r.Observe(tag, verify.Declassify(parity))
	})
}

// VerifySnapshotIdempotent checks that PutSnapshot is idempotent on repeated execution.
func VerifySnapshotIdempotent(v *verify.V) {
	v.Idempotent(verify.Crashable(verify.DiskModel{}), func(r *verify.Run) {
		val := byte(r.Int(1, 100))
		d := r.Disk()
		r.Assert(PutSnapshot(d, "snap.bin", val) == nil)
		got, err := d.ReadFile("snap.bin")
		r.Assert(err == nil)
		r.Observe(string(got))
	})
}

// VerifyStateMachineEventuallyConverges checks bounded lasso liveness for RunStateMachine.
func VerifyStateMachineEventuallyConverges(v *verify.V) {
	done := false
	v.Eventually(verify.Sequential(), func(r *verify.Run) {
		done = false
		start := r.Int(1, 5)
		done = RunStateMachine(start, func(state uint64) {
			r.StepState(state)
		})
	}, verify.Eventually(func(*verify.Run) bool { return done }))
}
