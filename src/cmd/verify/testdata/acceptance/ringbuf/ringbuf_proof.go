//go:build verify

package ringbuf

import "github.com/mtaufen/go-verify/proof"

// ProofVerifyRingBufSafety constructs the kernel-checkable DTT proof term
// discharging VerifyRingBufSafety via CSL.AdequacyInfTrace specialized to the
// embedded target ringbuf program.
func ProofVerifyRingBufSafety(b *proof.Builder) error {
	pTerm, err := b.TargetProgram()
	if err != nil {
		return err
	}
	prop, err := b.ObligationProp("VerifyRingBufSafety")
	if err != nil {
		return err
	}
	prf := proof.App(proof.Const("CSL.AdequacyInfTrace"), pTerm)
	b.AddTheorem("VerifyRingBufSafety", prop, prf)
	return nil
}
