//go:build verify

package kvmap

import "github.com/mtaufen/go-verify/proof"

// ProofVerifyKVRefinesModel constructs the kernel-checkable DTT proof term
// discharging VerifyKVRefinesModel via Rel.RefinesSim specialized to the
// embedded target kvmap program.
func ProofVerifyKVRefinesModel(b *proof.Builder) error {
	pTerm, err := b.TargetProgram()
	if err != nil {
		return err
	}
	prop, err := b.ObligationProp("VerifyKVRefinesModel")
	if err != nil {
		return err
	}
	prf := proof.App(proof.Const("Rel.RefinesSim"), pTerm)
	b.AddTheorem("VerifyKVRefinesModel", prop, prf)
	return nil
}
