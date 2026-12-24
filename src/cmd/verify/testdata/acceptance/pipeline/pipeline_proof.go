//go:build verify

package pipeline

import "github.com/mtaufen/go-verify/proof"

// ProofVerifyPipelineDelivers constructs the kernel-checkable DTT proof term
// discharging VerifyPipelineDelivers via Live.LeadsToWFWeak specialized to
// the embedded target pipeline program.
//
// Note: Under Concurrent(NoFairness), VerifyPipelineDelivers's proposition
// uses Fairness.noFairness and cannot be discharged by Live.LeadsToWFWeak.
func ProofVerifyPipelineDelivers(b *proof.Builder) error {
	pTerm, err := b.TargetProgram()
	if err != nil {
		return err
	}
	prop, err := b.ObligationProp("VerifyPipelineDelivers")
	if err != nil {
		return err
	}
	prf := proof.App(proof.Const("Live.LeadsToWFWeak"), pTerm)
	b.AddTheorem("VerifyPipelineDelivers", prop, prf)
	return nil
}
