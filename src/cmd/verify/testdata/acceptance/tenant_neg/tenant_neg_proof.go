//go:build verify

package tenant_neg

import "github.com/mtaufen/go-verify/proof"

// ProofVerifyTenantIsolationNeg attempts to prove VerifyTenantIsolationNeg;
// cmd/verify must still reject it with a Trap #8 Refinement Paradox diagnostic
// because VerifyTenantIsolationNeg relies on a 1-trace AssumeContract.
func ProofVerifyTenantIsolationNeg(b *proof.Builder) error {
	pTerm, err := b.TargetProgram()
	if err != nil {
		return err
	}
	prop, err := b.ObligationProp("VerifyTenantIsolationNeg")
	if err != nil {
		return err
	}
	prf := proof.App(proof.Const("Rel.ApplyRelContract"), pTerm)
	b.AddTheorem("VerifyTenantIsolationNeg", prop, prf)
	return nil
}
