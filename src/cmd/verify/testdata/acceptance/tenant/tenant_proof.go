//go:build verify

package tenant

import "github.com/mtaufen/go-verify/proof"

// ProofVerifyTenantIsolation constructs the kernel-checkable DTT proof term
// discharging VerifyTenantIsolation via Rel.ApplyRelContract specialized to
// the embedded target tenant program.
func ProofVerifyTenantIsolation(b *proof.Builder) error {
	pTerm, err := b.TargetProgram()
	if err != nil {
		return err
	}
	prop, err := b.ObligationProp("VerifyTenantIsolation")
	if err != nil {
		return err
	}
	prf := proof.App(proof.Const("Rel.ApplyRelContract"), pTerm)
	b.AddTheorem("VerifyTenantIsolation", prop, prf)
	return nil
}
