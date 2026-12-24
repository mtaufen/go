//go:build verify

package tenant_neg

import verify "github.com/mtaufen/go-verify"

// VerifyTenantIsolationNeg intentionally pairs a 2-safety NonInterference spec
// with a 1-trace AssumeContract on externalAudit to assert Trap #8 rejection.
func VerifyTenantIsolationNeg(v *verify.V) {
	verify.AssumeContract(externalAudit, verify.Contract{
		Qualifiers: []verify.Qualifier{verify.Pure()},
		Pre:        func(secret int) bool { return secret >= 0 },
		Post:       func(secret, out int) bool { return out >= 0 },
	})
	v.NonInterference(verify.Sequential(), func(r *verify.Run) {
		rec := Record{TenantID: 2, Secret: 202, PublicID: 20}
		resp := HandleRequest(rec, Request{CallerTenant: 1, RecordIndex: 0})
		r.Observe(resp.Allowed, verify.Declassify(resp.AuditCode))
	})
}
