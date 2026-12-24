//go:build verify

package tenant

import verify "github.com/mtaufen/go-verify"

// VerifyTenantIsolation specifies 2-safety non-interference for tenant
// requests with an explicit Declassify of the public record identifier.
func VerifyTenantIsolation(v *verify.V) {
	v.NonInterference(verify.Sequential(), func(r *verify.Run) {
		s := NewStore([]Record{
			{TenantID: 1, Secret: 101, PublicID: 10},
			{TenantID: 2, Secret: 202, PublicID: 20},
		})
		resp := HandleRequest(s, Request{CallerTenant: 1, RecordIndex: 1})
		r.Observe(resp.Allowed, resp.Value, verify.Declassify(resp.PublicLen))
		r.Assert(!resp.Allowed && resp.Value == 0)
	})
}
