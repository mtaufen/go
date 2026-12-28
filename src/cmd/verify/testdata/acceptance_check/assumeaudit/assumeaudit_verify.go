//go:build verify

package assumeaudit

import verify "github.com/mtaufen/go-verify"

// VerifyAssumedContracts registers AssumeContract (Pre/Post, Pure, NoAliasRetain,
// ThreadSafe, and brownfield context.Context audit_skipped), AssumeRelContract,
// and RefModel for automatic runtime auditing in -mode=check.
func VerifyAssumedContracts(v *verify.V) {
	verify.AssumeContract(ClampPositive, verify.Contract{
		Qualifiers: []verify.Qualifier{verify.Pure()},
		Pre:        func(x int) bool { return x > -1000 && x < 1000 },
		Post:       func(x, res int) bool { return res >= 0 && (x < 0 && res == 0 || x >= 0 && res == x) },
	})

	verify.AssumeContract(ClonePayload, verify.Contract{
		Qualifiers: []verify.Qualifier{verify.NoAliasRetain()},
	})

	verify.AssumeContract(IncrementSafe, verify.Contract{
		Qualifiers: []verify.Qualifier{verify.ThreadSafe()},
	})

	verify.AssumeContract(FetchWithContext, verify.Contract{
		Qualifiers: []verify.Qualifier{verify.Pure()},
	})

	verify.AssumeRelContract(MonotonicScale, verify.RelContract{
		RelPre: func(x1, x2 int) bool {
			return x1 > -1000 && x1 < 1000 && x2 > -1000 && x2 < 1000 && x1 <= x2
		},
		RelPost: func(x1, r1, x2, r2 int) bool {
			return r1 <= r2
		},
	})

	verify.RefModel(FastSum, SpecSum)

	v.Safety(verify.Sequential(), func(r *verify.Run) {
		x := r.Int(-50, 50)
		r.Assert(ClampPositive(x) >= 0)
		r.Assert(FastSum([]int{x, 1, 2}) == SpecSum([]int{x, 1, 2}))
	})
}
