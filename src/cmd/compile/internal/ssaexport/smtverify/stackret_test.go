// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package smtverify_test

import (
	"fmt"
	"strings"
	"testing"

	"cmd/compile/internal/ssaexport/smtverify"
)

const stackRetSrc = `package stackret

// Ret10 returns 10 int64 values, exceeding amd64's 9 integer ABI return
// registers so that the 10th return value (~r9) is returned on the stack (PPARAMOUT).
func Ret10(x int64) (int64, int64, int64, int64, int64, int64, int64, int64, int64, int64) {
	return x, x + 1, x + 2, x + 3, x + 4, x + 5, x + 6, x + 7, x + 8, x + 9
}
`

const stackRetMutatedSrc = `package stackret

func Ret10(x int64) (int64, int64, int64, int64, int64, int64, int64, int64, int64, int64) {
	return x, x + 1, x + 2, x + 3, x + 4, x + 5, x + 6, x + 7, x + 8, x + 10
}
`

func TestStackReturnedScalars(t *testing.T) {
	if !smtverify.HasZ3() {
		t.Skip("z3 not installed")
	}
	pkg := exportSource(t, "stackret", stackRetSrc, "")

	// Confirm the 10th result is actually stack-allocated (len(Regs) == 0).
	foundStack := false
	for _, fn := range pkg.Funcs {
		if fn.Name == "stackret.Ret10" && len(fn.Results) == 10 && len(fn.Results[9].Regs) == 0 {
			foundStack = true
		}
	}
	if !foundStack {
		t.Fatalf("expected stackret.Ret10 result[9] to be stack-allocated (len(Regs)==0)")
	}

	t.Run("All10Results_Proved", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "stackret.Ret10", smtverify.Contract{
			CheckPanicFree: true,
			Post: func(fb *smtverify.FuncBinding) string {
				x := fb.Param("x")
				var checks []string
				for i := 0; i < 10; i++ {
					checks = append(checks, fmt.Sprintf("(= %s (bvadd %s #x%016x))", fb.Result(i), x, i))
				}
				return "(and " + strings.Join(checks, " ") + ")"
			},
		})
		requireStatus(t, "Ret10_Proved", res, err, smtverify.Proved)
	})

	t.Run("Wrong10thResult_Counterexample", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "stackret.Ret10", smtverify.Contract{
			CheckPanicFree: true,
			Post: func(fb *smtverify.FuncBinding) string {
				// Wrong expectation for the stack-returned 10th result (x+10 instead of x+9).
				return fmt.Sprintf("(= %s (bvadd %s #x000000000000000a))", fb.Result(9), fb.Param("x"))
			},
		})
		requireStatus(t, "Ret10_Wrong10th", res, err, smtverify.Counterexample)
	})
}

func TestStackReturnedTranslationValidation(t *testing.T) {
	if !smtverify.HasZ3() {
		t.Skip("z3 not installed")
	}

	pkgDecompose := exportSource(t, "stackret", stackRetSrc, "decompose builtin")
	pkgPreWB := exportSource(t, "stackret", stackRetSrc, "")
	pkgMutated := exportSource(t, "stackret", stackRetMutatedSrc, "")

	t.Run("DecomposeBuiltin_vs_PreWB_Proved", func(t *testing.T) {
		res, err := smtverify.VerifyTranslation(pkgDecompose, pkgPreWB, "stackret.Ret10")
		requireStatus(t, "Ret10_TV_Proved", res, err, smtverify.Proved)
	})

	t.Run("Mutated10thStackResult_Counterexample", func(t *testing.T) {
		res, err := smtverify.VerifyTranslation(pkgPreWB, pkgMutated, "stackret.Ret10")
		requireStatus(t, "Ret10_TV_Mutated", res, err, smtverify.Counterexample)
	})
}
