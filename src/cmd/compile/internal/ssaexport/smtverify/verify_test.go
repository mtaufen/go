// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package smtverify_test

import (
	"encoding/json"
	"fmt"
	"internal/testenv"
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"cmd/compile/internal/ssaexport"
	"cmd/compile/internal/ssaexport/smtverify"
)

func exportToy(t *testing.T, phase string) *ssaexport.PackageExport {
	t.Helper()
	testenv.MustHaveGoBuild(t)

	tmpDir := t.TempDir()
	outJSON := filepath.Join(tmpDir, "toy.ssa.json")
	outObj := filepath.Join(tmpDir, "toy.o")

	args := []string{"tool", "compile", "-p", "toy", "-o", outObj, "-ssaexport=" + outJSON}
	if phase != "" {
		args = append(args, "-ssaexportphase="+phase)
	}
	args = append(args, filepath.Join("testdata", "toy.go"))

	cmd := exec.Command(testenv.GoToolPath(t), args...)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go %v failed: %v\n%s", args, err, out)
	}

	raw, err := os.ReadFile(outJSON)
	if err != nil {
		t.Fatalf("read %s: %v", outJSON, err)
	}
	var pkg ssaexport.PackageExport
	if err := json.Unmarshal(raw, &pkg); err != nil {
		t.Fatalf("unmarshal %s: %v", outJSON, err)
	}
	return &pkg
}

func requireStatus(t *testing.T, name string, res smtverify.Result, err error, want smtverify.Status) {
	t.Helper()
	if err != nil {
		t.Fatalf("%s: unexpected error: %v", name, err)
	}
	if res.Status != want {
		t.Fatalf("%s: status = %v, want %v\nmodel:\n%s\nraw:\n%s", name, res.Status, want, res.Model, res.RawOutput)
	}
}

func TestVerifyBitvectorArithmetic(t *testing.T) {
	if !smtverify.HasZ3() {
		t.Skip("z3 not installed")
	}
	pkg := exportToy(t, "")

	t.Run("SafeAdd_Proved", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "toy.SafeAdd", smtverify.Contract{
			CheckPanicFree: true,
			Post: func(fb *smtverify.FuncBinding) string {
				// 64-bit widened sum fits in int32 iff !overflow.
				a64 := fmt.Sprintf("((_ sign_extend 32) %s)", fb.Param("a"))
				b64 := fmt.Sprintf("((_ sign_extend 32) %s)", fb.Param("b"))
				sum64 := fmt.Sprintf("(bvadd %s %s)", a64, b64)
				inRange := fmt.Sprintf("(and (bvsge %s #xffffffff80000000) (bvsle %s #x000000007fffffff))", sum64, sum64)
				return fmt.Sprintf("(and (= %s (bvadd %s %s)) (= %s (not %s)))",
					fb.Result(0), fb.Param("a"), fb.Param("b"), fb.Result(1), inRange)
			},
		})
		requireStatus(t, "SafeAdd", res, err, smtverify.Proved)
	})

	t.Run("SafeAddBuggy_Counterexample", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "toy.SafeAddBuggy", smtverify.Contract{
			CheckPanicFree: true,
			Post: func(fb *smtverify.FuncBinding) string {
				a64 := fmt.Sprintf("((_ sign_extend 32) %s)", fb.Param("a"))
				b64 := fmt.Sprintf("((_ sign_extend 32) %s)", fb.Param("b"))
				sum64 := fmt.Sprintf("(bvadd %s %s)", a64, b64)
				inRange := fmt.Sprintf("(and (bvsge %s #xffffffff80000000) (bvsle %s #x000000007fffffff))", sum64, sum64)
				return fmt.Sprintf("(= %s (not %s))", fb.Result(1), inRange)
			},
		})
		requireStatus(t, "SafeAddBuggy", res, err, smtverify.Counterexample)
	})

	t.Run("Clamp_Proved", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "toy.Clamp", smtverify.Contract{
			CheckPanicFree: true,
			Pre: func(fb *smtverify.FuncBinding) string {
				return fmt.Sprintf("(bvsle %s %s)", fb.Param("lo"), fb.Param("hi"))
			},
			Post: func(fb *smtverify.FuncBinding) string {
				return fmt.Sprintf("(and (bvsle %s %s) (bvsle %s %s))",
					fb.Param("lo"), fb.Result(0), fb.Result(0), fb.Param("hi"))
			},
		})
		requireStatus(t, "Clamp", res, err, smtverify.Proved)
	})

	t.Run("AbsDiff_Proved", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "toy.AbsDiff", smtverify.Contract{
			CheckPanicFree: true,
			Post: func(fb *smtverify.FuncBinding) string {
				// Exact magnitude in 64-bit signed arithmetic equals zero_extend(ret).
				a64 := fmt.Sprintf("((_ sign_extend 32) %s)", fb.Param("a"))
				b64 := fmt.Sprintf("((_ sign_extend 32) %s)", fb.Param("b"))
				diff := fmt.Sprintf("(ite (bvsge %s %s) (bvsub %s %s) (bvsub %s %s))", a64, b64, a64, b64, b64, a64)
				return fmt.Sprintf("(= ((_ zero_extend 32) %s) %s)", fb.Result(0), diff)
			},
		})
		requireStatus(t, "AbsDiff", res, err, smtverify.Proved)
	})
}

func TestVerifySlicesAndBounds(t *testing.T) {
	if !smtverify.HasZ3() {
		t.Skip("z3 not installed")
	}
	pkg := exportToy(t, "")

	t.Run("GetSafe_Proved", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "toy.GetSafe", smtverify.Contract{
			CheckPanicFree: true,
			Pre: func(fb *smtverify.FuncBinding) string {
				return fmt.Sprintf("(and (bvsge %s #x0000000000000000) (bvslt %s %s))",
					fb.Param("i"), fb.Param("i"), fb.SliceLen("xs"))
			},
			Post: func(fb *smtverify.FuncBinding) string {
				addr := fmt.Sprintf("(bvadd %s (bvmul %s #x0000000000000008))", fb.SlicePtr("xs"), fb.Param("i"))
				return fmt.Sprintf("(= %s (load64 %s %s))", fb.Result(0), fb.InitMem, addr)
			},
		})
		requireStatus(t, "GetSafe", res, err, smtverify.Proved)
	})

	t.Run("GetSafe_MissingUpperBound_Counterexample", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "toy.GetSafe", smtverify.Contract{
			CheckPanicFree: true,
			Pre: func(fb *smtverify.FuncBinding) string {
				return fmt.Sprintf("(bvsge %s #x0000000000000000)", fb.Param("i"))
			},
		})
		requireStatus(t, "GetSafe_NoBound", res, err, smtverify.Counterexample)
	})

	t.Run("Swap_Proved", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "toy.Swap", smtverify.Contract{
			CheckPanicFree: true,
			Pre: func(fb *smtverify.FuncBinding) string {
				i, j, slen := fb.Param("i"), fb.Param("j"), fb.SliceLen("xs")
				return fmt.Sprintf("(and (bvsge %s #x0000000000000000) (bvslt %s %s) (bvsge %s #x0000000000000000) (bvslt %s %s))",
					i, i, slen, j, j, slen)
			},
			Post: func(fb *smtverify.FuncBinding) string {
				addrI := fmt.Sprintf("(bvadd %s (bvmul %s #x0000000000000008))", fb.SlicePtr("xs"), fb.Param("i"))
				addrJ := fmt.Sprintf("(bvadd %s (bvmul %s #x0000000000000008))", fb.SlicePtr("xs"), fb.Param("j"))
				return fmt.Sprintf("(and (= (load64 %s %s) (load64 %s %s)) (= (load64 %s %s) (load64 %s %s)))",
					fb.FinalMem, addrI, fb.InitMem, addrJ,
					fb.FinalMem, addrJ, fb.InitMem, addrI)
			},
		})
		requireStatus(t, "Swap", res, err, smtverify.Proved)
	})

	t.Run("SwapBuggy_Counterexample", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "toy.SwapBuggy", smtverify.Contract{
			CheckPanicFree: true,
			Pre: func(fb *smtverify.FuncBinding) string {
				i, j, slen := fb.Param("i"), fb.Param("j"), fb.SliceLen("xs")
				return fmt.Sprintf("(and (bvsge %s #x0000000000000000) (bvslt %s %s) (bvsge %s #x0000000000000000) (bvslt %s %s))",
					i, i, slen, j, j, slen)
			},
			Post: func(fb *smtverify.FuncBinding) string {
				addrI := fmt.Sprintf("(bvadd %s (bvmul %s #x0000000000000008))", fb.SlicePtr("xs"), fb.Param("i"))
				addrJ := fmt.Sprintf("(bvadd %s (bvmul %s #x0000000000000008))", fb.SlicePtr("xs"), fb.Param("j"))
				return fmt.Sprintf("(and (= (load64 %s %s) (load64 %s %s)) (= (load64 %s %s) (load64 %s %s)))",
					fb.FinalMem, addrI, fb.InitMem, addrJ,
					fb.FinalMem, addrJ, fb.InitMem, addrI)
			},
		})
		requireStatus(t, "SwapBuggy", res, err, smtverify.Counterexample)
	})
}

func TestVerifyStructsPointersAliasing(t *testing.T) {
	if !smtverify.HasZ3() {
		t.Skip("z3 not installed")
	}
	pkg := exportToy(t, "")

	t.Run("PointShift_Proved", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "toy.(*Point).Shift", smtverify.Contract{
			CheckPanicFree: true,
			Pre: func(fb *smtverify.FuncBinding) string {
				return fmt.Sprintf("(not (= %s #x0000000000000000))", fb.Param("p"))
			},
			Post: func(fb *smtverify.FuncBinding) string {
				p, dx, dy := fb.Param("p"), fb.Param("dx"), fb.Param("dy")
				pY := fmt.Sprintf("(bvadd %s #x0000000000000008)", p)
				return fmt.Sprintf("(and (= (load64 %s %s) (bvadd (load64 %s %s) %s)) (= (load64 %s %s) (bvadd (load64 %s %s) %s)))",
					fb.FinalMem, p, fb.InitMem, p, dx,
					fb.FinalMem, pY, fb.InitMem, pY, dy)
			},
		})
		requireStatus(t, "Point.Shift", res, err, smtverify.Proved)
	})

	t.Run("SwapPtrs_Proved", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "toy.SwapPtrs", smtverify.Contract{
			CheckPanicFree: true,
			Pre: func(fb *smtverify.FuncBinding) string {
				p, q := fb.Param("p"), fb.Param("q")
				return fmt.Sprintf("(and (not (= %s #x0000000000000000)) (not (= %s #x0000000000000000)))", p, q)
			},
			Post: func(fb *smtverify.FuncBinding) string {
				p, q := fb.Param("p"), fb.Param("q")
				return fmt.Sprintf("(and (= (load64 %s %s) (load64 %s %s)) (= (load64 %s %s) (load64 %s %s)))",
					fb.FinalMem, p, fb.InitMem, q,
					fb.FinalMem, q, fb.InitMem, p)
			},
		})
		requireStatus(t, "SwapPtrs", res, err, smtverify.Proved)
	})

	t.Run("WriteDisjoint_AliasingCounterexample", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "toy.WriteDisjoint", smtverify.Contract{
			CheckPanicFree: true,
			Pre: func(fb *smtverify.FuncBinding) string {
				p, q := fb.Param("p"), fb.Param("q")
				return fmt.Sprintf("(and (not (= %s #x0000000000000000)) (not (= %s #x0000000000000000)))", p, q)
			},
			Post: func(fb *smtverify.FuncBinding) string {
				p, q := fb.Param("p"), fb.Param("q")
				return fmt.Sprintf("(and (= (load64 %s %s) #x0000000000000001) (= (load64 %s %s) #x0000000000000002))",
					fb.FinalMem, p, fb.FinalMem, q)
			},
		})
		requireStatus(t, "WriteDisjoint_NoDisjoint", res, err, smtverify.Counterexample)
	})

	t.Run("WriteDisjoint_Proved", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "toy.WriteDisjoint", smtverify.Contract{
			CheckPanicFree: true,
			Pre: func(fb *smtverify.FuncBinding) string {
				p, q := fb.Param("p"), fb.Param("q")
				return fmt.Sprintf("(and (not (= %s #x0000000000000000)) (not (= %s #x0000000000000000)) (not (= %s %s)))", p, q, p, q)
			},
			Post: func(fb *smtverify.FuncBinding) string {
				p, q := fb.Param("p"), fb.Param("q")
				return fmt.Sprintf("(and (= (load64 %s %s) #x0000000000000001) (= (load64 %s %s) #x0000000000000002))",
					fb.FinalMem, p, fb.FinalMem, q)
			},
		})
		requireStatus(t, "WriteDisjoint", res, err, smtverify.Proved)
	})

	t.Run("ReadPointY_NilGuardPage_Counterexample", func(t *testing.T) {
		// Dereferencing p.Y (offset 8) on a possibly-nil *Point must be caught as a nil-page panic.
		res, err := smtverify.VerifyContract(pkg, "toy.ReadPointY", smtverify.Contract{
			CheckPanicFree: true,
		})
		requireStatus(t, "ReadPointY_NilGuardPage", res, err, smtverify.Counterexample)
	})
}

func TestVerifyControlFlowAndDefer(t *testing.T) {
	if !smtverify.HasZ3() {
		t.Skip("z3 not installed")
	}
	pkg := exportToy(t, "")

	t.Run("Max3_Proved", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "toy.Max3", smtverify.Contract{
			CheckPanicFree: true,
			Post: func(fb *smtverify.FuncBinding) string {
				a, b, c, r := fb.Param("a"), fb.Param("b"), fb.Param("c"), fb.Result(0)
				return fmt.Sprintf("(and (bvsge %s %s) (bvsge %s %s) (bvsge %s %s) (or (= %s %s) (= %s %s) (= %s %s)))",
					r, a, r, b, r, c, r, a, r, b, r, c)
			},
		})
		requireStatus(t, "Max3", res, err, smtverify.Proved)
	})

	t.Run("DeferAdjust_Proved", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "toy.DeferAdjust", smtverify.Contract{
			CheckPanicFree: true,
			Post: func(fb *smtverify.FuncBinding) string {
				return fmt.Sprintf("(= %s (bvadd %s #x0000000000000001))", fb.Result(0), fb.Param("x"))
			},
		})
		requireStatus(t, "DeferAdjust", res, err, smtverify.Proved)
	})
}

func countOp(pkg *ssaexport.PackageExport, funcName, op string) int {
	for _, fn := range pkg.Funcs {
		if fn.Name == funcName {
			n := 0
			for _, b := range fn.Blocks {
				for _, v := range b.Values {
					if v.Op == op {
						n++
					}
				}
			}
			return n
		}
	}
	return -1
}

func TestVerifyTranslationValidation(t *testing.T) {
	if !smtverify.HasZ3() {
		t.Skip("z3 not installed")
	}

	pkgDecomposeUser := exportToy(t, "decompose user")
	pkgEarlyFuse := exportToy(t, "early fuse")
	pkgDecomposeBuiltin := exportToy(t, "decompose builtin")
	pkgPreWB := exportToy(t, "")

	t.Run("SumFirstTwo_DecomposeUser_vs_EarlyFuse", func(t *testing.T) {
		before := countOp(pkgDecomposeUser, "toy.SumFirstTwo", "IsInBounds")
		after := countOp(pkgEarlyFuse, "toy.SumFirstTwo", "IsInBounds")
		if !(before > after) {
			t.Fatalf("expected prove to eliminate IsInBounds in SumFirstTwo: before=%d, after=%d", before, after)
		}
		res, err := smtverify.VerifyTranslation(pkgDecomposeUser, pkgEarlyFuse, "toy.SumFirstTwo")
		requireStatus(t, "TV_SumFirstTwo_Prove", res, err, smtverify.Proved)
	})

	t.Run("StrengthReduce_DecomposeBuiltin_vs_PreWB", func(t *testing.T) {
		res, err := smtverify.VerifyTranslation(pkgDecomposeBuiltin, pkgPreWB, "toy.StrengthReduce")
		requireStatus(t, "TV_StrengthReduce", res, err, smtverify.Proved)
	})

	t.Run("SumFirstTwo_DecomposeBuiltin_vs_PreWB", func(t *testing.T) {
		res, err := smtverify.VerifyTranslation(pkgDecomposeBuiltin, pkgPreWB, "toy.SumFirstTwo")
		requireStatus(t, "TV_SumFirstTwo_PreWB", res, err, smtverify.Proved)
	})
}
