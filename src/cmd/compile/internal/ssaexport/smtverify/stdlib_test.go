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
	"strings"
	"testing"

	"cmd/compile/internal/ssaexport"
	"cmd/compile/internal/ssaexport/smtverify"
)

func exportStdlibPkg(t *testing.T, pkgPath string) *ssaexport.PackageExport {
	t.Helper()
	testenv.MustHaveGoBuild(t)

	tmpDir := t.TempDir()
	outJSON := filepath.Join(tmpDir, ssaexport.SanitizePkgPath(pkgPath)+".ssa.json")
	cmd := exec.Command(testenv.GoToolPath(t), "build", "-a", fmt.Sprintf("-gcflags=%s=-ssaexport=%s", pkgPath, outJSON), pkgPath)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go build %s failed: %v\n%s", pkgPath, err, out)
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

func TestVerifyStdlibMathBits(t *testing.T) {
	if !smtverify.HasZ3() {
		t.Skip("z3 not installed")
	}
	pkg := exportStdlibPkg(t, "math/bits")

	t.Run("Add64", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "math/bits.Add64", smtverify.Contract{
			CheckPanicFree: true,
			Pre: func(fb *smtverify.FuncBinding) string {
				return fmt.Sprintf("(bvule %s #x0000000000000001)", fb.Param("carry"))
			},
			Post: func(fb *smtverify.FuncBinding) string {
				x, y, c := fb.Param("x"), fb.Param("y"), fb.Param("carry")
				sum, cout := fb.Result(0), fb.Result(1)
				lhs := fmt.Sprintf("(concat ((_ extract 0 0) %s) %s)", cout, sum)
				rhs := fmt.Sprintf("(bvadd (bvadd ((_ zero_extend 1) %s) ((_ zero_extend 1) %s)) ((_ zero_extend 1) %s))", x, y, c)
				return fmt.Sprintf("(and (bvule %s #x0000000000000001) (= %s %s))", cout, lhs, rhs)
			},
		})
		requireStatus(t, "bits.Add64", res, err, smtverify.Proved)
	})

	t.Run("Sub64", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "math/bits.Sub64", smtverify.Contract{
			CheckPanicFree: true,
			Pre: func(fb *smtverify.FuncBinding) string {
				return fmt.Sprintf("(bvule %s #x0000000000000001)", fb.Param("borrow"))
			},
			Post: func(fb *smtverify.FuncBinding) string {
				x, y, b := fb.Param("x"), fb.Param("y"), fb.Param("borrow")
				diff, bout := fb.Result(0), fb.Result(1)
				// x + bout*2^64 == diff + y + b (in 65-bit unsigned arithmetic, no overflow since x <= 2^64-1, y+b <= 2^64).
				lhs := fmt.Sprintf("(concat ((_ extract 0 0) %s) %s)", bout, diff)
				rhs := fmt.Sprintf("(bvsub (bvsub ((_ zero_extend 1) %s) ((_ zero_extend 1) %s)) ((_ zero_extend 1) %s))", x, y, b)
				return fmt.Sprintf("(and (bvule %s #x0000000000000001) (= %s %s))", bout, lhs, rhs)
			},
		})
		requireStatus(t, "bits.Sub64", res, err, smtverify.Proved)
	})

	t.Run("Mul32", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "math/bits.Mul32", smtverify.Contract{
			CheckPanicFree: true,
			Post: func(fb *smtverify.FuncBinding) string {
				x, y := fb.Param("x"), fb.Param("y")
				hi, lo := fb.Result(0), fb.Result(1)
				return fmt.Sprintf("(= (concat %s %s) (bvmul ((_ zero_extend 32) %s) ((_ zero_extend 32) %s)))", hi, lo, x, y)
			},
		})
		requireStatus(t, "bits.Mul32", res, err, smtverify.Proved)
	})

	t.Run("Mul64_Intrinsic", func(t *testing.T) {
		// Calling bits.Mul64 from user code lowers to the Generic SSA Mul64uhilo intrinsic.
		wrapSrc := `package mulwrap
import "math/bits"
func Mul64Call(x, y uint64) (uint64, uint64) {
	return bits.Mul64(x, y)
}
`
		wrapPkg := exportTempModule(t, "mulwrap", wrapSrc, "")
		res, err := smtverify.VerifyContract(wrapPkg, "mulwrap.Mul64Call", smtverify.Contract{
			CheckPanicFree: true,
			Post: func(fb *smtverify.FuncBinding) string {
				x, y := fb.Param("x"), fb.Param("y")
				hi, lo := fb.Result(0), fb.Result(1)
				return fmt.Sprintf("(= (concat %s %s) (bvmul ((_ zero_extend 64) %s) ((_ zero_extend 64) %s)))", hi, lo, x, y)
			},
		})
		requireStatus(t, "bits.Mul64_Intrinsic", res, err, smtverify.Proved)
	})

	t.Run("RotateLeft64", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "math/bits.RotateLeft64", smtverify.Contract{
			CheckPanicFree: true,
			Pre: func(fb *smtverify.FuncBinding) string {
				k := fb.Param("k")
				return fmt.Sprintf("(and (bvsge %s #x0000000000000000) (bvslt %s #x0000000000000040))", k, k)
			},
			Post: func(fb *smtverify.FuncBinding) string {
				x, k, r := fb.Param("x"), fb.Param("k"), fb.Result(0)
				expected := fmt.Sprintf("(bvor (bvshl %s %s) (bvlshr %s (bvsub #x0000000000000040 %s)))", x, k, x, k)
				return fmt.Sprintf("(= %s %s)", r, expected)
			},
		})
		requireStatus(t, "bits.RotateLeft64", res, err, smtverify.Proved)
	})

	t.Run("ReverseBytes64", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "math/bits.ReverseBytes64", smtverify.Contract{
			CheckPanicFree: true,
			Post: func(fb *smtverify.FuncBinding) string {
				x, r := fb.Param("x"), fb.Result(0)
				var checks []string
				for i := 0; i < 8; i++ {
					j := 7 - i
					checks = append(checks, fmt.Sprintf("(= ((_ extract %d %d) %s) ((_ extract %d %d) %s))",
						i*8+7, i*8, r, j*8+7, j*8, x))
				}
				return "(and " + strings.Join(checks, " ") + ")"
			},
		})
		requireStatus(t, "bits.ReverseBytes64", res, err, smtverify.Proved)
	})

	t.Run("LeadingZeros64", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "math/bits.LeadingZeros64", smtverify.Contract{
			CheckPanicFree: true,
			Post: func(fb *smtverify.FuncBinding) string {
				x, r := fb.Param("x"), fb.Result(0)
				// Exact leading zero count specification via MSB scan.
				spec := "#x0000000000000040"
				for i := 0; i < 64; i++ {
					spec = fmt.Sprintf("(ite (= ((_ extract %d %d) %s) #b1) #x%016x %s)", i, i, x, 63-i, spec)
				}
				return fmt.Sprintf("(= %s %s)", r, spec)
			},
		})
		requireStatus(t, "bits.LeadingZeros64", res, err, smtverify.Proved)
	})

	t.Run("OnesCount64", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "math/bits.OnesCount64", smtverify.Contract{
			CheckPanicFree: true,
			Post: func(fb *smtverify.FuncBinding) string {
				x, r := fb.Param("x"), fb.Result(0)
				terms := make([]string, 64)
				for i := 0; i < 64; i++ {
					terms[i] = fmt.Sprintf("((_ zero_extend 63) ((_ extract %d %d) %s))", i, i, x)
				}
				for len(terms) > 1 {
					next := make([]string, 0, (len(terms)+1)/2)
					for i := 0; i < len(terms); i += 2 {
						if i+1 < len(terms) {
							next = append(next, fmt.Sprintf("(bvadd %s %s)", terms[i], terms[i+1]))
						} else {
							next = append(next, terms[i])
						}
					}
					terms = next
				}
				return fmt.Sprintf("(= %s %s)", r, terms[0])
			},
		})
		requireStatus(t, "bits.OnesCount64", res, err, smtverify.Proved)
	})

	// OnesCount8 and Len8 load directly from 256-byte static rodata lookup tables
	// (pop8tab / len8tab), pinning rodata initialization in InitMem.
	t.Run("OnesCount8_RodataTable", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "math/bits.OnesCount8", smtverify.Contract{
			CheckPanicFree: true,
			Post: func(fb *smtverify.FuncBinding) string {
				x, r := fb.Param("x"), fb.Result(0)
				sum := "((_ zero_extend 63) ((_ extract 0 0) " + x + "))"
				for i := 1; i < 8; i++ {
					sum = fmt.Sprintf("(bvadd %s ((_ zero_extend 63) ((_ extract %d %d) %s)))", sum, i, i, x)
				}
				return fmt.Sprintf("(= %s %s)", r, sum)
			},
		})
		requireStatus(t, "bits.OnesCount8", res, err, smtverify.Proved)
	})

	t.Run("Len8_RodataTable", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "math/bits.Len8", smtverify.Contract{
			CheckPanicFree: true,
			Post: func(fb *smtverify.FuncBinding) string {
				x, r := fb.Param("x"), fb.Result(0)
				spec := "#x0000000000000000"
				for i := 0; i < 8; i++ {
					spec = fmt.Sprintf("(ite (= ((_ extract %d %d) %s) #b1) #x%016x %s)", i, i, x, i+1, spec)
				}
				return fmt.Sprintf("(= %s %s)", r, spec)
			},
		})
		requireStatus(t, "bits.Len8", res, err, smtverify.Proved)
	})
}

const slicesWrapperSrc = `package slicestest

import "slices"

func IndexInt64(xs []int64, target int64) int {
	return slices.Index(xs, target)
}

func BinarySearchInt64(xs []int64, target int64) (int, bool) {
	return slices.BinarySearch(xs, target)
}
`

func exportTempModule(t *testing.T, modName, src, phase string) *ssaexport.PackageExport {
	t.Helper()
	testenv.MustHaveGoBuild(t)

	tmpDir := t.TempDir()
	if err := os.WriteFile(filepath.Join(tmpDir, "go.mod"), []byte(fmt.Sprintf("module %s\ngo 1.24\n", modName)), 0644); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}
	if err := os.WriteFile(filepath.Join(tmpDir, modName+".go"), []byte(src), 0644); err != nil {
		t.Fatalf("write %s.go: %v", modName, err)
	}
	outJSON := filepath.Join(tmpDir, modName+".ssa.json")
	gcflag := fmt.Sprintf("-ssaexport=%s", outJSON)
	if phase != "" {
		gcflag += fmt.Sprintf(` "-ssaexportphase=%s"`, phase)
	}
	cmd := exec.Command(testenv.GoToolPath(t), "build", fmt.Sprintf("-gcflags=%s=%s", modName, gcflag), ".")
	cmd.Dir = tmpDir
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go build %s failed: %v\n%s", modName, err, out)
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

func TestVerifyStdlibSlices(t *testing.T) {
	if !smtverify.HasZ3() {
		t.Skip("z3 not installed")
	}

	pkgDecompose := exportTempModule(t, "slicestest", slicesWrapperSrc, "decompose builtin")
	pkgPreWB := exportTempModule(t, "slicestest", slicesWrapperSrc, "")

	elemAt := func(fb *smtverify.FuncBinding, idx int) string {
		return fmt.Sprintf("(load64 %s (bvadd %s #x%016x))", fb.InitMem, fb.SlicePtr("xs"), idx*8)
	}

	t.Run("Index_Proved", func(t *testing.T) {
		const maxLen = 6
		res, err := smtverify.VerifyContract(pkgPreWB, "slicestest.IndexInt64", smtverify.Contract{
			CheckPanicFree: true,
			MaxLoopUnroll:  maxLen + 1,
			Pre: func(fb *smtverify.FuncBinding) string {
				return fmt.Sprintf("(bvsle %s #x%016x)", fb.SliceLen("xs"), maxLen)
			},
			Post: func(fb *smtverify.FuncBinding) string {
				slen := fb.SliceLen("xs")
				target := fb.Param("target")
				ret := fb.Result(0)

				// Exact first-match specification for len(xs) <= 6:
				// If ret >= 0: ret < len && xs[ret] == target && forall j < ret: xs[j] != target.
				// If ret == -1: forall j < len: xs[j] != target.
				var foundCases []string
				for i := 0; i < maxLen; i++ {
					conds := []string{
						fmt.Sprintf("(= %s #x%016x)", ret, i),
						fmt.Sprintf("(bvslt #x%016x %s)", i, slen),
						fmt.Sprintf("(= %s %s)", elemAt(fb, i), target),
					}
					for j := 0; j < i; j++ {
						conds = append(conds, fmt.Sprintf("(not (= %s %s))", elemAt(fb, j), target))
					}
					foundCases = append(foundCases, "(and "+strings.Join(conds, " ")+")")
				}
				notFoundConds := []string{
					fmt.Sprintf("(= %s #xffffffffffffffff)", ret),
				}
				for j := 0; j < maxLen; j++ {
					notFoundConds = append(notFoundConds,
						fmt.Sprintf("(=> (bvslt #x%016x %s) (not (= %s %s)))", j, slen, elemAt(fb, j), target))
				}
				foundCases = append(foundCases, "(and "+strings.Join(notFoundConds, " ")+")")
				return "(or " + strings.Join(foundCases, " ") + ")"
			},
		})
		requireStatus(t, "slices.Index", res, err, smtverify.Proved)
	})

	t.Run("BinarySearch_Proved", func(t *testing.T) {
		const maxLen = 8
		res, err := smtverify.VerifyContract(pkgPreWB, "slicestest.BinarySearchInt64", smtverify.Contract{
			CheckPanicFree: true,
			MaxLoopUnroll:  5, // max 4 loop iterations + 1 exit check for len <= 8
			Pre: func(fb *smtverify.FuncBinding) string {
				slen := fb.SliceLen("xs")
				conds := []string{
					// Fix aligned heap base disjoint from rodata (translation-invariant in xs_ptr).
					fmt.Sprintf("(= %s #x0000000020000000)", fb.SlicePtr("xs")),
					fmt.Sprintf("(bvsle %s #x%016x)", slen, maxLen),
				}
				// Sorted precondition: forall 0 <= i < len-1: xs[i] <= xs[i+1].
				for i := 0; i < maxLen-1; i++ {
					conds = append(conds,
						fmt.Sprintf("(=> (bvslt #x%016x %s) (bvsle %s %s))", i+1, slen, elemAt(fb, i), elemAt(fb, i+1)))
				}
				return "(and " + strings.Join(conds, " ") + ")"
			},
			Post: func(fb *smtverify.FuncBinding) string {
				slen := fb.SliceLen("xs")
				target := fb.Param("target")
				idx := fb.Result(0)
				found := fb.Result(1)

				// Exact BinarySearch specification:
				// found => 0 <= idx < len && xs[idx] == target
				// !found => 0 <= idx <= len && (idx == 0 || xs[idx-1] < target) && (idx == len || target < xs[idx])
				var foundCases []string
				for i := 0; i < maxLen; i++ {
					foundCases = append(foundCases, fmt.Sprintf("(and (= %s #x%016x) (bvslt #x%016x %s) (= %s %s))",
						idx, i, i, slen, elemAt(fb, i), target))
				}
				var notFoundCases []string
				for i := 0; i <= maxLen; i++ {
					c := []string{
						fmt.Sprintf("(= %s #x%016x)", idx, i),
						fmt.Sprintf("(bvsle #x%016x %s)", i, slen),
					}
					if i > 0 {
						c = append(c, fmt.Sprintf("(bvslt %s %s)", elemAt(fb, i-1), target))
					}
					if i < maxLen {
						c = append(c, fmt.Sprintf("(=> (bvslt #x%016x %s) (bvslt %s %s))", i, slen, target, elemAt(fb, i)))
					}
					notFoundCases = append(notFoundCases, "(and "+strings.Join(c, " ")+")")
				}
				return fmt.Sprintf("(ite %s (or %s) (or %s))",
					found, strings.Join(foundCases, " "), strings.Join(notFoundCases, " "))
			},
		})
		requireStatus(t, "slices.BinarySearch", res, err, smtverify.Proved)
	})

	t.Run("Index_TranslationValidation", func(t *testing.T) {
		res, err := smtverify.VerifyTranslationWithOptions(pkgDecompose, pkgPreWB, "slicestest.IndexInt64", smtverify.VerifyOptions{
			MaxLoopUnroll:       7,
			AllowUnrollExceeded: true,
		})
		requireStatus(t, "TV_slices.Index", res, err, smtverify.Proved)
	})

	t.Run("BinarySearch_TranslationValidation", func(t *testing.T) {
		res, err := smtverify.VerifyTranslationWithOptions(pkgDecompose, pkgPreWB, "slicestest.BinarySearchInt64", smtverify.VerifyOptions{
			MaxLoopUnroll:       5,
			AllowUnrollExceeded: true,
		})
		requireStatus(t, "TV_slices.BinarySearch", res, err, smtverify.Proved)
	})
}
