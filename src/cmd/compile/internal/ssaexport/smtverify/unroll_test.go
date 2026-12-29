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

func exportSource(t *testing.T, pkgName, src, phase string) *ssaexport.PackageExport {
	t.Helper()
	testenv.MustHaveGoBuild(t)

	tmpDir := t.TempDir()
	srcFile := filepath.Join(tmpDir, pkgName+".go")
	if err := os.WriteFile(srcFile, []byte(src), 0644); err != nil {
		t.Fatalf("write %s: %v", srcFile, err)
	}
	outJSON := filepath.Join(tmpDir, pkgName+".ssa.json")
	outObj := filepath.Join(tmpDir, pkgName+".o")

	args := []string{"tool", "compile", "-p", pkgName, "-o", outObj, "-ssaexport=" + outJSON}
	if phase != "" {
		args = append(args, "-ssaexportphase="+phase)
	}
	args = append(args, srcFile)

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

const loopTestSrc = `package looptest

func SumSlice(xs []int64) int64 {
	var sum int64
	for i := 0; i < len(xs); i++ {
		sum += xs[i]
	}
	return sum
}
`

func TestUnrollSimpleLoopComplete(t *testing.T) {
	if !smtverify.HasZ3() {
		t.Skip("z3 not installed")
	}
	pkg := exportSource(t, "looptest", loopTestSrc, "")

	res, err := smtverify.VerifyContract(pkg, "looptest.SumSlice", smtverify.Contract{
		CheckPanicFree: true,
		MaxLoopUnroll:  5,
		Pre: func(fb *smtverify.FuncBinding) string {
			return fmt.Sprintf("(bvsle %s #x0000000000000004)", fb.SliceLen("xs"))
		},
		Post: func(fb *smtverify.FuncBinding) string {
			ptr := fb.SlicePtr("xs")
			slen := fb.SliceLen("xs")
			m := fb.InitMem
			elem := func(i int) string {
				return fmt.Sprintf("(load64 %s (bvadd %s #x%016x))", m, ptr, i*8)
			}
			// Build exact sum for len in 0..4.
			e0 := "#x0000000000000000"
			e1 := elem(0)
			e2 := fmt.Sprintf("(bvadd %s %s)", e1, elem(1))
			e3 := fmt.Sprintf("(bvadd %s %s)", e2, elem(2))
			e4 := fmt.Sprintf("(bvadd %s %s)", e3, elem(3))
			expected := fmt.Sprintf("(ite (= %s #x0000000000000000) %s (ite (= %s #x0000000000000001) %s (ite (= %s #x0000000000000002) %s (ite (= %s #x0000000000000003) %s %s))))",
				slen, e0, slen, e1, slen, e2, slen, e3, e4)
			return fmt.Sprintf("(= %s %s)", fb.Result(0), expected)
		},
	})
	requireStatus(t, "SumSlice_Complete", res, err, smtverify.Proved)
}

func TestUnrollBoundTooSmall_Counterexample(t *testing.T) {
	if !smtverify.HasZ3() {
		t.Skip("z3 not installed")
	}
	pkg := exportSource(t, "looptest", loopTestSrc, "")

	// len(xs) <= 4 requires up to 5 header visits; MaxLoopUnroll: 2 MUST NOT silently truncate!
	res, err := smtverify.VerifyContract(pkg, "looptest.SumSlice", smtverify.Contract{
		CheckPanicFree:      true,
		MaxLoopUnroll:       2,
		AllowUnrollExceeded: false,
		Pre: func(fb *smtverify.FuncBinding) string {
			return fmt.Sprintf("(bvsle %s #x0000000000000004)", fb.SliceLen("xs"))
		},
	})
	requireStatus(t, "SumSlice_TooSmall", res, err, smtverify.Counterexample)
}

func TestUnrollDisabledRejectsCycle(t *testing.T) {
	pkg := exportSource(t, "looptest", loopTestSrc, "")

	_, err := smtverify.VerifyContract(pkg, "looptest.SumSlice", smtverify.Contract{
		CheckPanicFree: true,
		MaxLoopUnroll:  0,
	})
	if err == nil || !strings.Contains(err.Error(), "cyclic CFG") {
		t.Fatalf("expected cyclic CFG error, got: %v", err)
	}
}

func TestUnrollTranslationValidation(t *testing.T) {
	if !smtverify.HasZ3() {
		t.Skip("z3 not installed")
	}
	pkgA := exportSource(t, "looptest", loopTestSrc, "decompose builtin")
	pkgB := exportSource(t, "looptest", loopTestSrc, "")

	res, err := smtverify.VerifyTranslationWithOptions(pkgA, pkgB, "looptest.SumSlice", smtverify.VerifyOptions{
		MaxLoopUnroll:       5,
		AllowUnrollExceeded: true,
	})
	requireStatus(t, "SumSlice_TV", res, err, smtverify.Proved)
}
