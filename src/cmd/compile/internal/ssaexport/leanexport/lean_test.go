// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package leanexport_test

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
	"cmd/compile/internal/ssaexport/leanexport"
)

func TestLeanProofs(t *testing.T) {
	testenv.MustHaveGoBuild(t)
	leanBin := findLean(t)

	tmpDir := t.TempDir()
	modDir := filepath.Join(tmpDir, "mod")
	leanDir := filepath.Join(tmpDir, "lean")
	if err := os.MkdirAll(modDir, 0755); err != nil {
		t.Fatalf("mkdir modDir: %v", err)
	}
	if err := os.MkdirAll(leanDir, 0755); err != nil {
		t.Fatalf("mkdir leanDir: %v", err)
	}

	// Copy testdata/lean_targets.go into an isolated temp module and compile with -ssaexport.
	targetSrc, err := os.ReadFile(filepath.Join("testdata", "lean_targets.go"))
	if err != nil {
		t.Fatalf("read testdata/lean_targets.go: %v", err)
	}
	if err := os.WriteFile(filepath.Join(modDir, "lean_targets.go"), targetSrc, 0644); err != nil {
		t.Fatalf("write lean_targets.go: %v", err)
	}
	if err := os.WriteFile(filepath.Join(modDir, "go.mod"), []byte("module leantargets\n\ngo 1.24\n"), 0644); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}

	ssaJSON := filepath.Join(tmpDir, "leantargets.ssa.json")
	goCmd := exec.Command(testenv.GoToolPath(t), "build", fmt.Sprintf("-gcflags=leantargets=-ssaexport=%s", ssaJSON), ".")
	goCmd.Dir = modDir
	if out, err := goCmd.CombinedOutput(); err != nil {
		t.Fatalf("go build -ssaexport failed: %v\n%s", err, out)
	}

	raw, err := os.ReadFile(ssaJSON)
	if err != nil {
		t.Fatalf("read %s: %v", ssaJSON, err)
	}
	var pkg ssaexport.PackageExport
	if err := json.Unmarshal(raw, &pkg); err != nil {
		t.Fatalf("unmarshal %s: %v", ssaJSON, err)
	}

	// Emit Generated.lean fresh into leanDir.
	genSrc, err := leanexport.EmitLean(&pkg, []leanexport.FuncTarget{
		{GoName: "leantargets.Clamp", LeanName: "fn_Clamp"},
		{GoName: "leantargets.SumSlice", LeanName: "fn_SumSlice"},
		{GoName: "slices.BinarySearch[go.shape.[]int64,go.shape.int64]", LeanName: "fn_BinarySearch"},
	})
	if err != nil {
		t.Fatalf("EmitLean failed: %v", err)
	}
	if err := os.WriteFile(filepath.Join(leanDir, "Generated.lean"), []byte(genSrc), 0644); err != nil {
		t.Fatalf("write Generated.lean: %v", err)
	}

	// Copy GoSSA.lean and Proofs.lean into leanDir so all modules share the same Lean root.
	for _, name := range []string{"GoSSA.lean", "Proofs.lean"} {
		data, err := os.ReadFile(filepath.Join("lean", name))
		if err != nil {
			t.Fatalf("read lean/%s: %v", name, err)
		}
		if err := os.WriteFile(filepath.Join(leanDir, name), data, 0644); err != nil {
			t.Fatalf("write %s: %v", name, err)
		}
	}

	runLean := func(args ...string) string {
		t.Helper()
		cmd := exec.Command(leanBin, args...)
		cmd.Dir = leanDir
		cmd.Env = append(os.Environ(), "LEAN_PATH="+leanDir)
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("lean %s failed: %v\n%s", strings.Join(args, " "), err, out)
		}
		return string(out)
	}

	runLean("-o", "GoSSA.olean", "GoSSA.lean")
	runLean("-o", "Generated.olean", "Generated.lean")
	proofsOut := runLean("Proofs.lean")
	t.Logf("Proofs.lean output:\n%s", proofsOut)

	// Verify zero sorryAx and only standard Lean 4 axioms.
	if strings.Contains(proofsOut, "sorryAx") {
		t.Fatalf("Proofs.lean depends on sorryAx:\n%s", proofsOut)
	}

	expectedTheorems := []string{
		"Proofs.clamp_spec",
		"Proofs.sumSlice_spec",
		"Proofs.binarySearch_spec",
	}
	allowedAxioms := map[string]bool{
		"propext":          true,
		"Classical.choice": true,
		"Quot.sound":       true,
	}

	for _, thm := range expectedTheorems {
		prefix := "'" + thm + "' depends on axioms: ["
		noAxioms := "'" + thm + "' does not depend on any axioms"
		if strings.Contains(proofsOut, noAxioms) {
			continue
		}
		idx := strings.Index(proofsOut, prefix)
		if idx < 0 {
			t.Fatalf("missing #print axioms output for %s:\n%s", thm, proofsOut)
		}
		rest := proofsOut[idx+len(prefix):]
		end := strings.IndexByte(rest, ']')
		if end < 0 {
			t.Fatalf("malformed #print axioms line for %s:\n%s", thm, proofsOut)
		}
		for _, ax := range strings.Split(rest[:end], ",") {
			ax = strings.TrimSpace(ax)
			if ax == "" {
				continue
			}
			if !allowedAxioms[ax] {
				t.Fatalf("theorem %s depends on disallowed axiom %q:\n%s", thm, ax, proofsOut)
			}
		}
	}
}
