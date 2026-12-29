// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package leanexport_test

import (
	"encoding/json"
	"internal/testenv"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"cmd/compile/internal/ssaexport"
	"cmd/compile/internal/ssaexport/leanexport"
)

func TestEmitLeanTypeChecks(t *testing.T) {
	testenv.MustHaveGoBuild(t)
	leanBin := findLean(t)
	tmpDir := t.TempDir()

	goSrc := `package emittest

func Clamp(x, lo, hi int32) int32 {
	if x < lo {
		return lo
	}
	if x > hi {
		return hi
	}
	return x
}

func SumSlice(xs []int64) int64 {
	var sum int64
	for i := 0; i < len(xs); i++ {
		sum += xs[i]
	}
	return sum
}
`
	goFile := filepath.Join(tmpDir, "emittest.go")
	if err := os.WriteFile(goFile, []byte(goSrc), 0644); err != nil {
		t.Fatalf("write emittest.go: %v", err)
	}
	ssaJSON := filepath.Join(tmpDir, "emittest.ssa.json")
	outObj := filepath.Join(tmpDir, "emittest.o")

	cmd := exec.Command(testenv.GoToolPath(t), "tool", "compile", "-p", "emittest", "-ssaexport="+ssaJSON, "-o", outObj, goFile)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("go tool compile failed: %v\n%s", err, out)
	}

	raw, err := os.ReadFile(ssaJSON)
	if err != nil {
		t.Fatalf("read %s: %v", ssaJSON, err)
	}
	var pkg ssaexport.PackageExport
	if err := json.Unmarshal(raw, &pkg); err != nil {
		t.Fatalf("unmarshal %s: %v", ssaJSON, err)
	}

	leanSrc, err := leanexport.EmitLean(&pkg, []leanexport.FuncTarget{
		{GoName: "emittest.Clamp", LeanName: "fn_Clamp"},
		{GoName: "emittest.SumSlice", LeanName: "fn_SumSlice"},
	})
	if err != nil {
		t.Fatalf("EmitLean failed: %v", err)
	}

	compileGoSSA(t, leanBin, tmpDir)
	genPath := filepath.Join(tmpDir, "Generated.lean")
	if err := os.WriteFile(genPath, []byte(leanSrc), 0644); err != nil {
		t.Fatalf("write Generated.lean: %v", err)
	}
	leanCmd := exec.Command(leanBin, "-o", "Generated.olean", "Generated.lean")
	leanCmd.Dir = tmpDir
	leanCmd.Env = append(os.Environ(), "LEAN_PATH="+tmpDir)
	if out, err := leanCmd.CombinedOutput(); err != nil {
		t.Fatalf("lean compile Generated.lean failed: %v\n%s\n--- Generated.lean ---\n%s", err, out, leanSrc)
	}
}

func TestEmitLeanIntraBlockTopoSort(t *testing.T) {
	// Deliberately place consumer v3 before its intra-block dependencies v1 and v2.
	pkg := &ssaexport.PackageExport{
		SchemaVersion: ssaexport.SchemaVersion,
		PkgPath:       "topo",
		Phase:         ssaexport.DefaultPhase,
		Types: []ssaexport.TypeDesc{
			{ID: 1, Kind: "int64", Size: 8},
			{ID: 2, Kind: "mem", Size: 0},
		},
		Funcs: []ssaexport.FuncExport{
			{
				Name:       "topo.Add",
				GoName:     "Add",
				EntryBlock: 1,
				Blocks: []ssaexport.BlockDesc{
					{
						ID:       1,
						Kind:     "Ret",
						Controls: []int{4},
						Values: []ssaexport.ValueDesc{
							{ID: 4, Op: "MakeResult", Args: []int{3, 5}},
							{ID: 3, Op: "Add64", TypeID: 1, Args: []int{1, 2}},
							{ID: 5, Op: "InitMem", TypeID: 2},
							{ID: 2, Op: "Const64", TypeID: 1, AuxInt: 7},
							{ID: 1, Op: "ArgIntReg", TypeID: 1, AuxInt: 0},
						},
					},
				},
			},
		},
	}

	out, err := leanexport.EmitLean(pkg, []leanexport.FuncTarget{
		{GoName: "topo.Add", LeanName: "fn_Add"},
	})
	if err != nil {
		t.Fatalf("EmitLean failed: %v", err)
	}

	idx1 := strings.Index(out, "id := 1,")
	idx2 := strings.Index(out, "id := 2,")
	idx3 := strings.Index(out, "id := 3,")
	idx4 := strings.Index(out, "id := 4,")
	idx5 := strings.Index(out, "id := 5,")
	if idx1 < 0 || idx2 < 0 || idx3 < 0 || idx4 < 0 || idx5 < 0 {
		t.Fatalf("missing expected value IDs in output:\n%s", out)
	}
	if !(idx1 < idx3 && idx2 < idx3 && idx3 < idx4 && idx5 < idx4) {
		t.Fatalf("topological order violated (idx1=%d idx2=%d idx3=%d idx4=%d idx5=%d):\n%s",
			idx1, idx2, idx3, idx4, idx5, out)
	}
}
