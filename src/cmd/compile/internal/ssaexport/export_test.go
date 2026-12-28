// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ssaexport_test

import (
	"bytes"
	"encoding/json"
	"internal/testenv"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"cmd/compile/internal/ssaexport"
)

func loadExport(t *testing.T, path string) (*ssaexport.PackageExport, []byte) {
	t.Helper()
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read %s: %v", path, err)
	}
	var pkg ssaexport.PackageExport
	if err := json.Unmarshal(raw, &pkg); err != nil {
		t.Fatalf("unmarshal %s: %v", path, err)
	}
	return &pkg, raw
}

func validateExport(t *testing.T, pkg *ssaexport.PackageExport, wantPhase string) {
	t.Helper()
	if pkg.SchemaVersion != ssaexport.SchemaVersion {
		t.Errorf("schema_version = %d, want %d", pkg.SchemaVersion, ssaexport.SchemaVersion)
	}
	if pkg.Phase != wantPhase {
		t.Errorf("phase = %q, want %q", pkg.Phase, wantPhase)
	}
	if len(pkg.Funcs) == 0 {
		t.Fatalf("expected at least one exported function")
	}

	typeSet := make(map[int]bool, len(pkg.Types))
	for _, td := range pkg.Types {
		if td.ID <= 0 {
			t.Errorf("invalid TypeDesc ID %d (%s)", td.ID, td.Name)
		}
		if typeSet[td.ID] {
			t.Errorf("duplicate TypeDesc ID %d", td.ID)
		}
		typeSet[td.ID] = true
	}

	checkTypeID := func(ctx string, id int) {
		if id != 0 && !typeSet[id] {
			t.Errorf("%s: unresolved TypeID %d", ctx, id)
		}
	}
	checkAux := func(ctx string, aux *ssaexport.AuxDesc) {
		if aux == nil {
			return
		}
		if aux.Kind == "unknown" {
			t.Errorf("%s: unexpected unknown Aux kind (go_type=%q, str=%q)", ctx, aux.GoType, aux.Str)
		}
		checkTypeID(ctx+".aux", aux.TypeID)
		for _, a := range aux.CallArgs {
			checkTypeID(ctx+".aux.call_arg", a.TypeID)
		}
		for _, r := range aux.CallResults {
			checkTypeID(ctx+".aux.call_result", r.TypeID)
		}
	}

	for _, td := range pkg.Types {
		checkTypeID("type.elem", td.Elem)
		checkTypeID("type.key", td.Key)
		for _, f := range td.Fields {
			checkTypeID("type.field", f.TypeID)
		}
		for _, e := range td.TupleElems {
			checkTypeID("type.tuple", e)
		}
		if td.Recv != nil {
			checkTypeID("type.recv", td.Recv.TypeID)
		}
		for _, p := range td.Params {
			checkTypeID("type.param", p.TypeID)
		}
		for _, r := range td.Results {
			checkTypeID("type.result", r.TypeID)
		}
		for _, m := range td.Methods {
			checkTypeID("type.method", m.TypeID)
		}
	}

	for _, fn := range pkg.Funcs {
		checkTypeID(fn.Name+".type", fn.TypeID)
		for _, p := range fn.Params {
			checkTypeID(fn.Name+".param", p.TypeID)
		}
		for _, r := range fn.Results {
			checkTypeID(fn.Name+".result", r.TypeID)
		}
		for _, l := range fn.Locals {
			checkTypeID(fn.Name+".local", l.TypeID)
		}
		for _, b := range fn.Blocks {
			checkAux(fn.Name+".block", b.Aux)
			for _, v := range b.Values {
				checkTypeID(fn.Name+".val", v.TypeID)
				checkAux(fn.Name+".val", v.Aux)
			}
		}
	}
}

func runGoBuild(t *testing.T, dir string, args ...string) {
	t.Helper()
	cmd := exec.Command(testenv.GoToolPath(t), append([]string{"build"}, args...)...)
	cmd.Dir = dir
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go build %v failed: %v\n%s", args, err, out)
	}
}

func TestExportDeterminism(t *testing.T) {
	testenv.MustHaveGoBuild(t)
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module example/det\n\ngo 1.24\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	src := `package det

type Node struct {
	Val  int64
	Next *Node
}

func F1(a, b int64) int64 { return a + b }
func F2(a, b int64) int64 { return a * b }
func F3(xs []int64) int64 {
	if len(xs) == 0 {
		return 0
	}
	return xs[0]
}
func F4(n *Node) int64 {
	if n == nil || n.Next == nil {
		return 0
	}
	return n.Val + n.Next.Val
}
func F5(x int32) int32 {
	if x < 0 {
		return -x
	}
	return x
}
func F6(a, b, c int64) int64 {
	if a > b && a > c {
		return a
	}
	if b > c {
		return b
	}
	return c
}
`
	if err := os.WriteFile(filepath.Join(dir, "det.go"), []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}

	out1 := filepath.Join(dir, "run1.ssa.json")
	out2 := filepath.Join(dir, "run2.ssa.json")
	runGoBuild(t, dir, "-gcflags=-c=4 -ssaexport="+out1, ".")
	runGoBuild(t, dir, "-gcflags=-c=4 -ssaexport="+out2, ".")

	pkg1, raw1 := loadExport(t, out1)
	pkg2, raw2 := loadExport(t, out2)
	validateExport(t, pkg1, ssaexport.DefaultPhase)
	validateExport(t, pkg2, ssaexport.DefaultPhase)

	if !bytes.Equal(raw1, raw2) {
		t.Fatalf("non-deterministic export under -c=4: %s and %s differ", out1, out2)
	}
}

func TestExportDirectoryMode(t *testing.T) {
	testenv.MustHaveGoBuild(t)
	dir := t.TempDir()
	sub := filepath.Join(dir, "sub", "nested")
	if err := os.MkdirAll(sub, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module example/dirmode\n\ngo 1.24\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(sub, "nested.go"), []byte("package nested\n\nfunc Inc(x int) int { return x + 1 }\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	outDir := filepath.Join(dir, "exports")
	runGoBuild(t, dir, "-gcflags=-ssaexport="+outDir+"/", "./sub/nested")

	wantFile := filepath.Join(outDir, "example_dirmode_sub_nested.ssa.json")
	pkg, _ := loadExport(t, wantFile)
	validateExport(t, pkg, ssaexport.DefaultPhase)
	if pkg.PkgPath != "example/dirmode/sub/nested" {
		t.Fatalf("pkg_path = %q, want %q", pkg.PkgPath, "example/dirmode/sub/nested")
	}
}

func TestExportConcurrencyAndRace(t *testing.T) {
	testenv.MustHaveGoBuild(t)
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module example/conc\n\ngo 1.24\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	src := `package conc

import "sync/atomic"

var shared int64

func AtomicOps(a *atomic.Int64, delta int64) int64 {
	a.Store(delta)
	_ = a.CompareAndSwap(delta, delta+1)
	a.Add(2)
	return a.Load()
}

func SpawnAndChan(ch1, ch2 chan int) int {
	ch := make(chan int, 1)
	go func() {
		ch <- 42
	}()
	select {
	case v := <-ch1:
		return v
	case ch2 <- 1:
		return <-ch
	}
}

func EscapeCheck(x int64) *int64 {
	localNoEscape := x + 1
	localEscape := localNoEscape + 2
	return &localEscape
}

func RaceAccess(p *int64) int64 {
	*p = shared + 1
	return *p
}
`
	if err := os.WriteFile(filepath.Join(dir, "conc.go"), []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}

	outNormal := filepath.Join(dir, "normal.ssa.json")
	runGoBuild(t, dir, "-gcflags=-ssaexport="+outNormal, ".")
	pkg, _ := loadExport(t, outNormal)
	validateExport(t, pkg, ssaexport.DefaultPhase)

	var (
		hasAtomicOp   bool
		hasNewproc    bool
		hasChanOp     bool
		hasEscTrue    bool
		hasEscFalse   bool
	)
	for _, fn := range pkg.Funcs {
		if strings.HasSuffix(fn.Name, ".EscapeCheck") {
			for _, l := range fn.Locals {
				if l.Name == "localEscape" && l.Escapes {
					hasEscTrue = true
				}
				if l.Name == "localNoEscape" && !l.Escapes {
					hasEscFalse = true
				}
			}
		}
		for _, b := range fn.Blocks {
			for _, v := range b.Values {
				if strings.HasPrefix(v.Op, "Atomic") {
					hasAtomicOp = true
				}
				if v.Aux != nil && v.Aux.Kind == "call" {
					switch v.Aux.Fn {
					case "runtime.newproc":
						hasNewproc = true
					case "runtime.chansend1", "runtime.chanrecv1", "runtime.selectgo":
						hasChanOp = true
					}
				}
			}
		}
	}
	if !hasAtomicOp {
		t.Errorf("expected Atomic* SSA ops in normal concurrency export")
	}
	if !hasNewproc {
		t.Errorf("expected runtime.newproc call in normal concurrency export")
	}
	if !hasChanOp {
		t.Errorf("expected channel/select runtime call in normal concurrency export")
	}
	if !hasEscTrue || !hasEscFalse {
		t.Errorf("expected localEscape(escapes=true)=%v and localNoEscape(escapes=false)=%v", hasEscTrue, hasEscFalse)
	}

	// Race build check (only when cgo/race is supported).
	if testenv.HasCGO() {
		outRace := filepath.Join(dir, "race.ssa.json")
		runGoBuild(t, dir, "-race", "-gcflags=-ssaexport="+outRace, ".")
		racePkg, _ := loadExport(t, outRace)
		validateExport(t, racePkg, ssaexport.DefaultPhase)
		var hasRaceCall bool
		for _, fn := range racePkg.Funcs {
			for _, b := range fn.Blocks {
				for _, v := range b.Values {
					if v.Aux != nil && v.Aux.Kind == "call" && strings.HasPrefix(v.Aux.Fn, "runtime.race") {
						hasRaceCall = true
					}
				}
			}
		}
		if !hasRaceCall {
			t.Errorf("expected runtime.race* calls in -race export")
		}
	}
}

func TestExportRuntimePackage(t *testing.T) {
	testenv.MustHaveGoBuild(t)
	outDir := t.TempDir()
	cmd := exec.Command(testenv.GoToolPath(t), "build", "-gcflags=runtime=-ssaexport="+outDir+"/", "runtime")
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go build runtime with -ssaexport failed: %v\n%s", err, out)
	}

	rtFile := filepath.Join(outDir, "runtime.ssa.json")
	pkg, _ := loadExport(t, rtFile)
	validateExport(t, pkg, ssaexport.DefaultPhase)

	if pkg.PkgPath != "runtime" {
		t.Fatalf("pkg_path = %q, want runtime", pkg.PkgPath)
	}
	if len(pkg.Funcs) < 200 {
		t.Fatalf("expected hundreds of runtime funcs, got %d", len(pkg.Funcs))
	}

	var hasGrowslice, hasPanicIndex bool
	for _, fn := range pkg.Funcs {
		if fn.Name == "runtime.growslice" && len(fn.Blocks) > 0 {
			hasGrowslice = true
		}
		if (fn.Name == "runtime.panicIndex" || fn.Name == "runtime.goPanicIndex") && len(fn.Blocks) > 0 {
			hasPanicIndex = true
		}
	}
	if !hasGrowslice {
		t.Errorf("expected runtime.growslice in exported runtime package")
	}
	if !hasPanicIndex {
		t.Errorf("expected runtime.panicIndex / runtime.goPanicIndex in exported runtime package")
	}
}

func TestExportInvalidPhase(t *testing.T) {
	testenv.MustHaveGoBuild(t)
	dir := t.TempDir()
	srcFile := filepath.Join(dir, "p.go")
	if err := os.WriteFile(srcFile, []byte("package p\n\nfunc F(x int) int { return x }\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command(testenv.GoToolPath(t), "tool", "compile",
		"-p", "p",
		"-o", filepath.Join(dir, "p.o"),
		"-ssaexport="+filepath.Join(dir, "p.ssa.json"),
		"-ssaexportphase=bogus_nonexistent_phase",
		srcFile,
	)
	out, err := cmd.CombinedOutput()
	if err == nil {
		t.Fatalf("expected compile to fail on invalid -ssaexportphase, but it succeeded")
	}
	if !strings.Contains(string(out), "unknown -ssaexportphase") {
		t.Fatalf("expected 'unknown -ssaexportphase' in output, got:\n%s", out)
	}
}
