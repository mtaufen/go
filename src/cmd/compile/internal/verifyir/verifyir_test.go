// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package verifyir_test

import (
	"cmd/compile/internal/verifyir"
	"crypto/sha256"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

var (
	testCompileBin string
	testCompileDir string
)

func TestMain(m *testing.M) {
	dir, err := os.MkdirTemp("", "verifyir-test-*")
	if err != nil {
		fmt.Fprintf(os.Stderr, "mkdtemp: %v\n", err)
		os.Exit(1)
	}
	testCompileDir = dir
	code := m.Run()
	os.RemoveAll(dir)
	os.Exit(code)
}

func buildTestCompile(t *testing.T) string {
	t.Helper()
	if testCompileBin != "" {
		return testCompileBin
	}
	goBin := filepath.Join(runtime.GOROOT(), "bin", "go")
	compileBin := filepath.Join(testCompileDir, "compile")
	cmd := exec.Command(goBin, "build", "-o", compileBin, "cmd/compile")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("failed to build cmd/compile: %v\n%s", err, out)
	}
	testCompileBin = compileBin
	return compileBin
}

func sha256File(t *testing.T, path string) string {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read %s: %v", path, err)
	}
	return fmt.Sprintf("%x", sha256.Sum256(data))
}

func writeFile(t *testing.T, path, content string) {
	t.Helper()
	if err := os.MkdirAll(filepath.Dir(path), 0755); err != nil {
		t.Fatalf("mkdir %s: %v", filepath.Dir(path), err)
	}
	if err := os.WriteFile(path, []byte(content), 0644); err != nil {
		t.Fatalf("write %s: %v", path, err)
	}
}

func expectedPtrSize(goarch string) int {
	switch goarch {
	case "386", "arm", "mips", "mipsle", "wasm32":
		return 4
	default:
		return 8
	}
}

// buildImportCfg uses `go build -x` on a stub package importing imports to
// collect the real cached archive paths that cmd/compile accepts via -importcfg.
// (In Go 1.28, `go list -export` may return a raw export-data blob rather than
// an archive file.)
func buildImportCfg(t *testing.T, dir string, imports []string) string {
	t.Helper()
	if len(imports) == 0 {
		return ""
	}
	stubDir := t.TempDir()
	writeFile(t, filepath.Join(stubDir, "go.mod"), "module example.com/importcfgstub\n\ngo 1.28\n")
	var stub strings.Builder
	stub.WriteString("package importcfgstub\n\n")
	for _, imp := range imports {
		fmt.Fprintf(&stub, "import _ %q\n", imp)
	}
	writeFile(t, filepath.Join(stubDir, "stub.go"), stub.String())

	goBin := filepath.Join(runtime.GOROOT(), "bin", "go")
	cmd := exec.Command(goBin, "build", "-x", ".")
	cmd.Dir = stubDir
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go build -x stub failed: %v\n%s", err, out)
	}

	// Take the last packagefile block (for the stub package itself, which imports
	// the exact direct dependencies we asked for).
	var block []string
	var cur []string
	inCfg := false
	for _, line := range strings.Split(string(out), "\n") {
		if strings.Contains(line, "/b001/importcfg <<") {
			inCfg = true
			cur = nil
			continue
		}
		if inCfg {
			if line == "EOF" {
				block = cur
				inCfg = false
				continue
			}
			if strings.HasPrefix(line, "packagefile ") {
				cur = append(cur, line)
			}
		}
	}
	if len(block) == 0 {
		t.Fatalf("failed to extract packagefile entries from go build -x output:\n%s", out)
	}

	cfgPath := filepath.Join(dir, "importcfg")
	writeFile(t, cfgPath, strings.Join(block, "\n")+"\n")
	return cfgPath
}

func TestDumpAndReadFullBodies(t *testing.T) {
	compileBin := buildTestCompile(t)
	tmp := t.TempDir()

	src := `package fixture

import (
	"sync"
	"sync/atomic"
)

type Counter struct {
	mu    sync.Mutex
	val   int64
	flag  atomic.Bool
	label string
	arr   [4]uint32
	slice []byte
}

type Stepper interface {
	Step(n int64) int64
}

func (c *Counter) Step(n int64) int64 {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.val += n
	c.flag.Store(true)
	return c.val
}

func (c Counter) Label() string {
	return c.label
}

type Box[T any] struct {
	Item T
}

func (b Box[T]) Get() T {
	return b.Item
}

func UseGeneric(x int64) int64 {
	b := Box[int64]{Item: x}
	return b.Get()
}

type EmbeddedLocker struct {
	sync.Mutex
	count int64
}

func (l *EmbeddedLocker) Inc() int64 {
	l.Lock()
	defer l.Unlock()
	l.count++
	return l.count
}

func Identity[T any](x T) T {
	return x
}

func UseQualifiedGeneric(m *sync.Mutex) *sync.Mutex {
	return Identity[*sync.Mutex](m)
}

func NonInlineableBigLoopSwitch(xs []int64, mode int, ch chan int64) int64 {
	var total int64
	for i := 0; i < len(xs); i++ {
		v := xs[i]
		switch mode {
		case 0:
			total += v
		case 1:
			total -= v
		case 2:
			total += v * 2
		case 3:
			total += v * 3
		case 4:
			total += v * 4
		case 5:
			total += v * 5
		case 6:
			total += v * 6
		case 7:
			total += v * 7
		case 8:
			total += v * 8
		case 9:
			total += v * 9
		default:
			if v < 0 {
				total += -v
			} else {
				total += v + 1
			}
		}
	}
	for i, b := range []byte("hello") {
		total += int64(i) + int64(b)
	}
	add := func(a, b int64) int64 { return a + b }
	total = add(total, 1)

	select {
	case v := <-ch:
		total += v
	default:
	}

	var s Stepper = &Counter{label: "ok"}
	total += s.Step(1)

	go func() {
		ch <- 0
	}()

	return total
}

func WithPanicRecover(trigger bool) (res int64) {
	defer func() {
		if r := recover(); r != nil {
			res = -1
		}
	}()
	if trigger {
		panic("boom")
	}
	return 42
}
`
	srcFile := filepath.Join(tmp, "fixture.go")
	writeFile(t, srcFile, src)
	importCfg := buildImportCfg(t, tmp, []string{"sync", "sync/atomic"})

	virPath := filepath.Join(tmp, "fixture.vir")
	objPath := filepath.Join(tmp, "fixture.a")
	cmd := exec.Command(compileBin,
		"-p", "example.com/fixture",
		"-complete",
		"-pack",
		"-importcfg", importCfg,
		"-o", objPath,
		"-verifyir="+virPath,
		"-verifyir-only",
		srcFile,
	)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("compile -verifyir -verifyir-only failed: %v\n%s", err, out)
	}

	if _, err := os.Stat(objPath); !os.IsNotExist(err) {
		t.Fatalf("expected no object file written with -verifyir-only, stat err=%v", err)
	}

	pkg, err := verifyir.Read(virPath)
	if err != nil {
		t.Fatalf("verifyir.Read(%s): %v", virPath, err)
	}
	if pkg.Version != verifyir.FormatVersion {
		t.Fatalf("Version = %d, want %d", pkg.Version, verifyir.FormatVersion)
	}
	if pkg.PkgPath != "example.com/fixture" {
		t.Fatalf("PkgPath = %q, want %q", pkg.PkgPath, "example.com/fixture")
	}
	wantPtrSize := expectedPtrSize(runtime.GOARCH)
	if pkg.PtrSize != wantPtrSize {
		t.Fatalf("PtrSize = %d, want %d for GOARCH=%s", pkg.PtrSize, wantPtrSize, runtime.GOARCH)
	}

	funcsByName := make(map[string]verifyir.FuncDecl)
	for _, fn := range pkg.Funcs {
		funcsByName[fn.Sym] = fn
		funcsByName[fn.Name] = fn
		if fn.IsMethod && fn.Recv != "" {
			funcsByName[fn.Recv+"."+fn.Name] = fn
		}
	}

	// Ensure non-inlineable function, interface method, value method, generic instantiation,
	// and panic/recover function all have non-empty bodies.
	for _, want := range []string{
		"NonInlineableBigLoopSwitch",
		"Step",
		"Label",
		"UseGeneric",
		"WithPanicRecover",
		"Get",
	} {
		fn, ok := funcsByName[want]
		if !ok {
			var names []string
			for _, f := range pkg.Funcs {
				names = append(names, fmt.Sprintf("%s(name=%s,recv=%s,method=%v)", f.Sym, f.Name, f.Recv, f.IsMethod))
			}
			t.Fatalf("missing function %q in dumped package; got: %s", want, strings.Join(names, ", "))
		}
		if len(fn.Body) == 0 {
			t.Errorf("function %q (%s) has empty Body", want, fn.Sym)
		}
	}
	// Verify closures exist and have bodies.
	hasClosure := false
	for _, fn := range pkg.Funcs {
		if fn.IsClosure && len(fn.Body) > 0 {
			hasClosure = true
			break
		}
	}
	if !hasClosure {
		t.Errorf("expected at least one closure FuncDecl with non-empty Body")
	}
	// Verify interface/struct types are captured.
	if len(pkg.Types) == 0 {
		t.Errorf("expected non-empty pkg.Types")
	}

	// Verify Phase 1 Core Go IR constructs are captured with no unknown nodes.
	stmtKinds := make(map[verifyir.StmtKind]int)
	exprOps := make(map[string]int)
	var walkExpr func(e verifyir.Expr)
	var walkStmt func(s verifyir.Stmt)
	walkExpr = func(e verifyir.Expr) {
		if e.Kind == verifyir.ExprUnknown {
			t.Errorf("unexpected ExprUnknown op=%q pos=%v", e.Op, e.Pos)
		}
		exprOps[e.Op]++
		for _, s := range e.Init {
			walkStmt(s)
		}
		for _, child := range []*verifyir.Expr{e.X, e.Y, e.Fun, e.Index, e.Low, e.High, e.Max, e.Key, e.Value, e.Len, e.Cap} {
			if child != nil {
				walkExpr(*child)
			}
		}
		for _, a := range e.Args {
			walkExpr(a)
		}
	}
	walkStmt = func(s verifyir.Stmt) {
		if s.Kind == verifyir.StmtUnknown {
			t.Errorf("unexpected StmtUnknown op=%q pos=%v", s.Op, s.Pos)
		}
		stmtKinds[s.Kind]++
		for _, init := range s.Init {
			walkStmt(init)
		}
		for _, e := range s.Lhs {
			walkExpr(e)
		}
		for _, e := range s.Rhs {
			walkExpr(e)
		}
		for _, e := range s.Results {
			walkExpr(e)
		}
		for _, ep := range []*verifyir.Expr{s.Target, s.Value, s.Expr, s.Cond, s.Key, s.X, s.Chan, s.Call} {
			if ep != nil {
				walkExpr(*ep)
			}
		}
		if s.Post != nil {
			walkStmt(*s.Post)
		}
		for _, bs := range s.Body {
			walkStmt(bs)
		}
		for _, es := range s.Else {
			walkStmt(es)
		}
		for _, c := range s.Cases {
			for _, le := range c.List {
				walkExpr(le)
			}
			for _, bs := range c.Body {
				walkStmt(bs)
			}
		}
		for _, c := range s.CommCases {
			if c.Comm != nil {
				walkStmt(*c.Comm)
			}
			for _, bs := range c.Body {
				walkStmt(bs)
			}
		}
	}
	for _, fn := range pkg.Funcs {
		if fn.IsWrapper {
			continue
		}
		for _, s := range fn.Body {
			walkStmt(s)
		}
	}
	for _, wantKind := range []verifyir.StmtKind{
		verifyir.StmtIf,
		verifyir.StmtFor,
		verifyir.StmtRange,
		verifyir.StmtSwitch,
		verifyir.StmtSelect,
		verifyir.StmtSend,
		verifyir.StmtGo,
		verifyir.StmtDefer,
		verifyir.StmtReturn,
	} {
		if stmtKinds[wantKind] == 0 {
			t.Errorf("expected at least one StmtKind=%d in dumped fixture IR", wantKind)
		}
	}
	for _, wantOp := range []string{"PANIC", "RECOVER", "RECV", "CLOSURE", "CALLINTER"} {
		if exprOps[wantOp] == 0 {
			t.Errorf("expected at least one expr op %q in dumped fixture IR (ops=%v)", wantOp, exprOps)
		}
	}

	// Verify generic function instantiated with a package-qualified type argument
	// preserves its full bracketed short name (does not split on '.' inside [...]).
	foundIdentity := false
	for _, fn := range pkg.Funcs {
		if strings.Contains(fn.Sym, "Identity[") {
			foundIdentity = true
			if !strings.HasPrefix(fn.Name, "Identity[") || !strings.HasSuffix(fn.Name, "]") {
				t.Errorf("garbled generic FuncDecl.Name = %q for Sym = %q", fn.Name, fn.Sym)
			}
		}
	}
	if !foundIdentity {
		t.Errorf("expected instantiated generic Identity[...] in pkg.Funcs")
	}

	// Verify promoted method calls resolve to the defining method symbol (sync.(*Mutex).Lock),
	// not the embedding outer struct (*EmbeddedLocker), and field selectors leave Sym empty.
	foundPromotedLock := false
	var checkSelectors func(s verifyir.Stmt)
	var checkExprSelectors func(e verifyir.Expr)
	checkExprSelectors = func(e verifyir.Expr) {
		if e.Kind == verifyir.ExprSelector {
			if e.Op == "DOT" || e.Op == "DOTPTR" {
				if e.Sym != "" {
					t.Errorf("field selector %s (%q) unexpectedly set Sym=%q", e.Op, e.Sel, e.Sym)
				}
			}
		}
		for _, init := range e.Init {
			checkSelectors(init)
		}
		for _, child := range []*verifyir.Expr{e.X, e.Y, e.Fun, e.Index, e.Low, e.High, e.Max, e.Key, e.Value, e.Len, e.Cap} {
			if child != nil {
				checkExprSelectors(*child)
			}
		}
		for _, a := range e.Args {
			checkExprSelectors(a)
		}
	}
	checkSelectors = func(s verifyir.Stmt) {
		for _, init := range s.Init {
			checkSelectors(init)
		}
		for _, e := range s.Lhs {
			checkExprSelectors(e)
		}
		for _, e := range s.Rhs {
			checkExprSelectors(e)
		}
		for _, e := range s.Results {
			checkExprSelectors(e)
		}
		for _, ep := range []*verifyir.Expr{s.Target, s.Value, s.Expr, s.Cond, s.Key, s.X, s.Chan, s.Call} {
			if ep != nil {
				checkExprSelectors(*ep)
			}
		}
		if s.Post != nil {
			checkSelectors(*s.Post)
		}
		for _, bs := range s.Body {
			checkSelectors(bs)
		}
		for _, es := range s.Else {
			checkSelectors(es)
		}
	}
	for _, fn := range pkg.Funcs {
		for _, s := range fn.Body {
			checkSelectors(s)
		}
		if strings.Contains(fn.Recv, "EmbeddedLocker") && fn.Name == "Inc" {
			var findLock func(e verifyir.Expr)
			findLock = func(e verifyir.Expr) {
				if e.Kind == verifyir.ExprSelector && e.Sel == "Lock" {
					foundPromotedLock = true
					if strings.Contains(e.Sym, "EmbeddedLocker") {
						t.Errorf("promoted Lock() misattributed to embedding struct: Sym=%q", e.Sym)
					}
					if e.Sym != "sync.(*Mutex).Lock" {
						t.Errorf("promoted Lock() Sym = %q, want %q", e.Sym, "sync.(*Mutex).Lock")
					}
				}
				for _, child := range []*verifyir.Expr{e.X, e.Y, e.Fun} {
					if child != nil {
						findLock(*child)
					}
				}
				for _, a := range e.Args {
					findLock(a)
				}
			}
			for _, s := range fn.Body {
				for _, ep := range []*verifyir.Expr{s.Expr, s.Call} {
					if ep != nil {
						findLock(*ep)
					}
				}
			}
		}
	}
	if !foundPromotedLock {
		t.Errorf("did not find promoted Lock() selector in (*EmbeddedLocker).Inc")
	}

	// Verify -verifyir without -verifyir-only emits both .vir and an identical .a object file.
	virPath2 := filepath.Join(tmp, "fixture2.vir")
	objPath2 := filepath.Join(tmp, "fixture2.a")
	cmd2 := exec.Command(compileBin,
		"-p", "example.com/fixture",
		"-complete",
		"-pack",
		"-importcfg", importCfg,
		"-o", objPath2,
		"-verifyir="+virPath2,
		srcFile,
	)
	if out, err := cmd2.CombinedOutput(); err != nil {
		t.Fatalf("compile -verifyir (with codegen) failed: %v\n%s", err, out)
	}
	objPathNoFlag := filepath.Join(tmp, "fixture_noflag.a")
	cmdNoFlag := exec.Command(compileBin,
		"-p", "example.com/fixture",
		"-complete",
		"-pack",
		"-importcfg", importCfg,
		"-o", objPathNoFlag,
		srcFile,
	)
	if out, err := cmdNoFlag.CombinedOutput(); err != nil {
		t.Fatalf("compile without -verifyir failed: %v\n%s", err, out)
	}
	if h1, h2 := sha256File(t, objPath2), sha256File(t, objPathNoFlag); h1 != h2 {
		t.Fatalf(".a output differed when -verifyir was enabled alongside codegen: %s vs %s", h1, h2)
	}
	pkg2, err := verifyir.Read(virPath2)
	if err != nil {
		t.Fatalf("verifyir.Read(%s): %v", virPath2, err)
	}
	if len(pkg2.Funcs) != len(pkg.Funcs) {
		t.Errorf("func count mismatch between -verifyir-only (%d) and -verifyir (%d)", len(pkg.Funcs), len(pkg2.Funcs))
	}
}

func TestNoOpWhenFlagUnsetBinaryEquivalence(t *testing.T) {
	compileBin := buildTestCompile(t)

	mainSrc := `package main

import "fmt"

func Compute(n int) int {
	sum := 0
	for i := 0; i < n; i++ {
		sum += i * 2
	}
	return sum
}

func main() {
	fmt.Println(Compute(10))
}
`
	verifySrc := `//go:build verify

package main

func verifyComputeSpec() bool {
	return Compute(10) == 90
}
`
	proofSrc := `//go:build verify

package main

func proofCompute() bool {
	return verifyComputeSpec()
}
`

	// Subtest 1: identical .a output with vs. without sibling //go:build verify files.
	t.Run("IdenticalWithAndWithoutVerifyFiles", func(t *testing.T) {
		dirWithout := t.TempDir()
		dirWith := t.TempDir()
		writeFile(t, filepath.Join(dirWithout, "main.go"), mainSrc)
		writeFile(t, filepath.Join(dirWith, "main.go"), mainSrc)
		writeFile(t, filepath.Join(dirWith, "main_verify.go"), verifySrc)
		writeFile(t, filepath.Join(dirWith, "main_proof.go"), proofSrc)

		writeFile(t, filepath.Join(dirWithout, "go.mod"), "module example.com/equiv\n\ngo 1.28\n")
		writeFile(t, filepath.Join(dirWith, "go.mod"), "module example.com/equiv\n\ngo 1.28\n")

		importCfgWithout := buildImportCfg(t, dirWithout, []string{"fmt"})
		importCfgWith := buildImportCfg(t, dirWith, []string{"fmt"})

		objWithout := filepath.Join(dirWithout, "pkg.a")
		objWith := filepath.Join(dirWith, "pkg.a")

		runCompile := func(bin, dir, importCfg, outPath string) {
			t.Helper()
			cmd := exec.Command(bin,
				"-p", "main",
				"-complete",
				"-pack",
				"-trimpath", dir,
				"-importcfg", importCfg,
				"-o", outPath,
				filepath.Join(dir, "main.go"),
			)
			if out, err := cmd.CombinedOutput(); err != nil {
				t.Fatalf("compile failed: %v\n%s", err, out)
			}
		}

		runCompile(compileBin, dirWithout, importCfgWithout, objWithout)
		runCompile(compileBin, dirWith, importCfgWith, objWith)

		h1 := sha256File(t, objWithout)
		h2 := sha256File(t, objWith)
		if h1 != h2 {
			t.Fatalf(".a digest mismatch with vs without verify/proof files: %s vs %s", h1, h2)
		}
	})

	// Subtest 2: byte-for-byte identical output vs. unmodified baseline compiler.
	t.Run("BaselineEquivalence", func(t *testing.T) {
		baselineGo := os.Getenv("VERIFY_BASELINE_GO")
		if baselineGo != "" {
			dir := t.TempDir()
			writeFile(t, filepath.Join(dir, "go.mod"), "module example.com/equiv\n\ngo 1.28\n")
			writeFile(t, filepath.Join(dir, "main.go"), mainSrc)
			writeFile(t, filepath.Join(dir, "main_verify.go"), verifySrc)
			writeFile(t, filepath.Join(dir, "main_proof.go"), proofSrc)

			outNew := filepath.Join(dir, "new.bin")
			outBase := filepath.Join(dir, "base.bin")
			newGo := filepath.Join(runtime.GOROOT(), "bin", "go")
			for _, tc := range []struct {
				name, goBin, out string
			}{
				{"new", newGo, outNew},
				{"baseline", baselineGo, outBase},
			} {
				cmd := exec.Command(tc.goBin, "build", "-trimpath", "-o", tc.out, ".")
				cmd.Dir = dir
				if out, err := cmd.CombinedOutput(); err != nil {
					t.Fatalf("%s go build failed: %v\n%s", tc.name, err, out)
				}
			}
			hNew := sha256File(t, outNew)
			hBase := sha256File(t, outBase)
			if hNew != hBase {
				t.Fatalf("binary SHA-256 mismatch vs VERIFY_BASELINE_GO: new=%s baseline=%s", hNew, hBase)
			}
			return
		}

		baselineCompile := os.Getenv("VERIFY_BASELINE_COMPILE")
		if baselineCompile == "" {
			t.Skip("no unmodified baseline compiler configured via VERIFY_BASELINE_GO or VERIFY_BASELINE_COMPILE")
		}

		dir := t.TempDir()
		writeFile(t, filepath.Join(dir, "go.mod"), "module example.com/equiv\n\ngo 1.28\n")
		writeFile(t, filepath.Join(dir, "main.go"), mainSrc)
		writeFile(t, filepath.Join(dir, "main_verify.go"), verifySrc)
		writeFile(t, filepath.Join(dir, "main_proof.go"), proofSrc)
		importCfg := buildImportCfg(t, dir, []string{"fmt"})

		outNew := filepath.Join(dir, "new.a")
		outBase := filepath.Join(dir, "base.a")
		for _, tc := range []struct {
			name, bin, out string
		}{
			{"new", compileBin, outNew},
			{"baseline", baselineCompile, outBase},
		} {
			cmd := exec.Command(tc.bin,
				"-p", "main",
				"-complete",
				"-pack",
				"-trimpath", dir,
				"-importcfg", importCfg,
				"-o", tc.out,
				filepath.Join(dir, "main.go"),
			)
			if out, err := cmd.CombinedOutput(); err != nil {
				t.Fatalf("%s compile failed: %v\n%s", tc.name, err, out)
			}
		}
		hNew := sha256File(t, outNew)
		hBase := sha256File(t, outBase)
		if hNew != hBase {
			t.Fatalf(".a SHA-256 mismatch vs baseline compile: new=%s baseline=%s", hNew, hBase)
		}
	})
}

func TestMethodRecvName(t *testing.T) {
	compileBin := buildTestCompile(t)
	src := `package recvname

type S struct {
	v int
}

func (s *S) Unused() int {
	return 42
}

func (m *S) Reassigned() int {
	m = &S{v: 7}
	return m.v
}

func (r *S) Captured() func() int {
	return func() int {
		return r.v
	}
}

func (_ S) Blank() int {
	return 1
}

func (S) Unnamed() int {
	return 2
}
`
	dir := t.TempDir()
	srcPath := filepath.Join(dir, "recv.go")
	virPath := filepath.Join(dir, "recv.vir")
	writeFile(t, srcPath, src)

	cmd := exec.Command(compileBin, "-p", "example.com/recvname", "-complete", "-verifyir="+virPath, "-verifyir-only", "-o", filepath.Join(dir, "recv.o"), srcPath)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("compile -verifyir-only failed: %v\n%s", err, out)
	}

	pkg, err := verifyir.Read(virPath)
	if err != nil {
		t.Fatalf("verifyir.Read: %v", err)
	}

	got := make(map[string]verifyir.FuncDecl)
	for _, fn := range pkg.Funcs {
		if fn.IsMethod && !fn.IsWrapper && !fn.IsClosure {
			got[fn.Name] = fn
		}
	}

	for name, wantRecv := range map[string]string{
		"Unused":     "s",
		"Reassigned": "m",
		"Captured":   "r",
		"Blank":      "_",
		"Unnamed":    "",
	} {
		fn, ok := got[name]
		if !ok {
			t.Fatalf("missing method %q in dumped package", name)
		}
		if fn.RecvName != wantRecv {
			t.Errorf("method %s RecvName = %q, want %q", name, fn.RecvName, wantRecv)
		}
	}
}

