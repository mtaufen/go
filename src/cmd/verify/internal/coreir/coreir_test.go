// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package coreir

import (
	"cmd/internal/verifyir"
	"errors"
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
	dir, err := os.MkdirTemp("", "coreir-test-*")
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

func buildImportCfg(t *testing.T, dir string, imports []string) string {
	t.Helper()
	if len(imports) == 0 {
		return ""
	}
	stubDir := t.TempDir()
	if err := os.WriteFile(filepath.Join(stubDir, "go.mod"), []byte("module example.com/coreirstub\n\ngo 1.28\n"), 0644); err != nil {
		t.Fatal(err)
	}
	var stub strings.Builder
	stub.WriteString("package coreirstub\n\n")
	for _, imp := range imports {
		fmt.Fprintf(&stub, "import _ %q\n", imp)
	}
	if err := os.WriteFile(filepath.Join(stubDir, "stub.go"), []byte(stub.String()), 0644); err != nil {
		t.Fatal(err)
	}

	goBin := filepath.Join(runtime.GOROOT(), "bin", "go")
	cmd := exec.Command(goBin, "build", "-x", ".")
	cmd.Dir = stubDir
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go build -x stub failed: %v\n%s", err, out)
	}

	var block, cur []string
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
	if err := os.WriteFile(cfgPath, []byte(strings.Join(block, "\n")+"\n"), 0644); err != nil {
		t.Fatal(err)
	}
	return cfgPath
}

func compileToVIR(t *testing.T, compileBin, pkgPath, source string, imports []string) *verifyir.Package {
	t.Helper()
	tmp := t.TempDir()
	srcFile := filepath.Join(tmp, "pkg.go")
	virFile := filepath.Join(tmp, "pkg.vir")
	objFile := filepath.Join(tmp, "pkg.o")
	if err := os.WriteFile(srcFile, []byte(source), 0644); err != nil {
		t.Fatal(err)
	}

	args := []string{"-p", pkgPath, "-verifyir=" + virFile, "-o", objFile}
	if cfg := buildImportCfg(t, tmp, imports); cfg != "" {
		args = append(args, "-importcfg", cfg)
	}
	args = append(args, srcFile)

	cmd := exec.Command(compileBin, args...)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("cmd/compile -verifyir failed: %v\n%s", err, out)
	}
	pkg, err := verifyir.Read(virFile)
	if err != nil {
		t.Fatalf("verifyir.Read(%s): %v", virFile, err)
	}
	return pkg
}

func TestLowerFixedWidthIntsAndPtrSize(t *testing.T) {
	makePkg := func(ptrSize int) *verifyir.Package {
		return &verifyir.Package{
			Version: verifyir.FormatVersion,
			PkgPath: "example.com/ints",
			PtrSize: ptrSize,
			Funcs: []verifyir.FuncDecl{
				{
					Sym:  "example.com/ints.Add",
					Name: "Add",
					Params: []verifyir.Var{
						{Name: "a", Type: verifyir.TypeDesc{Kind: verifyir.TypeInt}},
						{Name: "b", Type: verifyir.TypeDesc{Kind: verifyir.TypeUint}},
						{Name: "p", Type: verifyir.TypeDesc{Kind: verifyir.TypeUintptr}},
						{Name: "i8", Type: verifyir.TypeDesc{Kind: verifyir.TypeInt8}},
						{Name: "i16", Type: verifyir.TypeDesc{Kind: verifyir.TypeInt16}},
						{Name: "i32", Type: verifyir.TypeDesc{Kind: verifyir.TypeInt32}},
						{Name: "i64", Type: verifyir.TypeDesc{Kind: verifyir.TypeInt64}},
						{Name: "u8", Type: verifyir.TypeDesc{Kind: verifyir.TypeUint8}},
						{Name: "u16", Type: verifyir.TypeDesc{Kind: verifyir.TypeUint16}},
						{Name: "u32", Type: verifyir.TypeDesc{Kind: verifyir.TypeUint32}},
						{Name: "u64", Type: verifyir.TypeDesc{Kind: verifyir.TypeUint64}},
					},
					Results: []verifyir.Var{
						{Name: "", Type: verifyir.TypeDesc{Kind: verifyir.TypeInt}},
					},
					Body: []verifyir.Stmt{
						{
							Kind: verifyir.StmtReturn,
							Op:   "RETURN",
							Results: []verifyir.Expr{
								{
									Kind: verifyir.ExprIdent,
									Op:   "NAME",
									Name: "a",
									Type: verifyir.TypeDesc{Kind: verifyir.TypeInt},
								},
							},
						},
					},
				},
			},
		}
	}

	cases := []struct {
		ptrSize  int
		wantInt  TypeKind
		wantUint TypeKind
		wantBits int
	}{
		{ptrSize: 8, wantInt: TypeInt64, wantUint: TypeUint64, wantBits: 64},
		{ptrSize: 4, wantInt: TypeInt32, wantUint: TypeUint32, wantBits: 32},
	}

	for _, tc := range cases {
		t.Run(fmt.Sprintf("PtrSize=%d", tc.ptrSize), func(t *testing.T) {
			prog, err := Lower(makePkg(tc.ptrSize))
			if err != nil {
				t.Fatalf("Lower failed: %v", err)
			}
			if prog.PtrSize != tc.ptrSize {
				t.Fatalf("prog.PtrSize = %d, want %d", prog.PtrSize, tc.ptrSize)
			}
			fn := prog.Funcs["example.com/ints.Add"]
			if fn == nil {
				t.Fatalf("missing lowered function example.com/ints.Add")
			}

			intParam := fn.Params[0].Type
			if intParam.Kind != tc.wantInt || intParam.Bits != tc.wantBits || !intParam.Signed {
				t.Fatalf("int param = %+v, want kind=%v bits=%d signed=true", intParam, tc.wantInt, tc.wantBits)
			}
			uintParam := fn.Params[1].Type
			if uintParam.Kind != tc.wantUint || uintParam.Bits != tc.wantBits || uintParam.Signed {
				t.Fatalf("uint param = %+v, want kind=%v bits=%d signed=false", uintParam, tc.wantUint, tc.wantBits)
			}
			uintptrParam := fn.Params[2].Type
			if uintptrParam.Kind != TypeUintptr || uintptrParam.Bits != tc.wantBits || uintptrParam.Signed {
				t.Fatalf("uintptr param = %+v, want kind=%v bits=%d signed=false", uintptrParam, TypeUintptr, tc.wantBits)
			}
			resType := fn.Results[0].Type
			if resType.Kind != tc.wantInt || resType.Bits != tc.wantBits || !resType.Signed {
				t.Fatalf("result type = %+v, want kind=%v bits=%d signed=true", resType, tc.wantInt, tc.wantBits)
			}

			// Fixed-width ints must retain exact bit widths regardless of PtrSize.
			wantFixed := []struct {
				idx    int
				kind   TypeKind
				bits   int
				signed bool
			}{
				{3, TypeInt8, 8, true},
				{4, TypeInt16, 16, true},
				{5, TypeInt32, 32, true},
				{6, TypeInt64, 64, true},
				{7, TypeUint8, 8, false},
				{8, TypeUint16, 16, false},
				{9, TypeUint32, 32, false},
				{10, TypeUint64, 64, false},
			}
			for _, w := range wantFixed {
				got := fn.Params[w.idx].Type
				if got.Kind != w.kind || got.Bits != w.bits || got.Signed != w.signed {
					t.Errorf("param[%d] = %+v, want kind=%v bits=%d signed=%v", w.idx, got, w.kind, w.bits, w.signed)
				}
			}
		})
	}

	// Reject invalid PtrSize explicitly.
	if _, err := Lower(makePkg(3)); err == nil {
		t.Fatal("expected error for invalid PtrSize=3")
	}
}

func TestLowerDeferPanicRecoverAndConcurrency(t *testing.T) {
	compileBin := buildTestCompile(t)

	source := `package conc

import (
	"sync"
	"sync/atomic"
)

type Worker interface {
	Run(x int64) int64
}

type State struct {
	mu   sync.Mutex
	flag atomic.Bool
	val  int64
}

func (s *State) Run(x int64) int64 {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.val += x
	s.flag.Store(true)
	return s.val
}

func Exercise(s *State, w Worker, n int64) (out int64) {
	defer func() {
		if r := recover(); r != nil {
			out = -1
		}
	}()
	defer s.mu.Unlock()
	s.mu.Lock()

	unbuf := make(chan int64)
	buf := make(chan int64, 2)
	go func() {
		buf <- n
		close(buf)
	}()

	select {
	case v := <-buf:
		out = v
	case unbuf <- n:
		out = n
	default:
		out = 0
	}

	if n < 0 {
		panic("negative")
	}
	atomic.AddInt64(&s.val, out)
	return w.Run(out)
}
`
	pkg := compileToVIR(t, compileBin, "example.com/conc", source, []string{"sync", "sync/atomic"})
	prog, err := Lower(pkg)
	if err != nil {
		t.Fatalf("Lower failed: %v", err)
	}

	// Verify sync.Mutex lowered as TypeMutex.
	if mt, ok := prog.Types["sync.Mutex"]; !ok || mt.Kind != TypeMutex {
		t.Fatalf("expected prog.Types[sync.Mutex] with Kind=TypeMutex, got %+v (ok=%v)", mt, ok)
	}

	ex := prog.Funcs["example.com/conc.Exercise"]
	if ex == nil {
		t.Fatalf("missing lowered function example.com/conc.Exercise; have %v", funcKeys(prog))
	}
	if !ex.HasDefer {
		t.Fatal("expected Exercise.HasDefer == true")
	}

	var (
		deferCount  int
		panicCount  int
		recovCount  int
		goCount     int
		closeCount  int
		sendCount   int
		recvCount   int
		selectCount int
		lockCount   int
		unlockCount int
		atomicCount int
		ifaceCount  int
		unbufMake   int
		bufMake     int
	)

	var walkExpr func(e *Expr)
	var walkStmt func(s Stmt)

	walkExpr = func(e *Expr) {
		if e == nil {
			return
		}
		switch e.Kind {
		case ExprRecover:
			recovCount++
		case ExprPanic:
			panicCount++
		case ExprClose:
			closeCount++
		case ExprRecv:
			recvCount++
		case ExprMake:
			if e.Type.Kind == TypeChan {
				if e.Len == nil {
					unbufMake++
				} else {
					bufMake++
				}
			}
		case ExprCall:
			switch e.CallKind {
			case CallMutexLock:
				lockCount++
			case CallMutexUnlock:
				unlockCount++
			case CallAtomic:
				atomicCount++
			case CallInterface:
				ifaceCount++
			}
		}
		walkExpr(e.X)
		walkExpr(e.Y)
		walkExpr(e.Fun)
		walkExpr(e.Index)
		walkExpr(e.Low)
		walkExpr(e.High)
		walkExpr(e.Max)
		walkExpr(e.Key)
		walkExpr(e.Value)
		walkExpr(e.Len)
		walkExpr(e.Cap)
		for i := range e.Args {
			walkExpr(&e.Args[i])
		}
	}

	walkStmt = func(s Stmt) {
		switch s.Kind {
		case StmtDefer:
			deferCount++
			if !s.DeferLIFO {
				t.Errorf("expected DeferLIFO=true on StmtDefer %+v", s)
			}
			walkExpr(s.Call)
		case StmtGo:
			goCount++
			walkExpr(s.Call)
		case StmtPanic:
			panicCount++
			walkExpr(s.Value)
		case StmtClose:
			closeCount++
			walkExpr(s.Chan)
		case StmtSend:
			sendCount++
			walkExpr(s.Chan)
			walkExpr(s.Value)
		case StmtSelect:
			selectCount++
			if !s.Nondet {
				t.Errorf("expected Nondet=true on StmtSelect")
			}
			for _, cc := range s.CommCases {
				if cc.Comm != nil {
					walkStmt(*cc.Comm)
				}
				for _, bs := range cc.Body {
					walkStmt(bs)
				}
			}
		}
		for _, is := range s.Init {
			walkStmt(is)
		}
		for _, bs := range s.Body {
			walkStmt(bs)
		}
		for _, es := range s.Else {
			walkStmt(es)
		}
		for _, lhs := range s.Lhs {
			l := lhs
			walkExpr(&l)
		}
		for _, rhs := range s.Rhs {
			r := rhs
			walkExpr(&r)
		}
		walkExpr(s.Target)
		walkExpr(s.Value)
		walkExpr(s.Expr)
		walkExpr(s.Cond)
		if s.Post != nil {
			walkStmt(*s.Post)
		}
		walkExpr(s.Key)
		walkExpr(s.X)
		for _, res := range s.Results {
			r := res
			walkExpr(&r)
		}
		walkExpr(s.Chan)
		walkExpr(s.Call)
	}

	for _, fn := range prog.Funcs {
		for _, s := range fn.Body {
			walkStmt(s)
		}
	}

	if deferCount < 3 {
		t.Errorf("deferCount = %d, want >= 3", deferCount)
	}
	if panicCount < 1 {
		t.Errorf("panicCount = %d, want >= 1", panicCount)
	}
	if recovCount < 1 {
		t.Errorf("recovCount = %d, want >= 1", recovCount)
	}
	if goCount < 1 {
		t.Errorf("goCount = %d, want >= 1", goCount)
	}
	if closeCount < 1 {
		t.Errorf("closeCount = %d, want >= 1", closeCount)
	}
	if sendCount < 2 {
		t.Errorf("sendCount = %d, want >= 2", sendCount)
	}
	if recvCount < 1 {
		t.Errorf("recvCount = %d, want >= 1", recvCount)
	}
	if selectCount < 1 {
		t.Errorf("selectCount = %d, want >= 1", selectCount)
	}
	if lockCount < 2 {
		t.Errorf("lockCount = %d, want >= 2", lockCount)
	}
	if unlockCount < 2 {
		t.Errorf("unlockCount = %d, want >= 2", unlockCount)
	}
	if atomicCount < 2 {
		t.Errorf("atomicCount = %d, want >= 2", atomicCount)
	}
	if ifaceCount < 1 {
		t.Errorf("ifaceCount = %d, want >= 1", ifaceCount)
	}
	if unbufMake < 1 {
		t.Errorf("unbufMake = %d, want >= 1", unbufMake)
	}
	if bufMake < 1 {
		t.Errorf("bufMake = %d, want >= 1", bufMake)
	}

	// Unsupported construct outside Phase 1: reflect.
	reflectSrc := `package badreflect

import "reflect"

func Inspect(x any) string {
	return reflect.TypeOf(x).String()
}
`
	reflectPkg := compileToVIR(t, compileBin, "example.com/badreflect", reflectSrc, []string{"reflect"})
	_, err = Lower(reflectPkg)
	if err == nil {
		t.Fatal("expected unsupported-construct error for package importing reflect")
	}
	var unsupp *UnsupportedError
	if !errors.As(err, &unsupp) {
		t.Fatalf("expected *UnsupportedError, got %T: %v", err, err)
	}
	if !strings.Contains(unsupp.Error(), "reflect") {
		t.Fatalf("expected error mentioning reflect, got: %v", unsupp)
	}

	// Also verify unsupported construct error for map/float/unsafe in synthetic fixtures.
	unsupportedFixtures := []struct {
		name string
		pkg  *verifyir.Package
		want string
	}{
		{
			name: "map type",
			pkg: &verifyir.Package{
				Version: verifyir.FormatVersion,
				PkgPath: "example.com/badmap",
				PtrSize: 8,
				Funcs: []verifyir.FuncDecl{{
					Sym:    "example.com/badmap.F",
					Name:   "F",
					Params: []verifyir.Var{{Name: "m", Type: verifyir.TypeDesc{Kind: verifyir.TypeMap, Key: &verifyir.TypeDesc{Kind: verifyir.TypeString}, Elem: &verifyir.TypeDesc{Kind: verifyir.TypeInt}}}},
				}},
			},
			want: "map",
		},
		{
			name: "float64 type",
			pkg: &verifyir.Package{
				Version: verifyir.FormatVersion,
				PkgPath: "example.com/badfloat",
				PtrSize: 8,
				Funcs: []verifyir.FuncDecl{{
					Sym:    "example.com/badfloat.F",
					Name:   "F",
					Params: []verifyir.Var{{Name: "x", Type: verifyir.TypeDesc{Kind: verifyir.TypeFloat64}}},
				}},
			},
			want: "float",
		},
		{
			name: "reflect call without import list",
			pkg: &verifyir.Package{
				Version: verifyir.FormatVersion,
				PkgPath: "example.com/badreflectcall",
				PtrSize: 8,
				Funcs: []verifyir.FuncDecl{{
					Sym:  "example.com/badreflectcall.F",
					Name: "F",
					Body: []verifyir.Stmt{{
						Kind: verifyir.StmtExpr,
						Op:   "CALLFUNC",
						Expr: &verifyir.Expr{
							Kind: verifyir.ExprCall,
							Op:   "CALLFUNC",
							Fun:  &verifyir.Expr{Kind: verifyir.ExprIdent, Op: "NAME", Name: "ValueOf", Sym: "reflect.ValueOf"},
						},
					}},
				}},
			},
			want: "reflect",
		},
	}
	for _, tc := range unsupportedFixtures {
		t.Run(tc.name, func(t *testing.T) {
			_, err := Lower(tc.pkg)
			if err == nil {
				t.Fatalf("expected *UnsupportedError for %s", tc.name)
			}
			var u *UnsupportedError
			if !errors.As(err, &u) {
				t.Fatalf("expected *UnsupportedError, got %T: %v", err, err)
			}
			if !strings.Contains(strings.ToLower(u.Error()), tc.want) {
				t.Errorf("error %q does not mention %q", u.Error(), tc.want)
			}
		})
	}
}

func TestAnchorStabilityAndMismatchDiagnostic(t *testing.T) {
	compileBin := buildTestCompile(t)

	versionA := `package anchorpkg

import "sync"

func Process(mu *sync.Mutex, n int64) int64 {
	mu.Lock()
	defer mu.Unlock()
	var sum int64
retry:
	for i := int64(0); i < n; i++ {
		for j := int64(0); j < i; j++ {
			sum += j
		}
	}
	if sum < 0 {
		goto retry
	}
	for k := int64(0); k < n; k++ {
		sum += k
	}
	return sum
}
`

	versionB := `package anchorpkg

import "sync"

// Extra comments and blank lines shift every single line number.

func unrelatedHelper(a, b int64) int64 {
	// Adding loops and calls above Process must not affect Process's anchors.
	for i := int64(0); i < a; i++ {
		b += i
	}
	return b
}

// Another comment block.


func Process(mu *sync.Mutex, n int64) int64 {
	// Inside Process comment.
	mu.Lock()

	defer mu.Unlock()

	var sum int64

retry:
	for i := int64(0); i < n; i++ {
		// Nested loop comment.
		for j := int64(0); j < i; j++ {
			sum += j
		}
	}

	if sum < 0 {
		goto retry
	}

	for k := int64(0); k < n; k++ {
		sum += k
	}

	return sum
}
`

	versionC := `package anchorpkg

import "sync"

func Process(mu *sync.Mutex, n int64) int64 {
	mu.Lock()
	defer mu.Unlock()
	var sum int64
retry:
	for i := int64(0); i < n; i++ {
		for j := int64(0); j < i; j++ {
			sum += j
		}
	}
	if sum < 0 {
		goto retry
	}
	return sum
}
`

	pkgA := compileToVIR(t, compileBin, "example.com/anchorpkg", versionA, []string{"sync"})
	pkgB := compileToVIR(t, compileBin, "example.com/anchorpkg", versionB, []string{"sync"})
	pkgC := compileToVIR(t, compileBin, "example.com/anchorpkg", versionC, []string{"sync"})

	progA, err := Lower(pkgA)
	if err != nil {
		t.Fatalf("Lower(A) failed: %v", err)
	}
	progB, err := Lower(pkgB)
	if err != nil {
		t.Fatalf("Lower(B) failed: %v", err)
	}
	progC, err := Lower(pkgC)
	if err != nil {
		t.Fatalf("Lower(C) failed: %v", err)
	}

	keys := []struct {
		key      AnchorKey
		wantPath string
	}{
		{
			key:      AnchorKey{PkgPath: "example.com/anchorpkg", FuncSym: "example.com/anchorpkg.Process", Kind: "loop", Index: 0},
			wantPath: "loop[0]",
		},
		{
			key:      AnchorKey{PkgPath: "example.com/anchorpkg", FuncSym: "example.com/anchorpkg.Process", Kind: "loop", Name: "loop[0]", Index: 0},
			wantPath: "loop[0]/loop[0]",
		},
		{
			key:      AnchorKey{PkgPath: "example.com/anchorpkg", FuncSym: "example.com/anchorpkg.Process", Kind: "loop", Index: 1},
			wantPath: "loop[1]",
		},
		{
			key:      AnchorKey{PkgPath: "example.com/anchorpkg", FuncSym: "example.com/anchorpkg.Process", Kind: "label", Name: "retry"},
			wantPath: "label[retry]",
		},
		{
			key:      AnchorKey{PkgPath: "example.com/anchorpkg", FuncSym: "example.com/anchorpkg.Process", Kind: "call", Name: "mu.Lock", Index: 0},
			wantPath: "call[mu.Lock][0]",
		},
		{
			key:      AnchorKey{PkgPath: "example.com/anchorpkg", FuncSym: "example.com/anchorpkg.Process", Kind: "call", Name: "example.com/anchorpkg.Process.deferwrap1", Index: 0},
			wantPath: "call[example.com/anchorpkg.Process.deferwrap1][0]",
		},
		{
			key:      AnchorKey{PkgPath: "example.com/anchorpkg", FuncSym: "example.com/anchorpkg.Process.deferwrap1", Kind: "call", Name: "sync.(*Mutex).Unlock", Index: 0},
			wantPath: "call[sync.(*Mutex).Unlock][0]",
		},
	}

	for _, tc := range keys {
		gotA, err := ResolveAnchor(progA, tc.key)
		if err != nil {
			t.Fatalf("ResolveAnchor(A, %+v) failed: %v", tc.key, err)
		}
		gotB, err := ResolveAnchor(progB, tc.key)
		if err != nil {
			t.Fatalf("ResolveAnchor(B, %+v) failed: %v", tc.key, err)
		}
		if gotA.Path != tc.wantPath {
			t.Errorf("version A path for %+v = %q, want %q", tc.key, gotA.Path, tc.wantPath)
		}
		if gotB.Path != gotA.Path || gotB.NodeKind != gotA.NodeKind {
			t.Errorf("anchor drift between A (%+v) and B (%+v) for key %+v", gotA, gotB, tc.key)
		}
	}

	// Version C removes the 2nd top-level loop (index 1).
	missingKey := AnchorKey{
		PkgPath: "example.com/anchorpkg",
		FuncSym: "example.com/anchorpkg.Process",
		Kind:    "loop",
		Index:   1,
	}
	_, err = ResolveAnchor(progC, missingKey)
	if err == nil {
		t.Fatal("expected mismatch error for missing loop[1] in version C")
	}
	var mismatch *AnchorMismatchError
	if !errors.As(err, &mismatch) {
		t.Fatalf("expected *AnchorMismatchError, got %T: %v", err, err)
	}
	if mismatch.MissingIndex != 1 {
		t.Errorf("mismatch.MissingIndex = %d, want 1", mismatch.MissingIndex)
	}
	if mismatch.ActualCount != 1 {
		t.Errorf("mismatch.ActualCount = %d, want 1", mismatch.ActualCount)
	}
	msg := mismatch.Error()
	if !strings.Contains(msg, "loop[1]") || !strings.Contains(msg, "1") || !strings.Contains(msg, "loop[0]") {
		t.Errorf("mismatch diagnostic %q missing expected index/count/available loops", msg)
	}
	if strings.Contains(strings.ToLower(msg), "line ") {
		t.Errorf("mismatch diagnostic must not reference line numbers: %q", msg)
	}
}

func funcKeys(prog *Program) []string {
	keys := make([]string, 0, len(prog.Funcs))
	for k := range prog.Funcs {
		keys = append(keys, k)
	}
	return keys
}

func TestResolveCallAnchorCrossScopeNoAlias(t *testing.T) {
	lockCall := func() verifyir.Expr {
		return verifyir.Expr{
			Kind: verifyir.ExprCall,
			Op:   "CALLFUNC",
			Fun: &verifyir.Expr{
				Kind: verifyir.ExprSelector,
				Op:   "METHEXPR",
				Sel:  "Lock",
				Sym:  "sync.(*Mutex).Lock",
				X:    &verifyir.Expr{Kind: verifyir.ExprType, Op: "TYPE"},
			},
			Args: []verifyir.Expr{
				{Kind: verifyir.ExprIdent, Op: "NAME", Name: "mu"},
			},
		}
	}

	pkg := &verifyir.Package{
		Version: verifyir.FormatVersion,
		PkgPath: "example.com/calls",
		PtrSize: 8,
		Funcs: []verifyir.FuncDecl{
			{
				Sym:  "example.com/calls.Run",
				Name: "Run",
				Body: []verifyir.Stmt{
					{
						Kind: verifyir.StmtFor,
						Op:   "FOR",
						Body: []verifyir.Stmt{
							{Kind: verifyir.StmtExpr, Op: "CALLFUNC", Expr: ptrExpr(lockCall())},
						},
					},
					{Kind: verifyir.StmtExpr, Op: "CALLFUNC", Expr: ptrExpr(lockCall())},
				},
			},
		},
	}

	prog, err := Lower(pkg)
	if err != nil {
		t.Fatalf("Lower failed: %v", err)
	}

	got0, err := ResolveAnchor(prog, AnchorKey{
		PkgPath: "example.com/calls",
		FuncSym: "example.com/calls.Run",
		Kind:    "call",
		Name:    "mu.Lock",
		Index:   0,
	})
	if err != nil {
		t.Fatalf("ResolveAnchor(Index=0) failed: %v", err)
	}
	if got0.Path != "loop[0]/call[mu.Lock][0]" {
		t.Fatalf("Index=0 path = %q, want %q", got0.Path, "loop[0]/call[mu.Lock][0]")
	}

	got1, err := ResolveAnchor(prog, AnchorKey{
		PkgPath: "example.com/calls",
		FuncSym: "example.com/calls.Run",
		Kind:    "call",
		Name:    "mu.Lock",
		Index:   1,
	})
	if err != nil {
		t.Fatalf("ResolveAnchor(Index=1) failed: %v", err)
	}
	if got1.Path != "call[mu.Lock][0]" {
		t.Fatalf("Index=1 path = %q, want %q", got1.Path, "call[mu.Lock][0]")
	}
	if got0.Path == got1.Path {
		t.Fatalf("Index=0 and Index=1 aliased to the same target %q", got0.Path)
	}

	_, err = ResolveAnchor(prog, AnchorKey{
		PkgPath: "example.com/calls",
		FuncSym: "example.com/calls.Run",
		Kind:    "call",
		Name:    "mu.Lock",
		Index:   2,
	})
	var mismatch *AnchorMismatchError
	if !errors.As(err, &mismatch) {
		t.Fatalf("expected *AnchorMismatchError for Index=2, got %T: %v", err, err)
	}
	if mismatch.ActualCount != 2 || mismatch.MissingIndex != 2 {
		t.Errorf("mismatch = {MissingIndex:%d ActualCount:%d}, want {2, 2}", mismatch.MissingIndex, mismatch.ActualCount)
	}
	msg := mismatch.Error()
	if !strings.Contains(msg, "available calls: [loop[0]/call[mu.Lock][0], call[mu.Lock][0]]") {
		t.Errorf("unexpected mismatch diagnostic: %q", msg)
	}
}

func TestResolveAnchorMissingFuncDiagnostic(t *testing.T) {
	pkg := &verifyir.Package{
		Version: verifyir.FormatVersion,
		PkgPath: "foo",
		PtrSize: 8,
		Funcs: []verifyir.FuncDecl{
			{Sym: "foo.A", Name: "A"},
			{Sym: "foo.B", Name: "B"},
		},
	}
	prog, err := Lower(pkg)
	if err != nil {
		t.Fatalf("Lower failed: %v", err)
	}

	_, err = ResolveAnchor(prog, AnchorKey{
		PkgPath: "foo",
		FuncSym: "foo.Bar",
		Kind:    "loop",
		Index:   0,
	})
	var mismatch *AnchorMismatchError
	if !errors.As(err, &mismatch) {
		t.Fatalf("expected *AnchorMismatchError, got %T: %v", err, err)
	}
	msg := mismatch.Error()
	if strings.Contains(msg, "available loops:") {
		t.Errorf("missing-function error mislabeled functions as loops: %q", msg)
	}
	if !strings.Contains(msg, "available funcs: [foo.A, foo.B]") {
		t.Errorf("missing-function error should list available funcs: %q", msg)
	}

	_, err = ResolveAnchor(prog, AnchorKey{
		PkgPath: "other",
		FuncSym: "other.A",
		Kind:    "loop",
		Index:   0,
	})
	if !errors.As(err, &mismatch) {
		t.Fatalf("expected *AnchorMismatchError for package mismatch, got %T: %v", err, err)
	}
	pkgMsg := mismatch.Error()
	if strings.Contains(pkgMsg, "available loops:") {
		t.Errorf("package mismatch error mislabeled anchor kind: %q", pkgMsg)
	}
}

func TestLowerPreservesExprInitOnPanicCloseParen(t *testing.T) {
	intTy := verifyir.TypeDesc{Kind: verifyir.TypeInt64}
	strTy := verifyir.TypeDesc{Kind: verifyir.TypeString}
	chanTy := verifyir.TypeDesc{Kind: verifyir.TypeChan, ChanDir: verifyir.ChanBoth, Elem: &intTy}

	mkInitStmt := func(name string) verifyir.Stmt {
		return verifyir.Stmt{
			Kind: verifyir.StmtAssign,
			Op:   "AS",
			Lhs:  []verifyir.Expr{{Kind: verifyir.ExprIdent, Op: "ONAME", Name: name, Type: intTy}},
			Rhs:  []verifyir.Expr{{Kind: verifyir.ExprLit, Op: "LITERAL", Type: intTy, Lit: &verifyir.LitVal{Kind: verifyir.LitInt, Exact: "1"}}},
		}
	}

	pkg := &verifyir.Package{
		Version: verifyir.FormatVersion,
		PkgPath: "example.com/initkeep",
		PtrSize: 8,
		Funcs: []verifyir.FuncDecl{
			{
				Sym:  "example.com/initkeep.F",
				Name: "F",
				Body: []verifyir.Stmt{
					{
						Kind: verifyir.StmtExpr,
						Op:   "CALL",
						Init: []verifyir.Stmt{mkInitStmt("s_panic")},
						Expr: &verifyir.Expr{
							Kind: verifyir.ExprUnary,
							Op:   "PANIC",
							Init: []verifyir.Stmt{mkInitStmt("e_panic")},
							X:    ptrExpr(verifyir.Expr{Kind: verifyir.ExprLit, Op: "LITERAL", Type: strTy, Lit: &verifyir.LitVal{Kind: verifyir.LitString, Text: "boom"}}),
						},
					},
					{
						Kind: verifyir.StmtExpr,
						Op:   "CALL",
						Init: []verifyir.Stmt{mkInitStmt("s_close")},
						Expr: &verifyir.Expr{
							Kind: verifyir.ExprUnary,
							Op:   "CLOSE",
							Init: []verifyir.Stmt{mkInitStmt("e_close")},
							X:    ptrExpr(verifyir.Expr{Kind: verifyir.ExprIdent, Op: "ONAME", Name: "ch", Type: chanTy}),
						},
					},
					{
						Kind: verifyir.StmtAssign,
						Op:   "AS",
						Lhs:  []verifyir.Expr{{Kind: verifyir.ExprIdent, Op: "ONAME", Name: "y", Type: intTy}},
						Rhs: []verifyir.Expr{{
							Kind: verifyir.ExprParen,
							Op:   "PAREN",
							Type: intTy,
							Init: []verifyir.Stmt{mkInitStmt("outer_paren")},
							X: ptrExpr(verifyir.Expr{
								Kind: verifyir.ExprIdent,
								Op:   "ONAME",
								Name: "x",
								Type: intTy,
								Init: []verifyir.Stmt{mkInitStmt("inner_paren")},
							}),
						}},
					},
				},
			},
		},
	}

	prog, err := Lower(pkg)
	if err != nil {
		t.Fatalf("Lower failed: %v", err)
	}
	fn := prog.Funcs["example.com/initkeep.F"]
	if fn == nil || len(fn.Body) != 3 {
		t.Fatalf("expected 3 statements in lowered body, got %+v", fn)
	}

	assertInitNames := func(label string, initStmts []Stmt, want []string) {
		t.Helper()
		if len(initStmts) != len(want) {
			t.Fatalf("%s: got %d init stmts, want %d (%v)", label, len(initStmts), len(want), want)
		}
		for i, w := range want {
			if len(initStmts[i].Lhs) != 1 || initStmts[i].Lhs[0].Name != w {
				t.Errorf("%s: init[%d] lhs = %+v, want %q", label, i, initStmts[i].Lhs, w)
			}
		}
	}

	if fn.Body[0].Kind != StmtPanic {
		t.Fatalf("body[0].Kind = %v, want StmtPanic", fn.Body[0].Kind)
	}
	assertInitNames("StmtPanic", fn.Body[0].Init, []string{"s_panic", "e_panic"})

	if fn.Body[1].Kind != StmtClose {
		t.Fatalf("body[1].Kind = %v, want StmtClose", fn.Body[1].Kind)
	}
	assertInitNames("StmtClose", fn.Body[1].Init, []string{"s_close", "e_close"})

	if fn.Body[2].Kind != StmtAssign || len(fn.Body[2].Rhs) != 1 {
		t.Fatalf("body[2] = %+v, want StmtAssign with 1 rhs", fn.Body[2])
	}
	rhs := fn.Body[2].Rhs[0]
	if rhs.Kind != ExprIdent || rhs.Name != "x" {
		t.Fatalf("unwrapped ExprParen = %+v, want ExprIdent x", rhs)
	}
	assertInitNames("ExprParen", rhs.Init, []string{"outer_paren", "inner_paren"})
}

func ptrExpr(e verifyir.Expr) *verifyir.Expr {
	return &e
}
