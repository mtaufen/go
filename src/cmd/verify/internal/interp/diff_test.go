// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package interp

import (
	"bytes"
	"cmd/internal/verifyir"
	"cmd/verify/internal/coreir"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

var (
	testGoBin      string
	testCompileBin string
	testTempDir    string
	testImportCfgs map[string]string
)

func TestMain(m *testing.M) {
	dir, err := os.MkdirTemp("", "interp-test-*")
	if err != nil {
		fmt.Fprintf(os.Stderr, "mkdtemp: %v\n", err)
		os.Exit(1)
	}
	testTempDir = dir
	testGoBin = filepath.Join(runtime.GOROOT(), "bin", "go")
	testImportCfgs = make(map[string]string)
	code := m.Run()
	os.RemoveAll(dir)
	os.Exit(code)
}

func buildCompileBin(t *testing.T) string {
	t.Helper()
	if testCompileBin != "" {
		return testCompileBin
	}
	bin := filepath.Join(testTempDir, "compile")
	cmd := exec.Command(testGoBin, "build", "-o", bin, "cmd/compile")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("build cmd/compile: %v\n%s", err, out)
	}
	testCompileBin = bin
	return bin
}

func getImportCfg(t *testing.T, imports []string) string {
	t.Helper()
	if len(imports) == 0 {
		return ""
	}
	key := strings.Join(imports, ",")
	if cfg, ok := testImportCfgs[key]; ok {
		return cfg
	}
	stubDir := filepath.Join(testTempDir, "stub-"+strings.ReplaceAll(strings.ReplaceAll(key, "/", "_"), ",", "_"))
	if err := os.MkdirAll(stubDir, 0755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(stubDir, "go.mod"), []byte("module example.com/interpstub\n\ngo 1.28\n"), 0644); err != nil {
		t.Fatal(err)
	}
	var stub strings.Builder
	stub.WriteString("package interpstub\n\n")
	for _, imp := range imports {
		fmt.Fprintf(&stub, "import _ %q\n", imp)
	}
	if err := os.WriteFile(filepath.Join(stubDir, "stub.go"), []byte(stub.String()), 0644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command(testGoBin, "build", "-x", ".")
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
	cfgPath := filepath.Join(stubDir, "importcfg")
	if err := os.WriteFile(cfgPath, []byte(strings.Join(block, "\n")+"\n"), 0644); err != nil {
		t.Fatal(err)
	}
	testImportCfgs[key] = cfgPath
	return cfgPath
}

func compileLower(t *testing.T, pkgPath, source string, imports []string) *coreir.Program {
	t.Helper()
	compileBin := buildCompileBin(t)
	tmp := t.TempDir()
	srcFile := filepath.Join(tmp, "pkg.go")
	virFile := filepath.Join(tmp, "pkg.vir")
	if err := os.WriteFile(srcFile, []byte(source), 0644); err != nil {
		t.Fatal(err)
	}
	args := []string{"-p", pkgPath, "-verifyir=" + virFile, "-verifyir-only"}
	if cfg := getImportCfg(t, imports); cfg != "" {
		args = append(args, "-importcfg", cfg)
	}
	args = append(args, srcFile)
	cmd := exec.Command(compileBin, args...)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("compile -verifyir failed: %v\n%s", err, out)
	}
	pkg, err := verifyir.Read(virFile)
	if err != nil {
		t.Fatalf("verifyir.Read: %v", err)
	}
	prog, err := coreir.Lower(pkg)
	if err != nil {
		t.Fatalf("coreir.Lower: %v", err)
	}
	return prog
}

func runCompiledGo(t *testing.T, source string) string {
	t.Helper()
	tmp := t.TempDir()
	srcFile := filepath.Join(tmp, "main.go")
	if err := os.WriteFile(srcFile, []byte(source), 0644); err != nil {
		t.Fatal(err)
	}
	var stdout, stderr bytes.Buffer
	cmd := exec.Command(testGoBin, "run", srcFile)
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		t.Fatalf("go run failed: %v\nstdout:\n%s\nstderr:\n%s", err, stdout.String(), stderr.String())
	}
	return stdout.String() + stderr.String()
}

func traceOutput(res Result) string {
	var b strings.Builder
	for _, ev := range res.Trace {
		if ev.Kind == EventPrint {
			b.WriteString(ev.Text)
		}
	}
	return b.String()
}

func diffProgram(t *testing.T, name, source string, imports []string, cfg Config) Result {
	t.Helper()
	t.Logf("running differential check: %s", name)
	want := runCompiledGo(t, source)
	prog := compileLower(t, "main", source, imports)
	res, err := Run(prog, "main.main", nil, cfg)
	if err != nil {
		t.Fatalf("%s: interp.Run error: %v", name, err)
	}
	if res.Kind != OutcomeReturn {
		t.Fatalf("%s: interp.Run outcome = %v (panic=%q, steps=%d), want OutcomeReturn", name, res.Kind, res.PanicVal, res.Steps)
	}
	got := traceOutput(res)
	if got != want {
		t.Fatalf("%s: output mismatch\ninterp:\n%s\ncompiled go:\n%s", name, got, want)
	}
	return res
}

func TestDiffIntOverflowAndPtrSize(t *testing.T) {
	src := `package main

func main() {
	var i8 int8 = 127
	i8 = i8 + 1
	println("i8add", i8)
	var i8min int8 = -128
	println("i8neg", -i8min)
	println("i8sub", i8min-1)
	var i8_16 int8 = 16
	println("i8mul", i8_16*8)
	var neg1 int8 = -1
	println("i8div", i8min/neg1)
	println("i8mod", i8min%neg1)

	var u8 uint8 = 255
	println("u8add", u8+1)
	var u8_0 uint8 = 0
	println("u8sub", u8_0-1)
	var u8_16 uint8 = 16
	println("u8mul", u8_16*16)
	println("u8not", ^uint8(0x0f))

	var i16 int16 = 32767
	println("i16add", i16+1)
	var i16min int16 = -32768
	println("i16neg", -i16min)
	println("i16div", i16min/int16(-1))
	println("i16mod", i16min%int16(-1))
	var u16 uint16 = 65535
	println("u16add", u16+1)

	var i32 int32 = 2147483647
	println("i32add", i32+1)
	var i32min int32 = -2147483648
	println("i32neg", -i32min)
	println("i32div", i32min/int32(-1))
	println("i32mod", i32min%int32(-1))
	var u32 uint32 = 4294967295
	println("u32add", u32+1)

	var i64 int64 = 9223372036854775807
	println("i64add", i64+1)
	var i64min int64 = -9223372036854775808
	println("i64neg", -i64min)
	println("i64div", i64min/int64(-1))
	println("i64mod", i64min%int64(-1))
	var u64 uint64 = 18446744073709551615
	println("u64add", u64+1)

	// Shift edge cases (shift >= bit width, signed right shift sign fill).
	var s8 int8 = -8
	var sh8 uint = 8
	var sh64 uint = 64
	println("lsh8", uint8(1)<<sh8)
	println("rsh8", uint8(255)>>sh8)
	println("sar8_1", s8>>1)
	println("sar8_8", s8>>sh8)
	println("sar8_pos", int8(8)>>sh8)
	println("lsh64", uint64(1)<<sh64)
	println("rsh64", uint64(1)<<63>>sh64)
	println("sar64", i64min>>sh64)

	// Sign/zero extension conversions.
	var neg5 int8 = -5
	println("s8_to_i64", int64(neg5))
	println("s8_to_u16", uint16(neg5))
	var big uint16 = 0x12ff
	println("u16_to_i8", int8(big))
	println("u16_to_u8", uint8(big))

	// Bitwise and-not.
	println("andnot", uint8(0xff)&^uint8(0x0f))

	// uintptr arithmetic wraps at PtrSize.
	var p uintptr = 0
	p = p - 1
	println("uintptr_wrap", p == ^uintptr(0))
}
`
	diffProgram(t, "IntOverflowAndPtrSize", src, nil, Config{Seed: 1, MaxSteps: 50000, CheckRaces: true})

	// Also verify explicit 32-bit PtrSize wrapping directly in coreir/interp.
	prog32 := &coreir.Program{
		PkgPath: "main",
		PtrSize: 4,
		Types:   map[string]coreir.Type{},
		Globals: map[string]coreir.Global{},
		Funcs: map[string]*coreir.Func{
			"main.wrap32": {
				Sym:  "main.wrap32",
				Name: "wrap32",
				Params: []coreir.Var{
					{Name: "x", Type: coreir.Type{Kind: coreir.TypeUintptr, Bits: 32, Signed: false}},
				},
				Results: []coreir.Var{
					{Name: "r", Type: coreir.Type{Kind: coreir.TypeUintptr, Bits: 32, Signed: false}},
				},
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtReturn,
						Results: []coreir.Expr{
							{
								Kind: coreir.ExprBinary,
								Op:   "ADD",
								Type: coreir.Type{Kind: coreir.TypeUintptr, Bits: 32, Signed: false},
								X:    &coreir.Expr{Kind: coreir.ExprIdent, Name: "x", Type: coreir.Type{Kind: coreir.TypeUintptr, Bits: 32, Signed: false}},
								Y:    &coreir.Expr{Kind: coreir.ExprLit, Type: coreir.Type{Kind: coreir.TypeUintptr, Bits: 32, Signed: false}, Lit: &coreir.LitVal{Kind: coreir.LitInt, Exact: "1"}},
							},
						},
					},
				},
			},
		},
	}
	res32, err := Run(prog32, "main.wrap32", []Value{UintptrValue(0xffffffff, 32)}, Config{MaxSteps: 100})
	if err != nil {
		t.Fatalf("wrap32 error: %v", err)
	}
	if res32.Kind != OutcomeReturn || len(res32.Returns) != 1 || res32.Returns[0].Uint != 0 || res32.Returns[0].Bits != 32 {
		t.Fatalf("wrap32 got %+v, want uint32/uintptr(32) 0", res32)
	}
}

func TestDiffDeferNamedReturnPanicRecover(t *testing.T) {
	src := `package main

func normalDefer() (r int) {
	r = 10
	defer func() { r = r * 2 }()
	defer func() { r = r + 5 }()
	return 20
}

func lifoOrder() {
	for i := 0; i < 4; i++ {
		v := i
		defer func() {
			println("lifo", v)
		}()
	}
}

func deferPanicNamedReturn() (r int) {
	defer func() {
		if x := recover(); x != nil {
			println("recovered1", x.(string))
			r = 42
		}
	}()
	r = 7
	panic("boom")
	return 99
}

func nestedPanicRecover() (r string) {
	defer func() {
		if x := recover(); x != nil {
			println("outer_rec", x.(string))
			r = r + "+outer"
		}
	}()
	defer func() {
		defer func() {
			if y := recover(); y != nil {
				println("inner_rec", y.(string))
				r = r + "+inner"
			}
		}()
		r = "mid"
		panic("p2")
	}()
	r = "start"
	panic("p1")
}

func unrecoveredReplacedBySecondPanic() (r int) {
	defer func() {
		if x := recover(); x != nil {
			println("final_rec", x.(string))
			r = 100
		}
	}()
	defer func() {
		panic("second")
	}()
	panic("first")
}

func deferEvalTiming() {
	x := 1
	defer func(v int) {
		println("arg_eval", v, x)
	}(x)
	x = 99
}

func main() {
	println("normalDefer", normalDefer())
	lifoOrder()
	println("deferPanicNamedReturn", deferPanicNamedReturn())
	println("nestedPanicRecover", nestedPanicRecover())
	println("unrecoveredReplacedBySecondPanic", unrecoveredReplacedBySecondPanic())
	deferEvalTiming()
}
`
	diffProgram(t, "DeferNamedReturnPanicRecover", src, nil, Config{Seed: 1, MaxSteps: 50000, CheckRaces: true})

	// Unrecovered panic returns OutcomePanic.
	panicSrc := `package main

func main() {
	panic("fatal error")
}
`
	prog := compileLower(t, "main", panicSrc, nil)
	res, err := Run(prog, "main.main", nil, Config{Seed: 1, MaxSteps: 10000})
	if err != nil {
		t.Fatalf("panic program error: %v", err)
	}
	if res.Kind != OutcomePanic {
		t.Fatalf("got outcome %v, want OutcomePanic", res.Kind)
	}
	if !strings.Contains(res.PanicVal, "fatal error") {
		t.Fatalf("PanicVal = %q, want substring %q", res.PanicVal, "fatal error")
	}
}

func TestDiffStructsSlicesClosuresInterfaces(t *testing.T) {
	src := `package main

type Counter interface {
	Inc(n int)
	Val() int
}

type box struct {
	n int
}

func (b *box) Inc(n int) {
	b.n += n
}

func (b *box) Val() int {
	return b.n
}

type valBox struct {
	n int
}

func (v valBox) Inc(n int) {
	// Value receiver mutation must not modify caller.
	v.n += n
}

func (v valBox) Val() int {
	return v.n
}

func makeAdder(base int) func(int) int {
	acc := base
	return func(d int) int {
		acc += d
		return acc
	}
}

func main() {
	// Pointer aliasing & struct field mutation.
	b := box{n: 1}
	p := &b
	p.n += 4
	println("alias", b.n, p.n)
	cp := b
	cp.n = 100
	println("copy", b.n, cp.n)

	// Slice backing-array sharing and append.
	s := []int{10, 20, 30, 40}
	sub := s[1:3]
	sub[0] = 99
	println("slice", s[0], s[1], s[2], s[3], len(sub), cap(sub))
	sub = append(sub, 77)
	println("slice_append", s[0], s[1], s[2], s[3], len(sub), cap(sub))

	dst := make([]int, 2)
	copied := copy(dst, s[1:])
	println("copy_slice", copied, dst[0], dst[1])

	// Closure variable capture.
	add := makeAdder(10)
	println("clos", add(3), add(7))
	x := 5
	fn := func() { x *= 3 }
	fn()
	println("clos_ref", x)

	// Interface method dispatch & type assertion.
	var c Counter = &b
	c.Inc(5)
	println("iface_ptr", c.Val(), b.n)

	vb := valBox{n: 7}
	var c2 Counter = vb
	c2.Inc(100)
	println("iface_val", c2.Val(), vb.n)

	if bp, ok := c.(*box); ok {
		println("assert_ok", bp.n)
	}
	if _, ok := c.(valBox); !ok {
		println("assert_miss", ok)
	}

	var nilIface Counter
	println("iface_nil", nilIface == nil)
}
`
	diffProgram(t, "StructsSlicesClosuresInterfaces", src, nil, Config{Seed: 1, MaxSteps: 50000, CheckRaces: true})
}

func TestDiffChannelsMutexAtomicsAndRaceUB(t *testing.T) {
	// Deterministic single-schedule channel, mutex, and atomic parity.
	syncSrc := `package main

import (
	"sync"
	"sync/atomic"
)

func main() {
	// Buffered channel FIFO.
	ch := make(chan int, 3)
	ch <- 10
	ch <- 20
	ch <- 30
	close(ch)
	for {
		v, ok := <-ch
		if !ok {
			println("chan_closed", v, ok)
			break
		}
		println("chan_val", v, ok)
	}

	// Unbuffered channel synchronization with happens-before.
	done := make(chan bool)
	shared := 0
	go func() {
		shared = 42
		done <- true
	}()
	<-done
	println("chan_hb", shared)

	// Mutex synchronization.
	var mu sync.Mutex
	total := 0
	wg := make(chan bool, 2)
	go func() {
		for i := 0; i < 5; i++ {
			mu.Lock()
			total += 1
			mu.Unlock()
		}
		wg <- true
	}()
	go func() {
		for i := 0; i < 5; i++ {
			mu.Lock()
			total += 2
			mu.Unlock()
		}
		wg <- true
	}()
	<-wg
	<-wg
	println("mutex_total", total)

	// SC atomics synchronizing plain memory.
	var flag int32
	var payload int
	ad := make(chan bool)
	go func() {
		payload = 123
		atomic.StoreInt32(&flag, 1)
		ad <- true
	}()
	<-ad
	if atomic.LoadInt32(&flag) == 1 {
		println("atomic_hb", payload)
	}
	var cnt int64
	println("atomic_add", atomic.AddInt64(&cnt, 5), atomic.AddInt64(&cnt, 7))
	println("atomic_cas", atomic.CompareAndSwapInt64(&cnt, 12, 99), atomic.LoadInt64(&cnt))
	println("atomic_swap", atomic.SwapInt64(&cnt, 7), atomic.LoadInt64(&cnt))
}
`
	diffProgram(t, "ChannelsMutexAtomics", syncSrc, []string{"sync", "sync/atomic"}, Config{Seed: 7, MaxSteps: 100000, CheckRaces: true})

	// Race UB tests (including multi-word slice, string, and interface tearing).
	raceCases := []struct {
		name string
		src  string
	}{
		{
			name: "plain_int_race",
			src: `package main
func main() {
	done := make(chan bool)
	x := 0
	go func() {
		x = 1
		done <- true
	}()
	_ = x
	<-done
}
`,
		},
		{
			name: "slice_header_tearing_race",
			src: `package main
func main() {
	done := make(chan bool)
	a := []int{1, 2}
	b := []int{3, 4, 5}
	s := a
	go func() {
		s = b
		done <- true
	}()
	_ = len(s)
	<-done
}
`,
		},
		{
			name: "string_header_tearing_race",
			src: `package main
func main() {
	done := make(chan bool)
	s := "hello"
	go func() {
		s = "world!"
		done <- true
	}()
	_ = len(s)
	<-done
}
`,
		},
		{
			name: "interface_header_tearing_race",
			src: `package main
type S interface{ F() int }
type A struct{ v int }
func (a A) F() int { return a.v }
type B struct{ v int }
func (b B) F() int { return b.v + 1 }
func main() {
	done := make(chan bool)
	var iface S = A{v: 1}
	go func() {
		iface = B{v: 2}
		done <- true
	}()
	_ = iface
	<-done
}
`,
		},
	}

	for _, tc := range raceCases {
		t.Run(tc.name, func(t *testing.T) {
			prog := compileLower(t, "main", tc.src, nil)
			res, err := Run(prog, "main.main", nil, Config{Seed: 42, MaxSteps: 50000, CheckRaces: true})
			if err != nil {
				t.Fatalf("%s: interp.Run error: %v", tc.name, err)
			}
			if res.Kind != OutcomeUBRace {
				t.Fatalf("%s: got outcome %v, want OutcomeUBRace", tc.name, res.Kind)
			}
		})
	}
}

func TestDiffGoConformanceSubset(t *testing.T) {
	// Real passing tests from repo root test/ staying within the Phase 1 subset.
	tests := []string{
		"test/for.go",
		"test/if.go",
		"test/simassign.go",
		"test/closure1.go",
		"test/closure4.go",
		"test/compos.go",
		"test/method3.go",
		"test/newexpr.go",
		"test/func5.go",
		"test/func6.go",
		"test/func7.go",
		"test/func8.go",
		"test/235.go",
		"test/helloworld.go",
	}

	repoRoot := filepath.Join(runtime.GOROOT())
	for _, rel := range tests {
		t.Run(rel, func(t *testing.T) {
			full := filepath.Join(repoRoot, rel)
			data, err := os.ReadFile(full)
			if err != nil {
				t.Fatalf("read %s: %v", full, err)
			}
			diffProgram(t, rel, string(data), nil, Config{Seed: 1, MaxSteps: 200000, CheckRaces: true})
		})
	}
}
