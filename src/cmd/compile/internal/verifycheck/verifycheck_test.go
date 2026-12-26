// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package verifycheck_test

import (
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
	dir, err := os.MkdirTemp("", "verifycheck-test-*")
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

const allHooksFixture = `package vcfixture

import "sync/atomic"

type BigStruct struct {
	A, B, C, D int64
}

var (
	GlobalInt   int64
	GlobalSlice []int
	GlobalStr   string
	GlobalIface any
)

func LoopAndGo(n int) int {
	sum := 0
	for i := 0; i < n; i++ {
		sum += i
	}
	go func() {
		GlobalInt = int64(sum)
	}()
	return sum
}

func ChanOps(ch chan int) int {
	ch <- 1
	v := <-ch
	v2, ok := <-ch
	if ok {
		v += v2
	}
	n := len(ch)
	for x := range ch {
		v += x
	}
	close(ch)
	return v + n
}

func SelectZero() {
	select {}
}

func SelectOne(ch chan int) int {
	select {
	case v := <-ch:
		return v
	}
}

func SelectTwoDefault(ch chan int) bool {
	select {
	case ch <- 42:
		return true
	default:
		return false
	}
}

func SelectMulti(c1, c2 chan int) int {
	select {
	case v := <-c1:
		return v
	case c2 <- 7:
		return 7
	}
}

func MapOps(m map[string]int, k string) int {
	m[k] = 1
	v := m[k]
	v2, ok := m[k]
	if ok {
		v += v2
	}
	for _, mv := range m {
		v += mv
	}
	delete(m, k)
	clear(m)
	return v
}

func CopyAndAppend(dst, src []int) []int {
	copy(dst, src)
	dst = append(dst, 99)
	dst = append(dst, src...)
	return dst
}

func AtomicOps(p *int64) int64 {
	atomic.StoreInt64(p, 1)
	v := atomic.AddInt64(p, 2)
	return v + atomic.LoadInt64(p)
}

func AllocOps(n int) (*BigStruct, []int, map[string]int) {
	b := new(BigStruct)
	s := make([]int, n)
	m := make(map[string]int, n)
	return b, s, m
}

func MultiWordRW(s []int, str string, iface any) ([]int, string, any) {
	GlobalSlice = s
	GlobalStr = str
	GlobalIface = iface
	return GlobalSlice, GlobalStr, GlobalIface
}

func SelectMapLHS(ch chan int, m map[string]int, k string) {
	select {
	case m[k] = <-ch:
		GlobalInt = 1
	default:
	}
}

func DeferMapFun(m map[string]func(), k string) {
	defer m[k]()
}

func NestedAtomic(p, q *int64) {
	atomic.StoreInt64(p, atomic.LoadInt64(q))
}

//go:norace
func NoRaceFunc(p *int64) int64 {
	*p = 123
	return *p
}
`

// extractFuncAsm returns the assembly listing lines belonging to funcName.
func extractFuncAsm(asm, funcName string) string {
	var b strings.Builder
	inFunc := false
	headerPrefix := funcName + " STEXT"
	for _, line := range strings.Split(asm, "\n") {
		if strings.Contains(line, " STEXT") {
			inFunc = strings.Contains(line, headerPrefix)
		}
		if inFunc {
			b.WriteString(line)
			b.WriteByte('\n')
		}
	}
	return b.String()
}

func TestVerifyCheckEmitsAllHooks(t *testing.T) {
	compileBin := buildTestCompile(t)
	tmp := t.TempDir()
	srcFile := filepath.Join(tmp, "fixture.go")
	writeFile(t, srcFile, allHooksFixture)
	cfgPath := buildImportCfg(t, tmp, []string{"sync/atomic"})
	outObj := filepath.Join(tmp, "fixture.o")

	cmd := exec.Command(compileBin, "-verifycheck", "-S", "-p", "example.com/vcfixture", "-importcfg", cfgPath, "-o", outObj, srcFile)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("compile -verifycheck failed: %v\n%s", err, out)
	}
	asm := string(out)

	requiredSymbols := []string{
		"runtime.verifycheckPoint",
		"runtime.verifycheckBlock",
		"runtime.verifycheckGo",
		"runtime.verifycheckRead",
		"runtime.verifycheckWrite",
		"runtime.verifycheckAlloc",
		"runtime.verifycheckChanSendPre",
		"runtime.verifycheckChanSendPost",
		"runtime.verifycheckChanRecvPre",
		"runtime.verifycheckChanRecvPost",
		"runtime.verifycheckChanClosePre",
		"runtime.verifycheckChanClosePost",
		"runtime.verifycheckSelectGo",
		"runtime.verifycheckMapIterStart",
		"runtime.verifycheckMapRead",
		"runtime.verifycheckMapWrite",
		"runtime.verifycheckAtomicPre",
		"runtime.verifycheckAtomicPost",
	}
	for _, sym := range requiredSymbols {
		if !strings.Contains(asm, sym) {
			t.Errorf("expected assembly to contain %s", sym)
		}
	}

	// Race enter/exit and uninstrumented select/block paths must not be emitted.
	forbiddenSymbols := []string{
		"runtime.racefuncenter",
		"runtime.racefuncexit",
		"runtime.selectgo(",
		"runtime.selectnbsend(",
		"runtime.selectnbrecv(",
		"runtime.block(",
	}
	for _, sym := range forbiddenSymbols {
		if strings.Contains(asm, sym) {
			t.Errorf("unexpected symbol %s in -verifycheck assembly", sym)
		}
	}

	// Verify multi-word read/write passes width >= 16 bytes (slice=24, string=16, iface=16).
	mwAsm := extractFuncAsm(asm, "MultiWordRW")
	if !strings.Contains(mwAsm, "runtime.verifycheckRead") || !strings.Contains(mwAsm, "runtime.verifycheckWrite") {
		t.Errorf("MultiWordRW missing verifycheckRead/Write:\n%s", mwAsm)
	}
	if !strings.Contains(mwAsm, "$24") && !strings.Contains(mwAsm, "$16") {
		t.Errorf("MultiWordRW expected multi-word width ($16 or $24) passed to verifycheckRead/Write:\n%s", mwAsm)
	}

	// Verify AllocOps emits verifycheckAlloc for new, make slice, and make map.
	allocAsm := extractFuncAsm(asm, "AllocOps")
	if count := strings.Count(allocAsm, "runtime.verifycheckAlloc("); count < 3 {
		t.Errorf("AllocOps expected >= 3 runtime.verifycheckAlloc calls (new, make slice, make map), got %d:\n%s", count, allocAsm)
	}

	// Verify //go:norace function is skipped.
	noRaceAsm := extractFuncAsm(asm, "NoRaceFunc")
	if strings.Contains(noRaceAsm, "runtime.verifycheck") {
		t.Errorf("NoRaceFunc should not contain any runtime.verifycheck calls:\n%s", noRaceAsm)
	}

	// Regression: select { case m[k] = <-ch: ... } must emit verifycheckMapWrite
	// exactly once and strictly before the mapassign call (no nil mTmp / double instrumentation).
	selMapAsm := extractFuncAsm(asm, "SelectMapLHS")
	if count := strings.Count(selMapAsm, "runtime.verifycheckMapWrite("); count != 1 {
		t.Errorf("SelectMapLHS expected exactly 1 runtime.verifycheckMapWrite call, got %d:\n%s", count, selMapAsm)
	}
	mwIdx := strings.Index(selMapAsm, "runtime.verifycheckMapWrite(")
	maIdx := strings.Index(selMapAsm, "runtime.mapassign")
	if mwIdx < 0 || maIdx < 0 || mwIdx > maIdx {
		t.Errorf("SelectMapLHS expected runtime.verifycheckMapWrite before runtime.mapassign (mwIdx=%d, maIdx=%d):\n%s", mwIdx, maIdx, selMapAsm)
	}

	// Regression: defer m[k]() must instrument the map read on m[k].
	deferMapAsm := extractFuncAsm(asm, "DeferMapFun")
	if !strings.Contains(deferMapAsm, "runtime.verifycheckMapRead(") {
		t.Errorf("DeferMapFun expected runtime.verifycheckMapRead:\n%s", deferMapAsm)
	}

	// Regression: atomic.StoreInt64(p, atomic.LoadInt64(q)) must not nest AtomicPre(p)
	// around AtomicPre(q)..AtomicPost(q): order must be Pre, Post, Pre, Post.
	nestedAsm := extractFuncAsm(asm, "NestedAtomic")
	var atomicSeq []string
	for _, line := range strings.Split(nestedAsm, "\n") {
		if strings.Contains(line, "runtime.verifycheckAtomicPre(") {
			atomicSeq = append(atomicSeq, "Pre")
		} else if strings.Contains(line, "runtime.verifycheckAtomicPost(") {
			atomicSeq = append(atomicSeq, "Post")
		}
	}
	if got := strings.Join(atomicSeq, ","); got != "Pre,Post,Pre,Post" {
		t.Errorf("NestedAtomic expected atomic hook sequence Pre,Post,Pre,Post, got %q:\n%s", got, nestedAsm)
	}

	// Verify excluded packages (-std and checkrt) do not emit verifycheck hooks.
	for _, tc := range []struct {
		name string
		args []string
	}{
		{"std", []string{"-verifycheck", "-std", "-S", "-p", "example.com/stdpkg"}},
		{"checkrt", []string{"-verifycheck", "-S", "-p", "github.com/mtaufen/go-verify/checkrt"}},
	} {
		t.Run("exclude_"+tc.name, func(t *testing.T) {
			simpleSrc := filepath.Join(tmp, tc.name+".go")
			writeFile(t, simpleSrc, "package p\nvar X int\nfunc F() int { X = 1; return X }\n")
			args := append(tc.args, "-o", filepath.Join(tmp, tc.name+".o"), simpleSrc)
			c := exec.Command(compileBin, args...)
			o, err := c.CombinedOutput()
			if err != nil {
				t.Fatalf("compile %s failed: %v\n%s", tc.name, err, o)
			}
			if strings.Contains(string(o), "runtime.verifycheck") {
				t.Errorf("excluded package %s unexpectedly emitted runtime.verifycheck hooks:\n%s", tc.name, o)
			}
		})
	}
}

func TestVerifyCheckUnsetProducesIdenticalArchive(t *testing.T) {
	compileBin := buildTestCompile(t)
	tmp := t.TempDir()
	srcFile := filepath.Join(tmp, "fixture.go")
	writeFile(t, srcFile, allHooksFixture)
	cfgPath := buildImportCfg(t, tmp, []string{"sync/atomic"})

	out1 := filepath.Join(tmp, "out1.a")
	out2 := filepath.Join(tmp, "out2.a")

	cmd1 := exec.Command(compileBin, "-pack", "-S", "-p", "example.com/vcfixture", "-importcfg", cfgPath, "-o", out1, srcFile)
	asm1, err := cmd1.CombinedOutput()
	if err != nil {
		t.Fatalf("compile #1 failed: %v\n%s", err, asm1)
	}
	if strings.Contains(string(asm1), "verifycheck") {
		t.Fatalf("default compilation unexpectedly emitted verifycheck symbol")
	}

	cmd2 := exec.Command(compileBin, "-pack", "-p", "example.com/vcfixture", "-importcfg", cfgPath, "-o", out2, srcFile)
	if out, err := cmd2.CombinedOutput(); err != nil {
		t.Fatalf("compile #2 failed: %v\n%s", err, out)
	}

	h1 := sha256File(t, out1)
	h2 := sha256File(t, out2)
	if h1 != h2 {
		t.Fatalf("default archive not bit-for-bit identical: %s != %s", h1, h2)
	}
}
