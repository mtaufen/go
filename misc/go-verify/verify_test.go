package verify_test

import (
	"encoding/json"
	"io/fs"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"

	verify "github.com/mtaufen/go-verify"
	"github.com/mtaufen/go-verify/proof"
)

func sampleTarget(x int) int { return x + 1 }
func sampleModel(x int) int  { return x + 1 }

func TestComposablePrimitivesCompile(t *testing.T) {
	var v verify.V

	seq := verify.Sequential()
	_ = seq

	env := verify.Concurrent(verify.WeakFair).With(
		verify.Crashable(verify.DiskModel{}),
		verify.AdversarialNet(verify.NetModel{}),
		verify.CostTracked(verify.ObserveSteps, verify.ObserveAllocs, verify.ObserveMemAddrs),
	)
	_ = verify.Concurrent(verify.NoFairness)
	_ = verify.Concurrent(verify.StrongFair)
	_ = verify.Atomic()

	var opt verify.EnvOpt
	_ = opt

	// Quantifiers and helpers.
	v.ForAll(env, func(r *verify.Run) {
		r.Requires(verify.NeverPanics())
		r.Requires(verify.RaceFree())
		r.Observe(1, "state")
		r.Assert(true)
	})
	v.ForAll2(env, func(r1, r2 *verify.Run) {
		r1.Assert(r2 != nil || r2 == nil)
	})
	v.ForAllK(3, env, func(runs []*verify.Run) {
		_ = runs
	})
	v.Exists(env, func(r *verify.Run) {
		r.Assert(true)
	})

	p := verify.Always(verify.NeverPanics())
	q := verify.Eventually(verify.RaceFree())
	_ = verify.LeadsTo(p, q)
	_ = verify.Until(p, q)
	_ = verify.Within(10, q)

	v.Safety(env, func(r *verify.Run) {
		r.Assert(true)
	})
	v.NonInterference(env, func(r *verify.Run) {
		r.Observe(verify.Declassify(42))
	})
	v.Eventually(env, func(r *verify.Run) {
		r.Assert(true)
	}, q)
	v.Refines(env, func(r *verify.Run) {
		r.Observe(sampleTarget(1))
	}, func(r *verify.Run) {
		r.Observe(sampleModel(1))
	})
	v.Idempotent(seq, func(r *verify.Run) {
		r.Assert(true)
	})
	v.ZeroAlloc(seq, func(r *verify.Run) {
		r.Assert(true)
	})
	v.ConstantTime(seq, func(r *verify.Run) {
		r.Observe(verify.Declassify("ok"))
	})

	// Observations and trust boundaries.
	if got := verify.Declassify(123); got != 123 {
		t.Fatalf("Declassify(123) = %d, want 123", got)
	}
	verify.Assume(true)
	verify.Transparent("example.com/pkg")

	// Contracts.
	verify.AssumeContract(sampleTarget, verify.Contract{
		Qualifiers: []verify.Qualifier{
			verify.Pure(),
			verify.Reads(0),
			verify.Mutates(1),
			verify.NoAliasRetain(),
			verify.ThreadSafe(),
		},
		Pre:  func(x int) bool { return x >= 0 },
		Post: func(x, out int) bool { return out == x+1 },
	})
	verify.AssumeRelContract(sampleTarget, verify.RelContract{
		Qualifiers: []verify.Qualifier{
			verify.Pure(),
			verify.ThreadSafe(),
		},
		RelPre:  func(x1, x2 int) bool { return x1 == x2 },
		RelPost: func(y1, y2 int) bool { return y1 == y2 },
	})
	verify.RefModel(sampleTarget, sampleModel)

	// Proof anchors.
	loopA := proof.Loop(sampleTarget, 0)
	labelA := proof.Label(sampleTarget, "after_init")
	callA := proof.Call(sampleTarget, "sampleModel", 1)

	if loopA.Kind != "loop" || loopA.Index != 0 || !strings.HasSuffix(loopA.FuncSym, "sampleTarget") {
		t.Fatalf("unexpected loop anchor: %+v", loopA)
	}
	if labelA.Kind != "label" || labelA.Name != "after_init" {
		t.Fatalf("unexpected label anchor: %+v", labelA)
	}
	if callA.Kind != "call" || callA.Name != "sampleModel" || callA.Index != 1 {
		t.Fatalf("unexpected call anchor: %+v", callA)
	}
}

func TestProofBuilderEmitCertDeterministic(t *testing.T) {
	dir := t.TempDir()
	path1 := filepath.Join(dir, "cert1.json")
	path2 := filepath.Join(dir, "sub", "cert2.json")

	loopA := proof.Loop(sampleTarget, 0)
	labelA := proof.Label(sampleTarget, "entry")

	b1 := proof.NewBuilder("example.com/pkg")
	b1.AttachInvariant(labelA, "x >= 0")
	b1.AttachInvariant(loopA, "i <= n")
	b1.Prove("thm_b", proof.Step{})
	b1.Prove("thm_a")
	if err := b1.EmitCert(path1); err != nil {
		t.Fatalf("b1.EmitCert: %v", err)
	}

	b2 := proof.NewBuilder("example.com/pkg")
	b2.AttachInvariant(loopA, "i <= n")
	b2.AttachInvariant(labelA, "x >= 0")
	b2.Prove("thm_a")
	b2.Prove("thm_b", proof.Step{})
	if err := b2.EmitCert(path2); err != nil {
		t.Fatalf("b2.EmitCert: %v", err)
	}

	data1, err := os.ReadFile(path1)
	if err != nil {
		t.Fatalf("read cert1: %v", err)
	}
	data2, err := os.ReadFile(path2)
	if err != nil {
		t.Fatalf("read cert2: %v", err)
	}
	if string(data1) != string(data2) {
		t.Fatalf("certificates are not deterministic:\ncert1:\n%s\ncert2:\n%s", data1, data2)
	}

	var parsed struct {
		Version    int               `json:"version"`
		PkgPath    string            `json:"pkg_path"`
		Invariants []json.RawMessage `json:"invariants"`
		Theorems   []json.RawMessage `json:"theorems"`
	}
	if err := json.Unmarshal(data1, &parsed); err != nil {
		t.Fatalf("unmarshal cert: %v", err)
	}
	if parsed.Version != 1 {
		t.Fatalf("version = %d, want 1", parsed.Version)
	}
	if parsed.PkgPath != "example.com/pkg" {
		t.Fatalf("pkg_path = %q, want %q", parsed.PkgPath, "example.com/pkg")
	}
	if len(parsed.Invariants) != 2 {
		t.Fatalf("len(invariants) = %d, want 2", len(parsed.Invariants))
	}
	if len(parsed.Theorems) != 2 {
		t.Fatalf("len(theorems) = %d, want 2", len(parsed.Theorems))
	}
}

func TestStockGoModTidyCompatibility(t *testing.T) {
	goBin := filepath.Join(runtime.GOROOT(), "bin", "go")
	modDir, err := os.Getwd()
	if err != nil {
		t.Fatalf("getwd: %v", err)
	}

	tmpDir := t.TempDir()
	goMod := "module example.com/consumer\n\n" +
		"go 1.24\n\n" +
		"require github.com/mtaufen/go-verify v0.0.0\n\n" +
		"replace github.com/mtaufen/go-verify => " + modDir + "\n"
	if err := os.WriteFile(filepath.Join(tmpDir, "go.mod"), []byte(goMod), 0o644); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}

	mainGo := `package main

import "fmt"

func add(a, b int) int { return a + b }

func main() {
	fmt.Println(add(2, 3))
}
`
	if err := os.WriteFile(filepath.Join(tmpDir, "main.go"), []byte(mainGo), 0o644); err != nil {
		t.Fatalf("write main.go: %v", err)
	}

	verifyGo := `//go:build verify

package main

import (
	verify "github.com/mtaufen/go-verify"
	"github.com/mtaufen/go-verify/proof"
)

func init() {
	var v verify.V
	v.Safety(verify.Sequential(), func(r *verify.Run) {
		r.Assert(add(1, 2) == 3)
	})
	_ = proof.Loop(add, 0)
}
`
	if err := os.WriteFile(filepath.Join(tmpDir, "verify_proof.go"), []byte(verifyGo), 0o644); err != nil {
		t.Fatalf("write verify_proof.go: %v", err)
	}

	run := func(args ...string) string {
		t.Helper()
		cmd := exec.Command(goBin, args...)
		cmd.Dir = tmpDir
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("%s %v failed: %v\n%s", goBin, args, err, out)
		}
		return string(out)
	}

	run("mod", "tidy")
	run("build", "-o", filepath.Join(tmpDir, "consumer"), ".")

	// Verify that the default build excluded verify_proof.go and does not import go-verify.
	deps := run("list", "-f", "{{range .Deps}}{{.}}\n{{end}}", ".")
	if strings.Contains(deps, "github.com/mtaufen/go-verify") {
		t.Fatalf("default build unexpectedly depends on github.com/mtaufen/go-verify:\n%s", deps)
	}
	files := run("list", "-f", "{{.GoFiles}}", ".")
	if strings.Contains(files, "verify_proof.go") {
		t.Fatalf("default build unexpectedly included verify_proof.go: %s", files)
	}

	// Verify that -tags verify includes verify_proof.go and compiles cleanly.
	run("build", "-tags", "verify", "-o", filepath.Join(tmpDir, "consumer-verify"), ".")
	vfiles := run("list", "-tags", "verify", "-f", "{{.GoFiles}}", ".")
	if !strings.Contains(vfiles, "verify_proof.go") {
		t.Fatalf("-tags verify build did not include verify_proof.go: %s", vfiles)
	}
}

type mockFS struct {
	writes map[string][]byte
	fsyncs int
	crashs int
}

func (m *mockFS) Open(name string) (fs.File, error) {
	return nil, &fs.PathError{Op: "open", Path: name, Err: fs.ErrNotExist}
}

func (m *mockFS) WriteFile(path string, data []byte) error {
	if m.writes == nil {
		m.writes = make(map[string][]byte)
	}
	m.writes[path] = slices.Clone(data)
	return nil
}

func (m *mockFS) Append(path string, data []byte) error {
	if m.writes == nil {
		m.writes = make(map[string][]byte)
	}
	m.writes[path] = append(m.writes[path], data...)
	return nil
}

func (m *mockFS) ReadFile(path string) ([]byte, error) {
	if b, ok := m.writes[path]; ok {
		return slices.Clone(b), nil
	}
	return nil, &fs.PathError{Op: "read", Path: path, Err: fs.ErrNotExist}
}

func (m *mockFS) Rename(oldPath, newPath string) error {
	m.writes[newPath] = m.writes[oldPath]
	delete(m.writes, oldPath)
	return nil
}

func (m *mockFS) Remove(path string) error {
	delete(m.writes, path)
	return nil
}

func (m *mockFS) Fsync() error {
	m.fsyncs++
	return nil
}

func (m *mockFS) CrashAndRestart() {
	m.crashs++
}

type mockNet struct {
	sent       int
	partitions int
	heals      int
}

func (m *mockNet) Send(from, to string, payload []byte) error {
	m.sent++
	return nil
}

func (m *mockNet) Recv(node string) (string, []byte, bool) {
	return "peer", []byte("hi"), true
}

func (m *mockNet) Listen(addr string) (net.Listener, error) {
	return nil, nil
}

func (m *mockNet) Dial(from, addr string) (net.Conn, error) {
	return nil, nil
}

func (m *mockNet) Partition(a, b string) {
	m.partitions++
}

func (m *mockNet) Heal() {
	m.heals++
}

type mockRunDriver struct {
	asserts     []bool
	observes    [][]any
	requires    []verify.Pred
	intCalls    int
	boolCalls   int
	bytesCalls  int
	secretInts  int
	secretBytes int
	stepHashes  []uint64
	disk        *mockFS
	net         *mockNet
	metrics     verify.TraceMetrics
}

func (m *mockRunDriver) Assert(cond bool)               { m.asserts = append(m.asserts, cond) }
func (m *mockRunDriver) Observe(vals ...any)            { m.observes = append(m.observes, slices.Clone(vals)) }
func (m *mockRunDriver) Requires(pred verify.Pred)      { m.requires = append(m.requires, pred) }
func (m *mockRunDriver) Int(min, max int) int           { m.intCalls++; return max }
func (m *mockRunDriver) Bool() bool                     { m.boolCalls++; return true }
func (m *mockRunDriver) Bytes(maxLen int) []byte        { m.bytesCalls++; return []byte("abc") }
func (m *mockRunDriver) SecretInt(min, max int) int     { m.secretInts++; return min + 1 }
func (m *mockRunDriver) SecretBytes(maxLen int) []byte  { m.secretBytes++; return []byte("sec") }
func (m *mockRunDriver) Disk() verify.VirtualFS         { return m.disk }
func (m *mockRunDriver) Net() verify.VirtualNet         { return m.net }
func (m *mockRunDriver) Metrics() verify.TraceMetrics   { return m.metrics }
func (m *mockRunDriver) StepState(hash uint64)          { m.stepHashes = append(m.stepHashes, hash) }

type mockCheckDriver struct {
	checks       []verify.PropSpec
	assumes      []bool
	declassified []any
	contracts    int
	relContracts int
	refModels    int
}

func (m *mockCheckDriver) Check(spec verify.PropSpec)                     { m.checks = append(m.checks, spec) }
func (m *mockCheckDriver) Assume(cond bool)                               { m.assumes = append(m.assumes, cond) }
func (m *mockCheckDriver) Declassify(v any)                               { m.declassified = append(m.declassified, v) }
func (m *mockCheckDriver) AssumeContract(fn any, c verify.Contract)       { m.contracts++ }
func (m *mockCheckDriver) AssumeRelContract(fn any, c verify.RelContract) { m.relContracts++ }
func (m *mockCheckDriver) RefModel(realFn, modelFn any)                   { m.refModels++ }

func TestCheckDriverDispatchAndZeroDriverNoOp(t *testing.T) {
	// 1. Zero-driver (nil) safe no-op and deterministic defaults.
	prev := verify.SetCheckDriver(nil)
	defer verify.SetCheckDriver(prev)

	var zeroV verify.V
	env := verify.Sequential()
	zeroV.ForAll(env, func(r *verify.Run) { t.Fatal("zeroV.ForAll should not run fn") })
	zeroV.ForAll2(env, func(r1, r2 *verify.Run) { t.Fatal("zeroV.ForAll2 should not run fn") })
	zeroV.ForAllK(2, env, func(runs []*verify.Run) { t.Fatal("zeroV.ForAllK should not run fn") })
	zeroV.Exists(env, func(r *verify.Run) { t.Fatal("zeroV.Exists should not run fn") })
	zeroV.Safety(env, func(r *verify.Run) { t.Fatal("zeroV.Safety should not run fn") })
	zeroV.NonInterference(env, func(r *verify.Run) { t.Fatal("zeroV.NonInterference should not run fn") })
	zeroV.Eventually(env, func(r *verify.Run) { t.Fatal("zeroV.Eventually should not run fn") }, verify.NeverPanics())
	zeroV.Refines(env, func(r *verify.Run) {}, func(r *verify.Run) {})
	zeroV.Idempotent(env, func(r *verify.Run) {})
	zeroV.ZeroAlloc(env, func(r *verify.Run) {})
	zeroV.ConstantTime(env, func(r *verify.Run) {})

	if got := verify.Declassify("secret"); got != "secret" {
		t.Fatalf("Declassify with nil driver = %q, want %q", got, "secret")
	}
	verify.Assume(true)
	verify.AssumeContract(sampleTarget, verify.Contract{})
	verify.AssumeRelContract(sampleTarget, verify.RelContract{})
	verify.RefModel(sampleTarget, sampleModel)

	var zeroR verify.Run
	zeroR.Assert(true)
	zeroR.Observe(1, 2)
	zeroR.Requires(verify.NeverPanics())
	if got := zeroR.Int(5, 10); got != 5 {
		t.Fatalf("zeroR.Int(5, 10) = %d, want 5 (min)", got)
	}
	if got := zeroR.Bool(); got != false {
		t.Fatalf("zeroR.Bool() = %v, want false", got)
	}
	if got := zeroR.Bytes(8); len(got) != 0 {
		t.Fatalf("zeroR.Bytes(8) = %v, want empty/nil", got)
	}
	if got := zeroR.SecretInt(-3, 7); got != -3 {
		t.Fatalf("zeroR.SecretInt(-3, 7) = %d, want -3 (min)", got)
	}
	if got := zeroR.SecretBytes(8); len(got) != 0 {
		t.Fatalf("zeroR.SecretBytes(8) = %v, want empty/nil", got)
	}
	if zeroR.Disk() == nil {
		t.Fatal("zeroR.Disk() returned nil, want non-nil no-op VirtualFS")
	}
	if _, err := zeroR.Disk().Open("missing"); err == nil {
		t.Fatal("zeroR.Disk().Open(missing) = nil error, want fs.ErrNotExist")
	}
	if err := zeroR.Disk().WriteFile("a", []byte("x")); err != nil {
		t.Fatalf("zeroR.Disk().WriteFile = %v, want nil", err)
	}
	if err := zeroR.Disk().Append("a", []byte("y")); err != nil {
		t.Fatalf("zeroR.Disk().Append = %v, want nil", err)
	}
	if err := zeroR.Disk().Rename("a", "b"); err != nil {
		t.Fatalf("zeroR.Disk().Rename = %v, want nil", err)
	}
	if err := zeroR.Disk().Remove("b"); err != nil {
		t.Fatalf("zeroR.Disk().Remove = %v, want nil", err)
	}
	if err := zeroR.Disk().Fsync(); err != nil {
		t.Fatalf("zeroR.Disk().Fsync = %v, want nil", err)
	}
	zeroR.Disk().CrashAndRestart()

	if zeroR.Net() == nil {
		t.Fatal("zeroR.Net() returned nil, want non-nil no-op VirtualNet")
	}
	if err := zeroR.Net().Send("a", "b", []byte("hi")); err != nil {
		t.Fatalf("zeroR.Net().Send = %v, want nil", err)
	}
	if _, _, ok := zeroR.Net().Recv("b"); ok {
		t.Fatal("zeroR.Net().Recv = ok, want false")
	}
	if _, err := zeroR.Net().Listen(":0"); err == nil {
		t.Fatal("zeroR.Net().Listen = nil error, want non-nil error")
	}
	if _, err := zeroR.Net().Dial("a", ":0"); err == nil {
		t.Fatal("zeroR.Net().Dial = nil error, want non-nil error")
	}
	zeroR.Net().Partition("a", "b")
	zeroR.Net().Heal()

	if m := zeroR.Metrics(); m.Steps != 0 || m.Allocs != 0 || len(m.MemAddrs) != 0 {
		t.Fatalf("zeroR.Metrics() = %+v, want zero TraceMetrics", m)
	}
	zeroR.StepState(0xdeadbeef)

	// 2. Global CheckDriver dispatch via SetCheckDriver + sequential swap.
	d1 := &mockCheckDriver{}
	d2 := &mockCheckDriver{}
	if old := verify.SetCheckDriver(d1); old != nil {
		t.Fatalf("SetCheckDriver(d1) returned %v, want nil", old)
	}
	if old := verify.SetCheckDriver(d2); old != d1 {
		t.Fatalf("SetCheckDriver(d2) returned %v, want d1", old)
	}
	if old := verify.SetCheckDriver(d1); old != d2 {
		t.Fatalf("SetCheckDriver(d1) returned %v, want d2", old)
	}

	var v verify.V
	v.ForAll(env, func(r *verify.Run) {})
	v.ForAll2(env, func(r1, r2 *verify.Run) {})
	v.ForAllK(4, env, func(runs []*verify.Run) {})
	v.Exists(env, func(r *verify.Run) {})
	v.Safety(env, func(r *verify.Run) {})
	v.NonInterference(env, func(r *verify.Run) {})
	v.Eventually(env, func(r *verify.Run) {}, verify.Eventually(verify.RaceFree()))
	v.Refines(env, func(r *verify.Run) {}, func(r *verify.Run) {})
	v.Idempotent(env, func(r *verify.Run) {})
	v.ZeroAlloc(env, func(r *verify.Run) {})
	v.ConstantTime(env, func(r *verify.Run) {})

	wantKinds := []verify.PropKind{
		verify.PropForAll,
		verify.PropForAll2,
		verify.PropForAllK,
		verify.PropExists,
		verify.PropSafety,
		verify.PropNonInterference,
		verify.PropEventually,
		verify.PropRefines,
		verify.PropIdempotent,
		verify.PropZeroAlloc,
		verify.PropConstantTime,
	}
	if len(d1.checks) != len(wantKinds) {
		t.Fatalf("len(d1.checks) = %d, want %d", len(d1.checks), len(wantKinds))
	}
	for i, wk := range wantKinds {
		if d1.checks[i].Kind != wk {
			t.Fatalf("checks[%d].Kind = %v, want %v", i, d1.checks[i].Kind, wk)
		}
	}
	if d1.checks[2].K != 4 {
		t.Fatalf("ForAllK K = %d, want 4", d1.checks[2].K)
	}
	if d1.checks[7].ModelFn == nil || d1.checks[7].Fn == nil {
		t.Fatal("Refines spec missing Fn or ModelFn")
	}

	if got := verify.Declassify(99); got != 99 {
		t.Fatalf("Declassify(99) = %d, want 99", got)
	}
	verify.Assume(false)
	verify.AssumeContract(sampleTarget, verify.Contract{})
	verify.AssumeRelContract(sampleTarget, verify.RelContract{})
	verify.RefModel(sampleTarget, sampleModel)

	if len(d1.declassified) != 1 || d1.declassified[0] != 99 {
		t.Fatalf("d1.declassified = %v, want [99]", d1.declassified)
	}
	if len(d1.assumes) != 1 || d1.assumes[0] != false {
		t.Fatalf("d1.assumes = %v, want [false]", d1.assumes)
	}
	if d1.contracts != 1 || d1.relContracts != 1 || d1.refModels != 1 {
		t.Fatalf("contract/refmodel counts = (%d, %d, %d), want (1, 1, 1)", d1.contracts, d1.relContracts, d1.refModels)
	}

	// 3. Bound NewV(d2) dispatches to d2 even while global driver is d1.
	boundV := verify.NewV(d2)
	boundV.Safety(env, func(r *verify.Run) {})
	if len(d2.checks) != 1 || d2.checks[0].Kind != verify.PropSafety {
		t.Fatalf("boundV dispatched to wrong driver: d2.checks=%+v", d2.checks)
	}

	// 4. Bound NewRun(rd) dispatches all Run.* methods.
	mfs := &mockFS{}
	mnet := &mockNet{}
	rd := &mockRunDriver{
		disk: mfs,
		net:  mnet,
		metrics: verify.TraceMetrics{
			Steps:  42,
			Allocs: 3,
			MemAddrs: []verify.MemAccess{
				{Write: true, ObjID: 7, Offset: 16, Size: 8},
			},
		},
	}
	r := verify.NewRun(rd)
	r.Assert(true)
	r.Observe("x", 1)
	r.Requires(verify.Always(verify.NeverPanics()))
	if got := r.Int(1, 9); got != 9 {
		t.Fatalf("r.Int(1, 9) = %d, want 9", got)
	}
	if !r.Bool() {
		t.Fatal("r.Bool() = false, want true")
	}
	if got := string(r.Bytes(4)); got != "abc" {
		t.Fatalf("r.Bytes(4) = %q, want %q", got, "abc")
	}
	if got := r.SecretInt(10, 20); got != 11 {
		t.Fatalf("r.SecretInt(10, 20) = %d, want 11", got)
	}
	if got := string(r.SecretBytes(4)); got != "sec" {
		t.Fatalf("r.SecretBytes(4) = %q, want %q", got, "sec")
	}
	if r.Disk() != mfs {
		t.Fatal("r.Disk() did not return bound VirtualFS")
	}
	if r.Net() != mnet {
		t.Fatal("r.Net() did not return bound VirtualNet")
	}
	gotMetrics := r.Metrics()
	if gotMetrics.Steps != 42 || gotMetrics.Allocs != 3 || len(gotMetrics.MemAddrs) != 1 || !gotMetrics.MemAddrs[0].Write {
		t.Fatalf("r.Metrics() = %+v, unexpected", gotMetrics)
	}
	r.StepState(12345)
	if len(rd.asserts) != 1 || len(rd.observes) != 1 || len(rd.requires) != 1 || len(rd.stepHashes) != 1 || rd.stepHashes[0] != 12345 {
		t.Fatalf("unexpected RunDriver recordings: %+v", rd)
	}

	// 5. PredMeta inspection preserves Pred type identity and never executes user closures.
	userCalled := false
	userPred := verify.Pred(func(r *verify.Run) bool {
		userCalled = true
		return true
	})
	nested := verify.Always(verify.Within(7, verify.LeadsTo(verify.NeverPanics(), verify.Until(verify.RaceFree(), verify.Eventually(userPred)))))
	m0 := verify.InspectPred(nested)
	if m0.Kind != verify.PredAlways || len(m0.Children) != 1 {
		t.Fatalf("InspectPred(Always) = %+v", m0)
	}
	m1 := verify.InspectPred(m0.Children[0])
	if m1.Kind != verify.PredWithin || m1.Steps != 7 || len(m1.Children) != 1 {
		t.Fatalf("InspectPred(Within) = %+v", m1)
	}
	m2 := verify.InspectPred(m1.Children[0])
	if m2.Kind != verify.PredLeadsTo || len(m2.Children) != 2 {
		t.Fatalf("InspectPred(LeadsTo) = %+v", m2)
	}
	if verify.InspectPred(m2.Children[0]).Kind != verify.PredNeverPanics {
		t.Fatalf("expected PredNeverPanics, got %+v", verify.InspectPred(m2.Children[0]))
	}
	m3 := verify.InspectPred(m2.Children[1])
	if m3.Kind != verify.PredUntil || len(m3.Children) != 2 {
		t.Fatalf("InspectPred(Until) = %+v", m3)
	}
	if verify.InspectPred(m3.Children[0]).Kind != verify.PredRaceFree {
		t.Fatalf("expected PredRaceFree, got %+v", verify.InspectPred(m3.Children[0]))
	}
	m4 := verify.InspectPred(m3.Children[1])
	if m4.Kind != verify.PredEventually || len(m4.Children) != 1 {
		t.Fatalf("InspectPred(Eventually) = %+v", m4)
	}
	m5 := verify.InspectPred(m4.Children[0])
	if m5.Kind != verify.PredCustom {
		t.Fatalf("expected PredCustom for user closure, got %+v", m5)
	}
	if userCalled {
		t.Fatal("InspectPred unexpectedly executed user predicate closure")
	}
}

func TestEnvAndQualifierAccessors(t *testing.T) {
	seq := verify.Sequential()
	if seq.IsConcurrent() || seq.IsAtomic() || seq.IsCrashable() || seq.IsAdversarialNet() || seq.IsCostTracked() {
		t.Fatalf("Sequential env unexpectedly has flags set: %+v", seq)
	}
	if seq.Fairness() != verify.NoFairness {
		t.Fatalf("Sequential.Fairness() = %v, want NoFairness", seq.Fairness())
	}
	if seq.HasMetric(verify.ObserveSteps) {
		t.Fatal("Sequential.HasMetric(ObserveSteps) = true, want false")
	}

	disk := verify.CrashOnFsyncDisk()
	if !disk.CrashOnWrite || !disk.DropUnsynced || !disk.ReorderWrites {
		t.Fatalf("CrashOnFsyncDisk() = %+v, want all true", disk)
	}
	netModel := verify.LossyNet()
	if !netModel.Drop || !netModel.Reorder || !netModel.Duplicate || !netModel.Partition || netModel.EventualDelivery {
		t.Fatalf("LossyNet() = %+v, unexpected fields", netModel)
	}

	composed := verify.Concurrent(verify.WeakFair).With(
		verify.Concurrent(verify.StrongFair),
		verify.Atomic(),
		verify.Crashable(disk),
		verify.AdversarialNet(netModel),
		verify.CostTracked(verify.ObserveSteps, verify.ObserveAllocs),
		verify.CostTracked(verify.ObserveMemAddrs),
	)
	if !composed.IsConcurrent() || composed.Fairness() != verify.StrongFair {
		t.Fatalf("concurrent/fairness = (%v, %v), want (true, StrongFair)", composed.IsConcurrent(), composed.Fairness())
	}
	if !composed.IsAtomic() {
		t.Fatal("IsAtomic() = false, want true")
	}
	if !composed.IsCrashable() || composed.DiskModel() != disk {
		t.Fatalf("crashable/disk = (%v, %+v), want (true, %+v)", composed.IsCrashable(), composed.DiskModel(), disk)
	}
	if !composed.IsAdversarialNet() || composed.NetModel() != netModel {
		t.Fatalf("adversarialNet/net = (%v, %+v), want (true, %+v)", composed.IsAdversarialNet(), composed.NetModel(), netModel)
	}
	if !composed.IsCostTracked() {
		t.Fatal("IsCostTracked() = false, want true")
	}
	for _, m := range []verify.Metric{verify.ObserveSteps, verify.ObserveAllocs, verify.ObserveMemAddrs} {
		if !composed.HasMetric(m) {
			t.Fatalf("HasMetric(%v) = false, want true", m)
		}
	}
	if composed.HasMetric(verify.Metric(-1)) || composed.HasMetric(verify.Metric(64)) {
		t.Fatal("HasMetric returned true for out-of-range metric")
	}

	// Qualifier accessors + defensive copy.
	qPure := verify.Pure()
	if qPure.Kind() != "pure" || len(qPure.Args()) != 0 {
		t.Fatalf("Pure() = (%q, %v)", qPure.Kind(), qPure.Args())
	}
	qReads := verify.Reads(0, 2)
	if qReads.Kind() != "reads" || !slices.Equal(qReads.Args(), []int{0, 2}) {
		t.Fatalf("Reads(0, 2) = (%q, %v)", qReads.Kind(), qReads.Args())
	}
	args := qReads.Args()
	args[0] = 99
	if !slices.Equal(qReads.Args(), []int{0, 2}) {
		t.Fatalf("mutating Qualifier.Args() leaked into Qualifier: %v", qReads.Args())
	}
	if q := verify.Mutates(1); q.Kind() != "mutates" || !slices.Equal(q.Args(), []int{1}) {
		t.Fatalf("Mutates(1) = (%q, %v)", q.Kind(), q.Args())
	}
	if q := verify.NoAliasRetain(); q.Kind() != "no_alias_retain" {
		t.Fatalf("NoAliasRetain().Kind() = %q", q.Kind())
	}
	if q := verify.ThreadSafe(); q.Kind() != "thread_safe" {
		t.Fatalf("ThreadSafe().Kind() = %q", q.Kind())
	}
}
