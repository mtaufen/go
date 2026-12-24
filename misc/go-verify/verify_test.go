package verify_test

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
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
