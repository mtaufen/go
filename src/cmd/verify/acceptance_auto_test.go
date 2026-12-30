// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"cmd/verify/internal/tcb"
)

func writeZeroProofModule(t *testing.T, modName string, files map[string]string) string {
	t.Helper()
	dir := t.TempDir()
	goVerifyDir := miscGoVerifyDir(t)
	modText := "module " + modName + "\n\ngo 1.24\n\nrequire github.com/mtaufen/go-verify v0.0.0\n\nreplace github.com/mtaufen/go-verify => " + goVerifyDir + "\n"
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(modText), 0o644); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}
	for name, content := range files {
		if strings.HasSuffix(name, "_proof.go") || strings.HasSuffix(name, ".vcert") {
			t.Fatalf("zero-manual-proof fixture must not contain %q", name)
		}
		p := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatalf("mkdir %s: %v", filepath.Dir(p), err)
		}
		if err := os.WriteFile(p, []byte(content), 0o644); err != nil {
			t.Fatalf("write %s: %v", name, err)
		}
	}
	return dir
}

func assertZeroUserAxiomsInResult(t *testing.T, res result) {
	t.Helper()
	if res.VSum == nil {
		t.Fatalf("expected non-nil VSum in JSON output")
	}
	for _, e := range res.VSum.Manifest.Entries {
		switch e.Kind {
		case tcb.KindAssume, tcb.KindAssumeContract, tcb.KindAssumeRelContract, tcb.KindOpSemExt:
			t.Fatalf("expected 0 user axioms/assumptions, got %+v", e)
		}
	}
}

func TestPhase3AAutoProveZeroManualProof(t *testing.T) {
	goBin := repoGoBin(t)

	// 1. Positive: Safety + arithmetic/loop bounds (ZERO *_proof.go, ZERO .vcert)
	t.Run("Positive/SafetyArithmeticLoop", func(t *testing.T) {
		dir := writeZeroProofModule(t, "example.com/p3asafe", map[string]string{
			"safe.go": `package p3asafe

func SumTo(n int) int {
	sum := 0
	for i := 0; i < n; i++ {
		sum = sum + i
	}
	return sum
}
`,
			"safe_verify.go": `//go:build verify

package p3asafe

import "github.com/mtaufen/go-verify"

func VerifySumSafe(v *verify.V) {
	v.Safety(verify.Sequential(), func(r *verify.Run) {
		s := SumTo(4)
		r.Assert(s == 6)
	})
}
`,
		})

		start := time.Now()
		out, err := runGo(t, dir, goBin, nil, "verify", "-mode=prove", "-json", ".")
		elapsed := time.Since(start)
		if err != nil {
			t.Fatalf("go verify -mode=prove failed (%v): %v\n%s", elapsed, err, out)
		}
		res := decodeVerifyResult(t, out)
		if res.Status != "ok" {
			t.Fatalf("status = %q, want ok\n%s", res.Status, out)
		}
		if len(res.Theorems) != 1 || res.Theorems[0] != "VerifySumSafe" {
			t.Fatalf("theorems = %v, want [VerifySumSafe]", res.Theorems)
		}
		if len(res.AutoStatuses) != 1 || !res.AutoStatuses[0].Proved || res.AutoStatuses[0].Name != "VerifySumSafe" {
			t.Fatalf("unexpected autoStatuses: %+v", res.AutoStatuses)
		}
		assertZeroUserAxiomsInResult(t, res)
		t.Logf("TIMING Positive/SafetyArithmeticLoop: engine=%s elapsed=%v", res.AutoStatuses[0].Engine, elapsed)
	})

	// 2. Positive: 2-Safety NonInterference with Observe / Declassify (ZERO *_proof.go, ZERO .vcert)
	t.Run("Positive/TwoSafetyNonInterference", func(t *testing.T) {
		dir := writeZeroProofModule(t, "example.com/p3ani", map[string]string{
			"ni.go": `package p3ani

func PublicView(pub, secret int) int {
	_ = secret
	return pub + 1
}
`,
			"ni_verify.go": `//go:build verify

package p3ani

import verify "github.com/mtaufen/go-verify"

func VerifyNonInterference(v *verify.V) {
	v.NonInterference(verify.Sequential(), func(r *verify.Run) {
		out := PublicView(10, 999)
		r.Observe(verify.Declassify(out))
		r.Assert(out == 11)
	})
}
`,
		})

		start := time.Now()
		out, err := runGo(t, dir, goBin, nil, "verify", "-mode=prove", "-json", ".")
		elapsed := time.Since(start)
		if err != nil {
			t.Fatalf("go verify -mode=prove failed (%v): %v\n%s", elapsed, err, out)
		}
		res := decodeVerifyResult(t, out)
		if res.Status != "ok" {
			t.Fatalf("status = %q, want ok\n%s", res.Status, out)
		}
		if len(res.Theorems) != 1 || res.Theorems[0] != "VerifyNonInterference" {
			t.Fatalf("theorems = %v, want [VerifyNonInterference]", res.Theorems)
		}
		if len(res.AutoStatuses) != 1 || !res.AutoStatuses[0].Proved {
			t.Fatalf("unexpected autoStatuses: %+v", res.AutoStatuses)
		}
		assertZeroUserAxiomsInResult(t, res)
		t.Logf("TIMING Positive/TwoSafetyNonInterference: engine=%s elapsed=%v", res.AutoStatuses[0].Engine, elapsed)
	})

	// 3. Positive: Refinement (ZERO *_proof.go, ZERO .vcert)
	t.Run("Positive/Refinement", func(t *testing.T) {
		dir := writeZeroProofModule(t, "example.com/p3aref", map[string]string{
			"ref.go": `package p3aref

func FastDouble(x int) int {
	a := x + 1
	b := x - 1
	return a + b
}

func ModelDouble(x int) int {
	return x + x
}
`,
			"ref_verify.go": `//go:build verify

package p3aref

import verify "github.com/mtaufen/go-verify"

func VerifyDoubleRefines(v *verify.V) {
	v.Refines(
		verify.Sequential(),
		func(r *verify.Run) {
			r.Observe(FastDouble(5))
		},
		func(r *verify.Run) {
			r.Observe(ModelDouble(5))
		},
	)
}
`,
		})

		start := time.Now()
		out, err := runGo(t, dir, goBin, nil, "verify", "-mode=prove", "-json", ".")
		elapsed := time.Since(start)
		if err != nil {
			t.Fatalf("go verify -mode=prove failed (%v): %v\n%s", elapsed, err, out)
		}
		res := decodeVerifyResult(t, out)
		if res.Status != "ok" {
			t.Fatalf("status = %q, want ok\n%s", res.Status, out)
		}
		if len(res.Theorems) != 1 || res.Theorems[0] != "VerifyDoubleRefines" {
			t.Fatalf("theorems = %v, want [VerifyDoubleRefines]", res.Theorems)
		}
		if len(res.AutoStatuses) != 1 || !res.AutoStatuses[0].Proved {
			t.Fatalf("unexpected autoStatuses: %+v", res.AutoStatuses)
		}
		assertZeroUserAxiomsInResult(t, res)
		t.Logf("TIMING Positive/Refinement: engine=%s elapsed=%v", res.AutoStatuses[0].Engine, elapsed)
	})

	// 4. Positive: Liveness (Eventually under WeakFair, ZERO *_proof.go, ZERO .vcert)
	t.Run("Positive/LivenessWeakFair", func(t *testing.T) {
		dir := writeZeroProofModule(t, "example.com/p3alive", map[string]string{
			"live.go": `package p3alive

func Drain(n int) int {
	for n > 0 {
		n = n - 1
	}
	return n
}
`,
			"live_verify.go": `//go:build verify

package p3alive

import verify "github.com/mtaufen/go-verify"

func VerifyDrainTerminates(v *verify.V) {
	v.Eventually(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
		res := Drain(2)
		r.Assert(res == 0)
	}, verify.Eventually(verify.RaceFree()))
}
`,
		})

		start := time.Now()
		out, err := runGo(t, dir, goBin, nil, "verify", "-mode=prove", "-json", ".")
		elapsed := time.Since(start)
		if err != nil {
			t.Fatalf("go verify -mode=prove failed (%v): %v\n%s", elapsed, err, out)
		}
		res := decodeVerifyResult(t, out)
		if res.Status != "ok" {
			t.Fatalf("status = %q, want ok\n%s", res.Status, out)
		}
		if len(res.Theorems) != 1 || res.Theorems[0] != "VerifyDrainTerminates" {
			t.Fatalf("theorems = %v, want [VerifyDrainTerminates]", res.Theorems)
		}
		if len(res.AutoStatuses) != 1 || !res.AutoStatuses[0].Proved {
			t.Fatalf("unexpected autoStatuses: %+v", res.AutoStatuses)
		}
		assertZeroUserAxiomsInResult(t, res)
		t.Logf("TIMING Positive/LivenessWeakFair: engine=%s elapsed=%v", res.AutoStatuses[0].Engine, elapsed)
	})

	// 5. Negative: Buggy Safety (failing assertion) -> MUST fail with failingVCs and 0 theorems.
	t.Run("Negative/BuggySafety", func(t *testing.T) {
		dir := writeZeroProofModule(t, "example.com/p3abugsafe", map[string]string{
			"bug.go": `package p3abugsafe

func SumTo(n int) int {
	sum := 0
	for i := 0; i < n; i++ {
		sum = sum + i
	}
	return sum
}
`,
			"bug_verify.go": `//go:build verify

package p3abugsafe

import verify "github.com/mtaufen/go-verify"

func VerifyBuggySum(v *verify.V) {
	v.Safety(verify.Sequential(), func(r *verify.Run) {
		s := SumTo(4)
		r.Assert(s == 7) // bug: SumTo(4) == 6
	})
}
`,
		})

		start := time.Now()
		out, err := runGo(t, dir, goBin, nil, "verify", "-mode=prove", "-json", ".")
		elapsed := time.Since(start)
		if err == nil {
			t.Fatalf("expected buggy safety package to fail, but it passed:\n%s", out)
		}
		res := decodeVerifyResult(t, out)
		if res.Status != "failed" || len(res.Theorems) != 0 {
			t.Fatalf("expected failed with 0 theorems, got status=%q theorems=%v\n%s", res.Status, res.Theorems, out)
		}
		if len(res.AutoStatuses) != 1 || res.AutoStatuses[0].Proved || len(res.AutoStatuses[0].FailingVCs) == 0 {
			t.Fatalf("expected failingVCs in autoStatuses, got %+v\n%s", res.AutoStatuses, out)
		}
		t.Logf("TIMING Negative/BuggySafety: failingVCs=%v elapsed=%v", res.AutoStatuses[0].FailingVCs, elapsed)
	})

	// 6. Negative: Buggy Refinement Mismatch -> MUST fail with failingVCs and 0 theorems.
	t.Run("Negative/BuggyRefinementMismatch", func(t *testing.T) {
		dir := writeZeroProofModule(t, "example.com/p3abugref", map[string]string{
			"bugref.go": `package p3abugref

func FastDouble(x int) int {
	return x + x + 1 // bug: off by one
}

func ModelDouble(x int) int {
	return x + x
}
`,
			"bugref_verify.go": `//go:build verify

package p3abugref

import verify "github.com/mtaufen/go-verify"

func VerifyBuggyRefines(v *verify.V) {
	v.Refines(
		verify.Sequential(),
		func(r *verify.Run) {
			r.Observe(FastDouble(5))
		},
		func(r *verify.Run) {
			r.Observe(ModelDouble(5))
		},
	)
}
`,
		})

		start := time.Now()
		out, err := runGo(t, dir, goBin, nil, "verify", "-mode=prove", "-json", ".")
		elapsed := time.Since(start)
		if err == nil {
			t.Fatalf("expected buggy refinement package to fail, but it passed:\n%s", out)
		}
		res := decodeVerifyResult(t, out)
		if res.Status != "failed" || len(res.Theorems) != 0 {
			t.Fatalf("expected failed with 0 theorems, got status=%q theorems=%v\n%s", res.Status, res.Theorems, out)
		}
		if len(res.AutoStatuses) != 1 || res.AutoStatuses[0].Proved || len(res.AutoStatuses[0].FailingVCs) == 0 {
			t.Fatalf("expected failingVCs in autoStatuses, got %+v\n%s", res.AutoStatuses, out)
		}
		t.Logf("TIMING Negative/BuggyRefinementMismatch: failingVCs=%v elapsed=%v", res.AutoStatuses[0].FailingVCs, elapsed)
	})

	// 7. Negative: Trap #8 (1-trace AssumeContract in 2-safety) -> MUST be rejected!
	t.Run("Negative/Trap8AssumeContract", func(t *testing.T) {
		dir := writeZeroProofModule(t, "example.com/p3atrap8", map[string]string{
			"trap8.go": `package p3atrap8

func externalOp(x int) int {
	return x + 1
}
`,
			"trap8_verify.go": `//go:build verify

package p3atrap8

import verify "github.com/mtaufen/go-verify"

func VerifyTrap8(v *verify.V) {
	verify.AssumeContract(externalOp, verify.Contract{
		Qualifiers: []verify.Qualifier{verify.Pure()},
	})
	v.NonInterference(verify.Sequential(), func(r *verify.Run) {
		r.Observe(externalOp(1))
	})
}
`,
		})

		start := time.Now()
		out, err := runGo(t, dir, goBin, nil, "verify", "-mode=prove", "-json", ".")
		elapsed := time.Since(start)
		if err == nil {
			t.Fatalf("expected Trap #8 violation to fail, but it passed:\n%s", out)
		}
		res := decodeVerifyResult(t, out)
		if res.Status != "failed" || len(res.Theorems) != 0 {
			t.Fatalf("expected failed with 0 theorems, got status=%q theorems=%v\n%s", res.Status, res.Theorems, out)
		}
		if len(res.Diagnostics) == 0 || !strings.Contains(strings.ToLower(res.Diagnostics[0].Message), "refinement paradox") {
			t.Fatalf("expected refinement paradox diagnostic, got %+v\n%s", res.Diagnostics, out)
		}
		t.Logf("TIMING Negative/Trap8AssumeContract: diag=%q elapsed=%v", res.Diagnostics[0].Message, elapsed)
	})

	// 8. Negative: -assume-lock mismatch -> MUST be rejected even when auto proof succeeds!
	t.Run("Negative/AssumeLockMismatch", func(t *testing.T) {
		dir := writeZeroProofModule(t, "example.com/p3alock", map[string]string{
			"safe.go": `package p3alock

func Add(a, b int) int {
	return a + b
}
`,
			"safe_verify.go": `//go:build verify

package p3alock

import "github.com/mtaufen/go-verify"

func VerifyAdd(v *verify.V) {
	v.Safety(verify.Sequential(), func(r *verify.Run) {
		r.Assert(Add(2, 3) == 5)
	})
}
`,
			"bad.lock": `{"version":1,"pkg_path":"example.com/wrongpkg","ptr_size":8,"assumptions":[{"kind":"Assume","symbol":"bogus","detail":"mismatch"}]}`,
		})

		start := time.Now()
		out, err := runGo(t, dir, goBin, nil, "verify", "-mode=prove", "-assume-lock=bad.lock", "-json", ".")
		elapsed := time.Since(start)
		if err == nil {
			t.Fatalf("expected -assume-lock mismatch to fail, but it passed:\n%s", out)
		}
		res := decodeVerifyResult(t, out)
		if res.Status != "failed" {
			t.Fatalf("expected failed status, got %q\n%s", res.Status, out)
		}
		t.Logf("TIMING Negative/AssumeLockMismatch: elapsed=%v", elapsed)
	})

	// 9. ModeAll: runs BOTH Rung 1 (check) AND Rung 2+3 (auto + kernel) on zero-*_proof.go package!
	t.Run("ModeAllZeroManualProof", func(t *testing.T) {
		dir := writeZeroProofModule(t, "example.com/p3aall", map[string]string{
			"safe.go": `package p3aall

func SumTo(n int) int {
	sum := 0
	for i := 0; i < n; i++ {
		sum = sum + i
	}
	return sum
}
`,
			"safe_verify.go": `//go:build verify

package p3aall

import "github.com/mtaufen/go-verify"

func VerifySumAll(v *verify.V) {
	v.Safety(verify.Sequential(), func(r *verify.Run) {
		r.Assert(SumTo(4) == 6)
	})
}
`,
		})

		start := time.Now()
		out, err := runGo(t, dir, goBin, nil, "verify", "-mode=all", "-json", ".")
		elapsed := time.Since(start)
		if err != nil {
			t.Fatalf("go verify -mode=all failed (%v): %v\n%s", elapsed, err, out)
		}
		res := decodeVerifyResult(t, out)
		if res.Status != "ok" {
			t.Fatalf("status = %q, want ok\n%s", res.Status, out)
		}
		if len(res.CheckResults) == 0 {
			t.Fatalf("expected non-empty Rung 1 CheckResults in -mode=all\n%s", out)
		}
		if len(res.Theorems) != 1 || res.Theorems[0] != "VerifySumAll" {
			t.Fatalf("theorems = %v, want [VerifySumAll]", res.Theorems)
		}
		if len(res.AutoStatuses) != 1 || !res.AutoStatuses[0].Proved {
			t.Fatalf("unexpected autoStatuses: %+v", res.AutoStatuses)
		}
		assertZeroUserAxiomsInResult(t, res)
		t.Logf("TIMING ModeAllZeroManualProof: checkResults=%d engine=%s elapsed=%v",
			len(res.CheckResults), res.AutoStatuses[0].Engine, elapsed)
	})

	// 10. Production build identity: `go build -a -trimpath` SHA-256 identical before vs after `go verify -mode=prove`.
	t.Run("ProductionBuildIdentity", func(t *testing.T) {
		dir := writeZeroProofModule(t, "example.com/p3abuildid", map[string]string{
			"main.go": `package main

import "fmt"

func SumTo(n int) int {
	sum := 0
	for i := 0; i < n; i++ {
		sum = sum + i
	}
	return sum
}

func main() {
	fmt.Println(SumTo(4))
}
`,
			"main_verify.go": `//go:build verify

package main

import "github.com/mtaufen/go-verify"

func VerifyMainSafe(v *verify.V) {
	v.Safety(verify.Sequential(), func(r *verify.Run) {
		r.Assert(SumTo(4) == 6)
	})
}
`,
		})

		binBefore := filepath.Join(t.TempDir(), "before")
		if out, err := runGo(t, dir, goBin, nil, "build", "-a", "-trimpath", "-o", binBefore, "."); err != nil {
			t.Fatalf("go build before verify: %v\n%s", err, out)
		}
		shaBefore := sha256File(t, binBefore)

		start := time.Now()
		if out, err := runGo(t, dir, goBin, nil, "verify", "-mode=prove", "-json", "."); err != nil {
			t.Fatalf("go verify -mode=prove: %v\n%s", err, out)
		}
		elapsed := time.Since(start)

		binAfter := filepath.Join(t.TempDir(), "after")
		if out, err := runGo(t, dir, goBin, nil, "build", "-a", "-trimpath", "-o", binAfter, "."); err != nil {
			t.Fatalf("go build after verify: %v\n%s", err, out)
		}
		shaAfter := sha256File(t, binAfter)

		if shaBefore != shaAfter {
			t.Fatalf("production binary SHA-256 changed after go verify:\n  before: %s\n  after:  %s", shaBefore, shaAfter)
		}
		t.Logf("TIMING ProductionBuildIdentity: sha256=%s verify_elapsed=%v", shaBefore[:16], elapsed)
	})
}
