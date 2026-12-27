// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package verify

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"cmd/internal/verifycheck"
)

func TestVerifyCheckFlagParsing(t *testing.T) {
	t.Run("defaults", func(t *testing.T) {
		opts, _, err := parseFlags([]string{"-mode=check", "."})
		if err != nil {
			t.Fatalf("parseFlags defaults: %v", err)
		}
		if opts.CheckSchedules != 64 {
			t.Errorf("CheckSchedules = %d, want 64", opts.CheckSchedules)
		}
		if opts.CheckSeed != 1 {
			t.Errorf("CheckSeed = %d, want 1", opts.CheckSeed)
		}
		if opts.Replay != "" {
			t.Errorf("Replay = %q, want empty", opts.Replay)
		}
		if opts.CheckIsolate {
			t.Errorf("CheckIsolate = true, want false")
		}
	})

	t.Run("explicit check flags", func(t *testing.T) {
		args := []string{
			"-mode=check",
			"-check-schedules=32",
			"-check-seed=99",
			"-replay=ce.json",
			"-check-isolate",
			"./...",
		}
		opts, pkgs, err := parseFlags(args)
		if err != nil {
			t.Fatalf("parseFlags explicit: %v", err)
		}
		if opts.CheckSchedules != 32 {
			t.Errorf("CheckSchedules = %d, want 32", opts.CheckSchedules)
		}
		if opts.CheckSeed != 99 {
			t.Errorf("CheckSeed = %d, want 99", opts.CheckSeed)
		}
		if opts.Replay != "ce.json" {
			t.Errorf("Replay = %q, want ce.json", opts.Replay)
		}
		if !opts.CheckIsolate {
			t.Errorf("CheckIsolate = false, want true")
		}
		if len(pkgs) != 1 || pkgs[0] != "./..." {
			t.Errorf("pkgs = %v, want [./...]", pkgs)
		}
	})

	t.Run("invalid check-schedules", func(t *testing.T) {
		if _, _, err := parseFlags([]string{"-mode=check", "-check-schedules=-1", "."}); err == nil {
			t.Fatal("expected error for negative -check-schedules, got nil")
		}
		if _, _, err := parseFlags([]string{"-mode=check", "-check-schedules=0", "."}); err == nil {
			t.Fatal("expected error for zero -check-schedules, got nil")
		}
	})
}

func forkGoBin(t *testing.T) string {
	t.Helper()
	goBin := filepath.Join(runtime.GOROOT(), "bin", "go")
	if _, err := os.Stat(goBin); err == nil {
		return goBin
	}
	wd, err := os.Getwd()
	if err != nil {
		t.Fatalf("getwd: %v", err)
	}
	cand := filepath.Clean(filepath.Join(wd, "..", "..", "..", "..", "..", "bin", "go"))
	if _, err := os.Stat(cand); err == nil {
		return cand
	}
	t.Fatalf("cannot locate fork go binary (checked %s and %s)", goBin, cand)
	return ""
}

func repoMiscGoVerify(t *testing.T) string {
	t.Helper()
	goBin := forkGoBin(t)
	cand := filepath.Clean(filepath.Join(filepath.Dir(goBin), "..", "misc", "go-verify"))
	if _, err := os.Stat(filepath.Join(cand, "go.mod")); err != nil {
		t.Fatalf("misc/go-verify not found at %s: %v", cand, err)
	}
	return cand
}

type checkJSONEnvelope struct {
	PkgPath         string                       `json:"pkgPath"`
	Mode            string                       `json:"mode"`
	Status          string                       `json:"status"`
	CheckResults    []verifycheck.PropertyResult `json:"checkResults"`
	Counterexamples []verifycheck.Counterexample `json:"counterexamples"`
	Warnings        []string                     `json:"warnings"`
}

func parseCheckEnvelope(t *testing.T, raw []byte) checkJSONEnvelope {
	t.Helper()
	for _, line := range strings.Split(strings.TrimSpace(string(raw)), "\n") {
		line = strings.TrimSpace(line)
		if strings.HasPrefix(line, "{") && strings.HasSuffix(line, "}") {
			var env checkJSONEnvelope
			if err := json.Unmarshal([]byte(line), &env); err == nil && env.PkgPath != "" {
				return env
			}
		}
	}
	t.Fatalf("no verify JSON envelope found in output:\n%s", raw)
	return checkJSONEnvelope{}
}

func assertNoLeftoverDriverFiles(t *testing.T, dir string) {
	t.Helper()
	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatalf("ReadDir(%s): %v", dir, err)
	}
	for _, e := range entries {
		if strings.HasPrefix(e.Name(), "zz_verify_check_") {
			t.Fatalf("leftover temporary driver file in %s: %s", dir, e.Name())
		}
	}
}

func TestVerifyCheckEndToEndAndReplay(t *testing.T) {
	goBin := forkGoBin(t)
	goVerifyDir := repoMiscGoVerify(t)

	modDir := t.TempDir()
	goMod := "module example.com/checke2e\n\ngo 1.24\n\nrequire github.com/mtaufen/go-verify v0.0.0\n\nreplace github.com/mtaufen/go-verify => " + goVerifyDir + "\n"
	if err := os.WriteFile(filepath.Join(modDir, "go.mod"), []byte(goMod), 0o644); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}

	// 1. Passing safety ("checked"), passing liveness ("bounded_check"), oracle-less Exists ("skipped").
	prodSrc := `package checke2e

import "sync"

func SafeAdd(a, b int) int {
	var mu sync.Mutex
	res := 0
	done := make(chan struct{}, 2)
	go func() {
		mu.Lock()
		res += a
		mu.Unlock()
		done <- struct{}{}
	}()
	go func() {
		mu.Lock()
		res += b
		mu.Unlock()
		done <- struct{}{}
	}()
	<-done
	<-done
	return res
}

func BuggyRace() int {
	x := 0
	done := make(chan struct{}, 2)
	go func() {
		x = 1
		done <- struct{}{}
	}()
	go func() {
		x = 2
		done <- struct{}{}
	}()
	<-done
	<-done
	return x
}
`
	if err := os.WriteFile(filepath.Join(modDir, "checke2e.go"), []byte(prodSrc), 0o644); err != nil {
		t.Fatalf("write checke2e.go: %v", err)
	}

	verifySrc := `//go:build verify

package checke2e

import verify "github.com/mtaufen/go-verify"

func VerifySafe(v *verify.V) {
	v.Safety(verify.Concurrent(verify.NoFairness), func(r *verify.Run) {
		r.Requires(verify.NeverPanics())
		r.Requires(verify.RaceFree())
		got := SafeAdd(2, 3)
		r.Assert(got == 5)
	})
}

func VerifyLiveness(v *verify.V) {
	v.Eventually(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
		got := SafeAdd(1, 2)
		r.Assert(got == 3)
	}, verify.Eventually(verify.RaceFree()))
}

func VerifyExistsSkipped(v *verify.V) {
	v.Exists(verify.Sequential(), func(r *verify.Run) {
		r.Assert(true)
	})
}

func VerifyBuggyRace(v *verify.V) {
	v.Safety(verify.Concurrent(verify.NoFairness), func(r *verify.Run) {
		r.Requires(verify.RaceFree())
		_ = BuggyRace()
	})
}
`
	if err := os.WriteFile(filepath.Join(modDir, "checke2e_verify.go"), []byte(verifySrc), 0o644); err != nil {
		t.Fatalf("write checke2e_verify.go: %v", err)
	}

	// Subtest A: Passing safety -> "checked" (never "proved").
	t.Run("safety_checked", func(t *testing.T) {
		cmd := exec.Command(goBin, "verify", "-mode=check", "-run=^VerifySafe$", "-check-schedules=12", "-json", ".")
		cmd.Dir = modDir
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("go verify -mode=check VerifySafe failed: %v\n%s", err, out)
		}
		env := parseCheckEnvelope(t, out)
		if env.Status != "checked" {
			t.Fatalf("Status = %q, want checked\n%s", env.Status, out)
		}
		if len(env.CheckResults) != 1 || env.CheckResults[0].Status != "checked" {
			t.Fatalf("CheckResults = %+v, want 1 checked", env.CheckResults)
		}
		assertNoLeftoverDriverFiles(t, modDir)
	})

	// Subtest B: Passing liveness -> "bounded_check" (NEVER "proved").
	t.Run("liveness_bounded_check", func(t *testing.T) {
		cmd := exec.Command(goBin, "verify", "-mode=check", "-run=^VerifyLiveness$", "-check-schedules=8", "-json", ".")
		cmd.Dir = modDir
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("go verify -mode=check VerifyLiveness failed: %v\n%s", err, out)
		}
		env := parseCheckEnvelope(t, out)
		if env.Status != "bounded_check" {
			t.Fatalf("Status = %q, want bounded_check (never proved)\n%s", env.Status, out)
		}
		if len(env.CheckResults) != 1 || env.CheckResults[0].Status != "bounded_check" || !env.CheckResults[0].Bounded {
			t.Fatalf("CheckResults = %+v, want bounded_check", env.CheckResults)
		}
		assertNoLeftoverDriverFiles(t, modDir)
	})

	// Subtest C: Oracle-less Exists -> "skipped".
	t.Run("exists_skipped", func(t *testing.T) {
		cmd := exec.Command(goBin, "verify", "-mode=check", "-run=^VerifyExistsSkipped$", "-check-schedules=4", "-json", ".")
		cmd.Dir = modDir
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("go verify -mode=check VerifyExistsSkipped failed: %v\n%s", err, out)
		}
		env := parseCheckEnvelope(t, out)
		if env.Status != "skipped" {
			t.Fatalf("Status = %q, want skipped\n%s", env.Status, out)
		}
		if len(env.CheckResults) != 1 || env.CheckResults[0].Status != "skipped" {
			t.Fatalf("CheckResults = %+v, want skipped", env.CheckResults)
		}
		assertNoLeftoverDriverFiles(t, modDir)
	})

	// Subtest D: Buggy concurrent spec -> non-zero exit + JSON Counterexample + deterministic -replay + zero leftover files.
	t.Run("buggy_race_and_replay", func(t *testing.T) {
		cmd := exec.Command(goBin, "verify", "-mode=check", "-run=^VerifyBuggyRace$", "-check-schedules=16", "-check-seed=7", "-json", ".")
		cmd.Dir = modDir
		out, err := cmd.CombinedOutput()
		if err == nil {
			t.Fatalf("expected non-zero exit for VerifyBuggyRace, got nil\n%s", out)
		}
		assertNoLeftoverDriverFiles(t, modDir)

		env := parseCheckEnvelope(t, out)
		if env.Status != "failed" {
			t.Fatalf("Status = %q, want failed\n%s", env.Status, out)
		}
		if len(env.Counterexamples) == 0 {
			t.Fatalf("expected counterexample in JSON output:\n%s", out)
		}
		ce := env.Counterexamples[0]
		if ce.Kind != "data_race" {
			t.Fatalf("Counterexample.Kind = %q, want data_race (msg=%q)", ce.Kind, ce.Message)
		}

		cePath := filepath.Join(t.TempDir(), "ce.json")
		ceBytes, err := json.MarshalIndent(ce, "", "  ")
		if err != nil {
			t.Fatalf("marshal counterexample: %v", err)
		}
		if err := os.WriteFile(cePath, ceBytes, 0o644); err != nil {
			t.Fatalf("write ce.json: %v", err)
		}

		// Replay must deterministically reproduce the exact same failure kind!
		replayCmd := exec.Command(goBin, "verify", "-mode=check", "-run=^VerifyBuggyRace$", "-replay="+cePath, "-json", ".")
		replayCmd.Dir = modDir
		replayOut, replayErr := replayCmd.CombinedOutput()
		if replayErr == nil {
			t.Fatalf("expected replay to fail deterministically, got nil\n%s", replayOut)
		}
		assertNoLeftoverDriverFiles(t, modDir)

		replayEnv := parseCheckEnvelope(t, replayOut)
		if replayEnv.Status != "failed" || len(replayEnv.Counterexamples) == 0 {
			t.Fatalf("expected replay failure with counterexample, got: %+v\n%s", replayEnv, replayOut)
		}
		if replayEnv.Counterexamples[0].Kind != ce.Kind {
			t.Fatalf("replay Counterexample.Kind = %q, want %q", replayEnv.Counterexamples[0].Kind, ce.Kind)
		}
	})
}
