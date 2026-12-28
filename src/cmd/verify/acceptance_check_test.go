// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func TestPhase2ACheckPhase1FixturesAndBugInjections(t *testing.T) {
	goBin := repoGoBin(t)
	root := acceptanceRoot(t)
	goVerifyDir := miscGoVerifyDir(t)

	// 1. Run `go verify -mode=check -json` on all 4 clean Phase 1 fixtures.
	cleanFixtures := []struct {
		pkg        string
		wantStatus string
	}{
		{pkg: "ringbuf", wantStatus: "checked"},
		{pkg: "tenant", wantStatus: "checked"},
		{pkg: "pipeline", wantStatus: "bounded_check"},
		{pkg: "kvmap", wantStatus: "checked"},
	}

	for _, tc := range cleanFixtures {
		t.Run("clean/"+tc.pkg, func(t *testing.T) {
			pkgDir := filepath.Join(root, tc.pkg)
			start := time.Now()
			out, err := runGo(t, pkgDir, goBin, nil, "verify", "-mode=check", "-json", ".")
			elapsed := time.Since(start)
			if err != nil {
				t.Fatalf("go verify -mode=check failed for %s (%v): %v\n%s", tc.pkg, elapsed, err, out)
			}
			res := decodeVerifyResult(t, out)
			if res.Status != tc.wantStatus {
				t.Fatalf("clean %s: status = %q, want %q\n%s", tc.pkg, res.Status, tc.wantStatus, out)
			}
			if len(res.CheckResults) == 0 {
				t.Fatalf("clean %s: expected non-empty CheckResults\n%s", tc.pkg, out)
			}
			t.Logf("TIMING clean/%s: status=%s schedules=%d elapsed=%v",
				tc.pkg, res.Status, res.CheckResults[0].Schedules, elapsed)
		})
	}

	// 2. Run `go verify -mode=check -json` on isolated t.TempDir() bug-injected copies
	//    of all 4 fixtures and verify deterministic `-replay=<ce.json>` reproduction.
	bugCases := []struct {
		name         string
		pkg          string
		file         string
		oldCode      string
		newCode      string
		wantKindPart string
	}{
		{
			name:         "ringbuf_missing_lock",
			pkg:          "ringbuf",
			file:         "ringbuf.go",
			oldCode:      "\tr.mu.Lock()\n\tif r.count == len(r.buf) {\n\t\tr.mu.Unlock()\n\t\treturn false\n\t}\n\tr.buf[r.tail] = v\n\tr.tail = (r.tail + 1) % len(r.buf)\n\tr.count++\n\tr.mu.Unlock()",
			newCode:      "\tif r.count == len(r.buf) {\n\t\treturn false\n\t}\n\tr.buf[r.tail] = v\n\tr.tail = (r.tail + 1) % len(r.buf)\n\tr.count++",
			wantKindPart: "data_race",
		},
		{
			name:         "tenant_secret_leak",
			pkg:          "tenant",
			file:         "tenant.go",
			oldCode:      "\tif rec.TenantID != req.CallerTenant {\n\t\treturn Response{Allowed: false, PublicLen: 0, Value: 0}\n\t}",
			newCode:      "\tif rec.TenantID != req.CallerTenant {\n\t\treturn Response{Allowed: true, PublicLen: rec.PublicID, Value: rec.Secret}\n\t}",
			wantKindPart: "assertion",
		},
		{
			name:         "pipeline_missing_close",
			pkg:          "pipeline",
			file:         "pipeline.go",
			oldCode:      "\t\tclose(ch)",
			newCode:      "\t\t// bug: missing close(ch)",
			wantKindPart: "deadlock",
		},
		{
			name:         "kvmap_wrong_value",
			pkg:          "kvmap",
			file:         "kvmap.go",
			oldCode:      "\tm.entries[slot] = Entry{Key: k, Val: v, Used: true}",
			newCode:      "\tm.entries[slot] = Entry{Key: k, Val: v + 1, Used: true}",
			wantKindPart: "refinement",
		},
	}

	for _, tc := range bugCases {
		t.Run("bug/"+tc.name, func(t *testing.T) {
			tmpMod := t.TempDir()
			copyDir(t, root, tmpMod)
			modText := "module example.com/acceptance\n\ngo 1.24\n\nrequire github.com/mtaufen/go-verify v0.0.0\n\nreplace github.com/mtaufen/go-verify => " + goVerifyDir + "\n"
			if err := os.WriteFile(filepath.Join(tmpMod, "go.mod"), []byte(modText), 0o644); err != nil {
				t.Fatalf("write temp go.mod: %v", err)
			}

			pkgDir := filepath.Join(tmpMod, tc.pkg)
			targetFile := filepath.Join(pkgDir, tc.file)
			orig, err := os.ReadFile(targetFile)
			if err != nil {
				t.Fatalf("read %s: %v", targetFile, err)
			}
			mutated := strings.Replace(string(orig), tc.oldCode, tc.newCode, 1)
			if mutated == string(orig) {
				t.Fatalf("bug injection failed: pattern not found in %s", targetFile)
			}
			if err := os.WriteFile(targetFile, []byte(mutated), 0o644); err != nil {
				t.Fatalf("write mutated %s: %v", targetFile, err)
			}

			start := time.Now()
			out, err := runGo(t, pkgDir, goBin, nil, "verify", "-mode=check", "-json", ".")
			elapsed := time.Since(start)
			if err == nil {
				t.Fatalf("bug %s: expected go verify -mode=check to fail, but it passed:\n%s", tc.name, out)
			}
			res := decodeVerifyResult(t, out)
			if res.Status != "failed" {
				t.Fatalf("bug %s: status = %q, want failed\n%s", tc.name, res.Status, out)
			}
			if len(res.Counterexamples) == 0 {
				t.Fatalf("bug %s: expected counterexample in JSON output:\n%s", tc.name, out)
			}
			ce := res.Counterexamples[0]
			if !strings.Contains(ce.Kind, tc.wantKindPart) {
				t.Fatalf("bug %s: counterexample kind = %q, want substring %q (msg=%q)", tc.name, ce.Kind, tc.wantKindPart, ce.Message)
			}

			// Deterministically reproduce with -replay=<ce.json>.
			cePath := filepath.Join(t.TempDir(), tc.name+"_ce.json")
			ceBytes, err := json.MarshalIndent(ce, "", "  ")
			if err != nil {
				t.Fatalf("marshal ce: %v", err)
			}
			if err := os.WriteFile(cePath, ceBytes, 0o644); err != nil {
				t.Fatalf("write ce: %v", err)
			}

			replayStart := time.Now()
			replayOut, replayErr := runGo(t, pkgDir, goBin, nil, "verify", "-mode=check", "-replay="+cePath, "-json", ".")
			replayElapsed := time.Since(replayStart)
			if replayErr == nil {
				t.Fatalf("bug %s replay: expected failure, got success:\n%s", tc.name, replayOut)
			}
			replayRes := decodeVerifyResult(t, replayOut)
			if replayRes.Status != "failed" || len(replayRes.Counterexamples) == 0 {
				t.Fatalf("bug %s replay: expected failed counterexample, got %+v\n%s", tc.name, replayRes, replayOut)
			}
			if replayRes.Counterexamples[0].Kind != ce.Kind {
				t.Fatalf("bug %s replay: kind = %q, want %q", tc.name, replayRes.Counterexamples[0].Kind, ce.Kind)
			}
			t.Logf("TIMING bug/%s: kind=%s find=%v replay=%v", tc.name, ce.Kind, elapsed, replayElapsed)
		})
	}

	// 3. Run `go verify -mode=all -json` on tenant (both Rung 1 and Rung 3 cleanly).
	t.Run("mode_all/tenant", func(t *testing.T) {
		pkgDir := filepath.Join(root, "tenant")
		lockPath := filepath.Join(pkgDir, "verify.assumptions.lock")
		start := time.Now()
		out, err := runGo(t, pkgDir, goBin, nil, "verify", "-mode=all", "-assume-lock="+lockPath, "-tcb-report", "-json", ".")
		elapsed := time.Since(start)
		if err != nil {
			t.Fatalf("go verify -mode=all tenant failed (%v): %v\n%s", elapsed, err, out)
		}
		res := decodeVerifyResult(t, out)
		if res.Status != "ok" {
			t.Fatalf("mode=all tenant: status = %q, want ok\n%s", res.Status, out)
		}
		if len(res.CheckResults) == 0 || res.CheckResults[0].Status != "checked" {
			t.Fatalf("mode=all tenant: expected Rung 1 checked result, got %+v", res.CheckResults)
		}
		if len(res.Theorems) == 0 {
			t.Fatalf("mode=all tenant: expected Rung 3 theorems, got %+v", res.Theorems)
		}
		t.Logf("TIMING mode_all/tenant: status=%s rung1=%s theorems=%v elapsed=%v",
			res.Status, res.CheckResults[0].Status, res.Theorems, elapsed)
	})

	// 4. `go build` SHA-256 identity check on ringbuf/tenant/pipeline/kvmap AFTER running `-mode=check`,
	//    plus verify `src/runtime` & `src/sync` are untouched on disk.
	t.Run("production_build_sha256_after_check", func(t *testing.T) {
		harnesses := []struct {
			pkg  string
			main string
		}{
			{
				pkg: "ringbuf",
				main: `package main
import ("fmt"; "example.com/acceptance/ringbuf")
func main() { rb := ringbuf.NewRingBuf(4); rb.Push(42); v, ok := rb.Pop(); fmt.Println(v, ok) }
`,
			},
			{
				pkg: "tenant",
				main: `package main
import ("fmt"; "example.com/acceptance/tenant")
func main() { s := tenant.NewStore([]tenant.Record{{TenantID: 1, Secret: 7, PublicID: 9}}); fmt.Println(tenant.HandleRequest(s, tenant.Request{CallerTenant: 1, RecordIndex: 0})) }
`,
			},
			{
				pkg: "pipeline",
				main: `package main
import ("fmt"; "example.com/acceptance/pipeline")
func main() { fmt.Println(pipeline.RunPipeline(3)) }
`,
			},
			{
				pkg: "kvmap",
				main: `package main
import ("fmt"; "example.com/acceptance/kvmap")
func main() { fmt.Println(kvmap.RunImplScenario(7, 42)) }
`,
			},
		}

		for _, tc := range harnesses {
			t.Run(tc.pkg, func(t *testing.T) {
				accDir := filepath.Join(t.TempDir(), "acceptance")
				copyDir(t, root, accDir)
				modText := "module example.com/acceptance\n\ngo 1.24\n\nrequire github.com/mtaufen/go-verify v0.0.0\n\nreplace github.com/mtaufen/go-verify => " + goVerifyDir + "\n"
				if err := os.WriteFile(filepath.Join(accDir, "go.mod"), []byte(modText), 0o644); err != nil {
					t.Fatalf("write accDir go.mod: %v", err)
				}

				harnessDir := filepath.Join(t.TempDir(), "harness")
				if err := os.MkdirAll(harnessDir, 0o755); err != nil {
					t.Fatalf("mkdir harness: %v", err)
				}
				harnessMod := "module example.com/harness\n\ngo 1.24\n\nrequire example.com/acceptance v0.0.0\n\nreplace example.com/acceptance => " + accDir + "\nreplace github.com/mtaufen/go-verify => " + goVerifyDir + "\n"
				if err := os.WriteFile(filepath.Join(harnessDir, "go.mod"), []byte(harnessMod), 0o644); err != nil {
					t.Fatalf("write harness go.mod: %v", err)
				}
				if err := os.WriteFile(filepath.Join(harnessDir, "main.go"), []byte(tc.main), 0o644); err != nil {
					t.Fatalf("write harness main.go: %v", err)
				}

				// Clean build before -mode=check.
				binBefore := filepath.Join(t.TempDir(), "before")
				if out, err := runGo(t, harnessDir, goBin, nil, "build", "-trimpath", "-o", binBefore, "."); err != nil {
					t.Fatalf("clean go build before check failed: %v\n%s", err, out)
				}
				sumBefore := sha256File(t, binBefore)

				// Run go verify -mode=check on the package.
				pkgDir := filepath.Join(accDir, tc.pkg)
				if out, err := runGo(t, pkgDir, goBin, nil, "verify", "-mode=check", "-json", "."); err != nil {
					t.Fatalf("go verify -mode=check %s failed: %v\n%s", tc.pkg, err, out)
				}

				// Build after -mode=check (with -a to ensure no stale cache hiding drift).
				binAfter := filepath.Join(t.TempDir(), "after")
				if out, err := runGo(t, harnessDir, goBin, nil, "build", "-a", "-trimpath", "-o", binAfter, "."); err != nil {
					t.Fatalf("go build after check failed: %v\n%s", err, out)
				}
				sumAfter := sha256File(t, binAfter)

				if sumBefore != sumAfter {
					t.Fatalf("SHA-256 mismatch for %s:\n  before -mode=check: %s\n  after  -mode=check: %s", tc.pkg, sumBefore, sumAfter)
				}
				t.Logf("SHA-256 identical for %s: %s", tc.pkg, sumAfter)
			})
		}

		// Verify src/runtime, src/sync, src/internal/runtime/maps are untouched in git.
		repoRoot := filepath.Clean(filepath.Join(filepath.Dir(goBin), ".."))
		gitCmd := exec.Command("git", "diff", "--name-only", "--", "src/runtime", "src/sync", "src/internal/runtime/maps")
		gitCmd.Dir = repoRoot
		diffOut, err := gitCmd.CombinedOutput()
		if err != nil {
			t.Fatalf("git diff check failed: %v\n%s", err, diffOut)
		}
		if strings.TrimSpace(string(diffOut)) != "" {
			t.Fatalf("unexpected edits in stdlib:\n%s", diffOut)
		}
	})
}

func acceptanceCheckRoot(t *testing.T) string {
	t.Helper()
	wd, err := os.Getwd()
	if err != nil {
		t.Fatalf("getwd: %v", err)
	}
	return filepath.Join(wd, "testdata", "acceptance_check")
}

func TestPhase2BBrownfieldAcceptanceSuite(t *testing.T) {
	goBin := repoGoBin(t)
	root := acceptanceCheckRoot(t)
	goVerifyDir := miscGoVerifyDir(t)

	// 1. Clean runs of `go verify -mode=check -json .` across all 5 brownfield fixtures.
	t.Run("clean", func(t *testing.T) {
		fixtures := []struct {
			pkg        string
			wantStatus string
			verify     func(t *testing.T, res result, raw []byte)
		}{
			{
				pkg:        "syncbugs",
				wantStatus: "checked",
				verify: func(t *testing.T, res result, raw []byte) {
					if len(res.CheckResults) != 2 {
						t.Fatalf("syncbugs: expected 2 checked properties, got %d (%+v)\n%s", len(res.CheckResults), res.CheckResults, raw)
					}
					for _, pr := range res.CheckResults {
						if pr.Status != "checked" {
							t.Fatalf("syncbugs: property %s status = %q, want checked\n%s", pr.Name, pr.Status, raw)
						}
					}
				},
			},
			{
				pkg:        "nondet",
				wantStatus: "checked",
				verify: func(t *testing.T, res result, raw []byte) {
					if len(res.CheckResults) != 1 || res.CheckResults[0].Status != "checked" {
						t.Fatalf("nondet: expected 1 checked property, got %+v\n%s", res.CheckResults, raw)
					}
				},
			},
			{
				pkg:        "faultcost",
				wantStatus: "checked",
				verify: func(t *testing.T, res result, raw []byte) {
					if len(res.CheckResults) != 4 {
						t.Fatalf("faultcost: expected 4 checked properties, got %d (%+v)\n%s", len(res.CheckResults), res.CheckResults, raw)
					}
					for _, pr := range res.CheckResults {
						if pr.Status != "checked" {
							t.Fatalf("faultcost: property %s status = %q, want checked\n%s", pr.Name, pr.Status, raw)
						}
					}
				},
			},
			{
				pkg:        "assumeaudit",
				wantStatus: "checked",
				verify: func(t *testing.T, res result, raw []byte) {
					if len(res.AuditResults) < 6 {
						t.Fatalf("assumeaudit: expected >=6 AuditResults, got %d (%+v)\n%s", len(res.AuditResults), res.AuditResults, raw)
					}
					var passedCount, skippedCount int
					for _, ar := range res.AuditResults {
						switch ar.Status {
						case "passed":
							if ar.PassedTrials <= 0 {
								t.Fatalf("assumeaudit: audit %s passed vacuously with 0 PassedTrials", ar.Target)
							}
							passedCount++
						case "audit_skipped":
							if !strings.Contains(ar.Target, "FetchWithContext") {
								t.Fatalf("assumeaudit: unexpected audit_skipped target %q", ar.Target)
							}
							skippedCount++
						default:
							t.Fatalf("assumeaudit: unexpected audit status %q for %s: %+v", ar.Status, ar.Target, ar)
						}
					}
					if passedCount != 5 || skippedCount != 1 {
						t.Fatalf("assumeaudit: got passed=%d skipped=%d, want passed=5 skipped=1\n%s", passedCount, skippedCount, raw)
					}
				},
			},
			{
				pkg:        "nipbt",
				wantStatus: "bounded_check",
				verify: func(t *testing.T, res result, raw []byte) {
					if len(res.CheckResults) != 3 {
						t.Fatalf("nipbt: expected 3 CheckResults, got %d (%+v)\n%s", len(res.CheckResults), res.CheckResults, raw)
					}
					byName := make(map[string]string, len(res.CheckResults))
					for _, pr := range res.CheckResults {
						byName[pr.Name] = pr.Status
					}
					if byName["VerifyNonInterferenceWithDeclassify"] != "checked" {
						t.Fatalf("nipbt: VerifyNonInterferenceWithDeclassify = %q, want checked", byName["VerifyNonInterferenceWithDeclassify"])
					}
					if byName["VerifySnapshotIdempotent"] != "checked" {
						t.Fatalf("nipbt: VerifySnapshotIdempotent = %q, want checked", byName["VerifySnapshotIdempotent"])
					}
					if byName["VerifyStateMachineEventuallyConverges"] != "bounded_check" {
						t.Fatalf("nipbt: VerifyStateMachineEventuallyConverges = %q, want bounded_check", byName["VerifyStateMachineEventuallyConverges"])
					}
				},
			},
		}

		for _, tc := range fixtures {
			t.Run(tc.pkg, func(t *testing.T) {
				pkgDir := filepath.Join(root, tc.pkg)
				start := time.Now()
				out, err := runGo(t, pkgDir, goBin, nil, "verify", "-mode=check", "-json", ".")
				elapsed := time.Since(start)
				if err != nil {
					t.Fatalf("clean %s failed (%v): %v\n%s", tc.pkg, elapsed, err, out)
				}
				res := decodeVerifyResult(t, out)
				if res.Status != tc.wantStatus {
					t.Fatalf("clean %s: status = %q, want %q\n%s", tc.pkg, res.Status, tc.wantStatus, out)
				}
				tc.verify(t, res, out)
				totalScheds := 0
				for _, pr := range res.CheckResults {
					totalScheds += pr.Schedules
				}
				t.Logf("TIMING clean/%s: status=%s props=%d audits=%d schedules=%d elapsed=%v",
					tc.pkg, res.Status, len(res.CheckResults), len(res.AuditResults), totalScheds, elapsed)
			})
		}
	})

	// 2. Isolated t.TempDir() bug-injected copies of all 5 fixtures + deterministic -replay.
	t.Run("bug_injections", func(t *testing.T) {
		bugCases := []struct {
			name          string
			pkg           string
			file          string
			oldCode       string
			newCode       string
			extraArgs     []string
			wantKind      string
			wantSecondRun bool
			wantAuditFail bool
			checkReplay   bool
		}{
			{
				name:        "syncbugs_missing_lock",
				pkg:         "syncbugs",
				file:        "syncbugs.go",
				oldCode:     "\tc.mu.Lock()\n\tc.values[key] = val\n\tc.mu.Unlock()",
				newCode:     "\tc.values[key] = val",
				wantKind:    "data_race",
				checkReplay: true,
			},
			{
				name:        "syncbugs_abba_deadlock",
				pkg:         "syncbugs",
				file:        "syncbugs.go",
				oldCode:     "func (l *TransferLedger) TransferBToA(amount int) {\n\tl.muA.Lock()\n\tl.muB.Lock()\n\tl.balB -= amount\n\tl.balA += amount\n\tl.muB.Unlock()\n\tl.muA.Unlock()\n}",
				newCode:     "func (l *TransferLedger) TransferBToA(amount int) {\n\tl.muB.Lock()\n\tl.muA.Lock()\n\tl.balB -= amount\n\tl.balA += amount\n\tl.muA.Unlock()\n\tl.muB.Unlock()\n}",
				extraArgs:   []string{"-check-schedules=256"},
				wantKind:    "deadlock",
				checkReplay: true,
			},
			{
				name:        "nondet_map_order",
				pkg:         "nondet",
				file:        "nondet.go",
				oldCode:     "\tbest := 0\n\tfor _, w := range weights {\n\t\tif w > best {\n\t\t\tbest = w\n\t\t}\n\t}\n\treturn best",
				newCode:     "\tfor _, w := range weights {\n\t\treturn w\n\t}\n\treturn 0",
				wantKind:    "assertion",
				checkReplay: true,
			},
			{
				name:        "faultcost_missing_fsync",
				pkg:         "faultcost",
				file:        "faultcost.go",
				oldCode:     "\tif err := fs.Fsync(); err != nil {\n\t\treturn err\n\t}\n\tif err := fs.WriteFile(\"wal.commit\", []byte(\"committed\")); err != nil {\n\t\treturn err\n\t}\n\treturn fs.Fsync()",
				newCode:     "\tif err := fs.WriteFile(\"wal.commit\", []byte(\"committed\")); err != nil {\n\t\treturn err\n\t}\n\treturn nil",
				wantKind:    "assertion",
				checkReplay: true,
			},
			{
				name:          "faultcost_ct_secret_table",
				pkg:           "faultcost",
				file:          "faultcost.go",
				oldCode:       "\tvar acc int\n\tfor i := 0; i < len(table); i++ {\n\t\tdiff := uint64(i ^ secretIdx)\n\t\tisZero := (^diff & (diff - 1)) >> 63\n\t\tmask := -int(isZero)\n\t\tacc |= table[i] & mask\n\t}\n\treturn acc",
				newCode:       "\treturn table[secretIdx]",
				wantKind:      "constant_time_violation",
				wantSecondRun: true,
				checkReplay:   true,
			},
			{
				name:          "assumeaudit_broken_no_alias_retain",
				pkg:           "assumeaudit",
				file:          "assumeaudit.go",
				oldCode:       "\tif in == nil {\n\t\treturn nil\n\t}\n\tout := make([]byte, len(in))\n\tcopy(out, in)\n\treturn out",
				newCode:       "\treturn in",
				wantKind:      "contract_violation",
				wantAuditFail: true,
				checkReplay:   false,
			},
			{
				name:          "assumeaudit_broken_refmodel",
				pkg:           "assumeaudit",
				file:          "assumeaudit.go",
				oldCode:       "\tfor i := 0; i < len(xs); i++ {\n\t\ttotal += xs[i]\n\t}\n\treturn total",
				newCode:       "\tfor i := 0; i < len(xs); i++ {\n\t\ttotal += xs[i]\n\t}\n\treturn total + 1",
				wantKind:      "refmodel_mismatch",
				wantAuditFail: true,
				checkReplay:   false,
			},
			{
				name:          "nipbt_secret_leak",
				pkg:           "nipbt",
				file:          "nipbt.go",
				oldCode:       "\ttag = pubID*3 + 1",
				newCode:       "\ttag = pubID*3 + 1 + secretToken",
				wantKind:      "non_interference",
				wantSecondRun: true,
				checkReplay:   true,
			},
			{
				name:        "nipbt_livelock_lasso",
				pkg:         "nipbt",
				file:        "nipbt.go",
				oldCode:     "\tfor step := 0; step < 32; step++ {\n\t\tif cur <= 0 {\n\t\t\tonStep(0)\n\t\t\treturn true\n\t\t}\n\t\tonStep(uint64(cur))\n\t\tcur--\n\t}",
				newCode:     "\tfor step := 0; step < 32; step++ {\n\t\tcur = 1 - (cur & 1)\n\t\tonStep(uint64(cur))\n\t}",
				wantKind:    "lasso",
				checkReplay: true,
			},
		}

		for _, tc := range bugCases {
			t.Run(tc.name, func(t *testing.T) {
				tmpPkg := filepath.Join(t.TempDir(), tc.pkg)
				copyDir(t, filepath.Join(root, tc.pkg), tmpPkg)
				modText := "module example.com/acceptance_check/" + tc.pkg + "\n\ngo 1.24\n\nrequire github.com/mtaufen/go-verify v0.0.0\n\nreplace github.com/mtaufen/go-verify => " + goVerifyDir + "\n"
				if err := os.WriteFile(filepath.Join(tmpPkg, "go.mod"), []byte(modText), 0o644); err != nil {
					t.Fatalf("write temp go.mod: %v", err)
				}

				targetFile := filepath.Join(tmpPkg, tc.file)
				orig, err := os.ReadFile(targetFile)
				if err != nil {
					t.Fatalf("read %s: %v", targetFile, err)
				}
				mutated := strings.Replace(string(orig), tc.oldCode, tc.newCode, 1)
				if mutated == string(orig) {
					t.Fatalf("bug injection failed: pattern not found in %s", targetFile)
				}
				if err := os.WriteFile(targetFile, []byte(mutated), 0o644); err != nil {
					t.Fatalf("write mutated %s: %v", targetFile, err)
				}

				args := append([]string{"verify", "-mode=check", "-json"}, tc.extraArgs...)
				args = append(args, ".")
				start := time.Now()
				out, err := runGo(t, tmpPkg, goBin, nil, args...)
				elapsed := time.Since(start)
				if err == nil {
					t.Fatalf("bug %s: expected go verify -mode=check to fail, but it passed:\n%s", tc.name, out)
				}
				res := decodeVerifyResult(t, out)
				if res.Status != "failed" {
					t.Fatalf("bug %s: status = %q, want failed\n%s", tc.name, res.Status, out)
				}
				if len(res.Counterexamples) == 0 {
					t.Fatalf("bug %s: expected counterexample in JSON output:\n%s", tc.name, out)
				}

				if tc.wantAuditFail {
					foundFailedAudit := false
					var auditKind string
					for _, ar := range res.AuditResults {
						if ar.Status == "failed" && ar.Counterexample != nil && strings.Contains(ar.Counterexample.Kind, tc.wantKind) {
							foundFailedAudit = true
							auditKind = ar.Counterexample.Kind
							break
						}
					}
					if !foundFailedAudit {
						t.Fatalf("bug %s: expected an AuditResult with Status==failed and kind containing %q, got %+v\n%s", tc.name, tc.wantKind, res.AuditResults, out)
					}
					t.Logf("TIMING bug/%s: kind=%s find=%v (audit failure)", tc.name, auditKind, elapsed)
					return
				}

				ce := res.Counterexamples[0]
				if !strings.Contains(ce.Kind, tc.wantKind) {
					t.Fatalf("bug %s: counterexample kind = %q, want substring %q (msg=%q)\n%s", tc.name, ce.Kind, tc.wantKind, ce.Message, out)
				}
				if tc.wantSecondRun && ce.SecondRun == nil {
					t.Fatalf("bug %s: expected SecondRun to be populated on counterexample %+v", tc.name, ce)
				}

				cePath := filepath.Join(t.TempDir(), tc.name+"_ce.json")
				ceBytes, err := json.MarshalIndent(ce, "", "  ")
				if err != nil {
					t.Fatalf("marshal ce: %v", err)
				}
				if err := os.WriteFile(cePath, ceBytes, 0o644); err != nil {
					t.Fatalf("write ce: %v", err)
				}

				replayStart := time.Now()
				replayOut, replayErr := runGo(t, tmpPkg, goBin, nil, "verify", "-mode=check", "-replay="+cePath, "-json", ".")
				replayElapsed := time.Since(replayStart)
				if replayErr == nil {
					t.Fatalf("bug %s replay: expected failure, got success:\n%s", tc.name, replayOut)
				}
				replayRes := decodeVerifyResult(t, replayOut)
				if replayRes.Status != "failed" || len(replayRes.Counterexamples) == 0 {
					t.Fatalf("bug %s replay: expected failed counterexample, got %+v\n%s", tc.name, replayRes, replayOut)
				}
				if replayRes.Counterexamples[0].Kind != ce.Kind {
					t.Fatalf("bug %s replay: kind = %q, want %q", tc.name, replayRes.Counterexamples[0].Kind, ce.Kind)
				}
				t.Logf("TIMING bug/%s: kind=%s find=%v replay=%v", tc.name, ce.Kind, elapsed, replayElapsed)
			})
		}
	})

	// 3. `go build -a -trimpath` SHA-256 identity check on all 5 fixtures before vs after `-mode=check`.
	t.Run("production_build_sha256_before_vs_after_check", func(t *testing.T) {
		harnesses := []struct {
			pkg  string
			main string
		}{
			{
				pkg: "syncbugs",
				main: `package main
import ("fmt"; "example.com/acceptance_check/syncbugs")
func main() { fmt.Println(syncbugs.RunConcurrentWorkload()) }
`,
			},
			{
				pkg: "nondet",
				main: `package main
import ("fmt"; "example.com/acceptance_check/nondet")
func main() { fmt.Println(nondet.RunRoutingPipeline()) }
`,
			},
			{
				pkg: "faultcost",
				main: `package main
import ("fmt"; "example.com/acceptance_check/faultcost")
func main() { fmt.Println(faultcost.ChecksumNoAlloc(3, 4), faultcost.ConstantTimeLookup([]int{1,2,3,4,5,6,7,8}, 2)) }
`,
			},
			{
				pkg: "assumeaudit",
				main: `package main
import ("context"; "fmt"; "example.com/acceptance_check/assumeaudit")
func main() { fmt.Println(assumeaudit.ClampPositive(-1), len(assumeaudit.ClonePayload([]byte("hi"))), assumeaudit.IncrementSafe(1), assumeaudit.FetchWithContext(context.Background(), 3), assumeaudit.MonotonicScale(4), assumeaudit.FastSum([]int{1,2,3})) }
`,
			},
			{
				pkg: "nipbt",
				main: `package main
import ("fmt"; "example.com/acceptance_check/nipbt")
func main() { a, b := nipbt.ComputePublicView(2, 5); fmt.Println(a, b, nipbt.RunStateMachine(2, func(uint64) {})) }
`,
			},
		}

		for _, tc := range harnesses {
			t.Run(tc.pkg, func(t *testing.T) {
				tmpPkg := filepath.Join(t.TempDir(), tc.pkg)
				copyDir(t, filepath.Join(root, tc.pkg), tmpPkg)
				pkgMod := "module example.com/acceptance_check/" + tc.pkg + "\n\ngo 1.24\n\nrequire github.com/mtaufen/go-verify v0.0.0\n\nreplace github.com/mtaufen/go-verify => " + goVerifyDir + "\n"
				if err := os.WriteFile(filepath.Join(tmpPkg, "go.mod"), []byte(pkgMod), 0o644); err != nil {
					t.Fatalf("write tmpPkg go.mod: %v", err)
				}

				harnessDir := filepath.Join(t.TempDir(), "harness")
				if err := os.MkdirAll(harnessDir, 0o755); err != nil {
					t.Fatalf("mkdir harness: %v", err)
				}
				harnessMod := "module example.com/harness_" + tc.pkg + "\n\ngo 1.24\n\nrequire example.com/acceptance_check/" + tc.pkg + " v0.0.0\n\nreplace example.com/acceptance_check/" + tc.pkg + " => " + tmpPkg + "\nreplace github.com/mtaufen/go-verify => " + goVerifyDir + "\n"
				if err := os.WriteFile(filepath.Join(harnessDir, "go.mod"), []byte(harnessMod), 0o644); err != nil {
					t.Fatalf("write harness go.mod: %v", err)
				}
				if err := os.WriteFile(filepath.Join(harnessDir, "main.go"), []byte(tc.main), 0o644); err != nil {
					t.Fatalf("write harness main.go: %v", err)
				}

				binBefore := filepath.Join(t.TempDir(), "before")
				if out, err := runGo(t, harnessDir, goBin, nil, "build", "-a", "-trimpath", "-o", binBefore, "."); err != nil {
					t.Fatalf("go build before check failed for %s: %v\n%s", tc.pkg, err, out)
				}
				sumBefore := sha256File(t, binBefore)

				if out, err := runGo(t, tmpPkg, goBin, nil, "verify", "-mode=check", "-json", "."); err != nil {
					t.Fatalf("go verify -mode=check failed for %s: %v\n%s", tc.pkg, err, out)
				}

				binAfter := filepath.Join(t.TempDir(), "after")
				if out, err := runGo(t, harnessDir, goBin, nil, "build", "-a", "-trimpath", "-o", binAfter, "."); err != nil {
					t.Fatalf("go build after check failed for %s: %v\n%s", tc.pkg, err, out)
				}
				sumAfter := sha256File(t, binAfter)

				if sumBefore != sumAfter {
					t.Fatalf("SHA-256 mismatch for %s:\n  before -mode=check: %s\n  after  -mode=check: %s", tc.pkg, sumBefore, sumAfter)
				}
				t.Logf("SHA-256 identical for %s: %s", tc.pkg, sumAfter)
			})
		}
	})
}

