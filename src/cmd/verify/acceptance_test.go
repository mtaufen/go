// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"

	"cmd/verify/internal/elab"
	"cmd/verify/internal/kernel"
	"cmd/verify/internal/tcb"
)

func repoGoBin(t *testing.T) string {
	t.Helper()
	goBin := filepath.Join(runtime.GOROOT(), "bin", "go")
	if _, err := os.Stat(goBin); err == nil {
		return goBin
	}
	wd, err := os.Getwd()
	if err != nil {
		t.Fatalf("getwd: %v", err)
	}
	cand := filepath.Clean(filepath.Join(wd, "..", "..", "..", "bin", "go"))
	if _, err := os.Stat(cand); err == nil {
		return cand
	}
	t.Fatalf("cannot locate fork go binary (checked %s and %s)", goBin, cand)
	return ""
}

func acceptanceRoot(t *testing.T) string {
	t.Helper()
	wd, err := os.Getwd()
	if err != nil {
		t.Fatalf("getwd: %v", err)
	}
	return filepath.Join(wd, "testdata", "acceptance")
}

func miscGoVerifyDir(t *testing.T) string {
	t.Helper()
	wd, err := os.Getwd()
	if err != nil {
		t.Fatalf("getwd: %v", err)
	}
	return filepath.Clean(filepath.Join(wd, "..", "..", "..", "misc", "go-verify"))
}

func runGo(t *testing.T, dir, goBin string, env []string, args ...string) ([]byte, error) {
	t.Helper()
	cmd := exec.Command(goBin, args...)
	cmd.Dir = dir
	if len(env) > 0 {
		cmd.Env = append(os.Environ(), env...)
	}
	return cmd.CombinedOutput()
}

func copyDir(t *testing.T, src, dst string) {
	t.Helper()
	if err := os.MkdirAll(dst, 0o755); err != nil {
		t.Fatalf("mkdir %s: %v", dst, err)
	}
	entries, err := os.ReadDir(src)
	if err != nil {
		t.Fatalf("readdir %s: %v", src, err)
	}
	for _, e := range entries {
		s := filepath.Join(src, e.Name())
		d := filepath.Join(dst, e.Name())
		if e.IsDir() {
			copyDir(t, s, d)
			continue
		}
		data, err := os.ReadFile(s)
		if err != nil {
			t.Fatalf("read %s: %v", s, err)
		}
		if err := os.WriteFile(d, data, 0o644); err != nil {
			t.Fatalf("write %s: %v", d, err)
		}
	}
}

func sha256File(t *testing.T, path string) string {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read %s: %v", path, err)
	}
	sum := sha256.Sum256(data)
	return hex.EncodeToString(sum[:])
}

func decodeVerifyResult(t *testing.T, raw []byte) result {
	t.Helper()
	// Find the JSON line emitted by cmd/verify.
	for _, line := range strings.Split(strings.TrimSpace(string(raw)), "\n") {
		line = strings.TrimSpace(line)
		if strings.HasPrefix(line, "{") && strings.HasSuffix(line, "}") {
			var res result
			if err := json.Unmarshal([]byte(line), &res); err == nil && res.PkgPath != "" {
				return res
			}
		}
	}
	t.Fatalf("no cmd/verify JSON result found in output:\n%s", raw)
	return result{}
}

func TestAcceptancePositiveProofs(t *testing.T) {
	goBin := repoGoBin(t)
	root := acceptanceRoot(t)

	env, err := elab.DefaultLogicEnv()
	if err != nil {
		t.Fatalf("DefaultLogicEnv: %v", err)
	}

	cases := []struct {
		pkg        string
		obligation string
		class      elab.RungClass
		fairness   string
		declass    string
		refModel   string
	}{
		{
			pkg:        "ringbuf",
			obligation: "VerifyRingBufSafety",
			class:      elab.Rung123Safety,
			fairness:   "NoFairness",
		},
		{
			pkg:        "tenant",
			obligation: "VerifyTenantIsolation",
			class:      elab.Rung123KSafety,
			fairness:   "NoFairness",
			declass:    "PublicLen",
		},
		{
			pkg:        "pipeline",
			obligation: "VerifyPipelineDelivers",
			class:      elab.Rung3Liveness,
			fairness:   "WeakFair",
		},
		{
			pkg:        "kvmap",
			obligation: "VerifyKVRefinesModel",
			class:      elab.Rung3HyperRefines,
			fairness:   "WeakFair",
			refModel:   "RunModelScenario",
		},
	}

	for _, tc := range cases {
		t.Run(tc.pkg, func(t *testing.T) {
			pkgDir := filepath.Join(root, tc.pkg)
			certPath := filepath.Join(pkgDir, tc.pkg+".vcert")
			lockPath := filepath.Join(pkgDir, "verify.assumptions.lock")

			// 1. Directly check the committed .vcert has zero user axioms and only
			// Lean's 3 standard mathematical foundations.
			certBytes, err := os.ReadFile(certPath)
			if err != nil {
				t.Fatalf("missing certificate %s: %v", certPath, err)
			}
			cert, err := kernel.DecodeCert(certBytes)
			if err != nil {
				t.Fatalf("DecodeCert(%s): %v", certPath, err)
			}
			for _, d := range cert.Decls {
				if d.Kind == kernel.DeclAxiom {
					t.Fatalf("certificate %s must not contain DeclAxiom (%s)", certPath, d.Name)
				}
			}
			thms, err := kernel.VerifyCert(env, cert)
			if err != nil {
				t.Fatalf("VerifyCert(%s): %v", certPath, err)
			}
			if len(thms) != 1 || thms[0].Name() != tc.obligation {
				t.Fatalf("VerifyCert(%s) theorems = %v, want [%s]", certPath, thms, tc.obligation)
			}
			if ua := thms[0].UserAxioms(); len(ua) > 0 {
				t.Fatalf("theorem %s uses unexpected user axioms: %v", tc.obligation, ua)
			}
			for _, fa := range thms[0].FoundationAxioms() {
				if !slices.Contains(tcb.StandardFoundations, fa) {
					t.Fatalf("theorem %s uses non-standard foundation axiom %q", tc.obligation, fa)
				}
			}

			// 2. Run CI mode (without -gen-certs) with reviewed assume-lock.
			out, err := runGo(t, pkgDir, goBin, nil, "verify", "-mode=prove", "-assume-lock="+lockPath, "-tcb-report", "-json", ".")
			if err != nil {
				t.Fatalf("go verify CI mode failed for %s: %v\n%s", tc.pkg, err, out)
			}
			res := decodeVerifyResult(t, out)
			if res.Status != "ok" {
				t.Fatalf("status = %q, want ok\n%s", res.Status, out)
			}
			if !slices.Contains(res.Theorems, tc.obligation) {
				t.Fatalf("theorems = %v, want %s", res.Theorems, tc.obligation)
			}
			if len(res.Obligations) != 1 {
				t.Fatalf("obligations = %+v, want 1", res.Obligations)
			}
			ob := res.Obligations[0]
			if ob.Name != tc.obligation || ob.Class != tc.class || ob.Fairness != tc.fairness {
				t.Fatalf("obligation = %+v, want name=%s class=%s fairness=%s", ob, tc.obligation, tc.class, tc.fairness)
			}
			if tc.declass != "" {
				found := false
				for _, d := range ob.Declassifications {
					if strings.Contains(d, tc.declass) {
						found = true
						break
					}
				}
				if !found {
					t.Fatalf("declassifications = %v, want entry containing %q", ob.Declassifications, tc.declass)
				}
			}
			if tc.refModel != "" {
				if res.VSum == nil {
					t.Fatalf("expected vsum in JSON output")
				}
				found := false
				for _, e := range res.VSum.Manifest.Entries {
					if e.Kind == tcb.KindRefModel && (strings.Contains(e.Symbol, tc.refModel) || strings.Contains(e.Detail, tc.refModel)) {
						found = true
						break
					}
				}
				if !found {
					t.Fatalf("manifest entries = %+v, want RefModel containing %q", res.VSum.Manifest.Entries, tc.refModel)
				}
			}

			// 3. Prove CI mode never compiles or executes *_proof.go (Decision 2A).
			tmpMod := t.TempDir()
			copyDir(t, root, tmpMod)
			// Rewrite replace directive to point at real misc/go-verify.
			modText := "module example.com/acceptance\n\ngo 1.24\n\nrequire github.com/mtaufen/go-verify v0.0.0\n\nreplace github.com/mtaufen/go-verify => " + miscGoVerifyDir(t) + "\n"
			if err := os.WriteFile(filepath.Join(tmpMod, "go.mod"), []byte(modText), 0o644); err != nil {
				t.Fatalf("write temp go.mod: %v", err)
			}
			tmpPkg := filepath.Join(tmpMod, tc.pkg)
			brokenProof := "//go:build verify\n\npackage " + tc.pkg + "\n\nfunc broken() { mustNotCompileInCIMode() }\n"
			if err := os.WriteFile(filepath.Join(tmpPkg, tc.pkg+"_proof.go"), []byte(brokenProof), 0o644); err != nil {
				t.Fatalf("write broken proof file: %v", err)
			}
			outCI, err := runGo(t, tmpPkg, goBin, nil, "verify", "-mode=prove", "-assume-lock=verify.assumptions.lock", "-json", ".")
			if err != nil {
				t.Fatalf("CI mode unexpectedly compiled/ran *_proof.go for %s: %v\n%s", tc.pkg, err, outCI)
			}
		})
	}
}

func TestAcceptanceTenantNegRefinementParadox(t *testing.T) {
	goBin := repoGoBin(t)
	pkgDir := filepath.Join(acceptanceRoot(t), "tenant_neg")

	// Static CI mode must fail immediately with Trap #8 Refinement Paradox.
	out, err := runGo(t, pkgDir, goBin, nil, "verify", "-mode=prove", "-json", ".")
	if err == nil {
		t.Fatalf("expected tenant_neg to fail Trap #8 Refinement Paradox, but it succeeded:\n%s", out)
	}
	res := decodeVerifyResult(t, out)
	if len(res.Diagnostics) == 0 || res.Diagnostics[0].Kind != "trap8_refinement_paradox" {
		t.Fatalf("expected trap8_refinement_paradox diagnostic, got: %+v\nraw:\n%s", res.Diagnostics, out)
	}
	if !strings.Contains(strings.ToLower(res.Diagnostics[0].Message), "refinement paradox") {
		t.Fatalf("diagnostic message missing 'refinement paradox': %s", res.Diagnostics[0].Message)
	}

	// Even with -gen-certs, Trap #8 must still reject it.
	tmpMod := t.TempDir()
	copyDir(t, acceptanceRoot(t), tmpMod)
	modText := "module example.com/acceptance\n\ngo 1.24\n\nrequire github.com/mtaufen/go-verify v0.0.0\n\nreplace github.com/mtaufen/go-verify => " + miscGoVerifyDir(t) + "\n"
	if err := os.WriteFile(filepath.Join(tmpMod, "go.mod"), []byte(modText), 0o644); err != nil {
		t.Fatalf("write temp go.mod: %v", err)
	}
	tmpPkg := filepath.Join(tmpMod, "tenant_neg")
	outGen, err := runGo(t, tmpPkg, goBin, nil, "verify", "-mode=prove", "-gen-certs", "-json", ".")
	if err == nil {
		t.Fatalf("expected tenant_neg -gen-certs to fail Trap #8, but it succeeded:\n%s", outGen)
	}
	resGen := decodeVerifyResult(t, outGen)
	if len(resGen.Diagnostics) == 0 || resGen.Diagnostics[0].Kind != "trap8_refinement_paradox" {
		t.Fatalf("expected trap8_refinement_paradox with -gen-certs, got: %+v\nraw:\n%s", resGen.Diagnostics, outGen)
	}
}

func TestAcceptancePipelineNoFairnessFails(t *testing.T) {
	goBin := repoGoBin(t)
	tmpMod := t.TempDir()
	copyDir(t, acceptanceRoot(t), tmpMod)
	modText := "module example.com/acceptance\n\ngo 1.24\n\nrequire github.com/mtaufen/go-verify v0.0.0\n\nreplace github.com/mtaufen/go-verify => " + miscGoVerifyDir(t) + "\n"
	if err := os.WriteFile(filepath.Join(tmpMod, "go.mod"), []byte(modText), 0o644); err != nil {
		t.Fatalf("write temp go.mod: %v", err)
	}

	tmpPkg := filepath.Join(tmpMod, "pipeline")
	specPath := filepath.Join(tmpPkg, "pipeline_verify.go")
	data, err := os.ReadFile(specPath)
	if err != nil {
		t.Fatalf("read %s: %v", specPath, err)
	}
	mutated := strings.Replace(string(data), "verify.WeakFair", "verify.NoFairness", 1)
	if mutated == string(data) {
		t.Fatalf("failed to replace verify.WeakFair with verify.NoFairness in %s", specPath)
	}
	if err := os.WriteFile(specPath, []byte(mutated), 0o644); err != nil {
		t.Fatalf("write mutated %s: %v", specPath, err)
	}

	// Remove any copied cert so -gen-certs generates from scratch against NoFairness.
	_ = os.Remove(filepath.Join(tmpPkg, "pipeline.vcert"))

	out, err := runGo(t, tmpPkg, goBin, nil, "verify", "-mode=prove", "-gen-certs", "-json", ".")
	if err == nil {
		t.Fatalf("expected pipeline under Concurrent(NoFairness) to fail proof check, but it succeeded:\n%s", out)
	}
	res := decodeVerifyResult(t, out)
	if res.Status != "failed" || len(res.Diagnostics) == 0 {
		t.Fatalf("expected failed diagnostic for NoFairness pipeline, got: %+v\nraw:\n%s", res, out)
	}
}

func TestAcceptanceAssumeLockDrift(t *testing.T) {
	goBin := repoGoBin(t)
	pkgDir := filepath.Join(acceptanceRoot(t), "tenant")
	origLockPath := filepath.Join(pkgDir, "verify.assumptions.lock")
	origBytes, err := os.ReadFile(origLockPath)
	if err != nil {
		t.Fatalf("read %s: %v", origLockPath, err)
	}

	var manifest tcb.Manifest
	if err := json.Unmarshal(origBytes, &manifest); err != nil {
		t.Fatalf("unmarshal %s: %v", origLockPath, err)
	}
	filtered := make([]tcb.Entry, 0, len(manifest.Entries))
	removed := false
	for _, e := range manifest.Entries {
		if e.Kind == tcb.KindDeclassify {
			removed = true
			continue
		}
		filtered = append(filtered, e)
	}
	if !removed {
		t.Fatalf("expected tenant verify.assumptions.lock to contain a %s entry, got %+v", tcb.KindDeclassify, manifest.Entries)
	}
	manifest.Entries = filtered
	mutatedPath := filepath.Join(t.TempDir(), "drifted.lock")
	if err := tcb.WriteLock(manifest, mutatedPath); err != nil {
		t.Fatalf("WriteLock mutated: %v", err)
	}

	out, err := runGo(t, pkgDir, goBin, nil, "verify", "-mode=prove", "-assume-lock="+mutatedPath, "-json", ".")
	if err == nil {
		t.Fatalf("expected -assume-lock drift to fail, but it succeeded:\n%s", out)
	}
	res := decodeVerifyResult(t, out)
	if len(res.Diagnostics) == 0 || res.Diagnostics[0].Kind != "assume_lock_mismatch" {
		t.Fatalf("expected assume_lock_mismatch diagnostic, got: %+v\nraw:\n%s", res.Diagnostics, out)
	}
	if !strings.Contains(res.Diagnostics[0].Message, string(tcb.KindDeclassify)) {
		t.Fatalf("expected drift message to mention %s, got: %s", tcb.KindDeclassify, res.Diagnostics[0].Message)
	}
}

func TestAcceptanceProductionGoBuildIdentical(t *testing.T) {
	goBin := repoGoBin(t)
	root := acceptanceRoot(t)

	harnesses := []struct {
		pkg  string
		main string
	}{
		{
			pkg: "ringbuf",
			main: `package main
import (
	"fmt"
	"example.com/acceptance/ringbuf"
)
func main() {
	rb := ringbuf.NewRingBuf(4)
	rb.Push(42)
	v, ok := rb.Pop()
	fmt.Println(v, ok, rb.Len(), rb.Cap())
}
`,
		},
		{
			pkg: "tenant",
			main: `package main
import (
	"fmt"
	"example.com/acceptance/tenant"
)
func main() {
	s := tenant.NewStore([]tenant.Record{{TenantID: 1, Secret: 7, PublicID: 9}})
	fmt.Println(tenant.HandleRequest(s, tenant.Request{CallerTenant: 1, RecordIndex: 0}))
}
`,
		},
		{
			pkg: "tenant_neg",
			main: `package main
import (
	"fmt"
	"example.com/acceptance/tenant_neg"
)
func main() {
	fmt.Println(tenant_neg.HandleRequest(tenant_neg.Record{TenantID: 1, Secret: 7}, tenant_neg.Request{CallerTenant: 1}))
}
`,
		},
		{
			pkg: "pipeline",
			main: `package main
import (
	"fmt"
	"example.com/acceptance/pipeline"
)
func main() {
	fmt.Println(pipeline.RunPipeline(3))
}
`,
		},
		{
			pkg: "kvmap",
			main: `package main
import (
	"fmt"
	"example.com/acceptance/kvmap"
)
func main() {
	fmt.Println(kvmap.RunImplScenario(7, 42))
	fmt.Println(kvmap.RunModelScenario(7, 42))
}
`,
		},
	}

	for _, tc := range harnesses {
		t.Run(tc.pkg, func(t *testing.T) {
			accDir := filepath.Join(t.TempDir(), "acceptance")
			copyDir(t, root, accDir)

			harnessDir := filepath.Join(t.TempDir(), "harness")
			if err := os.MkdirAll(harnessDir, 0o755); err != nil {
				t.Fatalf("mkdir harness: %v", err)
			}
			modContent := "module example.com/harness\n\ngo 1.24\n\nrequire example.com/acceptance v0.0.0\n\nreplace example.com/acceptance => " + accDir + "\nreplace github.com/mtaufen/go-verify => " + miscGoVerifyDir(t) + "\n"
			if err := os.WriteFile(filepath.Join(harnessDir, "go.mod"), []byte(modContent), 0o644); err != nil {
				t.Fatalf("write harness go.mod: %v", err)
			}
			if err := os.WriteFile(filepath.Join(harnessDir, "main.go"), []byte(tc.main), 0o644); err != nil {
				t.Fatalf("write harness main.go: %v", err)
			}

			// Build A: with *_verify.go, *_proof.go, .vcert, and .lock present.
			binWith := filepath.Join(t.TempDir(), "app-with")
			if out, err := runGo(t, harnessDir, goBin, nil, "build", "-trimpath", "-o", binWith, "."); err != nil {
				t.Fatalf("go build (with verify files) failed: %v\n%s", err, out)
			}
			deps, err := runGo(t, harnessDir, goBin, nil, "list", "-f", "{{range .Deps}}{{.}}\n{{end}}", ".")
			if err != nil {
				t.Fatalf("go list deps failed: %v\n%s", err, deps)
			}
			if strings.Contains(string(deps), "go-verify") {
				t.Fatalf("production build unexpectedly depends on go-verify:\n%s", deps)
			}
			pkgFiles, err := runGo(t, harnessDir, goBin, nil, "list", "-f", "{{.GoFiles}}", "example.com/acceptance/"+tc.pkg)
			if err != nil {
				t.Fatalf("go list GoFiles failed: %v\n%s", err, pkgFiles)
			}
			if strings.Contains(string(pkgFiles), "_verify.go") || strings.Contains(string(pkgFiles), "_proof.go") {
				t.Fatalf("production build unexpectedly included verify/proof files: %s", pkgFiles)
			}

			// Remove all verification artifacts so only production .go files remain.
			pkgDir := filepath.Join(accDir, tc.pkg)
			entries, err := os.ReadDir(pkgDir)
			if err != nil {
				t.Fatalf("readdir %s: %v", pkgDir, err)
			}
			for _, e := range entries {
				name := e.Name()
				if strings.HasSuffix(name, "_verify.go") || strings.HasSuffix(name, "_proof.go") || strings.HasSuffix(name, ".vcert") || strings.HasSuffix(name, ".lock") {
					if err := os.Remove(filepath.Join(pkgDir, name)); err != nil {
						t.Fatalf("remove %s: %v", name, err)
					}
				}
			}

			// Build B: production-only copy at identical path, clean rebuild.
			binWithout := filepath.Join(t.TempDir(), "app-without")
			if out, err := runGo(t, harnessDir, goBin, nil, "build", "-a", "-trimpath", "-o", binWithout, "."); err != nil {
				t.Fatalf("go build (production only) failed: %v\n%s", err, out)
			}

			sumWith := sha256File(t, binWith)
			sumWithout := sha256File(t, binWithout)
			if sumWith != sumWithout {
				t.Fatalf("production binary SHA-256 mismatch for %s:\n  with verify/proof files: %s\n  production only:         %s", tc.pkg, sumWith, sumWithout)
			}
		})
	}
}
