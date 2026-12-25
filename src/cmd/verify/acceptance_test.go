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
	"time"

	"cmd/internal/verifyir"
	"cmd/verify/internal/coreir"
	"cmd/verify/internal/elab"
	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/opsem"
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

func unfoldApps(t kernel.Term) (kernel.Term, []kernel.Term) {
	var args []kernel.Term
	cur := t
	for {
		app, ok := cur.(kernel.AppTerm)
		if !ok {
			break
		}
		args = append(args, app.Arg)
		cur = app.Fn
	}
	slices.Reverse(args)
	return cur, args
}

func constName(t kernel.Term) (string, bool) {
	c, ok := t.(kernel.ConstTerm)
	if !ok {
		return "", false
	}
	return c.Name, true
}

func decodeNatTerm(t kernel.Term) (int, bool) {
	n := 0
	cur := t
	for {
		if name, ok := constName(cur); ok && name == opsem.NatZero {
			return n, true
		}
		if app, ok := cur.(kernel.AppTerm); ok {
			if fn, ok := constName(app.Fn); ok && fn == opsem.NatSucc {
				n++
				cur = app.Arg
				continue
			}
		}
		return 0, false
	}
}

func decodeListTerms(t kernel.Term) []kernel.Term {
	var out []kernel.Term
	cur := t
	for {
		head, args := unfoldApps(cur)
		if name, ok := constName(head); ok && name == "List.cons" && len(args) == 3 {
			out = append(out, args[1])
			cur = args[2]
			continue
		}
		return out
	}
}

func walkTerm(t kernel.Term, fn func(kernel.Term)) {
	fn(t)
	switch tm := t.(type) {
	case kernel.AppTerm:
		walkTerm(tm.Fn, fn)
		walkTerm(tm.Arg, fn)
	case kernel.LamTerm:
		walkTerm(tm.Type, fn)
		walkTerm(tm.Body, fn)
	case kernel.PiTerm:
		walkTerm(tm.Type, fn)
		walkTerm(tm.Body, fn)
	case kernel.LetTerm:
		walkTerm(tm.Type, fn)
		walkTerm(tm.Val, fn)
		walkTerm(tm.Body, fn)
	}
}

func extractVerifyCfg(t *testing.T, output string) []byte {
	t.Helper()
	for _, line := range strings.Split(output, "\n") {
		line = strings.TrimSpace(line)
		if strings.HasPrefix(line, "{") && strings.Contains(line, `"VIRPath"`) {
			if idx := strings.LastIndex(line, "}EOF"); idx >= 0 {
				line = line[:idx+1]
			}
			return []byte(line)
		}
	}
	t.Fatalf("could not find verify.cfg JSON in go verify -x output:\n%s", output)
	return nil
}

func repoVerifyTool(t *testing.T, goBin string) string {
	t.Helper()
	repoRoot := filepath.Clean(filepath.Join(filepath.Dir(goBin), ".."))
	cand := filepath.Join(repoRoot, "pkg", "tool", runtime.GOOS+"_"+runtime.GOARCH, "verify")
	if _, err := os.Stat(cand); err == nil {
		return cand
	}
	t.Fatalf("cannot locate cmd/verify tool at %s", cand)
	return ""
}

func TestAcceptanceFaithfulness(t *testing.T) {
	goBin := repoGoBin(t)
	verifyBin := repoVerifyTool(t, goBin)
	root := acceptanceRoot(t)

	cases := []struct {
		pkg           string
		requireFuncs  []string
		requireCalls  []string
		requireGo     bool
		checkClosures bool
	}{
		{
			pkg:           "ringbuf",
			requireFuncs:  []string{"NewRingBuf", "Push", "Pop", "Len", "Cap"},
			requireCalls:  []string{"NewRingBuf", "Push", "Pop", "Len", "Cap"},
			requireGo:     true,
			checkClosures: true,
		},
		{
			pkg:          "tenant",
			requireFuncs: []string{"NewStore", "HandleRequest"},
			requireCalls: []string{"NewStore", "HandleRequest"},
		},
		{
			pkg:          "pipeline",
			requireFuncs: []string{"RunPipeline"},
			requireCalls: []string{"RunPipeline"},
			requireGo:    true,
		},
		{
			pkg:          "kvmap",
			requireFuncs: []string{"RunImplScenario", "RunModelScenario"},
			requireCalls: []string{"RunImplScenario", "RunModelScenario"},
		},
	}

	forbiddenConsts := []string{
		opsem.BinOpOther,
		opsem.UnOpOther,
		opsem.AtomicOther,
		opsem.ExprOther,
	}

	for _, tc := range cases {
		t.Run(tc.pkg, func(t *testing.T) {
			pkgDir := filepath.Join(root, tc.pkg)
			out, err := runGo(t, pkgDir, goBin, nil, "verify", "-a", "-work", "-x", "-mode=check", ".")
			if err != nil {
				t.Fatalf("go verify -a -work -x -mode=check failed for %s: %v\n%s", tc.pkg, err, out)
			}
			for _, line := range strings.Split(string(out), "\n") {
				if workDir, ok := strings.CutPrefix(strings.TrimSpace(line), "WORK="); ok && workDir != "" {
					t.Cleanup(func() { _ = os.RemoveAll(workDir) })
					break
				}
			}
			cfgBytes := extractVerifyCfg(t, string(out))
			var vcfg Config
			if err := json.Unmarshal(cfgBytes, &vcfg); err != nil {
				t.Fatalf("unmarshal verify.cfg: %v\n%s", err, cfgBytes)
			}
			if vcfg.VIRPath == "" {
				t.Fatalf("empty VIRPath in verify.cfg: %s", cfgBytes)
			}

			tmpDir := t.TempDir()
			cfgPath := filepath.Join(tmpDir, "verify.cfg")
			infoPath := filepath.Join(tmpDir, "target-info.json")
			if err := os.WriteFile(cfgPath, cfgBytes, 0o600); err != nil {
				t.Fatalf("write cfg: %v", err)
			}
			if emitOut, err := exec.Command(verifyBin, "-emit-target-info="+infoPath, cfgPath).CombinedOutput(); err != nil {
				t.Fatalf("verify -emit-target-info failed: %v\n%s", err, emitOut)
			}

			certBytes, err := os.ReadFile(infoPath)
			if err != nil {
				t.Fatalf("read target-info: %v", err)
			}
			cert, err := kernel.DecodeCert(certBytes)
			if err != nil {
				t.Fatalf("DecodeCert target-info: %v", err)
			}

			var targetProg kernel.Term
			foundProg := false
			for _, d := range cert.Decls {
				if d.Name == "__target_program" {
					targetProg = d.Val
					foundProg = true
					break
				}
			}
			if !foundProg {
				t.Fatalf("target-info missing __target_program declaration")
			}

			// Load symbol table via the same lowering + elaboration pipeline for readable diagnostics.
			virPkg, err := verifyir.Read(vcfg.VIRPath)
			if err != nil {
				t.Fatalf("verifyir.Read(%s): %v", vcfg.VIRPath, err)
			}
			irProg, err := coreir.Lower(virPkg)
			if err != nil {
				t.Fatalf("coreir.Lower: %v", err)
			}
			embProg, specs, err := elab.ElaborateProgram(irProg, nil)
			if err != nil {
				t.Fatalf("elab.ElaborateProgram: %v", err)
			}
			idToSym := make(map[int]string, len(embProg.FuncIDs))
			for name, id := range embProg.FuncIDs {
				idToSym[id] = name
			}

			// 1. Forbidden "other" constants must never appear anywhere in __target_program.
			forbiddenHits := make(map[string]int)
			walkTerm(targetProg, func(tm kernel.Term) {
				if name, ok := constName(tm); ok && slices.Contains(forbiddenConsts, name) {
					forbiddenHits[name]++
				}
			})
			for name, cnt := range forbiddenHits {
				t.Errorf("forbidden constant %s appeared %d times in %s", name, cnt, tc.pkg)
			}

			// 2. Inspect CoreGo.Program.mk functions and all Stmt.call / Stmt.go targets.
			progHead, progArgs := unfoldApps(targetProg)
			if name, ok := constName(progHead); !ok || name != opsem.ProgramMk || len(progArgs) != 3 {
				t.Fatalf("unexpected __target_program head: %v (args=%d)", progHead, len(progArgs))
			}
			type funcInfo struct {
				params []int
				locals []int
				body   kernel.Term
			}
			funcTerms := decodeListTerms(progArgs[2])
			progFuncs := make(map[int]kernel.Term, len(funcTerms))
			progFuncInfos := make(map[int]funcInfo, len(funcTerms))
			for _, ft := range funcTerms {
				fh, fa := unfoldApps(ft)
				if name, ok := constName(fh); !ok || name != opsem.FuncMk || len(fa) != 5 {
					continue
				}
				if id, ok := decodeNatTerm(fa[0]); ok {
					var info funcInfo
					for _, pt := range decodeListTerms(fa[1]) {
						if pid, ok := decodeNatTerm(pt); ok {
							info.params = append(info.params, pid)
						}
					}
					for _, lt := range decodeListTerms(fa[2]) {
						if lid, ok := decodeNatTerm(lt); ok {
							info.locals = append(info.locals, lid)
						}
					}
					info.body = fa[4]
					progFuncs[id] = fa[4]
					progFuncInfos[id] = info
				}
			}

			calledIDs := make(map[int]int)
			goIDs := make(map[int]int)
			closureCallsPush := false
			closureCallsPop := false
			funcCalls := make(map[int][]int)
			assertCount := make(map[int]int)
			observeCount := make(map[int]int)
			exprInvalid := 0
			typeInvalid := 0

			for fid, info := range progFuncInfos {
				body := info.body
				bound := make(map[int]bool, len(info.params)+len(info.locals))
				for _, pid := range info.params {
					bound[pid] = true
				}
				for _, lid := range info.locals {
					bound[lid] = true
				}
				walkTerm(body, func(tm kernel.Term) {
					h, a := unfoldApps(tm)
					name, ok := constName(h)
					if !ok {
						return
					}
					switch name {
					case opsem.ExprInvalid:
						exprInvalid++
					case opsem.TypeInvalid:
						typeInvalid++
					case opsem.StmtAssert:
						if len(a) == 1 {
							assertCount[fid]++
						}
					case opsem.StmtObserve:
						if len(a) == 1 {
							observeCount[fid]++
						}
					case opsem.StmtDecl:
						if len(a) == 3 {
							if dst, ok := decodeNatTerm(a[0]); ok {
								bound[dst] = true
							}
						}
					case opsem.StmtRecvOk:
						if len(a) == 3 {
							if vdst, ok := decodeNatTerm(a[0]); ok {
								bound[vdst] = true
							}
							if odst, ok := decodeNatTerm(a[1]); ok {
								bound[odst] = true
							}
						}
					case opsem.StmtAllocStruct, opsem.StmtLen:
						if len(a) == 2 {
							if dst, ok := decodeNatTerm(a[0]); ok {
								bound[dst] = true
							}
						}
					case opsem.StmtMakeSlice:
						if len(a) == 3 {
							if dst, ok := decodeNatTerm(a[0]); ok {
								bound[dst] = true
							}
						}
					case opsem.StmtAtomicLoad:
						if len(a) == 2 {
							if dst, ok := decodeNatTerm(a[0]); ok {
								bound[dst] = true
							}
						}
					case opsem.StmtAtomicAdd, opsem.StmtAtomicLoadPtr:
						if len(a) == 3 {
							if dst, ok := decodeNatTerm(a[0]); ok {
								bound[dst] = true
							}
						}
					case opsem.StmtAtomicAddPtr, opsem.StmtAtomicCAS:
						if len(a) == 4 {
							if dst, ok := decodeNatTerm(a[0]); ok {
								bound[dst] = true
							}
						}
					case opsem.StmtAssign:
						if len(a) == 2 {
							lh, la := unfoldApps(a[0])
							if lname, ok := constName(lh); ok && lname == opsem.ExprIdent && len(la) == 2 {
								if dst, ok := decodeNatTerm(la[0]); ok {
									bound[dst] = true
								}
							}
						}
					case opsem.StmtSelect:
						if len(a) == 1 {
							for _, arm := range decodeListTerms(a[0]) {
								ah, aa := unfoldApps(arm)
								if aname, ok := constName(ah); ok && aname == "Prod.mk" && len(aa) == 4 {
									ch, ca := unfoldApps(aa[2])
									if cname, ok := constName(ch); ok && cname == opsem.CommRecv && len(ca) == 2 {
										if dst, ok := decodeNatTerm(ca[1]); ok {
											bound[dst] = true
										}
									}
								}
							}
						}
					case opsem.StmtCall:
						if len(a) == 3 {
							for _, dt := range decodeListTerms(a[0]) {
								if dst, ok := decodeNatTerm(dt); ok {
									bound[dst] = true
								}
							}
							target, ok := decodeNatTerm(a[1])
							if !ok || target == 0 {
								t.Errorf("Stmt.call with zero/invalid funcId in %s (sym=%q)", tc.pkg, idToSym[fid])
								return
							}
							calledIDs[target]++
							funcCalls[fid] = append(funcCalls[fid], target)
							if _, exists := progFuncs[target]; !exists {
								t.Errorf("Stmt.call targets missing funcId %d (%q) from %q", target, idToSym[target], idToSym[fid])
							}
							symName := idToSym[fid]
							targetName := idToSym[target]
							if strings.Contains(symName, ".func") {
								if strings.HasSuffix(targetName, ".Push") {
									closureCallsPush = true
								}
								if strings.HasSuffix(targetName, ".Pop") {
									closureCallsPop = true
								}
							}
						}
					case opsem.StmtGo:
						if len(a) == 2 {
							target, ok := decodeNatTerm(a[0])
							if !ok || target == 0 {
								t.Errorf("Stmt.go with zero/invalid funcId in %s (sym=%q)", tc.pkg, idToSym[fid])
								return
							}
							goIDs[target]++
							funcCalls[fid] = append(funcCalls[fid], target)
							if _, exists := progFuncs[target]; !exists {
								t.Errorf("Stmt.go targets missing funcId %d (%q) from %q", target, idToSym[target], idToSym[fid])
							}
						}
					}
				})
				// Verify every Expr.ident referenced in this function body is bound.
				dangling := make(map[int]bool)
				walkTerm(body, func(tm kernel.Term) {
					h, a := unfoldApps(tm)
					if name, ok := constName(h); ok && name == opsem.ExprIdent && len(a) == 2 {
						if id, ok := decodeNatTerm(a[0]); ok && !bound[id] {
							dangling[id] = true
						}
					}
				})
				for id := range dangling {
					t.Errorf("dangling unbound local Expr.ident(%d) in %s func id=%d (%s); bound=%v",
						id, tc.pkg, fid, idToSym[fid], bound)
				}
			}

			if exprInvalid > 0 {
				t.Errorf("found %d CoreGo.Expr.invalid terms in %s", exprInvalid, tc.pkg)
			}
			if typeInvalid > 0 {
				t.Logf("note: %d CoreGo.Type.invalid terms in %s", typeInvalid, tc.pkg)
			}

			matchSym := func(short string) (int, string, bool) {
				for id := range progFuncs {
					sym := idToSym[id]
					if strings.HasSuffix(sym, "."+short) || sym == short {
						return id, sym, true
					}
				}
				return 0, "", false
			}

			for _, req := range tc.requireFuncs {
				id, sym, ok := matchSym(req)
				if !ok {
					t.Errorf("missing required function %q in CoreGo.Program for %s", req, tc.pkg)
					continue
				}
				t.Logf("func %s -> id=%d (%s)", req, id, sym)
			}

			for _, req := range tc.requireCalls {
				id, sym, ok := matchSym(req)
				if !ok {
					t.Errorf("cannot check call to missing function %q in %s", req, tc.pkg)
					continue
				}
				total := calledIDs[id] + goIDs[id]
				if total == 0 {
					t.Errorf("required function %q (id=%d, %s) is never called or launched in %s", req, id, sym, tc.pkg)
				} else {
					t.Logf("calls to %s (id=%d): call=%d go=%d", req, id, calledIDs[id], goIDs[id])
				}
			}

			if tc.requireGo && len(goIDs) == 0 {
				t.Errorf("expected at least one non-zero Stmt.go in %s", tc.pkg)
			}
			if tc.checkClosures && (!closureCallsPush || !closureCallsPop) {
				t.Errorf("expected ringbuf closures to call BOTH Push (%v) and Pop (%v)", closureCallsPush, closureCallsPop)
			}

			if len(specs) == 0 {
				t.Errorf("expected non-empty specs for %s", tc.pkg)
			}
			for _, s := range specs {
				t.Logf("entry %d (%s): assert=%d observe=%d", s.EntryFuncID, idToSym[s.EntryFuncID], assertCount[s.EntryFuncID], observeCount[s.EntryFuncID])
				if s.ModelEntryFuncID > 0 {
					t.Logf("model entry %d (%s): assert=%d observe=%d", s.ModelEntryFuncID, idToSym[s.ModelEntryFuncID], assertCount[s.ModelEntryFuncID], observeCount[s.ModelEntryFuncID])
				}
			}

			// Verify entry funcs for kvmap actually call RunImplScenario / RunModelScenario.
			if tc.pkg == "kvmap" {
				for _, s := range specs {
					implID, _, _ := matchSym("RunImplScenario")
					modelID, _, _ := matchSym("RunModelScenario")
					if !slices.Contains(funcCalls[s.EntryFuncID], implID) {
						t.Errorf("kvmap entry func %d (%s) does not call RunImplScenario (%d); calls=%v",
							s.EntryFuncID, idToSym[s.EntryFuncID], implID, funcCalls[s.EntryFuncID])
					}
					if !slices.Contains(funcCalls[s.ModelEntryFuncID], modelID) {
						t.Errorf("kvmap model entry func %d (%s) does not call RunModelScenario (%d); calls=%v",
							s.ModelEntryFuncID, idToSym[s.ModelEntryFuncID], modelID, funcCalls[s.ModelEntryFuncID])
					}
				}
			}
		})
	}
}

func copyAcceptancePkg(t *testing.T, root, pkg string) string {
	t.Helper()
	tmpMod := t.TempDir()
	dstPkg := filepath.Join(tmpMod, pkg)
	copyDir(t, filepath.Join(root, pkg), dstPkg)

	// Rewrite relative replace directive in go.mod to the absolute misc/go-verify path.
	modBytes, err := os.ReadFile(filepath.Join(root, "go.mod"))
	if err != nil {
		t.Fatalf("read acceptance go.mod: %v", err)
	}
	absMisc := miscGoVerifyDir(t)
	var lines []string
	rewrote := false
	for _, line := range strings.Split(string(modBytes), "\n") {
		if strings.HasPrefix(strings.TrimSpace(line), "replace github.com/mtaufen/go-verify =>") {
			lines = append(lines, "replace github.com/mtaufen/go-verify => "+absMisc)
			rewrote = true
			continue
		}
		lines = append(lines, line)
	}
	if !rewrote {
		t.Fatalf("did not find replace directive for github.com/mtaufen/go-verify in %s/go.mod", root)
	}
	if err := os.WriteFile(filepath.Join(tmpMod, "go.mod"), []byte(strings.Join(lines, "\n")), 0o644); err != nil {
		t.Fatalf("write temp go.mod: %v", err)
	}

	if sumBytes, err := os.ReadFile(filepath.Join(root, "go.sum")); err == nil {
		if err := os.WriteFile(filepath.Join(tmpMod, "go.sum"), sumBytes, 0o644); err != nil {
			t.Fatalf("write temp go.sum: %v", err)
		}
	} else if !os.IsNotExist(err) {
		t.Fatalf("read acceptance go.sum: %v", err)
	}

	return dstPkg
}

func truncateForLog(s string, max int) string {
	if len(s) <= max {
		return s
	}
	half := max / 2
	return s[:half] + " ... [truncated] ... " + s[len(s)-half:]
}

func assertProofRejected(t *testing.T, mode string, raw []byte) {
	t.Helper()
	outStr := string(raw)
	for _, bad := range []string{
		"syntax error",
		"expected declaration",
		"expected '",
		"parse ",
		"undefined:",
		"cannot use ",
		"missing return",
		"declared and not used",
		"go.mod file not found",
		"no required module provides package",
		"cannot find package",
	} {
		if strings.Contains(strings.ToLower(outStr), strings.ToLower(bad)) {
			t.Fatalf("%s failed with Go/module error (%q) instead of proof rejection:\n%s", mode, bad, truncateForLog(outStr, 1000))
		}
	}

	// Check if cmd/verify emitted structured JSON result.
	for _, line := range strings.Split(strings.TrimSpace(outStr), "\n") {
		line = strings.TrimSpace(line)
		if strings.HasPrefix(line, "{") && strings.HasSuffix(line, "}") {
			var res result
			if err := json.Unmarshal([]byte(line), &res); err == nil && res.PkgPath != "" {
				if res.Status != "failed" || len(res.Diagnostics) == 0 {
					t.Fatalf("%s JSON result did not indicate failed diagnostic: %+v\nraw:\n%s", mode, res, truncateForLog(outStr, 1000))
				}
				d := res.Diagnostics[0]
				t.Logf("%s rejected: kind=%q msg=%q (len=%d)", mode, d.Kind, truncateForLog(d.Message, 320), len(d.Message))
				msgLower := strings.ToLower(d.Message)
				if !strings.Contains(msgLower, "proof") &&
					!strings.Contains(msgLower, "theorem") &&
					!strings.Contains(msgLower, "cert") &&
					!strings.Contains(msgLower, "kernel") &&
					!strings.Contains(msgLower, "type") &&
					!strings.Contains(msgLower, "mismatch") &&
					!strings.Contains(msgLower, "expect") &&
					!strings.Contains(msgLower, "proposition") &&
					!strings.Contains(msgLower, "obligation") &&
					!strings.Contains(msgLower, "verify") {
					t.Fatalf("%s diagnostic does not look like proof/kernel/cert rejection: kind=%q msg=%q", mode, d.Kind, truncateForLog(d.Message, 500))
				}
				return
			}
		}
	}

	// If no JSON line was emitted (e.g., -gen-certs driver rejected before verification),
	// confirm output reflects proof/cert/kernel failure rather than a toolchain error.
	t.Logf("%s rejected (non-JSON, len=%d): %s", mode, len(outStr), truncateForLog(strings.TrimSpace(outStr), 400))
	lower := strings.ToLower(outStr)
	if !strings.Contains(lower, "gen-certs") &&
		!strings.Contains(lower, "proof") &&
		!strings.Contains(lower, "theorem") &&
		!strings.Contains(lower, "cert") &&
		!strings.Contains(lower, "kernel") &&
		!strings.Contains(lower, "mismatch") &&
		!strings.Contains(lower, "fail") {
		t.Fatalf("%s failure does not look like proof/kernel/cert rejection:\n%s", mode, truncateForLog(outStr, 1000))
	}
}

func TestAcceptanceBugInjectionRejected(t *testing.T) {
	goBin := repoGoBin(t)
	root := acceptanceRoot(t)

	cases := []struct {
		name string
		pkg  string
		file string
		old  string
		new  string
	}{
		{
			name: "ringbuf_missing_lock",
			pkg:  "ringbuf",
			file: "ringbuf.go",
			old: `func (r *RingBuf) Push(v int) bool {
	r.mu.Lock()
	if r.count == len(r.buf) {
		r.mu.Unlock()
		return false
	}
	r.buf[r.tail] = v
	r.tail = (r.tail + 1) % len(r.buf)
	r.count++
	r.mu.Unlock()
	return true
}`,
			new: `func (r *RingBuf) Push(v int) bool {
	if r.count == len(r.buf) {
		return false
	}
	r.buf[r.tail] = v
	r.tail = (r.tail + 1) % len(r.buf)
	r.count++
	return true
}`,
		},
		{
			name: "tenant_secret_leak",
			pkg:  "tenant",
			file: "tenant.go",
			old: `	if rec.TenantID != req.CallerTenant {
		return Response{Allowed: false, PublicLen: 0, Value: 0}
	}`,
			new: `	if rec.TenantID != req.CallerTenant {
		return Response{Allowed: false, PublicLen: 0, Value: rec.Secret}
	}`,
		},
		{
			name: "pipeline_missing_close",
			pkg:  "pipeline",
			file: "pipeline.go",
			old: "\t\tclose(ch)\n",
			new: "",
		},
		{
			name: "kvmap_wrong_value",
			pkg:  "kvmap",
			file: "kvmap.go",
			old: `	m.entries[slot] = Entry{Key: k, Val: v, Used: true}
	m.mu.Unlock()`,
			new: `	m.entries[slot] = Entry{Key: k, Val: v + 1, Used: true}
	m.mu.Unlock()`,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			tmpPkg := copyAcceptancePkg(t, root, tc.pkg)

			targetPath := filepath.Join(tmpPkg, tc.file)
			data, err := os.ReadFile(targetPath)
			if err != nil {
				t.Fatalf("read %s: %v", targetPath, err)
			}
			src := string(data)
			if cnt := strings.Count(src, tc.old); cnt != 1 {
				t.Fatalf("expected exactly 1 occurrence of mutation target in %s, found %d", tc.file, cnt)
			}
			mutated := strings.Replace(src, tc.old, tc.new, 1)
			if mutated == src {
				t.Fatalf("mutation did not change %s", tc.file)
			}
			if err := os.WriteFile(targetPath, []byte(mutated), 0o644); err != nil {
				t.Fatalf("write mutated %s: %v", targetPath, err)
			}

			// Sanity check: the mutated production package must still be valid Go.
			if buildOut, err := runGo(t, tmpPkg, goBin, nil, "build", "."); err != nil {
				t.Fatalf("mutated %s failed to compile as standard Go (not a valid bug injection): %v\n%s", tc.pkg, err, buildOut)
			}

			// 1. CI mode (stale .vcert, no -gen-certs) must reject the mutated code.
			t0 := time.Now()
			outCI, errCI := runGo(t, tmpPkg, goBin, nil, "verify", "-mode=prove", "-assume-lock=verify.assumptions.lock", "-json", ".")
			durCI := time.Since(t0)
			if errCI == nil {
				t.Fatalf("CI mode unexpectedly PASSED on injected bug %s (%v):\n%s", tc.name, durCI, outCI)
			}
			t.Logf("CI mode failed as expected in %s", durCI.Round(time.Millisecond))
			assertProofRejected(t, "CI mode", outCI)

			// 2. -gen-certs mode must also reject the mutated code.
			t1 := time.Now()
			outGen, errGen := runGo(t, tmpPkg, goBin, nil, "verify", "-mode=prove", "-gen-certs", "-json", ".")
			durGen := time.Since(t1)
			if errGen == nil {
				t.Fatalf("-gen-certs mode unexpectedly PASSED on injected bug %s (%v):\n%s", tc.name, durGen, outGen)
			}
			t.Logf("-gen-certs mode failed as expected in %s", durGen.Round(time.Millisecond))
			assertProofRejected(t, "-gen-certs mode", outGen)
		})
	}
}

