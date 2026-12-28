// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package verify

import (
	"context"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"cmd/go/internal/cache"
	"cmd/go/internal/cfg"
	"cmd/go/internal/load"
	"cmd/go/internal/work"
	"cmd/internal/verifycheck"
)

type verifyFunc struct {
	pkgName    string
	funcName   string
	verifyPath string
}

// findVerifyFuncs scans *_verify.go files in p.Dir for exported functions of
// the form func VerifyXxx(*verify.V) matching runRe (when non-nil).
func findVerifyFuncs(p *load.Package, runRe *regexp.Regexp) ([]verifyFunc, error) {
	if p == nil || p.Dir == "" {
		return nil, nil
	}
	files, err := filepath.Glob(filepath.Join(p.Dir, "*_verify.go"))
	if err != nil {
		return nil, err
	}
	slices.Sort(files)
	fset := token.NewFileSet()
	var funcs []verifyFunc
	for _, file := range files {
		af, err := parser.ParseFile(fset, file, nil, 0)
		if err != nil {
			return nil, fmt.Errorf("parse %s: %w", file, err)
		}
		verifyAlias := ""
		verifyPath := ""
		for _, imp := range af.Imports {
			unquoted := strings.Trim(imp.Path.Value, `"`)
			if unquoted == "github.com/mtaufen/go-verify" || strings.HasSuffix(unquoted, "/go-verify") {
				verifyPath = unquoted
				if imp.Name != nil && imp.Name.Name != "" {
					verifyAlias = imp.Name.Name
				} else {
					verifyAlias = "verify"
				}
				break
			}
		}
		if verifyAlias == "" {
			continue
		}
		for _, decl := range af.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok || fn.Recv != nil || !strings.HasPrefix(fn.Name.Name, "Verify") {
				continue
			}
			if fn.Type.Params == nil || len(fn.Type.Params.List) != 1 || len(fn.Type.Params.List[0].Names) > 1 {
				continue
			}
			if fn.Type.Results != nil && len(fn.Type.Results.List) > 0 {
				continue
			}
			star, ok := fn.Type.Params.List[0].Type.(*ast.StarExpr)
			if !ok {
				continue
			}
			sel, ok := star.X.(*ast.SelectorExpr)
			if !ok {
				continue
			}
			id, ok := sel.X.(*ast.Ident)
			if !ok || id.Name != verifyAlias || sel.Sel.Name != "V" {
				continue
			}
			if runRe != nil && !runRe.MatchString(fn.Name.Name) {
				continue
			}
			funcs = append(funcs, verifyFunc{
				pkgName:    af.Name.Name,
				funcName:   fn.Name.Name,
				verifyPath: verifyPath,
			})
		}
	}
	return funcs, nil
}

type overlaySpec struct {
	Replace map[string]string `json:"Replace"`
}

func loadOverlayMap(jsonPath string) (map[string]string, error) {
	raw, err := os.ReadFile(jsonPath)
	if err != nil {
		return nil, err
	}
	var spec overlaySpec
	if err := json.Unmarshal(raw, &spec); err != nil {
		return nil, err
	}
	if spec.Replace == nil {
		spec.Replace = make(map[string]string)
	}
	return spec.Replace, nil
}

func excludeProofAndTestFiles(replace map[string]string, p *load.Package) {
	seen := make(map[*load.Package]bool)
	var walk func(cur *load.Package, excludeTests bool)
	walk = func(cur *load.Package, excludeTests bool) {
		if cur == nil || seen[cur] || cur.Dir == "" || cur.Standard {
			return
		}
		seen[cur] = true
		if proofs, err := filepath.Glob(filepath.Join(cur.Dir, "*_proof.go")); err == nil {
			for _, f := range proofs {
				replace[filepath.Clean(f)] = ""
			}
		}
		if excludeTests {
			if tests, err := filepath.Glob(filepath.Join(cur.Dir, "*_test.go")); err == nil {
				for _, f := range tests {
					replace[filepath.Clean(f)] = ""
				}
			}
		}
		for _, dep := range cur.Internal.Imports {
			walk(dep, false)
		}
	}
	walk(p, true)
}

func sanitizeFileComponent(s string) string {
	var b strings.Builder
	for _, r := range s {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '_' || r == '-' {
			b.WriteRune(r)
		} else {
			b.WriteByte('_')
		}
	}
	if b.Len() == 0 {
		return "pkg"
	}
	return b.String()
}

func locateGoBin() (string, error) {
	goBin := filepath.Join(cfg.GOROOTbin, "go")
	if _, err := os.Stat(goBin); err == nil {
		return goBin, nil
	}
	exe, err := os.Executable()
	if err != nil {
		return "", fmt.Errorf("locate go binary: %w", err)
	}
	return exe, nil
}

// runCheck builds and runs the Rung 1 instrumented checker for package p using
// the content-addressed verifycheck overlay and -gcflags=all=-verifycheck,
// writing the resulting CheckReport JSON to reportDir.
//
// The generated check driver is injected purely through the -overlay map so
// zero temporary files are ever written to p.Dir (even if the process is
// interrupted or fails during build/run).
func runCheck(ctx context.Context, p *load.Package, opts work.VerifyOptions, reportDir string) (string, error) {
	schedules := opts.CheckSchedules
	if schedules <= 0 {
		schedules = 64
	}
	seed := opts.CheckSeed
	if seed == 0 {
		seed = 1
	}

	var runRe *regexp.Regexp
	if opts.RunPattern != "" {
		var err error
		runRe, err = regexp.Compile(opts.RunPattern)
		if err != nil {
			return "", fmt.Errorf("invalid -run regexp %q: %w", opts.RunPattern, err)
		}
	}

	var replaySched *verifycheck.Schedule
	if opts.Replay != "" {
		var err error
		replaySched, err = verifycheck.LoadReplaySchedule(opts.Replay)
		if err != nil {
			return "", err
		}
	}

	reportPath := filepath.Join(reportDir, sanitizeFileComponent(p.ImportPath)+".check.json")
	report := &verifycheck.CheckReport{
		PkgPath:   p.ImportPath,
		Seed:      seed,
		Schedules: schedules,
		Replay:    opts.Replay,
		Isolate:   opts.CheckIsolate,
	}

	funcs, err := findVerifyFuncs(p, runRe)
	if err != nil {
		return "", err
	}
	if len(funcs) == 0 {
		if err := verifycheck.WriteReport(reportPath, report); err != nil {
			return "", err
		}
		return reportPath, nil
	}

	cacheRoot, _, dirErr := cache.DefaultDir()
	if dirErr != nil || cacheRoot == "" || cacheRoot == "off" {
		cacheRoot = os.TempDir()
	}
	ov, err := verifycheck.EnsureOverlay(cfg.GOROOT, cacheRoot)
	if err != nil {
		return "", fmt.Errorf("ensure verifycheck overlay: %w", err)
	}
	baseReplace, err := loadOverlayMap(ov.JSONPath)
	if err != nil {
		return "", fmt.Errorf("load verifycheck overlay: %w", err)
	}

	tmpDir, err := os.MkdirTemp("", "go-verify-check-*")
	if err != nil {
		return "", fmt.Errorf("create temp dir: %w", err)
	}
	defer os.RemoveAll(tmpDir)

	var replayFilePath string
	if replaySched != nil {
		replayBytes, err := json.Marshal(replaySched)
		if err != nil {
			return "", fmt.Errorf("marshal replay schedule: %w", err)
		}
		replayFilePath = filepath.Join(tmpDir, "replay_schedule.json")
		if err := os.WriteFile(replayFilePath, replayBytes, 0o600); err != nil {
			return "", fmt.Errorf("write replay schedule: %w", err)
		}
	}

	goBin, err := locateGoBin()
	if err != nil {
		return "", err
	}

	byPkg := make(map[string][]verifyFunc)
	for _, fn := range funcs {
		byPkg[fn.pkgName] = append(byPkg[fn.pkgName], fn)
	}
	pkgNames := slices.Sorted(maps.Keys(byPkg))

	for idx, pkgName := range pkgNames {
		group := byPkg[pkgName]
		checkrtPath := group[0].verifyPath + "/checkrt"
		driverSrc := generateCheckDriverSource(pkgName, p.ImportPath, group[0].verifyPath, checkrtPath, group)
		driverSrcPath := filepath.Join(tmpDir, fmt.Sprintf("driver_%d.go", idx))
		if err := os.WriteFile(driverSrcPath, []byte(driverSrc), 0o600); err != nil {
			return "", fmt.Errorf("write check driver source: %w", err)
		}

		mergedReplace := maps.Clone(baseReplace)
		excludeProofAndTestFiles(mergedReplace, p)
		virtualDriverPath := filepath.Clean(filepath.Join(p.Dir, fmt.Sprintf("zz_verify_check_%d_test.go", idx)))
		mergedReplace[virtualDriverPath] = driverSrcPath

		mergedOverlayPath := filepath.Join(tmpDir, fmt.Sprintf("overlay_%d.json", idx))
		overlayBytes, err := json.Marshal(overlaySpec{Replace: mergedReplace})
		if err != nil {
			return "", fmt.Errorf("marshal merged overlay: %w", err)
		}
		if err := os.WriteFile(mergedOverlayPath, overlayBytes, 0o600); err != nil {
			return "", fmt.Errorf("write merged overlay: %w", err)
		}

		binPath := filepath.Join(tmpDir, fmt.Sprintf("verify_check_%d.bin", idx))
		buildArgs := []string{
			"test", "-c",
			"-o", binPath,
			"-tags=verifycheck,verify",
			"-overlay=" + mergedOverlayPath,
			"-gcflags=all=-verifycheck",
			".",
		}
		buildCmd := exec.CommandContext(ctx, goBin, buildArgs...)
		buildCmd.Dir = p.Dir
		buildCmd.Env = append(os.Environ(), "GOROOT="+cfg.GOROOT)
		if out, err := buildCmd.CombinedOutput(); err != nil {
			return "", fmt.Errorf("build instrumented checker for %s: %w\n%s", p.ImportPath, err, out)
		}

		if opts.CheckIsolate && replayFilePath == "" {
			props, audits, err := runIsolatedSchedules(ctx, binPath, p.Dir, tmpDir, group, schedules, seed)
			if err != nil {
				return "", err
			}
			report.Properties = append(report.Properties, props...)
			report.Audits = append(report.Audits, audits...)
			continue
		}

		partPath := filepath.Join(tmpDir, fmt.Sprintf("report_%d.json", idx))
		runCmd := exec.CommandContext(ctx, binPath, "-test.run=^TestVerifyCheckDriver$")
		runCmd.Dir = p.Dir
		env := append(os.Environ(),
			"VERIFY_CHECK_REPORT_OUT="+partPath,
			"VERIFY_CHECK_SCHEDULES="+strconv.Itoa(schedules),
			"VERIFY_CHECK_SEED="+strconv.FormatUint(seed, 10),
		)
		if replayFilePath != "" {
			env = append(env, "VERIFY_CHECK_REPLAY="+replayFilePath)
		}
		runCmd.Env = env
		out, runErr := runCmd.CombinedOutput()
		part, readErr := verifycheck.ReadReport(partPath)
		if readErr != nil {
			if runErr != nil {
				return "", fmt.Errorf("run instrumented checker for %s: %w\n%s", p.ImportPath, runErr, out)
			}
			return "", fmt.Errorf("read check driver report for %s: %w\n%s", p.ImportPath, readErr, out)
		}
		report.Properties = append(report.Properties, part.Properties...)
		report.Audits = append(report.Audits, part.Audits...)
	}

	if err := verifycheck.WriteReport(reportPath, report); err != nil {
		return "", err
	}
	return reportPath, nil
}

func runIsolatedSchedules(ctx context.Context, binPath, dir, tmpDir string, group []verifyFunc, schedules int, baseSeed uint64) ([]verifycheck.PropertyResult, []verifycheck.AuditResult, error) {
	var allProps []verifycheck.PropertyResult
	var allAudits []verifycheck.AuditResult
	for fnIdx, fn := range group {
		var agg []verifycheck.PropertyResult
		var aggAudits []verifycheck.AuditResult
		for i := 0; i < schedules; i++ {
			iterSeed := baseSeed + uint64(i)
			partPath := filepath.Join(tmpDir, fmt.Sprintf("iso_%d_%d.json", fnIdx, i))
			runCmd := exec.CommandContext(ctx, binPath, "-test.run=^TestVerifyCheckDriver$")
			runCmd.Dir = dir
			runCmd.Env = append(os.Environ(),
				"VERIFY_CHECK_REPORT_OUT="+partPath,
				"VERIFY_CHECK_SCHEDULES=1",
				"VERIFY_CHECK_SEED="+strconv.FormatUint(iterSeed, 10),
				"VERIFY_CHECK_FUNC="+fn.funcName,
			)
			out, runErr := runCmd.CombinedOutput()
			part, readErr := verifycheck.ReadReport(partPath)
			if readErr != nil {
				if runErr != nil {
					return nil, nil, fmt.Errorf("isolated check %s schedule %d: %w\n%s", fn.funcName, i, runErr, out)
				}
				return nil, nil, fmt.Errorf("read isolated check report %s schedule %d: %w\n%s", fn.funcName, i, readErr, out)
			}
			if i == 0 {
				agg = slices.Clone(part.Properties)
				aggAudits = slices.Clone(part.Audits)
			} else {
				for j := range part.Properties {
					if j >= len(agg) {
						agg = append(agg, part.Properties[j])
						continue
					}
					agg[j].Schedules += part.Properties[j].Schedules
					if part.Properties[j].DirtyGlobals {
						agg[j].DirtyGlobals = true
					}
					if part.Properties[j].Status == "failed" {
						agg[j].Status = "failed"
						agg[j].Counterexample = part.Properties[j].Counterexample
						agg[j].Note = part.Properties[j].Note
					}
				}
				for j := range part.Audits {
					if j >= len(aggAudits) {
						aggAudits = append(aggAudits, part.Audits[j])
						continue
					}
					if part.Audits[j].Status == "failed" && aggAudits[j].Status != "failed" {
						aggAudits[j] = part.Audits[j]
					}
				}
			}
			failed := false
			for _, pr := range agg {
				if pr.Status == "failed" {
					failed = true
					break
				}
			}
			if !failed {
				for _, ar := range aggAudits {
					if ar.Status == "failed" {
						failed = true
						break
					}
				}
			}
			if failed {
				break
			}
		}
		allProps = append(allProps, agg...)
		allAudits = append(allAudits, aggAudits...)
	}
	return allProps, allAudits, nil
}

func generateCheckDriverSource(pkgName, pkgPath, verifyPath, checkrtPath string, funcs []verifyFunc) string {
	var b strings.Builder
	fmt.Fprintf(&b, "//go:build verify && verifycheck\n\n")
	fmt.Fprintf(&b, "package %s\n\n", pkgName)
	fmt.Fprintf(&b, "import (\n")
	fmt.Fprintf(&b, "\t\"encoding/json\"\n")
	fmt.Fprintf(&b, "\t\"os\"\n")
	fmt.Fprintf(&b, "\t\"strconv\"\n")
	fmt.Fprintf(&b, "\t\"testing\"\n")
	fmt.Fprintf(&b, "\t_verify %q\n", verifyPath)
	fmt.Fprintf(&b, "\t_checkrt %q\n", checkrtPath)
	fmt.Fprintf(&b, ")\n\n")
	fmt.Fprintf(&b, "type _verifyCheckReport struct {\n")
	fmt.Fprintf(&b, "\tPkgPath    string                    `json:\"pkg_path\"`\n")
	fmt.Fprintf(&b, "\tSeed       uint64                    `json:\"seed\"`\n")
	fmt.Fprintf(&b, "\tSchedules  int                       `json:\"schedules\"`\n")
	fmt.Fprintf(&b, "\tProperties []_checkrt.PropertyResult `json:\"properties,omitempty\"`\n")
	fmt.Fprintf(&b, "\tAudits     []_checkrt.AuditResult    `json:\"audits,omitempty\"`\n")
	fmt.Fprintf(&b, "}\n\n")
	fmt.Fprintf(&b, "func TestVerifyCheckDriver(t *testing.T) {\n")
	fmt.Fprintf(&b, "\toutPath := os.Getenv(\"VERIFY_CHECK_REPORT_OUT\")\n")
	fmt.Fprintf(&b, "\tif outPath == \"\" {\n")
	fmt.Fprintf(&b, "\t\tt.Fatal(\"VERIFY_CHECK_REPORT_OUT not set\")\n")
	fmt.Fprintf(&b, "\t}\n")
	fmt.Fprintf(&b, "\tmaxSched := 64\n")
	fmt.Fprintf(&b, "\tif s := os.Getenv(\"VERIFY_CHECK_SCHEDULES\"); s != \"\" {\n")
	fmt.Fprintf(&b, "\t\tif n, err := strconv.Atoi(s); err == nil && n > 0 {\n")
	fmt.Fprintf(&b, "\t\t\tmaxSched = n\n")
	fmt.Fprintf(&b, "\t\t}\n")
	fmt.Fprintf(&b, "\t}\n")
	fmt.Fprintf(&b, "\tvar seed uint64 = 1\n")
	fmt.Fprintf(&b, "\tif s := os.Getenv(\"VERIFY_CHECK_SEED\"); s != \"\" {\n")
	fmt.Fprintf(&b, "\t\tif n, err := strconv.ParseUint(s, 10, 64); err == nil && n > 0 {\n")
	fmt.Fprintf(&b, "\t\t\tseed = n\n")
	fmt.Fprintf(&b, "\t\t}\n")
	fmt.Fprintf(&b, "\t}\n")
	fmt.Fprintf(&b, "\tvar replay *_checkrt.Schedule\n")
	fmt.Fprintf(&b, "\tif rp := os.Getenv(\"VERIFY_CHECK_REPLAY\"); rp != \"\" {\n")
	fmt.Fprintf(&b, "\t\traw, err := os.ReadFile(rp)\n")
	fmt.Fprintf(&b, "\t\tif err != nil {\n")
	fmt.Fprintf(&b, "\t\t\tt.Fatalf(\"read replay schedule: %%v\", err)\n")
	fmt.Fprintf(&b, "\t\t}\n")
	fmt.Fprintf(&b, "\t\tsched, err := _checkrt.DecodeScheduleJSON(raw)\n")
	fmt.Fprintf(&b, "\t\tif err != nil {\n")
	fmt.Fprintf(&b, "\t\t\tt.Fatalf(\"decode replay schedule: %%v\", err)\n")
	fmt.Fprintf(&b, "\t\t}\n")
	fmt.Fprintf(&b, "\t\treplay = &sched\n")
	fmt.Fprintf(&b, "\t}\n")
	fmt.Fprintf(&b, "\tonlyFunc := os.Getenv(\"VERIFY_CHECK_FUNC\")\n")
	fmt.Fprintf(&b, "\tcfg := _checkrt.ExploreConfig{\n")
	fmt.Fprintf(&b, "\t\tMaxSchedules: maxSched,\n")
	fmt.Fprintf(&b, "\t\tSeed:         seed,\n")
	fmt.Fprintf(&b, "\t\tPCTDepth:     2,\n")
	fmt.Fprintf(&b, "\t\tMaxSteps:     10000,\n")
	fmt.Fprintf(&b, "\t\tEnableDPOR:   true,\n")
	fmt.Fprintf(&b, "\t\tReplay:       replay,\n")
	fmt.Fprintf(&b, "\t}\n")
	fmt.Fprintf(&b, "\tfuncs := []struct {\n")
	fmt.Fprintf(&b, "\t\tname string\n")
	fmt.Fprintf(&b, "\t\tfn   func(*_verify.V)\n")
	fmt.Fprintf(&b, "\t}{\n")
	for _, fn := range funcs {
		fmt.Fprintf(&b, "\t\t{name: %q, fn: %s},\n", fn.funcName, fn.funcName)
	}
	fmt.Fprintf(&b, "\t}\n")
	fmt.Fprintf(&b, "\trep := _verifyCheckReport{\n")
	fmt.Fprintf(&b, "\t\tPkgPath:   %q,\n", pkgPath)
	fmt.Fprintf(&b, "\t\tSeed:      seed,\n")
	fmt.Fprintf(&b, "\t\tSchedules: maxSched,\n")
	fmt.Fprintf(&b, "\t}\n")
	fmt.Fprintf(&b, "\tfor _, entry := range funcs {\n")
	fmt.Fprintf(&b, "\t\tif onlyFunc != \"\" && entry.name != onlyFunc {\n")
	fmt.Fprintf(&b, "\t\t\tcontinue\n")
	fmt.Fprintf(&b, "\t\t}\n")
	fmt.Fprintf(&b, "\t\trunner := _checkrt.NewRunner(cfg)\n")
	fmt.Fprintf(&b, "\t\tres := runner.RunVerifyFunc(entry.name, entry.fn)\n")
	fmt.Fprintf(&b, "\t\trep.Properties = append(rep.Properties, res...)\n")
	fmt.Fprintf(&b, "\t\trep.Audits = append(rep.Audits, runner.AuditResults()...)\n")
	fmt.Fprintf(&b, "\t}\n")
	fmt.Fprintf(&b, "\tdata, err := json.MarshalIndent(rep, \"\", \"  \")\n")
	fmt.Fprintf(&b, "\tif err != nil {\n")
	fmt.Fprintf(&b, "\t\tt.Fatalf(\"marshal report: %%v\", err)\n")
	fmt.Fprintf(&b, "\t}\n")
	fmt.Fprintf(&b, "\tif err := os.WriteFile(outPath, data, 0o600); err != nil {\n")
	fmt.Fprintf(&b, "\t\tt.Fatalf(\"write report: %%v\", err)\n")
	fmt.Fprintf(&b, "\t}\n")
	fmt.Fprintf(&b, "}\n")
	return b.String()
}
