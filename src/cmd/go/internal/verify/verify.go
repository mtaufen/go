// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package verify implements the “go verify” command.
package verify

import (
	"context"
	"encoding/json"
	"errors"
	"flag"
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
	"strings"

	"cmd/go/internal/base"
	"cmd/go/internal/cfg"
	"cmd/go/internal/load"
	"cmd/go/internal/modload"
	"cmd/go/internal/trace"
	"cmd/go/internal/work"
)

var CmdVerify = &base.Command{
	UsageLine: "go verify [build flags] [-mode=prove|check|all] [-run=Regexp] [-json] [-tcb-report] [-assume-lock=file] [-verify-include=pkg,...] [-gen-certs] [-auto] [-smt=cmd] [-check-schedules=N] [-check-seed=N] [-replay=file] [-check-isolate] [packages]",
	Short:     "formally verify packages",
	Long: `
Verify runs formal verification (cmd/verify) on the named packages.

It enables the "verify" build tag during package loading without affecting
"go build". Dependencies remain opaque by default unless listed via
-verify-include or marked with verify.Transparent.

It supports these flags:

	-mode prove|check|all
		verification mode: prove (static proof checking), check (executable
		checking), or all (default "all")
	-run regexp
		run only verification properties matching the regular expression
	-json
		emit structured JSON output
	-tcb-report
		emit a trusted computing base (TCB) report
	-assume-lock file
		path to the reviewed assumptions lockfile manifest
	-verify-include pkg,...
		comma-separated list of dependency package paths to inspect
		transparently (may be repeated)
	-gen-certs
		compile and run *_proof.go proof builders to emit certificates
	-auto
		automatically synthesize kernel-checked .vcert certificates via Rung 2
		for obligations lacking a pre-existing .vcert (default true)
	-smt cmd
		optional untrusted external proof-producing SMT solver command whose
		proof certificates are replayed and checked by the proof kernel
	-check-schedules N
		maximum schedules to explore per property in check mode (default 64)
	-check-seed N
		base PRNG seed for schedule and input exploration in check mode (default 1)
	-replay file
		deterministically replay a counterexample or schedule JSON file in check mode
	-check-isolate
		run each schedule in a fresh subprocess for complete global-state isolation

For more about specifying packages, see 'go help packages'.
	`,
}

var (
	verifyMode           string
	verifyRun            string
	verifyJSON           bool
	verifyTCBReport      bool
	verifyAssumeLock     string
	verifyInclude        includeFlag
	verifyGenCerts       bool
	verifyAuto           bool
	verifySMT            string
	verifyCheckSchedules int
	verifyCheckSeed      uint64
	verifyReplay         string
	verifyCheckIsolate   bool
)

type includeFlag []string

func (f *includeFlag) String() string {
	return strings.Join(*f, ",")
}

func (f *includeFlag) Set(s string) error {
	for part := range strings.SplitSeq(s, ",") {
		p := strings.TrimSpace(part)
		if p != "" {
			*f = append(*f, p)
		}
	}
	return nil
}

func init() {
	// Break init cycle.
	CmdVerify.Run = runVerify

	CmdVerify.Flag.StringVar(&verifyMode, "mode", "all", "verification `mode`: prove, check, or all")
	CmdVerify.Flag.StringVar(&verifyRun, "run", "", "run only properties matching `regexp`")
	CmdVerify.Flag.BoolVar(&verifyJSON, "json", false, "emit JSON output")
	CmdVerify.Flag.BoolVar(&verifyTCBReport, "tcb-report", false, "emit TCB report")
	CmdVerify.Flag.StringVar(&verifyAssumeLock, "assume-lock", "", "assumptions lock `file`")
	CmdVerify.Flag.Var(&verifyInclude, "verify-include", "comma-separated list of transparent dependency `packages`")
	CmdVerify.Flag.BoolVar(&verifyGenCerts, "gen-certs", false, "compile and run proof builders to emit certificates")
	CmdVerify.Flag.BoolVar(&verifyAuto, "auto", true, "automatically synthesize kernel-checked certificates via Rung 2")
	CmdVerify.Flag.StringVar(&verifySMT, "smt", "", "optional untrusted external proof-producing SMT solver `cmd`")
	CmdVerify.Flag.IntVar(&verifyCheckSchedules, "check-schedules", 64, "maximum schedules per property in check mode")
	CmdVerify.Flag.Uint64Var(&verifyCheckSeed, "check-seed", 1, "base PRNG seed in check mode")
	CmdVerify.Flag.StringVar(&verifyReplay, "replay", "", "counterexample or schedule JSON `file` to replay")
	CmdVerify.Flag.BoolVar(&verifyCheckIsolate, "check-isolate", false, "run each schedule in a fresh subprocess")

	work.AddBuildFlags(CmdVerify, work.OmitJSONFlag)
}

func validateOptions(opts work.VerifyOptions) error {
	switch opts.Mode {
	case "prove", "check", "all":
	default:
		return fmt.Errorf("invalid -mode %q: must be prove, check, or all", opts.Mode)
	}
	if opts.RunPattern != "" {
		if _, err := regexp.Compile(opts.RunPattern); err != nil {
			return fmt.Errorf("invalid -run regexp %q: %w", opts.RunPattern, err)
		}
	}
	if opts.CheckSchedules <= 0 {
		return fmt.Errorf("invalid -check-schedules %d: must be > 0", opts.CheckSchedules)
	}
	return nil
}

func parseFlags(args []string) (work.VerifyOptions, []string, error) {
	fs := flag.NewFlagSet("verify", flag.ContinueOnError)
	var (
		opts work.VerifyOptions
		inc  includeFlag
	)
	fs.StringVar(&opts.Mode, "mode", "all", "verification mode: prove, check, or all")
	fs.StringVar(&opts.RunPattern, "run", "", "run only properties matching regexp")
	fs.BoolVar(&opts.JSON, "json", false, "emit JSON output")
	fs.BoolVar(&opts.TCBReport, "tcb-report", false, "emit TCB report")
	fs.StringVar(&opts.AssumeLock, "assume-lock", "", "assumptions lock file")
	fs.Var(&inc, "verify-include", "comma-separated list of transparent dependency packages")
	fs.BoolVar(&opts.GenCerts, "gen-certs", false, "compile and run proof builders to emit certificates")
	fs.BoolVar(&opts.Auto, "auto", true, "automatically synthesize kernel-checked certificates via Rung 2")
	fs.StringVar(&opts.SMT, "smt", "", "optional untrusted external proof-producing SMT solver cmd")
	fs.IntVar(&opts.CheckSchedules, "check-schedules", 64, "maximum schedules per property in check mode")
	fs.Uint64Var(&opts.CheckSeed, "check-seed", 1, "base PRNG seed in check mode")
	fs.StringVar(&opts.Replay, "replay", "", "counterexample or schedule JSON file to replay")
	fs.BoolVar(&opts.CheckIsolate, "check-isolate", false, "run each schedule in a fresh subprocess")
	if err := fs.Parse(args); err != nil {
		return work.VerifyOptions{}, nil, err
	}
	opts.Include = slices.Clone(inc)
	if err := validateOptions(opts); err != nil {
		return work.VerifyOptions{}, nil, err
	}
	return opts, fs.Args(), nil
}

func runVerify(ctx context.Context, cmd *base.Command, args []string) {
	moduleLoader := modload.NewLoader()
	moduleLoader.InitWorkfile()

	opts := work.VerifyOptions{
		Mode:           verifyMode,
		RunPattern:     verifyRun,
		JSON:           verifyJSON,
		TCBReport:      verifyTCBReport,
		AssumeLock:     verifyAssumeLock,
		Include:        slices.Clone(verifyInclude),
		GenCerts:       verifyGenCerts,
		Auto:           verifyAuto,
		SMT:            verifySMT,
		CheckSchedules: verifyCheckSchedules,
		CheckSeed:      verifyCheckSeed,
		Replay:         verifyReplay,
		CheckIsolate:   verifyCheckIsolate,
	}
	if err := validateOptions(opts); err != nil {
		base.Fatalf("go verify: %v", err)
	}

	if cfg.DebugTrace != "" {
		var close func() error
		var err error
		ctx, close, err = trace.Start(ctx, cfg.DebugTrace)
		if err != nil {
			base.Fatalf("failed to start trace: %v", err)
		}
		defer func() {
			if err := close(); err != nil {
				base.Fatalf("failed to stop trace: %v", err)
			}
		}()
	}

	ctx, span := trace.StartSpan(ctx, "Running verify command")
	defer span.Done()

	work.BuildInit(moduleLoader)

	// Automatically enable the "verify" build tag inside go verify without
	// affecting global go build.
	origTags := cfg.BuildContext.BuildTags
	defer func() { cfg.BuildContext.BuildTags = origTags }()
	if !slices.Contains(cfg.BuildContext.BuildTags, "verify") {
		cfg.BuildContext.BuildTags = append(slices.Clone(cfg.BuildContext.BuildTags), "verify")
	}

	pkgOpts := load.PackageOpts{}
	pkgs := load.PackagesAndErrors(moduleLoader, ctx, pkgOpts, args)
	load.CheckPackageErrors(pkgs)
	if len(pkgs) == 0 {
		base.Fatalf("no packages to verify")
	}

	b := work.NewBuilder("", moduleLoader.VendorDirOrEmpty)
	defer func() {
		if err := b.Close(); err != nil {
			base.Fatal(err)
		}
	}()

	root := &work.Action{Mode: "go verify"}
	pkgSet := make(map[string]*load.Package, len(pkgs))
	for _, p := range pkgs {
		pkgSet[p.ImportPath] = p
	}
	// Determine which packages in this invocation are imported by another
	// package in this invocation so their OutVSum is materialized even on cache hits.
	importedInBatch := make(map[string]bool)
	for _, p := range pkgs {
		for _, dep := range p.Internal.Imports {
			if dep != nil && pkgSet[dep.ImportPath] != nil {
				importedInBatch[dep.ImportPath] = true
			}
		}
	}
	var ordered []*load.Package
	visited := make(map[string]bool, len(pkgs))
	var visit func(p *load.Package)
	visit = func(p *load.Package) {
		if p == nil || visited[p.ImportPath] {
			return
		}
		visited[p.ImportPath] = true
		for _, dep := range p.Internal.Imports {
			if dep != nil {
				if dp, ok := pkgSet[dep.ImportPath]; ok {
					visit(dp)
				}
			}
		}
		ordered = append(ordered, p)
	}
	for _, p := range pkgs {
		visit(p)
	}

	var batchVSumDir string
	if len(importedInBatch) > 0 {
		dir, err := os.MkdirTemp("", "go-verify-vsums-*")
		if err != nil {
			base.Fatalf("go verify: create temp vsum dir: %v", err)
		}
		defer os.RemoveAll(dir)
		batchVSumDir = dir
	}

	var checkReportDir string
	if opts.Mode == "check" || opts.Mode == "all" {
		dir, err := os.MkdirTemp("", "go-verify-check-reports-*")
		if err != nil {
			base.Fatalf("go verify: create temp check report dir: %v", err)
		}
		defer os.RemoveAll(dir)
		checkReportDir = dir
	}

	vsumByPkg := make(map[string]*work.Action, len(ordered))
	for _, p := range ordered {
		// Decision 2A: without -gen-certs, never compile or execute *_proof.go.
		if !opts.GenCerts {
			stripProofFiles(p)
		}
		if err := checkPackageVerifiable(p); err != nil {
			base.Errorf("%v", err)
			continue
		}

		pkgOpts := opts
		pkgOpts.CertPaths = slices.Clone(opts.CertPaths)
		if opts.DepVSums != nil {
			pkgOpts.DepVSums = make(map[string]string, len(opts.DepVSums))
			for k, v := range opts.DepVSums {
				pkgOpts.DepVSums[k] = v
			}
		}
		if pkgOpts.OutVSum == "" && importedInBatch[p.ImportPath] && batchVSumDir != "" {
			pkgOpts.OutVSum = filepath.Join(batchVSumDir, fmt.Sprintf("%d.vsum", len(vsumByPkg)))
		}

		if (pkgOpts.Mode == "prove" || pkgOpts.Mode == "all") && pkgOpts.GenCerts {
			generated, err := runGenCerts(ctx, moduleLoader, p, pkgOpts)
			if err != nil {
				base.Errorf("go verify -gen-certs %s: %v", p.ImportPath, err)
				continue
			}
			pkgOpts.CertPaths = append(pkgOpts.CertPaths, generated...)
		} else if len(pkgOpts.CertPaths) == 0 && (pkgOpts.Mode == "prove" || pkgOpts.Mode == "all") {
			pkgOpts.CertPaths = discoverCertFiles(p.Dir)
		}

		if pkgOpts.Mode == "check" || pkgOpts.Mode == "all" {
			reportPath, err := runCheck(ctx, p, pkgOpts, checkReportDir)
			if err != nil {
				base.Errorf("go verify -mode=%s %s: %v", pkgOpts.Mode, p.ImportPath, err)
				continue
			}
			pkgOpts.CheckReportPath = reportPath
		}

		var depActs []*work.Action
		for _, dep := range p.Internal.Imports {
			if dep == nil {
				continue
			}
			if depAct, ok := vsumByPkg[dep.ImportPath]; ok {
				if pkgOpts.DepVSums == nil {
					pkgOpts.DepVSums = make(map[string]string)
				}
				pkgOpts.DepVSums[dep.ImportPath] = depAct.Target
				depActs = append(depActs, depAct)
				continue
			}
			if cached := findCachedVSum(dep.Dir); cached != "" {
				if pkgOpts.DepVSums == nil {
					pkgOpts.DepVSums = make(map[string]string)
				}
				if _, exists := pkgOpts.DepVSums[dep.ImportPath]; !exists {
					pkgOpts.DepVSums[dep.ImportPath] = cached
				}
			}
		}

		act := b.VerifyAction(p, pkgOpts)
		act.Deps = append(act.Deps, depActs...)
		vsumByPkg[p.ImportPath] = act
		root.Deps = append(root.Deps, act)
	}
	if len(root.Deps) == 0 {
		base.ExitIfErrors()
		return
	}
	b.Do(ctx, root)
	if errors.Is(ctx.Err(), context.Canceled) {
		base.SetExitStatus(1)
	}
}

func checkPackageVerifiable(p *load.Package) error {
	if len(p.CgoFiles) > 0 {
		return fmt.Errorf("go: can't verify %s: cgo is not supported by go verify", p.ImportPath)
	}
	if len(p.GoFiles) == 0 {
		return fmt.Errorf("go: can't verify %s: no Go files in %s", p.ImportPath, p.Dir)
	}
	return nil
}

// stripProofFiles removes *_proof.go files from a loaded package and its
// transitive imports (including CompiledGoFiles) so that Decision 2A is
// strictly enforced: without -gen-certs, *_proof.go files are neither compiled
// nor executed during verification.
func stripProofFiles(p *load.Package) {
	seen := make(map[*load.Package]bool)
	keep := func(files []string) []string {
		if len(files) == 0 {
			return files
		}
		out := make([]string, 0, len(files))
		for _, f := range files {
			if !strings.HasSuffix(f, "_proof.go") {
				out = append(out, f)
			}
		}
		return out
	}
	var walk func(cur *load.Package)
	walk = func(cur *load.Package) {
		if cur == nil || seen[cur] {
			return
		}
		seen[cur] = true
		cur.GoFiles = keep(cur.GoFiles)
		cur.CompiledGoFiles = keep(cur.CompiledGoFiles)
		cur.TestGoFiles = keep(cur.TestGoFiles)
		cur.XTestGoFiles = keep(cur.XTestGoFiles)
		for _, dep := range cur.Internal.Imports {
			walk(dep)
		}
	}
	walk(p)
}

func discoverCertFiles(dir string) []string {
	if dir == "" {
		return nil
	}
	matches, err := filepath.Glob(filepath.Join(dir, "*.vcert"))
	if err != nil || len(matches) == 0 {
		return nil
	}
	slices.Sort(matches)
	return matches
}

func findCachedVSum(dir string) string {
	if dir == "" {
		return ""
	}
	p := filepath.Join(dir, "verify.vsum")
	if info, err := os.Stat(p); err == nil && !info.IsDir() {
		return p
	}
	return ""
}

type proofBuilderFunc struct {
	pkgName    string
	funcName   string
	returnsErr bool
	proofAlias string
	proofPath  string
}

func findProofBuilders(p *load.Package) ([]proofBuilderFunc, error) {
	if p == nil || p.Dir == "" {
		return nil, nil
	}
	files, err := filepath.Glob(filepath.Join(p.Dir, "*_proof.go"))
	if err != nil {
		return nil, err
	}
	slices.Sort(files)
	fset := token.NewFileSet()
	var builders []proofBuilderFunc
	for _, file := range files {
		af, err := parser.ParseFile(fset, file, nil, 0)
		if err != nil {
			return nil, fmt.Errorf("parse %s: %w", file, err)
		}
		proofAlias := ""
		proofPath := ""
		for _, imp := range af.Imports {
			unquoted := strings.Trim(imp.Path.Value, `"`)
			if strings.HasSuffix(unquoted, "/proof") || unquoted == "proof" {
				proofPath = unquoted
				if imp.Name != nil && imp.Name.Name != "" {
					proofAlias = imp.Name.Name
				} else {
					proofAlias = "proof"
				}
				break
			}
		}
		if proofAlias == "" {
			continue
		}
		for _, decl := range af.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok || fn.Recv != nil || !strings.HasPrefix(fn.Name.Name, "Proof") {
				continue
			}
			if fn.Type.Params == nil || len(fn.Type.Params.List) != 1 || len(fn.Type.Params.List[0].Names) > 1 {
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
			if !ok || id.Name != proofAlias || sel.Sel.Name != "Builder" {
				continue
			}
			returnsErr := false
			if fn.Type.Results != nil && len(fn.Type.Results.List) > 0 {
				if len(fn.Type.Results.List) == 1 && len(fn.Type.Results.List[0].Names) <= 1 {
					if resID, ok := fn.Type.Results.List[0].Type.(*ast.Ident); ok && resID.Name == "error" {
						returnsErr = true
					} else {
						continue
					}
				} else {
					continue
				}
			}
			builders = append(builders, proofBuilderFunc{
				pkgName:    af.Name.Name,
				funcName:   fn.Name.Name,
				returnsErr: returnsErr,
				proofAlias: proofAlias,
				proofPath:  proofPath,
			})
		}
	}
	return builders, nil
}

// runGenCerts compiles and executes *_proof.go proof builders (func ProofXxx(*proof.Builder))
// via a temporary test driver in p.Dir, emitting deterministic .vcert files.
// It first lowers p's non-*_proof.go sources to .vir and runs `cmd/verify -emit-target-info`
// so proof builders receive the exact kernel_hash, embedded target program, and
// elaborated obligation propositions via VERIFY_TARGET_INFO.
func runGenCerts(ctx context.Context, moduleLoader *modload.Loader, p *load.Package, opts work.VerifyOptions) ([]string, error) {
	builders, err := findProofBuilders(p)
	if err != nil {
		return nil, err
	}
	if len(builders) == 0 {
		return discoverCertFiles(p.Dir), nil
	}

	tmpDir, err := os.MkdirTemp("", "go-verify-gencerts-*")
	if err != nil {
		return nil, fmt.Errorf("create temp dir: %w", err)
	}
	defer os.RemoveAll(tmpDir)

	bInfo := work.NewBuilder("", moduleLoader.VendorDirOrEmpty)
	defer func() { _ = bInfo.Close() }()
	virRoot := &work.Action{Mode: "verifyir-gencerts"}
	virRoot.Deps = append(virRoot.Deps, bInfo.VerifyIRAction(p))
	if len(opts.Include) > 0 {
		incSet := make(map[string]bool, len(opts.Include))
		for _, pkgPath := range opts.Include {
			if pkgPath != "" {
				incSet[pkgPath] = true
			}
		}
		seenDep := map[*load.Package]bool{p: true}
		var walkDeps func(cur *load.Package)
		walkDeps = func(cur *load.Package) {
			if cur == nil {
				return
			}
			for _, dep := range cur.Internal.Imports {
				if dep == nil || seenDep[dep] {
					continue
				}
				seenDep[dep] = true
				if incSet[dep.ImportPath] {
					virRoot.Deps = append(virRoot.Deps, bInfo.VerifyIRAction(dep))
				}
				walkDeps(dep)
			}
		}
		walkDeps(p)
	}
	bInfo.Do(ctx, virRoot)
	if virRoot.Failed != nil {
		return nil, fmt.Errorf("build verifyir for %s failed", p.ImportPath)
	}
	vcfg := work.VerifyConfig{
		PkgPath:         p.ImportPath,
		Mode:            "prove",
		RunPattern:      opts.RunPattern,
		TransparentVIRs: make(map[string]string),
		DepVSums:        maps.Clone(opts.DepVSums),
	}
	for _, a1 := range virRoot.Deps {
		if a1.Mode == "verifyir" && a1.Package != nil && a1.BuiltTarget() != "" {
			if a1.Package == p || a1.Package.ImportPath == p.ImportPath {
				vcfg.VIRPath = a1.BuiltTarget()
			} else {
				vcfg.TransparentVIRs[a1.Package.ImportPath] = a1.BuiltTarget()
			}
		}
	}
	if vcfg.VIRPath == "" {
		return nil, fmt.Errorf("missing verifyir output for %s", p.ImportPath)
	}
	cfgBytes, err := json.Marshal(vcfg)
	if err != nil {
		return nil, fmt.Errorf("marshal target-info config: %w", err)
	}
	cfgPath := filepath.Join(tmpDir, "targetinfo.cfg")
	if err := os.WriteFile(cfgPath, cfgBytes, 0o600); err != nil {
		return nil, fmt.Errorf("write target-info config: %w", err)
	}
	infoPath := filepath.Join(tmpDir, "targetinfo.json")
	infoCmd := exec.CommandContext(ctx, base.Tool("verify"), "-emit-target-info="+infoPath, cfgPath)
	if out, err := infoCmd.CombinedOutput(); err != nil {
		return nil, fmt.Errorf("emit target-info for %s: %w\n%s", p.ImportPath, err, out)
	}
	var meta struct {
		KernelHash string `json:"kernel_hash"`
	}
	if raw, err := os.ReadFile(infoPath); err == nil {
		_ = json.Unmarshal(raw, &meta)
	}

	byPkg := make(map[string][]proofBuilderFunc)
	for _, bf := range builders {
		byPkg[bf.pkgName] = append(byPkg[bf.pkgName], bf)
	}
	pkgNames := make([]string, 0, len(byPkg))
	for name := range byPkg {
		pkgNames = append(pkgNames, name)
	}
	slices.Sort(pkgNames)

	goBin := filepath.Join(cfg.GOROOTbin, "go")
	if _, err := os.Stat(goBin); err != nil {
		goBin, err = os.Executable()
		if err != nil {
			return nil, fmt.Errorf("locate go binary: %w", err)
		}
	}

	var outPaths []string
	for _, pkgName := range pkgNames {
		group := byPkg[pkgName]
		outName := "verify.vcert"
		if len(pkgNames) == 1 && pkgName != "" {
			outName = pkgName + ".vcert"
		} else if len(pkgNames) > 1 {
			outName = fmt.Sprintf("verify_%s.vcert", pkgName)
		}
		outPath := filepath.Join(p.Dir, outName)

		var src strings.Builder
		fmt.Fprintf(&src, "//go:build verify\n\n")
		fmt.Fprintf(&src, "package %s\n\n", pkgName)
		fmt.Fprintf(&src, "import (\n")
		fmt.Fprintf(&src, "\t\"testing\"\n")
		fmt.Fprintf(&src, "\tproof %q\n", group[0].proofPath)
		fmt.Fprintf(&src, ")\n\n")
		fmt.Fprintf(&src, "func TestVerifyGenCerts(t *testing.T) {\n")
		fmt.Fprintf(&src, "\tb := proof.NewBuilder(%q)\n", p.ImportPath)
		for _, bf := range group {
			if bf.returnsErr {
				fmt.Fprintf(&src, "\tif err := %s(b); err != nil {\n", bf.funcName)
				fmt.Fprintf(&src, "\t\tt.Fatalf(\"%s: %%v\", err)\n", bf.funcName)
				fmt.Fprintf(&src, "\t}\n")
			} else {
				fmt.Fprintf(&src, "\t%s(b)\n", bf.funcName)
			}
		}
		fmt.Fprintf(&src, "\tif err := b.EmitCert(%q); err != nil {\n", outPath)
		fmt.Fprintf(&src, "\t\tt.Fatalf(\"EmitCert: %%v\", err)\n")
		fmt.Fprintf(&src, "\t}\n")
		fmt.Fprintf(&src, "}\n")

		driverPath := filepath.Join(p.Dir, fmt.Sprintf("zz_verify_gencerts_%s_test.go", pkgName))
		if err := os.WriteFile(driverPath, []byte(src.String()), 0o600); err != nil {
			return nil, fmt.Errorf("write gen-certs driver %s: %w", driverPath, err)
		}
		cmd := exec.CommandContext(ctx, goBin, "test", "-tags=verify", "-run=^TestVerifyGenCerts$", "-count=1", ".")
		cmd.Dir = p.Dir
		cmd.Env = append(os.Environ(), "VERIFY_TARGET_INFO="+infoPath)
		if meta.KernelHash != "" {
			cmd.Env = append(cmd.Env, "VERIFY_KERNEL_HASH="+meta.KernelHash)
		}
		out, err := cmd.CombinedOutput()
		_ = os.Remove(driverPath)
		if err != nil {
			return nil, fmt.Errorf("run gen-certs driver: %w\n%s", err, out)
		}
		outPaths = append(outPaths, outPath)
	}
	slices.Sort(outPaths)
	return outPaths, nil
}
