// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Command verify is the Go formal verification tool invoked by "go verify".
//
// Usage:
//
//	go tool verify [-V=full] verify.cfg
package main

import (
	"bytes"
	"compress/gzip"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"flag"
	"fmt"
	"maps"
	"os"
	"regexp"
	"slices"
	"time"

	"cmd/internal/objabi"
	"cmd/internal/verifycheck"
	"cmd/internal/verifyir"
	"cmd/verify/internal/auto"
	"cmd/verify/internal/coreir"
	"cmd/verify/internal/elab"
	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/opsem"
	"cmd/verify/internal/tcb"
)

// Config is the JSON configuration passed by "go verify" for a single package.
type Config struct {
	PkgPath         string
	Mode            string
	RunPattern      string
	VIRPath         string
	TransparentVIRs map[string]string
	DepVSums        map[string]string
	CertPaths       []string
	GenCerts        bool
	Auto            bool
	SMT             string
	AssumeLock      string
	TCBReport       bool
	JSON            bool
	OutVSum         string
	CheckSchedules  int
	CheckSeed       uint64
	Replay          string
	CheckIsolate    bool
	CheckReportPath string
}

type obligationSummary struct {
	Name              string         `json:"name"`
	Class             elab.RungClass `json:"class"`
	Fairness          string         `json:"fairness"`
	Declassifications []string       `json:"declassifications,omitempty"`
}

type result struct {
	PkgPath         string                       `json:"pkgPath"`
	Mode            string                       `json:"mode"`
	Status          string                       `json:"status"`
	Obligations     []obligationSummary          `json:"obligations,omitempty"`
	Theorems        []string                     `json:"theorems,omitempty"`
	AutoStatuses    []auto.ObligationStatus      `json:"autoStatuses,omitempty"`
	CheckResults    []verifycheck.PropertyResult `json:"checkResults,omitempty"`
	AuditResults    []verifycheck.AuditResult    `json:"auditResults,omitempty"`
	Counterexamples []verifycheck.Counterexample `json:"counterexamples,omitempty"`
	Warnings        []string                     `json:"warnings,omitempty"`
	Diagnostics     []elab.Diagnostic            `json:"diagnostics,omitempty"`
	Report          string                       `json:"report,omitempty"`
	VSum            *tcb.VSum                    `json:"vsum,omitempty"`
}

func emitFailure(cfg Config, err error) {
	emitFailureWithAuto(cfg, nil, err)
}

func emitFailureWithAuto(cfg Config, autoStatuses []auto.ObligationStatus, err error) {
	if cfg.JSON {
		res := result{
			PkgPath:      cfg.PkgPath,
			Mode:         cfg.Mode,
			Status:       "failed",
			AutoStatuses: autoStatuses,
			Diagnostics:  []elab.Diagnostic{elab.DiagnosticFromError(err)},
		}
		if out, mErr := json.Marshal(res); mErr == nil {
			fmt.Printf("%s\n", out)
			os.Exit(1)
		}
	}
	fmt.Fprintf(os.Stderr, "verify: %v\n", err)
	for _, st := range autoStatuses {
		for _, vc := range st.FailingVCs {
			fmt.Fprintf(os.Stderr, "  FAIL %s [%s]: %s\n", st.Name, st.Engine, vc)
		}
	}
	os.Exit(1)
}

func fileSHA256(path string) (string, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return "", err
	}
	sum := sha256.Sum256(data)
	return hex.EncodeToString(sum[:]), nil
}

func main() {
	emitTargetInfo := flag.String("emit-target-info", "", "write embedded target program and obligation props as a kernel.Certificate JSON envelope and exit")
	autoFlag := flag.Bool("auto", false, "override Config.Auto: automatically synthesize kernel-checked .vcert certificates via Rung 2")
	smtFlag := flag.String("smt", "", "override Config.SMT: optional untrusted external proof-producing SMT solver command")
	objabi.AddVersionFlag()
	flag.Usage = func() {
		fmt.Fprintf(os.Stderr, "usage: verify [-V=full] [-emit-target-info=path] [-auto] [-smt=cmd] verify.cfg\n")
		flag.PrintDefaults()
	}
	flag.Parse()

	if flag.NArg() != 1 {
		flag.Usage()
		os.Exit(2)
	}

	cfgPath := flag.Arg(0)
	data, err := os.ReadFile(cfgPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "verify: read config %s: %v\n", cfgPath, err)
		os.Exit(1)
	}

	var cfg Config
	if err := json.Unmarshal(data, &cfg); err != nil {
		fmt.Fprintf(os.Stderr, "verify: decode config %s: %v\n", cfgPath, err)
		os.Exit(1)
	}
	flag.Visit(func(f *flag.Flag) {
		switch f.Name {
		case "auto":
			cfg.Auto = *autoFlag
		case "smt":
			cfg.SMT = *smtFlag
		}
	})
	if cfg.PkgPath == "" {
		fmt.Fprintf(os.Stderr, "verify: config %s: missing PkgPath\n", cfgPath)
		os.Exit(1)
	}
	if cfg.Mode == "" {
		cfg.Mode = "all"
	}
	switch cfg.Mode {
	case "prove", "check", "all":
	default:
		emitFailure(cfg, fmt.Errorf("invalid mode %q (want prove, check, or all)", cfg.Mode))
	}

	var runRe *regexp.Regexp
	if cfg.RunPattern != "" {
		runRe, err = regexp.Compile(cfg.RunPattern)
		if err != nil {
			emitFailure(cfg, fmt.Errorf("invalid RunPattern %q: %w", cfg.RunPattern, err))
		}
	}

	depVSums := make(map[string]*tcb.VSum, len(cfg.DepVSums))
	for _, depPkg := range slices.Sorted(maps.Keys(cfg.DepVSums)) {
		vsumPath := cfg.DepVSums[depPkg]
		if vsumPath == "" {
			continue
		}
		dv, err := tcb.ReadVSum(vsumPath)
		if err != nil {
			emitFailure(cfg, err)
		}
		depVSums[depPkg] = dv
	}

	var (
		prog    *coreir.Program
		ptrSize int
		specs   []elab.SpecObligation
	)
	if cfg.VIRPath != "" {
		virPkg, err := verifyir.Read(cfg.VIRPath)
		if err != nil {
			emitFailure(cfg, fmt.Errorf("read verifyir %s: %w", cfg.VIRPath, err))
		}
		var lowerUnsupported bool
		prog, err = coreir.Lower(virPkg)
		if err != nil {
			if cfg.Mode == "check" && *emitTargetInfo == "" {
				if _, ok := err.(*coreir.UnsupportedError); ok {
					lowerUnsupported = true
					ptrSize = virPkg.PtrSize
				}
			}
			if !lowerUnsupported {
				emitFailure(cfg, err)
			}
		}
		if !lowerUnsupported {
			ptrSize = prog.PtrSize

			// Merge transparent dependency IRs so helpers inside transparent
			// packages can be unfolded statically.
			for _, depPkg := range slices.Sorted(maps.Keys(cfg.TransparentVIRs)) {
				tPath := cfg.TransparentVIRs[depPkg]
				if tPath == "" {
					continue
				}
				tvir, err := verifyir.Read(tPath)
				if err != nil {
					emitFailure(cfg, fmt.Errorf("read transparent verifyir %s (%s): %w", depPkg, tPath, err))
				}
				tprog, err := coreir.Lower(tvir)
				if err != nil {
					if cfg.Mode == "check" && *emitTargetInfo == "" {
						lowerUnsupported = true
						break
					}
					emitFailure(cfg, err)
				}
				for k, fn := range tprog.Funcs {
					if _, exists := prog.Funcs[k]; !exists {
						prog.Funcs[k] = fn
					}
				}
				for k, g := range tprog.Globals {
					if _, exists := prog.Globals[k]; !exists {
						prog.Globals[k] = g
					}
				}
			}

			var (
				embProg  *elab.EmbeddedProgram
				allSpecs []elab.SpecObligation
			)
			if !lowerUnsupported {
				embProg, allSpecs, err = elab.ElaborateProgram(prog, depVSums)
				if err != nil {
					if cfg.Mode == "check" && *emitTargetInfo == "" {
						lowerUnsupported = true
					} else {
						emitFailure(cfg, err)
					}
				}
			}
			if !lowerUnsupported {
				for _, s := range allSpecs {
					if runRe != nil && !runRe.MatchString(s.Name) {
						continue
					}
					specs = append(specs, s)
				}
				if *emitTargetInfo != "" {
					natTerm := func(n int) kernel.Term {
						t := kernel.Const(opsem.NatZero)
						for range n {
							t = kernel.App(kernel.Const(opsem.NatSucc), t)
						}
						return t
					}
					decls := make([]kernel.Decl, 0, 1+3*len(specs))
					decls = append(decls, kernel.Decl{
						Kind: kernel.DeclDef,
						Name: "__target_program",
						Type: kernel.Const(opsem.ProgramType),
						Val:  embProg.Term,
					})
					for _, s := range specs {
						decls = append(decls, kernel.Decl{
							Kind: kernel.DeclDef,
							Name: s.Name,
							Type: kernel.Prop(),
							Val:  s.Prop,
						})
						decls = append(decls, kernel.Decl{
							Kind: kernel.DeclDef,
							Name: "__entry_func_id:" + s.Name,
							Type: kernel.Const(opsem.NatType),
							Val:  natTerm(s.EntryFuncID),
						})
						if s.ModelEntryFuncID > 0 {
							decls = append(decls, kernel.Decl{
								Kind: kernel.DeclDef,
								Name: "__model_entry_func_id:" + s.Name,
								Type: kernel.Const(opsem.NatType),
								Val:  natTerm(s.ModelEntryFuncID),
							})
						}
					}
					envCert := kernel.Certificate{
						Version:    kernel.CertVersion,
						KernelHash: kernel.KernelHash(),
						Decls:      decls,
					}
					encoded, err := kernel.EncodeCert(envCert)
					if err != nil {
						emitFailure(cfg, fmt.Errorf("encode target-info certificate: %w", err))
					}
					if err := os.WriteFile(*emitTargetInfo, encoded, 0o600); err != nil {
						emitFailure(cfg, fmt.Errorf("write target-info %s: %w", *emitTargetInfo, err))
					}
					return
				}
				if err := elab.ValidateAnchors(prog, specs); err != nil {
					emitFailure(cfg, err)
				}
			}
		}
	}
	if *emitTargetInfo != "" {
		emitFailure(cfg, fmt.Errorf("-emit-target-info requires VIRPath in config"))
	}

	var theoremNames []string
	var theoremUserAxioms []string
	var certHashes []string
	var autoStatuses []auto.ObligationStatus
	if cfg.Mode == "prove" || cfg.Mode == "all" {
		// Always run Trap #8, obligation completeness, prop matching, and axiom
		// checks in prove/all mode.
		env, envErr := elab.DefaultLogicEnv()
		if envErr != nil {
			emitFailure(cfg, envErr)
		}

		effectiveCertPaths := slices.Clone(cfg.CertPaths)
		var tempAutoCert string

		if cfg.Auto && !cfg.GenCerts && prog != nil && len(specs) > 0 {
			covered, allDecoded := existingCertTheoremNames(cfg.CertPaths)
			var missingSpecs []elab.SpecObligation
			if allDecoded {
				for _, s := range specs {
					if !covered[s.Name] {
						missingSpecs = append(missingSpecs, s)
					}
				}
			}
			if len(missingSpecs) > 0 {
				autoRes, autoErr := auto.ProveObligations(env, prog, missingSpecs, auto.Options{
					SMTCommand: cfg.SMT,
					Timeout:    2 * time.Minute,
				})
				if autoRes != nil {
					autoStatuses = autoRes.Statuses
				}
				if autoErr != nil {
					emitFailureWithAuto(cfg, autoStatuses, autoErr)
				}
				if autoRes != nil && autoRes.Cert != nil {
					encoded, encErr := kernel.EncodeCert(*autoRes.Cert)
					if encErr != nil {
						emitFailureWithAuto(cfg, autoStatuses, fmt.Errorf("encode synthesized certificate: %w", encErr))
					}
					var gzBuf bytes.Buffer
					gz, gzErr := gzip.NewWriterLevel(&gzBuf, gzip.DefaultCompression)
					if gzErr != nil {
						emitFailureWithAuto(cfg, autoStatuses, fmt.Errorf("gzip init synthesized certificate: %w", gzErr))
					}
					gz.Header.ModTime = time.Time{}
					gz.Header.OS = 255
					if _, wErr := gz.Write(encoded); wErr != nil {
						_ = gz.Close()
						emitFailureWithAuto(cfg, autoStatuses, fmt.Errorf("gzip write synthesized certificate: %w", wErr))
					}
					if cErr := gz.Close(); cErr != nil {
						emitFailureWithAuto(cfg, autoStatuses, fmt.Errorf("gzip close synthesized certificate: %w", cErr))
					}
					tmpFile, tmpErr := os.CreateTemp("", "go-verify-auto-*.vcert")
					if tmpErr != nil {
						emitFailureWithAuto(cfg, autoStatuses, fmt.Errorf("create temp auto certificate: %w", tmpErr))
					}
					tempAutoCert = tmpFile.Name()
					if _, wErr := tmpFile.Write(gzBuf.Bytes()); wErr != nil {
						_ = tmpFile.Close()
						_ = os.Remove(tempAutoCert)
						emitFailureWithAuto(cfg, autoStatuses, fmt.Errorf("write temp auto certificate: %w", wErr))
					}
					if cErr := tmpFile.Close(); cErr != nil {
						_ = os.Remove(tempAutoCert)
						emitFailureWithAuto(cfg, autoStatuses, fmt.Errorf("close temp auto certificate: %w", cErr))
					}
					effectiveCertPaths = append(effectiveCertPaths, tempAutoCert)
				}
			}
		}

		thms, err := elab.CheckCertificates(env, specs, effectiveCertPaths)
		if err != nil {
			if tempAutoCert != "" {
				_ = os.Remove(tempAutoCert)
			}
			emitFailureWithAuto(cfg, autoStatuses, err)
		}
		seenUA := make(map[string]bool)
		for _, th := range thms {
			theoremNames = append(theoremNames, th.Name())
			for _, ua := range th.UserAxioms() {
				if !seenUA[ua] {
					seenUA[ua] = true
					theoremUserAxioms = append(theoremUserAxioms, ua)
				}
			}
		}
		for _, cp := range effectiveCertPaths {
			h, err := fileSHA256(cp)
			if err != nil {
				if tempAutoCert != "" {
					_ = os.Remove(tempAutoCert)
				}
				emitFailureWithAuto(cfg, autoStatuses, fmt.Errorf("hash certificate %s: %w", cp, err))
			}
			certHashes = append(certHashes, h)
		}
		if tempAutoCert != "" {
			_ = os.Remove(tempAutoCert)
		}
	}

	specMetas := make([]tcb.SpecMeta, len(specs))
	obSummaries := make([]obligationSummary, len(specs))
	contracts := make(map[string]tcb.ContractSummary)
	for i, s := range specs {
		specMetas[i] = s.ToSpecMeta()
		obSummaries[i] = obligationSummary{
			Name:              s.Name,
			Class:             s.Class,
			Fairness:          s.Fairness,
			Declassifications: slices.Clone(s.Declassifications),
		}
		for _, a := range s.Assumptions {
			if a.Kind == tcb.KindAssumeContract || a.Kind == tcb.KindAssumeRelContract {
				contracts[a.Symbol] = tcb.ContractSummary{
					Symbol: a.Symbol,
					Kind:   a.Kind,
					Detail: a.Detail,
				}
			}
		}
		for _, r := range s.RefModels {
			contracts[r.Symbol] = tcb.ContractSummary{
				Symbol: r.Symbol,
				Kind:   tcb.KindRefModel,
				Detail: r.Detail,
			}
		}
	}
	if len(theoremUserAxioms) > 0 {
		var extra []tcb.Entry
		for _, ua := range theoremUserAxioms {
			extra = append(extra, tcb.Entry{
				Kind:   tcb.KindAssume,
				Symbol: ua,
				Detail: "certificate user axiom",
			})
		}
		specMetas = append(specMetas, tcb.SpecMeta{
			Name:        cfg.PkgPath,
			Assumptions: extra,
		})
	}

	manifest := tcb.BuildManifest(cfg.PkgPath, ptrSize, specMetas, depVSums)
	vsum := &tcb.VSum{
		PkgPath:    cfg.PkgPath,
		Contracts:  contracts,
		CertHashes: certHashes,
		Manifest:   manifest,
	}

	var report string
	if cfg.TCBReport {
		report = tcb.FormatReport(manifest)
		if !cfg.JSON {
			fmt.Print(report)
		}
	}

	if cfg.AssumeLock != "" {
		if err := tcb.CheckLock(manifest, cfg.AssumeLock); err != nil {
			emitFailure(cfg, err)
		}
	}

	if cfg.OutVSum != "" {
		if err := tcb.WriteVSum(cfg.OutVSum, vsum); err != nil {
			emitFailure(cfg, err)
		}
	}

	var (
		checkResults    []verifycheck.PropertyResult
		auditResults    []verifycheck.AuditResult
		counterexamples []verifycheck.Counterexample
		warnings        []string
		checkFailed     bool
		checkBounded    bool
		allSkipped      = true
	)
	if (cfg.Mode == "check" || cfg.Mode == "all") && cfg.CheckReportPath != "" {
		creport, err := verifycheck.ReadReport(cfg.CheckReportPath)
		if err != nil {
			emitFailure(cfg, err)
		}
		checkResults = creport.Properties
		auditResults = creport.Audits
		if len(checkResults) == 0 {
			allSkipped = false
		}
		for i := range checkResults {
			pr := &checkResults[i]
			if pr.DirtyGlobals && !cfg.CheckIsolate && !creport.Isolate {
				warnings = append(warnings, fmt.Sprintf("warning: %s mutated package-level global state across schedules; re-run with -check-isolate for full isolation", pr.Name))
			}
			if pr.Status != "skipped" {
				allSkipped = false
			}
			if pr.Status == "bounded_check" || pr.Bounded {
				checkBounded = true
			}
			if pr.Status == "failed" || pr.Counterexample != nil {
				checkFailed = true
				if pr.Counterexample != nil {
					ce := *pr.Counterexample
					if ce.Property == "" {
						ce.Property = pr.Name
					}
					if ce.ReplayHint == "" {
						ce.ReplayHint = "save counterexample JSON and run: go verify -mode=check -replay=<file.json> ."
					}
					pr.Counterexample = &ce
					counterexamples = append(counterexamples, ce)
				}
			}
		}
		for i := range auditResults {
			ar := &auditResults[i]
			switch ar.Status {
			case "failed":
				checkFailed = true
				if ar.Counterexample != nil {
					ce := *ar.Counterexample
					if ce.Property == "" {
						ce.Property = ar.Target
					}
					if ce.ReplayHint == "" {
						ce.ReplayHint = "save counterexample JSON and run: go verify -mode=check -replay=<file.json> ."
					}
					ar.Counterexample = &ce
					counterexamples = append(counterexamples, ce)
				}
			case "inconclusive", "audit_skipped":
				note := ar.Note
				if note == "" {
					note = ar.Status
				}
				warnings = append(warnings, fmt.Sprintf("warning: audit %s (%s) %s: %s", ar.Target, ar.Kind, ar.Status, note))
			}
			if ar.Status != "failed" && ar.Counterexample != nil {
				checkFailed = true
				ce := *ar.Counterexample
				if ce.Property == "" {
					ce.Property = ar.Target
				}
				ar.Counterexample = &ce
				counterexamples = append(counterexamples, ce)
			}
		}
	}

	overallStatus := "ok"
	if cfg.Mode == "check" {
		switch {
		case checkFailed:
			overallStatus = "failed"
		case checkBounded:
			overallStatus = "bounded_check"
		case len(checkResults) > 0 && allSkipped:
			overallStatus = "skipped"
		default:
			overallStatus = "checked"
		}
	} else if checkFailed {
		overallStatus = "failed"
	}

	if cfg.JSON {
		res := result{
			PkgPath:         cfg.PkgPath,
			Mode:            cfg.Mode,
			Status:          overallStatus,
			Obligations:     obSummaries,
			Theorems:        theoremNames,
			AutoStatuses:    autoStatuses,
			CheckResults:    checkResults,
			AuditResults:    auditResults,
			Counterexamples: counterexamples,
			Warnings:        warnings,
			Report:          report,
			VSum:            vsum,
		}
		out, err := json.Marshal(res)
		if err != nil {
			fmt.Fprintf(os.Stderr, "verify: marshal output: %v\n", err)
			os.Exit(1)
		}
		fmt.Printf("%s\n", out)
	} else {
		for _, w := range warnings {
			fmt.Fprintln(os.Stderr, w)
		}
		for _, ar := range auditResults {
			if ar.Status == "failed" && ar.Counterexample == nil {
				fmt.Fprintf(os.Stderr, "FAIL audit %s [%s]: %s\n", ar.Target, ar.Kind, ar.Note)
			}
		}
		for _, ce := range counterexamples {
			fmt.Fprintf(os.Stderr, "FAIL %s [%s]: %s\n", ce.Property, ce.Kind, ce.Message)
			if ce.ReplayHint != "" {
				fmt.Fprintf(os.Stderr, "  replay: %s\n", ce.ReplayHint)
			}
		}
	}
	if overallStatus == "failed" {
		os.Exit(1)
	}
}

// existingCertTheoremNames returns the set of theorem names present in any
// valid pre-existing .vcert file in certPaths, plus whether all pre-existing
// certificate files decoded cleanly.
func existingCertTheoremNames(certPaths []string) (map[string]bool, bool) {
	covered := make(map[string]bool)
	for _, cp := range certPaths {
		data, err := os.ReadFile(cp)
		if err != nil {
			return nil, false
		}
		cert, err := kernel.DecodeCert(data)
		if err != nil {
			return nil, false
		}
		for _, th := range cert.Theorems {
			covered[th.Name] = true
		}
	}
	return covered, true
}
