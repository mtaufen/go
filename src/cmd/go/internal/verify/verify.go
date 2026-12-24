// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package verify implements the “go verify” command.
package verify

import (
	"context"
	"errors"
	"flag"
	"fmt"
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
	UsageLine: "go verify [build flags] [-mode=prove|check|all] [-run=Regexp] [-json] [-tcb-report] [-assume-lock=file] [-verify-include=pkg,...] [-gen-certs] [packages]",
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

For more about specifying packages, see 'go help packages'.
	`,
}

var (
	verifyMode       string
	verifyRun        string
	verifyJSON       bool
	verifyTCBReport  bool
	verifyAssumeLock string
	verifyInclude    includeFlag
	verifyGenCerts   bool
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
		Mode:       verifyMode,
		RunPattern: verifyRun,
		JSON:       verifyJSON,
		TCBReport:  verifyTCBReport,
		AssumeLock: verifyAssumeLock,
		Include:    slices.Clone(verifyInclude),
		GenCerts:   verifyGenCerts,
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
	for _, p := range pkgs {
		if err := checkPackageVerifiable(p); err != nil {
			base.Errorf("%v", err)
			continue
		}
		root.Deps = append(root.Deps, b.VerifyAction(p, opts))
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
