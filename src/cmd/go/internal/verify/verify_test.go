// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package verify

import (
	"encoding/json"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"testing"

	"cmd/go/internal/load"
	"cmd/go/internal/work"
)

func TestParseFlags(t *testing.T) {
	t.Run("defaults", func(t *testing.T) {
		opts, pkgs, err := parseFlags([]string{"./..."})
		if err != nil {
			t.Fatalf("parseFlags defaults: %v", err)
		}
		if opts.Mode != "all" {
			t.Errorf("Mode = %q, want %q", opts.Mode, "all")
		}
		if opts.RunPattern != "" || opts.JSON || opts.TCBReport || opts.AssumeLock != "" || opts.GenCerts || len(opts.Include) != 0 {
			t.Errorf("unexpected non-zero defaults: %+v", opts)
		}
		if !slices.Equal(pkgs, []string{"./..."}) {
			t.Errorf("pkgs = %v, want [./...]", pkgs)
		}
	})

	t.Run("all flags", func(t *testing.T) {
		args := []string{
			"-mode=prove",
			"-run=^PropSafe",
			"-json",
			"-tcb-report",
			"-assume-lock=verify.assumptions.lock",
			"-verify-include=example.com/a, example.com/b",
			"-gen-certs",
			"example.com/target",
		}
		opts, pkgs, err := parseFlags(args)
		if err != nil {
			t.Fatalf("parseFlags all flags: %v", err)
		}
		if opts.Mode != "prove" {
			t.Errorf("Mode = %q, want prove", opts.Mode)
		}
		if opts.RunPattern != "^PropSafe" {
			t.Errorf("RunPattern = %q, want ^PropSafe", opts.RunPattern)
		}
		if !opts.JSON {
			t.Errorf("JSON = false, want true")
		}
		if !opts.TCBReport {
			t.Errorf("TCBReport = false, want true")
		}
		if opts.AssumeLock != "verify.assumptions.lock" {
			t.Errorf("AssumeLock = %q, want verify.assumptions.lock", opts.AssumeLock)
		}
		wantInc := []string{"example.com/a", "example.com/b"}
		if !slices.Equal(opts.Include, wantInc) {
			t.Errorf("Include = %v, want %v", opts.Include, wantInc)
		}
		if !opts.GenCerts {
			t.Errorf("GenCerts = false, want true")
		}
		if !slices.Equal(pkgs, []string{"example.com/target"}) {
			t.Errorf("pkgs = %v, want [example.com/target]", pkgs)
		}
	})

	t.Run("check mode", func(t *testing.T) {
		opts, _, err := parseFlags([]string{"-mode=check"})
		if err != nil {
			t.Fatalf("parseFlags check: %v", err)
		}
		if opts.Mode != "check" {
			t.Errorf("Mode = %q, want check", opts.Mode)
		}
	})

	t.Run("invalid mode", func(t *testing.T) {
		if _, _, err := parseFlags([]string{"-mode=invalid"}); err == nil {
			t.Fatal("expected error for invalid -mode, got nil")
		}
	})

	t.Run("invalid run regexp", func(t *testing.T) {
		if _, _, err := parseFlags([]string{"-run=[unclosed"}); err == nil {
			t.Fatal("expected error for invalid -run regexp, got nil")
		}
	})

	t.Run("repeated verify-include", func(t *testing.T) {
		opts, _, err := parseFlags([]string{"-verify-include=example.com/a", "-verify-include=example.com/b,example.com/c"})
		if err != nil {
			t.Fatalf("parseFlags repeated include: %v", err)
		}
		want := []string{"example.com/a", "example.com/b", "example.com/c"}
		if !slices.Equal(opts.Include, want) {
			t.Errorf("Include = %v, want %v", opts.Include, want)
		}
	})
}

func TestConfigJSONRoundTrip(t *testing.T) {
	want := work.VerifyConfig{
		PkgPath:         "example.com/target",
		Mode:            "prove",
		RunPattern:      "^Prop.*",
		VIRPath:         "/tmp/work/target.vir",
		TransparentVIRs: map[string]string{"example.com/helper": "/tmp/work/helper.vir"},
		DepVSums:        map[string]string{"example.com/opaque": "/tmp/work/opaque.vsum"},
		CertPaths:       []string{"/tmp/certs/prop.cert"},
		GenCerts:        true,
		AssumeLock:      "verify.assumptions.lock",
		TCBReport:       true,
		JSON:            true,
		OutVSum:         "/tmp/work/target.vsum",
	}

	data, err := json.Marshal(want)
	if err != nil {
		t.Fatalf("json.Marshal: %v", err)
	}

	var raw map[string]any
	if err := json.Unmarshal(data, &raw); err != nil {
		t.Fatalf("json.Unmarshal raw: %v", err)
	}
	for _, key := range []string{
		"PkgPath", "Mode", "RunPattern", "VIRPath", "TransparentVIRs",
		"DepVSums", "CertPaths", "GenCerts", "AssumeLock", "TCBReport",
		"JSON", "OutVSum",
	} {
		if _, ok := raw[key]; !ok {
			t.Errorf("missing expected JSON key %q in %s", key, data)
		}
	}

	var got work.VerifyConfig
	if err := json.Unmarshal(data, &got); err != nil {
		t.Fatalf("json.Unmarshal VerifyConfig: %v", err)
	}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("round-trip mismatch:\n got: %+v\nwant: %+v", got, want)
	}
}

func collectVerifyIRPackages(root *work.Action) []string {
	seen := make(map[*work.Action]bool)
	var pkgs []string
	var walk func(a *work.Action)
	walk = func(a *work.Action) {
		if a == nil || seen[a] {
			return
		}
		seen[a] = true
		if a.Mode == "verifyir" && a.Package != nil {
			pkgs = append(pkgs, a.Package.ImportPath)
		}
		for _, d := range a.Deps {
			walk(d)
		}
	}
	walk(root)
	slices.Sort(pkgs)
	return pkgs
}

func TestVerifyActionOpaqueByDefault(t *testing.T) {
	newGraph := func() (target *load.Package) {
		rt := &load.Package{PackagePublic: load.PackagePublic{ImportPath: "runtime", Standard: true}}
		opaque := &load.Package{
			PackagePublic: load.PackagePublic{ImportPath: "example.com/opaque"},
		}
		opaque.Internal.Imports = []*load.Package{rt}
		included := &load.Package{
			PackagePublic: load.PackagePublic{ImportPath: "example.com/included"},
		}
		included.Internal.Imports = []*load.Package{rt}
		target = &load.Package{
			PackagePublic: load.PackagePublic{ImportPath: "example.com/target"},
		}
		target.Internal.Imports = []*load.Package{rt, opaque, included}
		return target
	}

	t.Run("default opaque deps", func(t *testing.T) {
		b := work.NewBuilder(t.TempDir(), func() string { return "" })
		target := newGraph()
		a := b.VerifyAction(target, work.VerifyOptions{Mode: "prove"})
		if a.Mode != "verify" {
			t.Fatalf("root Mode = %q, want verify", a.Mode)
		}
		got := collectVerifyIRPackages(a)
		want := []string{"example.com/target"}
		if !slices.Equal(got, want) {
			t.Errorf("verifyir packages = %v, want %v", got, want)
		}
	})

	t.Run("explicit verify-include", func(t *testing.T) {
		b := work.NewBuilder(t.TempDir(), func() string { return "" })
		target := newGraph()
		a := b.VerifyAction(target, work.VerifyOptions{
			Mode:    "prove",
			Include: []string{"example.com/included"},
		})
		got := collectVerifyIRPackages(a)
		want := []string{"example.com/included", "example.com/target"}
		if !slices.Equal(got, want) {
			t.Errorf("verifyir packages = %v, want %v", got, want)
		}
	})
}

func TestVerifyActionTransparentMarker(t *testing.T) {
	dir := t.TempDir()
	src := `package target

import verify "github.com/mtaufen/go-verify"

func init() {
	verify.Transparent("example.com/marked")
}
`
	if err := os.WriteFile(filepath.Join(dir, "target.go"), []byte(src), 0o644); err != nil {
		t.Fatalf("WriteFile: %v", err)
	}

	rt := &load.Package{PackagePublic: load.PackagePublic{ImportPath: "runtime", Standard: true}}
	opaque := &load.Package{PackagePublic: load.PackagePublic{ImportPath: "example.com/opaque"}}
	opaque.Internal.Imports = []*load.Package{rt}
	marked := &load.Package{PackagePublic: load.PackagePublic{ImportPath: "example.com/marked"}}
	marked.Internal.Imports = []*load.Package{rt}
	target := &load.Package{
		PackagePublic: load.PackagePublic{
			ImportPath: "example.com/target",
			Dir:        dir,
			GoFiles:    []string{"target.go"},
		},
	}
	target.Internal.Imports = []*load.Package{rt, opaque, marked}

	b := work.NewBuilder(t.TempDir(), func() string { return "" })
	a := b.VerifyAction(target, work.VerifyOptions{Mode: "prove"})
	got := collectVerifyIRPackages(a)
	want := []string{"example.com/marked", "example.com/target"}
	if !slices.Equal(got, want) {
		t.Errorf("verifyir packages = %v, want %v", got, want)
	}
}
