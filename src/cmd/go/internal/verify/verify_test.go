// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package verify

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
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
		if opts.RunPattern != "" || opts.JSON || opts.TCBReport || opts.AssumeLock != "" || opts.GenCerts || !opts.Auto || opts.SMT != "" || len(opts.Include) != 0 {
			t.Errorf("unexpected defaults: %+v", opts)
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
			"-auto=false",
			"-smt=cvc5",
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
		if opts.Auto {
			t.Errorf("Auto = true, want false")
		}
		if opts.SMT != "cvc5" {
			t.Errorf("SMT = %q, want cvc5", opts.SMT)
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

func TestCheckPackageVerifiable(t *testing.T) {
	tests := []struct {
		name    string
		pkg     *load.Package
		wantErr string
	}{
		{
			name: "pure Go",
			pkg: &load.Package{
				PackagePublic: load.PackagePublic{
					ImportPath: "example.com/pure",
					GoFiles:    []string{"pure.go"},
				},
			},
		},
		{
			name: "no Go files",
			pkg: &load.Package{
				PackagePublic: load.PackagePublic{
					ImportPath: "example.com/empty",
					Dir:        "/tmp/empty",
				},
			},
			wantErr: "no Go files",
		},
		{
			name: "cgo only",
			pkg: &load.Package{
				PackagePublic: load.PackagePublic{
					ImportPath: "example.com/cgoonly",
					CgoFiles:   []string{"cgo.go"},
				},
			},
			wantErr: "cgo is not supported",
		},
		{
			name: "mixed Go and cgo",
			pkg: &load.Package{
				PackagePublic: load.PackagePublic{
					ImportPath: "example.com/mixed",
					GoFiles:    []string{"pure.go"},
					CgoFiles:   []string{"cgo.go"},
				},
			},
			wantErr: "cgo is not supported",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			err := checkPackageVerifiable(tc.pkg)
			if tc.wantErr == "" {
				if err != nil {
					t.Fatalf("unexpected error: %v", err)
				}
				return
			}
			if err == nil {
				t.Fatalf("expected error containing %q, got nil", tc.wantErr)
			}
			if !strings.Contains(err.Error(), tc.wantErr) {
				t.Fatalf("error %q does not contain %q", err.Error(), tc.wantErr)
			}
		})
	}
}

func TestVerifyCacheHitCopiesOutVSum(t *testing.T) {
	t.Setenv("GOCACHE", t.TempDir())

	srcDir := t.TempDir()
	src := "package sample\n\nfunc F() int { return 1 }\n"
	if err := os.WriteFile(filepath.Join(srcDir, "sample.go"), []byte(src), 0o644); err != nil {
		t.Fatalf("WriteFile sample.go: %v", err)
	}

	pkg := &load.Package{
		PackagePublic: load.PackagePublic{
			ImportPath: "example.com/sample",
			Dir:        srcDir,
			GoFiles:    []string{"sample.go"},
		},
	}

	out1 := filepath.Join(t.TempDir(), "run1", "out.vsum")
	b1 := work.NewBuilder(t.TempDir(), func() string { return "" })
	defer b1.Close()
	a1 := b1.VerifyAction(pkg, work.VerifyOptions{Mode: "prove", OutVSum: out1})
	b1.Do(context.Background(), a1)
	if a1.Failed != nil {
		t.Fatalf("first verify action failed")
	}
	wantBytes, err := os.ReadFile(out1)
	if err != nil {
		t.Fatalf("ReadFile out1: %v", err)
	}
	if len(wantBytes) == 0 {
		t.Fatalf("expected non-empty vsum from first run")
	}

	// Second run uses a fresh Builder and a different explicit OutVSum path
	// whose parent directory does not exist yet; must hit cache and copy.
	out2 := filepath.Join(t.TempDir(), "nested", "run2", "out.vsum")
	b2 := work.NewBuilder(t.TempDir(), func() string { return "" })
	defer b2.Close()
	a2 := b2.VerifyAction(pkg, work.VerifyOptions{Mode: "prove", OutVSum: out2})
	b2.Do(context.Background(), a2)
	if a2.Failed != nil {
		t.Fatalf("second verify action failed")
	}
	if a2.BuiltTarget() != out2 {
		t.Fatalf("a2.BuiltTarget() = %q, want %q", a2.BuiltTarget(), out2)
	}
	gotBytes, err := os.ReadFile(out2)
	if err != nil {
		t.Fatalf("ReadFile out2 after cache hit: %v", err)
	}
	if !bytes.Equal(gotBytes, wantBytes) {
		t.Fatalf("cached out2 mismatch:\n got: %s\nwant: %s", gotBytes, wantBytes)
	}
}

func TestStripProofFilesCompiledAndDeps(t *testing.T) {
	dep := &load.Package{
		PackagePublic: load.PackagePublic{
			ImportPath:      "example.com/dep",
			GoFiles:         []string{"dep.go", "dep_proof.go"},
			CompiledGoFiles: []string{"/cache/dep.go", "/cache/dep_proof.go"},
			TestGoFiles:     []string{"dep_test.go", "dep_proof.go"},
		},
	}
	root := &load.Package{
		PackagePublic: load.PackagePublic{
			ImportPath:      "example.com/root",
			GoFiles:         []string{"root.go", "root_proof.go"},
			CompiledGoFiles: []string{"/cache/root.go", "/cache/root_proof.go"},
			XTestGoFiles:    []string{"root_xtest.go", "root_xtest_proof.go"},
		},
	}
	root.Internal.Imports = []*load.Package{dep}

	stripProofFiles(root)

	if !slices.Equal(root.GoFiles, []string{"root.go"}) {
		t.Errorf("root.GoFiles = %v, want [root.go]", root.GoFiles)
	}
	if !slices.Equal(root.CompiledGoFiles, []string{"/cache/root.go"}) {
		t.Errorf("root.CompiledGoFiles = %v, want [/cache/root.go]", root.CompiledGoFiles)
	}
	if !slices.Equal(root.XTestGoFiles, []string{"root_xtest.go"}) {
		t.Errorf("root.XTestGoFiles = %v, want [root_xtest.go]", root.XTestGoFiles)
	}
	if !slices.Equal(dep.GoFiles, []string{"dep.go"}) {
		t.Errorf("dep.GoFiles = %v, want [dep.go]", dep.GoFiles)
	}
	if !slices.Equal(dep.CompiledGoFiles, []string{"/cache/dep.go"}) {
		t.Errorf("dep.CompiledGoFiles = %v, want [/cache/dep.go]", dep.CompiledGoFiles)
	}
	if !slices.Equal(dep.TestGoFiles, []string{"dep_test.go"}) {
		t.Errorf("dep.TestGoFiles = %v, want [dep_test.go]", dep.TestGoFiles)
	}
}
