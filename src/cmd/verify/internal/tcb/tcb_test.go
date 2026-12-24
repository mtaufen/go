// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package tcb

import (
	"encoding/json"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func TestBuildManifestTransitiveAndFoundations(t *testing.T) {
	dep := &VSum{
		PkgPath: "example.com/dep",
		Manifest: Manifest{
			KernelVersion:  "v1",
			LowererVersion: "v1",
			Foundations:    []string{"propext", "Quot.sound", "Classical.choice"},
			Entries: []Entry{
				{Kind: KindAssume, Symbol: "example.com/dep.Helper", Detail: "x > 0"},
				{Kind: KindAssumeContract, Symbol: "example.com/dep.Ext", Detail: "pure"},
				{Kind: KindPtrSize, Symbol: "example.com/dep", Detail: "8"},
			},
		},
	}

	specs := []SpecMeta{
		{
			Name:              "VerifyNonInterference",
			Fairness:          "WeakFair",
			Declassifications: []string{"publicLen"},
			Assumptions: []Entry{
				{Kind: KindAssume, Symbol: "VerifyNonInterference", Detail: "n >= 0"},
				// Duplicate of transitive entry should be deduplicated.
				{Kind: KindAssume, Symbol: "example.com/dep.Helper", Detail: "x > 0"},
			},
			RefModels: []Entry{
				{Kind: KindRefModel, Symbol: "example.com/app.Fast", Detail: "example.com/app.Spec"},
			},
		},
	}

	m := BuildManifest("example.com/app", 8, specs, map[string]*VSum{
		"example.com/dep": dep,
	})

	if m.KernelVersion == "" {
		t.Error("expected non-empty KernelVersion")
	}
	if m.LowererVersion == "" {
		t.Error("expected non-empty LowererVersion")
	}

	for _, want := range []string{"propext", "Quot.sound", "Classical.choice"} {
		if !slices.Contains(m.Foundations, want) {
			t.Errorf("Foundations = %v, missing %q", m.Foundations, want)
		}
	}

	wantEntries := []Entry{
		{Kind: KindAssume, Symbol: "VerifyNonInterference", Detail: "n >= 0"},
		{Kind: KindAssume, Symbol: "example.com/dep.Helper", Detail: "x > 0"},
		{Kind: KindAssumeContract, Symbol: "example.com/dep.Ext", Detail: "pure"},
		{Kind: KindDeclassify, Symbol: "VerifyNonInterference", Detail: "publicLen"},
		{Kind: KindFairness, Symbol: "VerifyNonInterference", Detail: "WeakFair"},
		{Kind: KindPtrSize, Symbol: "example.com/app", Detail: "8"},
		{Kind: KindPtrSize, Symbol: "example.com/dep", Detail: "8"},
		{Kind: KindRefModel, Symbol: "example.com/app.Fast", Detail: "example.com/app.Spec"},
	}
	for _, we := range wantEntries {
		if !slices.Contains(m.Entries, we) {
			t.Errorf("missing expected entry %+v in %+v", we, m.Entries)
		}
	}

	// Ensure deduplication.
	count := 0
	for _, e := range m.Entries {
		if e.Kind == KindAssume && e.Symbol == "example.com/dep.Helper" && e.Detail == "x > 0" {
			count++
		}
	}
	if count != 1 {
		t.Errorf("duplicate transitive entry count = %d, want 1", count)
	}

	report := FormatReport(m)
	for _, sub := range []string{"KernelVersion", "LowererVersion", "propext", "Quot.sound", "Classical.choice", "Assume", "Declassify", "AssumeContract", "Fairness", "RefModel", "PtrSize"} {
		if !strings.Contains(report, sub) {
			t.Errorf("FormatReport missing %q:\n%s", sub, report)
		}
	}
}

func TestCheckLockDiffs(t *testing.T) {
	base := BuildManifest("example.com/app", 8, []SpecMeta{
		{
			Name:              "VerifyMain",
			Fairness:          "WeakFair",
			Declassifications: []string{"len(out)"},
			Assumptions: []Entry{
				{Kind: KindAssume, Symbol: "VerifyMain", Detail: "x >= 0"},
				{Kind: KindAssumeContract, Symbol: "example.com/ext.F", Detail: "pure"},
			},
		},
	}, nil)

	lockPath := filepath.Join(t.TempDir(), "verify.assumptions.lock")
	data, err := json.MarshalIndent(base, "", "  ")
	if err != nil {
		t.Fatalf("MarshalIndent: %v", err)
	}
	if err := os.WriteFile(lockPath, data, 0o644); err != nil {
		t.Fatalf("WriteFile lock: %v", err)
	}

	// Exact match succeeds.
	if err := CheckLock(base, lockPath); err != nil {
		t.Fatalf("CheckLock identical manifest failed: %v", err)
	}

	cases := []struct {
		name     string
		mutate   func(m Manifest) Manifest
		wantSubs []string
	}{
		{
			name: "added Assume",
			mutate: func(m Manifest) Manifest {
				m.Entries = append(slices.Clone(m.Entries), Entry{Kind: KindAssume, Symbol: "VerifyMain", Detail: "y != 0"})
				return m
			},
			wantSubs: []string{"added", KindAssume, "y != 0"},
		},
		{
			name: "removed Declassify",
			mutate: func(m Manifest) Manifest {
				out := make([]Entry, 0, len(m.Entries))
				for _, e := range m.Entries {
					if e.Kind != KindDeclassify {
						out = append(out, e)
					}
				}
				m.Entries = out
				return m
			},
			wantSubs: []string{"removed", KindDeclassify, "len(out)"},
		},
		{
			name: "altered AssumeContract",
			mutate: func(m Manifest) Manifest {
				out := slices.Clone(m.Entries)
				for i := range out {
					if out[i].Kind == KindAssumeContract {
						out[i].Detail = "mutates(0)"
					}
				}
				m.Entries = out
				return m
			},
			wantSubs: []string{"changed", KindAssumeContract, "pure", "mutates(0)"},
		},
		{
			name: "altered Fairness",
			mutate: func(m Manifest) Manifest {
				out := slices.Clone(m.Entries)
				for i := range out {
					if out[i].Kind == KindFairness {
						out[i].Detail = "StrongFair"
					}
				}
				m.Entries = out
				return m
			},
			wantSubs: []string{"changed", KindFairness, "WeakFair", "StrongFair"},
		},
		{
			name: "added OpSemExt",
			mutate: func(m Manifest) Manifest {
				m.Entries = append(slices.Clone(m.Entries), Entry{Kind: KindOpSemExt, Symbol: "custom", Detail: "ext1"})
				return m
			},
			wantSubs: []string{"added", KindOpSemExt, "custom"},
		},
		{
			name: "removed NoOOM or altered PtrSize",
			mutate: func(m Manifest) Manifest {
				out := slices.Clone(m.Entries)
				for i := range out {
					if out[i].Kind == KindPtrSize {
						out[i].Detail = "4"
					}
				}
				m.Entries = out
				return m
			},
			wantSubs: []string{"changed", KindPtrSize, "8", "4"},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			mut := tc.mutate(base)
			err := CheckLock(mut, lockPath)
			if err == nil {
				t.Fatalf("CheckLock unexpectedly passed for %s", tc.name)
			}
			msg := err.Error()
			for _, sub := range tc.wantSubs {
				if !strings.Contains(msg, sub) {
					t.Errorf("CheckLock error missing %q:\n%s", sub, msg)
				}
			}
		})
	}
}
