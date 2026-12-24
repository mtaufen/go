// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package tcb builds, formats, and lock-checks trusted computing base (TCB)
// assumption manifests and verification summaries (.vsum) for cmd/verify.
package tcb

import (
	"bytes"
	"cmp"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"cmd/verify/internal/kernel"
)

// TCB Entry kinds recorded in a Manifest.
const (
	KindAssume            = "Assume"
	KindAssumeContract    = "AssumeContract"
	KindAssumeRelContract = "AssumeRelContract"
	KindDeclassify        = "Declassify"
	KindRefModel          = "RefModel"
	KindFairness          = "Fairness"
	KindNoOOM             = "NoOOM"
	KindPtrSize           = "PtrSize"
	KindOpSemExt          = "OpSemExt"
)

// LowererVersion identifies the Core Go IR lowerer version.
const LowererVersion = "cmd/verify/internal/coreir:v1"

// StandardFoundations lists Lean's standard foundation axioms built into
// cmd/verify/internal/kernel.
var StandardFoundations = []string{"Classical.choice", "Quot.sound", "propext"}

// Entry represents a single tracked assumption or TCB dependency.
type Entry struct {
	Kind   string `json:"kind"`
	Symbol string `json:"symbol"`
	Detail string `json:"detail,omitempty"`
}

// SpecMeta carries the TCB-relevant metadata extracted from a single spec
// obligation without creating an import cycle with elab.
type SpecMeta struct {
	Name              string
	Fairness          string
	Declassifications []string
	Assumptions       []Entry
	RefModels         []Entry
}

// Manifest is the complete, deterministic TCB assumption manifest for a package.
type Manifest struct {
	KernelVersion  string   `json:"kernelVersion"`
	LowererVersion string   `json:"lowererVersion"`
	Foundations    []string `json:"foundations"`
	Entries        []Entry  `json:"entries"`
}

// ContractSummary summarizes a verified or assumed contract exported in a .vsum.
type ContractSummary struct {
	Symbol     string   `json:"symbol"`
	Kind       string   `json:"kind"`
	Qualifiers []string `json:"qualifiers,omitempty"`
	Detail     string   `json:"detail,omitempty"`
}

// VSum is the persisted verification summary written by cmd/verify for a package.
type VSum struct {
	PkgPath    string                     `json:"pkgPath"`
	Contracts  map[string]ContractSummary `json:"contracts,omitempty"`
	CertHashes []string                   `json:"certHashes,omitempty"`
	Manifest   Manifest                   `json:"manifest"`
}

// KernelVersionString returns the version string tying the manifest to the
// current kernel certificate version and built-in foundation hash.
func KernelVersionString() string {
	h := kernel.KernelHash()
	if len(h) > 16 {
		h = h[:16]
	}
	return fmt.Sprintf("cmd/verify/internal/kernel:v%d-%s", kernel.CertVersion, h)
}

func compareEntry(a, b Entry) int {
	if r := cmp.Compare(a.Kind, b.Kind); r != 0 {
		return r
	}
	if r := cmp.Compare(a.Symbol, b.Symbol); r != 0 {
		return r
	}
	return cmp.Compare(a.Detail, b.Detail)
}

func normalizeStrings(in []string) []string {
	if len(in) == 0 {
		return nil
	}
	out := slices.Clone(in)
	slices.Sort(out)
	return slices.Compact(out)
}

func normalizeEntries(in []Entry) []Entry {
	if len(in) == 0 {
		return []Entry{}
	}
	out := slices.Clone(in)
	slices.SortFunc(out, compareEntry)
	return slices.Compact(out)
}

// BuildManifest constructs a deterministic, sorted, deduplicated TCB Manifest
// for pkgPath, transitively collecting all foundations and entries from depVSums.
func BuildManifest(pkgPath string, ptrSize int, specs []SpecMeta, depVSums map[string]*VSum) Manifest {
	foundations := append([]string(nil), StandardFoundations...)
	var entries []Entry

	if ptrSize > 0 {
		entries = append(entries, Entry{
			Kind:   KindPtrSize,
			Symbol: pkgPath,
			Detail: fmt.Sprintf("%d", ptrSize),
		})
	}

	for _, spec := range specs {
		if spec.Fairness != "" && spec.Fairness != "NoFairness" {
			entries = append(entries, Entry{
				Kind:   KindFairness,
				Symbol: spec.Name,
				Detail: spec.Fairness,
			})
		}
		for _, d := range spec.Declassifications {
			entries = append(entries, Entry{
				Kind:   KindDeclassify,
				Symbol: spec.Name,
				Detail: d,
			})
		}
		for _, a := range spec.Assumptions {
			e := a
			if e.Symbol == "" {
				e.Symbol = spec.Name
			}
			entries = append(entries, e)
		}
		for _, r := range spec.RefModels {
			e := r
			if e.Kind == "" {
				e.Kind = KindRefModel
			}
			if e.Symbol == "" {
				e.Symbol = spec.Name
			}
			entries = append(entries, e)
		}
	}

	depKeys := make([]string, 0, len(depVSums))
	for k := range depVSums {
		depKeys = append(depKeys, k)
	}
	slices.Sort(depKeys)
	for _, k := range depKeys {
		dv := depVSums[k]
		if dv == nil {
			continue
		}
		foundations = append(foundations, dv.Manifest.Foundations...)
		entries = append(entries, dv.Manifest.Entries...)
	}

	return Manifest{
		KernelVersion:  KernelVersionString(),
		LowererVersion: LowererVersion,
		Foundations:    normalizeStrings(foundations),
		Entries:        normalizeEntries(entries),
	}
}

// FormatReport renders a deterministic human-readable TCB report for m.
func FormatReport(m Manifest) string {
	var b strings.Builder
	fmt.Fprintf(&b, "TCB Report\n")
	fmt.Fprintf(&b, "  KernelVersion:  %s\n", m.KernelVersion)
	fmt.Fprintf(&b, "  LowererVersion: %s\n", m.LowererVersion)
	foundations := normalizeStrings(m.Foundations)
	fmt.Fprintf(&b, "  Foundations:    %s\n", strings.Join(foundations, ", "))
	entries := normalizeEntries(m.Entries)
	fmt.Fprintf(&b, "  Entries (%d):\n", len(entries))
	if len(entries) == 0 {
		fmt.Fprintf(&b, "    (none)\n")
		return b.String()
	}
	for _, e := range entries {
		if e.Detail != "" {
			fmt.Fprintf(&b, "    - [%s] %s: %s\n", e.Kind, e.Symbol, e.Detail)
		} else {
			fmt.Fprintf(&b, "    - [%s] %s\n", e.Kind, e.Symbol)
		}
	}
	return b.String()
}

// WriteLock writes m to lockPath as deterministic indented JSON.
func WriteLock(m Manifest, lockPath string) error {
	m.Foundations = normalizeStrings(m.Foundations)
	m.Entries = normalizeEntries(m.Entries)
	if err := os.MkdirAll(filepath.Dir(lockPath), 0o777); err != nil {
		return fmt.Errorf("tcb: mkdir for lock %s: %w", lockPath, err)
	}
	data, err := json.MarshalIndent(m, "", "  ")
	if err != nil {
		return fmt.Errorf("tcb: marshal lock: %w", err)
	}
	data = append(data, '\n')
	if err := os.WriteFile(lockPath, data, 0o666); err != nil {
		return fmt.Errorf("tcb: write lock %s: %w", lockPath, err)
	}
	return nil
}

// ReadVSum strictly decodes a .vsum file.
func ReadVSum(path string) (*VSum, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("tcb: read vsum %s: %w", path, err)
	}
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	var v VSum
	if err := dec.Decode(&v); err != nil {
		return nil, fmt.Errorf("tcb: decode vsum %s: %w", path, err)
	}
	if err := dec.Decode(&struct{}{}); err != io.EOF {
		return nil, fmt.Errorf("tcb: decode vsum %s: trailing data", path)
	}
	return &v, nil
}

// WriteVSum writes v to path as deterministic indented JSON.
func WriteVSum(path string, v *VSum) error {
	if err := os.MkdirAll(filepath.Dir(path), 0o777); err != nil {
		return fmt.Errorf("tcb: mkdir for vsum %s: %w", path, err)
	}
	data, err := json.MarshalIndent(v, "", "  ")
	if err != nil {
		return fmt.Errorf("tcb: marshal vsum: %w", err)
	}
	data = append(data, '\n')
	if err := os.WriteFile(path, data, 0o666); err != nil {
		return fmt.Errorf("tcb: write vsum %s: %w", path, err)
	}
	return nil
}

func formatEntryKey(e Entry) string {
	if e.Detail != "" {
		return fmt.Sprintf("%s %s (%s)", e.Kind, e.Symbol, e.Detail)
	}
	return fmt.Sprintf("%s %s", e.Kind, e.Symbol)
}

// CheckLock compares m against the JSON Manifest stored at lockPath and returns
// an error listing every added, removed, or changed difference on mismatch.
func CheckLock(m Manifest, lockPath string) error {
	data, err := os.ReadFile(lockPath)
	if err != nil {
		return fmt.Errorf("tcb: read assume-lock %s: %w", lockPath, err)
	}
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	var lock Manifest
	if err := dec.Decode(&lock); err != nil {
		return fmt.Errorf("tcb: decode assume-lock %s: %w", lockPath, err)
	}
	if err := dec.Decode(&struct{}{}); err != io.EOF {
		return fmt.Errorf("tcb: decode assume-lock %s: trailing data", lockPath)
	}

	var diffs []string
	if lock.KernelVersion != m.KernelVersion {
		diffs = append(diffs, fmt.Sprintf("  changed KernelVersion: %q -> %q", lock.KernelVersion, m.KernelVersion))
	}
	if lock.LowererVersion != m.LowererVersion {
		diffs = append(diffs, fmt.Sprintf("  changed LowererVersion: %q -> %q", lock.LowererVersion, m.LowererVersion))
	}

	lockF := normalizeStrings(lock.Foundations)
	actF := normalizeStrings(m.Foundations)
	lockFSet := make(map[string]bool, len(lockF))
	for _, f := range lockF {
		lockFSet[f] = true
	}
	actFSet := make(map[string]bool, len(actF))
	for _, f := range actF {
		actFSet[f] = true
	}
	for _, f := range actF {
		if !lockFSet[f] {
			diffs = append(diffs, fmt.Sprintf("  added foundation: %s", f))
		}
	}
	for _, f := range lockF {
		if !actFSet[f] {
			diffs = append(diffs, fmt.Sprintf("  removed foundation: %s", f))
		}
	}

	// Compute entry diffs: remove exact matches first, then pair single
	// remaining entries sharing (Kind, Symbol) as "changed".
	lockEntries := normalizeEntries(lock.Entries)
	actEntries := normalizeEntries(m.Entries)

	lockSet := make(map[Entry]bool, len(lockEntries))
	for _, e := range lockEntries {
		lockSet[e] = true
	}
	actSet := make(map[Entry]bool, len(actEntries))
	for _, e := range actEntries {
		actSet[e] = true
	}

	type entryID struct {
		kind   string
		symbol string
	}
	remLock := make(map[entryID][]Entry)
	remAct := make(map[entryID][]Entry)
	for _, e := range lockEntries {
		if !actSet[e] {
			id := entryID{e.Kind, e.Symbol}
			remLock[id] = append(remLock[id], e)
		}
	}
	for _, e := range actEntries {
		if !lockSet[e] {
			id := entryID{e.Kind, e.Symbol}
			remAct[id] = append(remAct[id], e)
		}
	}

	seenIDs := make(map[entryID]bool)
	var ids []entryID
	for id := range remLock {
		if !seenIDs[id] {
			seenIDs[id] = true
			ids = append(ids, id)
		}
	}
	for id := range remAct {
		if !seenIDs[id] {
			seenIDs[id] = true
			ids = append(ids, id)
		}
	}
	slices.SortFunc(ids, func(a, b entryID) int {
		if r := cmp.Compare(a.kind, b.kind); r != 0 {
			return r
		}
		return cmp.Compare(a.symbol, b.symbol)
	})

	for _, id := range ids {
		ls := remLock[id]
		as := remAct[id]
		pairs := min(len(ls), len(as))
		for i := range pairs {
			diffs = append(diffs, fmt.Sprintf("  changed: %s %s (%q -> %q)", id.kind, id.symbol, ls[i].Detail, as[i].Detail))
		}
		for _, e := range ls[pairs:] {
			diffs = append(diffs, fmt.Sprintf("  removed: %s", formatEntryKey(e)))
		}
		for _, e := range as[pairs:] {
			diffs = append(diffs, fmt.Sprintf("  added: %s", formatEntryKey(e)))
		}
	}

	if len(diffs) == 0 {
		return nil
	}
	return fmt.Errorf("tcb: assume-lock mismatch against %s:\n%s", lockPath, strings.Join(diffs, "\n"))
}
