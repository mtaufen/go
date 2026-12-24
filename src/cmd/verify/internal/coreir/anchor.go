// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package coreir

import (
	"fmt"
	"sort"
	"strings"
)

// AnchorKey identifies a proof anchor purely by package, function symbol,
// structural node kind, optional name/parent path, and 0-based structural index.
// Line numbers are never used.
type AnchorKey struct {
	PkgPath string
	FuncSym string
	Kind    string // "loop", "label", or "call"
	Name    string // label name, call name (e.g. "mu.Lock"), or optional parent path / label for loops
	Index   int
}

// AnchorTarget is the resolved deterministic structural path for an AnchorKey.
type AnchorTarget struct {
	Path     string
	NodeKind string
}

// AnchorMismatchError reports that an AnchorKey could not be resolved against
// the lowered program structure, listing the missing index/name, actual count,
// and available anchors of that kind. Never references source line numbers.
type AnchorMismatchError struct {
	Key           AnchorKey
	MissingIndex  int
	ActualCount   int
	Available     []string
	Reason        string
	availableKind string // overrides Key.Kind when listing non-anchor entries (e.g. "func")
}

func (e *AnchorMismatchError) Error() string {
	var b strings.Builder
	fmt.Fprintf(&b, "coreir: anchor mismatch in %s: ", e.Key.FuncSym)
	if e.Reason != "" {
		b.WriteString(e.Reason)
	} else {
		fmt.Fprintf(&b, "missing %s", formatAnchorKey(e.Key))
	}
	if e.Reason == "" && (e.Key.Kind == "loop" || e.Key.Kind == "call") {
		fmt.Fprintf(&b, " (actual count: %d)", e.ActualCount)
	}
	label := e.availableKind
	if label == "" && e.Reason == "" {
		label = e.Key.Kind
	}
	if label != "" {
		if len(e.Available) > 0 {
			fmt.Fprintf(&b, "; available %ss: [%s]", label, strings.Join(e.Available, ", "))
		} else {
			fmt.Fprintf(&b, "; available %ss: []", label)
		}
	}
	return b.String()
}

func formatAnchorKey(k AnchorKey) string {
	switch k.Kind {
	case "loop":
		if k.Name != "" {
			return fmt.Sprintf("%s/loop[%d]", k.Name, k.Index)
		}
		return fmt.Sprintf("loop[%d]", k.Index)
	case "label":
		return fmt.Sprintf("label[%s]", k.Name)
	case "call":
		return fmt.Sprintf("call[%s][%d]", k.Name, k.Index)
	default:
		return fmt.Sprintf("%s[%s][%d]", k.Kind, k.Name, k.Index)
	}
}

type anchorEntry struct {
	kind     string // "loop", "label", "call"
	name     string // call name or label name
	index    int
	parent   string // enclosing loop scope path ("" for function top level)
	path     string
	nodeKind string
}

type loopScope struct {
	path      string
	loopCount int
	callCount map[string]int
}

type anchorBuilder struct {
	fn     *Func
	scopes []loopScope
}

func newAnchorBuilder(fn *Func) *anchorBuilder {
	return &anchorBuilder{
		fn: fn,
		scopes: []loopScope{
			{path: "", callCount: make(map[string]int)},
		},
	}
}

func (ab *anchorBuilder) curScope() *loopScope {
	return &ab.scopes[len(ab.scopes)-1]
}

func (ab *anchorBuilder) enterLoop(kind StmtKind, label string) (int, string) {
	sc := ab.curScope()
	idx := sc.loopCount
	sc.loopCount++

	var path string
	if sc.path == "" {
		path = fmt.Sprintf("loop[%d]", idx)
	} else {
		path = fmt.Sprintf("%s/loop[%d]", sc.path, idx)
	}

	nodeKind := "for"
	if kind == StmtRange {
		nodeKind = "range"
	}

	target := AnchorTarget{Path: path, NodeKind: nodeKind}
	ab.fn.Anchors[path] = target
	ab.fn.anchorOrder = append(ab.fn.anchorOrder, anchorEntry{
		kind:     "loop",
		name:     label,
		index:    idx,
		parent:   sc.path,
		path:     path,
		nodeKind: nodeKind,
	})

	ab.scopes = append(ab.scopes, loopScope{
		path:      path,
		callCount: make(map[string]int),
	})
	return idx, path
}

func (ab *anchorBuilder) exitLoop() {
	if len(ab.scopes) > 1 {
		ab.scopes = ab.scopes[:len(ab.scopes)-1]
	}
}

func (ab *anchorBuilder) recordLabel(name string) string {
	if name == "" {
		return ""
	}
	path := fmt.Sprintf("label[%s]", name)
	target := AnchorTarget{Path: path, NodeKind: "label"}
	ab.fn.Anchors[path] = target
	ab.fn.anchorOrder = append(ab.fn.anchorOrder, anchorEntry{
		kind:     "label",
		name:     name,
		parent:   ab.curScope().path,
		path:     path,
		nodeKind: "label",
	})
	return path
}

func (ab *anchorBuilder) recordCall(name string) string {
	if ab == nil || name == "" {
		return ""
	}
	sc := ab.curScope()
	idx := sc.callCount[name]
	sc.callCount[name] = idx + 1

	var path string
	if sc.path == "" {
		path = fmt.Sprintf("call[%s][%d]", name, idx)
	} else {
		path = fmt.Sprintf("%s/call[%s][%d]", sc.path, name, idx)
	}
	target := AnchorTarget{Path: path, NodeKind: "call"}
	ab.fn.Anchors[path] = target
	ab.fn.anchorOrder = append(ab.fn.anchorOrder, anchorEntry{
		kind:     "call",
		name:     name,
		index:    idx,
		parent:   sc.path,
		path:     path,
		nodeKind: "call",
	})
	return path
}

// ResolveAnchor resolves key against prog strictly using structural paths.
// When key cannot be resolved, it returns an *AnchorMismatchError containing
// the missing index, actual count, and available anchors of that kind.
func ResolveAnchor(prog *Program, key AnchorKey) (AnchorTarget, error) {
	if prog == nil {
		return AnchorTarget{}, &AnchorMismatchError{
			Key:          key,
			MissingIndex: key.Index,
			Reason:       "program is nil",
		}
	}
	if key.PkgPath != "" && key.PkgPath != prog.PkgPath {
		return AnchorTarget{}, &AnchorMismatchError{
			Key:          key,
			MissingIndex: key.Index,
			Reason:       fmt.Sprintf("package mismatch: key wants %q, program is %q", key.PkgPath, prog.PkgPath),
		}
	}
	fn := prog.Funcs[key.FuncSym]
	if fn == nil {
		avail := make([]string, 0, len(prog.Funcs))
		for sym := range prog.Funcs {
			avail = append(avail, sym)
		}
		sort.Strings(avail)
		return AnchorTarget{}, &AnchorMismatchError{
			Key:           key,
			MissingIndex:  key.Index,
			ActualCount:   len(avail),
			Available:     avail,
			Reason:        fmt.Sprintf("function %q not found in %s", key.FuncSym, prog.PkgPath),
			availableKind: "func",
		}
	}

	switch key.Kind {
	case "loop":
		return resolveLoopAnchor(fn, key)
	case "label":
		return resolveLabelAnchor(fn, key)
	case "call":
		return resolveCallAnchor(fn, key)
	default:
		return AnchorTarget{}, &AnchorMismatchError{
			Key:          key,
			MissingIndex: key.Index,
			Reason:       fmt.Sprintf("unknown anchor kind %q (want loop, label, or call)", key.Kind),
		}
	}
}

func resolveLoopAnchor(fn *Func, key AnchorKey) (AnchorTarget, error) {
	// If Name is given and matches a parent loop path (e.g. "loop[0]"), look within that scope.
	// If Name is given and matches a loop label, resolve the labeled loop directly.
	var parentFilter string
	if key.Name != "" {
		if strings.HasPrefix(key.Name, "loop[") {
			parentFilter = key.Name
		} else {
			for _, e := range fn.anchorOrder {
				if e.kind == "loop" && e.name == key.Name {
					return fn.Anchors[e.path], nil
				}
			}
			// Fall back to treating Name as parent path prefix.
			parentFilter = key.Name
		}
	}

	var scopePath string
	if parentFilter == "" {
		scopePath = fmt.Sprintf("loop[%d]", key.Index)
	} else {
		scopePath = fmt.Sprintf("%s/loop[%d]", parentFilter, key.Index)
	}

	if target, ok := fn.Anchors[scopePath]; ok {
		return target, nil
	}

	var scopeCount int
	var allLoops []string
	for _, e := range fn.anchorOrder {
		if e.kind == "loop" {
			allLoops = append(allLoops, e.path)
			if e.parent == parentFilter {
				scopeCount++
			}
		}
	}

	return AnchorTarget{}, &AnchorMismatchError{
		Key:          key,
		MissingIndex: key.Index,
		ActualCount:  scopeCount,
		Available:    allLoops,
	}
}

func resolveLabelAnchor(fn *Func, key AnchorKey) (AnchorTarget, error) {
	path := fmt.Sprintf("label[%s]", key.Name)
	if target, ok := fn.Anchors[path]; ok {
		return target, nil
	}
	var avail []string
	for _, e := range fn.anchorOrder {
		if e.kind == "label" {
			avail = append(avail, e.path)
		}
	}
	return AnchorTarget{}, &AnchorMismatchError{
		Key:          key,
		MissingIndex: key.Index,
		ActualCount:  len(avail),
		Available:    avail,
	}
}

func resolveCallAnchor(fn *Func, key AnchorKey) (AnchorTarget, error) {
	// Match the Index-th call with the given Name consistently in deterministic
	// DFS order across all scopes so nested and top-level calls never alias.
	var matches []anchorEntry
	var avail []string
	for _, e := range fn.anchorOrder {
		if e.kind == "call" {
			avail = append(avail, e.path)
			if e.name == key.Name {
				matches = append(matches, e)
			}
		}
	}
	if key.Index >= 0 && key.Index < len(matches) {
		return fn.Anchors[matches[key.Index].path], nil
	}

	return AnchorTarget{}, &AnchorMismatchError{
		Key:          key,
		MissingIndex: key.Index,
		ActualCount:  len(matches),
		Available:    avail,
	}
}
