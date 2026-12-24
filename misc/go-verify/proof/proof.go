// Package proof provides anchor constructors and a certificate draft builder
// for attaching invariants and proof steps to Go verification targets without
// depending on cmd/verify.
package proof

import (
	"cmp"
	"encoding/json"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"slices"
	"strings"
)

const certDraftVersion = 1

// Anchor identifies a program point (loop, label, or call site) within a Go
// function.
type Anchor struct {
	PkgPath string `json:"pkg_path"`
	FuncSym string `json:"func_sym"`
	Kind    string `json:"kind"`
	Name    string `json:"name"`
	Index   int    `json:"index"`
}

func funcInfo(fn any) (pkgPath, funcSym string) {
	if fn == nil {
		return "", ""
	}
	v := reflect.ValueOf(fn)
	if v.Kind() != reflect.Func || v.IsNil() {
		return "", ""
	}
	rf := runtime.FuncForPC(v.Pointer())
	if rf == nil {
		return "", ""
	}
	full := rf.Name()
	lastSlash := strings.LastIndexByte(full, '/')
	searchStart := 0
	if lastSlash >= 0 {
		searchStart = lastSlash + 1
	}
	if dot := strings.IndexByte(full[searchStart:], '.'); dot >= 0 {
		return full[:searchStart+dot], full[searchStart+dot+1:]
	}
	return "", full
}

// Loop returns an Anchor targeting the idx-th loop inside fn.
func Loop(fn any, idx int) Anchor {
	pkg, sym := funcInfo(fn)
	return Anchor{
		PkgPath: pkg,
		FuncSym: sym,
		Kind:    "loop",
		Index:   idx,
	}
}

// Label returns an Anchor targeting the named label inside fn.
func Label(fn any, name string) Anchor {
	pkg, sym := funcInfo(fn)
	return Anchor{
		PkgPath: pkg,
		FuncSym: sym,
		Kind:    "label",
		Name:    name,
	}
}

// Call returns an Anchor targeting the idx-th call to callee inside fn.
func Call(fn any, callee string, idx int) Anchor {
	pkg, sym := funcInfo(fn)
	return Anchor{
		PkgPath: pkg,
		FuncSym: sym,
		Kind:    "call",
		Name:    callee,
		Index:   idx,
	}
}

// Step represents a single proof step recorded for a theorem.
type Step struct{}

type invariantEntry struct {
	Anchor Anchor `json:"anchor"`
	Expr   string `json:"expr"`
}

type theoremEntry struct {
	Name  string `json:"name"`
	Steps []Step `json:"steps"`
}

type certDraft struct {
	Version    int              `json:"version"`
	PkgPath    string           `json:"pkg_path"`
	Invariants []invariantEntry `json:"invariants"`
	Theorems   []theoremEntry   `json:"theorems"`
}

// Builder collects invariants and theorem proofs and emits a deterministic,
// versioned JSON certificate draft.
type Builder struct {
	pkgPath    string
	invariants []invariantEntry
	theorems   []theoremEntry
}

// NewBuilder constructs a Builder scoped to pkgPath.
func NewBuilder(pkgPath string) *Builder {
	return &Builder{
		pkgPath: pkgPath,
	}
}

// AttachInvariant associates invariant expression expr with anchor a.
func (b *Builder) AttachInvariant(a Anchor, expr string) {
	b.invariants = append(b.invariants, invariantEntry{
		Anchor: a,
		Expr:   expr,
	})
}

// Prove records a theorem name and its proof steps.
func (b *Builder) Prove(theoremName string, steps ...Step) {
	copied := make([]Step, len(steps))
	copy(copied, steps)
	b.theorems = append(b.theorems, theoremEntry{
		Name:  theoremName,
		Steps: copied,
	})
}

// EmitCert serializes the collected certificate draft as deterministic,
// indented JSON to path.
func (b *Builder) EmitCert(path string) error {
	invs := make([]invariantEntry, len(b.invariants))
	copy(invs, b.invariants)
	slices.SortStableFunc(invs, func(a, c invariantEntry) int {
		if r := cmp.Compare(a.Anchor.PkgPath, c.Anchor.PkgPath); r != 0 {
			return r
		}
		if r := cmp.Compare(a.Anchor.FuncSym, c.Anchor.FuncSym); r != 0 {
			return r
		}
		if r := cmp.Compare(a.Anchor.Kind, c.Anchor.Kind); r != 0 {
			return r
		}
		if r := cmp.Compare(a.Anchor.Name, c.Anchor.Name); r != 0 {
			return r
		}
		if r := cmp.Compare(a.Anchor.Index, c.Anchor.Index); r != 0 {
			return r
		}
		return cmp.Compare(a.Expr, c.Expr)
	})

	thms := make([]theoremEntry, len(b.theorems))
	for i, thm := range b.theorems {
		steps := thm.Steps
		if steps == nil {
			steps = []Step{}
		}
		thms[i] = theoremEntry{
			Name:  thm.Name,
			Steps: steps,
		}
	}
	slices.SortStableFunc(thms, func(a, c theoremEntry) int {
		return cmp.Compare(a.Name, c.Name)
	})

	draft := certDraft{
		Version:    certDraftVersion,
		PkgPath:    b.pkgPath,
		Invariants: invs,
		Theorems:   thms,
	}

	data, err := json.MarshalIndent(draft, "", "  ")
	if err != nil {
		return err
	}
	data = append(data, '\n')

	if dir := filepath.Dir(path); dir != "" && dir != "." {
		if err := os.MkdirAll(dir, 0o755); err != nil {
			return err
		}
	}
	return os.WriteFile(path, data, 0o644)
}
