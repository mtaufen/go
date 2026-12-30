// Package proof provides anchor constructors and a certificate draft builder
// for attaching invariants and proof steps to Go verification targets without
// depending on cmd/verify.
package proof

import (
	"bytes"
	"cmp"
	"compress/gzip"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"slices"
	"strings"
	"time"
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
type Step struct {
	Tactic string `json:"tactic,omitempty"`
}

// Auto returns a proof step requesting full Rung 2 automated synthesis.
func Auto() Step { return Step{Tactic: "auto"} }

// ByCC returns a proof step requesting congruence-closure (EUF) discharge.
func ByCC() Step { return Step{Tactic: "cc"} }

// ByLIA returns a proof step requesting linear Nat arithmetic (Farkas/LIA) discharge.
func ByLIA() Step { return Step{Tactic: "lia"} }

// ByBV returns a proof step requesting fixed-width CoreGo.BitVec discharge.
func ByBV() Step { return Step{Tactic: "bv"} }

// ByFrame returns a proof step requesting CSL separating-conjunction frame inference.
func ByFrame() Step { return Step{Tactic: "frame"} }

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

// Builder collects invariants, draft steps, and/or kernel-checkable DTT
// declarations and theorem proofs, emitting deterministic JSON to disk.
type Builder struct {
	pkgPath       string
	invariants    []invariantEntry
	theorems      []theoremEntry
	kernelHash    string
	decls         []Decl
	kTheorems     []TheoremCert
	hasKernelCert bool
	targetInfo    *Certificate
}

// NewBuilder constructs a Builder scoped to pkgPath.
func NewBuilder(pkgPath string) *Builder {
	return &Builder{
		pkgPath: pkgPath,
	}
}

// SetKernelHash sets the target kernel hash for emitted DTT certificates.
func (b *Builder) SetKernelHash(hash string) {
	b.kernelHash = hash
	b.hasKernelCert = true
}

// KernelHash returns the configured kernel hash, falling back to
// VERIFY_KERNEL_HASH or the hash embedded in VERIFY_TARGET_INFO.
func (b *Builder) KernelHash() string {
	if b.kernelHash != "" {
		return b.kernelHash
	}
	if env := os.Getenv("VERIFY_KERNEL_HASH"); env != "" {
		return env
	}
	if info, err := b.getTargetInfo(); err == nil && info.KernelHash != "" {
		return info.KernelHash
	}
	return ""
}

func (b *Builder) getTargetInfo() (*Certificate, error) {
	if b.targetInfo != nil {
		return b.targetInfo, nil
	}
	info, err := loadTargetInfo()
	if err != nil {
		return nil, err
	}
	b.targetInfo = &info
	return b.targetInfo, nil
}

// TargetProgram returns the closed embedded Core Go IR program term for the
// package being verified during `go verify -mode=prove -gen-certs`.
func (b *Builder) TargetProgram() (Term, error) {
	info, err := b.getTargetInfo()
	if err != nil {
		return Term{}, err
	}
	for _, d := range info.Decls {
		if d.Kind == DeclDef && d.Name == TargetProgramDeclName && d.Val != nil {
			return *d.Val, nil
		}
	}
	return Term{}, fmt.Errorf("proof: target program declaration %q not found in VERIFY_TARGET_INFO", TargetProgramDeclName)
}

// ObligationProp returns the statically elaborated closed DTT proposition for
// obligation name during `go verify -mode=prove -gen-certs`.
func (b *Builder) ObligationProp(name string) (Term, error) {
	info, err := b.getTargetInfo()
	if err != nil {
		return Term{}, err
	}
	for _, d := range info.Decls {
		if d.Kind == DeclDef && d.Name == name && d.Val != nil {
			return *d.Val, nil
		}
	}
	return Term{}, fmt.Errorf("proof: obligation %q not found in VERIFY_TARGET_INFO", name)
}

func decodePeanoNat(t Term) (int, bool) {
	n := 0
	cur := t
	for {
		if cur.Kind == "const" && cur.Name == "Nat.zero" {
			return n, true
		}
		if cur.Kind == "app" && cur.Fn != nil && cur.Arg != nil && cur.Fn.Kind == "const" && cur.Fn.Name == "Nat.succ" {
			n++
			cur = *cur.Arg
			continue
		}
		return 0, false
	}
}

func (b *Builder) lookupNatDecl(declName string) (int, error) {
	info, err := b.getTargetInfo()
	if err != nil {
		return 0, err
	}
	for _, d := range info.Decls {
		if d.Kind == DeclDef && d.Name == declName && d.Val != nil {
			n, ok := decodePeanoNat(*d.Val)
			if !ok {
				return 0, fmt.Errorf("proof: declaration %q in VERIFY_TARGET_INFO is not a Nat literal", declName)
			}
			return n, nil
		}
	}
	return 0, fmt.Errorf("proof: declaration %q not found in VERIFY_TARGET_INFO", declName)
}

// EntryFuncID returns the embedded CoreGo.Func symId for obligation name's
// synthesized workload entry function during `go verify -mode=prove -gen-certs`.
func (b *Builder) EntryFuncID(name string) (int, error) {
	return b.lookupNatDecl(EntryFuncIDDeclPrefix + name)
}

// ModelEntryFuncID returns the embedded CoreGo.Func symId for a Refines
// obligation's synthesized model workload entry function during
// `go verify -mode=prove -gen-certs`.
func (b *Builder) ModelEntryFuncID(name string) (int, error) {
	return b.lookupNatDecl(ModelEntryFuncIDDeclPrefix + name)
}

// AddDecl appends a DTT declaration to the emitted certificate in insertion order.
func (b *Builder) AddDecl(d Decl) {
	b.decls = append(b.decls, d)
	b.hasKernelCert = true
}

// AddTheorem records a kernel-checkable theorem proof term for emission in
// the .vcert Certificate wire format.
func (b *Builder) AddTheorem(name string, prop, proof Term, levelParams ...string) {
	b.kTheorems = append(b.kTheorems, TheoremCert{
		Name:        name,
		LevelParams: cloneStrings(levelParams),
		Prop:        prop,
		Proof:       proof,
	})
	b.hasKernelCert = true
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

// EmitCert serializes the collected certificate as deterministic JSON to path.
// When DTT declarations, theorems, or a kernel hash have been added, it emits
// the strict cmd/verify/internal/kernel.Certificate wire format. Otherwise it
// emits the legacy draft JSON format.
func (b *Builder) EmitCert(path string) error {
	var data []byte
	var err error
	if b.hasKernelCert {
		thms := make([]TheoremCert, len(b.kTheorems))
		copy(thms, b.kTheorems)
		slices.SortStableFunc(thms, func(a, c TheoremCert) int {
			return cmp.Compare(a.Name, c.Name)
		})
		cert := Certificate{
			Version:    CertVersion,
			KernelHash: b.KernelHash(),
			Decls:      b.decls,
			Theorems:   thms,
		}
		if cert.KernelHash == "" {
			return fmt.Errorf("proof: cannot emit kernel certificate without kernel_hash (set VERIFY_KERNEL_HASH or call SetKernelHash)")
		}
		raw, err := json.Marshal(cert)
		if err != nil {
			return err
		}
		var buf bytes.Buffer
		gz, err := gzip.NewWriterLevel(&buf, gzip.DefaultCompression)
		if err != nil {
			return err
		}
		gz.Header.ModTime = time.Time{}
		gz.Header.OS = 255 // unknown OS for cross-platform determinism
		if _, err := gz.Write(raw); err != nil {
			_ = gz.Close()
			return err
		}
		if err := gz.Close(); err != nil {
			return err
		}
		data = buf.Bytes()
	} else {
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

		data, err = json.MarshalIndent(draft, "", "  ")
		if err != nil {
			return err
		}
		data = append(data, '\n')
	}

	if dir := filepath.Dir(path); dir != "" && dir != "." {
		if err := os.MkdirAll(dir, 0o755); err != nil {
			return err
		}
	}
	return os.WriteFile(path, data, 0o644)
}
