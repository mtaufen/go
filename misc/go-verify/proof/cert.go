package proof

import (
	"bytes"
	"compress/gzip"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"sync/atomic"
)

// CertVersion matches cmd/verify/internal/kernel.CertVersion.
const CertVersion = 1

// TargetProgramDeclName is the declaration name used in target-info envelopes
// to carry the closed embedded target Core Go IR program term.
const TargetProgramDeclName = "__target_program"

// EntryFuncIDDeclPrefix and ModelEntryFuncIDDeclPrefix prefix target-info
// DeclDefs carrying the Peano Nat IDs for each obligation's synthesized
// workload entry function(s).
const (
	EntryFuncIDDeclPrefix      = "__entry_func_id:"
	ModelEntryFuncIDDeclPrefix = "__model_entry_func_id:"
)

// DeclKind identifies the kind of declaration carried in a DTT Certificate.
type DeclKind string

const (
	DeclAxiom     DeclKind = "axiom"
	DeclDef       DeclKind = "def"
	DeclInductive DeclKind = "inductive"
)

// Level represents a DTT universe level in wire JSON format matching
// cmd/verify/internal/kernel's certificate schema.
type Level struct {
	Kind  string `json:"kind"`
	Inner *Level `json:"inner,omitempty"`
	Left  *Level `json:"left,omitempty"`
	Right *Level `json:"right,omitempty"`
	Name  string `json:"name,omitempty"`
}

// LevelZero returns universe level 0.
func LevelZero() Level { return Level{Kind: "zero"} }

// LevelSucc returns the successor universe level l + 1.
func LevelSucc(l Level) Level {
	inner := l
	return Level{Kind: "succ", Inner: &inner}
}

// LevelMax returns max(l, r).
func LevelMax(l, r Level) Level {
	left, right := l, r
	return Level{Kind: "max", Left: &left, Right: &right}
}

// LevelIMax returns imax(l, r).
func LevelIMax(l, r Level) Level {
	left, right := l, r
	return Level{Kind: "imax", Left: &left, Right: &right}
}

// LevelParam returns a named universe level parameter.
func LevelParam(name string) Level {
	return Level{Kind: "param", Name: name}
}

// Term represents a DTT term in wire JSON format matching
// cmd/verify/internal/kernel's certificate schema.
type Term struct {
	Kind   string  `json:"kind"`
	Level  *Level  `json:"level,omitempty"`
	Index  *int    `json:"index,omitempty"`
	Name   string  `json:"name,omitempty"`
	Levels []Level `json:"levels,omitempty"`
	Fn     *Term   `json:"fn,omitempty"`
	Arg    *Term   `json:"arg,omitempty"`
	Type   *Term   `json:"type,omitempty"`
	Val    *Term   `json:"val,omitempty"`
	Body   *Term   `json:"body,omitempty"`
}

// Sort returns Sort(l).
func Sort(l Level) Term {
	lv := l
	return Term{Kind: "sort", Level: &lv}
}

// Prop returns Sort(0), the universe of propositions.
func Prop() Term { return Sort(LevelZero()) }

// Type0 returns Sort(1), the lowest universe of types.
func Type0() Term { return Sort(LevelSucc(LevelZero())) }

// Var returns a de Bruijn variable reference.
func Var(idx int) Term {
	i := idx
	return Term{Kind: "var", Index: &i}
}

// Const returns a named constant reference with optional universe levels.
func Const(name string, levels ...Level) Term {
	var lvls []Level
	if len(levels) > 0 {
		lvls = make([]Level, len(levels))
		copy(lvls, levels)
	}
	return Term{Kind: "const", Name: name, Levels: lvls}
}

// App returns function application (fn arg).
func App(fn, arg Term) Term {
	f, a := fn, arg
	return Term{Kind: "app", Fn: &f, Arg: &a}
}

// Apps returns left-associated nested application (((fn args[0]) args[1]) ...).
func Apps(fn Term, args ...Term) Term {
	out := fn
	for _, a := range args {
		out = App(out, a)
	}
	return out
}

// Lam returns lambda abstraction (λ name : ty => body).
func Lam(name string, ty, body Term) Term {
	t, b := ty, body
	return Term{Kind: "lam", Name: name, Type: &t, Body: &b}
}

// Pi returns dependent product (∀ name : ty, body).
func Pi(name string, ty, body Term) Term {
	t, b := ty, body
	return Term{Kind: "pi", Name: name, Type: &t, Body: &b}
}

// Arrow returns non-dependent function type (dom -> cod), shifting free
// variables in cod by +1 to match kernel.Arrow.
func Arrow(dom, cod Term) Term {
	return Pi("_", dom, shiftTerm(cod, 1, 0))
}

// Let returns a let-binding term.
func Let(name string, ty, val, body Term) Term {
	t, v, b := ty, val, body
	return Term{Kind: "let", Name: name, Type: &t, Val: &v, Body: &b}
}

func shiftTerm(t Term, by, cutoff int) Term {
	switch t.Kind {
	case "var":
		if t.Index != nil && *t.Index >= cutoff {
			return Var(*t.Index + by)
		}
		return t
	case "app":
		if t.Fn == nil || t.Arg == nil {
			return t
		}
		return App(shiftTerm(*t.Fn, by, cutoff), shiftTerm(*t.Arg, by, cutoff))
	case "lam":
		if t.Type == nil || t.Body == nil {
			return t
		}
		return Lam(t.Name, shiftTerm(*t.Type, by, cutoff), shiftTerm(*t.Body, by, cutoff+1))
	case "pi":
		if t.Type == nil || t.Body == nil {
			return t
		}
		return Pi(t.Name, shiftTerm(*t.Type, by, cutoff), shiftTerm(*t.Body, by, cutoff+1))
	case "let":
		if t.Type == nil || t.Val == nil || t.Body == nil {
			return t
		}
		return Let(t.Name, shiftTerm(*t.Type, by, cutoff), shiftTerm(*t.Val, by, cutoff), shiftTerm(*t.Body, by, cutoff+1))
	default:
		return t
	}
}

// Scope tracks lexical binder names and resolves them to de Bruijn Var indices.
type Scope struct {
	parent *Scope
	name   string
	depth  int
}

// NewScope returns an empty lexical scope.
func NewScope() *Scope {
	return &Scope{}
}

// Bind returns a child scope with name bound as the innermost variable (Var(0)).
// The receiver scope is not modified.
func (s *Scope) Bind(name string) *Scope {
	d := 1
	if s != nil {
		d = s.depth + 1
	}
	return &Scope{
		parent: s,
		name:   name,
		depth:  d,
	}
}

// LookupVar resolves name to its de Bruijn Var index in s, returning
// (Term{}, false) if name is not bound in s or any enclosing scope.
func (s *Scope) LookupVar(name string) (Term, bool) {
	idx := 0
	for cur := s; cur != nil && cur.depth > 0; cur = cur.parent {
		if cur.name == name {
			return Var(idx), true
		}
		idx++
	}
	return Term{}, false
}

// Var resolves name to its de Bruijn Var index in s, panicking if unbound.
func (s *Scope) Var(name string) Term {
	v, ok := s.LookupVar(name)
	if !ok {
		panic(fmt.Sprintf("proof: unbound variable %q", name))
	}
	return v
}

// nextBinderPlaceholder supplies strictly negative sentinel Var indices for
// named binder closures so nested shadowing cannot accidentally capture.
// Because shiftTerm only adjusts indices >= cutoff (>= 0), helpers like Arrow
// leave unresolved placeholders untouched until their enclosing binder closes.
var nextBinderPlaceholder atomic.Int64

func freshBinderPlaceholder() int {
	return int(-nextBinderPlaceholder.Add(1))
}

func abstractPlaceholder(t Term, placeholder, depth int) Term {
	switch t.Kind {
	case "var":
		if t.Index != nil && *t.Index == placeholder {
			return Var(depth)
		}
		return t
	case "app":
		if t.Fn == nil || t.Arg == nil {
			return t
		}
		return App(abstractPlaceholder(*t.Fn, placeholder, depth), abstractPlaceholder(*t.Arg, placeholder, depth))
	case "lam":
		if t.Type == nil || t.Body == nil {
			return t
		}
		return Lam(t.Name, abstractPlaceholder(*t.Type, placeholder, depth), abstractPlaceholder(*t.Body, placeholder, depth+1))
	case "pi":
		if t.Type == nil || t.Body == nil {
			return t
		}
		return Pi(t.Name, abstractPlaceholder(*t.Type, placeholder, depth), abstractPlaceholder(*t.Body, placeholder, depth+1))
	case "let":
		if t.Type == nil || t.Val == nil || t.Body == nil {
			return t
		}
		return Let(t.Name,
			abstractPlaceholder(*t.Type, placeholder, depth),
			abstractPlaceholder(*t.Val, placeholder, depth),
			abstractPlaceholder(*t.Body, placeholder, depth+1),
		)
	default:
		return t
	}
}

// ForAll constructs a dependent product (∀ name : dom, body) using a fresh
// binder placeholder so nested shadowing resolves unambiguously to de Bruijn indices.
func ForAll(name string, dom Term, body func(x Term) Term) Term {
	ph := freshBinderPlaceholder()
	b := body(Var(ph))
	return Pi(name, dom, abstractPlaceholder(b, ph, 0))
}

// Fun constructs a lambda abstraction (λ name : dom => body) using a fresh
// binder placeholder so nested shadowing resolves unambiguously to de Bruijn indices.
func Fun(name string, dom Term, body func(x Term) Term) Term {
	ph := freshBinderPlaceholder()
	b := body(Var(ph))
	return Lam(name, dom, abstractPlaceholder(b, ph, 0))
}

// LetIn constructs a let-binding (let name : ty := val in body) using a fresh
// binder placeholder so nested shadowing resolves unambiguously to de Bruijn indices.
func LetIn(name string, ty, val Term, body func(x Term) Term) Term {
	ph := freshBinderPlaceholder()
	b := body(Var(ph))
	return Let(name, ty, val, abstractPlaceholder(b, ph, 0))
}

// Arrows returns a right-associated chain of non-dependent function types
// (tys[0] -> tys[1] -> ... -> tys[n-1]). It panics if no types are provided.
func Arrows(tys ...Term) Term {
	if len(tys) == 0 {
		panic("proof: Arrows requires at least one type")
	}
	out := tys[len(tys)-1]
	for i := len(tys) - 2; i >= 0; i-- {
		out = Arrow(tys[i], out)
	}
	return out
}

// Shift adjusts all free de Bruijn variable indices in t by delta.
// Negative placeholder indices used by named binders are left unchanged.
func Shift(t Term, delta int) Term {
	if delta == 0 {
		return t
	}
	return shiftTerm(t, delta, 0)
}

// CtorDecl describes a constructor of an inductive declaration.
type CtorDecl struct {
	Name string `json:"name"`
	Type Term   `json:"type"`
}

// InductiveDecl describes an inductive type declaration in wire JSON format.
type InductiveDecl struct {
	Name        string     `json:"name"`
	LevelParams []string   `json:"level_params,omitempty"`
	NumParams   int        `json:"num_params"`
	Type        Term       `json:"type"`
	Ctors       []CtorDecl `json:"ctors,omitempty"`
}

// Decl represents a single declaration inside a Certificate.
type Decl struct {
	Kind        DeclKind       `json:"kind"`
	Name        string         `json:"name"`
	LevelParams []string       `json:"level_params,omitempty"`
	Type        *Term          `json:"type,omitempty"`
	Val         *Term          `json:"val,omitempty"`
	UserTracked bool           `json:"user_tracked,omitempty"`
	Inductive   *InductiveDecl `json:"inductive,omitempty"`
}

// TheoremCert represents a theorem proof obligation inside a Certificate.
type TheoremCert struct {
	Name        string   `json:"name"`
	LevelParams []string `json:"level_params,omitempty"`
	Prop        Term     `json:"prop"`
	Proof       Term     `json:"proof"`
}

// Certificate is a self-contained, re-verifiable DTT proof bundle matching
// cmd/verify/internal/kernel.Certificate's exact JSON wire format.
type Certificate struct {
	Version    int           `json:"version"`
	KernelHash string        `json:"kernel_hash"`
	Decls      []Decl        `json:"decls,omitempty"`
	Theorems   []TheoremCert `json:"theorems,omitempty"`
}

func cloneStrings(in []string) []string {
	if len(in) == 0 {
		return nil
	}
	out := make([]string, len(in))
	copy(out, in)
	return out
}

// loadTargetInfo reads the kernel.Certificate envelope emitted by
// `cmd/verify -emit-target-info` at VERIFY_TARGET_INFO.
func loadTargetInfo() (Certificate, error) {
	path := os.Getenv("VERIFY_TARGET_INFO")
	if path == "" {
		return Certificate{}, fmt.Errorf("proof: VERIFY_TARGET_INFO environment variable is not set (run via go verify -mode=prove -gen-certs)")
	}
	data, err := os.ReadFile(path)
	if err != nil {
		return Certificate{}, fmt.Errorf("proof: read VERIFY_TARGET_INFO %s: %w", path, err)
	}
	if len(data) >= 2 && data[0] == 0x1f && data[1] == 0x8b {
		const maxDecodedBytes = 64 << 20
		r := bytes.NewReader(data)
		gz, err := gzip.NewReader(r)
		if err != nil {
			return Certificate{}, fmt.Errorf("proof: decompress VERIFY_TARGET_INFO %s: %w", path, err)
		}
		gz.Multistream(false)
		decoded, err := io.ReadAll(io.LimitReader(gz, maxDecodedBytes+1))
		if err != nil {
			_ = gz.Close()
			return Certificate{}, fmt.Errorf("proof: decompress VERIFY_TARGET_INFO %s: %w", path, err)
		}
		if len(decoded) > maxDecodedBytes {
			_ = gz.Close()
			return Certificate{}, fmt.Errorf("proof: decompressed VERIFY_TARGET_INFO %s exceeds maximum %d bytes", path, maxDecodedBytes)
		}
		if err := gz.Close(); err != nil {
			return Certificate{}, fmt.Errorf("proof: close gzip VERIFY_TARGET_INFO %s: %w", path, err)
		}
		if r.Len() > 0 {
			return Certificate{}, fmt.Errorf("proof: trailing data after gzip stream in VERIFY_TARGET_INFO %s", path)
		}
		data = decoded
	}
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	var cert Certificate
	if err := dec.Decode(&cert); err != nil {
		return Certificate{}, fmt.Errorf("proof: decode VERIFY_TARGET_INFO %s: %w", path, err)
	}
	if err := dec.Decode(&struct{}{}); err != io.EOF {
		return Certificate{}, fmt.Errorf("proof: trailing data in VERIFY_TARGET_INFO %s", path)
	}
	if cert.Version != CertVersion {
		return Certificate{}, fmt.Errorf("proof: unsupported target-info version %d (want %d)", cert.Version, CertVersion)
	}
	return cert, nil
}
