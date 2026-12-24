package proof

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"os"
)

// CertVersion matches cmd/verify/internal/kernel.CertVersion.
const CertVersion = 1

// TargetProgramDeclName is the declaration name used in target-info envelopes
// to carry the closed embedded target Core Go IR program term.
const TargetProgramDeclName = "__target_program"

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
