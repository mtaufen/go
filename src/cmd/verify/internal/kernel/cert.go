// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package kernel

import (
	"bytes"
	"compress/gzip"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"sort"
	"sync"
)

// CertVersion is the current certificate format version accepted by VerifyCert.
const CertVersion = 1

// DeclKind identifies the kind of declaration carried in a Certificate.
type DeclKind string

const (
	DeclAxiom     DeclKind = "axiom"
	DeclDef       DeclKind = "def"
	DeclInductive DeclKind = "inductive"
)

// Decl represents a single declaration inside a Certificate.
type Decl struct {
	Kind        DeclKind
	Name        string
	LevelParams []string
	Type        Term
	Val         Term           // DeclDef only
	UserTracked bool           // DeclAxiom only
	Inductive   *InductiveDecl // DeclInductive only
}

// TheoremCert represents a theorem proof obligation inside a Certificate.
// No cached verification status is stored or trusted.
type TheoremCert struct {
	Name        string
	LevelParams []string
	Prop        Term
	Proof       Term
}

// Certificate is a self-contained, re-verifiable proof bundle.
type Certificate struct {
	Version    int
	KernelHash string
	Decls      []Decl
	Theorems   []TheoremCert
}

var (
	kernelHashOnce sync.Once
	kernelHashVal  string
)

// KernelHash returns the deterministic SHA-256 hex digest identifying this
// kernel's certificate version and built-in foundation signatures.
func KernelHash() string {
	kernelHashOnce.Do(func() {
		base := NewEnv()
		names := make([]string, 0, len(base.decls))
		for n := range base.decls {
			names = append(names, n)
		}
		sort.Strings(names)

		h := sha256.New()
		fmt.Fprintf(h, "cmd/verify/internal/kernel:v%d\n", CertVersion)
		for _, n := range names {
			d := base.decls[n]
			fmt.Fprintf(h, "%d|%s|%v|%t|%t|%s\n", d.kind, d.name, d.levelParams, d.isFoundation, d.userTracked, d.ty)
		}
		kernelHashVal = hex.EncodeToString(h.Sum(nil))
	})
	return kernelHashVal
}

// Wire envelope types for deterministic, strict stdlib JSON serialization.
type wireLevel struct {
	Kind  string     `json:"kind"`
	Inner *wireLevel `json:"inner,omitempty"`
	Left  *wireLevel `json:"left,omitempty"`
	Right *wireLevel `json:"right,omitempty"`
	Name  string     `json:"name,omitempty"`
}

type wireTerm struct {
	Kind   string      `json:"kind"`
	Level  *wireLevel  `json:"level,omitempty"`
	Index  *int        `json:"index,omitempty"`
	Name   string      `json:"name,omitempty"`
	Levels []wireLevel `json:"levels,omitempty"`
	Fn     *wireTerm   `json:"fn,omitempty"`
	Arg    *wireTerm   `json:"arg,omitempty"`
	Type   *wireTerm   `json:"type,omitempty"`
	Val    *wireTerm   `json:"val,omitempty"`
	Body   *wireTerm   `json:"body,omitempty"`
}

type wireCtorDecl struct {
	Name string   `json:"name"`
	Type wireTerm `json:"type"`
}

type wireInductiveDecl struct {
	Name        string         `json:"name"`
	LevelParams []string       `json:"level_params,omitempty"`
	NumParams   int            `json:"num_params"`
	Type        wireTerm       `json:"type"`
	Ctors       []wireCtorDecl `json:"ctors,omitempty"`
}

type wireDecl struct {
	Kind        DeclKind           `json:"kind"`
	Name        string             `json:"name"`
	LevelParams []string           `json:"level_params,omitempty"`
	Type        *wireTerm          `json:"type,omitempty"`
	Val         *wireTerm          `json:"val,omitempty"`
	UserTracked bool               `json:"user_tracked,omitempty"`
	Inductive   *wireInductiveDecl `json:"inductive,omitempty"`
}

type wireTheoremCert struct {
	Name        string   `json:"name"`
	LevelParams []string `json:"level_params,omitempty"`
	Prop        wireTerm `json:"prop"`
	Proof       wireTerm `json:"proof"`
}

type wireCertificate struct {
	Version    int               `json:"version"`
	KernelHash string            `json:"kernel_hash"`
	Decls      []wireDecl        `json:"decls,omitempty"`
	Theorems   []wireTheoremCert `json:"theorems,omitempty"`
}

func toWireLevel(l Level) (wireLevel, error) {
	switch l := l.(type) {
	case nil:
		return wireLevel{}, fmt.Errorf("nil level")
	case LevelZero:
		return wireLevel{Kind: "zero"}, nil
	case LevelSucc:
		inner, err := toWireLevel(l.Inner)
		if err != nil {
			return wireLevel{}, err
		}
		return wireLevel{Kind: "succ", Inner: &inner}, nil
	case LevelMax:
		left, err := toWireLevel(l.Left)
		if err != nil {
			return wireLevel{}, err
		}
		right, err := toWireLevel(l.Right)
		if err != nil {
			return wireLevel{}, err
		}
		return wireLevel{Kind: "max", Left: &left, Right: &right}, nil
	case LevelIMax:
		left, err := toWireLevel(l.Left)
		if err != nil {
			return wireLevel{}, err
		}
		right, err := toWireLevel(l.Right)
		if err != nil {
			return wireLevel{}, err
		}
		return wireLevel{Kind: "imax", Left: &left, Right: &right}, nil
	case LevelParam:
		if l.Name == "" {
			return wireLevel{}, fmt.Errorf("empty level param name")
		}
		return wireLevel{Kind: "param", Name: l.Name}, nil
	default:
		return wireLevel{}, fmt.Errorf("unknown level type %T", l)
	}
}

const (
	maxCertBytes        = 16 << 20 // 16 MiB wire certificate size cap
	maxDecodedCertBytes = 64 << 20 // 64 MiB decompressed JSON certificate size cap
	maxCertDepth        = 256      // maximum nesting depth for wire levels and terms
)

func fromWireLevel(w wireLevel, depth int) (Level, error) {
	if depth > maxCertDepth {
		return nil, fmt.Errorf("level nesting depth exceeds maximum %d", maxCertDepth)
	}
	switch w.Kind {
	case "zero":
		if w.Inner != nil || w.Left != nil || w.Right != nil || w.Name != "" {
			return nil, fmt.Errorf("unexpected fields on zero level")
		}
		return LevelZero{}, nil
	case "succ":
		if w.Inner == nil || w.Left != nil || w.Right != nil || w.Name != "" {
			return nil, fmt.Errorf("invalid succ level")
		}
		inner, err := fromWireLevel(*w.Inner, depth+1)
		if err != nil {
			return nil, err
		}
		return LevelSucc{Inner: inner}, nil
	case "max":
		if w.Left == nil || w.Right == nil || w.Inner != nil || w.Name != "" {
			return nil, fmt.Errorf("invalid max level")
		}
		left, err := fromWireLevel(*w.Left, depth+1)
		if err != nil {
			return nil, err
		}
		right, err := fromWireLevel(*w.Right, depth+1)
		if err != nil {
			return nil, err
		}
		return LevelMax{Left: left, Right: right}, nil
	case "imax":
		if w.Left == nil || w.Right == nil || w.Inner != nil || w.Name != "" {
			return nil, fmt.Errorf("invalid imax level")
		}
		left, err := fromWireLevel(*w.Left, depth+1)
		if err != nil {
			return nil, err
		}
		right, err := fromWireLevel(*w.Right, depth+1)
		if err != nil {
			return nil, err
		}
		return LevelIMax{Left: left, Right: right}, nil
	case "param":
		if w.Name == "" || w.Inner != nil || w.Left != nil || w.Right != nil {
			return nil, fmt.Errorf("invalid param level")
		}
		return LevelParam{Name: w.Name}, nil
	default:
		return nil, fmt.Errorf("unknown level kind %q", w.Kind)
	}
}

func toWireTerm(t Term) (wireTerm, error) {
	switch t := t.(type) {
	case nil:
		return wireTerm{}, fmt.Errorf("nil term")
	case SortTerm:
		wl, err := toWireLevel(t.Level)
		if err != nil {
			return wireTerm{}, err
		}
		return wireTerm{Kind: "sort", Level: &wl}, nil
	case VarTerm:
		if t.Index < 0 {
			return wireTerm{}, fmt.Errorf("negative var index %d", t.Index)
		}
		idx := t.Index
		return wireTerm{Kind: "var", Index: &idx}, nil
	case ConstTerm:
		if t.Name == "" {
			return wireTerm{}, fmt.Errorf("empty const name")
		}
		var wls []wireLevel
		if len(t.Levels) > 0 {
			wls = make([]wireLevel, len(t.Levels))
			for i, l := range t.Levels {
				wl, err := toWireLevel(l)
				if err != nil {
					return wireTerm{}, err
				}
				wls[i] = wl
			}
		}
		return wireTerm{Kind: "const", Name: t.Name, Levels: wls}, nil
	case AppTerm:
		fn, err := toWireTerm(t.Fn)
		if err != nil {
			return wireTerm{}, err
		}
		arg, err := toWireTerm(t.Arg)
		if err != nil {
			return wireTerm{}, err
		}
		return wireTerm{Kind: "app", Fn: &fn, Arg: &arg}, nil
	case LamTerm:
		ty, err := toWireTerm(t.Type)
		if err != nil {
			return wireTerm{}, err
		}
		body, err := toWireTerm(t.Body)
		if err != nil {
			return wireTerm{}, err
		}
		return wireTerm{Kind: "lam", Name: t.Name, Type: &ty, Body: &body}, nil
	case PiTerm:
		ty, err := toWireTerm(t.Type)
		if err != nil {
			return wireTerm{}, err
		}
		body, err := toWireTerm(t.Body)
		if err != nil {
			return wireTerm{}, err
		}
		return wireTerm{Kind: "pi", Name: t.Name, Type: &ty, Body: &body}, nil
	case LetTerm:
		ty, err := toWireTerm(t.Type)
		if err != nil {
			return wireTerm{}, err
		}
		val, err := toWireTerm(t.Val)
		if err != nil {
			return wireTerm{}, err
		}
		body, err := toWireTerm(t.Body)
		if err != nil {
			return wireTerm{}, err
		}
		return wireTerm{Kind: "let", Name: t.Name, Type: &ty, Val: &val, Body: &body}, nil
	default:
		return wireTerm{}, fmt.Errorf("unknown term type %T", t)
	}
}

func fromWireTerm(w wireTerm, depth int) (Term, error) {
	if depth > maxCertDepth {
		return nil, fmt.Errorf("term nesting depth exceeds maximum %d", maxCertDepth)
	}
	switch w.Kind {
	case "sort":
		if w.Level == nil || w.Index != nil || w.Name != "" || len(w.Levels) > 0 || w.Fn != nil || w.Arg != nil || w.Type != nil || w.Val != nil || w.Body != nil {
			return nil, fmt.Errorf("invalid sort term")
		}
		l, err := fromWireLevel(*w.Level, depth+1)
		if err != nil {
			return nil, err
		}
		return SortTerm{Level: l}, nil
	case "var":
		if w.Index == nil || *w.Index < 0 || w.Level != nil || w.Name != "" || len(w.Levels) > 0 || w.Fn != nil || w.Arg != nil || w.Type != nil || w.Val != nil || w.Body != nil {
			return nil, fmt.Errorf("invalid var term")
		}
		return VarTerm{Index: *w.Index}, nil
	case "const":
		if w.Name == "" || w.Level != nil || w.Index != nil || w.Fn != nil || w.Arg != nil || w.Type != nil || w.Val != nil || w.Body != nil {
			return nil, fmt.Errorf("invalid const term")
		}
		var lvls []Level
		if len(w.Levels) > 0 {
			lvls = make([]Level, len(w.Levels))
			for i, wl := range w.Levels {
				l, err := fromWireLevel(wl, depth+1)
				if err != nil {
					return nil, err
				}
				lvls[i] = l
			}
		}
		return ConstTerm{Name: w.Name, Levels: lvls}, nil
	case "app":
		if w.Fn == nil || w.Arg == nil || w.Level != nil || w.Index != nil || w.Name != "" || len(w.Levels) > 0 || w.Type != nil || w.Val != nil || w.Body != nil {
			return nil, fmt.Errorf("invalid app term")
		}
		fn, err := fromWireTerm(*w.Fn, depth+1)
		if err != nil {
			return nil, err
		}
		arg, err := fromWireTerm(*w.Arg, depth+1)
		if err != nil {
			return nil, err
		}
		return AppTerm{Fn: fn, Arg: arg}, nil
	case "lam":
		if w.Type == nil || w.Body == nil || w.Level != nil || w.Index != nil || len(w.Levels) > 0 || w.Fn != nil || w.Arg != nil || w.Val != nil {
			return nil, fmt.Errorf("invalid lam term")
		}
		ty, err := fromWireTerm(*w.Type, depth+1)
		if err != nil {
			return nil, err
		}
		body, err := fromWireTerm(*w.Body, depth+1)
		if err != nil {
			return nil, err
		}
		return LamTerm{Name: w.Name, Type: ty, Body: body}, nil
	case "pi":
		if w.Type == nil || w.Body == nil || w.Level != nil || w.Index != nil || len(w.Levels) > 0 || w.Fn != nil || w.Arg != nil || w.Val != nil {
			return nil, fmt.Errorf("invalid pi term")
		}
		ty, err := fromWireTerm(*w.Type, depth+1)
		if err != nil {
			return nil, err
		}
		body, err := fromWireTerm(*w.Body, depth+1)
		if err != nil {
			return nil, err
		}
		return PiTerm{Name: w.Name, Type: ty, Body: body}, nil
	case "let":
		if w.Type == nil || w.Val == nil || w.Body == nil || w.Level != nil || w.Index != nil || len(w.Levels) > 0 || w.Fn != nil || w.Arg != nil {
			return nil, fmt.Errorf("invalid let term")
		}
		ty, err := fromWireTerm(*w.Type, depth+1)
		if err != nil {
			return nil, err
		}
		val, err := fromWireTerm(*w.Val, depth+1)
		if err != nil {
			return nil, err
		}
		body, err := fromWireTerm(*w.Body, depth+1)
		if err != nil {
			return nil, err
		}
		return LetTerm{Name: w.Name, Type: ty, Val: val, Body: body}, nil
	default:
		return nil, fmt.Errorf("unknown term kind %q", w.Kind)
	}
}

// EncodeCert deterministically encodes c using pure Go stdlib JSON.
func EncodeCert(c Certificate) ([]byte, error) {
	wc := wireCertificate{
		Version:    c.Version,
		KernelHash: c.KernelHash,
	}
	if len(c.Decls) > 0 {
		wc.Decls = make([]wireDecl, len(c.Decls))
		for i, d := range c.Decls {
			wd := wireDecl{
				Kind:        d.Kind,
				Name:        d.Name,
				LevelParams: cloneStringSlice(d.LevelParams),
				UserTracked: d.UserTracked,
			}
			switch d.Kind {
			case DeclAxiom:
				wt, err := toWireTerm(d.Type)
				if err != nil {
					return nil, fmt.Errorf("decl %d (%s) type: %w", i, d.Name, err)
				}
				wd.Type = &wt
			case DeclDef:
				wt, err := toWireTerm(d.Type)
				if err != nil {
					return nil, fmt.Errorf("decl %d (%s) type: %w", i, d.Name, err)
				}
				wv, err := toWireTerm(d.Val)
				if err != nil {
					return nil, fmt.Errorf("decl %d (%s) val: %w", i, d.Name, err)
				}
				wd.Type = &wt
				wd.Val = &wv
			case DeclInductive:
				if d.Inductive == nil {
					return nil, fmt.Errorf("decl %d (%s): nil inductive body", i, d.Name)
				}
				it, err := toWireTerm(d.Inductive.Type)
				if err != nil {
					return nil, fmt.Errorf("decl %d (%s) inductive type: %w", i, d.Name, err)
				}
				wind := &wireInductiveDecl{
					Name:        d.Inductive.Name,
					LevelParams: cloneStringSlice(d.Inductive.LevelParams),
					NumParams:   d.Inductive.NumParams,
					Type:        it,
				}
				if len(d.Inductive.Ctors) > 0 {
					wind.Ctors = make([]wireCtorDecl, len(d.Inductive.Ctors))
					for ci, ct := range d.Inductive.Ctors {
						wct, err := toWireTerm(ct.Type)
						if err != nil {
							return nil, fmt.Errorf("decl %d (%s) ctor %s: %w", i, d.Name, ct.Name, err)
						}
						wind.Ctors[ci] = wireCtorDecl{Name: ct.Name, Type: wct}
					}
				}
				wd.Inductive = wind
			default:
				return nil, fmt.Errorf("decl %d (%s): unknown kind %q", i, d.Name, d.Kind)
			}
			wc.Decls[i] = wd
		}
	}
	if len(c.Theorems) > 0 {
		wc.Theorems = make([]wireTheoremCert, len(c.Theorems))
		for i, th := range c.Theorems {
			wp, err := toWireTerm(th.Prop)
			if err != nil {
				return nil, fmt.Errorf("theorem %d (%s) prop: %w", i, th.Name, err)
			}
			wpr, err := toWireTerm(th.Proof)
			if err != nil {
				return nil, fmt.Errorf("theorem %d (%s) proof: %w", i, th.Name, err)
			}
			wc.Theorems[i] = wireTheoremCert{
				Name:        th.Name,
				LevelParams: cloneStringSlice(th.LevelParams),
				Prop:        wp,
				Proof:       wpr,
			}
		}
	}
	return json.Marshal(wc)
}

// DecodeCert strictly decodes a Certificate encoded by EncodeCert (plain JSON
// or a single deterministic gzip member), rejecting unknown fields, trailing
// bytes, oversized payloads, and malformed level/term encodings.
func DecodeCert(b []byte) (Certificate, error) {
	if len(b) > maxCertBytes {
		return Certificate{}, fmt.Errorf("decode certificate: size %d exceeds maximum %d bytes", len(b), maxCertBytes)
	}
	if len(b) >= 2 && b[0] == 0x1f && b[1] == 0x8b {
		r := bytes.NewReader(b)
		gz, err := gzip.NewReader(r)
		if err != nil {
			return Certificate{}, fmt.Errorf("decode certificate: gzip: %w", err)
		}
		gz.Multistream(false)
		decoded, err := io.ReadAll(io.LimitReader(gz, maxDecodedCertBytes+1))
		if err != nil {
			_ = gz.Close()
			return Certificate{}, fmt.Errorf("decode certificate: gzip read: %w", err)
		}
		if len(decoded) > maxDecodedCertBytes {
			_ = gz.Close()
			return Certificate{}, fmt.Errorf("decode certificate: decompressed certificate exceeds maximum %d bytes", maxDecodedCertBytes)
		}
		if err := gz.Close(); err != nil {
			return Certificate{}, fmt.Errorf("decode certificate: gzip close: %w", err)
		}
		if r.Len() > 0 {
			return Certificate{}, fmt.Errorf("decode certificate: trailing data after gzip stream")
		}
		b = decoded
	}
	dec := json.NewDecoder(bytes.NewReader(b))
	dec.DisallowUnknownFields()
	var wc wireCertificate
	if err := dec.Decode(&wc); err != nil {
		return Certificate{}, fmt.Errorf("decode certificate: %w", err)
	}
	if err := dec.Decode(&struct{}{}); err != io.EOF {
		return Certificate{}, fmt.Errorf("decode certificate: trailing data")
	}

	c := Certificate{
		Version:    wc.Version,
		KernelHash: wc.KernelHash,
	}
	if len(wc.Decls) > 0 {
		c.Decls = make([]Decl, len(wc.Decls))
		for i, wd := range wc.Decls {
			d := Decl{
				Kind:        wd.Kind,
				Name:        wd.Name,
				LevelParams: cloneStringSlice(wd.LevelParams),
				UserTracked: wd.UserTracked,
			}
			switch wd.Kind {
			case DeclAxiom:
				if wd.Type == nil || wd.Val != nil || wd.Inductive != nil {
					return Certificate{}, fmt.Errorf("decl %d (%s): invalid axiom fields", i, wd.Name)
				}
				ty, err := fromWireTerm(*wd.Type, 0)
				if err != nil {
					return Certificate{}, fmt.Errorf("decl %d (%s) type: %w", i, wd.Name, err)
				}
				d.Type = ty
			case DeclDef:
				if wd.Type == nil || wd.Val == nil || wd.Inductive != nil {
					return Certificate{}, fmt.Errorf("decl %d (%s): invalid def fields", i, wd.Name)
				}
				ty, err := fromWireTerm(*wd.Type, 0)
				if err != nil {
					return Certificate{}, fmt.Errorf("decl %d (%s) type: %w", i, wd.Name, err)
				}
				val, err := fromWireTerm(*wd.Val, 0)
				if err != nil {
					return Certificate{}, fmt.Errorf("decl %d (%s) val: %w", i, wd.Name, err)
				}
				d.Type = ty
				d.Val = val
			case DeclInductive:
				if wd.Inductive == nil || wd.Type != nil || wd.Val != nil {
					return Certificate{}, fmt.Errorf("decl %d (%s): invalid inductive fields", i, wd.Name)
				}
				it, err := fromWireTerm(wd.Inductive.Type, 0)
				if err != nil {
					return Certificate{}, fmt.Errorf("decl %d (%s) inductive type: %w", i, wd.Name, err)
				}
				ind := &InductiveDecl{
					Name:        wd.Inductive.Name,
					LevelParams: cloneStringSlice(wd.Inductive.LevelParams),
					NumParams:   wd.Inductive.NumParams,
					Type:        it,
				}
				if len(wd.Inductive.Ctors) > 0 {
					ind.Ctors = make([]CtorDecl, len(wd.Inductive.Ctors))
					for ci, wct := range wd.Inductive.Ctors {
						cty, err := fromWireTerm(wct.Type, 0)
						if err != nil {
							return Certificate{}, fmt.Errorf("decl %d (%s) ctor %s: %w", i, wd.Name, wct.Name, err)
						}
						ind.Ctors[ci] = CtorDecl{Name: wct.Name, Type: cty}
					}
				}
				d.Inductive = ind
			default:
				return Certificate{}, fmt.Errorf("decl %d (%s): unknown kind %q", i, wd.Name, wd.Kind)
			}
			c.Decls[i] = d
		}
	}
	if len(wc.Theorems) > 0 {
		c.Theorems = make([]TheoremCert, len(wc.Theorems))
		for i, wth := range wc.Theorems {
			prop, err := fromWireTerm(wth.Prop, 0)
			if err != nil {
				return Certificate{}, fmt.Errorf("theorem %d (%s) prop: %w", i, wth.Name, err)
			}
			proof, err := fromWireTerm(wth.Proof, 0)
			if err != nil {
				return Certificate{}, fmt.Errorf("theorem %d (%s) proof: %w", i, wth.Name, err)
			}
			c.Theorems[i] = TheoremCert{
				Name:        wth.Name,
				LevelParams: cloneStringSlice(wth.LevelParams),
				Prop:        prop,
				Proof:       proof,
			}
		}
	}
	return c, nil
}

// VerifyCert strictly re-typechecks all declarations and theorem proofs in c
// against a private clone of env. env is never mutated on either success or failure.
// Any DeclAxiom inside an untrusted certificate is always tracked as userTracked=true
// so certificates cannot hide custom axioms from Theorem.UserAxioms().
func VerifyCert(env *Env, c Certificate) ([]Theorem, error) {
	if env == nil {
		return nil, fmt.Errorf("nil environment")
	}
	if c.Version != CertVersion {
		return nil, fmt.Errorf("unsupported certificate version %d (want %d)", c.Version, CertVersion)
	}
	if want := KernelHash(); c.KernelHash != want {
		return nil, fmt.Errorf("certificate kernel hash mismatch: got %q, want %q", c.KernelHash, want)
	}

	work := env.Clone()
	for i, d := range c.Decls {
		switch d.Kind {
		case DeclAxiom:
			// Untrusted certificates cannot mark custom axioms as untracked.
			if err := work.addAxiomInternal(d.Name, d.Type, d.LevelParams, false, true); err != nil {
				return nil, fmt.Errorf("cert decl %d (%s): %w", i, d.Name, err)
			}
		case DeclDef:
			if err := work.AddDef(d.Name, d.Type, d.Val, d.LevelParams); err != nil {
				return nil, fmt.Errorf("cert decl %d (%s): %w", i, d.Name, err)
			}
		case DeclInductive:
			if d.Inductive == nil {
				return nil, fmt.Errorf("cert decl %d (%s): nil inductive", i, d.Name)
			}
			if d.Name != "" && d.Inductive.Name != d.Name {
				return nil, fmt.Errorf("cert decl %d: name %q disagrees with inductive name %q", i, d.Name, d.Inductive.Name)
			}
			if err := work.AddInductive(*d.Inductive); err != nil {
				return nil, fmt.Errorf("cert decl %d (%s): %w", i, d.Name, err)
			}
		default:
			return nil, fmt.Errorf("cert decl %d (%s): unknown kind %q", i, d.Name, d.Kind)
		}
	}

	out := make([]Theorem, len(c.Theorems))
	for i, th := range c.Theorems {
		proved, err := work.ProveWithLevels(th.Name, th.Prop, th.Proof, th.LevelParams)
		if err != nil {
			return nil, fmt.Errorf("cert theorem %d (%s): %w", i, th.Name, err)
		}
		out[i] = proved
	}
	return out, nil
}
