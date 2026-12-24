// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package kernel implements a pure-Go CIC-lite dependent type theory (DTT)
// proof kernel with LCF-style Theorem encapsulation, impredicative
// proof-irrelevant Prop, inductive types with strict positivity checking,
// Lean-standard foundations (propext, Quot/Quot.sound, Classical.choice),
// deterministic parallel batch checking, and verifiable certificates.
//
// This package is the Trusted Computing Base (TCB) of cmd/verify and depends
// strictly on the Go standard library.
package kernel

import (
	"fmt"
	"slices"
	"strconv"
	"strings"
)

// Level represents a universe level expression.
type Level interface {
	isLevel()
	String() string
}

// LevelZero is universe level 0 (Sort(0) = Prop).
type LevelZero struct{}

// LevelSucc is the successor universe level (u + 1).
type LevelSucc struct {
	Inner Level
}

// LevelMax is the maximum universe level (max u v).
type LevelMax struct {
	Left  Level
	Right Level
}

// LevelIMax is the impredicative maximum universe level (imax u v):
// evaluates to 0 when v == 0, and max u v when v > 0.
type LevelIMax struct {
	Left  Level
	Right Level
}

// LevelParam is a universe parameter variable.
type LevelParam struct {
	Name string
}

func (LevelZero) isLevel()  {}
func (LevelSucc) isLevel()  {}
func (LevelMax) isLevel()   {}
func (LevelIMax) isLevel()  {}
func (LevelParam) isLevel() {}

func (LevelZero) String() string { return "0" }
func (l LevelSucc) String() string {
	k, base := unpackSucc(l)
	if _, ok := base.(LevelZero); ok {
		return strconv.Itoa(k)
	}
	return fmt.Sprintf("(%s+%d)", base, k)
}
func (l LevelMax) String() string   { return fmt.Sprintf("(max %s %s)", l.Left, l.Right) }
func (l LevelIMax) String() string  { return fmt.Sprintf("(imax %s %s)", l.Left, l.Right) }
func (l LevelParam) String() string { return l.Name }

// Zero returns universe level 0.
func Zero() Level { return LevelZero{} }

// Succ returns the successor of l.
func Succ(l Level) Level { return LevelSucc{Inner: l} }

// Max returns the maximum of l and r.
func Max(l, r Level) Level { return LevelMax{Left: l, Right: r} }

// IMax returns the impredicative maximum of l and r.
func IMax(l, r Level) Level { return LevelIMax{Left: l, Right: r} }

// Param returns a named universe parameter level.
func Param(name string) Level { return LevelParam{Name: name} }

func cloneLevel(l Level) Level {
	switch l := l.(type) {
	case nil:
		return nil
	case LevelZero, LevelParam:
		return l
	case LevelSucc:
		return LevelSucc{Inner: cloneLevel(l.Inner)}
	case LevelMax:
		return LevelMax{Left: cloneLevel(l.Left), Right: cloneLevel(l.Right)}
	case LevelIMax:
		return LevelIMax{Left: cloneLevel(l.Left), Right: cloneLevel(l.Right)}
	default:
		return nil
	}
}

func cloneLevels(ls []Level) []Level {
	if len(ls) == 0 {
		return nil
	}
	out := make([]Level, len(ls))
	for i, l := range ls {
		out[i] = cloneLevel(l)
	}
	return out
}

func validateLevel(l Level, allowed map[string]bool) error {
	switch l := l.(type) {
	case nil:
		return fmt.Errorf("nil universe level")
	case LevelZero:
		return nil
	case LevelSucc:
		return validateLevel(l.Inner, allowed)
	case LevelMax:
		if err := validateLevel(l.Left, allowed); err != nil {
			return err
		}
		return validateLevel(l.Right, allowed)
	case LevelIMax:
		if err := validateLevel(l.Left, allowed); err != nil {
			return err
		}
		return validateLevel(l.Right, allowed)
	case LevelParam:
		if l.Name == "" {
			return fmt.Errorf("empty universe parameter name")
		}
		if allowed != nil && !allowed[l.Name] {
			return fmt.Errorf("unbound universe parameter %q", l.Name)
		}
		return nil
	default:
		return fmt.Errorf("unknown universe level type %T", l)
	}
}

func unpackSucc(l Level) (int, Level) {
	k := 0
	for {
		s, ok := l.(LevelSucc)
		if !ok {
			return k, l
		}
		k++
		l = s.Inner
	}
}

func mkSuccN(base Level, k int) Level {
	out := base
	for i := 0; i < k; i++ {
		out = LevelSucc{Inner: out}
	}
	return out
}

func levelAlwaysPositive(l Level) bool {
	switch l := l.(type) {
	case LevelSucc:
		return true
	case LevelMax:
		return levelAlwaysPositive(l.Left) || levelAlwaysPositive(l.Right)
	case LevelIMax:
		return levelAlwaysPositive(l.Right)
	default:
		return false
	}
}

func levelSyntacticZero(l Level) bool {
	switch l := l.(type) {
	case LevelZero:
		return true
	case LevelMax:
		return levelSyntacticZero(l.Left) && levelSyntacticZero(l.Right)
	case LevelIMax:
		return levelSyntacticZero(l.Right)
	default:
		return false
	}
}

func levelSyntacticEq(a, b Level) bool {
	switch a := a.(type) {
	case LevelZero:
		_, ok := b.(LevelZero)
		return ok
	case LevelParam:
		bp, ok := b.(LevelParam)
		return ok && a.Name == bp.Name
	case LevelSucc:
		bs, ok := b.(LevelSucc)
		return ok && levelSyntacticEq(a.Inner, bs.Inner)
	case LevelMax:
		bm, ok := b.(LevelMax)
		return ok && levelSyntacticEq(a.Left, bm.Left) && levelSyntacticEq(a.Right, bm.Right)
	case LevelIMax:
		bi, ok := b.(LevelIMax)
		return ok && levelSyntacticEq(a.Left, bi.Left) && levelSyntacticEq(a.Right, bi.Right)
	default:
		return false
	}
}

// normalizeLevel simplifies a universe level expression without losing semantics.
func normalizeLevel(l Level) Level {
	switch l := l.(type) {
	case LevelZero, LevelParam:
		return l
	case LevelSucc:
		return LevelSucc{Inner: normalizeLevel(l.Inner)}
	case LevelMax:
		a := normalizeLevel(l.Left)
		b := normalizeLevel(l.Right)
		if levelSyntacticZero(a) {
			return b
		}
		if levelSyntacticZero(b) {
			return a
		}
		if levelSyntacticEq(a, b) {
			return a
		}
		if ka, ba := unpackSucc(a); ka > 0 {
			if kb, bb := unpackSucc(b); kb > 0 && levelSyntacticEq(ba, bb) {
				if ka >= kb {
					return a
				}
				return b
			}
		}
		return LevelMax{Left: a, Right: b}
	case LevelIMax:
		a := normalizeLevel(l.Left)
		b := normalizeLevel(l.Right)
		if levelSyntacticZero(b) {
			return LevelZero{}
		}
		if levelAlwaysPositive(b) {
			return normalizeLevel(LevelMax{Left: a, Right: b})
		}
		if levelSyntacticZero(a) {
			return b
		}
		if levelSyntacticEq(a, b) {
			return a
		}
		return LevelIMax{Left: a, Right: b}
	default:
		return l
	}
}

func substLevelParam(l Level, name string, replacement Level) Level {
	switch l := l.(type) {
	case LevelZero:
		return l
	case LevelParam:
		if l.Name == name {
			return cloneLevel(replacement)
		}
		return l
	case LevelSucc:
		return LevelSucc{Inner: substLevelParam(l.Inner, name, replacement)}
	case LevelMax:
		return LevelMax{
			Left:  substLevelParam(l.Left, name, replacement),
			Right: substLevelParam(l.Right, name, replacement),
		}
	case LevelIMax:
		return LevelIMax{
			Left:  substLevelParam(l.Left, name, replacement),
			Right: substLevelParam(l.Right, name, replacement),
		}
	default:
		return l
	}
}

func substLevelParams(l Level, params []string, args []Level) Level {
	if len(params) == 0 {
		return cloneLevel(l)
	}
	switch l := l.(type) {
	case LevelZero:
		return l
	case LevelParam:
		for i, p := range params {
			if p == l.Name {
				return cloneLevel(args[i])
			}
		}
		return l
	case LevelSucc:
		return LevelSucc{Inner: substLevelParams(l.Inner, params, args)}
	case LevelMax:
		return LevelMax{
			Left:  substLevelParams(l.Left, params, args),
			Right: substLevelParams(l.Right, params, args),
		}
	case LevelIMax:
		return LevelIMax{
			Left:  substLevelParams(l.Left, params, args),
			Right: substLevelParams(l.Right, params, args),
		}
	default:
		return l
	}
}

func firstLevelParam(l Level) (string, bool) {
	switch l := l.(type) {
	case LevelParam:
		return l.Name, true
	case LevelSucc:
		return firstLevelParam(l.Inner)
	case LevelMax:
		if p, ok := firstLevelParam(l.Left); ok {
			return p, true
		}
		return firstLevelParam(l.Right)
	case LevelIMax:
		if p, ok := firstLevelParam(l.Right); ok {
			return p, true
		}
		return firstLevelParam(l.Left)
	default:
		return "", false
	}
}

func findIMaxSplitParam(l Level) (string, bool) {
	switch l := l.(type) {
	case LevelSucc:
		return findIMaxSplitParam(l.Inner)
	case LevelMax:
		if p, ok := findIMaxSplitParam(l.Left); ok {
			return p, true
		}
		return findIMaxSplitParam(l.Right)
	case LevelIMax:
		if p, ok := firstLevelParam(l.Right); ok {
			return p, true
		}
		return findIMaxSplitParam(l.Left)
	default:
		return "", false
	}
}

type levelAtom struct {
	param  string // "" means constant 0
	offset int
}

// flattenMaxAtoms expands a normalized IMax-free level into max-of-atoms.
func flattenMaxAtoms(l Level, addOffset int, out *[]levelAtom) bool {
	switch l := l.(type) {
	case LevelZero:
		*out = append(*out, levelAtom{param: "", offset: addOffset})
		return true
	case LevelParam:
		*out = append(*out, levelAtom{param: l.Name, offset: addOffset})
		return true
	case LevelSucc:
		return flattenMaxAtoms(l.Inner, addOffset+1, out)
	case LevelMax:
		return flattenMaxAtoms(l.Left, addOffset, out) && flattenMaxAtoms(l.Right, addOffset, out)
	default:
		return false
	}
}

const maxLevelSplitDepth = 12

func levelLeqRec(a, b Level, depth int) bool {
	a = normalizeLevel(a)
	b = normalizeLevel(b)
	if levelSyntacticEq(a, b) || levelSyntacticZero(a) {
		return true
	}
	if p, ok := findIMaxSplitParam(a); ok {
		if depth >= maxLevelSplitDepth {
			return false
		}
		return levelLeqRec(substLevelParam(a, p, LevelZero{}), substLevelParam(b, p, LevelZero{}), depth+1) &&
			levelLeqRec(substLevelParam(a, p, LevelSucc{Inner: LevelParam{Name: p}}), substLevelParam(b, p, LevelSucc{Inner: LevelParam{Name: p}}), depth+1)
	}
	if p, ok := findIMaxSplitParam(b); ok {
		if depth >= maxLevelSplitDepth {
			return false
		}
		return levelLeqRec(substLevelParam(a, p, LevelZero{}), substLevelParam(b, p, LevelZero{}), depth+1) &&
			levelLeqRec(substLevelParam(a, p, LevelSucc{Inner: LevelParam{Name: p}}), substLevelParam(b, p, LevelSucc{Inner: LevelParam{Name: p}}), depth+1)
	}
	var aAtoms, bAtoms []levelAtom
	if !flattenMaxAtoms(a, 0, &aAtoms) || !flattenMaxAtoms(b, 0, &bAtoms) {
		return false
	}
	for _, aa := range aAtoms {
		covered := false
		for _, ba := range bAtoms {
			if aa.param == "" {
				// Constant offset <= ba.param + ba.offset for all valuations iff offset <= ba.offset.
				if aa.offset <= ba.offset {
					covered = true
					break
				}
			} else if aa.param == ba.param && aa.offset <= ba.offset {
				covered = true
				break
			}
		}
		if !covered {
			return false
		}
	}
	return true
}

// levelLeq reports whether a <= b for all natural-number assignments to universe parameters.
func levelLeq(a, b Level) bool {
	if a == nil || b == nil {
		return false
	}
	return levelLeqRec(a, b, 0)
}

// levelEq reports whether a and b are semantically equal for all universe instantiations.
func levelEq(a, b Level) bool {
	if a == nil || b == nil {
		return false
	}
	if levelSyntacticEq(a, b) {
		return true
	}
	return levelLeqRec(a, b, 0) && levelLeqRec(b, a, 0)
}

func levelIsZero(l Level) bool {
	return l != nil && levelLeq(l, LevelZero{})
}

// levelIsNonZero reports whether l is guaranteed strictly positive (>= 1)
// for all natural-number assignments to universe parameters.
func levelIsNonZero(l Level) bool {
	return l != nil && levelAlwaysPositive(normalizeLevel(l))
}

func freshLevelParam(existing []string, base string) string {
	if !slices.Contains(existing, base) {
		return base
	}
	for i := 1; ; i++ {
		cand := fmt.Sprintf("%s_%d", base, i)
		if !slices.Contains(existing, cand) {
			return cand
		}
	}
}

func levelSliceToParams(params []string) []Level {
	if len(params) == 0 {
		return nil
	}
	out := make([]Level, len(params))
	for i, p := range params {
		out[i] = LevelParam{Name: p}
	}
	return out
}

// Term represents a CIC-lite dependent type theory term using de Bruijn indices.
type Term interface {
	isTerm()
	String() string
}

// SortTerm is Sort(Level). Sort(0) is impredicative, proof-irrelevant Prop.
type SortTerm struct {
	Level Level
}

// VarTerm is a de Bruijn indexed variable (0 = innermost enclosing binder).
type VarTerm struct {
	Index int
}

// ConstTerm is a reference to a declared constant, possibly instantiated with universe levels.
type ConstTerm struct {
	Name   string
	Levels []Level
}

// AppTerm is function application (Fn Arg).
type AppTerm struct {
	Fn  Term
	Arg Term
}

// LamTerm is lambda abstraction (fun Name : Type => Body).
type LamTerm struct {
	Name string
	Type Term
	Body Term
}

// PiTerm is a dependent function type ((Name : Type) -> Body).
type PiTerm struct {
	Name string
	Type Term
	Body Term
}

// LetTerm is a let-binding (let Name : Type := Val in Body).
type LetTerm struct {
	Name string
	Type Term
	Val  Term
	Body Term
}

func (SortTerm) isTerm()  {}
func (VarTerm) isTerm()   {}
func (ConstTerm) isTerm() {}
func (AppTerm) isTerm()   {}
func (LamTerm) isTerm()   {}
func (PiTerm) isTerm()    {}
func (LetTerm) isTerm()   {}

func (t SortTerm) String() string {
	if levelIsZero(t.Level) {
		return "Prop"
	}
	return fmt.Sprintf("Sort(%s)", t.Level)
}

func (t VarTerm) String() string { return fmt.Sprintf("#%d", t.Index) }

func (t ConstTerm) String() string {
	if len(t.Levels) == 0 {
		return t.Name
	}
	parts := make([]string, len(t.Levels))
	for i, l := range t.Levels {
		parts[i] = l.String()
	}
	return fmt.Sprintf("%s.{%s}", t.Name, strings.Join(parts, ","))
}

func (t AppTerm) String() string { return fmt.Sprintf("(%s %s)", t.Fn, t.Arg) }
func (t LamTerm) String() string { return fmt.Sprintf("(λ %s : %s => %s)", t.Name, t.Type, t.Body) }
func (t PiTerm) String() string  { return fmt.Sprintf("(Π %s : %s -> %s)", t.Name, t.Type, t.Body) }
func (t LetTerm) String() string {
	return fmt.Sprintf("(let %s : %s := %s in %s)", t.Name, t.Type, t.Val, t.Body)
}

// Prop returns Sort(0), the impredicative proof-irrelevant proposition universe.
func Prop() Term { return SortTerm{Level: LevelZero{}} }

// Sort returns Sort(l).
func Sort(l Level) Term { return SortTerm{Level: cloneLevel(l)} }

// Type returns Sort(l + 1).
func Type(l Level) Term { return SortTerm{Level: LevelSucc{Inner: cloneLevel(l)}} }

// Var returns a de Bruijn variable term.
func Var(idx int) Term { return VarTerm{Index: idx} }

// Const returns a constant reference term with an independent copy of levels.
func Const(name string, levels ...Level) Term {
	return ConstTerm{Name: name, Levels: cloneLevels(levels)}
}

// App returns the application of fn to arg.
func App(fn, arg Term) Term { return AppTerm{Fn: fn, Arg: arg} }

// Lam returns a lambda abstraction term.
func Lam(name string, ty, body Term) Term { return LamTerm{Name: name, Type: ty, Body: body} }

// Pi returns a dependent product (Π) term.
func Pi(name string, ty, body Term) Term { return PiTerm{Name: name, Type: ty, Body: body} }

// Arrow returns the non-dependent function type dom -> cod, shifting cod's free variables by +1.
func Arrow(dom, cod Term) Term { return PiTerm{Name: "_", Type: dom, Body: shift(cod, 1, 0)} }

// Let returns a let-binding term.
func Let(name string, ty, val, body Term) Term {
	return LetTerm{Name: name, Type: ty, Val: val, Body: body}
}

func cloneTerm(t Term) Term {
	switch t := t.(type) {
	case nil:
		return nil
	case SortTerm:
		return SortTerm{Level: cloneLevel(t.Level)}
	case VarTerm:
		return t
	case ConstTerm:
		return ConstTerm{Name: t.Name, Levels: cloneLevels(t.Levels)}
	case AppTerm:
		return AppTerm{Fn: cloneTerm(t.Fn), Arg: cloneTerm(t.Arg)}
	case LamTerm:
		return LamTerm{Name: t.Name, Type: cloneTerm(t.Type), Body: cloneTerm(t.Body)}
	case PiTerm:
		return PiTerm{Name: t.Name, Type: cloneTerm(t.Type), Body: cloneTerm(t.Body)}
	case LetTerm:
		return LetTerm{Name: t.Name, Type: cloneTerm(t.Type), Val: cloneTerm(t.Val), Body: cloneTerm(t.Body)}
	default:
		return nil
	}
}

func validateTerm(t Term, allowedLevels map[string]bool) error {
	switch t := t.(type) {
	case nil:
		return fmt.Errorf("nil term")
	case SortTerm:
		return validateLevel(t.Level, allowedLevels)
	case VarTerm:
		if t.Index < 0 {
			return fmt.Errorf("negative de Bruijn index %d", t.Index)
		}
		return nil
	case ConstTerm:
		if t.Name == "" {
			return fmt.Errorf("empty constant name")
		}
		for _, l := range t.Levels {
			if err := validateLevel(l, allowedLevels); err != nil {
				return fmt.Errorf("const %s level: %w", t.Name, err)
			}
		}
		return nil
	case AppTerm:
		if err := validateTerm(t.Fn, allowedLevels); err != nil {
			return err
		}
		return validateTerm(t.Arg, allowedLevels)
	case LamTerm:
		if err := validateTerm(t.Type, allowedLevels); err != nil {
			return err
		}
		return validateTerm(t.Body, allowedLevels)
	case PiTerm:
		if err := validateTerm(t.Type, allowedLevels); err != nil {
			return err
		}
		return validateTerm(t.Body, allowedLevels)
	case LetTerm:
		if err := validateTerm(t.Type, allowedLevels); err != nil {
			return err
		}
		if err := validateTerm(t.Val, allowedLevels); err != nil {
			return err
		}
		return validateTerm(t.Body, allowedLevels)
	default:
		return fmt.Errorf("unknown term type %T", t)
	}
}

// shift adjusts de Bruijn indices >= cutoff by delta.
func shift(t Term, delta, cutoff int) Term {
	if t == nil || delta == 0 {
		return t
	}
	switch t := t.(type) {
	case SortTerm, ConstTerm:
		return t
	case VarTerm:
		if t.Index >= cutoff {
			return VarTerm{Index: t.Index + delta}
		}
		return t
	case AppTerm:
		return AppTerm{Fn: shift(t.Fn, delta, cutoff), Arg: shift(t.Arg, delta, cutoff)}
	case LamTerm:
		return LamTerm{Name: t.Name, Type: shift(t.Type, delta, cutoff), Body: shift(t.Body, delta, cutoff+1)}
	case PiTerm:
		return PiTerm{Name: t.Name, Type: shift(t.Type, delta, cutoff), Body: shift(t.Body, delta, cutoff+1)}
	case LetTerm:
		return LetTerm{
			Name: t.Name,
			Type: shift(t.Type, delta, cutoff),
			Val:  shift(t.Val, delta, cutoff),
			Body: shift(t.Body, delta, cutoff+1),
		}
	default:
		return t
	}
}

// substAt replaces Var(depth) with replacement (shifted by depth) and decrements variables > depth by 1.
func substAt(t Term, depth int, replacement Term) Term {
	switch t := t.(type) {
	case SortTerm, ConstTerm:
		return t
	case VarTerm:
		if t.Index == depth {
			return shift(replacement, depth, 0)
		}
		if t.Index > depth {
			return VarTerm{Index: t.Index - 1}
		}
		return t
	case AppTerm:
		return AppTerm{Fn: substAt(t.Fn, depth, replacement), Arg: substAt(t.Arg, depth, replacement)}
	case LamTerm:
		return LamTerm{
			Name: t.Name,
			Type: substAt(t.Type, depth, replacement),
			Body: substAt(t.Body, depth+1, replacement),
		}
	case PiTerm:
		return PiTerm{
			Name: t.Name,
			Type: substAt(t.Type, depth, replacement),
			Body: substAt(t.Body, depth+1, replacement),
		}
	case LetTerm:
		return LetTerm{
			Name: t.Name,
			Type: substAt(t.Type, depth, replacement),
			Val:  substAt(t.Val, depth, replacement),
			Body: substAt(t.Body, depth+1, replacement),
		}
	default:
		return t
	}
}

// instantiate substitutes arg for Var(0) in body.
func instantiate(body, arg Term) Term {
	return substAt(body, 0, arg)
}

func substTermLevels(t Term, params []string, args []Level) Term {
	if t == nil || len(params) == 0 {
		return cloneTerm(t)
	}
	switch t := t.(type) {
	case SortTerm:
		return SortTerm{Level: substLevelParams(t.Level, params, args)}
	case VarTerm:
		return t
	case ConstTerm:
		if len(t.Levels) == 0 {
			return t
		}
		lvls := make([]Level, len(t.Levels))
		for i, l := range t.Levels {
			lvls[i] = substLevelParams(l, params, args)
		}
		return ConstTerm{Name: t.Name, Levels: lvls}
	case AppTerm:
		return AppTerm{
			Fn:  substTermLevels(t.Fn, params, args),
			Arg: substTermLevels(t.Arg, params, args),
		}
	case LamTerm:
		return LamTerm{
			Name: t.Name,
			Type: substTermLevels(t.Type, params, args),
			Body: substTermLevels(t.Body, params, args),
		}
	case PiTerm:
		return PiTerm{
			Name: t.Name,
			Type: substTermLevels(t.Type, params, args),
			Body: substTermLevels(t.Body, params, args),
		}
	case LetTerm:
		return LetTerm{
			Name: t.Name,
			Type: substTermLevels(t.Type, params, args),
			Val:  substTermLevels(t.Val, params, args),
			Body: substTermLevels(t.Body, params, args),
		}
	default:
		return nil
	}
}

// TermsAlphaEq reports whether a and b are syntactically alpha-equivalent
// (ignoring binder names and level equivalence). It is read-only and never
// mutates any environment.
func TermsAlphaEq(a, b Term) bool {
	return alphaEq(a, b)
}

// alphaEq reports whether a and b are syntactically equal modulo binder names and level equivalence.
func alphaEq(a, b Term) bool {
	if a == nil || b == nil {
		return a == nil && b == nil
	}
	switch a := a.(type) {
	case SortTerm:
		bs, ok := b.(SortTerm)
		return ok && levelEq(a.Level, bs.Level)
	case VarTerm:
		bv, ok := b.(VarTerm)
		return ok && a.Index == bv.Index
	case ConstTerm:
		bc, ok := b.(ConstTerm)
		if !ok || a.Name != bc.Name || len(a.Levels) != len(bc.Levels) {
			return false
		}
		for i := range a.Levels {
			if !levelEq(a.Levels[i], bc.Levels[i]) {
				return false
			}
		}
		return true
	case AppTerm:
		ba, ok := b.(AppTerm)
		return ok && alphaEq(a.Fn, ba.Fn) && alphaEq(a.Arg, ba.Arg)
	case LamTerm:
		bl, ok := b.(LamTerm)
		return ok && alphaEq(a.Type, bl.Type) && alphaEq(a.Body, bl.Body)
	case PiTerm:
		bp, ok := b.(PiTerm)
		return ok && alphaEq(a.Type, bp.Type) && alphaEq(a.Body, bp.Body)
	case LetTerm:
		bl, ok := b.(LetTerm)
		return ok && alphaEq(a.Type, bl.Type) && alphaEq(a.Val, bl.Val) && alphaEq(a.Body, bl.Body)
	default:
		return false
	}
}

func occursConst(name string, t Term) bool {
	switch t := t.(type) {
	case nil, SortTerm, VarTerm:
		return false
	case ConstTerm:
		return t.Name == name
	case AppTerm:
		return occursConst(name, t.Fn) || occursConst(name, t.Arg)
	case LamTerm:
		return occursConst(name, t.Type) || occursConst(name, t.Body)
	case PiTerm:
		return occursConst(name, t.Type) || occursConst(name, t.Body)
	case LetTerm:
		return occursConst(name, t.Type) || occursConst(name, t.Val) || occursConst(name, t.Body)
	default:
		return false
	}
}

func hasFreeVar(t Term, target int) bool {
	switch t := t.(type) {
	case nil, SortTerm, ConstTerm:
		return false
	case VarTerm:
		return t.Index == target
	case AppTerm:
		return hasFreeVar(t.Fn, target) || hasFreeVar(t.Arg, target)
	case LamTerm:
		return hasFreeVar(t.Type, target) || hasFreeVar(t.Body, target+1)
	case PiTerm:
		return hasFreeVar(t.Type, target) || hasFreeVar(t.Body, target+1)
	case LetTerm:
		return hasFreeVar(t.Type, target) || hasFreeVar(t.Val, target) || hasFreeVar(t.Body, target+1)
	default:
		return false
	}
}

func collectConsts(t Term, out map[string]struct{}) {
	switch t := t.(type) {
	case nil, SortTerm, VarTerm:
	case ConstTerm:
		out[t.Name] = struct{}{}
	case AppTerm:
		collectConsts(t.Fn, out)
		collectConsts(t.Arg, out)
	case LamTerm:
		collectConsts(t.Type, out)
		collectConsts(t.Body, out)
	case PiTerm:
		collectConsts(t.Type, out)
		collectConsts(t.Body, out)
	case LetTerm:
		collectConsts(t.Type, out)
		collectConsts(t.Val, out)
		collectConsts(t.Body, out)
	}
}

func appSpine(t Term) (Term, []Term) {
	var rev []Term
	cur := t
	for {
		a, ok := cur.(AppTerm)
		if !ok {
			break
		}
		rev = append(rev, a.Arg)
		cur = a.Fn
	}
	if len(rev) == 0 {
		return cur, nil
	}
	slices.Reverse(rev)
	return cur, rev
}

func mkApps(fn Term, args []Term) Term {
	out := fn
	for _, a := range args {
		out = AppTerm{Fn: out, Arg: a}
	}
	return out
}

func levelParamSet(params []string) (map[string]bool, error) {
	set := make(map[string]bool, len(params))
	for _, p := range params {
		if p == "" {
			return nil, fmt.Errorf("empty universe parameter name")
		}
		if set[p] {
			return nil, fmt.Errorf("duplicate universe parameter %q", p)
		}
		set[p] = true
	}
	return set, nil
}
