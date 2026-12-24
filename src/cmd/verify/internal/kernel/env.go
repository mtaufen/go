// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package kernel

import (
	"fmt"
	"slices"
	"sort"
	"sync"
)

// Theorem is an LCF-encapsulated verified proposition. All fields are unexported;
// values with a valid proposition can only be created by the kernel's Prove,
// ProveWithLevels, CheckBatch, and VerifyCert functions.
type Theorem struct {
	name             string
	prop             Term
	levelParams      []string
	axioms           []string // all axioms referenced transitively (sorted, deduplicated)
	foundationAxioms []string // subset that are built-in Lean foundations
	userAxioms       []string // subset added with userTracked == true
}

// Name returns the theorem's name.
func (t Theorem) Name() string { return t.name }

// Prop returns an independent copy of the proved proposition.
func (t Theorem) Prop() Term { return cloneTerm(t.prop) }

// LevelParams returns a copy of the theorem's universe parameter names.
func (t Theorem) LevelParams() []string { return slices.Clone(t.levelParams) }

// Axioms returns a sorted, deduplicated copy of all axioms used transitively
// by this theorem's statement and proof (including built-in foundations).
func (t Theorem) Axioms() []string { return slices.Clone(t.axioms) }

// FoundationAxioms returns the subset of Axioms that are built-in Lean foundations
// (propext, Quot.sound, Classical.choice).
func (t Theorem) FoundationAxioms() []string { return slices.Clone(t.foundationAxioms) }

// UserAxioms returns the subset of Axioms added with userTracked == true.
func (t Theorem) UserAxioms() []string { return slices.Clone(t.userAxioms) }

type entryKind uint8

const (
	entryAxiom entryKind = iota
	entryDef
	entryInductive
	entryCtor
	entryRec
	entryQuotPrim
)

type declEntry struct {
	kind         entryKind
	name         string
	levelParams  []string
	ty           Term
	val          Term // entryDef only
	isFoundation bool // true only for propext, Quot.sound, Classical.choice
	userTracked  bool // true for AddAxiom(..., true)
	ind          *inductiveInfo
	ctor         *ctorInfo
	rec          *recInfo
	axioms       map[string]struct{} // transitive axioms referenced by this declaration
}

// Env holds the kernel's global environment of verified declarations.
// Env methods are safe for concurrent reads via CheckBatch and synchronized writes.
type Env struct {
	mu    sync.RWMutex
	decls map[string]*declEntry
}

// NewEnv constructs a fresh kernel environment populated with Lean's standard
// foundations: Eq, Nonempty, propext, Quot, Quot.mk, Quot.lift, Quot.sound,
// Quot.ind, and Classical.choice.
func NewEnv() *Env {
	e := &Env{
		decls: make(map[string]*declEntry),
	}
	if err := e.initFoundations(); err != nil {
		// Foundations are static kernel constants; failure indicates a kernel bug.
		panic("kernel: failed to initialize built-in foundations: " + err.Error())
	}
	return e
}

func (e *Env) initFoundations() error {
	u := Param("u")
	v := Param("v")

	// Eq.{u} : (α : Sort u) -> (a : α) -> (b : α) -> Prop
	//   | Eq.refl : (α : Sort u) -> (a : α) -> Eq.{u} α a a
	if err := e.AddInductive(InductiveDecl{
		Name:        "Eq",
		LevelParams: []string{"u"},
		NumParams:   2,
		Type:        Pi("α", Sort(u), Pi("a", Var(0), Pi("b", Var(1), Prop()))),
		Ctors: []CtorDecl{
			{
				Name: "Eq.refl",
				Type: Pi("α", Sort(u), Pi("a", Var(0),
					App(App(App(Const("Eq", u), Var(1)), Var(0)), Var(0)),
				)),
			},
		},
	}); err != nil {
		return err
	}

	// Nonempty.{u} : (α : Sort u) -> Prop
	//   | Nonempty.intro : (α : Sort u) -> α -> Nonempty.{u} α
	if err := e.AddInductive(InductiveDecl{
		Name:        "Nonempty",
		LevelParams: []string{"u"},
		NumParams:   1,
		Type:        Pi("α", Sort(u), Prop()),
		Ctors: []CtorDecl{
			{
				Name: "Nonempty.intro",
				Type: Pi("α", Sort(u), Arrow(Var(0), App(Const("Nonempty", u), Var(0)))),
			},
		},
	}); err != nil {
		return err
	}

	// propext : (a b : Prop) -> (a -> b) -> (b -> a) -> Eq.{1} Prop a b
	propextTy := Pi("a", Prop(),
		Pi("b", Prop(),
			Pi("hab", Arrow(Var(1), Var(0)),
				Pi("hba", Arrow(Var(1), Var(2)),
					App(App(App(Const("Eq", Succ(Zero())), Prop()), Var(3)), Var(2)),
				),
			),
		),
	)
	if err := e.addAxiomInternal("propext", propextTy, nil, true, false); err != nil {
		return err
	}

	// Quot.{u} : (α : Sort u) -> (r : α -> α -> Prop) -> Sort u
	quotTy := Pi("α", Sort(u),
		Pi("r", Arrow(Var(0), Arrow(Var(0), Prop())),
			Sort(u),
		),
	)
	if err := e.addQuotPrim("Quot", quotTy, []string{"u"}); err != nil {
		return err
	}

	// Quot.mk.{u} : (α : Sort u) -> (r : α -> α -> Prop) -> (a : α) -> Quot.{u} α r
	quotMkTy := Pi("α", Sort(u),
		Pi("r", Arrow(Var(0), Arrow(Var(0), Prop())),
			Pi("a", Var(1),
				App(App(Const("Quot", u), Var(2)), Var(1)),
			),
		),
	)
	if err := e.addQuotPrim("Quot.mk", quotMkTy, []string{"u"}); err != nil {
		return err
	}

	// Quot.lift.{u, v} :
	//   (α : Sort u) -> (r : α -> α -> Prop) -> (β : Sort v) ->
	//   (f : α -> β) -> (∀ a b : α, r a b -> Eq.{v} β (f a) (f b)) ->
	//   (q : Quot.{u} α r) -> β
	quotLiftTy := Pi("α", Sort(u),
		Pi("r", Arrow(Var(0), Arrow(Var(0), Prop())),
			Pi("β", Sort(v),
				Pi("f", Arrow(Var(2), Var(0)),
					Pi("h", Pi("a", Var(3),
						Pi("b", Var(4),
							Arrow(
								App(App(Var(4), Var(1)), Var(0)),
								App(App(App(Const("Eq", v), Var(3)), App(Var(2), Var(1))), App(Var(2), Var(0))),
							),
						),
					),
						Pi("q", App(App(Const("Quot", u), Var(4)), Var(3)),
							Var(3),
						),
					),
				),
			),
		),
	)
	if err := e.addQuotPrim("Quot.lift", quotLiftTy, []string{"u", "v"}); err != nil {
		return err
	}

	// Quot.sound.{u} :
	//   (α : Sort u) -> (r : α -> α -> Prop) -> (a b : α) ->
	//   r a b -> Eq.{u} (Quot.{u} α r) (Quot.mk.{u} α r a) (Quot.mk.{u} α r b)
	quotSoundTy := Pi("α", Sort(u),
		Pi("r", Arrow(Var(0), Arrow(Var(0), Prop())),
			Pi("a", Var(1),
				Pi("b", Var(2),
					Arrow(
						App(App(Var(2), Var(1)), Var(0)),
						App(App(App(Const("Eq", u),
							App(App(Const("Quot", u), Var(3)), Var(2))),
							App(App(App(Const("Quot.mk", u), Var(3)), Var(2)), Var(1))),
							App(App(App(Const("Quot.mk", u), Var(3)), Var(2)), Var(0))),
					),
				),
			),
		),
	)
	if err := e.addAxiomInternal("Quot.sound", quotSoundTy, []string{"u"}, true, false); err != nil {
		return err
	}

	// Quot.ind.{u} :
	//   (α : Sort u) -> (r : α -> α -> Prop) -> (β : Quot.{u} α r -> Prop) ->
	//   (∀ a : α, β (Quot.mk.{u} α r a)) -> ∀ q : Quot.{u} α r, β q
	quotIndTy := Pi("α", Sort(u),
		Pi("r", Arrow(Var(0), Arrow(Var(0), Prop())),
			Pi("β", Arrow(App(App(Const("Quot", u), Var(1)), Var(0)), Prop()),
				Pi("h", Pi("a", Var(2),
					App(Var(1), App(App(App(Const("Quot.mk", u), Var(3)), Var(2)), Var(0))),
				),
					Pi("q", App(App(Const("Quot", u), Var(3)), Var(2)),
						App(Var(2), Var(0)),
					),
				),
			),
		),
	)
	if err := e.addQuotPrim("Quot.ind", quotIndTy, []string{"u"}); err != nil {
		return err
	}

	// Classical.choice.{u} : (α : Sort u) -> Nonempty.{u} α -> α
	choiceTy := Pi("α", Sort(u),
		Arrow(App(Const("Nonempty", u), Var(0)), Var(0)),
	)
	if err := e.addAxiomInternal("Classical.choice", choiceTy, []string{"u"}, true, false); err != nil {
		return err
	}

	return nil
}

func (e *Env) cloneLocked() *Env {
	out := &Env{
		decls: make(map[string]*declEntry, len(e.decls)),
	}
	for k, v := range e.decls {
		out.decls[k] = v // declEntry is immutable once inserted
	}
	return out
}

// Clone returns an independent copy of e sharing immutable declaration entries.
func (e *Env) Clone() *Env {
	if e == nil {
		return NewEnv()
	}
	e.mu.RLock()
	defer e.mu.RUnlock()
	return e.cloneLocked()
}

// HasDecl reports whether name is declared in e.
func (e *Env) HasDecl(name string) bool {
	if e == nil {
		return false
	}
	e.mu.RLock()
	defer e.mu.RUnlock()
	_, ok := e.decls[name]
	return ok
}

// IsFoundationAxiom reports whether name is one of the built-in Lean foundation axioms.
func (e *Env) IsFoundationAxiom(name string) bool {
	if e == nil {
		return false
	}
	e.mu.RLock()
	defer e.mu.RUnlock()
	d, ok := e.decls[name]
	return ok && d.kind == entryAxiom && d.isFoundation
}

// Axioms returns a sorted list of all axiom names declared in e (including foundations).
func (e *Env) Axioms() []string {
	if e == nil {
		return nil
	}
	e.mu.RLock()
	defer e.mu.RUnlock()
	var out []string
	for name, d := range e.decls {
		if d.kind == entryAxiom {
			out = append(out, name)
		}
	}
	sort.Strings(out)
	return out
}

// UserAxioms returns a sorted list of axioms declared in e with userTracked == true.
func (e *Env) UserAxioms() []string {
	if e == nil {
		return nil
	}
	e.mu.RLock()
	defer e.mu.RUnlock()
	var out []string
	for name, d := range e.decls {
		if d.kind == entryAxiom && d.userTracked {
			out = append(out, name)
		}
	}
	sort.Strings(out)
	return out
}

func (e *Env) addQuotPrim(name string, ty Term, levelParams []string) error {
	e.mu.Lock()
	defer e.mu.Unlock()
	if _, exists := e.decls[name]; exists {
		return fmt.Errorf("duplicate declaration %q", name)
	}
	allowed, err := levelParamSet(levelParams)
	if err != nil {
		return err
	}
	ty = cloneTerm(ty)
	if err := validateTerm(ty, allowed); err != nil {
		return fmt.Errorf("quot prim %s: %w", name, err)
	}
	tc := newTypeChecker(e.decls, allowed)
	if _, err := tc.ensureSort(nil, ty); err != nil {
		return fmt.Errorf("quot prim %s type is not a sort: %w", name, err)
	}
	e.decls[name] = &declEntry{
		kind:        entryQuotPrim,
		name:        name,
		levelParams: slices.Clone(levelParams),
		ty:          ty,
		axioms:      collectTransitiveAxioms(e.decls, ty),
	}
	return nil
}

// AddAxiom declares an axiom with type ty. Built-in foundation axioms cannot be
// forged or redeclared through AddAxiom.
func (e *Env) AddAxiom(name string, ty Term, userTracked bool) error {
	if e == nil {
		return fmt.Errorf("nil environment")
	}
	return e.addAxiomInternal(name, ty, nil, false, userTracked)
}

func (e *Env) addAxiomInternal(name string, ty Term, levelParams []string, isFoundation, userTracked bool) error {
	if name == "" {
		return fmt.Errorf("empty axiom name")
	}
	allowed, err := levelParamSet(levelParams)
	if err != nil {
		return err
	}
	ty = cloneTerm(ty)
	if err := validateTerm(ty, allowed); err != nil {
		return fmt.Errorf("axiom %s: %w", name, err)
	}

	e.mu.Lock()
	defer e.mu.Unlock()
	if _, exists := e.decls[name]; exists {
		return fmt.Errorf("duplicate declaration %q", name)
	}
	tc := newTypeChecker(e.decls, allowed)
	if _, err := tc.ensureSort(nil, ty); err != nil {
		return fmt.Errorf("axiom %s type is not a sort: %w", name, err)
	}
	axs := collectTransitiveAxioms(e.decls, ty)
	axs[name] = struct{}{}
	e.decls[name] = &declEntry{
		kind:         entryAxiom,
		name:         name,
		levelParams:  slices.Clone(levelParams),
		ty:           ty,
		isFoundation: isFoundation,
		userTracked:  userTracked,
		axioms:       axs,
	}
	return nil
}

// AddDef verifies and registers a transparent definition name : ty := val.
func (e *Env) AddDef(name string, ty, val Term, levelParams []string) error {
	if e == nil {
		return fmt.Errorf("nil environment")
	}
	if name == "" {
		return fmt.Errorf("empty definition name")
	}
	allowed, err := levelParamSet(levelParams)
	if err != nil {
		return err
	}
	ty = cloneTerm(ty)
	val = cloneTerm(val)
	if err := validateTerm(ty, allowed); err != nil {
		return fmt.Errorf("def %s type: %w", name, err)
	}
	if err := validateTerm(val, allowed); err != nil {
		return fmt.Errorf("def %s value: %w", name, err)
	}

	e.mu.Lock()
	defer e.mu.Unlock()
	if _, exists := e.decls[name]; exists {
		return fmt.Errorf("duplicate declaration %q", name)
	}
	tc := newTypeChecker(e.decls, allowed)
	if _, err := tc.ensureSort(nil, ty); err != nil {
		return fmt.Errorf("def %s type is not a sort: %w", name, err)
	}
	inferred, err := tc.inferType(nil, val)
	if err != nil {
		return fmt.Errorf("def %s value: %w", name, err)
	}
	ok, err := tc.isDefEq(nil, inferred, ty)
	if err != nil {
		return fmt.Errorf("def %s type check: %w", name, err)
	}
	if !ok {
		return fmt.Errorf("def %s: value has type %s, expected %s", name, inferred, ty)
	}
	e.decls[name] = &declEntry{
		kind:        entryDef,
		name:        name,
		levelParams: slices.Clone(levelParams),
		ty:          ty,
		val:         val,
		axioms:      collectTransitiveAxioms(e.decls, ty, val),
	}
	return nil
}

// Prove checks that prop : Prop and proof : prop in e and returns an
// LCF-encapsulated Theorem. Prove does not mutate e.
func (e *Env) Prove(name string, prop, proof Term) (Theorem, error) {
	return e.ProveWithLevels(name, prop, proof, nil)
}

// ProveWithLevels checks a universe-polymorphic theorem statement and proof
// against e without mutating e.
func (e *Env) ProveWithLevels(name string, prop, proof Term, levelParams []string) (Theorem, error) {
	if e == nil {
		return Theorem{}, fmt.Errorf("nil environment")
	}
	e.mu.RLock()
	decls := e.cloneLocked().decls
	e.mu.RUnlock()
	return proveInDecls(decls, name, prop, proof, levelParams)
}

func proveInDecls(decls map[string]*declEntry, name string, prop, proof Term, levelParams []string) (Theorem, error) {
	if name == "" {
		return Theorem{}, fmt.Errorf("empty theorem name")
	}
	allowed, err := levelParamSet(levelParams)
	if err != nil {
		return Theorem{}, fmt.Errorf("theorem %s: %w", name, err)
	}
	prop = cloneTerm(prop)
	proof = cloneTerm(proof)
	if err := validateTerm(prop, allowed); err != nil {
		return Theorem{}, fmt.Errorf("theorem %s prop: %w", name, err)
	}
	if err := validateTerm(proof, allowed); err != nil {
		return Theorem{}, fmt.Errorf("theorem %s proof: %w", name, err)
	}

	tc := newTypeChecker(decls, allowed)
	sortLvl, err := tc.ensureSort(nil, prop)
	if err != nil {
		return Theorem{}, fmt.Errorf("theorem %s prop is not a sort: %w", name, err)
	}
	if !levelIsZero(sortLvl) {
		return Theorem{}, fmt.Errorf("theorem %s prop has sort %s, expected Prop", name, sortLvl)
	}

	inferred, err := tc.inferType(nil, proof)
	if err != nil {
		return Theorem{}, fmt.Errorf("theorem %s proof: %w", name, err)
	}
	ok, err := tc.isDefEq(nil, inferred, prop)
	if err != nil {
		return Theorem{}, fmt.Errorf("theorem %s type check: %w", name, err)
	}
	if !ok {
		return Theorem{}, fmt.Errorf("theorem %s: proof has type %s, expected %s", name, inferred, prop)
	}

	axSet := collectTransitiveAxioms(decls, prop, proof)
	var all, found, user []string
	for ax := range axSet {
		all = append(all, ax)
		if d, ok := decls[ax]; ok && d.kind == entryAxiom {
			if d.isFoundation {
				found = append(found, ax)
			} else if d.userTracked {
				user = append(user, ax)
			}
		}
	}
	sort.Strings(all)
	sort.Strings(found)
	sort.Strings(user)

	return Theorem{
		name:             name,
		prop:             prop,
		levelParams:      slices.Clone(levelParams),
		axioms:           all,
		foundationAxioms: found,
		userAxioms:       user,
	}, nil
}

func collectTransitiveAxioms(decls map[string]*declEntry, terms ...Term) map[string]struct{} {
	consts := make(map[string]struct{})
	for _, t := range terms {
		collectConsts(t, consts)
	}
	out := make(map[string]struct{})
	for name := range consts {
		d, ok := decls[name]
		if !ok {
			continue
		}
		for ax := range d.axioms {
			out[ax] = struct{}{}
		}
	}
	return out
}
