// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package kernel

import (
	"bytes"
	"compress/gzip"
	"encoding/json"
	"fmt"
	"reflect"
	"slices"
	"strings"
	"testing"
)

func mustAddInductive(t *testing.T, env *Env, decl InductiveDecl) {
	t.Helper()
	if err := env.AddInductive(decl); err != nil {
		t.Fatalf("AddInductive(%s) failed: %v", decl.Name, err)
	}
}

func mustAddDef(t *testing.T, env *Env, name string, ty, val Term, levelParams []string) {
	t.Helper()
	if err := env.AddDef(name, ty, val, levelParams); err != nil {
		t.Fatalf("AddDef(%s) failed: %v", name, err)
	}
}

func mustAddAxiom(t *testing.T, env *Env, name string, ty Term, userTracked bool) {
	t.Helper()
	if err := env.AddAxiom(name, ty, userTracked); err != nil {
		t.Fatalf("AddAxiom(%s) failed: %v", name, err)
	}
}

func mustProve(t *testing.T, env *Env, name string, prop, proof Term) Theorem {
	t.Helper()
	th, err := env.Prove(name, prop, proof)
	if err != nil {
		t.Fatalf("Prove(%s) failed: %v", name, err)
	}
	return th
}

func eqApp(lvl Level, ty, a, b Term) Term {
	return App(App(App(Const("Eq", lvl), ty), a), b)
}

func eqRefl(lvl Level, ty, a Term) Term {
	return App(App(Const("Eq.refl", lvl), ty), a)
}

func addNat(t *testing.T, env *Env) {
	t.Helper()
	nat := Const("Nat")
	mustAddInductive(t, env, InductiveDecl{
		Name:      "Nat",
		NumParams: 0,
		Type:      Type(Zero()),
		Ctors: []CtorDecl{
			{Name: "Nat.zero", Type: nat},
			{Name: "Nat.succ", Type: Arrow(nat, nat)},
		},
	})
}

func addFalseTrue(t *testing.T, env *Env) {
	t.Helper()
	mustAddInductive(t, env, InductiveDecl{
		Name:      "False",
		NumParams: 0,
		Type:      Prop(),
		Ctors:     nil,
	})
	mustAddInductive(t, env, InductiveDecl{
		Name:      "True",
		NumParams: 0,
		Type:      Prop(),
		Ctors: []CtorDecl{
			{Name: "True.intro", Type: Const("True")},
		},
	})
}

func addNatAdd(t *testing.T, env *Env) {
	t.Helper()
	nat := Const("Nat")
	succ := Const("Nat.succ")
	// add (m n : Nat) : Nat := Nat.rec (fun _ => Nat) n (fun _ ih => Nat.succ ih) m
	motive := Lam("_", nat, nat)
	step := Lam("_", nat, Lam("ih", nat, App(succ, Var(0))))
	addVal := Lam("m", nat, Lam("n", nat,
		App(App(App(App(Const("Nat.rec", Succ(Zero())), motive), Var(0)), step), Var(1)),
	))
	mustAddDef(t, env, "Nat.add", Arrow(nat, Arrow(nat, nat)), addVal, nil)
}

func TestBasicDTTAndProofIrrelevance(t *testing.T) {
	env := NewEnv()
	addFalseTrue(t, env)
	addNat(t, env)
	addNatAdd(t, env)

	// Verify LCF encapsulation: Theorem has no exported fields.
	thType := reflect.TypeOf(Theorem{})
	for i := 0; i < thType.NumField(); i++ {
		if thType.Field(i).IsExported() {
			t.Fatalf("Theorem exposes exported field %q", thType.Field(i).Name)
		}
	}

	// 1. Propositional identity: ∀ (P : Prop), P -> P
	idProp := Pi("P", Prop(), Arrow(Var(0), Var(0)))
	idProof := Lam("P", Prop(), Lam("h", Var(0), Var(0)))
	thID := mustProve(t, env, "prop_id", idProp, idProof)
	if len(thID.Axioms()) != 0 {
		t.Fatalf("prop_id should use zero axioms, got %v", thID.Axioms())
	}

	// 2. Modus ponens: ∀ (P Q : Prop), (P -> Q) -> P -> Q
	mpProp := Pi("P", Prop(), Pi("Q", Prop(),
		Arrow(Arrow(Var(1), Var(0)), Arrow(Var(1), Var(0))),
	))
	mpProof := Lam("P", Prop(), Lam("Q", Prop(),
		Lam("f", Arrow(Var(1), Var(0)), Lam("p", Var(2), App(Var(1), Var(0)))),
	))
	thMP := mustProve(t, env, "mp", mpProp, mpProof)
	if len(thMP.Axioms()) != 0 {
		t.Fatalf("mp should use zero axioms, got %v", thMP.Axioms())
	}

	// 3. Proof irrelevance in Prop: ∀ (P : Prop) (p1 p2 : P), Eq.{0} P p1 p2
	piProp := Pi("P", Prop(), Pi("p1", Var(0), Pi("p2", Var(1),
		eqApp(Zero(), Var(2), Var(1), Var(0)),
	)))
	piProof := Lam("P", Prop(), Lam("p1", Var(0), Lam("p2", Var(1),
		eqRefl(Zero(), Var(2), Var(1)),
	)))
	thPI := mustProve(t, env, "proof_irrel", piProp, piProof)
	if len(thPI.Axioms()) != 0 {
		t.Fatalf("proof_irrel should use zero axioms, got %v", thPI.Axioms())
	}

	// Sanity: True and False must NOT be definitionally equal via proof irrelevance.
	badTFProp := eqApp(Succ(Zero()), Prop(), Const("True"), Const("False"))
	badTFProof := eqRefl(Succ(Zero()), Prop(), Const("True"))
	if _, err := env.Prove("bad_true_eq_false", badTFProp, badTFProof); err == nil {
		t.Fatalf("kernel falsely proved True = False")
	}

	// 4. Let zeta-reduction: Eq Nat (let x : Nat := Nat.zero; x) Nat.zero
	nat := Const("Nat")
	zero := Const("Nat.zero")
	succ := Const("Nat.succ")
	letTerm := Let("x", nat, zero, Var(0))
	mustProve(t, env, "let_zeta", eqApp(Succ(Zero()), nat, letTerm, zero), eqRefl(Succ(Zero()), nat, zero))

	// 5. Natural-number induction: ∀ n : Nat, Eq Nat (Nat.add n Nat.zero) n
	// add_zero_left is definitional:
	addZeroLeftProp := Pi("n", nat, eqApp(Succ(Zero()), nat,
		App(App(Const("Nat.add"), zero), Var(0)),
		Var(0),
	))
	addZeroLeftProof := Lam("n", nat, eqRefl(Succ(Zero()), nat, Var(0)))
	mustProve(t, env, "add_zero_left", addZeroLeftProp, addZeroLeftProof)

	// add_zero_right requires Nat.rec + Eq.rec:
	// motive n := Eq Nat (Nat.add n zero) n
	// base : Eq Nat (Nat.add zero zero) zero := Eq.refl Nat zero
	// step n ih : Eq Nat (Nat.add (succ n) zero) (succ n)
	//   := Eq.rec Nat (add n zero) (fun k _ => Eq Nat (succ (add n zero)) (succ k))
	//        (Eq.refl Nat (succ (add n zero))) n ih
	addZeroRightProp := Pi("n", nat, eqApp(Succ(Zero()), nat,
		App(App(Const("Nat.add"), Var(0)), zero),
		Var(0),
	))
	motive := Lam("n", nat, eqApp(Succ(Zero()), nat,
		App(App(Const("Nat.add"), Var(0)), zero),
		Var(0),
	))
	base := eqRefl(Succ(Zero()), nat, zero)
	// Inside Lam("n", nat, Lam("ih", eq(add n zero, n), ...)):
	//   In Lam("ih", ...) domain: n = Var(0)
	//   In Lam("ih", ...) body:   n = Var(1), ih = Var(0)
	addNZeroDom := App(App(Const("Nat.add"), Var(0)), zero)
	addNZero := App(App(Const("Nat.add"), Var(1)), zero)
	congMotive := Lam("k", nat, Lam("_", eqApp(Succ(Zero()), nat, shift(addNZero, 1, 0), Var(0)),
		eqApp(Succ(Zero()), nat, App(succ, shift(addNZero, 2, 0)), App(succ, Var(1))),
	))
	congRefl := eqRefl(Succ(Zero()), nat, App(succ, addNZero))
	step := Lam("n", nat, Lam("ih", eqApp(Succ(Zero()), nat, addNZeroDom, Var(0)),
		App(App(App(App(App(App(
			Const("Eq.rec", Succ(Zero()), Zero()),
			nat), addNZero), congMotive), congRefl), Var(1)), Var(0)),
	))
	addZeroRightProof := Lam("n", nat,
		App(App(App(App(Const("Nat.rec", Zero()), motive), base), step), Var(0)),
	)
	thAddRight := mustProve(t, env, "add_zero_right", addZeroRightProp, addZeroRightProof)
	if len(thAddRight.Axioms()) != 0 {
		t.Fatalf("add_zero_right should use zero axioms, got %v", thAddRight.Axioms())
	}

	// 6. funext derived from Quot.sound (and Quot.lift computation rule + eta)!
	// ∀ (α : Type 0) (β : α -> Type 0) (f g : ∀ x : α, β x),
	//   (∀ x : α, Eq.{1} (β x) (f x) (g x)) -> Eq.{1} (∀ x : α, β x) f g
	u1 := Succ(Zero())
	// In scope [α, β, f, g, h]:
	//   α=Var(4), β=Var(3), f=Var(2), g=Var(1), h=Var(0)
	funTy := Pi("x", Var(1), App(Var(1), Var(0))) // under [α, β]
	// r under [α, β]: fun f1 f2 : funTy => ∀ x : α, Eq (β x) (f1 x) (f2 x)
	// inside body of Lam f1, Lam f2, Pi x:
	//   α=Var(4), β=Var(3), f1=Var(2), f2=Var(1), x=Var(0)
	rBody := Lam("f1", funTy,
		Lam("f2", shift(funTy, 1, 0),
			Pi("x", Var(3),
				eqApp(u1, App(Var(3), Var(0)), App(Var(2), Var(0)), App(Var(1), Var(0))),
			),
		),
	)
	// Build extfunApp : Quot F r -> F under [α, β, f, g, h]
	funTy5 := shift(funTy, 3, 0)
	r5 := shift(rBody, 3, 0)
	quotTy5 := App(App(Const("Quot", u1), funTy5), r5)
	// extfunApp := fun q : quotTy5 => fun x : α =>
	//   Quot.lift.{1,1} F r (β x) (fun k : F => k x) (fun f1 f2 h' => h' x) q
	// Inside Lam q, Lam x: α=Var(6), β=Var(5), f=Var(4), g=Var(3), h=Var(2), q=Var(1), x=Var(0)
	F7 := shift(funTy5, 2, 0)
	r7 := shift(r5, 2, 0)
	evalAtX := Lam("k", F7, App(Var(0), Var(1)))
	respAtX := Lam("f1", F7,
		Lam("f2", shift(F7, 1, 0),
			Lam("hr", App(App(shift(r7, 2, 0), Var(1)), Var(0)),
				App(Var(0), Var(3)),
			),
		),
	)
	extfunApp := Lam("q", quotTy5,
		Lam("x", Var(5),
			App(App(App(App(App(App(
				Const("Quot.lift", u1, u1),
				F7), r7), App(Var(5), Var(0))), evalAtX), respAtX), Var(1)),
		),
	)
	// qeq := Quot.sound F r f g h : Eq (Quot F r) (Quot.mk F r f) (Quot.mk F r g)
	qmkF := App(App(App(Const("Quot.mk", u1), funTy5), r5), Var(2))
	qmkG := App(App(App(Const("Quot.mk", u1), funTy5), r5), Var(1))
	qeq := App(App(App(App(App(Const("Quot.sound", u1), funTy5), r5), Var(2)), Var(1)), Var(0))
	// congrMotive q _ := Eq F (extfunApp (Quot.mk F r f)) (extfunApp q)
	congrMotive := Lam("q", quotTy5,
		Lam("_", eqApp(u1, shift(quotTy5, 1, 0), shift(qmkF, 1, 0), Var(0)),
			eqApp(u1, shift(funTy5, 2, 0),
				App(shift(extfunApp, 2, 0), shift(qmkF, 2, 0)),
				App(shift(extfunApp, 2, 0), Var(1)),
			),
		),
	)
	congrRefl := eqRefl(u1, funTy5, App(extfunApp, qmkF))
	funextBody := App(App(App(App(App(App(
		Const("Eq.rec", u1, Zero()),
		quotTy5), qmkF), congrMotive), congrRefl), qmkG), qeq)

	funextProp := Pi("α", Type(Zero()),
		Pi("β", Arrow(Var(0), Type(Zero())),
			Pi("f", funTy,
				Pi("g", shift(funTy, 1, 0),
					Arrow(
						Pi("x", Var(3),
							eqApp(u1, App(Var(3), Var(0)), App(Var(2), Var(0)), App(Var(1), Var(0))),
						),
						eqApp(u1, shift(funTy, 2, 0), Var(1), Var(0)),
					),
				),
			),
		),
	)
	funextProof := Lam("α", Type(Zero()),
		Lam("β", Arrow(Var(0), Type(Zero())),
			Lam("f", funTy,
				Lam("g", shift(funTy, 1, 0),
					Lam("h", Pi("x", Var(3),
						eqApp(u1, App(Var(3), Var(0)), App(Var(2), Var(0)), App(Var(1), Var(0))),
					),
						funextBody,
					),
				),
			),
		),
	)
	thFunext := mustProve(t, env, "funext", funextProp, funextProof)
	if !slices.Equal(thFunext.Axioms(), []string{"Quot.sound"}) {
		t.Fatalf("funext axioms = %v, want [Quot.sound]", thFunext.Axioms())
	}
	if len(thFunext.UserAxioms()) != 0 {
		t.Fatalf("funext should have zero user axioms, got %v", thFunext.UserAxioms())
	}

	// 7. propext usable inside the kernel to prove predicate extensionality.
	predExtProp := Pi("a", Prop(), Pi("b", Prop(),
		Pi("hab", Arrow(Var(1), Var(0)),
			Pi("hba", Arrow(Var(1), Var(2)),
				eqApp(u1, Prop(), Var(3), Var(2)),
			),
		),
	))
	predExtProof := Lam("a", Prop(), Lam("b", Prop(),
		Lam("hab", Arrow(Var(1), Var(0)),
			Lam("hba", Arrow(Var(1), Var(2)),
				App(App(App(App(Const("propext"), Var(3)), Var(2)), Var(1)), Var(0)),
			),
		),
	))
	thPropext := mustProve(t, env, "propext_use", predExtProp, predExtProof)
	if !slices.Equal(thPropext.Axioms(), []string{"propext"}) {
		t.Fatalf("propext_use axioms = %v, want [propext]", thPropext.Axioms())
	}

	// 8. Classical.choice sanity: ∀ (α : Type 0), Nonempty α -> α
	choiceDefTy := Pi("α", Type(Zero()), Arrow(App(Const("Nonempty", u1), Var(0)), Var(0)))
	choiceDefVal := Lam("α", Type(Zero()), Lam("h", App(Const("Nonempty", u1), Var(0)),
		App(App(Const("Classical.choice", u1), Var(1)), Var(0)),
	))
	mustAddDef(t, env, "choose0", choiceDefTy, choiceDefVal, nil)
	useChoiceProp := Pi("α", Type(Zero()), Pi("h", App(Const("Nonempty", u1), Var(0)),
		eqApp(u1, Var(1), App(App(Const("choose0"), Var(1)), Var(0)), App(App(Const("choose0"), Var(1)), Var(0))),
	))
	useChoiceProof := Lam("α", Type(Zero()), Lam("h", App(Const("Nonempty", u1), Var(0)),
		eqRefl(u1, Var(1), App(App(Const("choose0"), Var(1)), Var(0))),
	))
	thChoice := mustProve(t, env, "choice_refl", useChoiceProp, useChoiceProof)
	if !slices.Equal(thChoice.Axioms(), []string{"Classical.choice"}) {
		t.Fatalf("choice_refl axioms = %v, want [Classical.choice]", thChoice.Axioms())
	}
}

func TestRejectUniverseCycleAndIllTypedTerms(t *testing.T) {
	env := NewEnv()
	addFalseTrue(t, env)
	addNat(t, env)

	// 1. Type u : Type u (universe cycle) must be rejected.
	if err := env.AddDef("bad_type_in_type", Type(Param("u")), Type(Param("u")), []string{"u"}); err == nil {
		t.Fatalf("expected error for Type u : Type u")
	}
	if err := env.AddDef("bad_type0_in_type0", Type(Zero()), Type(Zero()), nil); err == nil {
		t.Fatalf("expected error for Type 0 : Type 0")
	}
	if err := env.AddDef("bad_prop_in_prop", Prop(), Prop(), nil); err == nil {
		t.Fatalf("expected error for Prop : Prop")
	}

	// 2. Mismatched App argument types must be rejected.
	badApp := App(Const("Nat.succ"), Const("True.intro"))
	if err := env.AddDef("bad_app", Const("Nat"), badApp, nil); err == nil {
		t.Fatalf("expected error for mismatched App argument type")
	}

	// 3. Invalid universe IMax instantiation & arity mismatch.
	if err := env.AddDef("bad_imax_unbound", Sort(IMax(Param("u"), Param("unbound"))), Prop(), []string{"u"}); err == nil {
		t.Fatalf("expected error for unbound param in IMax")
	}
	if err := env.AddDef("bad_imax_nil", Sort(IMax(Zero(), nil)), Prop(), nil); err == nil {
		t.Fatalf("expected error for nil child in IMax")
	}
	if err := env.AddDef("bad_level_arity", Prop(), Const("Eq", Zero(), Zero()), nil); err == nil {
		t.Fatalf("expected error for wrong level param arity")
	}
	// IMax(u, v) is NOT guaranteed strictly positive (when v = 0, IMax(u, 0) = 0),
	// so Sort(IMax(u, v)) cannot match Type 0 = Sort(1) or Sort(Succ(u)).
	if err := env.AddDef("bad_imax_pos", Sort(Succ(Param("u"))), Sort(IMax(Param("u"), Param("v"))), []string{"u", "v"}); err == nil {
		t.Fatalf("expected error for unsound Sort(IMax(u,v)) : Sort(Succ(u))")
	}
	// Prove rejecting non-Prop type.
	if _, err := env.Prove("not_a_prop", Const("Nat"), Const("Nat.zero")); err == nil {
		t.Fatalf("expected error for Prove with non-Prop statement")
	}

	// 4. Duplicate declaration rejected (built-ins and user defs).
	if err := env.AddAxiom("propext", Prop(), true); err == nil {
		t.Fatalf("expected error redeclaring built-in propext")
	}
	if err := env.AddDef("Nat", Type(Zero()), Type(Zero()), nil); err == nil {
		t.Fatalf("expected error redeclaring Nat")
	}
	if err := env.AddDef("Quot.sound", Prop(), Const("True.intro"), nil); err == nil {
		t.Fatalf("expected error redeclaring Quot.sound")
	}

	// 5. Large elimination restriction in Prop: Or and Exists must be Prop-only!
	mustAddInductive(t, env, InductiveDecl{
		Name:      "Or",
		NumParams: 2,
		Type:      Arrow(Prop(), Arrow(Prop(), Prop())),
		Ctors: []CtorDecl{
			{Name: "Or.inl", Type: Pi("a", Prop(), Pi("b", Prop(), Arrow(Var(1), App(App(Const("Or"), Var(1)), Var(0)))))},
			{Name: "Or.inr", Type: Pi("a", Prop(), Pi("b", Prop(), Arrow(Var(0), App(App(Const("Or"), Var(1)), Var(0)))))},
		},
	})
	// Trying to pass Type 0 (Sort 1) level param to Or.rec must fail (Or.rec has 0 level params).
	if err := env.AddDef("bad_or_elim", Prop(), Const("Or.rec", Succ(Zero())), nil); err == nil {
		t.Fatalf("expected error giving Or.rec a Type universe parameter")
	}
	// Trying to eliminate Or True True into Nat must fail.
	orTT := App(App(Const("Or"), Const("True")), Const("True"))
	badOrElim := Lam("h", orTT,
		App(App(App(App(App(App(Const("Or.rec"), Const("True")), Const("True")),
			Lam("_", orTT, Const("Nat"))),
			Lam("_", Const("True"), Const("Nat.zero"))),
			Lam("_", Const("True"), Const("Nat.zero"))),
			Var(0)),
	)
	if err := env.AddDef("bad_or_elim_nat", Arrow(orTT, Const("Nat")), badOrElim, nil); err == nil {
		t.Fatalf("expected error eliminating Or into Nat (Type 0)")
	}

	// Exists: 1 ctor, non-Prop witness field -> also Prop-only!
	mustAddInductive(t, env, InductiveDecl{
		Name:        "Exists",
		LevelParams: []string{"u"},
		NumParams:   2,
		Type:        Pi("α", Sort(Param("u")), Arrow(Arrow(Var(0), Prop()), Prop())),
		Ctors: []CtorDecl{
			{
				Name: "Exists.intro",
				Type: Pi("α", Sort(Param("u")),
					Pi("p", Arrow(Var(0), Prop()),
						Pi("w", Var(1),
							Arrow(App(Var(1), Var(0)),
								App(App(Const("Exists", Param("u")), Var(2)), Var(1)),
							),
						),
					),
				),
			},
		},
	})
	if err := env.AddDef("bad_exists_elim", Prop(), Const("Exists.rec", Succ(Zero()), Succ(Zero())), nil); err == nil {
		t.Fatalf("expected error giving Exists.rec a large-elimination universe parameter")
	}

	// False (0 ctors) MUST allow large elimination into Nat!
	falseElimVal := Lam("h", Const("False"),
		App(App(Const("False.rec", Succ(Zero())), Lam("_", Const("False"), Const("Nat"))), Var(0)),
	)
	mustAddDef(t, env, "false_to_nat", Arrow(Const("False"), Const("Nat")), falseElimVal, nil)

	// 6. Tampered certificate rejection (checked thoroughly in TestCertRoundTripAndTamperRejection too).
	badCert := Certificate{Version: CertVersion, KernelHash: "deadbeef"}
	if _, err := VerifyCert(env, badCert); err == nil {
		t.Fatalf("expected error for tampered KernelHash")
	}

	// 7. Out-of-bounds de Bruijn index and nil subterm rejection.
	if err := env.AddDef("bad_var", Prop(), Var(3), nil); err == nil {
		t.Fatalf("expected error for unbound de Bruijn variable")
	}
	if err := env.AddDef("bad_nil", Prop(), nil, nil); err == nil {
		t.Fatalf("expected error for nil term")
	}
}

func TestRejectNonStrictlyPositiveInductive(t *testing.T) {
	env := NewEnv()
	addFalseTrue(t, env)
	addNat(t, env)

	// 1. Classic paradox: inductive Bad where | mk : (Bad -> False) -> Bad
	bad1 := InductiveDecl{
		Name:      "Bad",
		NumParams: 0,
		Type:      Prop(),
		Ctors: []CtorDecl{
			{Name: "Bad.mk", Type: Arrow(Arrow(Const("Bad"), Const("False")), Const("Bad"))},
		},
	}
	if err := env.AddInductive(bad1); err == nil {
		t.Fatalf("expected rejection of (Bad -> False) -> Bad")
	}

	// 2. Nested negative position: ((Bad2 -> Nat) -> Nat) -> Bad2
	bad2 := InductiveDecl{
		Name:      "Bad2",
		NumParams: 0,
		Type:      Type(Zero()),
		Ctors: []CtorDecl{
			{
				Name: "Bad2.mk",
				Type: Arrow(Arrow(Arrow(Const("Bad2"), Const("Nat")), Const("Nat")), Const("Bad2")),
			},
		},
	}
	if err := env.AddInductive(bad2); err == nil {
		t.Fatalf("expected rejection of ((Bad2 -> Nat) -> Nat) -> Bad2")
	}

	// 3. Hidden negative position behind a definition: def Neg A := A -> False
	mustAddDef(t, env, "Neg", Arrow(Prop(), Prop()), Lam("A", Prop(), Arrow(Var(0), Const("False"))), nil)
	bad3 := InductiveDecl{
		Name:      "Bad3",
		NumParams: 0,
		Type:      Prop(),
		Ctors: []CtorDecl{
			{Name: "Bad3.mk", Type: Arrow(App(Const("Neg"), Const("Bad3")), Const("Bad3"))},
		},
	}
	if err := env.AddInductive(bad3); err == nil {
		t.Fatalf("expected rejection of Neg Bad3 -> Bad3 (unfolded negative occurrence)")
	}

	// 4. Negative position inside another inductive container:
	// inductive BadCont (A : Type) | mk : (A -> Nat) -> BadCont A
	// inductive Bad4 | mk : BadCont Bad4 -> Bad4
	mustAddInductive(t, env, InductiveDecl{
		Name:      "BadCont",
		NumParams: 1,
		Type:      Arrow(Type(Zero()), Type(Zero())),
		Ctors: []CtorDecl{
			{
				Name: "BadCont.mk",
				Type: Pi("A", Type(Zero()), Arrow(Arrow(Var(0), Const("Nat")), App(Const("BadCont"), Var(0)))),
			},
		},
	})
	bad4 := InductiveDecl{
		Name:      "Bad4",
		NumParams: 0,
		Type:      Type(Zero()),
		Ctors: []CtorDecl{
			{Name: "Bad4.mk", Type: Arrow(App(Const("BadCont"), Const("Bad4")), Const("Bad4"))},
		},
	}
	if err := env.AddInductive(bad4); err == nil {
		t.Fatalf("expected rejection of BadCont Bad4 -> Bad4")
	}

	// 5. Universe blowup in Type 0 inductive (field of Type 1 inside Type 0).
	badUniv := InductiveDecl{
		Name:      "BadUniv",
		NumParams: 0,
		Type:      Type(Zero()),
		Ctors: []CtorDecl{
			{Name: "BadUniv.mk", Type: Arrow(Type(Succ(Zero())), Const("BadUniv"))},
		},
	}
	if err := env.AddInductive(badUniv); err == nil {
		t.Fatalf("expected rejection of Type 1 field inside Type 0 inductive")
	}

	// 6. Strictly positive nested inductive (List + Tree) MUST succeed.
	mustAddInductive(t, env, InductiveDecl{
		Name:        "List",
		LevelParams: []string{"u"},
		NumParams:   1,
		Type:        Arrow(Type(Param("u")), Type(Param("u"))),
		Ctors: []CtorDecl{
			{
				Name: "List.nil",
				Type: Pi("A", Type(Param("u")), App(Const("List", Param("u")), Var(0))),
			},
			{
				Name: "List.cons",
				Type: Pi("A", Type(Param("u")),
					Pi("head", Var(0),
						Pi("tail", App(Const("List", Param("u")), Var(1)),
							App(Const("List", Param("u")), Var(2)),
						),
					),
				),
			},
		},
	})
	mustAddInductive(t, env, InductiveDecl{
		Name:      "Tree",
		NumParams: 0,
		Type:      Type(Zero()),
		Ctors: []CtorDecl{
			{
				Name: "Tree.node",
				Type: Arrow(Const("Nat"),
					Arrow(App(Const("List", Zero()), Const("Tree")), Const("Tree")),
				),
			},
		},
	})
}

func TestAxiomTrackingAndParallelBatch(t *testing.T) {
	env := NewEnv()
	addFalseTrue(t, env)
	addNat(t, env)

	// Register tracked and untracked axioms, plus an unused axiom.
	mustAddAxiom(t, env, "usedAx", Prop(), true)
	mustAddAxiom(t, env, "unusedAx", Prop(), true)
	mustAddAxiom(t, env, "internalAx", Prop(), false)
	mustAddAxiom(t, env, "proofUsed", Const("usedAx"), true)
	mustAddAxiom(t, env, "proofInternal", Const("internalAx"), false)

	// Wrap usedAx usage inside a def to confirm transitive tracking.
	mustAddDef(t, env, "lemmaUsesAx", Const("usedAx"), Const("proofUsed"), nil)

	// Prove individual theorems and verify axiom categorization.
	thPure := mustProve(t, env, "pure", Const("True"), Const("True.intro"))
	if len(thPure.Axioms()) != 0 {
		t.Fatalf("pure theorem axioms = %v, want empty", thPure.Axioms())
	}

	thTrans := mustProve(t, env, "trans_ax", Const("usedAx"), Const("lemmaUsesAx"))
	wantTrans := []string{"proofUsed", "usedAx"}
	if !slices.Equal(thTrans.Axioms(), wantTrans) {
		t.Fatalf("trans_ax Axioms() = %v, want %v", thTrans.Axioms(), wantTrans)
	}
	if !slices.Equal(thTrans.UserAxioms(), wantTrans) {
		t.Fatalf("trans_ax UserAxioms() = %v, want %v", thTrans.UserAxioms(), wantTrans)
	}
	if len(thTrans.FoundationAxioms()) != 0 {
		t.Fatalf("trans_ax FoundationAxioms() = %v, want empty", thTrans.FoundationAxioms())
	}

	thInt := mustProve(t, env, "int_ax", Const("internalAx"), Const("proofInternal"))
	if !slices.Equal(thInt.Axioms(), []string{"internalAx", "proofInternal"}) {
		t.Fatalf("int_ax Axioms() = %v, want [internalAx proofInternal]", thInt.Axioms())
	}
	if len(thInt.UserAxioms()) != 0 {
		t.Fatalf("int_ax UserAxioms() = %v, want empty", thInt.UserAxioms())
	}

	// Parallel batch check: workers=1 vs workers=8 must match identically.
	items := make([]ProofItem, 0, 32)
	for i := 0; i < 32; i++ {
		switch i % 4 {
		case 0:
			items = append(items, ProofItem{Name: "pure", Prop: Const("True"), Proof: Const("True.intro")})
		case 1:
			items = append(items, ProofItem{Name: "ax", Prop: Const("usedAx"), Proof: Const("lemmaUsesAx")})
		case 2:
			items = append(items, ProofItem{
				Name:  "refl",
				Prop:  eqApp(Succ(Zero()), Const("Nat"), Const("Nat.zero"), Const("Nat.zero")),
				Proof: eqRefl(Succ(Zero()), Const("Nat"), Const("Nat.zero")),
			})
		case 3:
			items = append(items, ProofItem{
				Name:  "propext_item",
				Prop:  Arrow(Const("True"), eqApp(Succ(Zero()), Prop(), Const("True"), Const("True"))),
				Proof: Lam("_", Const("True"), App(App(App(App(Const("propext"), Const("True")), Const("True")), Lam("h", Const("True"), Var(0))), Lam("h", Const("True"), Var(0)))),
			})
		}
	}

	res1, err := CheckBatch(env, items, 1)
	if err != nil {
		t.Fatalf("CheckBatch(workers=1) failed: %v", err)
	}
	res8, err := CheckBatch(env, items, 8)
	if err != nil {
		t.Fatalf("CheckBatch(workers=8) failed: %v", err)
	}
	if len(res1) != len(res8) {
		t.Fatalf("CheckBatch result length mismatch: %d vs %d", len(res1), len(res8))
	}
	for i := range res1 {
		if res1[i].Name() != res8[i].Name() ||
			!alphaEq(res1[i].Prop(), res8[i].Prop()) ||
			!slices.Equal(res1[i].Axioms(), res8[i].Axioms()) {
			t.Fatalf("CheckBatch mismatch at %d: %v vs %v", i, res1[i], res8[i])
		}
	}

	// Verify deterministic error ordering across workers=1 vs workers=8.
	badItems := slices.Clone(items)
	badItems[5] = ProofItem{Name: "bad_5", Prop: Const("True"), Proof: Const("Nat.zero")}
	badItems[19] = ProofItem{Name: "bad_19", Prop: Const("False"), Proof: Const("True.intro")}
	_, err1 := CheckBatch(env, badItems, 1)
	_, err8 := CheckBatch(env, badItems, 8)
	if err1 == nil || err8 == nil {
		t.Fatalf("expected error from CheckBatch on invalid items")
	}
	if err1.Error() != err8.Error() {
		t.Fatalf("non-deterministic CheckBatch error: workers=1 %q vs workers=8 %q", err1.Error(), err8.Error())
	}
}

func TestCertRoundTripAndTamperRejection(t *testing.T) {
	baseEnv := NewEnv()
	nat := Const("Nat")
	zero := Const("Nat.zero")
	succ := Const("Nat.succ")

	cert := Certificate{
		Version:    CertVersion,
		KernelHash: KernelHash(),
		Decls: []Decl{
			{
				Kind: DeclInductive,
				Name: "Nat",
				Inductive: &InductiveDecl{
					Name:      "Nat",
					NumParams: 0,
					Type:      Type(Zero()),
					Ctors: []CtorDecl{
						{Name: "Nat.zero", Type: nat},
						{Name: "Nat.succ", Type: Arrow(nat, nat)},
					},
				},
			},
			{
				Kind: DeclDef,
				Name: "one",
				Type: nat,
				Val:  App(succ, zero),
			},
			{
				Kind:        DeclAxiom,
				Name:        "P0",
				Type:        Prop(),
				UserTracked: true,
			},
			{
				Kind:        DeclAxiom,
				Name:        "p0",
				Type:        Const("P0"),
				UserTracked: true,
			},
		},
		Theorems: []TheoremCert{
			{
				Name:  "one_eq_succ_zero",
				Prop:  eqApp(Succ(Zero()), nat, Const("one"), App(succ, zero)),
				Proof: eqRefl(Succ(Zero()), nat, App(succ, zero)),
			},
			{
				Name:  "p0_holds",
				Prop:  Const("P0"),
				Proof: Const("p0"),
			},
		},
	}

	raw1, err := EncodeCert(cert)
	if err != nil {
		t.Fatalf("EncodeCert failed: %v", err)
	}
	raw2, err := EncodeCert(cert)
	if err != nil {
		t.Fatalf("second EncodeCert failed: %v", err)
	}
	if !bytes.Equal(raw1, raw2) {
		t.Fatalf("EncodeCert is not deterministic")
	}

	decoded, err := DecodeCert(raw1)
	if err != nil {
		t.Fatalf("DecodeCert failed: %v", err)
	}
	thms, err := VerifyCert(baseEnv, decoded)
	if err != nil {
		t.Fatalf("VerifyCert failed on valid cert: %v", err)
	}
	if len(thms) != 2 {
		t.Fatalf("VerifyCert returned %d theorems, want 2", len(thms))
	}
	if len(thms[0].Axioms()) != 0 {
		t.Fatalf("thms[0] axioms = %v, want empty", thms[0].Axioms())
	}
	if !slices.Equal(thms[1].Axioms(), []string{"P0", "p0"}) {
		t.Fatalf("thms[1] axioms = %v, want [P0 p0]", thms[1].Axioms())
	}

	// VerifyCert must NOT mutate baseEnv.
	if baseEnv.HasDecl("Nat") || baseEnv.HasDecl("one") || baseEnv.HasDecl("P0") {
		t.Fatalf("VerifyCert mutated caller environment")
	}

	// Tamper 1: wrong Version.
	badVer := decoded
	badVer.Version = CertVersion + 99
	if _, err := VerifyCert(baseEnv, badVer); err == nil {
		t.Fatalf("VerifyCert accepted wrong Version")
	}

	// Tamper 2: wrong KernelHash.
	badHash := decoded
	badHash.KernelHash = strings.Repeat("0", len(KernelHash()))
	if _, err := VerifyCert(baseEnv, badHash); err == nil {
		t.Fatalf("VerifyCert accepted wrong KernelHash")
	}

	// Tamper 3: flip a Const name in serialized bytes.
	tampered := bytes.Replace(raw1, []byte(`"Nat.zero"`), []byte(`"Nat.fake"`), 1)
	if bytes.Equal(tampered, raw1) {
		t.Fatalf("test setup failed: did not tamper Nat.zero")
	}
	tamperedCert, err := DecodeCert(tampered)
	if err == nil {
		if _, err := VerifyCert(baseEnv, tamperedCert); err == nil {
			t.Fatalf("VerifyCert accepted tampered Const name")
		}
	}

	// Tamper 4: swap theorem proof with invalid proof (proving P0 via one).
	badProof := decoded
	badProof.Theorems = slices.Clone(decoded.Theorems)
	badProof.Theorems[1].Proof = Const("one")
	if _, err := VerifyCert(baseEnv, badProof); err == nil {
		t.Fatalf("VerifyCert accepted tampered proof term")
	}

	// Tamper 5: unknown JSON field & trailing garbage rejected by DecodeCert.
	var m map[string]any
	if err := json.Unmarshal(raw1, &m); err != nil {
		t.Fatalf("unmarshal failed: %v", err)
	}
	m["verified"] = true
	withExtra, err := json.Marshal(m)
	if err != nil {
		t.Fatalf("marshal failed: %v", err)
	}
	if _, err := DecodeCert(withExtra); err == nil {
		t.Fatalf("DecodeCert accepted unknown field (cached flag)")
	}
	if _, err := DecodeCert(append(slices.Clone(raw1), []byte("{}")...)); err == nil {
		t.Fatalf("DecodeCert accepted trailing JSON garbage")
	}
}

func TestSoundnessEdgeCases(t *testing.T) {
	// 1. Exact universe level comparisons including IMax.
	u, v := Param("u"), Param("v")
	if !levelEq(IMax(u, Zero()), Zero()) {
		t.Fatalf("expected imax u 0 == 0")
	}
	if !levelEq(IMax(u, Succ(v)), Max(u, Succ(v))) {
		t.Fatalf("expected imax u (v+1) == max u (v+1)")
	}
	if !levelEq(IMax(Succ(Zero()), u), u) {
		t.Fatalf("expected imax 1 u == u")
	}
	if levelEq(IMax(u, v), Max(u, v)) {
		t.Fatalf("expected imax u v != max u v")
	}
	if levelEq(Succ(u), u) {
		t.Fatalf("expected u+1 != u")
	}
	if levelIsZero(IMax(u, v)) {
		t.Fatalf("expected imax u v not identically zero")
	}
	if levelIsNonZero(IMax(u, v)) {
		t.Fatalf("expected imax u v not always positive")
	}

	env := NewEnv()
	addNat(t, env)
	nat := Const("Nat")
	zero := Const("Nat.zero")
	succ := Const("Nat.succ")

	// 2. Higher-order recursive inductive (Ord) with ι-reduction.
	ord := Const("Ord")
	mustAddInductive(t, env, InductiveDecl{
		Name:      "Ord",
		NumParams: 0,
		Type:      Type(Zero()),
		Ctors: []CtorDecl{
			{Name: "Ord.zero", Type: ord},
			{Name: "Ord.lim", Type: Arrow(Arrow(nat, ord), ord)},
		},
	})
	// depth : Ord -> Nat, where depth zero = 0 and depth (lim f) = succ (ih 0)
	ordMotive := Lam("_", ord, nat)
	ordStep := Lam("f", Arrow(nat, ord),
		Lam("ih", Arrow(nat, nat),
			App(succ, App(Var(0), zero)),
		),
	)
	depthVal := Lam("o", ord,
		App(App(App(App(Const("Ord.rec", Succ(Zero())), ordMotive), zero), ordStep), Var(0)),
	)
	mustAddDef(t, env, "Ord.depth", Arrow(ord, nat), depthVal, nil)
	limConst := App(Const("Ord.lim"), Lam("_", nat, Const("Ord.zero")))
	mustProve(t, env, "ord_depth_lim_zero",
		eqApp(Succ(Zero()), nat, App(Const("Ord.depth"), limConst), App(succ, zero)),
		eqRefl(Succ(Zero()), nat, App(succ, zero)),
	)

	// 3. Let-binding in App head position.
	letHead := App(Let("f", Arrow(nat, nat), succ, Var(0)), zero)
	mustProve(t, env, "let_head_zeta",
		eqApp(Succ(Zero()), nat, letHead, App(succ, zero)),
		eqRefl(Succ(Zero()), nat, App(succ, zero)),
	)

	// 4. VerifyCert leaves caller env untouched even when an earlier decl succeeds and a later decl fails.
	partialFail := Certificate{
		Version:    CertVersion,
		KernelHash: KernelHash(),
		Decls: []Decl{
			{Kind: DeclAxiom, Name: "tempAx", Type: Prop(), UserTracked: true},
			{Kind: DeclDef, Name: "badDef", Type: Prop(), Val: nat},
		},
	}
	if _, err := VerifyCert(env, partialFail); err == nil {
		t.Fatalf("expected VerifyCert to fail on badDef")
	}
	if env.HasDecl("tempAx") || env.HasDecl("badDef") {
		t.Fatalf("VerifyCert partially mutated caller env on failure")
	}

	// 5. Theorem getter slices are defensive copies (LCF immutability).
	mustAddAxiom(t, env, "axA", Prop(), true)
	mustAddAxiom(t, env, "pfA", Const("axA"), true)
	th := mustProve(t, env, "thA", Const("axA"), Const("pfA"))
	gotAx := th.Axioms()
	gotAx[0] = "forged"
	if !slices.Equal(th.Axioms(), []string{"axA", "pfA"}) {
		t.Fatalf("mutating Theorem.Axioms() return slice mutated Theorem state: %v", th.Axioms())
	}
	gotUser := th.UserAxioms()
	gotUser[0] = "forged"
	if !slices.Equal(th.UserAxioms(), []string{"axA", "pfA"}) {
		t.Fatalf("mutating Theorem.UserAxioms() return slice mutated Theorem state: %v", th.UserAxioms())
	}
}

func TestRejectSortPolyLargeElimExploit(t *testing.T) {
	env := NewEnv()
	addFalseTrue(t, env)
	addNat(t, env)
	u, v := Param("u"), Param("v")

	// 1. BadBool.{u} : Sort u with two constructors tt, ff.
	mustAddInductive(t, env, InductiveDecl{
		Name:        "BadBool",
		LevelParams: []string{"u"},
		NumParams:   0,
		Type:        Sort(u),
		Ctors: []CtorDecl{
			{Name: "BadBool.tt", Type: Const("BadBool", u)},
			{Name: "BadBool.ff", Type: Const("BadBool", u)},
		},
	})
	// Passing an extra motive universe param (large elimination) must be rejected.
	if err := env.AddDef("badbool_large_ref", Sort(Succ(Zero())), Const("BadBool.rec", Zero(), Succ(Zero())), nil); err == nil {
		t.Fatalf("BadBool.rec unexpectedly accepted a motive universe parameter (allows proving False)")
	}
	// Full False exploit attempt:
	//   P x := BadBool.rec.{0,1} (fun _ => Prop) True False x
	//   eq  := Eq.refl.{0} BadBool.{0} tt : Eq BadBool.{0} tt ff (by proof irrelevance)
	//   pf  := Eq.rec Prop (P tt) (fun Q _ => Q) True.intro (P ff) (congrArg P eq) : False
	bb0 := Const("BadBool", Zero())
	pExploit := Lam("x", bb0,
		App(App(App(App(Const("BadBool.rec", Zero(), Succ(Zero())),
			Lam("_", bb0, Prop())),
			Const("True")),
			Const("False")),
			Var(0)),
	)
	if err := env.AddDef("badbool_p", Arrow(bb0, Prop()), pExploit, nil); err == nil {
		t.Fatalf("expected BadBool.{0} elimination into Prop (Type 0) to be rejected")
	}
	// Even eliminating BadBool.{0} into Nat via BadBool.rec.{0} (Prop-only motive) must fail.
	bbToNat := Lam("x", bb0,
		App(App(App(App(Const("BadBool.rec", Zero()),
			Lam("_", bb0, Const("Nat"))),
			Const("Nat.zero")),
			Const("Nat.zero")),
			Var(0)),
	)
	if err := env.AddDef("badbool_to_nat", Arrow(bb0, Const("Nat")), bbToNat, nil); err == nil {
		t.Fatalf("expected BadBool.{0} elimination into Nat to be rejected")
	}

	// 2. BadBoolMax.{u, v} : Sort (max u v) with two constructors.
	mustAddInductive(t, env, InductiveDecl{
		Name:        "BadBoolMax",
		LevelParams: []string{"u", "v"},
		NumParams:   0,
		Type:        Sort(Max(u, v)),
		Ctors: []CtorDecl{
			{Name: "BadBoolMax.tt", Type: Const("BadBoolMax", u, v)},
			{Name: "BadBoolMax.ff", Type: Const("BadBoolMax", u, v)},
		},
	})
	if err := env.AddDef("badboolmax_large", Prop(), Const("BadBoolMax.rec", Zero(), Zero(), Succ(Zero())), nil); err == nil {
		t.Fatalf("BadBoolMax.rec unexpectedly allowed large elimination")
	}
	bbMax00 := Const("BadBoolMax", Zero(), Zero())
	if err := env.AddDef("badboolmax_to_prop",
		Arrow(bbMax00, Prop()),
		Lam("x", bbMax00,
			App(App(App(App(Const("BadBoolMax.rec", Zero(), Zero()),
				Lam("_", bbMax00, Prop())),
				Const("True")),
				Const("False")),
				Var(0))),
		nil,
	); err == nil {
		t.Fatalf("expected BadBoolMax.{0,0} elimination into Prop (Type 0) to be rejected")
	}

	// 3. BadBoolIMax.{u} : Sort (imax 1 u) with two constructors.
	mustAddInductive(t, env, InductiveDecl{
		Name:        "BadBoolIMax",
		LevelParams: []string{"u"},
		NumParams:   0,
		Type:        Sort(IMax(Succ(Zero()), u)),
		Ctors: []CtorDecl{
			{Name: "BadBoolIMax.tt", Type: Const("BadBoolIMax", u)},
			{Name: "BadBoolIMax.ff", Type: Const("BadBoolIMax", u)},
		},
	})
	if err := env.AddDef("badboolimax_large", Prop(), Const("BadBoolIMax.rec", Zero(), Succ(Zero())), nil); err == nil {
		t.Fatalf("BadBoolIMax.rec unexpectedly allowed large elimination")
	}

	// 4. Single-constructor Sort u inductive with non-Prop, non-index field must also be Prop-only!
	mustAddInductive(t, env, InductiveDecl{
		Name:        "BadWrap",
		LevelParams: []string{"u"},
		NumParams:   1,
		Type:        Pi("α", Sort(u), Sort(u)),
		Ctors: []CtorDecl{
			{
				Name: "BadWrap.mk",
				Type: Pi("α", Sort(u), Arrow(Var(0), App(Const("BadWrap", u), Var(0)))),
			},
		},
	})
	if err := env.AddDef("badwrap_large", Prop(), Const("BadWrap.rec", Zero(), Succ(Zero())), nil); err == nil {
		t.Fatalf("BadWrap.rec unexpectedly allowed large elimination")
	}
	bw0 := App(Const("BadWrap", Zero()), Const("True"))
	if err := env.AddDef("badwrap_to_nat",
		Arrow(bw0, Const("Nat")),
		Lam("w", bw0,
			App(App(App(App(Const("BadWrap.rec", Zero()), Const("True")),
				Lam("_", bw0, Const("Nat"))),
				Lam("_", Const("True"), Const("Nat.zero"))),
				Var(0))),
		nil,
	); err == nil {
		t.Fatalf("expected BadWrap.{0} elimination into Nat to be rejected")
	}
	// Even worse: BadWrap.{0} with a Prop? No, True : Prop so BadWrap.{0} True is fine only in Prop;
	// check BadWrap.{u} with α : Sort u (non-Prop for u>0) cannot eliminate into Type.
	if levelIsNonZero(u) || levelIsNonZero(Max(u, v)) || levelIsNonZero(IMax(Succ(Zero()), u)) {
		t.Fatalf("levelIsNonZero returned true for level that can instantiate to 0")
	}

	// 5. Sanity: empty (PEmpty.{u}) and 0-field unit (PUnit.{u}) still allow large elimination.
	mustAddInductive(t, env, InductiveDecl{
		Name:        "PEmpty",
		LevelParams: []string{"u"},
		NumParams:   0,
		Type:        Sort(u),
		Ctors:       nil,
	})
	mustAddDef(t, env, "pempty_to_nat",
		Arrow(Const("PEmpty", Zero()), Const("Nat")),
		Lam("e", Const("PEmpty", Zero()),
			App(App(Const("PEmpty.rec", Zero(), Succ(Zero())),
				Lam("_", Const("PEmpty", Zero()), Const("Nat"))),
				Var(0))),
		nil,
	)
	mustAddInductive(t, env, InductiveDecl{
		Name:        "PUnit",
		LevelParams: []string{"u"},
		NumParams:   0,
		Type:        Sort(u),
		Ctors: []CtorDecl{
			{Name: "PUnit.unit", Type: Const("PUnit", u)},
		},
	})
	mustAddDef(t, env, "punit_to_nat",
		Arrow(Const("PUnit", Zero()), Const("Nat")),
		Lam("x", Const("PUnit", Zero()),
			App(App(App(Const("PUnit.rec", Zero(), Succ(Zero())),
				Lam("_", Const("PUnit", Zero()), Const("Nat"))),
				Const("Nat.zero")),
				Var(0))),
		nil,
	)
}

func TestSymmetricEtaEquivalence(t *testing.T) {
	env := NewEnv()
	addNat(t, env)
	nat := Const("Nat")
	fnTy := Arrow(nat, nat)
	succ := Const("Nat.succ")
	succEta := Lam("n", nat, App(succ, Var(0)))
	u1 := Succ(Zero())

	// ConstTerm vs LamTerm in both directions.
	mustProve(t, env, "eta_const_lhs", eqApp(u1, fnTy, succ, succEta), eqRefl(u1, fnTy, succ))
	mustProve(t, env, "eta_const_rhs", eqApp(u1, fnTy, succEta, succ), eqRefl(u1, fnTy, succEta))

	// VarTerm vs LamTerm in both directions.
	varEta := Lam("n", nat, App(Var(1), Var(0)))
	mustProve(t, env, "eta_var_lhs",
		Pi("f", fnTy, eqApp(u1, fnTy, Var(0), varEta)),
		Lam("f", fnTy, eqRefl(u1, fnTy, Var(0))),
	)
	mustProve(t, env, "eta_var_rhs",
		Pi("f", fnTy, eqApp(u1, fnTy, varEta, Var(0))),
		Lam("f", fnTy, eqRefl(u1, fnTy, varEta)),
	)

	// Direct isDefEq symmetry check.
	tc := newTypeChecker(env.decls, nil)
	eq1, err := tc.isDefEq(nil, succEta, succ)
	if err != nil || !eq1 {
		t.Fatalf("isDefEq(succEta, succ) = (%v, %v), want (true, nil)", eq1, err)
	}
	eq2, err := tc.isDefEq(nil, succ, succEta)
	if err != nil || !eq2 {
		t.Fatalf("isDefEq(succ, succEta) = (%v, %v), want (true, nil)", eq2, err)
	}
	ctx := localCtx{}.push("f", fnTy, nil)
	eq3, err := tc.isDefEq(ctx, Var(0), varEta)
	if err != nil || !eq3 {
		t.Fatalf("isDefEq(f, fun n => f n) = (%v, %v), want (true, nil)", eq3, err)
	}
	eq4, err := tc.isDefEq(ctx, varEta, Var(0))
	if err != nil || !eq4 {
		t.Fatalf("isDefEq(fun n => f n, f) = (%v, %v), want (true, nil)", eq4, err)
	}
}

func TestVerifyCertForcesUserTrackedAxioms(t *testing.T) {
	baseEnv := NewEnv()
	addFalseTrue(t, baseEnv)

	cert := Certificate{
		Version:    CertVersion,
		KernelHash: KernelHash(),
		Decls: []Decl{
			{
				Kind:        DeclAxiom,
				Name:        "boom",
				Type:        Const("False"),
				UserTracked: false, // attempt to hide custom axiom from UserAxioms()
			},
		},
		Theorems: []TheoremCert{
			{
				Name:  "false_from_boom",
				Prop:  Const("False"),
				Proof: Const("boom"),
			},
		},
	}

	raw, err := EncodeCert(cert)
	if err != nil {
		t.Fatalf("EncodeCert failed: %v", err)
	}
	decoded, err := DecodeCert(raw)
	if err != nil {
		t.Fatalf("DecodeCert failed: %v", err)
	}
	thms, err := VerifyCert(baseEnv, decoded)
	if err != nil {
		t.Fatalf("VerifyCert failed: %v", err)
	}
	if len(thms) != 1 {
		t.Fatalf("expected 1 theorem, got %d", len(thms))
	}
	if !slices.Equal(thms[0].Axioms(), []string{"boom"}) {
		t.Fatalf("Axioms() = %v, want [boom]", thms[0].Axioms())
	}
	if !slices.Equal(thms[0].UserAxioms(), []string{"boom"}) {
		t.Fatalf("UserAxioms() = %v, want [boom] (cert must not hide custom axioms)", thms[0].UserAxioms())
	}
}

func TestDecodeCertRejectsOversizedAndOverNested(t *testing.T) {
	// 1. Over-nested term payload.
	var deepTerm Term = Prop()
	for i := 0; i < maxCertDepth+20; i++ {
		deepTerm = Lam("x", Prop(), deepTerm)
	}
	rawDeepTerm, err := EncodeCert(Certificate{
		Version:    CertVersion,
		KernelHash: KernelHash(),
		Decls:      []Decl{{Kind: DeclAxiom, Name: "deep", Type: deepTerm}},
	})
	if err != nil {
		t.Fatalf("EncodeCert(deepTerm) failed: %v", err)
	}
	if _, err := DecodeCert(rawDeepTerm); err == nil {
		t.Fatalf("DecodeCert accepted over-nested term payload (depth > %d)", maxCertDepth)
	}

	// 2. Over-nested level payload.
	var deepLvl Level = Zero()
	for i := 0; i < maxCertDepth+20; i++ {
		deepLvl = Succ(deepLvl)
	}
	rawDeepLvl, err := EncodeCert(Certificate{
		Version:    CertVersion,
		KernelHash: KernelHash(),
		Decls:      []Decl{{Kind: DeclAxiom, Name: "deepLvl", Type: Sort(deepLvl)}},
	})
	if err != nil {
		t.Fatalf("EncodeCert(deepLvl) failed: %v", err)
	}
	if _, err := DecodeCert(rawDeepLvl); err == nil {
		t.Fatalf("DecodeCert accepted over-nested level payload (depth > %d)", maxCertDepth)
	}

	// 3. Oversized raw byte slice.
	oversized := make([]byte, maxCertBytes+1)
	if _, err := DecodeCert(oversized); err == nil {
		t.Fatalf("DecodeCert accepted oversized payload (%d bytes > %d)", len(oversized), maxCertBytes)
	}
}

func TestDecodeCertGzipRoundTripAndBounds(t *testing.T) {
	// 1. Valid gzipped certificate round-trips through DecodeCert and VerifyCert.
	env := NewEnv()
	cert := Certificate{
		Version:    CertVersion,
		KernelHash: KernelHash(),
		Theorems: []TheoremCert{{
			Name:  "id_prop",
			Prop:  Pi("p", Prop(), Arrow(Var(0), Var(0))),
			Proof: Lam("p", Prop(), Lam("h", Var(0), Var(0))),
		}},
	}
	raw, err := EncodeCert(cert)
	if err != nil {
		t.Fatalf("EncodeCert failed: %v", err)
	}
	var gzBuf bytes.Buffer
	gzw := gzip.NewWriter(&gzBuf)
	if _, err := gzw.Write(raw); err != nil {
		t.Fatalf("gzip write failed: %v", err)
	}
	if err := gzw.Close(); err != nil {
		t.Fatalf("gzip close failed: %v", err)
	}
	decoded, err := DecodeCert(gzBuf.Bytes())
	if err != nil {
		t.Fatalf("DecodeCert(gzip) failed: %v", err)
	}
	thms, err := VerifyCert(env, decoded)
	if err != nil {
		t.Fatalf("VerifyCert(gzip) failed: %v", err)
	}
	if len(thms) != 1 || thms[0].Name() != "id_prop" {
		t.Fatalf("unexpected theorems: %v", thms)
	}

	// 2. Trailing garbage after a valid gzip member must be rejected.
	withTrailing := append(slices.Clone(gzBuf.Bytes()), 0x00)
	if _, err := DecodeCert(withTrailing); err == nil {
		t.Fatalf("DecodeCert accepted trailing bytes after gzip stream")
	}

	// 3. Gzip decompression bomb exceeding maxDecodedCertBytes must be rejected.
	var bomb bytes.Buffer
	bw, err := gzip.NewWriterLevel(&bomb, gzip.BestCompression)
	if err != nil {
		t.Fatalf("gzip.NewWriterLevel failed: %v", err)
	}
	chunk := bytes.Repeat([]byte(" "), 1<<20) // 1 MiB of spaces compresses to ~1 KiB
	for i := 0; i < (maxDecodedCertBytes>>20)+1; i++ {
		if _, err := bw.Write(chunk); err != nil {
			t.Fatalf("bomb write failed: %v", err)
		}
	}
	if err := bw.Close(); err != nil {
		t.Fatalf("bomb close failed: %v", err)
	}
	if len(bomb.Bytes()) > maxCertBytes {
		t.Fatalf("test bomb unexpectedly exceeded wire cap: %d", len(bomb.Bytes()))
	}
	if _, err := DecodeCert(bomb.Bytes()); err == nil {
		t.Fatalf("DecodeCert accepted gzip decompression bomb (> %d bytes)", maxDecodedCertBytes)
	}
}

func TestWHNFMemoizationContextSafetyAndSpeed(t *testing.T) {
	env := NewEnv()
	addNat(t, env)
	addNatAdd(t, env)
	mustAddInductive(t, env, InductiveDecl{
		Name:      "Bool",
		NumParams: 0,
		Type:      Type(Zero()),
		Ctors: []CtorDecl{
			{Name: "Bool.false", Type: Const("Bool")},
			{Name: "Bool.true", Type: Const("Bool")},
		},
	})
	nat := Const("Nat")
	zero := Const("Nat.zero")
	succ := Const("Nat.succ")
	natAdd := Const("Nat.add")
	one := App(succ, zero)
	two := App(succ, one)
	three := App(succ, two)

	// Define a non-trivial closed Nat term helper to double a Nat: double n = add n n.
	mustAddDef(t, env, "Nat.double",
		Arrow(nat, nat),
		Lam("n", nat, App(App(natAdd, Var(0)), Var(0))),
		nil,
	)
	dbl := Const("Nat.double")

	// Define a constant function ignoring its second arg after forcing a heavy closed term
	// in Nat.rec major position via eq/bool: isZero n = Nat.rec _ Bool.true (fun _ _ => Bool.false) n.
	mustAddDef(t, env, "Nat.isZero",
		Arrow(nat, Const("Bool")),
		Lam("n", nat,
			App(App(App(App(Const("Nat.rec", Succ(Zero())),
				Lam("_", nat, Const("Bool"))),
				Const("Bool.true")),
				Lam("_", nat, Lam("_", Const("Bool"), Const("Bool.false")))),
				Var(0))),
		nil,
	)

	// 1. Context safety: same Var(0) and open terms under distinct let-bindings of the same ctxLen
	// must NEVER collide or pollute each other.
	tc := newTypeChecker(env.decls, nil)
	ctx1 := localCtx{}.push("x", nat, one)
	ctx2 := localCtx{}.push("x", nat, two)

	w1, err := tc.whnf(ctx1, Var(0))
	if err != nil || !alphaEq(w1, one) {
		t.Fatalf("whnf(ctx1, #0) = (%s, %v), want %s", w1, err, one)
	}
	w2, err := tc.whnf(ctx2, Var(0))
	if err != nil || !alphaEq(w2, two) {
		t.Fatalf("whnf(ctx2, #0) = (%s, %v), want %s", w2, err, two)
	}
	w1Again, err := tc.whnf(ctx1, Var(0))
	if err != nil || !alphaEq(w1Again, one) {
		t.Fatalf("whnf(ctx1, #0) second call = (%s, %v), want %s", w1Again, err, one)
	}

	openAdd := App(App(natAdd, Var(0)), one)
	oa1, err := tc.whnf(ctx1, openAdd)
	if err != nil {
		t.Fatalf("whnf(ctx1, openAdd) error: %v", err)
	}
	if eq, err := tc.isDefEq(ctx1, oa1, two); err != nil || !eq {
		t.Fatalf("ctx1: openAdd = %s, want defeq %s (err=%v)", oa1, two, err)
	}
	oa2, err := tc.whnf(ctx2, openAdd)
	if err != nil {
		t.Fatalf("whnf(ctx2, openAdd) error: %v", err)
	}
	if eq, err := tc.isDefEq(ctx2, oa2, three); err != nil || !eq {
		t.Fatalf("ctx2: openAdd = %s, want defeq %s (err=%v)", oa2, three, err)
	}
	// Re-check ctx1 still equals two and NOT three.
	if eq, err := tc.isDefEq(ctx1, openAdd, two); err != nil || !eq {
		t.Fatalf("ctx1: openAdd re-check defeq two = (%v, %v), want (true, nil)", eq, err)
	}
	if eq, err := tc.isDefEq(ctx1, openAdd, three); err != nil || eq {
		t.Fatalf("ctx1: openAdd re-check defeq three = (%v, %v), want (false, nil)", eq, err)
	}

	// Nested contexts of identical length (2) with differing outer let binding (#1).
	ctxN1 := localCtx{}.push("x", nat, one).push("y", nat, zero)
	ctxN2 := localCtx{}.push("x", nat, two).push("y", nat, zero)
	openNested := App(App(natAdd, Var(1)), Var(0))
	if eq, err := tc.isDefEq(ctxN1, openNested, one); err != nil || !eq {
		t.Fatalf("ctxN1: (#1 + #0) defeq one = (%v, %v), want (true, nil)", eq, err)
	}
	if eq, err := tc.isDefEq(ctxN2, openNested, two); err != nil || !eq {
		t.Fatalf("ctxN2: (#1 + #0) defeq two = (%v, %v), want (true, nil)", eq, err)
	}
	if eq, err := tc.isDefEq(ctxN1, openNested, two); err != nil || eq {
		t.Fatalf("ctxN1: (#1 + #0) defeq two = (%v, %v), want (false, nil)", eq, err)
	}

	// 2. Speed & memoization: shared closed nat/let expression reduces well under maxReductionSteps.
	tcSpeed := newTypeChecker(env.decls, nil)
	// Build heavy = natAdd ... (1000) via chained double: 2^6 = 64.
	var shared Term = one
	for i := 0; i < 6; i++ {
		shared = App(dbl, shared)
	}
	// Evaluate the exact same closed term `App(Const("Nat.isZero"), shared)` many times.
	probe := App(Const("Nat.isZero"), shared)
	firstStepsBefore := tcSpeed.steps
	res0, err := tcSpeed.whnf(nil, probe)
	if err != nil || !alphaEq(res0, Const("Bool.false")) {
		t.Fatalf("whnf(probe) = (%s, %v), want Bool.false", res0, err)
	}
	firstCost := tcSpeed.steps - firstStepsBefore

	// Repeated calls must hit the WHNF cache (1 tick per hit instead of firstCost ticks).
	const repeats = 200
	secondStepsBefore := tcSpeed.steps
	for i := 0; i < repeats; i++ {
		r, err := tcSpeed.whnf(nil, probe)
		if err != nil || !alphaEq(r, Const("Bool.false")) {
			t.Fatalf("whnf(probe) repeat %d = (%s, %v), want Bool.false", i, r, err)
		}
	}
	repeatCost := tcSpeed.steps - secondStepsBefore
	if repeatCost != repeats {
		t.Fatalf("expected 1 tick per cached WHNF repeat: got %d ticks for %d repeats (first=%d)", repeatCost, repeats, firstCost)
	}
	if firstCost <= 1 {
		t.Fatalf("expected non-trivial first reduction cost, got %d", firstCost)
	}
	if len(tcSpeed.whnfCache) == 0 {
		t.Fatalf("expected non-empty tc.whnfCache after reducing closed term")
	}
	if tcSpeed.steps >= maxReductionSteps {
		t.Fatalf("reduction steps %d exceeded maxReductionSteps %d", tcSpeed.steps, maxReductionSteps)
	}

	// Build a deeply shared let expression (let x0 := 1; let x1 := x0 + x0; ... let x8 := x7 + x7; x8)
	// and verify it reduces accurately and well under maxReductionSteps.
	var deepLet Term = Var(0)
	const letDepth = 8
	for i := letDepth - 1; i >= 0; i-- {
		var val Term
		if i == 0 {
			val = one
		} else {
			val = App(App(natAdd, Var(0)), Var(0))
		}
		deepLet = Let(fmt.Sprintf("x%d", i), nat, val, deepLet)
	}
	expected := zero
	for i := 0; i < 1<<(letDepth-1); i++ {
		expected = App(succ, expected)
	}
	tcLet := newTypeChecker(env.decls, nil)
	eqLet, err := tcLet.isDefEq(nil, deepLet, expected)
	if err != nil || !eqLet {
		t.Fatalf("deepLet defeq 2^%d = (%v, %v), want (true, nil)", letDepth-1, eqLet, err)
	}
	if tcLet.steps >= maxReductionSteps {
		t.Fatalf("deepLet steps %d exceeded maxReductionSteps %d", tcLet.steps, maxReductionSteps)
	}

	// 3. Concurrency safety: CheckBatch over identical theorems across multiple workers under -race.
	u1 := Succ(Zero())
	prop := eqApp(u1, Const("Bool"), probe, Const("Bool.false"))
	proof := eqRefl(u1, Const("Bool"), Const("Bool.false"))
	items := make([]ProofItem, 8)
	for i := range items {
		items[i] = ProofItem{
			Name:  fmt.Sprintf("memo_thm_%d", i),
			Prop:  prop,
			Proof: proof,
		}
	}
	thms, err := CheckBatch(env, items, 4)
	if err != nil {
		t.Fatalf("CheckBatch failed: %v", err)
	}
	if len(thms) != len(items) {
		t.Fatalf("CheckBatch returned %d theorems, want %d", len(thms), len(items))
	}
}
