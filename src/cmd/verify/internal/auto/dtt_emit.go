// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package auto implements Rung 2 untrusted, proof-producing automation for
// cmd/verify. Every proof term and certificate emitted by this package is
// strictly verified by the untouched DTT proof kernel (cmd/verify/internal/kernel)
// with zero DeclAxioms beyond Lean's standard foundations (propext, Quot.sound,
// Classical.choice).
package auto

import (
	"fmt"
	"slices"

	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/opsem"
)

// Common universe levels and sorts.
var (
	LevelZero = kernel.Zero()
	LevelOne  = kernel.Succ(kernel.Zero())
	LevelTwo  = kernel.Succ(kernel.Succ(kernel.Zero()))
	PropSort  = kernel.Prop()
	Type0     = kernel.Type(kernel.Zero())
)

// Exported declaration names for auto-generated helper definitions.
const (
	AutoSubtypeName     = "Auto.Subtype"
	AutoSubtypeMkName   = "Auto.Subtype.mk"
	AutoSubtypeRecName  = "Auto.Subtype.rec"
	AutoClassicalEMName = "Auto.Classical.em"
)

// Apps builds a left-associated application ((fn arg0) arg1) ...
func Apps(fn kernel.Term, args ...kernel.Term) kernel.Term {
	cur := fn
	for _, a := range args {
		cur = kernel.App(cur, a)
	}
	return cur
}

// Arrows builds a right-associated non-dependent function type t0 -> t1 -> ... -> tn.
func Arrows(terms ...kernel.Term) kernel.Term {
	if len(terms) == 0 {
		return nil
	}
	out := terms[len(terms)-1]
	for i := len(terms) - 2; i >= 0; i-- {
		out = kernel.Arrow(terms[i], out)
	}
	return out
}

// AppSpine decomposes a nested application (((head a0) a1) ... ak) into (head, [a0, ..., ak]).
func AppSpine(t kernel.Term) (kernel.Term, []kernel.Term) {
	var rev []kernel.Term
	cur := t
	for {
		a, ok := cur.(kernel.AppTerm)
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

// Shift adjusts free de Bruijn indices >= cutoff by delta.
func Shift(t kernel.Term, delta, cutoff int) kernel.Term {
	if t == nil || delta == 0 {
		return t
	}
	switch t := t.(type) {
	case kernel.SortTerm, kernel.ConstTerm:
		return t
	case kernel.VarTerm:
		if t.Index >= cutoff {
			return kernel.Var(t.Index + delta)
		}
		return t
	case kernel.AppTerm:
		return kernel.App(Shift(t.Fn, delta, cutoff), Shift(t.Arg, delta, cutoff))
	case kernel.LamTerm:
		return kernel.Lam(t.Name, Shift(t.Type, delta, cutoff), Shift(t.Body, delta, cutoff+1))
	case kernel.PiTerm:
		return kernel.Pi(t.Name, Shift(t.Type, delta, cutoff), Shift(t.Body, delta, cutoff+1))
	case kernel.LetTerm:
		return kernel.Let(t.Name, Shift(t.Type, delta, cutoff), Shift(t.Val, delta, cutoff), Shift(t.Body, delta, cutoff+1))
	default:
		return t
	}
}

// SubstAt replaces Var(depth) with replacement (shifted by depth) and decrements
// variables with index > depth by 1.
func SubstAt(t kernel.Term, depth int, replacement kernel.Term) kernel.Term {
	if t == nil {
		return nil
	}
	switch t := t.(type) {
	case kernel.SortTerm, kernel.ConstTerm:
		return t
	case kernel.VarTerm:
		if t.Index == depth {
			return Shift(replacement, depth, 0)
		}
		if t.Index > depth {
			return kernel.Var(t.Index - 1)
		}
		return t
	case kernel.AppTerm:
		return kernel.App(SubstAt(t.Fn, depth, replacement), SubstAt(t.Arg, depth, replacement))
	case kernel.LamTerm:
		return kernel.Lam(t.Name, SubstAt(t.Type, depth, replacement), SubstAt(t.Body, depth+1, replacement))
	case kernel.PiTerm:
		return kernel.Pi(t.Name, SubstAt(t.Type, depth, replacement), SubstAt(t.Body, depth+1, replacement))
	case kernel.LetTerm:
		return kernel.Let(t.Name, SubstAt(t.Type, depth, replacement), SubstAt(t.Val, depth, replacement), SubstAt(t.Body, depth+1, replacement))
	default:
		return t
	}
}

// Instantiate substitutes arg for Var(0) in body.
func Instantiate(body, arg kernel.Term) kernel.Term {
	return SubstAt(body, 0, arg)
}

// -----------------------------------------------------------------------------
// Equality proof-term builders (derived purely from Eq.rec and Eq.refl)
// -----------------------------------------------------------------------------

// MkEq constructs Eq.{u} ty a b.
func MkEq(u kernel.Level, ty, a, b kernel.Term) kernel.Term {
	return Apps(kernel.Const("Eq", u), ty, a, b)
}

// MkEqRefl constructs Eq.refl.{u} ty a : Eq.{u} ty a a.
func MkEqRefl(u kernel.Level, ty, a kernel.Term) kernel.Term {
	return Apps(kernel.Const("Eq.refl", u), ty, a)
}

// MkEqSymm constructs a proof of Eq.{u} ty b a from hab : Eq.{u} ty a b.
func MkEqSymm(u kernel.Level, ty, a, b, hab kernel.Term) kernel.Term {
	// motive := fun (x : ty) (_ : Eq.{u} ty a x) => Eq.{u} ty x a
	motive := kernel.Lam("x", ty,
		kernel.Lam("_", MkEq(u, Shift(ty, 1, 0), Shift(a, 1, 0), kernel.Var(0)),
			MkEq(u, Shift(ty, 2, 0), kernel.Var(1), Shift(a, 2, 0)),
		),
	)
	return Apps(kernel.Const("Eq.rec", u, LevelZero), ty, a, motive, MkEqRefl(u, ty, a), b, hab)
}

// MkEqTrans constructs a proof of Eq.{u} ty a c from hab : Eq.{u} ty a b and hbc : Eq.{u} ty b c.
func MkEqTrans(u kernel.Level, ty, a, b, c, hab, hbc kernel.Term) kernel.Term {
	// motive := fun (x : ty) (_ : Eq.{u} ty b x) => Eq.{u} ty a x
	motive := kernel.Lam("x", ty,
		kernel.Lam("_", MkEq(u, Shift(ty, 1, 0), Shift(b, 1, 0), kernel.Var(0)),
			MkEq(u, Shift(ty, 2, 0), Shift(a, 2, 0), kernel.Var(1)),
		),
	)
	return Apps(kernel.Const("Eq.rec", u, LevelZero), ty, b, motive, hab, c, hbc)
}

// MkEqSubst constructs a proof of (pred b) from hab : Eq.{u} ty a b and pa : pred a,
// where pred : ty -> Sort v.
func MkEqSubst(u, v kernel.Level, ty, pred, a, b, hab, pa kernel.Term) kernel.Term {
	// motive := fun (x : ty) (_ : Eq.{u} ty a x) => pred x
	motive := kernel.Lam("x", ty,
		kernel.Lam("_", MkEq(u, Shift(ty, 1, 0), Shift(a, 1, 0), kernel.Var(0)),
			kernel.App(Shift(pred, 2, 0), kernel.Var(1)),
		),
	)
	return Apps(kernel.Const("Eq.rec", u, v), ty, a, motive, pa, b, hab)
}

// MkCongrArg constructs a proof of Eq.{v} beta (f a) (f b) from hab : Eq.{u} alpha a b,
// where alpha : Sort u, beta : Sort v, f : alpha -> beta.
func MkCongrArg(u, v kernel.Level, alpha, beta, f, a, b, hab kernel.Term) kernel.Term {
	// motive := fun (x : alpha) (_ : Eq.{u} alpha a x) => Eq.{v} beta (f a) (f x)
	motive := kernel.Lam("x", alpha,
		kernel.Lam("_", MkEq(u, Shift(alpha, 1, 0), Shift(a, 1, 0), kernel.Var(0)),
			MkEq(v, Shift(beta, 2, 0), kernel.App(Shift(f, 2, 0), Shift(a, 2, 0)), kernel.App(Shift(f, 2, 0), kernel.Var(1))),
		),
	)
	return Apps(kernel.Const("Eq.rec", u, LevelZero), alpha, a, motive, MkEqRefl(v, beta, kernel.App(f, a)), b, hab)
}

// MkCongrFun constructs a proof of Eq.{v} beta (f a) (g a) from hfg : Eq.{imax u v} (alpha -> beta) f g,
// where alpha : Sort u, beta : Sort v, f g : alpha -> beta, a : alpha.
func MkCongrFun(u, v kernel.Level, alpha, beta, f, g, a, hfg kernel.Term) kernel.Term {
	fnTy := kernel.Arrow(alpha, beta)
	fnLvl := kernel.IMax(u, v)
	// motive := fun (k : alpha -> beta) (_ : Eq.{fnLvl} (alpha -> beta) f k) => Eq.{v} beta (f a) (k a)
	motive := kernel.Lam("k", fnTy,
		kernel.Lam("_", MkEq(fnLvl, Shift(fnTy, 1, 0), Shift(f, 1, 0), kernel.Var(0)),
			MkEq(v, Shift(beta, 2, 0), kernel.App(Shift(f, 2, 0), Shift(a, 2, 0)), kernel.App(kernel.Var(1), Shift(a, 2, 0))),
		),
	)
	return Apps(kernel.Const("Eq.rec", fnLvl, LevelZero), fnTy, f, motive, MkEqRefl(v, beta, kernel.App(f, a)), g, hfg)
}

// MkCongr constructs a proof of Eq.{v} beta (f a) (g b) from
// hfg : Eq.{imax u v} (alpha -> beta) f g and hab : Eq.{u} alpha a b.
func MkCongr(u, v kernel.Level, alpha, beta, f, g, a, b, hfg, hab kernel.Term) kernel.Term {
	p1 := MkCongrFun(u, v, alpha, beta, f, g, a, hfg)
	p2 := MkCongrArg(u, v, alpha, beta, g, a, b, hab)
	return MkEqTrans(v, beta, kernel.App(f, a), kernel.App(g, a), kernel.App(g, b), p1, p2)
}

// -----------------------------------------------------------------------------
// Propositional proof-term builders (using opsem's zero-axiom connectives)
// -----------------------------------------------------------------------------

func MkTrue() kernel.Term      { return kernel.Const(opsem.TrueType) }
func MkTrueIntro() kernel.Term { return kernel.Const(opsem.TrueIntro) }
func MkFalse() kernel.Term     { return kernel.Const(opsem.FalseType) }

func MkNot(p kernel.Term) kernel.Term {
	return kernel.App(kernel.Const(opsem.Not), p)
}

func MkAnd(a, b kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.And), a, b)
}

func MkAndIntro(a, b, ha, hb kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.AndIntro), a, b, ha, hb)
}

func MkAndLeft(a, b, hab kernel.Term) kernel.Term {
	motive := kernel.Lam("_", MkAnd(a, b), Shift(a, 1, 0))
	minor := kernel.Lam("ha", a, kernel.Lam("hb", Shift(b, 1, 0), kernel.Var(1)))
	return Apps(kernel.Const(opsem.AndRec, LevelZero), a, b, motive, minor, hab)
}

func MkAndRight(a, b, hab kernel.Term) kernel.Term {
	motive := kernel.Lam("_", MkAnd(a, b), Shift(b, 1, 0))
	minor := kernel.Lam("ha", a, kernel.Lam("hb", Shift(b, 1, 0), kernel.Var(0)))
	return Apps(kernel.Const(opsem.AndRec, LevelZero), a, b, motive, minor, hab)
}

func MkOr(a, b kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.Or), a, b)
}

func MkOrInl(a, b, ha kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.OrInl), a, b, ha)
}

func MkOrInr(a, b, hb kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.OrInr), a, b, hb)
}

// MkOrRec constructs a proof of target : Prop from hab : Or a b,
// onLeft : a -> target, and onRight : b -> target.
func MkOrRec(a, b, target, onLeft, onRight, hab kernel.Term) kernel.Term {
	motive := kernel.Lam("_", MkOr(a, b), Shift(target, 1, 0))
	return Apps(kernel.Const(opsem.OrRec), a, b, motive, onLeft, onRight, hab)
}

// MkFalseRec constructs a term of type target (in Sort v) from hf : False.
func MkFalseRec(v kernel.Level, target, hf kernel.Term) kernel.Term {
	motive := kernel.Lam("_", MkFalse(), Shift(target, 1, 0))
	return Apps(kernel.Const("False.rec", v), motive, hf)
}

// MkAbsurd constructs a term of type target (in Sort v) from hp : p and hnp : Not p.
func MkAbsurd(v kernel.Level, p, target, hp, hnp kernel.Term) kernel.Term {
	return MkFalseRec(v, target, kernel.App(hnp, hp))
}

// MkByContradiction constructs a proof of p : Prop from hRefute : Not p -> False,
// using emProof : (P : Prop) -> Or P (Not P).
func MkByContradiction(emProof, p, hRefute kernel.Term) kernel.Term {
	onLeft := kernel.Lam("hp", p, kernel.Var(0))
	onRight := kernel.Lam("hnp", MkNot(p),
		MkFalseRec(LevelZero, Shift(p, 1, 0), kernel.App(Shift(hRefute, 1, 0), kernel.Var(0))),
	)
	return MkOrRec(p, MkNot(p), p, onLeft, onRight, kernel.App(emProof, p))
}

// -----------------------------------------------------------------------------
// Diaconescu's Theorem: Classical.em derived purely from Classical.choice,
// propext, and Quot.sound (zero extra axioms!)
// -----------------------------------------------------------------------------

// AutoSubtypeInductive returns the Type-0 subtype inductive declaration:
//
//	inductive Auto.Subtype (α : Type 0) (p : α -> Prop) : Type 0
//	  | Auto.Subtype.mk (val : α) (property : p val)
func AutoSubtypeInductive() kernel.InductiveDecl {
	return kernel.InductiveDecl{
		Name:      AutoSubtypeName,
		NumParams: 2,
		Type:      kernel.Pi("α", Type0, kernel.Pi("p", kernel.Arrow(kernel.Var(0), PropSort), Type0)),
		Ctors: []kernel.CtorDecl{
			{
				Name: AutoSubtypeMkName,
				Type: kernel.Pi("α", Type0,
					kernel.Pi("p", kernel.Arrow(kernel.Var(0), PropSort),
						kernel.Pi("val", kernel.Var(1),
							kernel.Pi("property", kernel.App(kernel.Var(1), kernel.Var(0)),
								Apps(kernel.Const(AutoSubtypeName), kernel.Var(3), kernel.Var(2)),
							),
						),
					),
				),
			},
		},
	}
}

// EnsureAutoSubtype registers Auto.Subtype in env if it is not already declared.
func EnsureAutoSubtype(env *kernel.Env) error {
	if env == nil {
		return fmt.Errorf("auto: nil kernel environment")
	}
	if env.HasDecl(AutoSubtypeName) {
		return nil
	}
	return env.AddInductive(AutoSubtypeInductive())
}

// ClassicalEMProp returns the proposition ∀ P : Prop, Or P (Not P).
func ClassicalEMProp() kernel.Term {
	return kernel.Pi("P", PropSort, MkOr(kernel.Var(0), MkNot(kernel.Var(0))))
}

// ClassicalEMProof constructs a closed, kernel-checkable proof term of
// ∀ P : Prop, Or P (Not P) via Diaconescu's theorem using only Lean's
// standard foundations (Classical.choice, propext, Quot.sound) and
// opsem's Bool/Or/Not/False/True + Auto.Subtype.
func ClassicalEMProof() kernel.Term {
	boolTy := kernel.Const(opsem.BoolType)
	bTrue := kernel.Const(opsem.BoolTrue)
	bFalse := kernel.Const(opsem.BoolFalse)
	predTy := kernel.Arrow(boolTy, PropSort) // Bool -> Prop : Type 0 (Sort 1)

	// Helper: subVal(p, s) : Bool  (where p : Bool -> Prop, s : Auto.Subtype Bool p)
	subVal := func(p, s kernel.Term) kernel.Term {
		motive := kernel.Lam("_", Apps(kernel.Const(AutoSubtypeName), boolTy, p), boolTy)
		minor := kernel.Lam("v", boolTy, kernel.Lam("_", kernel.App(Shift(p, 1, 0), kernel.Var(0)), kernel.Var(1)))
		return Apps(kernel.Const(AutoSubtypeRecName, LevelOne), boolTy, p, motive, minor, s)
	}

	// Helper: subProp(p, s) : p (subVal(p, s))
	subProp := func(p, s kernel.Term) kernel.Term {
		motive := kernel.Lam("s", Apps(kernel.Const(AutoSubtypeName), boolTy, p),
			kernel.App(Shift(p, 1, 0), subVal(Shift(p, 1, 0), kernel.Var(0))),
		)
		minor := kernel.Lam("v", boolTy, kernel.Lam("hp", kernel.App(Shift(p, 1, 0), kernel.Var(0)), kernel.Var(0)))
		return Apps(kernel.Const(AutoSubtypeRecName, LevelZero), boolTy, p, motive, minor, s)
	}

	// Helper: funext for Bool -> Prop using Quot.sound + Quot.lift.
	// Given f, g : Bool -> Prop and h : ∀ b : Bool, Eq.{1} Prop (f b) (g b),
	// returns proof of Eq.{1} (Bool -> Prop) f g.
	mkFunextBoolProp := func(f, g, h kernel.Term) kernel.Term {
		// rel := fun (f1 f2 : Bool -> Prop) => ∀ b : Bool, Eq.{1} Prop (f1 b) (f2 b)
		rel := kernel.Lam("f1", predTy,
			kernel.Lam("f2", predTy,
				kernel.Pi("b", boolTy,
					MkEq(LevelOne, PropSort, kernel.App(kernel.Var(2), kernel.Var(0)), kernel.App(kernel.Var(1), kernel.Var(0))),
				),
			),
		)
		qTy := Apps(kernel.Const("Quot", LevelOne), predTy, rel)
		qMk := func(x kernel.Term) kernel.Term {
			return Apps(kernel.Const("Quot.mk", LevelOne), predTy, rel, x)
		}
		// eval := fun (q : Q) (b : Bool) =>
		//   Quot.lift.{1, 1} (Bool -> Prop) rel Prop (fun k => k b) (fun k1 k2 hk => hk b) q
		evalFn := kernel.Lam("q", qTy,
			kernel.Lam("b", boolTy,
				Apps(kernel.Const("Quot.lift", LevelOne, LevelOne),
					predTy, rel, PropSort,
					kernel.Lam("k", predTy, kernel.App(kernel.Var(0), kernel.Var(1))),
					kernel.Lam("k1", predTy,
						kernel.Lam("k2", predTy,
							kernel.Lam("hk", kernel.Pi("x", boolTy, MkEq(LevelOne, PropSort, kernel.App(kernel.Var(2), kernel.Var(0)), kernel.App(kernel.Var(1), kernel.Var(0)))),
								kernel.App(kernel.Var(0), kernel.Var(3)),
							),
						),
					),
					kernel.Var(1),
				),
			),
		)
		hq := Apps(kernel.Const("Quot.sound", LevelOne), predTy, rel, f, g, h)
		return MkCongrArg(LevelOne, LevelOne, qTy, predTy, evalFn, qMk(f), qMk(g), hq)
	}

	// Helper: trueNeqFalse(h : Eq.{1} Bool true false) : False
	mkTrueNeqFalse := func(h kernel.Term) kernel.Term {
		// isTrue(b) := Bool.rec.{1} (fun _ => Prop) False True b
		isTrue := func(b kernel.Term) kernel.Term {
			return Apps(kernel.Const(opsem.BoolRec, LevelOne),
				kernel.Lam("_", boolTy, PropSort),
				MkFalse(),
				MkTrue(),
				b,
			)
		}
		motive := kernel.Lam("b", boolTy,
			kernel.Lam("_", MkEq(LevelOne, boolTy, bTrue, kernel.Var(0)),
				isTrue(kernel.Var(1)),
			),
		)
		return Apps(kernel.Const("Eq.rec", LevelOne, LevelZero), boolTy, bTrue, motive, MkTrueIntro(), bFalse, h)
	}

	// Inside λ (P : Prop) => ...
	// Let's use explicit Let bindings to keep the term compact and de Bruijn indices crystal clear.
	// Depth 0: P = Var(0)
	// Let U : Bool -> Prop := fun x : Bool => Or (Eq.{1} Bool x true) P
	uDef := kernel.Lam("x", boolTy, MkOr(MkEq(LevelOne, boolTy, kernel.Var(0), bTrue), kernel.Var(1)))
	// Depth 1: U = Var(0), P = Var(1)
	// Let V : Bool -> Prop := fun x : Bool => Or (Eq.{1} Bool x false) P
	vDef := kernel.Lam("x", boolTy, MkOr(MkEq(LevelOne, boolTy, kernel.Var(0), bFalse), kernel.Var(2)))

	// Depth 2: V = Var(0), U = Var(1), P = Var(2)
	subU := Apps(kernel.Const(AutoSubtypeName), boolTy, kernel.Var(1))

	// Let exU : Nonempty.{1} (Auto.Subtype Bool U) := Nonempty.intro (mk true (Or.inl refl))
	exUDef := Apps(kernel.Const("Nonempty.intro", LevelOne), subU,
		Apps(kernel.Const(AutoSubtypeMkName), boolTy, kernel.Var(1), bTrue,
			MkOrInl(MkEq(LevelOne, boolTy, bTrue, bTrue), kernel.Var(2), MkEqRefl(LevelOne, boolTy, bTrue)),
		),
	)
	// Depth 3: exU = Var(0), V = Var(1), U = Var(2), P = Var(3)
	subV3 := Apps(kernel.Const(AutoSubtypeName), boolTy, kernel.Var(1))
	exVDef := Apps(kernel.Const("Nonempty.intro", LevelOne), subV3,
		Apps(kernel.Const(AutoSubtypeMkName), boolTy, kernel.Var(1), bFalse,
			MkOrInl(MkEq(LevelOne, boolTy, bFalse, bFalse), kernel.Var(3), MkEqRefl(LevelOne, boolTy, bFalse)),
		),
	)

	// Depth 4: exV = Var(0), exU = Var(1), V = Var(2), U = Var(3), P = Var(4)
	suDef := Apps(kernel.Const("Classical.choice", LevelOne),
		Apps(kernel.Const(AutoSubtypeName), boolTy, kernel.Var(3)),
		kernel.Var(1),
	)
	// Depth 5: su = Var(0), exV = Var(1), exU = Var(2), V = Var(3), U = Var(4), P = Var(5)
	svDef := Apps(kernel.Const("Classical.choice", LevelOne),
		Apps(kernel.Const(AutoSubtypeName), boolTy, kernel.Var(3)),
		kernel.Var(1),
	)

	// Depth 6: sv = Var(0), su = Var(1), exV = Var(2), exU = Var(3), V = Var(4), U = Var(5), P = Var(6)
	uVal := subVal(kernel.Var(5), kernel.Var(1))
	vVal := subVal(kernel.Var(4), kernel.Var(0))

	// Let u : Bool := subVal U su
	// Depth 7: u = Var(0), sv = Var(1), su = Var(2), exV = Var(3), exU = Var(4), V = Var(5), U = Var(6), P = Var(7)
	// Let v : Bool := subVal V sv
	// Depth 8: v = Var(0), u = Var(1), sv = Var(2), su = Var(3), exV = Var(4), exU = Var(5), V = Var(6), U = Var(7), P = Var(8)

	// Build hneq : Not (Eq.{1} Bool u v) -> Not P  at depth 8.
	// Inside fun (huv_ne : Eq.{1} Bool u v -> False) (hp : P) => ...
	// Depth 10: hp = Var(0), huv_ne = Var(1), v = Var(2), u = Var(3), sv = Var(4), su = Var(5),
	//           exV = Var(6), exU = Var(7), V = Var(8), U = Var(9), P = Var(10)
	hUVPointwise := kernel.Lam("x", boolTy,
		// Depth 11: x = Var(0), hp = Var(1), ..., V = Var(9), U = Var(10), P = Var(11)
		Apps(kernel.Const("propext"),
			kernel.App(kernel.Var(10), kernel.Var(0)),
			kernel.App(kernel.Var(9), kernel.Var(0)),
			kernel.Lam("_", kernel.App(kernel.Var(10), kernel.Var(0)),
				MkOrInr(MkEq(LevelOne, boolTy, kernel.Var(1), bFalse), kernel.Var(12), kernel.Var(2)),
			),
			kernel.Lam("_", kernel.App(kernel.Var(9), kernel.Var(0)),
				MkOrInr(MkEq(LevelOne, boolTy, kernel.Var(1), bTrue), kernel.Var(12), kernel.Var(2)),
			),
		),
	)
	hUV := mkFunextBoolProp(kernel.Var(9), kernel.Var(8), hUVPointwise)

	// Transport u = subVal U (Classical.choice exU) along hUV : Eq (Bool -> Prop) U V
	// motive := fun (Q : Bool -> Prop) (_ : Eq.{1} (Bool -> Prop) U Q) =>
	//   (hne : Nonempty.{1} (Auto.Subtype Bool Q)) ->
	//     Eq.{1} Bool u (subVal Q (Classical.choice.{1} (Auto.Subtype Bool Q) hne))
	transportMotive := kernel.Lam("Q", predTy,
		kernel.Lam("_", MkEq(LevelOne, predTy, kernel.Var(10), kernel.Var(0)),
			kernel.Pi("hne", kernel.App(kernel.Const("Nonempty", LevelOne), Apps(kernel.Const(AutoSubtypeName), boolTy, kernel.Var(1))),
				MkEq(LevelOne, boolTy,
					kernel.Var(6), // u at depth 10 + 3 = 13 -> 3+3 = 6
					subVal(kernel.Var(2), Apps(kernel.Const("Classical.choice", LevelOne), Apps(kernel.Const(AutoSubtypeName), boolTy, kernel.Var(2)), kernel.Var(0))),
				),
			),
		),
	)
	// Minor at Q = U: fun (hne : Nonempty (Auto.Subtype Bool U)) => Eq.refl Bool u
	// (valid by proof irrelevance: hne == exU, so subVal U (choice hne) == u!)
	transportMinor := kernel.Lam("hne",
		kernel.App(kernel.Const("Nonempty", LevelOne), Apps(kernel.Const(AutoSubtypeName), boolTy, kernel.Var(9))),
		MkEqRefl(LevelOne, boolTy, kernel.Var(4)), // u at depth 11 -> 3+1 = 4
	)
	huvEq := kernel.App(
		Apps(kernel.Const("Eq.rec", LevelOne, LevelZero), predTy, kernel.Var(9), transportMotive, transportMinor, kernel.Var(8), hUV),
		kernel.Var(6), // exV at depth 10
	)
	hneq := kernel.Lam("huv_ne", MkNot(MkEq(LevelOne, boolTy, kernel.Var(1), kernel.Var(0))),
		kernel.Lam("hp", kernel.Var(9),
			kernel.App(kernel.Var(1), huvEq),
		),
	)

	// Now case-split on hu : U u (= Or (Eq Bool u true) P) and hv : V v (= Or (Eq Bool v false) P) at depth 8!
	// Depth 8: v = Var(0), u = Var(1), sv = Var(2), su = Var(3), exV = Var(4), exU = Var(5), V = Var(6), U = Var(7), P = Var(8)
	hu := subProp(kernel.Var(7), kernel.Var(3)) // : Or (Eq Bool u true) P
	hv := subProp(kernel.Var(6), kernel.Var(2)) // : Or (Eq Bool v false) P
	goal8 := MkOr(kernel.Var(8), MkNot(kernel.Var(8)))

	// Inside left branch of hu (hut : Eq Bool u true) at depth 9:
	// hut = Var(0), v = Var(1), u = Var(2), ..., P = Var(9)
	goal9 := MkOr(kernel.Var(9), MkNot(kernel.Var(9)))
	// Inside left branch of hv (hvf : Eq Bool v false) at depth 10:
	// hvf = Var(0), hut = Var(1), v = Var(2), u = Var(3), ..., P = Var(10)
	// Build huv_ne : Not (Eq Bool u v) = fun (huv : Eq Bool u v) => false
	// At depth 11: huv = Var(0), hvf = Var(1), hut = Var(2), v = Var(3), u = Var(4)
	trueEqFalse := MkEqTrans(LevelOne, boolTy, bTrue, kernel.Var(4), bFalse,
		MkEqSymm(LevelOne, boolTy, kernel.Var(4), bTrue, kernel.Var(2)),
		MkEqTrans(LevelOne, boolTy, kernel.Var(4), kernel.Var(3), bFalse, kernel.Var(0), kernel.Var(1)),
	)
	huvNe10 := kernel.Lam("huv", MkEq(LevelOne, boolTy, kernel.Var(3), kernel.Var(2)),
		mkTrueNeqFalse(trueEqFalse),
	)
	notP10 := kernel.App(Shift(hneq, 2, 0), huvNe10)

	innerCase := MkOrRec(
		MkEq(LevelOne, boolTy, kernel.Var(1), bFalse),
		kernel.Var(9),
		goal9,
		kernel.Lam("hvf", MkEq(LevelOne, boolTy, kernel.Var(1), bFalse),
			MkOrInr(kernel.Var(10), MkNot(kernel.Var(10)), notP10),
		),
		kernel.Lam("hp", kernel.Var(9),
			MkOrInl(kernel.Var(10), MkNot(kernel.Var(10)), kernel.Var(0)),
		),
		Shift(hv, 1, 0),
	)

	outerCase := MkOrRec(
		MkEq(LevelOne, boolTy, kernel.Var(1), bTrue),
		kernel.Var(8),
		goal8,
		kernel.Lam("hut", MkEq(LevelOne, boolTy, kernel.Var(1), bTrue), innerCase),
		kernel.Lam("hp", kernel.Var(8),
			MkOrInl(kernel.Var(9), MkNot(kernel.Var(9)), kernel.Var(0)),
		),
		hu,
	)

	body := kernel.Let("U", predTy, uDef,
		kernel.Let("V", predTy, vDef,
			kernel.Let("exU", kernel.App(kernel.Const("Nonempty", LevelOne), subU), exUDef,
				kernel.Let("exV", kernel.App(kernel.Const("Nonempty", LevelOne), subV3), exVDef,
					kernel.Let("su", Apps(kernel.Const(AutoSubtypeName), boolTy, kernel.Var(3)), suDef,
						kernel.Let("sv", Apps(kernel.Const(AutoSubtypeName), boolTy, kernel.Var(3)), svDef,
							kernel.Let("u", boolTy, uVal,
								kernel.Let("v", boolTy, Shift(vVal, 1, 0), outerCase),
							),
						),
					),
				),
			),
		),
	)
	return kernel.Lam("P", PropSort, body)
}

// ProveClassicalEM ensures Auto.Subtype is registered in env (if non-nil) and
// returns the proposition and kernel-checkable proof term of Diaconescu's theorem
// (∀ P : Prop, Or P (Not P)) with zero extra axioms.
func ProveClassicalEM(env *kernel.Env) (prop, proof kernel.Term, err error) {
	if env != nil {
		if err := EnsureAutoSubtype(env); err != nil {
			return nil, nil, err
		}
	}
	return ClassicalEMProp(), ClassicalEMProof(), nil
}

// -----------------------------------------------------------------------------
// CertBuilder: zero-axiom certificate assembly with DeclDef interning
// -----------------------------------------------------------------------------

// CertBuilder constructs a kernel.Certificate containing only DeclInductive,
// DeclDef, and TheoremCert entries (never DeclAxiom).
type CertBuilder struct {
	decls    []kernel.Decl
	theorems []kernel.TheoremCert
	seenDecl map[string]bool
	internID int
}

// NewCertBuilder creates an empty CertBuilder.
func NewCertBuilder() *CertBuilder {
	return &CertBuilder{
		seenDecl: make(map[string]bool),
	}
}

// AddInductive adds an inductive declaration if not already present.
func (cb *CertBuilder) AddInductive(ind kernel.InductiveDecl) {
	if cb.seenDecl[ind.Name] {
		return
	}
	cb.seenDecl[ind.Name] = true
	indCopy := ind
	cb.decls = append(cb.decls, kernel.Decl{
		Kind:        kernel.DeclInductive,
		Name:        ind.Name,
		LevelParams: slices.Clone(ind.LevelParams),
		Inductive:   &indCopy,
	})
}

// AddDef adds a transparent definition name : ty := val if not already present,
// and returns Const(name).
func (cb *CertBuilder) AddDef(name string, ty, val kernel.Term, levelParams []string) kernel.Term {
	if !cb.seenDecl[name] {
		cb.seenDecl[name] = true
		cb.decls = append(cb.decls, kernel.Decl{
			Kind:        kernel.DeclDef,
			Name:        name,
			LevelParams: slices.Clone(levelParams),
			Type:        ty,
			Val:         val,
		})
	}
	return kernel.Const(name)
}

// InternDef allocates a fresh DeclDef name with prefix and registers ty := val,
// returning a Const reference to it for DAG sharing inside certificates.
func (cb *CertBuilder) InternDef(prefix string, ty, val kernel.Term) kernel.Term {
	for {
		cb.internID++
		name := fmt.Sprintf("%s_%d", prefix, cb.internID)
		if !cb.seenDecl[name] {
			return cb.AddDef(name, ty, val, nil)
		}
	}
}

// EnsureClassicalEM registers Auto.Subtype and Auto.Classical.em in cb (if not
// already present) and returns Const("Auto.Classical.em").
func EnsureClassicalEM(cb *CertBuilder) kernel.Term {
	cb.AddInductive(AutoSubtypeInductive())
	return cb.AddDef(AutoClassicalEMName, ClassicalEMProp(), ClassicalEMProof(), nil)
}

// AddTheorem appends a TheoremCert to cb.
func (cb *CertBuilder) AddTheorem(name string, prop, proof kernel.Term, levelParams []string) {
	cb.theorems = append(cb.theorems, kernel.TheoremCert{
		Name:        name,
		LevelParams: slices.Clone(levelParams),
		Prop:        prop,
		Proof:       proof,
	})
}

// BuildCert finalizes and returns the assembled kernel.Certificate.
// If kernelHash is empty, kernel.KernelHash() is used.
func (cb *CertBuilder) BuildCert(kernelHash string) *kernel.Certificate {
	if kernelHash == "" {
		kernelHash = kernel.KernelHash()
	}
	return &kernel.Certificate{
		Version:    kernel.CertVersion,
		KernelHash: kernelHash,
		Decls:      slices.Clone(cb.decls),
		Theorems:   slices.Clone(cb.theorems),
	}
}
