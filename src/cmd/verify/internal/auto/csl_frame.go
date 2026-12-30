// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package auto

import (
	"fmt"
	"strings"

	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/csl"
	"cmd/verify/internal/logic/opsem"
)

// Exported CSL frame-inference helper declaration names (zero DeclAxioms).
const (
	AutoCSLMaskFunextName    = "Auto.CSL.mask_funext"
	AutoCSLSepCommName       = "Auto.CSL.sep_comm"
	AutoCSLSepMonoLName      = "Auto.CSL.sep_mono_l"
	AutoCSLSepMonoRName      = "Auto.CSL.sep_mono_r"
	AutoCSLSepAssocLName     = "Auto.CSL.sep_assoc_l"
	AutoCSLSepAssocRName     = "Auto.CSL.sep_assoc_r"
	AutoCSLSepEmpLName       = "Auto.CSL.sep_emp_l"
	AutoCSLSepEmpLIntroName  = "Auto.CSL.sep_emp_l_intro"
	AutoCSLSepEmpRName       = "Auto.CSL.sep_emp_r"
	AutoCSLSepEmpRIntroName  = "Auto.CSL.sep_emp_r_intro"
	AutoCSLBoolFalseNeTrue   = "Auto.CSL.false_ne_true"
	AutoCSLBoolOrAssocName   = "Auto.CSL.bool_or_assoc"
	AutoCSLBoolOrTrueRName   = "Auto.CSL.bool_or_true_r"
)

// FlattenSep recursively flattens nested CSL.Sep assertions into a flat list
// of atomic assertions, dropping CSL.Emp units.
func FlattenSep(a kernel.Term) []kernel.Term {
	if a == nil {
		return nil
	}
	if c, ok := a.(kernel.ConstTerm); ok && c.Name == csl.Emp {
		return nil
	}
	head, args := AppSpine(a)
	if c, ok := head.(kernel.ConstTerm); ok && c.Name == csl.Sep && len(args) == 2 {
		left := FlattenSep(args[0])
		right := FlattenSep(args[1])
		out := make([]kernel.Term, 0, len(left)+len(right))
		out = append(out, left...)
		out = append(out, right...)
		return out
	}
	return []kernel.Term{a}
}

// BuildSep rebuilds a right-associated CSL.Sep assertion from atoms, returning
// CSL.Emp when atoms is empty.
func BuildSep(atoms []kernel.Term) kernel.Term {
	if len(atoms) == 0 {
		return kernel.Const(csl.Emp)
	}
	cur := atoms[len(atoms)-1]
	for i := len(atoms) - 2; i >= 0; i-- {
		cur = Apps(kernel.Const(csl.Sep), atoms[i], cur)
	}
	return cur
}

func cslNatTy() kernel.Term  { return kernel.Const(opsem.NatType) }
func cslBoolTy() kernel.Term { return kernel.Const(opsem.BoolType) }
func cslGTy() kernel.Term    { return kernel.Const(opsem.GlobalStateType) }
func cslMaskTy() kernel.Term { return kernel.Const(csl.MaskType) }
func cslAssnTy() kernel.Term { return kernel.Const(csl.AssertionType) }

func cslExists(ty, pred kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.Exists, LevelOne), ty, pred)
}

func cslExistsIntro(ty, pred, witness, pf kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.ExistsMk, LevelOne), ty, pred, witness, pf)
}

func cslExistsRec(ty, pred, target, elimFn, ex kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.ExistsRec, LevelOne), ty, pred,
		kernel.Lam("_", cslExists(ty, pred), Shift(target, 1, 0)),
		elimFn, ex)
}

func cslSepBody(p, q, g, m, m1, m2 kernel.Term) kernel.Term {
	return MkAnd(
		Apps(kernel.Const(csl.Disjoint), m1, m2),
		MkAnd(
			kernel.Pi("a", cslNatTy(),
				MkEq(LevelOne, cslBoolTy(),
					kernel.App(Shift(m, 1, 0), kernel.Var(0)),
					Apps(kernel.Const(csl.Union), Shift(m1, 1, 0), Shift(m2, 1, 0), kernel.Var(0)),
				),
			),
			MkAnd(Apps(p, g, m1), Apps(q, g, m2)),
		),
	)
}

type cslLemmaSpec struct {
	name string
	ty   kernel.Term
	val  kernel.Term
}

func buildCSLFrameLemmas() []cslLemmaSpec {
	natTy := cslNatTy()
	boolTy := cslBoolTy()
	gTy := cslGTy()
	maskTy := cslMaskTy()
	assnTy := cslAssnTy()
	bFalse := kernel.Const(opsem.BoolFalse)
	bTrue := kernel.Const(opsem.BoolTrue)
	bOr := kernel.Const(opsem.BoolOr)

	// 1. Auto.CSL.false_ne_true : Eq Bool false true -> False
	falseNeTrueTy := kernel.Arrow(MkEq(LevelOne, boolTy, bFalse, bTrue), MkFalse())
	falseNeTrueVal := kernel.Lam("h", MkEq(LevelOne, boolTy, bFalse, bTrue),
		// Transport True along (false = true) using P(b) := Bool.rec Prop True False b.
		Apps(kernel.Const("Eq.rec", LevelOne, LevelZero),
			boolTy, bFalse,
			kernel.Lam("b", boolTy,
				kernel.Lam("_", MkEq(LevelOne, boolTy, bFalse, kernel.Var(0)),
					Apps(kernel.Const(opsem.BoolRec, LevelOne),
						kernel.Lam("_", boolTy, PropSort),
						MkTrue(),
						MkFalse(),
						kernel.Var(1),
					),
				),
			),
			MkTrueIntro(),
			bTrue,
			kernel.Var(0),
		),
	)

	// 2. Auto.CSL.bool_or_assoc : ∀ x y z : Bool, Eq Bool (or (or x y) z) (or x (or y z))
	boolOrAssocTy := kernel.Pi("x", boolTy, kernel.Pi("y", boolTy, kernel.Pi("z", boolTy,
		MkEq(LevelOne, boolTy,
			Apps(bOr, Apps(bOr, kernel.Var(2), kernel.Var(1)), kernel.Var(0)),
			Apps(bOr, kernel.Var(2), Apps(bOr, kernel.Var(1), kernel.Var(0))),
		),
	)))
	boolOrAssocVal := kernel.Lam("x", boolTy, kernel.Lam("y", boolTy, kernel.Lam("z", boolTy,
		Apps(kernel.Const(opsem.BoolRec, LevelZero),
			kernel.Lam("bx", boolTy,
				MkEq(LevelOne, boolTy,
					Apps(bOr, Apps(bOr, kernel.Var(0), kernel.Var(2)), kernel.Var(1)),
					Apps(bOr, kernel.Var(0), Apps(bOr, kernel.Var(2), kernel.Var(1))),
				),
			),
			// bx = false: or (or false y) z = or y z = or false (or y z)
			MkEqRefl(LevelOne, boolTy, Apps(bOr, kernel.Var(1), kernel.Var(0))),
			// bx = true: or (or true y) z = true = or true (or y z)
			MkEqRefl(LevelOne, boolTy, bTrue),
			kernel.Var(2),
		),
	)))

	// 3. Auto.CSL.bool_or_true_r : ∀ x : Bool, Eq Bool (or x true) true
	boolOrTrueRTy := kernel.Pi("x", boolTy, MkEq(LevelOne, boolTy, Apps(bOr, kernel.Var(0), bTrue), bTrue))
	boolOrTrueRVal := kernel.Lam("x", boolTy,
		Apps(kernel.Const(opsem.BoolRec, LevelZero),
			kernel.Lam("bx", boolTy, MkEq(LevelOne, boolTy, Apps(bOr, kernel.Var(0), bTrue), bTrue)),
			MkEqRefl(LevelOne, boolTy, bTrue),
			MkEqRefl(LevelOne, boolTy, bTrue),
			kernel.Var(0),
		),
	)

	// 4. Auto.CSL.mask_funext : ∀ m1 m2 : Mask, (∀ a : Nat, Eq Bool (m1 a) (m2 a)) -> Eq Mask m1 m2
	// Proved from Lean's standard Quot.sound + Quot.lift + eta-equivalence.
	relR := kernel.Lam("f", maskTy, kernel.Lam("g", maskTy,
		kernel.Pi("a", natTy,
			MkEq(LevelOne, boolTy, kernel.App(kernel.Var(2), kernel.Var(0)), kernel.App(kernel.Var(1), kernel.Var(0))),
		),
	))
	quotTy := Apps(kernel.Const("Quot", LevelOne), maskTy, relR)
	// evalQ (q : Quot Mask R) : Mask := fun a => Quot.lift Mask R Bool (fun f => f a) (fun f g h => h a) q
	evalQ := kernel.Lam("q", quotTy, kernel.Lam("a", natTy,
		Apps(kernel.Const("Quot.lift", LevelOne, LevelOne),
			maskTy, relR, boolTy,
			kernel.Lam("f", maskTy, kernel.App(kernel.Var(0), kernel.Var(1))),
			kernel.Lam("f", maskTy, kernel.Lam("g", maskTy,
				kernel.Lam("h", Apps(relR, kernel.Var(1), kernel.Var(0)),
					kernel.App(kernel.Var(0), kernel.Var(3)),
				),
			)),
			kernel.Var(1),
		),
	))
	maskFunextTy := kernel.Pi("m1", maskTy, kernel.Pi("m2", maskTy,
		kernel.Arrow(
			kernel.Pi("a", natTy,
				MkEq(LevelOne, boolTy, kernel.App(kernel.Var(2), kernel.Var(0)), kernel.App(kernel.Var(1), kernel.Var(0))),
			),
			MkEq(LevelOne, maskTy, kernel.Var(1), kernel.Var(0)),
		),
	))
	maskFunextVal := kernel.Lam("m1", maskTy, kernel.Lam("m2", maskTy,
		kernel.Lam("h",
			kernel.Pi("a", natTy,
				MkEq(LevelOne, boolTy, kernel.App(kernel.Var(2), kernel.Var(0)), kernel.App(kernel.Var(1), kernel.Var(0))),
			),
			// 0=h, 1=m2, 2=m1
			MkCongrArg(LevelOne, LevelOne, quotTy, maskTy, evalQ,
				Apps(kernel.Const("Quot.mk", LevelOne), maskTy, relR, kernel.Var(2)),
				Apps(kernel.Const("Quot.mk", LevelOne), maskTy, relR, kernel.Var(1)),
				Apps(kernel.Const("Quot.sound", LevelOne), maskTy, relR, kernel.Var(2), kernel.Var(1), kernel.Var(0)),
			),
		),
	))

	// 5. Auto.CSL.sep_comm : ∀ P Q g m, Sep P Q g m -> Sep Q P g m
	sepCommTy := kernel.Pi("P", assnTy, kernel.Pi("Q", assnTy, kernel.Pi("g", gTy, kernel.Pi("m", maskTy,
		kernel.Arrow(
			Apps(kernel.Const(csl.Sep), kernel.Var(3), kernel.Var(2), kernel.Var(1), kernel.Var(0)),
			Apps(kernel.Const(csl.Sep), kernel.Var(2), kernel.Var(3), kernel.Var(1), kernel.Var(0)),
		),
	))))
	sepCommVal := kernel.Const(csl.SepComm)

	// 6. Auto.CSL.sep_mono_l : ∀ P1 P2 Q g m, (∀ m1, P1 g m1 -> P2 g m1) -> Sep P1 Q g m -> Sep P2 Q g m
	sepMonoLTy := kernel.Pi("P1", assnTy, kernel.Pi("P2", assnTy, kernel.Pi("Q", assnTy,
		kernel.Pi("g", gTy, kernel.Pi("m", maskTy,
			Arrows(
				kernel.Pi("m1", maskTy, kernel.Arrow(Apps(kernel.Var(5), kernel.Var(2), kernel.Var(0)), Apps(kernel.Var(4), kernel.Var(2), kernel.Var(0)))),
				Apps(kernel.Const(csl.Sep), kernel.Var(4), kernel.Var(2), kernel.Var(1), kernel.Var(0)),
				Apps(kernel.Const(csl.Sep), kernel.Var(3), kernel.Var(2), kernel.Var(1), kernel.Var(0)),
			),
		)),
	)))
	sepMonoLVal := func() kernel.Term {
		// Binders: P1=6, P2=5, Q=4, g=3, m=2, hf=1, h=0
		targetAtH := Apps(kernel.Const(csl.Sep), kernel.Var(5), kernel.Var(4), kernel.Var(3), kernel.Var(2))
		m2PredAtM1 := kernel.Lam("m2", maskTy, cslSepBody(kernel.Var(8), kernel.Var(6), kernel.Var(5), kernel.Var(4), kernel.Var(1), kernel.Var(0)))
		m1PredAtH := kernel.Lam("m1", maskTy, cslExists(maskTy, m2PredAtM1))

		// Inside m2 elim: 0=hp, 1=m2, 2=hm1, 3=m1, 4=h, 5=hf, 6=m, 7=g, 8=Q, 9=P2, 10=P1
		P1, P2, Q, g, m, hf, m1, m2 := kernel.Var(10), kernel.Var(9), kernel.Var(8), kernel.Var(7), kernel.Var(6), kernel.Var(5), kernel.Var(3), kernel.Var(1)
		disj := Apps(kernel.Const(csl.Disjoint), m1, m2)
		uEq := kernel.Pi("a", natTy, MkEq(LevelOne, boolTy, kernel.App(Shift(m, 1, 0), kernel.Var(0)), Apps(kernel.Const(csl.Union), Shift(m1, 1, 0), Shift(m2, 1, 0), kernel.Var(0))))
		p1q := MkAnd(Apps(P1, g, m1), Apps(Q, g, m2))
		p2q := MkAnd(Apps(P2, g, m1), Apps(Q, g, m2))
		hDisj := MkAndLeft(disj, MkAnd(uEq, p1q), kernel.Var(0))
		hRest := MkAndRight(disj, MkAnd(uEq, p1q), kernel.Var(0))
		hUEq := MkAndLeft(uEq, p1q, hRest)
		hP1Q := MkAndRight(uEq, p1q, hRest)
		hP1 := MkAndLeft(Apps(P1, g, m1), Apps(Q, g, m2), hP1Q)
		hQ := MkAndRight(Apps(P1, g, m1), Apps(Q, g, m2), hP1Q)
		hP2 := Apps(hf, m1, hP1)
		newBody := MkAndIntro(disj, MkAnd(uEq, p2q), hDisj,
			MkAndIntro(uEq, p2q, hUEq, MkAndIntro(Apps(P2, g, m1), Apps(Q, g, m2), hP2, hQ)))

		outM2Pred := kernel.Lam("m2'", maskTy, cslSepBody(Shift(P2, 1, 0), Shift(Q, 1, 0), Shift(g, 1, 0), Shift(m, 1, 0), Shift(m1, 1, 0), kernel.Var(0)))
		outM1Pred := kernel.Lam("m1'", maskTy,
			cslExists(maskTy, kernel.Lam("m2'", maskTy, cslSepBody(Shift(P2, 2, 0), Shift(Q, 2, 0), Shift(g, 2, 0), Shift(m, 2, 0), kernel.Var(1), kernel.Var(0)))),
		)
		res := cslExistsIntro(maskTy, outM1Pred, m1, cslExistsIntro(maskTy, outM2Pred, m2, newBody))

		m2Elim := kernel.Lam("m2", maskTy, kernel.Lam("hp", cslSepBody(kernel.Var(9), kernel.Var(7), kernel.Var(6), kernel.Var(5), kernel.Var(2), kernel.Var(0)), res))
		// Inside m1 elim: 0=hm1, 1=m1, 2=h, 3=hf, 4=m, 5=g, 6=Q, 7=P2, 8=P1
		m1Elim := kernel.Lam("m1", maskTy, kernel.Lam("hm1", cslExists(maskTy, kernel.Lam("m2", maskTy, cslSepBody(kernel.Var(8), kernel.Var(6), kernel.Var(5), kernel.Var(4), kernel.Var(1), kernel.Var(0)))),
			cslExistsRec(maskTy,
				kernel.Lam("m2", maskTy, cslSepBody(kernel.Var(9), kernel.Var(7), kernel.Var(6), kernel.Var(5), kernel.Var(2), kernel.Var(0))),
				Shift(targetAtH, 2, 0),
				m2Elim,
				kernel.Var(0),
			),
		))
		return kernel.Lam("P1", assnTy, kernel.Lam("P2", assnTy, kernel.Lam("Q", assnTy,
			kernel.Lam("g", gTy, kernel.Lam("m", maskTy,
				kernel.Lam("hf",
					kernel.Pi("m1", maskTy, kernel.Arrow(Apps(kernel.Var(5), kernel.Var(2), kernel.Var(0)), Apps(kernel.Var(4), kernel.Var(2), kernel.Var(0)))),
					kernel.Lam("h", Apps(kernel.Const(csl.Sep), kernel.Var(5), kernel.Var(3), kernel.Var(2), kernel.Var(1)),
						cslExistsRec(maskTy, m1PredAtH, targetAtH, m1Elim, kernel.Var(0)),
					),
				),
			)),
		)))
	}()

	// 7. Auto.CSL.sep_mono_r : ∀ P Q1 Q2 g m, (∀ m2, Q1 g m2 -> Q2 g m2) -> Sep P Q1 g m -> Sep P Q2 g m
	sepMonoRTy := kernel.Pi("P", assnTy, kernel.Pi("Q1", assnTy, kernel.Pi("Q2", assnTy,
		kernel.Pi("g", gTy, kernel.Pi("m", maskTy,
			Arrows(
				kernel.Pi("m2", maskTy, kernel.Arrow(Apps(kernel.Var(4), kernel.Var(2), kernel.Var(0)), Apps(kernel.Var(3), kernel.Var(2), kernel.Var(0)))),
				Apps(kernel.Const(csl.Sep), kernel.Var(4), kernel.Var(3), kernel.Var(1), kernel.Var(0)),
				Apps(kernel.Const(csl.Sep), kernel.Var(4), kernel.Var(2), kernel.Var(1), kernel.Var(0)),
			),
		)),
	)))
	sepMonoRVal := kernel.Lam("P", assnTy, kernel.Lam("Q1", assnTy, kernel.Lam("Q2", assnTy,
		kernel.Lam("g", gTy, kernel.Lam("m", maskTy,
			kernel.Lam("hf",
				kernel.Pi("m2", maskTy, kernel.Arrow(Apps(kernel.Var(4), kernel.Var(2), kernel.Var(0)), Apps(kernel.Var(3), kernel.Var(2), kernel.Var(0)))),
				kernel.Lam("h", Apps(kernel.Const(csl.Sep), kernel.Var(5), kernel.Var(4), kernel.Var(2), kernel.Var(1)),
					// 0=h, 1=hf, 2=m, 3=g, 4=Q2, 5=Q1, 6=P
					Apps(kernel.Const(AutoCSLSepCommName), kernel.Var(4), kernel.Var(6), kernel.Var(3), kernel.Var(2),
						Apps(kernel.Const(AutoCSLSepMonoLName), kernel.Var(5), kernel.Var(4), kernel.Var(6), kernel.Var(3), kernel.Var(2), kernel.Var(1),
							Apps(kernel.Const(AutoCSLSepCommName), kernel.Var(6), kernel.Var(5), kernel.Var(3), kernel.Var(2), kernel.Var(0)),
						),
					),
				),
			),
		)),
	)))

	// 8. Auto.CSL.sep_assoc_l : ∀ P Q R g m, Sep (Sep P Q) R g m -> Sep P (Sep Q R) g m
	sepAssocLTy := kernel.Pi("P", assnTy, kernel.Pi("Q", assnTy, kernel.Pi("R", assnTy,
		kernel.Pi("g", gTy, kernel.Pi("m", maskTy,
			kernel.Arrow(
				Apps(kernel.Const(csl.Sep), Apps(kernel.Const(csl.Sep), kernel.Var(4), kernel.Var(3)), kernel.Var(2), kernel.Var(1), kernel.Var(0)),
				Apps(kernel.Const(csl.Sep), kernel.Var(4), Apps(kernel.Const(csl.Sep), kernel.Var(3), kernel.Var(2)), kernel.Var(1), kernel.Var(0)),
			),
		)),
	)))
	sepAssocLVal := func() kernel.Term {
		// Outer binders: P=5, Q=4, R=3, g=2, m=1, h=0
		sepPQ := func(d int) kernel.Term { return Apps(kernel.Const(csl.Sep), kernel.Var(5+d), kernel.Var(4+d)) }
		target := func(d int) kernel.Term {
			return Apps(kernel.Const(csl.Sep), kernel.Var(5+d), Apps(kernel.Const(csl.Sep), kernel.Var(4+d), kernel.Var(3+d)), kernel.Var(2+d), kernel.Var(1+d))
		}

		// Innermost context (d = 8):
		// 0=hp12, 1=m2, 2=hm1, 3=m1, 4=hp, 5=m3, 6=hm12, 7=m12, 8=h, 9=m, 10=g, 11=R, 12=Q, 13=P
		buildInner := func() kernel.Term {
			P, Q, R, g, m := kernel.Var(13), kernel.Var(12), kernel.Var(11), kernel.Var(10), kernel.Var(9)
			m12, m3, m1, m2 := kernel.Var(7), kernel.Var(5), kernel.Var(3), kernel.Var(1)
			hp, hp12 := kernel.Var(4), kernel.Var(0)

			// Unpack hp : cslSepBody (Sep P Q) R g m m12 m3
			disj123 := Apps(kernel.Const(csl.Disjoint), m12, m3)
			uEq123 := kernel.Pi("a", natTy, MkEq(LevelOne, boolTy, kernel.App(Shift(m, 1, 0), kernel.Var(0)), Apps(kernel.Const(csl.Union), Shift(m12, 1, 0), Shift(m3, 1, 0), kernel.Var(0))))
			pqR := MkAnd(Apps(Apps(kernel.Const(csl.Sep), P, Q), g, m12), Apps(R, g, m3))
			hDisj123 := MkAndLeft(disj123, MkAnd(uEq123, pqR), hp)
			hRest123 := MkAndRight(disj123, MkAnd(uEq123, pqR), hp)
			hUEq123 := MkAndLeft(uEq123, pqR, hRest123)
			hPQR := MkAndRight(uEq123, pqR, hRest123)
			hR := MkAndRight(Apps(Apps(kernel.Const(csl.Sep), P, Q), g, m12), Apps(R, g, m3), hPQR)

			// Unpack hp12 : cslSepBody P Q g m12 m1 m2
			disj12 := Apps(kernel.Const(csl.Disjoint), m1, m2)
			uEq12 := kernel.Pi("a", natTy, MkEq(LevelOne, boolTy, kernel.App(Shift(m12, 1, 0), kernel.Var(0)), Apps(kernel.Const(csl.Union), Shift(m1, 1, 0), Shift(m2, 1, 0), kernel.Var(0))))
			pq := MkAnd(Apps(P, g, m1), Apps(Q, g, m2))
			hDisj12 := MkAndLeft(disj12, MkAnd(uEq12, pq), hp12)
			hRest12 := MkAndRight(disj12, MkAnd(uEq12, pq), hp12)
			hUEq12 := MkAndLeft(uEq12, pq, hRest12)
			hPQ := MkAndRight(uEq12, pq, hRest12)
			hP := MkAndLeft(Apps(P, g, m1), Apps(Q, g, m2), hPQ)
			hQ := MkAndRight(Apps(P, g, m1), Apps(Q, g, m2), hPQ)

			m23 := Apps(kernel.Const(csl.Union), m2, m3)

			// Proof of Disjoint m1 m23:
			// fun a hab => case (m2 a) of
			//   false => hDisj123 a (And.intro (m12 a = true) (m3 a = true))
			//   true  => hDisj12 a (And.intro (m1 a = true) (m2 a = true))
			disj1_23 := kernel.Lam("a", natTy,
				kernel.Lam("hab",
					MkAnd(
						MkEq(LevelOne, boolTy, kernel.App(Shift(m1, 1, 0), kernel.Var(0)), bTrue),
						MkEq(LevelOne, boolTy, Apps(kernel.Const(csl.Union), Shift(m2, 1, 0), Shift(m3, 1, 0), kernel.Var(0)), bTrue),
					),
					func() kernel.Term {
						// +2: a=1, hab=0
						a := kernel.Var(1)
						m1s, m2s, m3s, m12s := Shift(m1, 2, 0), Shift(m2, 2, 0), Shift(m3, 2, 0), Shift(m12, 2, 0)
						m1a := kernel.App(m1s, a)
						m2a := kernel.App(m2s, a)
						m3a := kernel.App(m3s, a)
						m12a := kernel.App(m12s, a)
						hM1T := MkAndLeft(MkEq(LevelOne, boolTy, m1a, bTrue), MkEq(LevelOne, boolTy, Apps(kernel.Const(csl.Union), m2s, m3s, a), bTrue), kernel.Var(0))
						hOrT := MkAndRight(MkEq(LevelOne, boolTy, m1a, bTrue), MkEq(LevelOne, boolTy, Apps(kernel.Const(csl.Union), m2s, m3s, a), bTrue), kernel.Var(0))

						// Case split on m2a using a motive carrying (Eq Bool m2a b -> False)
						motive := kernel.Lam("b", boolTy,
							kernel.Arrow(MkEq(LevelOne, boolTy, Shift(m2a, 1, 0), kernel.Var(0)), MkFalse()),
						)
						// b = false (+1: hm2f=0):
						// or (m2 a) (m3 a) = true -> or false (m3 a) = m3 a = true
						// m12 a = or (m1 a) (m2 a) = or true (m2 a) = true
						falseCase := kernel.Lam("hm2f", MkEq(LevelOne, boolTy, m2a, bFalse), func() kernel.Term {
							a1 := kernel.Var(2)
							m1a1, m2a1, m3a1, m12a1 := Shift(m1a, 1, 0), Shift(m2a, 1, 0), Shift(m3a, 1, 0), Shift(m12a, 1, 0)
							// or m2a1 m3a1 = or false m3a1 (= m3a1)
							hOrEqM3 := MkCongrArg(LevelOne, LevelOne, boolTy, boolTy,
								kernel.Lam("x", boolTy, Apps(bOr, kernel.Var(0), Shift(m3a1, 1, 0))),
								m2a1, bFalse, kernel.Var(0),
							)
							hM3T := MkEqTrans(LevelOne, boolTy, m3a1, Apps(bOr, m2a1, m3a1), bTrue,
								MkEqSymm(LevelOne, boolTy, Apps(bOr, m2a1, m3a1), m3a1, hOrEqM3),
								Shift(hOrT, 1, 0),
							)
							// m12a1 = or m1a1 m2a1 = or true m2a1 = true
							h12EqOr := kernel.App(Shift(hUEq12, 3, 0), a1)
							hOr12EqT := MkCongrArg(LevelOne, LevelOne, boolTy, boolTy,
								kernel.Lam("x", boolTy, Apps(bOr, kernel.Var(0), Shift(m2a1, 1, 0))),
								m1a1, bTrue, Shift(hM1T, 1, 0),
							)
							hM12T := MkEqTrans(LevelOne, boolTy, m12a1, Apps(bOr, m1a1, m2a1), bTrue, h12EqOr, hOr12EqT)
							return Apps(Shift(hDisj123, 3, 0), a1,
								MkAndIntro(MkEq(LevelOne, boolTy, m12a1, bTrue), MkEq(LevelOne, boolTy, m3a1, bTrue), hM12T, hM3T),
							)
						}())
						// b = true (+1: hm2t=0): directly contradicts hDisj12!
						trueCase := kernel.Lam("hm2t", MkEq(LevelOne, boolTy, m2a, bTrue),
							Apps(Shift(hDisj12, 3, 0), kernel.Var(2),
								MkAndIntro(
									MkEq(LevelOne, boolTy, Shift(m1a, 1, 0), bTrue),
									MkEq(LevelOne, boolTy, Shift(m2a, 1, 0), bTrue),
									Shift(hM1T, 1, 0),
									kernel.Var(0),
								),
							),
						)
						return kernel.App(
							Apps(kernel.Const(opsem.BoolRec, LevelZero), motive, falseCase, trueCase, m2a),
							MkEqRefl(LevelOne, boolTy, m2a),
						)
					}(),
				),
			)

			// Proof of ∀ a, m a = Union m1 m23 a:
			// m a = or (m12 a) (m3 a) = or (or (m1 a) (m2 a)) (m3 a) = or (m1 a) (or (m2 a) (m3 a))
			uEq1_23 := kernel.Lam("a", natTy, func() kernel.Term {
				a := kernel.Var(0)
				m1s, m2s, m3s, m12s, ms := Shift(m1, 1, 0), Shift(m2, 1, 0), Shift(m3, 1, 0), Shift(m12, 1, 0), Shift(m, 1, 0)
				ma, m1a, m2a, m3a, m12a := kernel.App(ms, a), kernel.App(m1s, a), kernel.App(m2s, a), kernel.App(m3s, a), kernel.App(m12s, a)
				step1 := kernel.App(Shift(hUEq123, 1, 0), a) // m a = or (m12 a) (m3 a)
				step2 := MkCongrArg(LevelOne, LevelOne, boolTy, boolTy,
					kernel.Lam("x", boolTy, Apps(bOr, kernel.Var(0), Shift(m3a, 1, 0))),
					m12a, Apps(bOr, m1a, m2a), kernel.App(Shift(hUEq12, 1, 0), a),
				)
				step3 := Apps(kernel.Const(AutoCSLBoolOrAssocName), m1a, m2a, m3a)
				return MkEqTrans(LevelOne, boolTy, ma, Apps(bOr, Apps(bOr, m1a, m2a), m3a), Apps(bOr, m1a, Apps(bOr, m2a, m3a)),
					MkEqTrans(LevelOne, boolTy, ma, Apps(bOr, m12a, m3a), Apps(bOr, Apps(bOr, m1a, m2a), m3a), step1, step2),
					step3,
				)
			}())

			// Proof of Disjoint m2 m3:
			disj23 := kernel.Lam("a", natTy,
				kernel.Lam("hab",
					MkAnd(
						MkEq(LevelOne, boolTy, kernel.App(Shift(m2, 1, 0), kernel.Var(0)), bTrue),
						MkEq(LevelOne, boolTy, kernel.App(Shift(m3, 1, 0), kernel.Var(0)), bTrue),
					),
					func() kernel.Term {
						a := kernel.Var(1)
						m1s, m2s, m3s, m12s := Shift(m1, 2, 0), Shift(m2, 2, 0), Shift(m3, 2, 0), Shift(m12, 2, 0)
						m1a, m2a, m3a, m12a := kernel.App(m1s, a), kernel.App(m2s, a), kernel.App(m3s, a), kernel.App(m12s, a)
						hM2T := MkAndLeft(MkEq(LevelOne, boolTy, m2a, bTrue), MkEq(LevelOne, boolTy, m3a, bTrue), kernel.Var(0))
						hM3T := MkAndRight(MkEq(LevelOne, boolTy, m2a, bTrue), MkEq(LevelOne, boolTy, m3a, bTrue), kernel.Var(0))
						// m12 a = or (m1 a) (m2 a) = or (m1 a) true = true
						h12EqOr := kernel.App(Shift(hUEq12, 2, 0), a)
						hOrEqOrT := MkCongrArg(LevelOne, LevelOne, boolTy, boolTy,
							kernel.Lam("x", boolTy, Apps(bOr, Shift(m1a, 1, 0), kernel.Var(0))),
							m2a, bTrue, hM2T,
						)
						hOrTEqT := Apps(kernel.Const(AutoCSLBoolOrTrueRName), m1a)
						hM12T := MkEqTrans(LevelOne, boolTy, m12a, Apps(bOr, m1a, bTrue), bTrue,
							MkEqTrans(LevelOne, boolTy, m12a, Apps(bOr, m1a, m2a), Apps(bOr, m1a, bTrue), h12EqOr, hOrEqOrT),
							hOrTEqT,
						)
						return Apps(Shift(hDisj123, 2, 0), a,
							MkAndIntro(MkEq(LevelOne, boolTy, m12a, bTrue), MkEq(LevelOne, boolTy, m3a, bTrue), hM12T, hM3T),
						)
					}(),
				),
			)

			// Proof of Sep Q R g m23:
			uEq23 := kernel.Lam("a", natTy, MkEqRefl(LevelOne, boolTy, Apps(kernel.Const(csl.Union), Shift(m2, 1, 0), Shift(m3, 1, 0), kernel.Var(0))))
			sepQRBody := MkAndIntro(
				Apps(kernel.Const(csl.Disjoint), m2, m3),
				MkAnd(
					kernel.Pi("a", natTy, MkEq(LevelOne, boolTy, kernel.App(Shift(m23, 1, 0), kernel.Var(0)), Apps(kernel.Const(csl.Union), Shift(m2, 1, 0), Shift(m3, 1, 0), kernel.Var(0)))),
					MkAnd(Apps(Q, g, m2), Apps(R, g, m3)),
				),
				disj23,
				MkAndIntro(
					kernel.Pi("a", natTy, MkEq(LevelOne, boolTy, kernel.App(Shift(m23, 1, 0), kernel.Var(0)), Apps(kernel.Const(csl.Union), Shift(m2, 1, 0), Shift(m3, 1, 0), kernel.Var(0)))),
					MkAnd(Apps(Q, g, m2), Apps(R, g, m3)),
					uEq23,
					MkAndIntro(Apps(Q, g, m2), Apps(R, g, m3), hQ, hR),
				),
			)
			qrM2Pred := kernel.Lam("m3'", maskTy, cslSepBody(Shift(Q, 1, 0), Shift(R, 1, 0), Shift(g, 1, 0), Shift(m23, 1, 0), Shift(m2, 1, 0), kernel.Var(0)))
			qrM1Pred := kernel.Lam("m2'", maskTy, cslExists(maskTy,
				kernel.Lam("m3'", maskTy, cslSepBody(Shift(Q, 2, 0), Shift(R, 2, 0), Shift(g, 2, 0), Shift(m23, 2, 0), kernel.Var(1), kernel.Var(0))),
			))
			hSepQR := cslExistsIntro(maskTy, qrM1Pred, m2, cslExistsIntro(maskTy, qrM2Pred, m3, sepQRBody))

			// Assemble Sep P (Sep Q R) g m with witnesses m1, m23
			sepQR := Apps(kernel.Const(csl.Sep), Q, R)
			outerBody := MkAndIntro(
				Apps(kernel.Const(csl.Disjoint), m1, m23),
				MkAnd(
					kernel.Pi("a", natTy, MkEq(LevelOne, boolTy, kernel.App(Shift(m, 1, 0), kernel.Var(0)), Apps(kernel.Const(csl.Union), Shift(m1, 1, 0), Shift(m23, 1, 0), kernel.Var(0)))),
					MkAnd(Apps(P, g, m1), Apps(sepQR, g, m23)),
				),
				disj1_23,
				MkAndIntro(
					kernel.Pi("a", natTy, MkEq(LevelOne, boolTy, kernel.App(Shift(m, 1, 0), kernel.Var(0)), Apps(kernel.Const(csl.Union), Shift(m1, 1, 0), Shift(m23, 1, 0), kernel.Var(0)))),
					MkAnd(Apps(P, g, m1), Apps(sepQR, g, m23)),
					uEq1_23,
					MkAndIntro(Apps(P, g, m1), Apps(sepQR, g, m23), hP, hSepQR),
				),
			)
			outM2Pred := kernel.Lam("m23'", maskTy, cslSepBody(Shift(P, 1, 0), Shift(sepQR, 1, 0), Shift(g, 1, 0), Shift(m, 1, 0), Shift(m1, 1, 0), kernel.Var(0)))
			outM1Pred := kernel.Lam("m1'", maskTy, cslExists(maskTy,
				kernel.Lam("m23'", maskTy, cslSepBody(Shift(P, 2, 0), Shift(sepQR, 2, 0), Shift(g, 2, 0), Shift(m, 2, 0), kernel.Var(1), kernel.Var(0))),
			))
			return cslExistsIntro(maskTy, outM1Pred, m1, cslExistsIntro(maskTy, outM2Pred, m23, outerBody))
		}

		// Wrap 4 Exists.rec eliminations: m12, m3, m1, m2.
		// At d=4 (0=hp, 1=m3, 2=hm12, 3=m12, 4=h, 5=m, 6=g, 7=R, 8=Q, 9=P):
		m2Elim := kernel.Lam("m2", maskTy,
			kernel.Lam("hp12", cslSepBody(kernel.Var(12), kernel.Var(11), kernel.Var(9), kernel.Var(6), kernel.Var(2), kernel.Var(0)),
				buildInner(),
			),
		)
		m1Elim := kernel.Lam("m1", maskTy,
			kernel.Lam("hm1", cslExists(maskTy, kernel.Lam("m2", maskTy, cslSepBody(kernel.Var(11), kernel.Var(10), kernel.Var(8), kernel.Var(5), kernel.Var(1), kernel.Var(0)))),
				cslExistsRec(maskTy,
					kernel.Lam("m2", maskTy, cslSepBody(kernel.Var(12), kernel.Var(11), kernel.Var(9), kernel.Var(6), kernel.Var(2), kernel.Var(0))),
					target(6),
					m2Elim,
					kernel.Var(0),
				),
			),
		)
		// Extract hSepPQ from hp at d=4:
		m3Elim := kernel.Lam("m3", maskTy,
			kernel.Lam("hp", cslSepBody(sepPQ(3), kernel.Var(6), kernel.Var(5), kernel.Var(4), kernel.Var(2), kernel.Var(0)),
				func() kernel.Term {
					// d=4: 0=hp, 1=m3, 2=hm12, 3=m12, 4=h, 5=m, 6=g, 7=R, 8=Q, 9=P
					P, Q, R, g, m, m12, m3 := kernel.Var(9), kernel.Var(8), kernel.Var(7), kernel.Var(6), kernel.Var(5), kernel.Var(3), kernel.Var(1)
					disj123 := Apps(kernel.Const(csl.Disjoint), m12, m3)
					uEq123 := kernel.Pi("a", natTy, MkEq(LevelOne, boolTy, kernel.App(Shift(m, 1, 0), kernel.Var(0)), Apps(kernel.Const(csl.Union), Shift(m12, 1, 0), Shift(m3, 1, 0), kernel.Var(0))))
					pqR := MkAnd(Apps(Apps(kernel.Const(csl.Sep), P, Q), g, m12), Apps(R, g, m3))
					hRest := MkAndRight(disj123, MkAnd(uEq123, pqR), kernel.Var(0))
					hPQR := MkAndRight(uEq123, pqR, hRest)
					hSepPQ := MkAndLeft(Apps(Apps(kernel.Const(csl.Sep), P, Q), g, m12), Apps(R, g, m3), hPQR)
					m1Pred := kernel.Lam("m1", maskTy, cslExists(maskTy,
						kernel.Lam("m2", maskTy, cslSepBody(Shift(P, 2, 0), Shift(Q, 2, 0), Shift(g, 2, 0), Shift(m12, 2, 0), kernel.Var(1), kernel.Var(0))),
					))
					return cslExistsRec(maskTy, m1Pred, target(4), m1Elim, hSepPQ)
				}(),
			),
		)
		m12Elim := kernel.Lam("m12", maskTy,
			kernel.Lam("hm12", cslExists(maskTy, kernel.Lam("m3", maskTy, cslSepBody(sepPQ(2), kernel.Var(5), kernel.Var(4), kernel.Var(3), kernel.Var(1), kernel.Var(0)))),
				cslExistsRec(maskTy,
					kernel.Lam("m3", maskTy, cslSepBody(sepPQ(3), kernel.Var(6), kernel.Var(5), kernel.Var(4), kernel.Var(2), kernel.Var(0))),
					target(2),
					m3Elim,
					kernel.Var(0),
				),
			),
		)
		m12Pred := kernel.Lam("m12", maskTy, cslExists(maskTy,
			kernel.Lam("m3", maskTy, cslSepBody(sepPQ(2), kernel.Var(5), kernel.Var(4), kernel.Var(3), kernel.Var(1), kernel.Var(0))),
		))
		return kernel.Lam("P", assnTy, kernel.Lam("Q", assnTy, kernel.Lam("R", assnTy,
			kernel.Lam("g", gTy, kernel.Lam("m", maskTy,
				kernel.Lam("h", Apps(kernel.Const(csl.Sep), Apps(kernel.Const(csl.Sep), kernel.Var(4), kernel.Var(3)), kernel.Var(2), kernel.Var(1), kernel.Var(0)),
					cslExistsRec(maskTy, m12Pred, target(0), m12Elim, kernel.Var(0)),
				),
			)),
		)))
	}()

	// 9. Auto.CSL.sep_assoc_r : ∀ P Q R g m, Sep P (Sep Q R) g m -> Sep (Sep P Q) R g m
	// Derived cleanly from sep_comm + sep_mono_l + sep_assoc_l!
	// P * (Q * R) -> (Q * R) * P -> (R * Q) * P -> R * (Q * P) -> (Q * P) * R -> (P * Q) * R
	sepAssocRTy := kernel.Pi("P", assnTy, kernel.Pi("Q", assnTy, kernel.Pi("R", assnTy,
		kernel.Pi("g", gTy, kernel.Pi("m", maskTy,
			kernel.Arrow(
				Apps(kernel.Const(csl.Sep), kernel.Var(4), Apps(kernel.Const(csl.Sep), kernel.Var(3), kernel.Var(2)), kernel.Var(1), kernel.Var(0)),
				Apps(kernel.Const(csl.Sep), Apps(kernel.Const(csl.Sep), kernel.Var(4), kernel.Var(3)), kernel.Var(2), kernel.Var(1), kernel.Var(0)),
			),
		)),
	)))
	sepAssocRVal := func() kernel.Term {
		// 0=h, 1=m, 2=g, 3=R, 4=Q, 5=P
		P, Q, R, g, m, h := kernel.Var(5), kernel.Var(4), kernel.Var(3), kernel.Var(2), kernel.Var(1), kernel.Var(0)
		sepQR := Apps(kernel.Const(csl.Sep), Q, R)
		sepRQ := Apps(kernel.Const(csl.Sep), R, Q)
		sepQP := Apps(kernel.Const(csl.Sep), Q, P)
		sepPQ := Apps(kernel.Const(csl.Sep), P, Q)
		s1 := Apps(kernel.Const(AutoCSLSepCommName), P, sepQR, g, m, h)
		s2 := Apps(kernel.Const(AutoCSLSepMonoLName), sepQR, sepRQ, P, g, m,
			kernel.Lam("m1", maskTy, Apps(kernel.Const(AutoCSLSepCommName), Shift(Q, 1, 0), Shift(R, 1, 0), Shift(g, 1, 0), kernel.Var(0))),
			s1,
		)
		s3 := Apps(kernel.Const(AutoCSLSepAssocLName), R, Q, P, g, m, s2)
		s4 := Apps(kernel.Const(AutoCSLSepCommName), R, sepQP, g, m, s3)
		s5 := Apps(kernel.Const(AutoCSLSepMonoLName), sepQP, sepPQ, R, g, m,
			kernel.Lam("m1", maskTy, Apps(kernel.Const(AutoCSLSepCommName), Shift(Q, 1, 0), Shift(P, 1, 0), Shift(g, 1, 0), kernel.Var(0))),
			s4,
		)
		return kernel.Lam("P", assnTy, kernel.Lam("Q", assnTy, kernel.Lam("R", assnTy,
			kernel.Lam("g", gTy, kernel.Lam("m", maskTy,
				kernel.Lam("h", Apps(kernel.Const(csl.Sep), kernel.Var(4), Apps(kernel.Const(csl.Sep), kernel.Var(3), kernel.Var(2)), kernel.Var(1), kernel.Var(0)),
					s5,
				),
			)),
		)))
	}()

	// 10. Auto.CSL.sep_emp_l : ∀ P g m, Sep Emp P g m -> P g m
	sepEmpLTy := kernel.Pi("P", assnTy, kernel.Pi("g", gTy, kernel.Pi("m", maskTy,
		kernel.Arrow(
			Apps(kernel.Const(csl.Sep), kernel.Const(csl.Emp), kernel.Var(2), kernel.Var(1), kernel.Var(0)),
			Apps(kernel.Var(2), kernel.Var(1), kernel.Var(0)),
		),
	)))
	sepEmpLVal := func() kernel.Term {
		// Outer: P=3, g=2, m=1, h=0
		target := func(d int) kernel.Term { return Apps(kernel.Var(3+d), kernel.Var(2+d), kernel.Var(1+d)) }
		// Inner (d=4): 0=hp, 1=m2, 2=hm1, 3=m1, 4=h, 5=m, 6=g, 7=P
		P, g, m, m1, m2 := kernel.Var(7), kernel.Var(6), kernel.Var(5), kernel.Var(3), kernel.Var(1)
		disj := Apps(kernel.Const(csl.Disjoint), m1, m2)
		uEq := kernel.Pi("a", natTy, MkEq(LevelOne, boolTy, kernel.App(Shift(m, 1, 0), kernel.Var(0)), Apps(kernel.Const(csl.Union), Shift(m1, 1, 0), Shift(m2, 1, 0), kernel.Var(0))))
		empP := MkAnd(Apps(kernel.Const(csl.Emp), g, m1), Apps(P, g, m2))
		hRest := MkAndRight(disj, MkAnd(uEq, empP), kernel.Var(0))
		hUEq := MkAndLeft(uEq, empP, hRest)
		hEmpP := MkAndRight(uEq, empP, hRest)
		hEmp := MkAndLeft(Apps(kernel.Const(csl.Emp), g, m1), Apps(P, g, m2), hEmpP)
		hP := MkAndRight(Apps(kernel.Const(csl.Emp), g, m1), Apps(P, g, m2), hEmpP)

		// Show ∀ a, m2 a = m a
		hPointwise := kernel.Lam("a", natTy, func() kernel.Term {
			a := kernel.Var(0)
			ms, m1s, m2s := Shift(m, 1, 0), Shift(m1, 1, 0), Shift(m2, 1, 0)
			ma, m1a, m2a := kernel.App(ms, a), kernel.App(m1s, a), kernel.App(m2s, a)
			// m a = or (m1 a) (m2 a) = or false (m2 a) = m2 a
			h1 := kernel.App(Shift(hUEq, 1, 0), a)
			h2 := MkCongrArg(LevelOne, LevelOne, boolTy, boolTy,
				kernel.Lam("x", boolTy, Apps(bOr, kernel.Var(0), Shift(m2a, 1, 0))),
				m1a, bFalse, kernel.App(Shift(hEmp, 1, 0), a),
			)
			hMToM2 := MkEqTrans(LevelOne, boolTy, ma, Apps(bOr, m1a, m2a), m2a, h1, h2)
			return MkEqSymm(LevelOne, boolTy, ma, m2a, hMToM2)
		}())
		hM2EqM := Apps(kernel.Const(AutoCSLMaskFunextName), m2, m, hPointwise)
		inner := MkEqSubst(LevelOne, LevelZero, maskTy, kernel.App(P, g), m2, m, hM2EqM, hP)

		m2Elim := kernel.Lam("m2", maskTy,
			kernel.Lam("hp", cslSepBody(kernel.Const(csl.Emp), kernel.Var(6), kernel.Var(5), kernel.Var(4), kernel.Var(2), kernel.Var(0)),
				inner,
			),
		)
		m1Elim := kernel.Lam("m1", maskTy,
			kernel.Lam("hm1", cslExists(maskTy, kernel.Lam("m2", maskTy, cslSepBody(kernel.Const(csl.Emp), kernel.Var(5), kernel.Var(4), kernel.Var(3), kernel.Var(1), kernel.Var(0)))),
				cslExistsRec(maskTy,
					kernel.Lam("m2", maskTy, cslSepBody(kernel.Const(csl.Emp), kernel.Var(6), kernel.Var(5), kernel.Var(4), kernel.Var(2), kernel.Var(0))),
					target(2),
					m2Elim,
					kernel.Var(0),
				),
			),
		)
		m1Pred := kernel.Lam("m1", maskTy, cslExists(maskTy,
			kernel.Lam("m2", maskTy, cslSepBody(kernel.Const(csl.Emp), kernel.Var(5), kernel.Var(4), kernel.Var(3), kernel.Var(1), kernel.Var(0))),
		))
		return kernel.Lam("P", assnTy, kernel.Lam("g", gTy, kernel.Lam("m", maskTy,
			kernel.Lam("h", Apps(kernel.Const(csl.Sep), kernel.Const(csl.Emp), kernel.Var(2), kernel.Var(1), kernel.Var(0)),
				cslExistsRec(maskTy, m1Pred, target(0), m1Elim, kernel.Var(0)),
			),
		)))
	}()

	// 11. Auto.CSL.sep_emp_l_intro : ∀ P g m, P g m -> Sep Emp P g m
	sepEmpLIntroTy := kernel.Pi("P", assnTy, kernel.Pi("g", gTy, kernel.Pi("m", maskTy,
		kernel.Arrow(
			Apps(kernel.Var(2), kernel.Var(1), kernel.Var(0)),
			Apps(kernel.Const(csl.Sep), kernel.Const(csl.Emp), kernel.Var(2), kernel.Var(1), kernel.Var(0)),
		),
	)))
	sepEmpLIntroVal := func() kernel.Term {
		// 0=h, 1=m, 2=g, 3=P
		P, g, m, h := kernel.Var(3), kernel.Var(2), kernel.Var(1), kernel.Var(0)
		em := kernel.Const(csl.EmptyMask)
		disj := kernel.Lam("a", natTy,
			kernel.Lam("hab",
				MkAnd(
					MkEq(LevelOne, boolTy, kernel.App(em, kernel.Var(0)), bTrue),
					MkEq(LevelOne, boolTy, kernel.App(Shift(m, 1, 0), kernel.Var(0)), bTrue),
				),
				kernel.App(kernel.Const(AutoCSLBoolFalseNeTrue),
					MkAndLeft(
						MkEq(LevelOne, boolTy, kernel.App(em, kernel.Var(1)), bTrue),
						MkEq(LevelOne, boolTy, kernel.App(Shift(m, 2, 0), kernel.Var(1)), bTrue),
						kernel.Var(0),
					),
				),
			),
		)
		uEq := kernel.Lam("a", natTy, MkEqRefl(LevelOne, boolTy, kernel.App(Shift(m, 1, 0), kernel.Var(0))))
		hEmp := kernel.Lam("a", natTy, MkEqRefl(LevelOne, boolTy, bFalse))
		uEqTy := kernel.Pi("a", natTy, MkEq(LevelOne, boolTy, kernel.App(Shift(m, 1, 0), kernel.Var(0)), Apps(kernel.Const(csl.Union), em, Shift(m, 1, 0), kernel.Var(0))))
		empPTy := MkAnd(Apps(kernel.Const(csl.Emp), g, em), Apps(P, g, m))
		body := MkAndIntro(Apps(kernel.Const(csl.Disjoint), em, m), MkAnd(uEqTy, empPTy), disj,
			MkAndIntro(uEqTy, empPTy, uEq, MkAndIntro(Apps(kernel.Const(csl.Emp), g, em), Apps(P, g, m), hEmp, h)),
		)
		m2Pred := kernel.Lam("m2", maskTy, cslSepBody(kernel.Const(csl.Emp), Shift(P, 1, 0), Shift(g, 1, 0), Shift(m, 1, 0), em, kernel.Var(0)))
		m1Pred := kernel.Lam("m1", maskTy, cslExists(maskTy,
			kernel.Lam("m2", maskTy, cslSepBody(kernel.Const(csl.Emp), Shift(P, 2, 0), Shift(g, 2, 0), Shift(m, 2, 0), kernel.Var(1), kernel.Var(0))),
		))
		return kernel.Lam("P", assnTy, kernel.Lam("g", gTy, kernel.Lam("m", maskTy,
			kernel.Lam("h", Apps(kernel.Var(2), kernel.Var(1), kernel.Var(0)),
				cslExistsIntro(maskTy, m1Pred, em, cslExistsIntro(maskTy, m2Pred, m, body)),
			),
		)))
	}()

	// 12. Auto.CSL.sep_emp_r : ∀ P g m, Sep P Emp g m -> P g m
	sepEmpRTy := kernel.Pi("P", assnTy, kernel.Pi("g", gTy, kernel.Pi("m", maskTy,
		kernel.Arrow(
			Apps(kernel.Const(csl.Sep), kernel.Var(2), kernel.Const(csl.Emp), kernel.Var(1), kernel.Var(0)),
			Apps(kernel.Var(2), kernel.Var(1), kernel.Var(0)),
		),
	)))
	sepEmpRVal := kernel.Lam("P", assnTy, kernel.Lam("g", gTy, kernel.Lam("m", maskTy,
		kernel.Lam("h", Apps(kernel.Const(csl.Sep), kernel.Var(2), kernel.Const(csl.Emp), kernel.Var(1), kernel.Var(0)),
			Apps(kernel.Const(AutoCSLSepEmpLName), kernel.Var(3), kernel.Var(2), kernel.Var(1),
				Apps(kernel.Const(AutoCSLSepCommName), kernel.Var(3), kernel.Const(csl.Emp), kernel.Var(2), kernel.Var(1), kernel.Var(0)),
			),
		),
	)))

	// 13. Auto.CSL.sep_emp_r_intro : ∀ P g m, P g m -> Sep P Emp g m
	sepEmpRIntroTy := kernel.Pi("P", assnTy, kernel.Pi("g", gTy, kernel.Pi("m", maskTy,
		kernel.Arrow(
			Apps(kernel.Var(2), kernel.Var(1), kernel.Var(0)),
			Apps(kernel.Const(csl.Sep), kernel.Var(2), kernel.Const(csl.Emp), kernel.Var(1), kernel.Var(0)),
		),
	)))
	sepEmpRIntroVal := kernel.Lam("P", assnTy, kernel.Lam("g", gTy, kernel.Lam("m", maskTy,
		kernel.Lam("h", Apps(kernel.Var(2), kernel.Var(1), kernel.Var(0)),
			Apps(kernel.Const(AutoCSLSepCommName), kernel.Const(csl.Emp), kernel.Var(3), kernel.Var(2), kernel.Var(1),
				Apps(kernel.Const(AutoCSLSepEmpLIntroName), kernel.Var(3), kernel.Var(2), kernel.Var(1), kernel.Var(0)),
			),
		),
	)))

	return []cslLemmaSpec{
		{AutoCSLBoolFalseNeTrue, falseNeTrueTy, falseNeTrueVal},
		{AutoCSLBoolOrAssocName, boolOrAssocTy, boolOrAssocVal},
		{AutoCSLBoolOrTrueRName, boolOrTrueRTy, boolOrTrueRVal},
		{AutoCSLMaskFunextName, maskFunextTy, maskFunextVal},
		{AutoCSLSepCommName, sepCommTy, sepCommVal},
		{AutoCSLSepMonoLName, sepMonoLTy, sepMonoLVal},
		{AutoCSLSepMonoRName, sepMonoRTy, sepMonoRVal},
		{AutoCSLSepAssocLName, sepAssocLTy, sepAssocLVal},
		{AutoCSLSepAssocRName, sepAssocRTy, sepAssocRVal},
		{AutoCSLSepEmpLName, sepEmpLTy, sepEmpLVal},
		{AutoCSLSepEmpLIntroName, sepEmpLIntroTy, sepEmpLIntroVal},
		{AutoCSLSepEmpRName, sepEmpRTy, sepEmpRVal},
		{AutoCSLSepEmpRIntroName, sepEmpRIntroTy, sepEmpRIntroVal},
	}
}

// EnsureCSLFrameLemmasInEnv registers all zero-axiom Auto.CSL.* helper
// definitions into env if not already present.
func EnsureCSLFrameLemmasInEnv(env *kernel.Env) error {
	if env == nil {
		return fmt.Errorf("auto/csl: nil kernel environment")
	}
	for _, lem := range buildCSLFrameLemmas() {
		if env.HasDecl(lem.name) {
			continue
		}
		if err := env.AddDef(lem.name, lem.ty, lem.val, nil); err != nil {
			return fmt.Errorf("auto/csl: register %s: %w", lem.name, err)
		}
	}
	return nil
}

// EnsureCSLFrameLemmas adds all zero-axiom Auto.CSL.* helper definitions to cb.
func EnsureCSLFrameLemmas(cb *CertBuilder) {
	for _, lem := range buildCSLFrameLemmas() {
		cb.AddDef(lem.name, lem.ty, lem.val, nil)
	}
}

// cslEntailsFn builds a proof of (∀ m, src g m -> dst g m) given a builder for
// the body under (m=1, h=0) where g is at the caller's depth.
func proveCSLConcatToSep(xs, ys []kernel.Term, g, m, h kernel.Term) kernel.Term {
	// Proves: Sep (BuildSep xs) (BuildSep ys) g m -> BuildSep (xs ++ ys) g m
	if len(xs) == 0 {
		// Sep Emp (BuildSep ys) g m -> BuildSep ys g m
		return Apps(kernel.Const(AutoCSLSepEmpLName), BuildSep(ys), g, m, h)
	}
	if len(ys) == 0 {
		// Sep (BuildSep xs) Emp g m -> BuildSep xs g m
		return Apps(kernel.Const(AutoCSLSepEmpRName), BuildSep(xs), g, m, h)
	}
	if len(xs) == 1 {
		// BuildSep([x0] ++ ys) IS Sep x0 (BuildSep ys) definitionally!
		return h
	}
	// xs = x0 :: xsRest:
	// Sep (Sep x0 (BuildSep xsRest)) (BuildSep ys) g m
	//   --sep_assoc_l--> Sep x0 (Sep (BuildSep xsRest) (BuildSep ys)) g m
	//   --sep_mono_r---> Sep x0 (BuildSep (xsRest ++ ys)) g m
	x0 := xs[0]
	xsRest := xs[1:]
	hAssoc := Apps(kernel.Const(AutoCSLSepAssocLName), x0, BuildSep(xsRest), BuildSep(ys), g, m, h)
	subProof := kernel.Lam("m2", cslMaskTy(),
		kernel.Lam("h2", Apps(kernel.Const(csl.Sep), Shift(BuildSep(xsRest), 1, 0), Shift(BuildSep(ys), 1, 0), Shift(g, 1, 0), kernel.Var(0)),
			proveCSLConcatToSep(shiftSlice(xsRest, 2), shiftSlice(ys, 2), Shift(g, 2, 0), kernel.Var(1), kernel.Var(0)),
		),
	)
	return Apps(kernel.Const(AutoCSLSepMonoRName), x0,
		Apps(kernel.Const(csl.Sep), BuildSep(xsRest), BuildSep(ys)),
		BuildSep(append(append([]kernel.Term(nil), xsRest...), ys...)),
		g, m, subProof, hAssoc,
	)
}

func proveCSLSepToConcat(xs, ys []kernel.Term, g, m, h kernel.Term) kernel.Term {
	// Proves: BuildSep (xs ++ ys) g m -> Sep (BuildSep xs) (BuildSep ys) g m
	if len(xs) == 0 {
		return Apps(kernel.Const(AutoCSLSepEmpLIntroName), BuildSep(ys), g, m, h)
	}
	if len(ys) == 0 {
		return Apps(kernel.Const(AutoCSLSepEmpRIntroName), BuildSep(xs), g, m, h)
	}
	if len(xs) == 1 {
		return h
	}
	x0 := xs[0]
	xsRest := xs[1:]
	subProof := kernel.Lam("m2", cslMaskTy(),
		kernel.Lam("h2", Apps(Shift(BuildSep(append(append([]kernel.Term(nil), xsRest...), ys...)), 1, 0), Shift(g, 1, 0), kernel.Var(0)),
			proveCSLSepToConcat(shiftSlice(xsRest, 2), shiftSlice(ys, 2), Shift(g, 2, 0), kernel.Var(1), kernel.Var(0)),
		),
	)
	hMono := Apps(kernel.Const(AutoCSLSepMonoRName), x0,
		BuildSep(append(append([]kernel.Term(nil), xsRest...), ys...)),
		Apps(kernel.Const(csl.Sep), BuildSep(xsRest), BuildSep(ys)),
		g, m, subProof, h,
	)
	return Apps(kernel.Const(AutoCSLSepAssocRName), x0, BuildSep(xsRest), BuildSep(ys), g, m, hMono)
}

func shiftSlice(ts []kernel.Term, delta int) []kernel.Term {
	out := make([]kernel.Term, len(ts))
	for i, t := range ts {
		out[i] = Shift(t, delta, 0)
	}
	return out
}

// proveFlatten proves: a g m -> BuildSep(FlattenSep(a)) g m.
func proveFlatten(a, g, m, h kernel.Term) kernel.Term {
	if c, ok := a.(kernel.ConstTerm); ok && c.Name == csl.Emp {
		return h
	}
	head, args := AppSpine(a)
	if c, ok := head.(kernel.ConstTerm); ok && c.Name == csl.Sep && len(args) == 2 {
		l, r := args[0], args[1]
		fl, fr := FlattenSep(l), FlattenSep(r)
		// Step 1: flatten left child
		hL := Apps(kernel.Const(AutoCSLSepMonoLName), l, BuildSep(fl), r, g, m,
			kernel.Lam("m1", cslMaskTy(),
				kernel.Lam("h1", Apps(Shift(l, 1, 0), Shift(g, 1, 0), kernel.Var(0)),
					proveFlatten(Shift(l, 2, 0), Shift(g, 2, 0), kernel.Var(1), kernel.Var(0)),
				),
			),
			h,
		)
		// Step 2: flatten right child
		hLR := Apps(kernel.Const(AutoCSLSepMonoRName), BuildSep(fl), r, BuildSep(fr), g, m,
			kernel.Lam("m2", cslMaskTy(),
				kernel.Lam("h2", Apps(Shift(r, 1, 0), Shift(g, 1, 0), kernel.Var(0)),
					proveFlatten(Shift(r, 2, 0), Shift(g, 2, 0), kernel.Var(1), kernel.Var(0)),
				),
			),
			hL,
		)
		// Step 3: concat Sep (BuildSep fl) (BuildSep fr) -> BuildSep (fl ++ fr)
		return proveCSLConcatToSep(fl, fr, g, m, hLR)
	}
	return h
}

// proveUnflatten proves: BuildSep(FlattenSep(a)) g m -> a g m.
func proveUnflatten(a, g, m, h kernel.Term) kernel.Term {
	if c, ok := a.(kernel.ConstTerm); ok && c.Name == csl.Emp {
		return h
	}
	head, args := AppSpine(a)
	if c, ok := head.(kernel.ConstTerm); ok && c.Name == csl.Sep && len(args) == 2 {
		l, r := args[0], args[1]
		fl, fr := FlattenSep(l), FlattenSep(r)
		hSplit := proveCSLSepToConcat(fl, fr, g, m, h)
		hL := Apps(kernel.Const(AutoCSLSepMonoLName), BuildSep(fl), l, BuildSep(fr), g, m,
			kernel.Lam("m1", cslMaskTy(),
				kernel.Lam("h1", Apps(Shift(BuildSep(fl), 1, 0), Shift(g, 1, 0), kernel.Var(0)),
					proveUnflatten(Shift(l, 2, 0), Shift(g, 2, 0), kernel.Var(1), kernel.Var(0)),
				),
			),
			hSplit,
		)
		return Apps(kernel.Const(AutoCSLSepMonoRName), l, BuildSep(fr), r, g, m,
			kernel.Lam("m2", cslMaskTy(),
				kernel.Lam("h2", Apps(Shift(BuildSep(fr), 1, 0), Shift(g, 1, 0), kernel.Var(0)),
					proveUnflatten(Shift(r, 2, 0), Shift(g, 2, 0), kernel.Var(1), kernel.Var(0)),
				),
			),
			hL,
		)
	}
	return h
}

// provePullToFront proves: BuildSep(xs) g m -> BuildSep([xs[idx]] ++ xs[:idx] ++ xs[idx+1:]) g m.
func provePullToFront(xs []kernel.Term, idx int, g, m, h kernel.Term) kernel.Term {
	if idx == 0 {
		return h
	}
	if idx == 1 {
		if len(xs) == 2 {
			return Apps(kernel.Const(AutoCSLSepCommName), xs[0], xs[1], g, m, h)
		}
		// Sep x0 (Sep x1 rest) -> Sep (Sep x0 x1) rest -> Sep (Sep x1 x0) rest -> Sep x1 (Sep x0 rest)
		x0, x1, rest := xs[0], xs[1], BuildSep(xs[2:])
		h1 := Apps(kernel.Const(AutoCSLSepAssocRName), x0, x1, rest, g, m, h)
		h2 := Apps(kernel.Const(AutoCSLSepMonoLName),
			Apps(kernel.Const(csl.Sep), x0, x1),
			Apps(kernel.Const(csl.Sep), x1, x0),
			rest, g, m,
			kernel.Lam("m1", cslMaskTy(), Apps(kernel.Const(AutoCSLSepCommName), Shift(x0, 1, 0), Shift(x1, 1, 0), Shift(g, 1, 0), kernel.Var(0))),
			h1,
		)
		return Apps(kernel.Const(AutoCSLSepAssocLName), x1, x0, rest, g, m, h2)
	}
	// First pull xs[idx] to front of xs[1:] inside the right child, then swap positions 0 and 1.
	tail := xs[1:]
	pulledTail := make([]kernel.Term, 0, len(tail))
	pulledTail = append(pulledTail, xs[idx])
	pulledTail = append(pulledTail, xs[1:idx]...)
	pulledTail = append(pulledTail, xs[idx+1:]...)

	hPullTail := Apps(kernel.Const(AutoCSLSepMonoRName), xs[0], BuildSep(tail), BuildSep(pulledTail), g, m,
		kernel.Lam("m2", cslMaskTy(),
			kernel.Lam("h2", Apps(Shift(BuildSep(tail), 1, 0), Shift(g, 1, 0), kernel.Var(0)),
				provePullToFront(shiftSlice(tail, 2), idx-1, Shift(g, 2, 0), kernel.Var(1), kernel.Var(0)),
			),
		),
		h,
	)
	withX0 := make([]kernel.Term, 0, len(xs))
	withX0 = append(withX0, xs[0])
	withX0 = append(withX0, pulledTail...)
	return provePullToFront(withX0, 1, g, m, hPullTail)
}

// provePermute proves: BuildSep(src) g m -> BuildSep(dst) g m where dst is a
// permutation of src (matched by kernel.TermsAlphaEq).
func provePermute(src, dst []kernel.Term, g, m, h kernel.Term) (kernel.Term, error) {
	if len(src) != len(dst) {
		return nil, fmt.Errorf("auto/csl: permutation length mismatch (%d vs %d)", len(src), len(dst))
	}
	if len(src) == 0 {
		return h, nil
	}
	if len(src) == 1 {
		if !kernel.TermsAlphaEq(src[0], dst[0]) {
			return nil, fmt.Errorf("auto/csl: resource mismatch: %s vs %s", src[0], dst[0])
		}
		return h, nil
	}
	// Find dst[0] in src.
	idx := -1
	for i, s := range src {
		if kernel.TermsAlphaEq(s, dst[0]) {
			idx = i
			break
		}
	}
	if idx < 0 {
		return nil, fmt.Errorf("auto/csl: missing resource %s", dst[0])
	}
	hPulled := provePullToFront(src, idx, g, m, h)
	remSrc := make([]kernel.Term, 0, len(src)-1)
	remSrc = append(remSrc, src[:idx]...)
	remSrc = append(remSrc, src[idx+1:]...)
	remDst := dst[1:]

	subBody, err := provePermute(shiftSlice(remSrc, 2), shiftSlice(remDst, 2), Shift(g, 2, 0), kernel.Var(1), kernel.Var(0))
	if err != nil {
		return nil, err
	}
	subFn := kernel.Lam("m2", cslMaskTy(),
		kernel.Lam("h2", Apps(Shift(BuildSep(remSrc), 1, 0), Shift(g, 1, 0), kernel.Var(0)),
			subBody,
		),
	)
	return Apps(kernel.Const(AutoCSLSepMonoRName), dst[0], BuildSep(remSrc), BuildSep(remDst), g, m, subFn, hPulled), nil
}

// InferCSLFrame matches every atomic resource in want against pre (modulo
// CSL.Sep associativity, commutativity, and CSL.Emp identity), computes the
// leftover frame resources, and emits a kernel-verified DTT proof term proving:
//
//	∀ (g : CoreGo.GlobalState) (m : CSL.Mask),
//	  BuildSep(pre) g m -> BuildSep(append(want, frame...)) g m
//
// Returns a clear error identifying the missing resource when want is not
// entailed by pre. Zero DeclAxioms are emitted (only Lean's Quot.sound for
// CSL.Emp elimination).
func InferCSLFrame(env *kernel.Env, pre, want []kernel.Term) (frame []kernel.Term, prop kernel.Term, proof kernel.Term, err error) {
	if env == nil {
		return nil, nil, nil, fmt.Errorf("auto/csl: nil kernel environment")
	}
	if err := EnsureCSLFrameLemmasInEnv(env); err != nil {
		return nil, nil, nil, err
	}

	preTerm := BuildSep(pre)
	flatPre := FlattenSep(preTerm)
	flatWant := FlattenSep(BuildSep(want))

	used := make([]bool, len(flatPre))
	for _, w := range flatWant {
		matched := false
		for i, p := range flatPre {
			if !used[i] && kernel.TermsAlphaEq(p, w) {
				used[i] = true
				matched = true
				break
			}
		}
		if !matched {
			var avail []string
			for i, p := range flatPre {
				if !used[i] {
					avail = append(avail, p.String())
				}
			}
			return nil, nil, nil, fmt.Errorf("auto/csl: frame inference failed: missing resource %s (remaining pre: [%s])", w, strings.Join(avail, ", "))
		}
	}

	for i, p := range flatPre {
		if !used[i] {
			frame = append(frame, p)
		}
	}

	wantAndFrame := make([]kernel.Term, 0, len(want)+len(frame))
	wantAndFrame = append(wantAndFrame, want...)
	wantAndFrame = append(wantAndFrame, frame...)
	postTerm := BuildSep(wantAndFrame)

	flatTarget := make([]kernel.Term, 0, len(flatWant)+len(frame))
	flatTarget = append(flatTarget, flatWant...)
	flatTarget = append(flatTarget, frame...)

	// prop := ∀ (g : GlobalState) (m : Mask), preTerm g m -> postTerm g m
	prop = kernel.Pi("g", cslGTy(), kernel.Pi("m", cslMaskTy(),
		kernel.Arrow(
			Apps(Shift(preTerm, 2, 0), kernel.Var(1), kernel.Var(0)),
			Apps(Shift(postTerm, 2, 0), kernel.Var(1), kernel.Var(0)),
		),
	))

	// Inside (g=2, m=1, h=0):
	gVar, mVar, hVar := kernel.Var(2), kernel.Var(1), kernel.Var(0)
	hFlat := proveFlatten(Shift(preTerm, 3, 0), gVar, mVar, hVar)
	hPerm, err := provePermute(shiftSlice(flatPre, 3), shiftSlice(flatTarget, 3), gVar, mVar, hFlat)
	if err != nil {
		return nil, nil, nil, err
	}
	hPost := proveUnflatten(Shift(postTerm, 3, 0), gVar, mVar, hPerm)

	proof = kernel.Lam("g", cslGTy(), kernel.Lam("m", cslMaskTy(),
		kernel.Lam("h", Apps(Shift(preTerm, 2, 0), kernel.Var(1), kernel.Var(0)),
			hPost,
		),
	))

	if _, err := env.Prove("Auto.CSL.frame_verify", prop, proof); err != nil {
		return nil, nil, nil, fmt.Errorf("auto/csl: kernel check failed for frame proof: %w", err)
	}
	return frame, prop, proof, nil
}
