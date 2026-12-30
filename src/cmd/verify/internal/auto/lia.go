// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package auto

import (
	"fmt"
	"math/big"
	"slices"
	"sort"
	"strings"

	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/opsem"
)

// -----------------------------------------------------------------------------
// Linear Arithmetic AST & DTT Encoding over Nat
// -----------------------------------------------------------------------------

// LinearExpr represents a non-negative linear combination over Nat variables:
// Const + sum_{v} Coeffs[v] * v, where Const >= 0 and all Coeffs[v] >= 0.
type LinearExpr struct {
	Const  int
	Coeffs map[string]int
}

// ConstExpr returns the constant linear expression c (c >= 0).
func ConstExpr(c int) LinearExpr {
	return LinearExpr{Const: c}
}

// VarExpr returns the linear expression 1 * name.
func VarExpr(name string) LinearExpr {
	return LinearExpr{Coeffs: map[string]int{name: 1}}
}

// ScaleExpr returns k * e for k >= 0.
func ScaleExpr(k int, e LinearExpr) LinearExpr {
	if k == 0 {
		return LinearExpr{}
	}
	out := LinearExpr{Const: k * e.Const}
	if len(e.Coeffs) > 0 {
		out.Coeffs = make(map[string]int, len(e.Coeffs))
		for v, c := range e.Coeffs {
			if k*c != 0 {
				out.Coeffs[v] = k * c
			}
		}
	}
	return out
}

// AddExpr returns a + b.
func AddExpr(a, b LinearExpr) LinearExpr {
	out := LinearExpr{Const: a.Const + b.Const}
	if len(a.Coeffs) > 0 || len(b.Coeffs) > 0 {
		out.Coeffs = make(map[string]int, len(a.Coeffs)+len(b.Coeffs))
		for v, c := range a.Coeffs {
			if c != 0 {
				out.Coeffs[v] += c
			}
		}
		for v, c := range b.Coeffs {
			if c != 0 {
				out.Coeffs[v] += c
			}
		}
	}
	return out
}

// NatIneq represents LHS <= RHS (when Strict == false) or LHS < RHS (when Strict == true).
type NatIneq struct {
	LHS    LinearExpr
	RHS    LinearExpr
	Strict bool
}

// EncodeNat encodes a non-negative integer n as Nat.succ^n Nat.zero.
func EncodeNat(n int) kernel.Term {
	cur := kernel.Const(opsem.NatZero)
	for i := 0; i < n; i++ {
		cur = kernel.App(kernel.Const(opsem.NatSucc), cur)
	}
	return cur
}

// EncodeLinearExpr encodes a LinearExpr into a DTT Nat term using varMap.
// Variable names are ordered deterministically (lexicographically).
func EncodeLinearExpr(e LinearExpr, varMap map[string]kernel.Term) kernel.Term {
	names := make([]string, 0, len(e.Coeffs))
	for v, c := range e.Coeffs {
		if c > 0 {
			names = append(names, v)
		}
	}
	sort.Strings(names)

	var terms []kernel.Term
	for _, v := range names {
		vt, ok := varMap[v]
		if !ok {
			panic(fmt.Sprintf("auto/lia: variable %q missing from varMap", v))
		}
		for i := 0; i < e.Coeffs[v]; i++ {
			terms = append(terms, vt)
		}
	}
	if e.Const > 0 || len(terms) == 0 {
		terms = append(terms, EncodeNat(e.Const))
	}
	// Right-associate: t_0 + (t_1 + ... + t_{k-1}).
	cur := terms[len(terms)-1]
	for i := len(terms) - 2; i >= 0; i-- {
		cur = Apps(kernel.Const(opsem.NatAdd), terms[i], cur)
	}
	return cur
}

// EncodeNatIneq encodes a NatIneq as Nat.le LHS RHS or Nat.lt LHS RHS.
func EncodeNatIneq(in NatIneq, varMap map[string]kernel.Term) kernel.Term {
	lhs := EncodeLinearExpr(in.LHS, varMap)
	rhs := EncodeLinearExpr(in.RHS, varMap)
	if in.Strict {
		return Apps(kernel.Const(opsem.NatLt), lhs, rhs)
	}
	return Apps(kernel.Const(opsem.NatLe), lhs, rhs)
}

// -----------------------------------------------------------------------------
// Zero-Axiom Helper Lemmas over Nat (registered as DeclDefs)
// -----------------------------------------------------------------------------

const (
	autoNatAddZero         = "Auto.Nat.add_zero"
	autoNatAddSucc         = "Auto.Nat.add_succ"
	autoNatAddComm         = "Auto.Nat.add_comm"
	autoNatAddAssoc        = "Auto.Nat.add_assoc"
	autoNatLeTrans         = "Auto.Nat.le_trans"
	autoNatLePredSelf      = "Auto.Nat.le_pred_self"
	autoNatLePredBoth      = "Auto.Nat.le_pred_both"
	autoNatLePred          = "Auto.Nat.le_pred"
	autoNatNotSuccZeroLe0  = "Auto.Nat.not_succ_zero_le_zero"
	autoNatNotSuccLeSelf   = "Auto.Nat.not_succ_le_self"
	autoNatLeAddRightMono  = "Auto.Nat.le_add_right_mono"
	autoNatLeAddLeftMono   = "Auto.Nat.le_add_left_mono"
	autoNatLeAddBoth       = "Auto.Nat.le_add_both"
	autoNatLeCancelLeft    = "Auto.Nat.le_cancel_left"
	autoNatLeDec           = "Auto.Nat.le_dec"
)

type natLemmaDef struct {
	name string
	ty   kernel.Term
	val  kernel.Term
}

func natLIALemmas() []natLemmaDef {
	natTy := kernel.Const(opsem.NatType)
	zero := kernel.Const(opsem.NatZero)
	succ := func(x kernel.Term) kernel.Term { return kernel.App(kernel.Const(opsem.NatSucc), x) }
	pred := func(x kernel.Term) kernel.Term { return kernel.App(kernel.Const(opsem.NatPred), x) }
	add := func(a, b kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.NatAdd), a, b) }
	le := func(a, b kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.NatLe), a, b) }
	eqNat := func(a, b kernel.Term) kernel.Term { return MkEq(LevelOne, natTy, a, b) }
	reflNat := func(a kernel.Term) kernel.Term { return MkEqRefl(LevelOne, natTy, a) }
	succCongr := func(a, b, hab kernel.Term) kernel.Term {
		return MkCongrArg(LevelOne, LevelOne, natTy, natTy, kernel.Const(opsem.NatSucc), a, b, hab)
	}

	var defs []natLemmaDef

	// 1. add_zero : ∀ n : Nat, Eq Nat (Nat.add n 0) n
	defs = append(defs, natLemmaDef{
		name: autoNatAddZero,
		ty:   kernel.Pi("n", natTy, eqNat(add(kernel.Var(0), zero), kernel.Var(0))),
		val: kernel.Lam("n", natTy, Apps(kernel.Const(opsem.NatRec, LevelZero),
			kernel.Lam("x", natTy, eqNat(add(kernel.Var(0), zero), kernel.Var(0))),
			reflNat(zero),
			kernel.Lam("k", natTy, kernel.Lam("ih", eqNat(add(kernel.Var(0), zero), kernel.Var(0)),
				succCongr(add(kernel.Var(1), zero), kernel.Var(1), kernel.Var(0)),
			)),
			kernel.Var(0),
		)),
	})

	// 2. add_succ : ∀ n m : Nat, Eq Nat (Nat.add n (Nat.succ m)) (Nat.succ (Nat.add n m))
	defs = append(defs, natLemmaDef{
		name: autoNatAddSucc,
		ty: kernel.Pi("n", natTy, kernel.Pi("m", natTy,
			eqNat(add(kernel.Var(1), succ(kernel.Var(0))), succ(add(kernel.Var(1), kernel.Var(0)))),
		)),
		val: kernel.Lam("n", natTy, kernel.Lam("m", natTy, Apps(kernel.Const(opsem.NatRec, LevelZero),
			kernel.Lam("x", natTy, eqNat(add(kernel.Var(0), succ(kernel.Var(1))), succ(add(kernel.Var(0), kernel.Var(1))))),
			reflNat(succ(kernel.Var(0))),
			kernel.Lam("k", natTy, kernel.Lam("ih", eqNat(add(kernel.Var(0), succ(kernel.Var(1))), succ(add(kernel.Var(0), kernel.Var(1)))),
				succCongr(
					add(kernel.Var(1), succ(kernel.Var(2))),
					succ(add(kernel.Var(1), kernel.Var(2))),
					kernel.Var(0),
				),
			)),
			kernel.Var(1),
		))),
	})

	// 3. add_comm : ∀ n m : Nat, Eq Nat (Nat.add n m) (Nat.add m n)
	defs = append(defs, natLemmaDef{
		name: autoNatAddComm,
		ty:   kernel.Pi("n", natTy, kernel.Pi("m", natTy, eqNat(add(kernel.Var(1), kernel.Var(0)), add(kernel.Var(0), kernel.Var(1))))),
		val: kernel.Lam("n", natTy, kernel.Lam("m", natTy, Apps(kernel.Const(opsem.NatRec, LevelZero),
			kernel.Lam("x", natTy, eqNat(add(kernel.Var(0), kernel.Var(1)), add(kernel.Var(1), kernel.Var(0)))),
			MkEqSymm(LevelOne, natTy, add(kernel.Var(0), zero), kernel.Var(0),
				kernel.App(kernel.Const(autoNatAddZero), kernel.Var(0)),
			),
			kernel.Lam("k", natTy, kernel.Lam("ih", eqNat(add(kernel.Var(0), kernel.Var(1)), add(kernel.Var(1), kernel.Var(0))),
				// goal: Eq Nat (succ (add k m)) (add m (succ k))
				// step 1: succ (add k m) = succ (add m k) via succCongr ih
				// step 2: succ (add m k) = add m (succ k) via symm (add_succ m k)
				MkEqTrans(LevelOne, natTy,
					succ(add(kernel.Var(1), kernel.Var(2))),
					succ(add(kernel.Var(2), kernel.Var(1))),
					add(kernel.Var(2), succ(kernel.Var(1))),
					succCongr(add(kernel.Var(1), kernel.Var(2)), add(kernel.Var(2), kernel.Var(1)), kernel.Var(0)),
					MkEqSymm(LevelOne, natTy,
						add(kernel.Var(2), succ(kernel.Var(1))),
						succ(add(kernel.Var(2), kernel.Var(1))),
						Apps(kernel.Const(autoNatAddSucc), kernel.Var(2), kernel.Var(1)),
					),
				),
			)),
			kernel.Var(1),
		))),
	})

	// 4. add_assoc : ∀ a b c : Nat, Eq Nat (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c))
	defs = append(defs, natLemmaDef{
		name: autoNatAddAssoc,
		ty: kernel.Pi("a", natTy, kernel.Pi("b", natTy, kernel.Pi("c", natTy,
			eqNat(add(add(kernel.Var(2), kernel.Var(1)), kernel.Var(0)), add(kernel.Var(2), add(kernel.Var(1), kernel.Var(0)))),
		))),
		val: kernel.Lam("a", natTy, kernel.Lam("b", natTy, kernel.Lam("c", natTy, Apps(kernel.Const(opsem.NatRec, LevelZero),
			kernel.Lam("x", natTy, eqNat(add(add(kernel.Var(0), kernel.Var(2)), kernel.Var(1)), add(kernel.Var(0), add(kernel.Var(2), kernel.Var(1))))),
			reflNat(add(kernel.Var(1), kernel.Var(0))),
			kernel.Lam("k", natTy, kernel.Lam("ih", eqNat(add(add(kernel.Var(0), kernel.Var(2)), kernel.Var(1)), add(kernel.Var(0), add(kernel.Var(2), kernel.Var(1)))),
				succCongr(
					add(add(kernel.Var(1), kernel.Var(3)), kernel.Var(2)),
					add(kernel.Var(1), add(kernel.Var(3), kernel.Var(2))),
					kernel.Var(0),
				),
			)),
			kernel.Var(2),
		)))),
	})

	// 5. le_trans : ∀ a b c : Nat, Nat.le a b -> Nat.le b c -> Nat.le a c
	defs = append(defs, natLemmaDef{
		name: autoNatLeTrans,
		ty: kernel.Pi("a", natTy, kernel.Pi("b", natTy, kernel.Pi("c", natTy,
			kernel.Arrow(le(kernel.Var(2), kernel.Var(1)), kernel.Arrow(le(kernel.Var(1), kernel.Var(0)), le(kernel.Var(2), kernel.Var(0)))),
		))),
		val: kernel.Lam("a", natTy, kernel.Lam("b", natTy, kernel.Lam("c", natTy,
			kernel.Lam("hab", le(kernel.Var(2), kernel.Var(1)), kernel.Lam("hbc", le(kernel.Var(2), kernel.Var(1)),
				// Vars: a=#4, b=#3, c=#2, hab=#1, hbc=#0
				Apps(kernel.Const(opsem.NatLeRec),
					kernel.Var(3), // n = b
					kernel.Lam("x", natTy, kernel.Lam("_", le(kernel.Var(4), kernel.Var(0)),
						le(kernel.Var(6), kernel.Var(1)), // Nat.le a x
					)),
					kernel.Var(1), // refl: hab : Nat.le a b
					kernel.Lam("x", natTy, kernel.Lam("_hx", le(kernel.Var(4), kernel.Var(0)),
						kernel.Lam("ih", le(kernel.Var(6), kernel.Var(1)),
							Apps(kernel.Const(opsem.NatLeStep), kernel.Var(7), kernel.Var(2), kernel.Var(0)),
						),
					)),
					kernel.Var(2), // m = c
					kernel.Var(0), // hbc
				),
			)),
		))),
	})

	// 6. le_pred_self : ∀ k : Nat, Nat.le (Nat.pred k) k
	defs = append(defs, natLemmaDef{
		name: autoNatLePredSelf,
		ty:   kernel.Pi("k", natTy, le(pred(kernel.Var(0)), kernel.Var(0))),
		val: kernel.Lam("k", natTy, Apps(kernel.Const(opsem.NatRec, LevelZero),
			kernel.Lam("x", natTy, le(pred(kernel.Var(0)), kernel.Var(0))),
			kernel.App(kernel.Const(opsem.NatLeRefl), zero),
			kernel.Lam("m", natTy, kernel.Lam("_ih", le(pred(kernel.Var(0)), kernel.Var(0)),
				Apps(kernel.Const(opsem.NatLeStep), kernel.Var(1), kernel.Var(1), kernel.App(kernel.Const(opsem.NatLeRefl), kernel.Var(1))),
			)),
			kernel.Var(0),
		)),
	})

	// 7. le_pred_both : ∀ n m : Nat, Nat.le n m -> Nat.le (Nat.pred n) (Nat.pred m)
	defs = append(defs, natLemmaDef{
		name: autoNatLePredBoth,
		ty: kernel.Pi("n", natTy, kernel.Pi("m", natTy,
			kernel.Arrow(le(kernel.Var(1), kernel.Var(0)), le(pred(kernel.Var(1)), pred(kernel.Var(0)))),
		)),
		val: kernel.Lam("n", natTy, kernel.Lam("m", natTy, kernel.Lam("h", le(kernel.Var(1), kernel.Var(0)),
			// Vars: n=#2, m=#1, h=#0
			Apps(kernel.Const(opsem.NatLeRec),
				kernel.Var(2), // n
				kernel.Lam("x", natTy, kernel.Lam("_", le(kernel.Var(3), kernel.Var(0)),
					le(pred(kernel.Var(4)), pred(kernel.Var(1))),
				)),
				kernel.App(kernel.Const(opsem.NatLeRefl), pred(kernel.Var(2))),
				kernel.Lam("x", natTy, kernel.Lam("hx", le(kernel.Var(3), kernel.Var(0)),
					kernel.Lam("_ih", le(pred(kernel.Var(4)), pred(kernel.Var(1))),
						// pred (succ x) =def= x; need Nat.le (pred n) x
						// = le_trans (pred n) n x (le_pred_self n) hx
						Apps(kernel.Const(autoNatLeTrans),
							pred(kernel.Var(5)), kernel.Var(5), kernel.Var(2),
							kernel.App(kernel.Const(autoNatLePredSelf), kernel.Var(5)),
							kernel.Var(1),
						),
					),
				)),
				kernel.Var(1),
				kernel.Var(0),
			),
		))),
	})

	// 8. le_pred : ∀ a b : Nat, Nat.le (Nat.succ a) (Nat.succ b) -> Nat.le a b
	defs = append(defs, natLemmaDef{
		name: autoNatLePred,
		ty: kernel.Pi("a", natTy, kernel.Pi("b", natTy,
			kernel.Arrow(le(succ(kernel.Var(1)), succ(kernel.Var(0))), le(kernel.Var(1), kernel.Var(0))),
		)),
		val: kernel.Lam("a", natTy, kernel.Lam("b", natTy, kernel.Lam("h", le(succ(kernel.Var(1)), succ(kernel.Var(0))),
			Apps(kernel.Const(autoNatLePredBoth), succ(kernel.Var(2)), succ(kernel.Var(1)), kernel.Var(0)),
		))),
	})

	// 9. not_succ_zero_le_zero : Nat.le (Nat.succ 0) 0 -> False
	boolTy := kernel.Const(opsem.BoolType)
	isZeroToProp := func(x kernel.Term) kernel.Term {
		// Bool.rec.{1} (fun _ : Bool => Prop) True False (Nat.isZero x)
		return Apps(kernel.Const(opsem.BoolRec, LevelOne),
			kernel.Lam("_", boolTy, PropSort),
			MkTrue(),
			MkFalse(),
			kernel.App(kernel.Const(opsem.NatIsZero), x),
		)
	}
	defs = append(defs, natLemmaDef{
		name: autoNatNotSuccZeroLe0,
		ty:   kernel.Arrow(le(succ(zero), zero), MkFalse()),
		val: kernel.Lam("h", le(succ(zero), zero),
			Apps(kernel.Const(opsem.NatLeRec),
				succ(zero),
				kernel.Lam("x", natTy, kernel.Lam("_", le(succ(zero), kernel.Var(0)), isZeroToProp(kernel.Var(1)))),
				MkTrueIntro(),
				kernel.Lam("x", natTy, kernel.Lam("_hx", le(succ(zero), kernel.Var(0)),
					kernel.Lam("_ih", isZeroToProp(kernel.Var(1)), MkTrueIntro()),
				)),
				zero,
				kernel.Var(0),
			),
		),
	})

	// 10. not_succ_le_self : ∀ n : Nat, Nat.le (Nat.succ n) n -> False
	defs = append(defs, natLemmaDef{
		name: autoNatNotSuccLeSelf,
		ty:   kernel.Pi("n", natTy, kernel.Arrow(le(succ(kernel.Var(0)), kernel.Var(0)), MkFalse())),
		val: kernel.Lam("n", natTy, Apps(kernel.Const(opsem.NatRec, LevelZero),
			kernel.Lam("x", natTy, kernel.Arrow(le(succ(kernel.Var(0)), kernel.Var(0)), MkFalse())),
			kernel.Const(autoNatNotSuccZeroLe0),
			kernel.Lam("k", natTy, kernel.Lam("ih", kernel.Arrow(le(succ(kernel.Var(0)), kernel.Var(0)), MkFalse()),
				kernel.Lam("h", le(succ(succ(kernel.Var(1))), succ(kernel.Var(1))),
					kernel.App(kernel.Var(1), Apps(kernel.Const(autoNatLePred), succ(kernel.Var(2)), kernel.Var(2), kernel.Var(0))),
				),
			)),
			kernel.Var(0),
		)),
	})

	// 11. le_add_right_mono : ∀ a b c : Nat, Nat.le a b -> Nat.le (Nat.add a c) (Nat.add b c)
	defs = append(defs, natLemmaDef{
		name: autoNatLeAddRightMono,
		ty: kernel.Pi("a", natTy, kernel.Pi("b", natTy, kernel.Pi("c", natTy,
			kernel.Arrow(le(kernel.Var(2), kernel.Var(1)), le(add(kernel.Var(2), kernel.Var(0)), add(kernel.Var(1), kernel.Var(0)))),
		))),
		val: kernel.Lam("a", natTy, kernel.Lam("b", natTy, kernel.Lam("c", natTy,
			kernel.Lam("hab", le(kernel.Var(2), kernel.Var(1)),
				// Vars: a=#3, b=#2, c=#1, hab=#0
				Apps(kernel.Const(opsem.NatLeRec),
					kernel.Var(3),
					kernel.Lam("x", natTy, kernel.Lam("_", le(kernel.Var(4), kernel.Var(0)),
						le(add(kernel.Var(5), kernel.Var(3)), add(kernel.Var(1), kernel.Var(3))),
					)),
					kernel.App(kernel.Const(opsem.NatLeRefl), add(kernel.Var(3), kernel.Var(1))),
					kernel.Lam("x", natTy, kernel.Lam("_hx", le(kernel.Var(4), kernel.Var(0)),
						kernel.Lam("ih", le(add(kernel.Var(5), kernel.Var(3)), add(kernel.Var(1), kernel.Var(3))),
							Apps(kernel.Const(opsem.NatLeStep),
								add(kernel.Var(6), kernel.Var(4)),
								add(kernel.Var(2), kernel.Var(4)),
								kernel.Var(0),
							),
						),
					)),
					kernel.Var(2),
					kernel.Var(0),
				),
			),
		))),
	})

	// 12. le_add_left_mono : ∀ a c d : Nat, Nat.le c d -> Nat.le (Nat.add a c) (Nat.add a d)
	defs = append(defs, natLemmaDef{
		name: autoNatLeAddLeftMono,
		ty: kernel.Pi("a", natTy, kernel.Pi("c", natTy, kernel.Pi("d", natTy,
			kernel.Arrow(le(kernel.Var(1), kernel.Var(0)), le(add(kernel.Var(2), kernel.Var(1)), add(kernel.Var(2), kernel.Var(0)))),
		))),
		val: kernel.Lam("a", natTy, kernel.Lam("c", natTy, kernel.Lam("d", natTy,
			kernel.Lam("hcd", le(kernel.Var(1), kernel.Var(0)),
				// Vars: a=#3, c=#2, d=#1, hcd=#0
				Apps(kernel.Const(opsem.NatRec, LevelZero),
					kernel.Lam("x", natTy, le(add(kernel.Var(0), kernel.Var(3)), add(kernel.Var(0), kernel.Var(2)))),
					kernel.Var(0),
					kernel.Lam("k", natTy, kernel.Lam("ih", le(add(kernel.Var(0), kernel.Var(3)), add(kernel.Var(0), kernel.Var(2))),
						Apps(kernel.Const(opsem.NatLeSuccBoth),
							add(kernel.Var(1), kernel.Var(4)),
							add(kernel.Var(1), kernel.Var(3)),
							kernel.Var(0),
						),
					)),
					kernel.Var(3),
				),
			),
		))),
	})

	// 13. le_add_both : ∀ a b c d : Nat, Nat.le a b -> Nat.le c d -> Nat.le (Nat.add a c) (Nat.add b d)
	defs = append(defs, natLemmaDef{
		name: autoNatLeAddBoth,
		ty: kernel.Pi("a", natTy, kernel.Pi("b", natTy, kernel.Pi("c", natTy, kernel.Pi("d", natTy,
			kernel.Arrow(le(kernel.Var(3), kernel.Var(2)),
				kernel.Arrow(le(kernel.Var(1), kernel.Var(0)),
					le(add(kernel.Var(3), kernel.Var(1)), add(kernel.Var(2), kernel.Var(0))),
				),
			),
		)))),
		val: kernel.Lam("a", natTy, kernel.Lam("b", natTy, kernel.Lam("c", natTy, kernel.Lam("d", natTy,
			kernel.Lam("hab", le(kernel.Var(3), kernel.Var(2)), kernel.Lam("hcd", le(kernel.Var(2), kernel.Var(1)),
				// Vars: a=#5, b=#4, c=#3, d=#2, hab=#1, hcd=#0
				Apps(kernel.Const(autoNatLeTrans),
					add(kernel.Var(5), kernel.Var(3)),
					add(kernel.Var(4), kernel.Var(3)),
					add(kernel.Var(4), kernel.Var(2)),
					Apps(kernel.Const(autoNatLeAddRightMono), kernel.Var(5), kernel.Var(4), kernel.Var(3), kernel.Var(1)),
					Apps(kernel.Const(autoNatLeAddLeftMono), kernel.Var(4), kernel.Var(3), kernel.Var(2), kernel.Var(0)),
				),
			)),
		)))),
	})

	// 14. le_cancel_left : ∀ k a b : Nat, Nat.le (Nat.add k a) (Nat.add k b) -> Nat.le a b
	defs = append(defs, natLemmaDef{
		name: autoNatLeCancelLeft,
		ty: kernel.Pi("k", natTy, kernel.Pi("a", natTy, kernel.Pi("b", natTy,
			kernel.Arrow(le(add(kernel.Var(2), kernel.Var(1)), add(kernel.Var(2), kernel.Var(0))), le(kernel.Var(1), kernel.Var(0))),
		))),
		val: kernel.Lam("k", natTy, kernel.Lam("a", natTy, kernel.Lam("b", natTy,
			Apps(kernel.Const(opsem.NatRec, LevelZero),
				kernel.Lam("x", natTy, kernel.Arrow(le(add(kernel.Var(0), kernel.Var(2)), add(kernel.Var(0), kernel.Var(1))), le(kernel.Var(2), kernel.Var(1)))),
				kernel.Lam("h", le(kernel.Var(1), kernel.Var(0)), kernel.Var(0)),
				kernel.Lam("m", natTy, kernel.Lam("ih", kernel.Arrow(le(add(kernel.Var(0), kernel.Var(2)), add(kernel.Var(0), kernel.Var(1))), le(kernel.Var(2), kernel.Var(1))),
					kernel.Lam("h", le(succ(add(kernel.Var(1), kernel.Var(3))), succ(add(kernel.Var(1), kernel.Var(2)))),
						kernel.App(kernel.Var(1), Apps(kernel.Const(autoNatLePred),
							add(kernel.Var(2), kernel.Var(4)),
							add(kernel.Var(2), kernel.Var(3)),
							kernel.Var(0),
						)),
					),
				)),
				kernel.Var(2),
			),
		))),
	})

	// 15. le_dec : ∀ a b : Nat, Or (Nat.le a b) (Nat.le (Nat.succ b) a)
	defs = append(defs, natLemmaDef{
		name: autoNatLeDec,
		ty: kernel.Pi("a", natTy, kernel.Pi("b", natTy,
			MkOr(le(kernel.Var(1), kernel.Var(0)), le(succ(kernel.Var(0)), kernel.Var(1))),
		)),
		val: kernel.Lam("a", natTy, Apps(kernel.Const(opsem.NatRec, LevelZero),
			kernel.Lam("x", natTy, kernel.Pi("b", natTy, MkOr(le(kernel.Var(1), kernel.Var(0)), le(succ(kernel.Var(0)), kernel.Var(1))))),
			// Base: a = 0 -> fun b => Or.inl (Nat.le.zero b)
			kernel.Lam("b", natTy, MkOrInl(le(zero, kernel.Var(0)), le(succ(kernel.Var(0)), zero),
				kernel.App(kernel.Const(opsem.NatLeZero), kernel.Var(0)),
			)),
			// Step: a = succ k, ih : ∀ b, Or (k <= b) (succ b <= k)
			kernel.Lam("k", natTy, kernel.Lam("ih",
				kernel.Pi("b", natTy, MkOr(le(kernel.Var(1), kernel.Var(0)), le(succ(kernel.Var(0)), kernel.Var(1)))),
				kernel.Lam("b", natTy, Apps(kernel.Const(opsem.NatRec, LevelZero),
					kernel.Lam("y", natTy, MkOr(le(succ(kernel.Var(3)), kernel.Var(0)), le(succ(kernel.Var(0)), succ(kernel.Var(3))))),
					// b = 0: Or.inr (Nat.le.succBoth 0 k (Nat.le.zero k))
					MkOrInr(le(succ(kernel.Var(2)), zero), le(succ(zero), succ(kernel.Var(2))),
						Apps(kernel.Const(opsem.NatLeSuccBoth), zero, kernel.Var(2), kernel.App(kernel.Const(opsem.NatLeZero), kernel.Var(2))),
					),
					// b = succ m: case split on (ih m)
					kernel.Lam("m", natTy, kernel.Lam("_ihb",
						MkOr(le(succ(kernel.Var(3)), kernel.Var(0)), le(succ(kernel.Var(0)), succ(kernel.Var(3)))),
						// Vars: a=#5, k=#4, ih=#3, b=#2, m=#1, _ihb=#0
						MkOrRec(
							le(kernel.Var(4), kernel.Var(1)),
							le(succ(kernel.Var(1)), kernel.Var(4)),
							MkOr(le(succ(kernel.Var(4)), succ(kernel.Var(1))), le(succ(succ(kernel.Var(1))), succ(kernel.Var(4)))),
							kernel.Lam("hle", le(kernel.Var(4), kernel.Var(1)),
								MkOrInl(
									le(succ(kernel.Var(5)), succ(kernel.Var(2))),
									le(succ(succ(kernel.Var(2))), succ(kernel.Var(5))),
									Apps(kernel.Const(opsem.NatLeSuccBoth), kernel.Var(5), kernel.Var(2), kernel.Var(0)),
								),
							),
							kernel.Lam("hgt", le(succ(kernel.Var(1)), kernel.Var(4)),
								MkOrInr(
									le(succ(kernel.Var(5)), succ(kernel.Var(2))),
									le(succ(succ(kernel.Var(2))), succ(kernel.Var(5))),
									Apps(kernel.Const(opsem.NatLeSuccBoth), succ(kernel.Var(2)), kernel.Var(5), kernel.Var(0)),
								),
							),
							kernel.App(kernel.Var(3), kernel.Var(1)),
						),
					)),
					kernel.Var(0),
				)),
			)),
			kernel.Var(0),
		)),
	})

	return defs
}

// EnsureNatLIALemmasInEnv registers the zero-axiom Auto.Nat.* helper DeclDefs
// into env if not already present.
func EnsureNatLIALemmasInEnv(env *kernel.Env) error {
	if env == nil {
		return nil
	}
	for _, d := range natLIALemmas() {
		if env.HasDecl(d.name) {
			continue
		}
		if err := env.AddDef(d.name, d.ty, d.val, nil); err != nil {
			return fmt.Errorf("auto/lia: register %s: %w", d.name, err)
		}
	}
	return nil
}

// EnsureNatLIALemmas registers the zero-axiom Auto.Nat.* helper DeclDefs into cb.
func EnsureNatLIALemmas(cb *CertBuilder) {
	for _, d := range natLIALemmas() {
		cb.AddDef(d.name, d.ty, d.val, nil)
	}
}

// -----------------------------------------------------------------------------
// Canonical Nat.add Normalizer (proof-producing AC + zero normalization)
// -----------------------------------------------------------------------------

// canonNat represents a canonical right-associated Nat sum:
// x_{vars[0]} + (x_{vars[1]} + ... + (x_{vars[k-1]} + constVal))
// where vars is sorted ascending by variable index.
type canonNat struct {
	varIdxs  []int
	constVal int
}

func (c canonNat) toTerm(varTerms []kernel.Term) kernel.Term {
	cur := EncodeNat(c.constVal)
	for i := len(c.varIdxs) - 1; i >= 0; i-- {
		cur = Apps(kernel.Const(opsem.NatAdd), varTerms[c.varIdxs[i]], cur)
	}
	return cur
}

func eqNatTerm(a, b kernel.Term) kernel.Term {
	return MkEq(LevelOne, kernel.Const(opsem.NatType), a, b)
}

func reflNatTerm(a kernel.Term) kernel.Term {
	return MkEqRefl(LevelOne, kernel.Const(opsem.NatType), a)
}

func symmNatTerm(a, b, hab kernel.Term) kernel.Term {
	return MkEqSymm(LevelOne, kernel.Const(opsem.NatType), a, b, hab)
}

func transNatTerm(a, b, c, hab, hbc kernel.Term) kernel.Term {
	return MkEqTrans(LevelOne, kernel.Const(opsem.NatType), a, b, c, hab, hbc)
}

func congrSucc(a, b, hab kernel.Term) kernel.Term {
	natTy := kernel.Const(opsem.NatType)
	return MkCongrArg(LevelOne, LevelOne, natTy, natTy, kernel.Const(opsem.NatSucc), a, b, hab)
}

func congrAddLeft(x, a, b, hab kernel.Term) kernel.Term {
	natTy := kernel.Const(opsem.NatType)
	return MkCongrArg(LevelOne, LevelOne, natTy, natTy, kernel.App(kernel.Const(opsem.NatAdd), x), a, b, hab)
}

func congrAddRight(a, b, y, hab kernel.Term) kernel.Term {
	natTy := kernel.Const(opsem.NatType)
	fn := kernel.Lam("z", natTy, Apps(kernel.Const(opsem.NatAdd), kernel.Var(0), Shift(y, 1, 0)))
	return MkCongrArg(LevelOne, LevelOne, natTy, natTy, fn, a, b, hab)
}

func congrAddBoth(a1, a2, b1, b2, ha, hb kernel.Term) kernel.Term {
	add := func(x, y kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.NatAdd), x, y) }
	p1 := congrAddRight(a1, a2, b1, ha)
	p2 := congrAddLeft(a2, b1, b2, hb)
	return transNatTerm(add(a1, b1), add(a2, b1), add(a2, b2), p1, p2)
}

// pushSuccCanon proves Eq Nat (Nat.succ c.toTerm()) (c with constVal+1).toTerm().
func pushSuccCanon(c canonNat, varTerms []kernel.Term) (canonNat, kernel.Term) {
	res := canonNat{varIdxs: slices.Clone(c.varIdxs), constVal: c.constVal + 1}
	if len(c.varIdxs) == 0 {
		// Nat.succ (EncodeNat k) is definitionally EncodeNat (k+1).
		return res, reflNatTerm(res.toTerm(varTerms))
	}
	x := varTerms[c.varIdxs[0]]
	tail := canonNat{varIdxs: c.varIdxs[1:], constVal: c.constVal}
	tailTerm := tail.toTerm(varTerms)
	add := func(a, b kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.NatAdd), a, b) }
	succ := func(a kernel.Term) kernel.Term { return kernel.App(kernel.Const(opsem.NatSucc), a) }

	// Step 1: succ (x + tail) = x + succ tail  (via symm (add_succ x tail))
	p1 := symmNatTerm(add(x, succ(tailTerm)), succ(add(x, tailTerm)),
		Apps(kernel.Const(autoNatAddSucc), x, tailTerm))
	// Step 2: succ tail = tail'
	tailRes, pTail := pushSuccCanon(tail, varTerms)
	p2 := congrAddLeft(x, succ(tailTerm), tailRes.toTerm(varTerms), pTail)
	return res, transNatTerm(succ(add(x, tailTerm)), add(x, succ(tailTerm)), add(x, tailRes.toTerm(varTerms)), p1, p2)
}

// insertVarCanon proves Eq Nat (Nat.add varTerms[vIdx] c.toTerm()) (inserted).toTerm().
func insertVarCanon(vIdx int, c canonNat, varTerms []kernel.Term) (canonNat, kernel.Term) {
	x := varTerms[vIdx]
	add := func(a, b kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.NatAdd), a, b) }

	if len(c.varIdxs) == 0 || vIdx <= c.varIdxs[0] {
		out := canonNat{
			varIdxs:  append([]int{vIdx}, c.varIdxs...),
			constVal: c.constVal,
		}
		return out, reflNatTerm(out.toTerm(varTerms))
	}
	yIdx := c.varIdxs[0]
	y := varTerms[yIdx]
	rest := canonNat{varIdxs: c.varIdxs[1:], constVal: c.constVal}
	restTerm := rest.toTerm(varTerms)

	// x + (y + rest) = (x + y) + rest = (y + x) + rest = y + (x + rest) = y + insert(x, rest)
	t0 := add(x, add(y, restTerm))
	t1 := add(add(x, y), restTerm)
	t2 := add(add(y, x), restTerm)
	t3 := add(y, add(x, restTerm))

	p01 := symmNatTerm(t1, t0, Apps(kernel.Const(autoNatAddAssoc), x, y, restTerm))
	p12 := congrAddRight(add(x, y), add(y, x), restTerm, Apps(kernel.Const(autoNatAddComm), x, y))
	p23 := Apps(kernel.Const(autoNatAddAssoc), y, x, restTerm)

	insRest, pIns := insertVarCanon(vIdx, rest, varTerms)
	t4 := add(y, insRest.toTerm(varTerms))
	p34 := congrAddLeft(y, add(x, restTerm), insRest.toTerm(varTerms), pIns)

	p02 := transNatTerm(t0, t1, t2, p01, p12)
	p03 := transNatTerm(t0, t2, t3, p02, p23)
	p04 := transNatTerm(t0, t3, t4, p03, p34)

	out := canonNat{
		varIdxs:  append([]int{yIdx}, insRest.varIdxs...),
		constVal: insRest.constVal,
	}
	return out, p04
}

// mergeCanon proves Eq Nat (Nat.add c1.toTerm() c2.toTerm()) merged.toTerm().
func mergeCanon(c1, c2 canonNat, varTerms []kernel.Term) (canonNat, kernel.Term) {
	add := func(a, b kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.NatAdd), a, b) }
	succ := func(a kernel.Term) kernel.Term { return kernel.App(kernel.Const(opsem.NatSucc), a) }

	if len(c1.varIdxs) == 0 {
		if c1.constVal == 0 {
			// Nat.add 0 c2 =def= c2
			return c2, reflNatTerm(c2.toTerm(varTerms))
		}
		// Nat.add (succ (k-1)) c2 =def= succ (Nat.add (k-1) c2)
		sub := canonNat{constVal: c1.constVal - 1}
		mSub, pSub := mergeCanon(sub, c2, varTerms)
		// succ (add (k-1) c2) = succ mSub
		p1 := congrSucc(add(sub.toTerm(varTerms), c2.toTerm(varTerms)), mSub.toTerm(varTerms), pSub)
		res, p2 := pushSuccCanon(mSub, varTerms)
		return res, transNatTerm(
			succ(add(sub.toTerm(varTerms), c2.toTerm(varTerms))),
			succ(mSub.toTerm(varTerms)),
			res.toTerm(varTerms),
			p1, p2,
		)
	}

	// c1 = x + rest
	xIdx := c1.varIdxs[0]
	x := varTerms[xIdx]
	rest := canonNat{varIdxs: c1.varIdxs[1:], constVal: c1.constVal}
	restTerm := rest.toTerm(varTerms)
	c2Term := c2.toTerm(varTerms)

	// (x + rest) + c2 = x + (rest + c2) = x + merge(rest, c2) = insert(x, merge(rest, c2))
	t0 := add(add(x, restTerm), c2Term)
	t1 := add(x, add(restTerm, c2Term))
	p01 := Apps(kernel.Const(autoNatAddAssoc), x, restTerm, c2Term)

	mRest, pRest := mergeCanon(rest, c2, varTerms)
	t2 := add(x, mRest.toTerm(varTerms))
	p12 := congrAddLeft(x, add(restTerm, c2Term), mRest.toTerm(varTerms), pRest)

	res, pIns := insertVarCanon(xIdx, mRest, varTerms)
	t3 := res.toTerm(varTerms)

	p02 := transNatTerm(t0, t1, t2, p01, p12)
	return res, transNatTerm(t0, t2, t3, p02, pIns)
}

// normalizeNatTerm normalizes any Nat term built from Nat.zero, Nat.succ, Nat.add,
// and varTerms into its canonical form, returning (canon, proof : Eq Nat t canon.toTerm()).
func normalizeNatTerm(t kernel.Term, varTerms []kernel.Term, varKeyToIdx map[string]int) (canonNat, kernel.Term, error) {
	if idx, ok := varKeyToIdx[TermKey(t)]; ok {
		c := canonNat{varIdxs: []int{idx}, constVal: 0}
		// Eq Nat x (Nat.add x 0) = symm (add_zero x)
		pf := symmNatTerm(c.toTerm(varTerms), t, kernel.App(kernel.Const(autoNatAddZero), t))
		return c, pf, nil
	}
	if ct, ok := t.(kernel.ConstTerm); ok && ct.Name == opsem.NatZero {
		c := canonNat{constVal: 0}
		return c, reflNatTerm(t), nil
	}
	head, args := AppSpine(t)
	if ct, ok := head.(kernel.ConstTerm); ok {
		switch ct.Name {
		case opsem.NatSucc:
			if len(args) == 1 {
				cu, pu, err := normalizeNatTerm(args[0], varTerms, varKeyToIdx)
				if err != nil {
					return canonNat{}, nil, err
				}
				succ := func(a kernel.Term) kernel.Term { return kernel.App(kernel.Const(opsem.NatSucc), a) }
				p1 := congrSucc(args[0], cu.toTerm(varTerms), pu)
				res, p2 := pushSuccCanon(cu, varTerms)
				return res, transNatTerm(t, succ(cu.toTerm(varTerms)), res.toTerm(varTerms), p1, p2), nil
			}
		case opsem.NatAdd:
			if len(args) == 2 {
				cu, pu, err := normalizeNatTerm(args[0], varTerms, varKeyToIdx)
				if err != nil {
					return canonNat{}, nil, err
				}
				cv, pv, err := normalizeNatTerm(args[1], varTerms, varKeyToIdx)
				if err != nil {
					return canonNat{}, nil, err
				}
				add := func(a, b kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.NatAdd), a, b) }
				p1 := congrAddBoth(args[0], cu.toTerm(varTerms), args[1], cv.toTerm(varTerms), pu, pv)
				res, p2 := mergeCanon(cu, cv, varTerms)
				return res, transNatTerm(t, add(cu.toTerm(varTerms), cv.toTerm(varTerms)), res.toTerm(varTerms), p1, p2), nil
			}
		}
	}
	return canonNat{}, nil, fmt.Errorf("auto/lia: unsupported Nat term for normalization: %s", t)
}

// proveNatEqByNorm proves Eq Nat t1 t2 when t1 and t2 have identical canonical forms.
func proveNatEqByNorm(t1, t2 kernel.Term, varTerms []kernel.Term, varKeyToIdx map[string]int) (kernel.Term, error) {
	c1, p1, err := normalizeNatTerm(t1, varTerms, varKeyToIdx)
	if err != nil {
		return nil, err
	}
	c2, p2, err := normalizeNatTerm(t2, varTerms, varKeyToIdx)
	if err != nil {
		return nil, err
	}
	if c1.constVal != c2.constVal || !slices.Equal(c1.varIdxs, c2.varIdxs) {
		return nil, fmt.Errorf("auto/lia: terms not linearly equivalent (%v+%d vs %v+%d)", c1.varIdxs, c1.constVal, c2.varIdxs, c2.constVal)
	}
	ct := c1.toTerm(varTerms)
	return transNatTerm(t1, ct, t2, p1, symmNatTerm(t2, ct, p2)), nil
}

// -----------------------------------------------------------------------------
// Exact Rational Fourier-Motzkin Farkas Refutation Finder
// -----------------------------------------------------------------------------

// FarkasResult holds the result of FindFarkasRefutation.
// If Refuted is true, Multipliers holds non-negative integer Farkas multipliers
// for each input inequality such that their combination yields 0 <= -k (k >= 1).
// If Refuted is false, Counterexample holds a rational non-negative assignment
// satisfying all inequalities (each value as a *big.Rat).
type FarkasResult struct {
	Refuted        bool
	Multipliers    []int
	Counterexample map[string]*big.Rat
}

type fmRow struct {
	coeffs []*big.Rat // length n (for vars 0..n-1)
	rhs    *big.Rat   // sum coeffs[j]*x_j <= rhs
	mults  []*big.Rat // length m (non-negative combination of input inequalities)
}

func ratZero() *big.Rat      { return big.NewRat(0, 1) }
func ratFromInt(v int) *big.Rat { return big.NewRat(int64(v), 1) }

func cloneRow(r fmRow) fmRow {
	c := make([]*big.Rat, len(r.coeffs))
	for i, v := range r.coeffs {
		c[i] = new(big.Rat).Set(v)
	}
	m := make([]*big.Rat, len(r.mults))
	for i, v := range r.mults {
		m[i] = new(big.Rat).Set(v)
	}
	return fmRow{
		coeffs: c,
		rhs:    new(big.Rat).Set(r.rhs),
		mults:  m,
	}
}

func rowAllZeroCoeffs(r fmRow) bool {
	for _, c := range r.coeffs {
		if c.Sign() != 0 {
			return false
		}
	}
	return true
}

// scaleMultsToInts converts non-negative rational multipliers to minimal non-negative integers.
func scaleMultsToInts(mults []*big.Rat) ([]int, error) {
	lcmDen := big.NewInt(1)
	for _, r := range mults {
		if r.Sign() < 0 {
			return nil, fmt.Errorf("auto/lia: negative Farkas multiplier %v", r)
		}
		if r.Sign() == 0 {
			continue
		}
		d := r.Denom()
		g := new(big.Int).GCD(nil, nil, lcmDen, d)
		lcmDen.Mul(lcmDen, new(big.Int).Quo(d, g))
	}
	ints := make([]*big.Int, len(mults))
	var gcdNum *big.Int
	for i, r := range mults {
		if r.Sign() == 0 {
			ints[i] = big.NewInt(0)
			continue
		}
		val := new(big.Int).Mul(r.Num(), new(big.Int).Quo(lcmDen, r.Denom()))
		ints[i] = val
		if gcdNum == nil {
			gcdNum = new(big.Int).Set(val)
		} else {
			gcdNum.GCD(nil, nil, gcdNum, val)
		}
	}
	out := make([]int, len(mults))
	for i, v := range ints {
		if gcdNum != nil && gcdNum.Sign() > 0 {
			v = new(big.Int).Quo(v, gcdNum)
		}
		if !v.IsInt64() {
			return nil, fmt.Errorf("auto/lia: Farkas multiplier overflows int: %s", v.String())
		}
		out[i] = int(v.Int64())
	}
	return out, nil
}

// rowSignature returns a normalized key for deduplicating rows with proportional coefficients.
func rowSignature(r fmRow) string {
	// Find first non-zero coeff to normalize sign/magnitude.
	var scale *big.Rat
	for _, c := range r.coeffs {
		if c.Sign() != 0 {
			scale = new(big.Rat).Abs(c)
			break
		}
	}
	var sb strings.Builder
	for _, c := range r.coeffs {
		if scale != nil {
			q := new(big.Rat).Quo(c, scale)
			sb.WriteString(q.RatString())
		} else {
			sb.WriteByte('0')
		}
		sb.WriteByte(',')
	}
	sb.WriteByte('|')
	if scale != nil {
		sb.WriteString(new(big.Rat).Quo(r.rhs, scale).RatString())
	} else {
		sb.WriteString(r.rhs.RatString())
	}
	return sb.String()
}

// FindFarkasRefutation decides whether the system of Nat inequalities `ineqs`
// (with implicit non-negativity x_j >= 0 for all vars) is rationally unsatisfiable.
// If unsatisfiable, it returns non-negative integer Farkas multipliers.
// If satisfiable, it returns a concrete non-negative rational counterexample.
func FindFarkasRefutation(vars []string, ineqs []NatIneq) (*FarkasResult, error) {
	n := len(vars)
	m := len(ineqs)
	varIdx := make(map[string]int, n)
	for i, v := range vars {
		if _, dup := varIdx[v]; dup {
			return nil, fmt.Errorf("auto/lia: duplicate variable %q", v)
		}
		varIdx[v] = i
	}

	// Build initial rows:
	// - one row per input inequality: sum (LHS_j - RHS_j)*x_j <= RHS_c - LHS_c (- 1 if strict)
	// - one non-negativity row per variable: -x_j <= 0 (with all-zero mults)
	rows := make([]fmRow, 0, m+n)
	for i, in := range ineqs {
		if in.LHS.Const < 0 {
			return nil, fmt.Errorf("auto/lia: negative constant %d on LHS of inequality %d", in.LHS.Const, i)
		}
		if in.RHS.Const < 0 {
			return nil, fmt.Errorf("auto/lia: negative constant %d on RHS of inequality %d", in.RHS.Const, i)
		}
		coeffs := make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			coeffs[j] = ratZero()
		}
		lhsKeys := make([]string, 0, len(in.LHS.Coeffs))
		for v := range in.LHS.Coeffs {
			lhsKeys = append(lhsKeys, v)
		}
		sort.Strings(lhsKeys)
		for _, v := range lhsKeys {
			c := in.LHS.Coeffs[v]
			if c < 0 {
				return nil, fmt.Errorf("auto/lia: negative coefficient %d for variable %q on LHS of inequality %d", c, v, i)
			}
			if c == 0 {
				continue
			}
			idx, ok := varIdx[v]
			if !ok {
				return nil, fmt.Errorf("auto/lia: unknown variable %q in inequality %d", v, i)
			}
			coeffs[idx].Add(coeffs[idx], ratFromInt(c))
		}
		rhsKeys := make([]string, 0, len(in.RHS.Coeffs))
		for v := range in.RHS.Coeffs {
			rhsKeys = append(rhsKeys, v)
		}
		sort.Strings(rhsKeys)
		for _, v := range rhsKeys {
			c := in.RHS.Coeffs[v]
			if c < 0 {
				return nil, fmt.Errorf("auto/lia: negative coefficient %d for variable %q on RHS of inequality %d", c, v, i)
			}
			if c == 0 {
				continue
			}
			idx, ok := varIdx[v]
			if !ok {
				return nil, fmt.Errorf("auto/lia: unknown variable %q in inequality %d", v, i)
			}
			coeffs[idx].Sub(coeffs[idx], ratFromInt(c))
		}
		rhsVal := in.RHS.Const - in.LHS.Const
		if in.Strict {
			rhsVal--
		}
		mults := make([]*big.Rat, m)
		for k := 0; k < m; k++ {
			mults[k] = ratZero()
		}
		mults[i] = ratFromInt(1)

		r := fmRow{coeffs: coeffs, rhs: ratFromInt(rhsVal), mults: mults}
		if rowAllZeroCoeffs(r) {
			if r.rhs.Sign() < 0 {
				im, err := scaleMultsToInts(r.mults)
				if err != nil {
					return nil, err
				}
				return &FarkasResult{Refuted: true, Multipliers: im}, nil
			}
			continue // trivially true 0 <= c (c >= 0)
		}
		rows = append(rows, r)
	}
	for j := 0; j < n; j++ {
		coeffs := make([]*big.Rat, n)
		for k := 0; k < n; k++ {
			coeffs[k] = ratZero()
		}
		coeffs[j] = ratFromInt(-1)
		mults := make([]*big.Rat, m)
		for k := 0; k < m; k++ {
			mults[k] = ratZero()
		}
		rows = append(rows, fmRow{coeffs: coeffs, rhs: ratZero(), mults: mults})
	}

	// Save row snapshots at each elimination level for back-substitution if SAT.
	history := make([][]fmRow, n)

	for k := 0; k < n; k++ {
		history[k] = rows
		var pos, neg, zeroRows []fmRow
		for _, r := range rows {
			switch r.coeffs[k].Sign() {
			case 1:
				pos = append(pos, r)
			case -1:
				neg = append(neg, r)
			default:
				zeroRows = append(zeroRows, r)
			}
		}

		next := make([]fmRow, 0, len(zeroRows)+len(pos)*len(neg))
		seen := make(map[string]bool)
		addRow := func(r fmRow) (*FarkasResult, error) {
			if rowAllZeroCoeffs(r) {
				if r.rhs.Sign() < 0 {
					im, err := scaleMultsToInts(r.mults)
					if err != nil {
						return nil, err
					}
					return &FarkasResult{Refuted: true, Multipliers: im}, nil
				}
				return nil, nil
			}
			sig := rowSignature(r)
			if seen[sig] {
				return nil, nil
			}
			seen[sig] = true
			next = append(next, r)
			return nil, nil
		}

		for _, r := range zeroRows {
			if res, err := addRow(r); res != nil || err != nil {
				return res, err
			}
		}
		for _, p := range pos {
			cp := p.coeffs[k] // > 0
			for _, q := range neg {
				cq := new(big.Rat).Neg(q.coeffs[k]) // > 0
				// combined = cq * p + cp * q
				coeffs := make([]*big.Rat, n)
				for j := 0; j < n; j++ {
					t1 := new(big.Rat).Mul(cq, p.coeffs[j])
					t2 := new(big.Rat).Mul(cp, q.coeffs[j])
					coeffs[j] = t1.Add(t1, t2)
				}
				rhs := new(big.Rat).Add(
					new(big.Rat).Mul(cq, p.rhs),
					new(big.Rat).Mul(cp, q.rhs),
				)
				mults := make([]*big.Rat, m)
				for i := 0; i < m; i++ {
					t1 := new(big.Rat).Mul(cq, p.mults[i])
					t2 := new(big.Rat).Mul(cp, q.mults[i])
					mults[i] = t1.Add(t1, t2)
				}
				if res, err := addRow(fmRow{coeffs: coeffs, rhs: rhs, mults: mults}); res != nil || err != nil {
					return res, err
				}
			}
		}
		rows = next
	}

	// Check remaining constant rows.
	for _, r := range rows {
		if r.rhs.Sign() < 0 {
			im, err := scaleMultsToInts(r.mults)
			if err != nil {
				return nil, err
			}
			return &FarkasResult{Refuted: true, Multipliers: im}, nil
		}
	}

	// Satisfiable! Back-substitute from k = n-1 down to 0 to get a concrete witness.
	vals := make([]*big.Rat, n)
	for k := n - 1; k >= 0; k-- {
		var lo, hi *big.Rat
		for _, r := range history[k] {
			ck := r.coeffs[k]
			if ck.Sign() == 0 {
				continue
			}
			// ck * x_k <= rhs - sum_{j>k} coeffs[j]*vals[j]
			rem := new(big.Rat).Set(r.rhs)
			for j := k + 1; j < n; j++ {
				if r.coeffs[j].Sign() != 0 {
					rem.Sub(rem, new(big.Rat).Mul(r.coeffs[j], vals[j]))
				}
			}
			bound := new(big.Rat).Quo(rem, ck)
			if ck.Sign() > 0 {
				if hi == nil || bound.Cmp(hi) < 0 {
					hi = bound
				}
			} else {
				if lo == nil || bound.Cmp(lo) > 0 {
					lo = bound
				}
			}
		}
		if lo == nil {
			lo = ratZero()
		}
		if hi == nil {
			vals[k] = new(big.Rat).Set(lo)
		} else {
			// Pick lo if it's an integer, else hi if integer, else midpoint.
			if lo.IsInt() {
				vals[k] = new(big.Rat).Set(lo)
			} else if hi.IsInt() {
				vals[k] = new(big.Rat).Set(hi)
			} else {
				mid := new(big.Rat).Add(lo, hi)
				mid.Quo(mid, ratFromInt(2))
				vals[k] = mid
			}
		}
	}

	ce := make(map[string]*big.Rat, n)
	for i, v := range vars {
		ce[v] = vals[i]
	}
	return &FarkasResult{Refuted: false, Counterexample: ce}, nil
}

// -----------------------------------------------------------------------------
// Farkas -> DTT Proof Compiler
// -----------------------------------------------------------------------------

// natIneqTerms holds the encoded LHS, RHS (with Nat.succ applied to LHS if Strict),
// and proof term for an active inequality LHS_eff <= RHS_eff.
type natIneqHyp struct {
	lhs   kernel.Term
	rhs   kernel.Term
	proof kernel.Term
}

// scaleAndSumHyps combines hyps[i] * mults[i] using Auto.Nat.le_add_both, returning
// (sumLHS, sumRHS, proof : Nat.le sumLHS sumRHS).
func scaleAndSumHyps(hyps []natIneqHyp, mults []int) (kernel.Term, kernel.Term, kernel.Term) {
	add := func(a, b kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.NatAdd), a, b) }
	var curL, curR, curP kernel.Term
	first := true
	for i, k := range mults {
		for rep := 0; rep < k; rep++ {
			if first {
				curL, curR, curP = hyps[i].lhs, hyps[i].rhs, hyps[i].proof
				first = false
			} else {
				curP = Apps(kernel.Const(autoNatLeAddBoth), curL, curR, hyps[i].lhs, hyps[i].rhs, curP, hyps[i].proof)
				curL = add(curL, hyps[i].lhs)
				curR = add(curR, hyps[i].rhs)
			}
		}
	}
	if first {
		z := kernel.Const(opsem.NatZero)
		return z, z, kernel.App(kernel.Const(opsem.NatLeRefl), z)
	}
	return curL, curR, curP
}

// proveLeRefutation compiles a Farkas combination (sumL <= sumR where
// canon(sumL) >= canon(sumR) + 1 componentwise) into a DTT proof of False.
func proveLeRefutation(sumL, sumR, hSum kernel.Term, varTerms []kernel.Term, varKeyToIdx map[string]int) (kernel.Term, error) {
	cL, pL, err := normalizeNatTerm(sumL, varTerms, varKeyToIdx)
	if err != nil {
		return nil, err
	}
	cR, pR, err := normalizeNatTerm(sumR, varTerms, varKeyToIdx)
	if err != nil {
		return nil, err
	}

	// Count variable occurrences in cL and cR.
	n := len(varTerms)
	cntL := make([]int, n)
	cntR := make([]int, n)
	for _, idx := range cL.varIdxs {
		cntL[idx]++
	}
	for _, idx := range cR.varIdxs {
		cntR[idx]++
	}
	var diffVarIdxs []int
	for idx := 0; idx < n; idx++ {
		if cntL[idx] < cntR[idx] {
			return nil, fmt.Errorf("auto/lia: invalid Farkas refutation (var %d: %d < %d)", idx, cntL[idx], cntR[idx])
		}
		for rep := 0; rep < cntL[idx]-cntR[idx]; rep++ {
			diffVarIdxs = append(diffVarIdxs, idx)
		}
	}
	if cL.constVal <= cR.constVal {
		return nil, fmt.Errorf("auto/lia: invalid Farkas refutation (const %d <= %d)", cL.constVal, cR.constVal)
	}

	// Excess D such that (Nat.succ D) + cR == cL, where D = diffVars + (cL.constVal - cR.constVal - 1).
	natTy := kernel.Const(opsem.NatType)
	add := func(a, b kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.NatAdd), a, b) }
	succ := func(a kernel.Term) kernel.Term { return kernel.App(kernel.Const(opsem.NatSucc), a) }
	le := func(a, b kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.NatLe), a, b) }

	cLTerm := cL.toTerm(varTerms)
	cRTerm := cR.toTerm(varTerms)

	// Step 1: Transport hSum : sumL <= sumR to hCanon : cLTerm <= cRTerm.
	// Rewrite LHS via pL : sumL = cLTerm:
	predL := kernel.Lam("x", natTy, le(kernel.Var(0), Shift(sumR, 1, 0)))
	h1 := MkEqSubst(LevelOne, LevelZero, natTy, predL, sumL, cLTerm, pL, hSum)
	// Rewrite RHS via pR : sumR = cRTerm:
	predR := kernel.Lam("y", natTy, le(Shift(cLTerm, 1, 0), kernel.Var(0)))
	hCanon := MkEqSubst(LevelOne, LevelZero, natTy, predR, sumR, cRTerm, pR, h1)

	// Step 2: Build excess D and prove Nat.le (Nat.succ cRTerm) (Nat.add (Nat.succ D) cRTerm).
	// Wait: Nat.add D (Nat.succ cRTerm) has:
	//   Nat.le (Nat.succ cRTerm) (Nat.add D (Nat.succ cRTerm))  by Nat.le.addLeft D (Nat.succ cRTerm)!
	// And canon(Nat.add D (Nat.succ cRTerm)) == cL!
	dCanon := canonNat{varIdxs: diffVarIdxs, constVal: cL.constVal - cR.constVal - 1}
	dTerm := dCanon.toTerm(varTerms)
	dPlusSuccR := add(dTerm, succ(cRTerm))

	// hLeft : Nat.le (Nat.succ cRTerm) (Nat.add D (Nat.succ cRTerm))
	hLeft := Apps(kernel.Const(opsem.NatLeAddLeft), dTerm, succ(cRTerm))

	// Prove Eq Nat dPlusSuccR cLTerm via normalizeNatTerm!
	pEq, err := proveNatEqByNorm(dPlusSuccR, cLTerm, varTerms, varKeyToIdx)
	if err != nil {
		return nil, err
	}

	// Transport hLeft along pEq to get hSuccLeCL : Nat.le (Nat.succ cRTerm) cLTerm.
	predEq := kernel.Lam("z", natTy, le(Shift(succ(cRTerm), 1, 0), kernel.Var(0)))
	hSuccLeCL := MkEqSubst(LevelOne, LevelZero, natTy, predEq, dPlusSuccR, cLTerm, pEq, hLeft)

	// Combine hSuccLeCL and hCanon via le_trans to get Nat.le (Nat.succ cRTerm) cRTerm.
	hContra := Apps(kernel.Const(autoNatLeTrans), succ(cRTerm), cLTerm, cRTerm, hSuccLeCL, hCanon)

	// Apply not_succ_le_self cRTerm hContra : False!
	return Apps(kernel.Const(autoNatNotSuccLeSelf), cRTerm, hContra), nil
}

// proveLeDirect compiles a lambda_g = 1 Farkas combination directly into a
// constructive proof of goalL <= goalR using Auto.Nat.le_cancel_left (no le_dec needed).
func proveLeDirect(premL, premR, hPrem, goalL, goalR kernel.Term, varTerms []kernel.Term, varKeyToIdx map[string]int) (kernel.Term, error) {
	// We know canon(premL + goalR) >= canon(premR + goalL) componentwise!
	// Let D = (premL + goalR) - (premR + goalL) >= 0.
	// Then:
	//   premL + goalL <= premR + goalL       (by le_add_right_mono premL premR goalL hPrem)
	//                 <= (premR + goalL) + D (by Nat.le.addRight)
	//                 == premL + goalR       (by proveNatEqByNorm)
	// Cancel premL on the left via Auto.Nat.le_cancel_left -> goalL <= goalR!
	natTy := kernel.Const(opsem.NatType)
	add := func(a, b kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.NatAdd), a, b) }
	le := func(a, b kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.NatLe), a, b) }

	cBig, _, err := normalizeNatTerm(add(premL, goalR), varTerms, varKeyToIdx)
	if err != nil {
		return nil, err
	}
	cSmall, _, err := normalizeNatTerm(add(premR, goalL), varTerms, varKeyToIdx)
	if err != nil {
		return nil, err
	}

	n := len(varTerms)
	cntBig := make([]int, n)
	cntSmall := make([]int, n)
	for _, idx := range cBig.varIdxs {
		cntBig[idx]++
	}
	for _, idx := range cSmall.varIdxs {
		cntSmall[idx]++
	}
	var diffVarIdxs []int
	for idx := 0; idx < n; idx++ {
		if cntBig[idx] < cntSmall[idx] {
			return nil, fmt.Errorf("auto/lia: direct proof mismatch on var %d", idx)
		}
		for rep := 0; rep < cntBig[idx]-cntSmall[idx]; rep++ {
			diffVarIdxs = append(diffVarIdxs, idx)
		}
	}
	if cBig.constVal < cSmall.constVal {
		return nil, fmt.Errorf("auto/lia: direct proof mismatch on const (%d < %d)", cBig.constVal, cSmall.constVal)
	}

	dCanon := canonNat{varIdxs: diffVarIdxs, constVal: cBig.constVal - cSmall.constVal}
	dTerm := dCanon.toTerm(varTerms)

	// Step 1: premL + goalL <= premR + goalL
	h1 := Apps(kernel.Const(autoNatLeAddRightMono), premL, premR, goalL, hPrem)
	// Step 2: premR + goalL <= (premR + goalL) + D
	h2 := Apps(kernel.Const(opsem.NatLeAddRight), add(premR, goalL), dTerm)
	// Step 3: premL + goalL <= (premR + goalL) + D
	h3 := Apps(kernel.Const(autoNatLeTrans),
		add(premL, goalL), add(premR, goalL), add(add(premR, goalL), dTerm),
		h1, h2,
	)
	// Step 4: (premR + goalL) + D == premL + goalR
	pEq, err := proveNatEqByNorm(add(add(premR, goalL), dTerm), add(premL, goalR), varTerms, varKeyToIdx)
	if err != nil {
		return nil, err
	}
	pred := kernel.Lam("z", natTy, le(Shift(add(premL, goalL), 1, 0), kernel.Var(0)))
	h4 := MkEqSubst(LevelOne, LevelZero, natTy, pred, add(add(premR, goalL), dTerm), add(premL, goalR), pEq, h3)

	// Step 5: cancel premL on the left -> goalL <= goalR!
	return Apps(kernel.Const(autoNatLeCancelLeft), premL, goalL, goalR, h4), nil
}

// -----------------------------------------------------------------------------
// Public Entry Points: ProveNatLIA & ProveNatLIARefutation
// -----------------------------------------------------------------------------

// buildLIAContext constructs the binder layout for ∀ (v_0 ... v_{n-1} : Nat), P_0 -> ... -> P_{m-1} -> body.
// At the body depth (n + m), variable v_i is Var(n + m - 1 - i), and premise h_j is Var(m - 1 - j).
func buildLIABinders(vars []string, premises []NatIneq) (varMap map[string]kernel.Term, varTerms []kernel.Term, varKeyToIdx map[string]int, hyps []natIneqHyp) {
	n := len(vars)
	m := len(premises)
	varMap = make(map[string]kernel.Term, n)
	varTerms = make([]kernel.Term, n)
	varKeyToIdx = make(map[string]int, n)
	for i, v := range vars {
		t := kernel.Var(n + m - 1 - i)
		varMap[v] = t
		varTerms[i] = t
		varKeyToIdx[TermKey(t)] = i
	}
	hyps = make([]natIneqHyp, m)
	for j, p := range premises {
		lhs := EncodeLinearExpr(p.LHS, varMap)
		rhs := EncodeLinearExpr(p.RHS, varMap)
		if p.Strict {
			lhs = kernel.App(kernel.Const(opsem.NatSucc), lhs)
		}
		hyps[j] = natIneqHyp{
			lhs:   lhs,
			rhs:   rhs,
			proof: kernel.Var(m - 1 - j),
		}
	}
	return varMap, varTerms, varKeyToIdx, hyps
}

// wrapLIATelescope wraps propBody and proofBody in the ∀ vars, P_0 -> ... -> P_{m-1} -> ... telescope.
func wrapLIATelescope(vars []string, premises []NatIneq, propBody, proofBody kernel.Term) (kernel.Term, kernel.Term) {
	n := len(vars)
	m := len(premises)
	natTy := kernel.Const(opsem.NatType)

	// Build premise types at each binder depth (n + j).
	premTypes := make([]kernel.Term, m)
	for j, p := range premises {
		vm := make(map[string]kernel.Term, n)
		for i, v := range vars {
			vm[v] = kernel.Var(n + j - 1 - i)
		}
		premTypes[j] = EncodeNatIneq(p, vm)
	}

	curProp := propBody
	curProof := proofBody
	for j := m - 1; j >= 0; j-- {
		hName := fmt.Sprintf("h%d", j)
		curProp = kernel.Pi(hName, premTypes[j], curProp)
		curProof = kernel.Lam(hName, premTypes[j], curProof)
	}
	for i := n - 1; i >= 0; i-- {
		curProp = kernel.Pi(vars[i], natTy, curProp)
		curProof = kernel.Lam(vars[i], natTy, curProof)
	}
	return curProp, curProof
}

func formatCounterexample(ce map[string]*big.Rat, vars []string) string {
	parts := make([]string, 0, len(vars))
	for _, v := range vars {
		if r, ok := ce[v]; ok {
			parts = append(parts, fmt.Sprintf("%s=%s", v, r.RatString()))
		}
	}
	return strings.Join(parts, ", ")
}

// ProveNatLIARefutation proves ∀ (v_0 ... v_{n-1} : Nat), P_0 -> ... -> P_{m-1} -> False
// when the premises are inconsistent over Nat, returning a closed proposition and
// a zero-axiom DTT proof term verified by kernel.Check.
func ProveNatLIARefutation(env *kernel.Env, vars []string, premises []NatIneq) (prop kernel.Term, proof kernel.Term, err error) {
	if err := EnsureNatLIALemmasInEnv(env); err != nil {
		return nil, nil, err
	}
	res, err := FindFarkasRefutation(vars, premises)
	if err != nil {
		return nil, nil, err
	}
	if !res.Refuted {
		return nil, nil, fmt.Errorf("auto/lia: premises are satisfiable (counterexample: %s)", formatCounterexample(res.Counterexample, vars))
	}

	_, varTerms, varKeyToIdx, hyps := buildLIABinders(vars, premises)
	sumL, sumR, hSum := scaleAndSumHyps(hyps, res.Multipliers)
	bodyProof, err := proveLeRefutation(sumL, sumR, hSum, varTerms, varKeyToIdx)
	if err != nil {
		return nil, nil, err
	}

	prop, proof = wrapLIATelescope(vars, premises, MkFalse(), bodyProof)
	if env != nil {
		if _, err := env.Clone().Prove("_auto_lia_refute", prop, proof); err != nil {
			return nil, nil, fmt.Errorf("auto/lia: kernel rejected refutation proof: %w", err)
		}
	}
	return prop, proof, nil
}

// ProveNatLIA proves ∀ (v_0 ... v_{n-1} : Nat), P_0 -> ... -> P_{m-1} -> Goal
// by extracting a Farkas certificate and compiling it into a zero-axiom DTT proof term.
// Returns an error with a concrete counterexample if Goal does not follow from premises.
func ProveNatLIA(env *kernel.Env, vars []string, premises []NatIneq, goal NatIneq) (prop kernel.Term, proof kernel.Term, err error) {
	if err := EnsureNatLIALemmasInEnv(env); err != nil {
		return nil, nil, err
	}

	// Negated goal:
	//   If goal is LHS <= RHS, negation is RHS < LHS (i.e. RHS + 1 <= LHS).
	//   If goal is LHS < RHS (LHS + 1 <= RHS), negation is RHS <= LHS.
	negGoal := NatIneq{
		LHS:    goal.RHS,
		RHS:    goal.LHS,
		Strict: !goal.Strict,
	}
	allIneqs := make([]NatIneq, len(premises)+1)
	copy(allIneqs, premises)
	allIneqs[len(premises)] = negGoal

	res, err := FindFarkasRefutation(vars, allIneqs)
	if err != nil {
		return nil, nil, err
	}
	if !res.Refuted {
		return nil, nil, fmt.Errorf("auto/lia: goal does not follow from premises (counterexample: %s)", formatCounterexample(res.Counterexample, vars))
	}

	varMap, varTerms, varKeyToIdx, hyps := buildLIABinders(vars, premises)
	goalProp := EncodeNatIneq(goal, varMap)
	goalL := EncodeLinearExpr(goal.LHS, varMap)
	goalR := EncodeLinearExpr(goal.RHS, varMap)
	if goal.Strict {
		goalL = kernel.App(kernel.Const(opsem.NatSucc), goalL)
	}

	m := len(premises)
	premMults := res.Multipliers[:m]
	goalMult := res.Multipliers[m]

	var bodyProof kernel.Term
	switch {
	case goalMult == 0:
		// Premises themselves are inconsistent!
		sumL, sumR, hSum := scaleAndSumHyps(hyps, premMults)
		hFalse, err := proveLeRefutation(sumL, sumR, hSum, varTerms, varKeyToIdx)
		if err != nil {
			return nil, nil, err
		}
		bodyProof = MkFalseRec(LevelZero, goalProp, hFalse)

	case goalMult == 1:
		// Direct constructive proof via le_add_right_mono + le_cancel_left!
		premL, premR, hPrem := scaleAndSumHyps(hyps, premMults)
		bodyProof, err = proveLeDirect(premL, premR, hPrem, goalL, goalR, varTerms, varKeyToIdx)
		if err != nil {
			return nil, nil, err
		}

	default:
		// General integer Farkas multiplier goalMult >= 2:
		// Use constructive Auto.Nat.le_dec goalL goalR : Or (goalL <= goalR) (succ goalR <= goalL).
		succGoalR := kernel.App(kernel.Const(opsem.NatSucc), goalR)
		leGoal := Apps(kernel.Const(opsem.NatLe), goalL, goalR)
		leNeg := Apps(kernel.Const(opsem.NatLe), succGoalR, goalL)

		// Under the Or.inr binder (hneg : succ goalR <= goalL at Var(0)), shift everything by +1.
		shiftedVarTerms := make([]kernel.Term, len(varTerms))
		shiftedVarKeyToIdx := make(map[string]int, len(varTerms))
		for i, vt := range varTerms {
			sv := Shift(vt, 1, 0)
			shiftedVarTerms[i] = sv
			shiftedVarKeyToIdx[TermKey(sv)] = i
		}
		shiftedHyps := make([]natIneqHyp, m+1)
		for j, h := range hyps {
			shiftedHyps[j] = natIneqHyp{
				lhs:   Shift(h.lhs, 1, 0),
				rhs:   Shift(h.rhs, 1, 0),
				proof: Shift(h.proof, 1, 0),
			}
		}
		shiftedHyps[m] = natIneqHyp{
			lhs:   Shift(succGoalR, 1, 0),
			rhs:   Shift(goalL, 1, 0),
			proof: kernel.Var(0),
		}
		sumL, sumR, hSum := scaleAndSumHyps(shiftedHyps, res.Multipliers)
		hFalse, err := proveLeRefutation(sumL, sumR, hSum, shiftedVarTerms, shiftedVarKeyToIdx)
		if err != nil {
			return nil, nil, err
		}
		onLeft := kernel.Lam("hg", leGoal, kernel.Var(0))
		onRight := kernel.Lam("hneg", leNeg, MkFalseRec(LevelZero, Shift(leGoal, 1, 0), hFalse))
		bodyProof = MkOrRec(leGoal, leNeg, leGoal, onLeft, onRight, Apps(kernel.Const(autoNatLeDec), goalL, goalR))
	}

	prop, proof = wrapLIATelescope(vars, premises, goalProp, bodyProof)
	if env != nil {
		if _, err := env.Clone().Prove("_auto_lia_goal", prop, proof); err != nil {
			return nil, nil, fmt.Errorf("auto/lia: kernel rejected LIA proof: %w", err)
		}
	}
	return prop, proof, nil
}
