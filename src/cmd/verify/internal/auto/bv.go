// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package auto

import (
	"fmt"
	"strings"

	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/opsem"
)

// -----------------------------------------------------------------------------
// Fixed-Width BitVector AST & Proposition Types
// -----------------------------------------------------------------------------

// BVExprKind identifies the kind of a fixed-width bitvector expression.
type BVExprKind int

const (
	BVKindVar BVExprKind = iota
	BVKindConst
	BVKindAdd
	BVKindSub
	BVKindAnd
	BVKindOr
	BVKindXor
	BVKindNot
)

// BVExpr is an AST for fixed-width bitvector expressions over CoreGo.BitVec.
type BVExpr struct {
	Kind  BVExprKind
	Name  string
	Val   uint64
	Left  *BVExpr
	Right *BVExpr
}

func BVVar(name string) BVExpr  { return BVExpr{Kind: BVKindVar, Name: name} }
func BVConst(val uint64) BVExpr { return BVExpr{Kind: BVKindConst, Val: val} }
func BVAdd(a, b BVExpr) BVExpr  { return BVExpr{Kind: BVKindAdd, Left: &a, Right: &b} }
func BVSub(a, b BVExpr) BVExpr  { return BVExpr{Kind: BVKindSub, Left: &a, Right: &b} }
func BVAnd(a, b BVExpr) BVExpr  { return BVExpr{Kind: BVKindAnd, Left: &a, Right: &b} }
func BVOr(a, b BVExpr) BVExpr   { return BVExpr{Kind: BVKindOr, Left: &a, Right: &b} }
func BVXor(a, b BVExpr) BVExpr  { return BVExpr{Kind: BVKindXor, Left: &a, Right: &b} }
func BVNot(a BVExpr) BVExpr     { return BVExpr{Kind: BVKindNot, Left: &a} }

// BVPropKind identifies the kind of a bitvector proposition.
type BVPropKind int

const (
	BVPropEq BVPropKind = iota
	BVPropNe
	BVPropNot
	BVPropAnd
	BVPropOr
	BVPropImplies
)

// BVProp represents a proposition over fixed-width bitvectors.
type BVProp struct {
	Kind  BVPropKind
	LHS   BVExpr
	RHS   BVExpr
	Sub   *BVProp
	Left  *BVProp
	Right *BVProp
}

func BVEq(a, b BVExpr) BVProp      { return BVProp{Kind: BVPropEq, LHS: a, RHS: b} }
func BVNe(a, b BVExpr) BVProp      { return BVProp{Kind: BVPropNe, LHS: a, RHS: b} }
func BVNotProp(p BVProp) BVProp    { return BVProp{Kind: BVPropNot, Sub: &p} }
func BVAndProp(a, b BVProp) BVProp { return BVProp{Kind: BVPropAnd, Left: &a, Right: &b} }
func BVOrProp(a, b BVProp) BVProp  { return BVProp{Kind: BVPropOr, Left: &a, Right: &b} }
func BVImplies(a, b BVProp) BVProp { return BVProp{Kind: BVPropImplies, Left: &a, Right: &b} }

// -----------------------------------------------------------------------------
// BitWidth & DTT Encoding Helpers
// -----------------------------------------------------------------------------

type bvWidthSpec struct {
	bits      int
	constName string
	mask      uint64
}

func parseBitWidth(width string) (bvWidthSpec, error) {
	switch width {
	case "w8", opsem.BitWidthW8:
		return bvWidthSpec{bits: 8, constName: opsem.BitWidthW8, mask: 0xff}, nil
	case "w16", opsem.BitWidthW16:
		return bvWidthSpec{bits: 16, constName: opsem.BitWidthW16, mask: 0xffff}, nil
	case "w32", opsem.BitWidthW32:
		return bvWidthSpec{bits: 32, constName: opsem.BitWidthW32, mask: 0xffffffff}, nil
	case "w64", opsem.BitWidthW64:
		return bvWidthSpec{bits: 64, constName: opsem.BitWidthW64, mask: ^uint64(0)}, nil
	default:
		return bvWidthSpec{}, fmt.Errorf("auto/bv: unsupported bit width %q (expected w8, w16, w32, w64)", width)
	}
}

func encodeBoolList(bits []kernel.Term) kernel.Term {
	boolTy := kernel.Const(opsem.BoolType)
	cur := kernel.App(kernel.Const(opsem.ListNil), boolTy)
	for i := len(bits) - 1; i >= 0; i-- {
		cur = Apps(kernel.Const(opsem.ListCons), boolTy, bits[i], cur)
	}
	return cur
}

// EncodeBVConst encodes a constant uint64 as a CoreGo.BitVec of the given width
// (LSB-first bit list matching opsem's CoreGo.bitsAddCarry).
func EncodeBVConst(width string, val uint64) (kernel.Term, error) {
	ws, err := parseBitWidth(width)
	if err != nil {
		return nil, err
	}
	bits := make([]kernel.Term, ws.bits)
	for i := 0; i < ws.bits; i++ {
		if (val>>uint(i))&1 == 1 {
			bits[i] = kernel.Const(opsem.BoolTrue)
		} else {
			bits[i] = kernel.Const(opsem.BoolFalse)
		}
	}
	return Apps(kernel.Const(opsem.BitVecMk), kernel.Const(ws.constName), encodeBoolList(bits)), nil
}

// EncodeBVExpr encodes a BVExpr into a CoreGo.BitVec DTT term using varMap.
func EncodeBVExpr(width string, e BVExpr, varMap map[string]kernel.Term) (kernel.Term, error) {
	switch e.Kind {
	case BVKindVar:
		t, ok := varMap[e.Name]
		if !ok {
			return nil, fmt.Errorf("auto/bv: variable %q missing from varMap", e.Name)
		}
		return t, nil
	case BVKindConst:
		return EncodeBVConst(width, e.Val)
	case BVKindNot:
		a, err := EncodeBVExpr(width, *e.Left, varMap)
		if err != nil {
			return nil, err
		}
		return kernel.App(kernel.Const(opsem.BVNot), a), nil
	case BVKindAdd, BVKindSub, BVKindAnd, BVKindOr, BVKindXor:
		a, err := EncodeBVExpr(width, *e.Left, varMap)
		if err != nil {
			return nil, err
		}
		b, err := EncodeBVExpr(width, *e.Right, varMap)
		if err != nil {
			return nil, err
		}
		var op string
		switch e.Kind {
		case BVKindAdd:
			op = opsem.BVAdd
		case BVKindSub:
			op = opsem.BVSub
		case BVKindAnd:
			op = opsem.BVAnd
		case BVKindOr:
			op = opsem.BVOr
		case BVKindXor:
			op = opsem.BVXor
		}
		return Apps(kernel.Const(op), a, b), nil
	default:
		return nil, fmt.Errorf("auto/bv: unknown BVExprKind %d", e.Kind)
	}
}

// EncodeBVProp encodes a BVProp into a DTT Prop using varMap.
func EncodeBVProp(width string, p BVProp, varMap map[string]kernel.Term) (kernel.Term, error) {
	bvTy := kernel.Const(opsem.BitVecType)
	switch p.Kind {
	case BVPropEq:
		l, err := EncodeBVExpr(width, p.LHS, varMap)
		if err != nil {
			return nil, err
		}
		r, err := EncodeBVExpr(width, p.RHS, varMap)
		if err != nil {
			return nil, err
		}
		return MkEq(LevelOne, bvTy, l, r), nil
	case BVPropNe:
		l, err := EncodeBVExpr(width, p.LHS, varMap)
		if err != nil {
			return nil, err
		}
		r, err := EncodeBVExpr(width, p.RHS, varMap)
		if err != nil {
			return nil, err
		}
		return MkNot(MkEq(LevelOne, bvTy, l, r)), nil
	case BVPropNot:
		sub, err := EncodeBVProp(width, *p.Sub, varMap)
		if err != nil {
			return nil, err
		}
		return MkNot(sub), nil
	case BVPropAnd:
		l, err := EncodeBVProp(width, *p.Left, varMap)
		if err != nil {
			return nil, err
		}
		r, err := EncodeBVProp(width, *p.Right, varMap)
		if err != nil {
			return nil, err
		}
		return MkAnd(l, r), nil
	case BVPropOr:
		l, err := EncodeBVProp(width, *p.Left, varMap)
		if err != nil {
			return nil, err
		}
		r, err := EncodeBVProp(width, *p.Right, varMap)
		if err != nil {
			return nil, err
		}
		return MkOr(l, r), nil
	case BVPropImplies:
		l, err := EncodeBVProp(width, *p.Left, varMap)
		if err != nil {
			return nil, err
		}
		r, err := EncodeBVProp(width, *p.Right, varMap)
		if err != nil {
			return nil, err
		}
		return kernel.Arrow(l, r), nil
	default:
		return nil, fmt.Errorf("auto/bv: unknown BVPropKind %d", p.Kind)
	}
}

func evalBVExprGround(ws bvWidthSpec, e BVExpr, env map[string]uint64) (uint64, error) {
	switch e.Kind {
	case BVKindVar:
		v, ok := env[e.Name]
		if !ok {
			return 0, fmt.Errorf("auto/bv: unbound variable %q in ground evaluation", e.Name)
		}
		return v & ws.mask, nil
	case BVKindConst:
		return e.Val & ws.mask, nil
	case BVKindNot:
		a, err := evalBVExprGround(ws, *e.Left, env)
		if err != nil {
			return 0, err
		}
		return (^a) & ws.mask, nil
	case BVKindAdd:
		a, err := evalBVExprGround(ws, *e.Left, env)
		if err != nil {
			return 0, err
		}
		b, err := evalBVExprGround(ws, *e.Right, env)
		if err != nil {
			return 0, err
		}
		return (a + b) & ws.mask, nil
	case BVKindSub:
		a, err := evalBVExprGround(ws, *e.Left, env)
		if err != nil {
			return 0, err
		}
		b, err := evalBVExprGround(ws, *e.Right, env)
		if err != nil {
			return 0, err
		}
		return (a - b) & ws.mask, nil
	case BVKindAnd:
		a, err := evalBVExprGround(ws, *e.Left, env)
		if err != nil {
			return 0, err
		}
		b, err := evalBVExprGround(ws, *e.Right, env)
		if err != nil {
			return 0, err
		}
		return (a & b) & ws.mask, nil
	case BVKindOr:
		a, err := evalBVExprGround(ws, *e.Left, env)
		if err != nil {
			return 0, err
		}
		b, err := evalBVExprGround(ws, *e.Right, env)
		if err != nil {
			return 0, err
		}
		return (a | b) & ws.mask, nil
	case BVKindXor:
		a, err := evalBVExprGround(ws, *e.Left, env)
		if err != nil {
			return 0, err
		}
		b, err := evalBVExprGround(ws, *e.Right, env)
		if err != nil {
			return 0, err
		}
		return (a ^ b) & ws.mask, nil
	default:
		return 0, fmt.Errorf("auto/bv: unknown BVExprKind %d", e.Kind)
	}
}

// -----------------------------------------------------------------------------
// Zero-Axiom Helper Lemmas for Opaque-Gate Tseitin Clauses & List/BitVec Congruence
// -----------------------------------------------------------------------------

const (
	autoBoolFalseNeTrue = "Auto.Bool.false_ne_true"
	autoBoolFalseEqC    = "Auto.Bool.false_eq_c"
	autoBoolNotEqC1     = "Auto.Bool.not_eq_c1"
	autoBoolNotEqC2     = "Auto.Bool.not_eq_c2"
	autoBoolAndEqC1     = "Auto.Bool.and_eq_c1"
	autoBoolAndEqC2     = "Auto.Bool.and_eq_c2"
	autoBoolAndEqC3     = "Auto.Bool.and_eq_c3"
	autoBoolOrEqC1      = "Auto.Bool.or_eq_c1"
	autoBoolOrEqC2      = "Auto.Bool.or_eq_c2"
	autoBoolOrEqC3      = "Auto.Bool.or_eq_c3"
	autoBoolXorEqC1     = "Auto.Bool.xor_eq_c1"
	autoBoolXorEqC2     = "Auto.Bool.xor_eq_c2"
	autoBoolXorEqC3     = "Auto.Bool.xor_eq_c3"
	autoBoolXorEqC4     = "Auto.Bool.xor_eq_c4"
	autoBoolFSumEqC1    = "Auto.Bool.fsum_eq_c1"
	autoBoolFSumEqC2    = "Auto.Bool.fsum_eq_c2"
	autoBoolFSumEqC3    = "Auto.Bool.fsum_eq_c3"
	autoBoolFSumEqC4    = "Auto.Bool.fsum_eq_c4"
	autoBoolFSumEqC5    = "Auto.Bool.fsum_eq_c5"
	autoBoolFSumEqC6    = "Auto.Bool.fsum_eq_c6"
	autoBoolFSumEqC7    = "Auto.Bool.fsum_eq_c7"
	autoBoolFSumEqC8    = "Auto.Bool.fsum_eq_c8"
	autoBoolFCarryEqC1  = "Auto.Bool.fcarry_eq_c1"
	autoBoolFCarryEqC2  = "Auto.Bool.fcarry_eq_c2"
	autoBoolFCarryEqC3  = "Auto.Bool.fcarry_eq_c3"
	autoBoolFCarryEqC4  = "Auto.Bool.fcarry_eq_c4"
	autoBoolFCarryEqC5  = "Auto.Bool.fcarry_eq_c5"
	autoBoolFCarryEqC6  = "Auto.Bool.fcarry_eq_c6"
	autoBoolNeC1        = "Auto.Bool.ne_c1"
	autoBoolNeC2        = "Auto.Bool.ne_c2"
	autoBoolEqC1        = "Auto.Bool.eq_c1"
	autoBoolEqC2        = "Auto.Bool.eq_c2"
	autoBoolEqOfNotNe   = "Auto.Bool.eq_of_not_ne"
	autoBoolEqNotOfNe   = "Auto.Bool.eq_not_of_ne"
	autoBoolConsCongr   = "Auto.Bool.cons_congr"
	autoBoolListNth     = "Auto.Bool.list_nth"
	autoBVMkCongr       = "Auto.BV.mk_congr"
)

type bvLemmaDef struct {
	name string
	ty   kernel.Term
	val  kernel.Term
}

func bvLemmas() []bvLemmaDef {
	boolTy := kernel.Const(opsem.BoolType)
	bFalse := kernel.Const(opsem.BoolFalse)
	bTrue := kernel.Const(opsem.BoolTrue)
	bNot := func(x kernel.Term) kernel.Term { return kernel.App(kernel.Const(opsem.BoolNot), x) }
	bAnd := func(x, y kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.BoolAnd), x, y) }
	bOr := func(x, y kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.BoolOr), x, y) }
	bXor := func(x, y kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.BoolXor), x, y) }
	eqB := func(a, b kernel.Term) kernel.Term { return MkEq(LevelOne, boolTy, a, b) }
	reflB := func(a kernel.Term) kernel.Term { return MkEqRefl(LevelOne, boolTy, a) }
	isT := func(a kernel.Term) kernel.Term { return eqB(a, bTrue) }
	fNeT := kernel.Const(autoBoolFalseNeTrue)

	boolCases2 := func(propFn func(a, b kernel.Term) kernel.Term, ff, ft, tf, tt kernel.Term) (kernel.Term, kernel.Term) {
		ty := kernel.Pi("a", boolTy, kernel.Pi("b", boolTy, propFn(kernel.Var(1), kernel.Var(0))))
		val := kernel.Lam("a", boolTy, kernel.Lam("b", boolTy,
			Apps(kernel.Const(opsem.BoolRec, LevelZero),
				kernel.Lam("x", boolTy, propFn(kernel.Var(0), kernel.Var(1))),
				Apps(kernel.Const(opsem.BoolRec, LevelZero),
					kernel.Lam("y", boolTy, propFn(bFalse, kernel.Var(0))),
					ff, ft, kernel.Var(0),
				),
				Apps(kernel.Const(opsem.BoolRec, LevelZero),
					kernel.Lam("y", boolTy, propFn(bTrue, kernel.Var(0))),
					tf, tt, kernel.Var(0),
				),
				kernel.Var(1),
			),
		))
		return ty, val
	}

	gateEq1 := func(op func(kernel.Term) kernel.Term, clauseFn func(g, a kernel.Term) kernel.Term, onFalse, onTrue kernel.Term) (kernel.Term, kernel.Term) {
		ty := kernel.Pi("g", boolTy, kernel.Pi("a", boolTy,
			kernel.Arrow(eqB(kernel.Var(1), op(kernel.Var(0))), clauseFn(kernel.Var(1), kernel.Var(0))),
		))
		inner := Apps(kernel.Const(opsem.BoolRec, LevelZero),
			kernel.Lam("x", boolTy, clauseFn(op(kernel.Var(0)), kernel.Var(0))),
			onFalse, onTrue, kernel.Var(1),
		)
		pred := kernel.Lam("z", boolTy, clauseFn(kernel.Var(0), kernel.Var(2)))
		body := MkEqSubst(LevelOne, LevelZero, boolTy, pred,
			op(kernel.Var(1)), kernel.Var(2),
			MkEqSymm(LevelOne, boolTy, kernel.Var(2), op(kernel.Var(1)), kernel.Var(0)),
			inner,
		)
		val := kernel.Lam("g", boolTy, kernel.Lam("a", boolTy,
			kernel.Lam("hg", eqB(kernel.Var(1), op(kernel.Var(0))), body),
		))
		return ty, val
	}

	gateEq2 := func(op func(kernel.Term, kernel.Term) kernel.Term, clauseFn func(g, a, b kernel.Term) kernel.Term, ff, ft, tf, tt kernel.Term) (kernel.Term, kernel.Term) {
		ty := kernel.Pi("g", boolTy, kernel.Pi("a", boolTy, kernel.Pi("b", boolTy,
			kernel.Arrow(eqB(kernel.Var(2), op(kernel.Var(1), kernel.Var(0))), clauseFn(kernel.Var(2), kernel.Var(1), kernel.Var(0))),
		)))
		inner := Apps(kernel.Const(opsem.BoolRec, LevelZero),
			kernel.Lam("x", boolTy, clauseFn(op(kernel.Var(0), kernel.Var(2)), kernel.Var(0), kernel.Var(2))),
			Apps(kernel.Const(opsem.BoolRec, LevelZero),
				kernel.Lam("y", boolTy, clauseFn(op(bFalse, kernel.Var(0)), bFalse, kernel.Var(0))),
				ff, ft, kernel.Var(1),
			),
			Apps(kernel.Const(opsem.BoolRec, LevelZero),
				kernel.Lam("y", boolTy, clauseFn(op(bTrue, kernel.Var(0)), bTrue, kernel.Var(0))),
				tf, tt, kernel.Var(1),
			),
			kernel.Var(2),
		)
		pred := kernel.Lam("z", boolTy, clauseFn(kernel.Var(0), kernel.Var(3), kernel.Var(2)))
		body := MkEqSubst(LevelOne, LevelZero, boolTy, pred,
			op(kernel.Var(2), kernel.Var(1)), kernel.Var(3),
			MkEqSymm(LevelOne, boolTy, kernel.Var(3), op(kernel.Var(2), kernel.Var(1)), kernel.Var(0)),
			inner,
		)
		val := kernel.Lam("g", boolTy, kernel.Lam("a", boolTy, kernel.Lam("b", boolTy,
			kernel.Lam("hg", eqB(kernel.Var(2), op(kernel.Var(1), kernel.Var(0))), body),
		)))
		return ty, val
	}

	var defs []bvLemmaDef

	// 1. false_ne_true
	defs = append(defs, bvLemmaDef{
		name: autoBoolFalseNeTrue,
		ty:   MkNot(eqB(bFalse, bTrue)),
		val: kernel.Lam("h", eqB(bFalse, bTrue),
			MkEqSubst(LevelOne, LevelZero, boolTy,
				kernel.Lam("x", boolTy, Apps(kernel.Const(opsem.BoolRec, LevelOne),
					kernel.Lam("_", boolTy, PropSort), MkTrue(), MkFalse(), kernel.Var(0))),
				bFalse, bTrue, kernel.Var(0), MkTrueIntro(),
			),
		),
	})

	// 2. false_eq_c
	defs = append(defs, bvLemmaDef{
		name: autoBoolFalseEqC,
		ty:   kernel.Pi("g", boolTy, kernel.Arrow(eqB(kernel.Var(0), bFalse), MkNot(isT(kernel.Var(0))))),
		val: kernel.Lam("g", boolTy, kernel.Lam("hg", eqB(kernel.Var(0), bFalse),
			MkEqSubst(LevelOne, LevelZero, boolTy,
				kernel.Lam("z", boolTy, MkNot(isT(kernel.Var(0)))),
				bFalse, kernel.Var(1),
				MkEqSymm(LevelOne, boolTy, kernel.Var(1), bFalse, kernel.Var(0)),
				fNeT,
			),
		)),
	})

	// 3-4. not_eq_c1, not_eq_c2
	{
		cl := func(g, a kernel.Term) kernel.Term { return MkOr(isT(g), isT(a)) }
		ty, val := gateEq1(bNot, cl,
			MkOrInl(isT(bNot(bFalse)), isT(bFalse), reflB(bTrue)),
			MkOrInr(isT(bNot(bTrue)), isT(bTrue), reflB(bTrue)),
		)
		defs = append(defs, bvLemmaDef{name: autoBoolNotEqC1, ty: ty, val: val})
	}
	{
		cl := func(g, a kernel.Term) kernel.Term { return MkOr(MkNot(isT(g)), MkNot(isT(a))) }
		ty, val := gateEq1(bNot, cl,
			MkOrInr(MkNot(isT(bNot(bFalse))), MkNot(isT(bFalse)), fNeT),
			MkOrInl(MkNot(isT(bNot(bTrue))), MkNot(isT(bTrue)), fNeT),
		)
		defs = append(defs, bvLemmaDef{name: autoBoolNotEqC2, ty: ty, val: val})
	}

	// 5-7. and_eq_c1..c3
	{
		cl := func(g, a, b kernel.Term) kernel.Term { return MkOr(MkNot(isT(g)), isT(a)) }
		ty, val := gateEq2(bAnd, cl,
			MkOrInl(MkNot(isT(bAnd(bFalse, bFalse))), isT(bFalse), fNeT),
			MkOrInl(MkNot(isT(bAnd(bFalse, bTrue))), isT(bFalse), fNeT),
			MkOrInr(MkNot(isT(bAnd(bTrue, bFalse))), isT(bTrue), reflB(bTrue)),
			MkOrInr(MkNot(isT(bAnd(bTrue, bTrue))), isT(bTrue), reflB(bTrue)),
		)
		defs = append(defs, bvLemmaDef{name: autoBoolAndEqC1, ty: ty, val: val})
	}
	{
		cl := func(g, a, b kernel.Term) kernel.Term { return MkOr(MkNot(isT(g)), isT(b)) }
		ty, val := gateEq2(bAnd, cl,
			MkOrInl(MkNot(isT(bAnd(bFalse, bFalse))), isT(bFalse), fNeT),
			MkOrInr(MkNot(isT(bAnd(bFalse, bTrue))), isT(bTrue), reflB(bTrue)),
			MkOrInl(MkNot(isT(bAnd(bTrue, bFalse))), isT(bFalse), fNeT),
			MkOrInr(MkNot(isT(bAnd(bTrue, bTrue))), isT(bTrue), reflB(bTrue)),
		)
		defs = append(defs, bvLemmaDef{name: autoBoolAndEqC2, ty: ty, val: val})
	}
	{
		cl := func(g, a, b kernel.Term) kernel.Term { return MkOr(MkNot(isT(a)), MkOr(MkNot(isT(b)), isT(g))) }
		ty, val := gateEq2(bAnd, cl,
			MkOrInl(MkNot(isT(bFalse)), MkOr(MkNot(isT(bFalse)), isT(bAnd(bFalse, bFalse))), fNeT),
			MkOrInl(MkNot(isT(bFalse)), MkOr(MkNot(isT(bTrue)), isT(bAnd(bFalse, bTrue))), fNeT),
			MkOrInr(MkNot(isT(bTrue)), MkOr(MkNot(isT(bFalse)), isT(bAnd(bTrue, bFalse))),
				MkOrInl(MkNot(isT(bFalse)), isT(bAnd(bTrue, bFalse)), fNeT)),
			MkOrInr(MkNot(isT(bTrue)), MkOr(MkNot(isT(bTrue)), isT(bAnd(bTrue, bTrue))),
				MkOrInr(MkNot(isT(bTrue)), isT(bAnd(bTrue, bTrue)), reflB(bTrue))),
		)
		defs = append(defs, bvLemmaDef{name: autoBoolAndEqC3, ty: ty, val: val})
	}

	// 8-10. or_eq_c1..c3
	{
		cl := func(g, a, b kernel.Term) kernel.Term { return MkOr(isT(g), MkNot(isT(a))) }
		ty, val := gateEq2(bOr, cl,
			MkOrInr(isT(bOr(bFalse, bFalse)), MkNot(isT(bFalse)), fNeT),
			MkOrInr(isT(bOr(bFalse, bTrue)), MkNot(isT(bFalse)), fNeT),
			MkOrInl(isT(bOr(bTrue, bFalse)), MkNot(isT(bTrue)), reflB(bTrue)),
			MkOrInl(isT(bOr(bTrue, bTrue)), MkNot(isT(bTrue)), reflB(bTrue)),
		)
		defs = append(defs, bvLemmaDef{name: autoBoolOrEqC1, ty: ty, val: val})
	}
	{
		cl := func(g, a, b kernel.Term) kernel.Term { return MkOr(isT(g), MkNot(isT(b))) }
		ty, val := gateEq2(bOr, cl,
			MkOrInr(isT(bOr(bFalse, bFalse)), MkNot(isT(bFalse)), fNeT),
			MkOrInl(isT(bOr(bFalse, bTrue)), MkNot(isT(bTrue)), reflB(bTrue)),
			MkOrInr(isT(bOr(bTrue, bFalse)), MkNot(isT(bFalse)), fNeT),
			MkOrInl(isT(bOr(bTrue, bTrue)), MkNot(isT(bTrue)), reflB(bTrue)),
		)
		defs = append(defs, bvLemmaDef{name: autoBoolOrEqC2, ty: ty, val: val})
	}
	{
		cl := func(g, a, b kernel.Term) kernel.Term { return MkOr(MkNot(isT(g)), MkOr(isT(a), isT(b))) }
		ty, val := gateEq2(bOr, cl,
			MkOrInl(MkNot(isT(bOr(bFalse, bFalse))), MkOr(isT(bFalse), isT(bFalse)), fNeT),
			MkOrInr(MkNot(isT(bOr(bFalse, bTrue))), MkOr(isT(bFalse), isT(bTrue)),
				MkOrInr(isT(bFalse), isT(bTrue), reflB(bTrue))),
			MkOrInr(MkNot(isT(bOr(bTrue, bFalse))), MkOr(isT(bTrue), isT(bFalse)),
				MkOrInl(isT(bTrue), isT(bFalse), reflB(bTrue))),
			MkOrInr(MkNot(isT(bOr(bTrue, bTrue))), MkOr(isT(bTrue), isT(bTrue)),
				MkOrInl(isT(bTrue), isT(bTrue), reflB(bTrue))),
		)
		defs = append(defs, bvLemmaDef{name: autoBoolOrEqC3, ty: ty, val: val})
	}

	// 11-14. xor_eq_c1..c4
	{
		cl := func(g, a, b kernel.Term) kernel.Term { return MkOr(MkNot(isT(g)), MkOr(isT(a), isT(b))) }
		ty, val := gateEq2(bXor, cl,
			MkOrInl(MkNot(isT(bXor(bFalse, bFalse))), MkOr(isT(bFalse), isT(bFalse)), fNeT),
			MkOrInr(MkNot(isT(bXor(bFalse, bTrue))), MkOr(isT(bFalse), isT(bTrue)),
				MkOrInr(isT(bFalse), isT(bTrue), reflB(bTrue))),
			MkOrInr(MkNot(isT(bXor(bTrue, bFalse))), MkOr(isT(bTrue), isT(bFalse)),
				MkOrInl(isT(bTrue), isT(bFalse), reflB(bTrue))),
			MkOrInl(MkNot(isT(bXor(bTrue, bTrue))), MkOr(isT(bTrue), isT(bTrue)), fNeT),
		)
		defs = append(defs, bvLemmaDef{name: autoBoolXorEqC1, ty: ty, val: val})
	}
	{
		cl := func(g, a, b kernel.Term) kernel.Term { return MkOr(MkNot(isT(g)), MkOr(MkNot(isT(a)), MkNot(isT(b)))) }
		ty, val := gateEq2(bXor, cl,
			MkOrInl(MkNot(isT(bXor(bFalse, bFalse))), MkOr(MkNot(isT(bFalse)), MkNot(isT(bFalse))), fNeT),
			MkOrInr(MkNot(isT(bXor(bFalse, bTrue))), MkOr(MkNot(isT(bFalse)), MkNot(isT(bTrue))),
				MkOrInl(MkNot(isT(bFalse)), MkNot(isT(bTrue)), fNeT)),
			MkOrInr(MkNot(isT(bXor(bTrue, bFalse))), MkOr(MkNot(isT(bTrue)), MkNot(isT(bFalse))),
				MkOrInr(MkNot(isT(bTrue)), MkNot(isT(bFalse)), fNeT)),
			MkOrInl(MkNot(isT(bXor(bTrue, bTrue))), MkOr(MkNot(isT(bTrue)), MkNot(isT(bTrue))), fNeT),
		)
		defs = append(defs, bvLemmaDef{name: autoBoolXorEqC2, ty: ty, val: val})
	}
	{
		cl := func(g, a, b kernel.Term) kernel.Term { return MkOr(isT(g), MkOr(MkNot(isT(a)), isT(b))) }
		ty, val := gateEq2(bXor, cl,
			MkOrInr(isT(bXor(bFalse, bFalse)), MkOr(MkNot(isT(bFalse)), isT(bFalse)),
				MkOrInl(MkNot(isT(bFalse)), isT(bFalse), fNeT)),
			MkOrInl(isT(bXor(bFalse, bTrue)), MkOr(MkNot(isT(bFalse)), isT(bTrue)), reflB(bTrue)),
			MkOrInl(isT(bXor(bTrue, bFalse)), MkOr(MkNot(isT(bTrue)), isT(bFalse)), reflB(bTrue)),
			MkOrInr(isT(bXor(bTrue, bTrue)), MkOr(MkNot(isT(bTrue)), isT(bTrue)),
				MkOrInr(MkNot(isT(bTrue)), isT(bTrue), reflB(bTrue))),
		)
		defs = append(defs, bvLemmaDef{name: autoBoolXorEqC3, ty: ty, val: val})
	}
	{
		cl := func(g, a, b kernel.Term) kernel.Term { return MkOr(isT(g), MkOr(isT(a), MkNot(isT(b)))) }
		ty, val := gateEq2(bXor, cl,
			MkOrInr(isT(bXor(bFalse, bFalse)), MkOr(isT(bFalse), MkNot(isT(bFalse))),
				MkOrInr(isT(bFalse), MkNot(isT(bFalse)), fNeT)),
			MkOrInl(isT(bXor(bFalse, bTrue)), MkOr(isT(bFalse), MkNot(isT(bTrue))), reflB(bTrue)),
			MkOrInl(isT(bXor(bTrue, bFalse)), MkOr(isT(bTrue), MkNot(isT(bFalse))), reflB(bTrue)),
			MkOrInr(isT(bXor(bTrue, bTrue)), MkOr(isT(bTrue), MkNot(isT(bTrue))),
				MkOrInl(isT(bTrue), MkNot(isT(bTrue)), reflB(bTrue))),
		)
		defs = append(defs, bvLemmaDef{name: autoBoolXorEqC4, ty: ty, val: val})
	}

	// 15-16. ne_c1, ne_c2
	{
		p := func(a, b kernel.Term) kernel.Term { return kernel.Arrow(MkNot(eqB(a, b)), MkOr(isT(a), isT(b))) }
		ty, val := boolCases2(p,
			kernel.Lam("h", MkNot(eqB(bFalse, bFalse)), MkFalseRec(LevelZero, MkOr(isT(bFalse), isT(bFalse)), kernel.App(kernel.Var(0), reflB(bFalse)))),
			kernel.Lam("_", MkNot(eqB(bFalse, bTrue)), MkOrInr(isT(bFalse), isT(bTrue), reflB(bTrue))),
			kernel.Lam("_", MkNot(eqB(bTrue, bFalse)), MkOrInl(isT(bTrue), isT(bFalse), reflB(bTrue))),
			kernel.Lam("_", MkNot(eqB(bTrue, bTrue)), MkOrInl(isT(bTrue), isT(bTrue), reflB(bTrue))),
		)
		defs = append(defs, bvLemmaDef{name: autoBoolNeC1, ty: ty, val: val})
	}
	{
		p := func(a, b kernel.Term) kernel.Term { return kernel.Arrow(MkNot(eqB(a, b)), MkOr(MkNot(isT(a)), MkNot(isT(b)))) }
		ty, val := boolCases2(p,
			kernel.Lam("_", MkNot(eqB(bFalse, bFalse)), MkOrInl(MkNot(isT(bFalse)), MkNot(isT(bFalse)), fNeT)),
			kernel.Lam("_", MkNot(eqB(bFalse, bTrue)), MkOrInl(MkNot(isT(bFalse)), MkNot(isT(bTrue)), fNeT)),
			kernel.Lam("_", MkNot(eqB(bTrue, bFalse)), MkOrInr(MkNot(isT(bTrue)), MkNot(isT(bFalse)), fNeT)),
			kernel.Lam("h", MkNot(eqB(bTrue, bTrue)), MkFalseRec(LevelZero, MkOr(MkNot(isT(bTrue)), MkNot(isT(bTrue))), kernel.App(kernel.Var(0), reflB(bTrue)))),
		)
		defs = append(defs, bvLemmaDef{name: autoBoolNeC2, ty: ty, val: val})
	}

	// 17-18. eq_c1, eq_c2
	{
		p := func(a, b kernel.Term) kernel.Term { return kernel.Arrow(eqB(a, b), MkOr(MkNot(isT(a)), isT(b))) }
		ty, val := boolCases2(p,
			kernel.Lam("_", eqB(bFalse, bFalse), MkOrInl(MkNot(isT(bFalse)), isT(bFalse), fNeT)),
			kernel.Lam("_", eqB(bFalse, bTrue), MkOrInr(MkNot(isT(bFalse)), isT(bTrue), reflB(bTrue))),
			kernel.Lam("h", eqB(bTrue, bFalse), MkFalseRec(LevelZero, MkOr(MkNot(isT(bTrue)), isT(bFalse)),
				kernel.App(fNeT, MkEqSymm(LevelOne, boolTy, bTrue, bFalse, kernel.Var(0))))),
			kernel.Lam("_", eqB(bTrue, bTrue), MkOrInr(MkNot(isT(bTrue)), isT(bTrue), reflB(bTrue))),
		)
		defs = append(defs, bvLemmaDef{name: autoBoolEqC1, ty: ty, val: val})
	}
	{
		p := func(a, b kernel.Term) kernel.Term { return kernel.Arrow(eqB(a, b), MkOr(isT(a), MkNot(isT(b)))) }
		ty, val := boolCases2(p,
			kernel.Lam("_", eqB(bFalse, bFalse), MkOrInr(isT(bFalse), MkNot(isT(bFalse)), fNeT)),
			kernel.Lam("h", eqB(bFalse, bTrue), MkFalseRec(LevelZero, MkOr(isT(bFalse), MkNot(isT(bTrue))),
				kernel.App(fNeT, kernel.Var(0)))),
			kernel.Lam("_", eqB(bTrue, bFalse), MkOrInl(isT(bTrue), MkNot(isT(bFalse)), reflB(bTrue))),
			kernel.Lam("_", eqB(bTrue, bTrue), MkOrInl(isT(bTrue), MkNot(isT(bTrue)), reflB(bTrue))),
		)
		defs = append(defs, bvLemmaDef{name: autoBoolEqC2, ty: ty, val: val})
	}

	// 19. eq_of_not_ne
	{
		p := func(a, b kernel.Term) kernel.Term { return kernel.Arrow(MkNot(MkNot(eqB(a, b))), eqB(a, b)) }
		ty, val := boolCases2(p,
			kernel.Lam("_", MkNot(MkNot(eqB(bFalse, bFalse))), reflB(bFalse)),
			kernel.Lam("hnn", MkNot(MkNot(eqB(bFalse, bTrue))), MkFalseRec(LevelZero, eqB(bFalse, bTrue), kernel.App(kernel.Var(0), fNeT))),
			kernel.Lam("hnn", MkNot(MkNot(eqB(bTrue, bFalse))), MkFalseRec(LevelZero, eqB(bTrue, bFalse),
				kernel.App(kernel.Var(0), kernel.Lam("h", eqB(bTrue, bFalse), kernel.App(fNeT, MkEqSymm(LevelOne, boolTy, bTrue, bFalse, kernel.Var(0))))))),
			kernel.Lam("_", MkNot(MkNot(eqB(bTrue, bTrue))), reflB(bTrue)),
		)
		defs = append(defs, bvLemmaDef{name: autoBoolEqOfNotNe, ty: ty, val: val})
	}

	// 19b. eq_not_of_ne : ∀ a b, Not (Eq Bool a b) -> Eq Bool a (Bool.not b)
	{
		p := func(a, b kernel.Term) kernel.Term { return kernel.Arrow(MkNot(eqB(a, b)), eqB(a, bNot(b))) }
		ty, val := boolCases2(p,
			kernel.Lam("h", MkNot(eqB(bFalse, bFalse)), MkFalseRec(LevelZero, eqB(bFalse, bNot(bFalse)), kernel.App(kernel.Var(0), reflB(bFalse)))),
			kernel.Lam("_", MkNot(eqB(bFalse, bTrue)), reflB(bFalse)),
			kernel.Lam("_", MkNot(eqB(bTrue, bFalse)), reflB(bTrue)),
			kernel.Lam("h", MkNot(eqB(bTrue, bTrue)), MkFalseRec(LevelZero, eqB(bTrue, bNot(bTrue)), kernel.App(kernel.Var(0), reflB(bTrue)))),
		)
		defs = append(defs, bvLemmaDef{name: autoBoolEqNotOfNe, ty: ty, val: val})
	}

	// 20. cons_congr
	{
		listBoolTy := kernel.App(kernel.Const(opsem.ListType), boolTy)
		consBool := kernel.App(kernel.Const(opsem.ListCons), boolTy)
		cons := func(h, t kernel.Term) kernel.Term { return Apps(consBool, h, t) }
		ty := kernel.Pi("h1", boolTy, kernel.Pi("h2", boolTy,
			kernel.Pi("t1", listBoolTy, kernel.Pi("t2", listBoolTy,
				kernel.Arrow(eqB(kernel.Var(3), kernel.Var(2)),
					kernel.Arrow(MkEq(LevelOne, listBoolTy, kernel.Var(1), kernel.Var(0)),
						MkEq(LevelOne, listBoolTy, cons(kernel.Var(3), kernel.Var(1)), cons(kernel.Var(2), kernel.Var(0))),
					),
				),
			)),
		))
		val := kernel.Lam("h1", boolTy, kernel.Lam("h2", boolTy,
			kernel.Lam("t1", listBoolTy, kernel.Lam("t2", listBoolTy,
				kernel.Lam("hh", eqB(kernel.Var(3), kernel.Var(2)),
					kernel.Lam("ht", MkEq(LevelOne, listBoolTy, kernel.Var(2), kernel.Var(1)),
						MkCongr(LevelOne, LevelOne, listBoolTy, listBoolTy,
							kernel.App(consBool, kernel.Var(5)),
							kernel.App(consBool, kernel.Var(4)),
							kernel.Var(3), kernel.Var(2),
							MkCongrArg(LevelOne, LevelOne, boolTy, kernel.Arrow(listBoolTy, listBoolTy),
								consBool, kernel.Var(5), kernel.Var(4), kernel.Var(1)),
							kernel.Var(0),
						),
					),
				),
			)),
		))
		defs = append(defs, bvLemmaDef{name: autoBoolConsCongr, ty: ty, val: val})
	}

	// 21. list_nth
	{
		natTy := kernel.Const(opsem.NatType)
		listBoolTy := kernel.App(kernel.Const(opsem.ListType), boolTy)
		ty := Arrows(natTy, listBoolTy, boolTy)
		val := kernel.Lam("n", natTy, Apps(kernel.Const(opsem.NatRec, LevelOne),
			kernel.Lam("_", natTy, kernel.Arrow(listBoolTy, boolTy)),
			kernel.Lam("xs", listBoolTy, Apps(kernel.Const(opsem.ListRec, LevelOne), boolTy,
				kernel.Lam("_", listBoolTy, boolTy),
				bFalse,
				kernel.Lam("h", boolTy, kernel.Lam("_t", listBoolTy, kernel.Lam("_ih", boolTy, kernel.Var(2)))),
				kernel.Var(0),
			)),
			kernel.Lam("_k", natTy, kernel.Lam("ih", kernel.Arrow(listBoolTy, boolTy),
				kernel.Lam("xs", listBoolTy, Apps(kernel.Const(opsem.ListRec, LevelOne), boolTy,
					kernel.Lam("_", listBoolTy, boolTy),
					bFalse,
					kernel.Lam("_h", boolTy, kernel.Lam("t", listBoolTy, kernel.Lam("_ihx", boolTy,
						kernel.App(kernel.Var(4), kernel.Var(1)),
					))),
					kernel.Var(0),
				)),
			)),
			kernel.Var(0),
		))
		defs = append(defs, bvLemmaDef{name: autoBoolListNth, ty: ty, val: val})
	}

	// 22. Auto.BV.mk_congr : ∀ (w : BitWidth) (l1 l2 : List Bool), Eq (List Bool) l1 l2 -> Eq BitVec (mk w l1) (mk w l2)
	// Using a named DeclDef keeps the inferred type clean (without retaining the List Bool equality proof inside an unreduced Eq.rec motive).
	{
		bwTy := kernel.Const(opsem.BitWidthType)
		bvTy := kernel.Const(opsem.BitVecType)
		listBoolTy := kernel.App(kernel.Const(opsem.ListType), boolTy)
		mkBV := func(w, l kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.BitVecMk), w, l) }
		ty := kernel.Pi("w", bwTy, kernel.Pi("l1", listBoolTy, kernel.Pi("l2", listBoolTy,
			kernel.Arrow(MkEq(LevelOne, listBoolTy, kernel.Var(1), kernel.Var(0)),
				MkEq(LevelOne, bvTy, mkBV(kernel.Var(2), kernel.Var(1)), mkBV(kernel.Var(2), kernel.Var(0))),
			),
		)))
		val := kernel.Lam("w", bwTy, kernel.Lam("l1", listBoolTy, kernel.Lam("l2", listBoolTy,
			kernel.Lam("h", MkEq(LevelOne, listBoolTy, kernel.Var(1), kernel.Var(0)),
				MkCongrArg(LevelOne, LevelOne, listBoolTy, bvTy,
					kernel.App(kernel.Const(opsem.BitVecMk), kernel.Var(3)),
					kernel.Var(2), kernel.Var(1), kernel.Var(0),
				),
			),
		)))
		defs = append(defs, bvLemmaDef{name: autoBVMkCongr, ty: ty, val: val})
	}

	// 23-36. 3-input fullSum and fullCarry Tseitin clause lemmas (cuts BVAdd/BVSub gate count by 2.5x!).
	// fullSum(x, y, c)   = Bool.xor (Bool.xor x y) c
	// fullCarry(x, y, c) = Bool.or (Bool.and x y) (Bool.and c (Bool.xor x y))
	{
		fullSumTerm := func(x, y, c kernel.Term) kernel.Term {
			return bXor(bXor(x, y), c)
		}
		fullCarryTerm := func(x, y, c kernel.Term) kernel.Term {
			return bOr(bAnd(x, y), bAnd(c, bXor(x, y)))
		}
		// lits uses 1=g, 2=x, 3=y, 4=c (positive: isT, negative: Not(isT)).
		buildClause3 := func(g, x, y, c kernel.Term, lits []int) kernel.Term {
			litTerm := func(lit int) kernel.Term {
				var v kernel.Term
				switch absInt(lit) {
				case 1:
					v = g
				case 2:
					v = x
				case 3:
					v = y
				case 4:
					v = c
				}
				if lit > 0 {
					return isT(v)
				}
				return MkNot(isT(v))
			}
			out := litTerm(lits[len(lits)-1])
			for i := len(lits) - 2; i >= 0; i-- {
				out = MkOr(litTerm(lits[i]), out)
			}
			return out
		}
		proveGroundClause3 := func(opTerm func(x, y, c kernel.Term) kernel.Term, evalOp func(x, y, c bool) bool, lits []int, bx, by, bc bool) kernel.Term {
			tx, ty, tc := bFalse, bFalse, bFalse
			if bx {
				tx = bTrue
			}
			if by {
				ty = bTrue
			}
			if bc {
				tc = bTrue
			}
			tg := opTerm(tx, ty, tc)
			bg := evalOp(bx, by, bc)
			vals := [5]bool{false, bg, bx, by, bc}
			// Find first satisfied literal.
			satIdx := -1
			for i, lit := range lits {
				v := vals[absInt(lit)]
				if (lit > 0 && v) || (lit < 0 && !v) {
					satIdx = i
					break
				}
			}
			var leaf kernel.Term
			if lits[satIdx] > 0 {
				leaf = reflB(bTrue)
			} else {
				leaf = fNeT
			}
			litTerm := func(lit int) kernel.Term {
				var v kernel.Term
				switch absInt(lit) {
				case 1:
					v = tg
				case 2:
					v = tx
				case 3:
					v = ty
				case 4:
					v = tc
				}
				if lit > 0 {
					return isT(v)
				}
				return MkNot(isT(v))
			}
			// Inject leaf at satIdx into right-associated Or.
			var cur kernel.Term
			if satIdx == len(lits)-1 {
				cur = leaf
			} else {
				rest := litTerm(lits[len(lits)-1])
				for i := len(lits) - 2; i > satIdx; i-- {
					rest = MkOr(litTerm(lits[i]), rest)
				}
				cur = MkOrInl(litTerm(lits[satIdx]), rest, leaf)
			}
			for i := satIdx - 1; i >= 0; i-- {
				rest := litTerm(lits[len(lits)-1])
				for j := len(lits) - 2; j > i; j-- {
					rest = MkOr(litTerm(lits[j]), rest)
				}
				cur = MkOrInr(litTerm(lits[i]), rest, cur)
			}
			return cur
		}
		gateEq3 := func(name string, opTerm func(x, y, c kernel.Term) kernel.Term, evalOp func(x, y, c bool) bool, lits []int) bvLemmaDef {
			clauseFn := func(g, x, y, c kernel.Term) kernel.Term { return buildClause3(g, x, y, c, lits) }
			ty := kernel.Pi("g", boolTy, kernel.Pi("x", boolTy, kernel.Pi("y", boolTy, kernel.Pi("c", boolTy,
				kernel.Arrow(eqB(kernel.Var(3), opTerm(kernel.Var(2), kernel.Var(1), kernel.Var(0))),
					clauseFn(kernel.Var(3), kernel.Var(2), kernel.Var(1), kernel.Var(0))),
			))))
			// Inside Lam g (#4), x (#3), y (#2), c (#1), hg (#0):
			// 3-level Bool.rec on x, y, c.
			mkBranchC := func(bx, by bool) kernel.Term {
				tx, ty := bFalse, bFalse
				if bx {
					tx = bTrue
				}
				if by {
					ty = bTrue
				}
				return Apps(kernel.Const(opsem.BoolRec, LevelZero),
					kernel.Lam("vc", boolTy, clauseFn(opTerm(tx, ty, kernel.Var(0)), tx, ty, kernel.Var(0))),
					proveGroundClause3(opTerm, evalOp, lits, bx, by, false),
					proveGroundClause3(opTerm, evalOp, lits, bx, by, true),
					kernel.Var(1), // c
				)
			}
			mkBranchY := func(bx bool) kernel.Term {
				tx := bFalse
				if bx {
					tx = bTrue
				}
				return Apps(kernel.Const(opsem.BoolRec, LevelZero),
					kernel.Lam("vy", boolTy, clauseFn(opTerm(tx, kernel.Var(0), kernel.Var(2)), tx, kernel.Var(0), kernel.Var(2))),
					mkBranchC(bx, false),
					mkBranchC(bx, true),
					kernel.Var(2), // y
				)
			}
			inner := Apps(kernel.Const(opsem.BoolRec, LevelZero),
				kernel.Lam("vx", boolTy, clauseFn(opTerm(kernel.Var(0), kernel.Var(3), kernel.Var(2)), kernel.Var(0), kernel.Var(3), kernel.Var(2))),
				mkBranchY(false),
				mkBranchY(true),
				kernel.Var(3), // x
			)
			pred := kernel.Lam("z", boolTy, clauseFn(kernel.Var(0), kernel.Var(4), kernel.Var(3), kernel.Var(2)))
			body := MkEqSubst(LevelOne, LevelZero, boolTy, pred,
				opTerm(kernel.Var(3), kernel.Var(2), kernel.Var(1)), kernel.Var(4),
				MkEqSymm(LevelOne, boolTy, kernel.Var(4), opTerm(kernel.Var(3), kernel.Var(2), kernel.Var(1)), kernel.Var(0)),
				inner,
			)
			val := kernel.Lam("g", boolTy, kernel.Lam("x", boolTy, kernel.Lam("y", boolTy, kernel.Lam("c", boolTy,
				kernel.Lam("hg", eqB(kernel.Var(3), opTerm(kernel.Var(2), kernel.Var(1), kernel.Var(0))), body),
			))))
			return bvLemmaDef{name: name, ty: ty, val: val}
		}

		evalSum := func(x, y, c bool) bool { return (x != y) != c }
		evalCarry := func(x, y, c bool) bool { return (x && y) || (c && (x != y)) }

		sumClauses := []struct {
			name string
			lits []int
		}{
			{autoBoolFSumEqC1, []int{-1, 2, 3, 4}},
			{autoBoolFSumEqC2, []int{-1, 2, -3, -4}},
			{autoBoolFSumEqC3, []int{-1, -2, 3, -4}},
			{autoBoolFSumEqC4, []int{-1, -2, -3, 4}},
			{autoBoolFSumEqC5, []int{1, -2, 3, 4}},
			{autoBoolFSumEqC6, []int{1, 2, -3, 4}},
			{autoBoolFSumEqC7, []int{1, 2, 3, -4}},
			{autoBoolFSumEqC8, []int{1, -2, -3, -4}},
		}
		for _, sc := range sumClauses {
			defs = append(defs, gateEq3(sc.name, fullSumTerm, evalSum, sc.lits))
		}

		carryClauses := []struct {
			name string
			lits []int
		}{
			{autoBoolFCarryEqC1, []int{-1, 2, 3}},
			{autoBoolFCarryEqC2, []int{-1, 2, 4}},
			{autoBoolFCarryEqC3, []int{-1, 3, 4}},
			{autoBoolFCarryEqC4, []int{1, -2, -3}},
			{autoBoolFCarryEqC5, []int{1, -2, -4}},
			{autoBoolFCarryEqC6, []int{1, -3, -4}},
		}
		for _, cc := range carryClauses {
			defs = append(defs, gateEq3(cc.name, fullCarryTerm, evalCarry, cc.lits))
		}
	}

	return defs
}

// EnsureBVLemmasInEnv registers the zero-axiom Auto.Bool.* helper DeclDefs
// into env if not already present.
func EnsureBVLemmasInEnv(env *kernel.Env) error {
	if env == nil {
		return nil
	}
	for _, d := range bvLemmas() {
		if env.HasDecl(d.name) {
			continue
		}
		if err := env.AddDef(d.name, d.ty, d.val, nil); err != nil {
			return fmt.Errorf("auto/bv: register %s: %w", d.name, err)
		}
	}
	return nil
}

// EnsureBVLemmas registers the zero-axiom Auto.Bool.* helper DeclDefs into cb.
func EnsureBVLemmas(cb *CertBuilder) {
	for _, d := range bvLemmas() {
		cb.AddDef(d.name, d.ty, d.val, nil)
	}
}

// -----------------------------------------------------------------------------
// Tseitin Bit-Blaster + Proof-Producing SAT Sweeping (Linear-Time Ripple Carry!)
// -----------------------------------------------------------------------------

type bvGateKind int

const (
	gateConstFalse bvGateKind = iota
	gateConstTrue
	gateNot
	gateAnd
	gateOr
	gateXor
	gateFullSum
	gateFullCarry
)

type bvGateBinding struct {
	wireID int // 1-indexed CNF variable (> numInputBit)
	kind   bvGateKind
	arg1   int
	arg2   int
	arg3   int
}

type bvTseitinClause struct {
	gateWire int
	lits     []int
	lemma    string
	arg1     int
	arg2     int
	arg3     int
}

// sweepLemma records a proved wire equivalence (isEq: Eq Bool wire rep) or
// anti-equivalence (!isEq: Not (Eq Bool wire rep)), bound as an opaque Lam
// beta-redex at binder position sweepPos.
type sweepLemma struct {
	wire     int
	rep      int
	isEq     bool
	propTy   kernel.Term // type at the binder depth where it is introduced
	proofVal kernel.Term // proof term at the binder depth where it is introduced
	pos      int         // 0-indexed binder position in outer-to-inner telescope
}

type bvBlaster struct {
	ws          bvWidthSpec
	numInputBit int
	varBase     map[string]int
	nextWire    int
	constFalse  int
	constTrue   int
	bindings    []bvGateBinding
	clauses     []bvTseitinClause
	gateClauses map[int][]bvTseitinClause
}

func newBVBlaster(ws bvWidthSpec, vars []string) *bvBlaster {
	n := len(vars) * ws.bits
	vb := make(map[string]int, len(vars))
	for i, v := range vars {
		vb[v] = i * ws.bits
	}
	b := &bvBlaster{
		ws:          ws,
		numInputBit: n,
		varBase:     vb,
		nextWire:    n + 1,
		gateClauses: make(map[int][]bvTseitinClause),
	}
	b.constFalse = b.addBinding(gateConstFalse, 0, 0, 0)
	b.addClause(bvTseitinClause{
		gateWire: b.constFalse,
		lits:     []int{-b.constFalse},
		lemma:    autoBoolFalseEqC,
	})
	b.constTrue = b.addBinding(gateConstTrue, 0, 0, 0)
	b.addClause(bvTseitinClause{
		gateWire: b.constTrue,
		lits:     []int{b.constTrue},
		lemma:    "const_true",
	})
	return b
}

func (b *bvBlaster) addClause(cl bvTseitinClause) {
	b.clauses = append(b.clauses, cl)
	b.gateClauses[cl.gateWire] = append(b.gateClauses[cl.gateWire], cl)
}

func (b *bvBlaster) addBinding(kind bvGateKind, arg1, arg2, arg3 int) int {
	w := b.nextWire
	b.nextWire++
	b.bindings = append(b.bindings, bvGateBinding{
		wireID: w,
		kind:   kind,
		arg1:   arg1,
		arg2:   arg2,
		arg3:   arg3,
	})
	return w
}

func (b *bvBlaster) mkNot(a int) int {
	g := b.addBinding(gateNot, a, 0, 0)
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{g, a}, lemma: autoBoolNotEqC1, arg1: a})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{-g, -a}, lemma: autoBoolNotEqC2, arg1: a})
	return g
}

func (b *bvBlaster) mkAnd(a, c int) int {
	g := b.addBinding(gateAnd, a, c, 0)
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{-g, a}, lemma: autoBoolAndEqC1, arg1: a, arg2: c})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{-g, c}, lemma: autoBoolAndEqC2, arg1: a, arg2: c})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{-a, -c, g}, lemma: autoBoolAndEqC3, arg1: a, arg2: c})
	return g
}

func (b *bvBlaster) mkOr(a, c int) int {
	g := b.addBinding(gateOr, a, c, 0)
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{g, -a}, lemma: autoBoolOrEqC1, arg1: a, arg2: c})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{g, -c}, lemma: autoBoolOrEqC2, arg1: a, arg2: c})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{-g, a, c}, lemma: autoBoolOrEqC3, arg1: a, arg2: c})
	return g
}

func (b *bvBlaster) mkXor(a, c int) int {
	g := b.addBinding(gateXor, a, c, 0)
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{-g, a, c}, lemma: autoBoolXorEqC1, arg1: a, arg2: c})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{-g, -a, -c}, lemma: autoBoolXorEqC2, arg1: a, arg2: c})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{g, -a, c}, lemma: autoBoolXorEqC3, arg1: a, arg2: c})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{g, a, -c}, lemma: autoBoolXorEqC4, arg1: a, arg2: c})
	return g
}

func (b *bvBlaster) mkFullSum(x, y, c int) int {
	g := b.addBinding(gateFullSum, x, y, c)
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{-g, x, y, c}, lemma: autoBoolFSumEqC1, arg1: x, arg2: y, arg3: c})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{-g, x, -y, -c}, lemma: autoBoolFSumEqC2, arg1: x, arg2: y, arg3: c})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{-g, -x, y, -c}, lemma: autoBoolFSumEqC3, arg1: x, arg2: y, arg3: c})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{-g, -x, -y, c}, lemma: autoBoolFSumEqC4, arg1: x, arg2: y, arg3: c})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{g, -x, y, c}, lemma: autoBoolFSumEqC5, arg1: x, arg2: y, arg3: c})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{g, x, -y, c}, lemma: autoBoolFSumEqC6, arg1: x, arg2: y, arg3: c})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{g, x, y, -c}, lemma: autoBoolFSumEqC7, arg1: x, arg2: y, arg3: c})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{g, -x, -y, -c}, lemma: autoBoolFSumEqC8, arg1: x, arg2: y, arg3: c})
	return g
}

func (b *bvBlaster) mkFullCarry(x, y, c int) int {
	g := b.addBinding(gateFullCarry, x, y, c)
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{-g, x, y}, lemma: autoBoolFCarryEqC1, arg1: x, arg2: y, arg3: c})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{-g, x, c}, lemma: autoBoolFCarryEqC2, arg1: x, arg2: y, arg3: c})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{-g, y, c}, lemma: autoBoolFCarryEqC3, arg1: x, arg2: y, arg3: c})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{g, -x, -y}, lemma: autoBoolFCarryEqC4, arg1: x, arg2: y, arg3: c})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{g, -x, -c}, lemma: autoBoolFCarryEqC5, arg1: x, arg2: y, arg3: c})
	b.addClause(bvTseitinClause{gateWire: g, lits: []int{g, -y, -c}, lemma: autoBoolFCarryEqC6, arg1: x, arg2: y, arg3: c})
	return g
}

func (b *bvBlaster) emitAddCarry(as []int, carry int, bs []int) []int {
	out := make([]int, len(as))
	c := carry
	for i := 0; i < len(as); i++ {
		x := as[i]
		y := b.constFalse
		if i < len(bs) {
			y = bs[i]
		}
		out[i] = b.mkFullSum(x, y, c)
		if i+1 < len(as) {
			c = b.mkFullCarry(x, y, c)
		}
	}
	return out
}

func (b *bvBlaster) blastExpr(e BVExpr) ([]int, error) {
	switch e.Kind {
	case BVKindVar:
		base, ok := b.varBase[e.Name]
		if !ok {
			return nil, fmt.Errorf("auto/bv: unknown variable %q", e.Name)
		}
		wires := make([]int, b.ws.bits)
		for i := 0; i < b.ws.bits; i++ {
			wires[i] = base + i + 1
		}
		return wires, nil
	case BVKindConst:
		wires := make([]int, b.ws.bits)
		for i := 0; i < b.ws.bits; i++ {
			if (e.Val>>uint(i))&1 == 1 {
				wires[i] = b.constTrue
			} else {
				wires[i] = b.constFalse
			}
		}
		return wires, nil
	case BVKindNot:
		as, err := b.blastExpr(*e.Left)
		if err != nil {
			return nil, err
		}
		out := make([]int, len(as))
		for i, a := range as {
			out[i] = b.mkNot(a)
		}
		return out, nil
	case BVKindAnd:
		as, err := b.blastExpr(*e.Left)
		if err != nil {
			return nil, err
		}
		bs, err := b.blastExpr(*e.Right)
		if err != nil {
			return nil, err
		}
		out := make([]int, len(as))
		for i := range as {
			out[i] = b.mkAnd(as[i], bs[i])
		}
		return out, nil
	case BVKindOr:
		as, err := b.blastExpr(*e.Left)
		if err != nil {
			return nil, err
		}
		bs, err := b.blastExpr(*e.Right)
		if err != nil {
			return nil, err
		}
		out := make([]int, len(as))
		for i := range as {
			out[i] = b.mkOr(as[i], bs[i])
		}
		return out, nil
	case BVKindXor:
		as, err := b.blastExpr(*e.Left)
		if err != nil {
			return nil, err
		}
		bs, err := b.blastExpr(*e.Right)
		if err != nil {
			return nil, err
		}
		out := make([]int, len(as))
		for i := range as {
			out[i] = b.mkXor(as[i], bs[i])
		}
		return out, nil
	case BVKindAdd:
		as, err := b.blastExpr(*e.Left)
		if err != nil {
			return nil, err
		}
		bs, err := b.blastExpr(*e.Right)
		if err != nil {
			return nil, err
		}
		return b.emitAddCarry(as, b.constFalse, bs), nil
	case BVKindSub:
		as, err := b.blastExpr(*e.Left)
		if err != nil {
			return nil, err
		}
		bs, err := b.blastExpr(*e.Right)
		if err != nil {
			return nil, err
		}
		notB := make([]int, len(bs))
		for i, w := range bs {
			notB[i] = b.mkNot(w)
		}
		negB := b.emitAddCarry(notB, b.constTrue, nil)
		return b.emitAddCarry(as, b.constFalse, negB), nil
	default:
		return nil, fmt.Errorf("auto/bv: unknown BVExprKind %d", e.Kind)
	}
}

// Binder layout:
//   0 .. numInputBit-1                          : input bit variables (Lam)
//   numInputBit .. numInputBit+extraOuter-1     : optional extra outer binders (e.g., hPrem)
//   For gate index i (0 .. len(bindings)-1):
//     numInputBit + extraOuter + 2*i            : opaque gate variable g_i : Bool (Lam)
//     numInputBit + extraOuter + 2*i + 1        : equality witness hg_i : Eq Bool g_i val_i (Lam)
//   After all gates (starting at baseGateEnd = numInputBit + extraOuter + 2*len(bindings)):
//     extraInner binders (e.g., per-bit Eq hypotheses from hPrem)
//     sweep lemma binders (opaque Lam beta-redexes for proved intermediate wire equivalences)
func (b *bvBlaster) wireVar(wireID, extraOuter, totalBinders int) kernel.Term {
	var pos int
	if wireID <= b.numInputBit {
		pos = wireID - 1
	} else {
		gateIdx := wireID - b.numInputBit - 1
		pos = b.numInputBit + extraOuter + 2*gateIdx
	}
	return kernel.Var(totalBinders - 1 - pos)
}

func (b *bvBlaster) gateEqVar(wireID, extraOuter, totalBinders int) kernel.Term {
	gateIdx := wireID - b.numInputBit - 1
	pos := b.numInputBit + extraOuter + 2*gateIdx + 1
	return kernel.Var(totalBinders - 1 - pos)
}

func (b *bvBlaster) clauseProof(cl bvTseitinClause, extraOuter, totalBinders int) kernel.Term {
	gVar := b.wireVar(cl.gateWire, extraOuter, totalBinders)
	hgVar := b.gateEqVar(cl.gateWire, extraOuter, totalBinders)
	switch cl.lemma {
	case "const_true":
		return hgVar
	case autoBoolFalseEqC:
		return Apps(kernel.Const(autoBoolFalseEqC), gVar, hgVar)
	case autoBoolNotEqC1, autoBoolNotEqC2:
		return Apps(kernel.Const(cl.lemma), gVar, b.wireVar(cl.arg1, extraOuter, totalBinders), hgVar)
	default:
		if cl.arg3 > 0 {
			return Apps(kernel.Const(cl.lemma),
				gVar,
				b.wireVar(cl.arg1, extraOuter, totalBinders),
				b.wireVar(cl.arg2, extraOuter, totalBinders),
				b.wireVar(cl.arg3, extraOuter, totalBinders),
				hgVar,
			)
		}
		return Apps(kernel.Const(cl.lemma),
			gVar,
			b.wireVar(cl.arg1, extraOuter, totalBinders),
			b.wireVar(cl.arg2, extraOuter, totalBinders),
			hgVar,
		)
	}
}

func (b *bvBlaster) wrapGateRedexes(body kernel.Term, extraOuter int) kernel.Term {
	boolTy := kernel.Const(opsem.BoolType)
	cur := body
	for i := len(b.bindings) - 1; i >= 0; i-- {
		gb := b.bindings[i]
		depth := b.numInputBit + extraOuter + 2*i
		var val kernel.Term
		switch gb.kind {
		case gateConstFalse:
			val = kernel.Const(opsem.BoolFalse)
		case gateConstTrue:
			val = kernel.Const(opsem.BoolTrue)
		case gateNot:
			val = kernel.App(kernel.Const(opsem.BoolNot), b.wireVar(gb.arg1, extraOuter, depth))
		case gateAnd:
			val = Apps(kernel.Const(opsem.BoolAnd), b.wireVar(gb.arg1, extraOuter, depth), b.wireVar(gb.arg2, extraOuter, depth))
		case gateOr:
			val = Apps(kernel.Const(opsem.BoolOr), b.wireVar(gb.arg1, extraOuter, depth), b.wireVar(gb.arg2, extraOuter, depth))
		case gateXor:
			val = Apps(kernel.Const(opsem.BoolXor), b.wireVar(gb.arg1, extraOuter, depth), b.wireVar(gb.arg2, extraOuter, depth))
		case gateFullSum:
			x := b.wireVar(gb.arg1, extraOuter, depth)
			y := b.wireVar(gb.arg2, extraOuter, depth)
			c := b.wireVar(gb.arg3, extraOuter, depth)
			val = Apps(kernel.Const(opsem.BoolXor), Apps(kernel.Const(opsem.BoolXor), x, y), c)
		case gateFullCarry:
			x := b.wireVar(gb.arg1, extraOuter, depth)
			y := b.wireVar(gb.arg2, extraOuter, depth)
			c := b.wireVar(gb.arg3, extraOuter, depth)
			xy := Apps(kernel.Const(opsem.BoolAnd), x, y)
			cx := Apps(kernel.Const(opsem.BoolAnd), c, Apps(kernel.Const(opsem.BoolXor), x, y))
			val = Apps(kernel.Const(opsem.BoolOr), xy, cx)
		}
		eqTy := MkEq(LevelOne, boolTy, kernel.Var(0), Shift(val, 1, 0))
		lam := kernel.Lam(fmt.Sprintf("g%d", gb.wireID), boolTy,
			kernel.Lam(fmt.Sprintf("hg%d", gb.wireID), eqTy, cur),
		)
		cur = Apps(lam, val, MkEqRefl(LevelOne, boolTy, val))
	}
	return cur
}

// simulate64 computes 64-bit bit-parallel simulation signatures for all wires
// using a deterministic xorshift64 PRNG so candidate equivalent/opposite wires
// can be detected in O(1) during proof-producing SAT sweeping.
func (b *bvBlaster) simulate64() []uint64 {
	sim := make([]uint64, b.nextWire)
	state := uint64(0x9e3779b97f4a7c15)
	nextRand := func() uint64 {
		state ^= state << 13
		state ^= state >> 7
		state ^= state << 17
		return state
	}
	for w := 1; w <= b.numInputBit; w++ {
		sim[w] = nextRand()
	}
	for _, gb := range b.bindings {
		switch gb.kind {
		case gateConstFalse:
			sim[gb.wireID] = 0
		case gateConstTrue:
			sim[gb.wireID] = ^uint64(0)
		case gateNot:
			sim[gb.wireID] = ^sim[gb.arg1]
		case gateAnd:
			sim[gb.wireID] = sim[gb.arg1] & sim[gb.arg2]
		case gateOr:
			sim[gb.wireID] = sim[gb.arg1] | sim[gb.arg2]
		case gateXor:
			sim[gb.wireID] = sim[gb.arg1] ^ sim[gb.arg2]
		case gateFullSum:
			sim[gb.wireID] = sim[gb.arg1] ^ sim[gb.arg2] ^ sim[gb.arg3]
		case gateFullCarry:
			x, y, c := sim[gb.arg1], sim[gb.arg2], sim[gb.arg3]
			sim[gb.wireID] = (x & y) | (c & (x ^ y))
		}
	}
	return sim
}

// localCone collects gates within maxDepth hops of roots, stopping expansion at
// any wire that already has a proved sweep lemma (so ripple-carry proofs stay O(1) per bit!).
func (b *bvBlaster) localCone(swept map[int]*sweepLemma, maxDepth int, roots ...int) map[int]bool {
	visited := make(map[int]bool)
	var visit func(w, d int)
	visit = func(w, d int) {
		if w <= b.numInputBit || visited[w] {
			return
		}
		visited[w] = true
		if d == 0 {
			return
		}
		if d < maxDepth && swept[w] != nil {
			return
		}
		gb := b.bindings[w-b.numInputBit-1]
		if gb.arg1 > 0 {
			visit(gb.arg1, d-1)
		}
		if gb.arg2 > 0 {
			visit(gb.arg2, d-1)
		}
		if gb.arg3 > 0 {
			visit(gb.arg3, d-1)
		}
	}
	for _, r := range roots {
		visit(r, maxDepth)
	}
	return visited
}

func (b *bvBlaster) formatModelCounterexample(vars []string, model []bool) string {
	parts := make([]string, 0, len(vars))
	for _, v := range vars {
		base := b.varBase[v]
		var val uint64
		for i := 0; i < b.ws.bits; i++ {
			if base+i < len(model) && model[base+i] {
				val |= uint64(1) << uint(i)
			}
		}
		parts = append(parts, fmt.Sprintf("%s=%d", v, val))
	}
	return strings.Join(parts, ", ")
}

func buildBVVarMap(ws bvWidthSpec, vars []string, totalBinders int) map[string]kernel.Term {
	varMap := make(map[string]kernel.Term, len(vars))
	for vi, v := range vars {
		bits := make([]kernel.Term, ws.bits)
		for bi := 0; bi < ws.bits; bi++ {
			pos := vi*ws.bits + bi
			bits[bi] = kernel.Var(totalBinders - 1 - pos)
		}
		varMap[v] = Apps(kernel.Const(opsem.BitVecMk), kernel.Const(ws.constName), encodeBoolList(bits))
	}
	return varMap
}

func wrapBVBitTelescope(ws bvWidthSpec, vars []string, propBody, proofBody kernel.Term) (kernel.Term, kernel.Term) {
	boolTy := kernel.Const(opsem.BoolType)
	curProp := propBody
	curProof := proofBody
	for vi := len(vars) - 1; vi >= 0; vi-- {
		for bi := ws.bits - 1; bi >= 0; bi-- {
			name := fmt.Sprintf("%s_b%d", vars[vi], bi)
			curProp = kernel.Pi(name, boolTy, curProp)
			curProof = kernel.Lam(name, boolTy, curProof)
		}
	}
	return curProp, curProof
}

// -----------------------------------------------------------------------------
// Public Entry Points: ProveBitVecEq & ProveBitVecProp
// -----------------------------------------------------------------------------

// ProveBitVecEq proves fixed-width CoreGo.BitVec equality lhs = rhs for the given
// width ("w8", "w16", "w32", "w64") and symbolic variables `vars`:
//   - When len(vars) == 0: fast ground evaluation + definitional Eq.refl proof.
//   - When len(vars) > 0: bit-blasts into Tseitin CNF with proof-producing SAT
//     sweeping + CDCL (sat.go), returning a concrete counterexample if SAT, or
//     compiling the UNSAT resolution proofs into a zero-axiom DTT proof verified by env.Prove.
func ProveBitVecEq(env *kernel.Env, width string, vars []string, lhs, rhs BVExpr) (prop kernel.Term, proof kernel.Term, err error) {
	ws, err := parseBitWidth(width)
	if err != nil {
		return nil, nil, err
	}
	seenVars := make(map[string]struct{}, len(vars))
	for _, v := range vars {
		if _, dup := seenVars[v]; dup {
			return nil, nil, fmt.Errorf("auto/bv: duplicate variable %q", v)
		}
		seenVars[v] = struct{}{}
	}

	if len(vars) == 0 {
		lv, err := evalBVExprGround(ws, lhs, nil)
		if err != nil {
			return nil, nil, err
		}
		rv, err := evalBVExprGround(ws, rhs, nil)
		if err != nil {
			return nil, nil, err
		}
		if lv != rv {
			return nil, nil, fmt.Errorf("auto/bv: ground equality false (%d != %d in %s)", lv, rv, width)
		}
		lt, err := EncodeBVExpr(width, lhs, nil)
		if err != nil {
			return nil, nil, err
		}
		rt, err := EncodeBVExpr(width, rhs, nil)
		if err != nil {
			return nil, nil, err
		}
		bvTy := kernel.Const(opsem.BitVecType)
		prop = MkEq(LevelOne, bvTy, lt, rt)
		proof = MkEqRefl(LevelOne, bvTy, lt)
		if env != nil {
			if _, err := env.Clone().Prove("_auto_bv_ground", prop, proof); err != nil {
				return nil, nil, fmt.Errorf("auto/bv: kernel rejected ground Eq.refl proof: %w", err)
			}
		}
		return prop, proof, nil
	}

	if err := EnsureBVLemmasInEnv(env); err != nil {
		return nil, nil, err
	}

	bl := newBVBlaster(ws, vars)
	lWires, err := bl.blastExpr(lhs)
	if err != nil {
		return nil, nil, err
	}
	rWires, err := bl.blastExpr(rhs)
	if err != nil {
		return nil, nil, err
	}

	proofBody, err := bl.proveWiresEq(vars, lWires, rWires, 0, 0, nil)
	if err != nil {
		return nil, nil, err
	}

	varMap := buildBVVarMap(ws, vars, len(vars)*ws.bits)
	lt, err := EncodeBVExpr(width, lhs, varMap)
	if err != nil {
		return nil, nil, err
	}
	rt, err := EncodeBVExpr(width, rhs, varMap)
	if err != nil {
		return nil, nil, err
	}
	propBody := MkEq(LevelOne, kernel.Const(opsem.BitVecType), lt, rt)

	prop, proof = wrapBVBitTelescope(ws, vars, propBody, proofBody)
	if env != nil {
		if _, err := env.Clone().Prove("_auto_bv_sym", prop, proof); err != nil {
			return nil, nil, fmt.Errorf("auto/bv: kernel rejected symbolic BV proof: %w", err)
		}
	}
	return prop, proof, nil
}

type extraSatClause struct {
	lits    []int
	proofFn func(totalBinders int) kernel.Term
}

type boolASTKind int

const (
	bastConstFalse boolASTKind = iota
	bastConstTrue
	bastWire
	bastNot
	bastAnd
	bastOr
	bastXor
	bastFullSum
	bastFullCarry
)

type boolAST struct {
	kind   boolASTKind
	wireID int
	a, b, c *boolAST
}

func (e *boolAST) eval(env map[int]bool) bool {
	switch e.kind {
	case bastConstFalse:
		return false
	case bastConstTrue:
		return true
	case bastWire:
		return env[e.wireID]
	case bastNot:
		return !e.a.eval(env)
	case bastAnd:
		return e.a.eval(env) && e.b.eval(env)
	case bastOr:
		return e.a.eval(env) || e.b.eval(env)
	case bastXor:
		return e.a.eval(env) != e.b.eval(env)
	case bastFullSum:
		return (e.a.eval(env) != e.b.eval(env)) != e.c.eval(env)
	case bastFullCarry:
		x, y, c := e.a.eval(env), e.b.eval(env), e.c.eval(env)
		return (x && y) || (c && (x != y))
	default:
		return false
	}
}

func (e *boolAST) collectLeaves(seen map[int]bool, out *[]int) {
	if e.kind == bastWire {
		if !seen[e.wireID] {
			seen[e.wireID] = true
			*out = append(*out, e.wireID)
		}
		return
	}
	if e.a != nil {
		e.a.collectLeaves(seen, out)
	}
	if e.b != nil {
		e.b.collectLeaves(seen, out)
	}
	if e.c != nil {
		e.c.collectLeaves(seen, out)
	}
}

func (e *boolAST) toTerm(wireTerm func(int) kernel.Term) kernel.Term {
	switch e.kind {
	case bastConstFalse:
		return kernel.Const(opsem.BoolFalse)
	case bastConstTrue:
		return kernel.Const(opsem.BoolTrue)
	case bastWire:
		return wireTerm(e.wireID)
	case bastNot:
		return kernel.App(kernel.Const(opsem.BoolNot), e.a.toTerm(wireTerm))
	case bastAnd:
		return Apps(kernel.Const(opsem.BoolAnd), e.a.toTerm(wireTerm), e.b.toTerm(wireTerm))
	case bastOr:
		return Apps(kernel.Const(opsem.BoolOr), e.a.toTerm(wireTerm), e.b.toTerm(wireTerm))
	case bastXor:
		return Apps(kernel.Const(opsem.BoolXor), e.a.toTerm(wireTerm), e.b.toTerm(wireTerm))
	case bastFullSum:
		x, y, c := e.a.toTerm(wireTerm), e.b.toTerm(wireTerm), e.c.toTerm(wireTerm)
		return Apps(kernel.Const(opsem.BoolXor), Apps(kernel.Const(opsem.BoolXor), x, y), c)
	case bastFullCarry:
		x, y, c := e.a.toTerm(wireTerm), e.b.toTerm(wireTerm), e.c.toTerm(wireTerm)
		xy := Apps(kernel.Const(opsem.BoolAnd), x, y)
		cx := Apps(kernel.Const(opsem.BoolAnd), c, Apps(kernel.Const(opsem.BoolXor), x, y))
		return Apps(kernel.Const(opsem.BoolOr), xy, cx)
	default:
		return kernel.Const(opsem.BoolFalse)
	}
}

// tryProveLocalBoolRec attempts to compile an ultra-compact (depth <= 6, <= 8 leaves)
// Bool.rec proof for a SAT-verified wire relation (Eq Bool w1 w2 or Not (Eq Bool w1 w2))
// by expanding w1 and w2 up to 2 hops while substituting already-proved sweep lemmas.
// Returns (proof, true) if <= 3 leaf wires suffice, or (nil, false) to fall back to SAT resolution.
func (b *bvBlaster) tryProveLocalBoolRec(w1, w2 int, isEq bool, sweptByWire map[int]*sweepLemma, extraOuter, curDepth int) (kernel.Term, bool) {
	boolTy := kernel.Const(opsem.BoolType)
	bFalse := kernel.Const(opsem.BoolFalse)
	bTrue := kernel.Const(opsem.BoolTrue)
	eqB := func(x, y kernel.Term) kernel.Term { return MkEq(LevelOne, boolTy, x, y) }
	reflB := func(x kernel.Term) kernel.Term { return MkEqRefl(LevelOne, boolTy, x) }
	transB := func(x, y, z, hxy, hyz kernel.Term) kernel.Term { return MkEqTrans(LevelOne, boolTy, x, y, z, hxy, hyz) }
	symmB := func(x, y, hxy kernel.Term) kernel.Term { return MkEqSymm(LevelOne, boolTy, x, y, hxy) }
	congr1 := func(fn, x, y, hxy kernel.Term) kernel.Term {
		return MkCongrArg(LevelOne, LevelOne, boolTy, boolTy, fn, x, y, hxy)
	}
	wireT := func(w int) kernel.Term { return b.wireVar(w, extraOuter, curDepth) }

	// expandWire returns (ast, term, proof : Eq Bool wireVar(w) term).
	var expandWire func(w, depth int, isRoot bool) (*boolAST, kernel.Term, kernel.Term)
	expandWire = func(w, depth int, isRoot bool) (*boolAST, kernel.Term, kernel.Term) {
		wv := wireT(w)
		if w == b.constFalse {
			return &boolAST{kind: bastConstFalse}, bFalse, b.gateEqVar(w, extraOuter, curDepth)
		}
		if w == b.constTrue {
			return &boolAST{kind: bastConstTrue}, bTrue, b.gateEqVar(w, extraOuter, curDepth)
		}
		if w <= b.numInputBit {
			return &boolAST{kind: bastWire, wireID: w}, wv, reflB(wv)
		}
		if !isRoot {
			if sl := sweptByWire[w]; sl != nil {
				hSl := kernel.Var(curDepth - 1 - sl.pos)
				// Only expand sl.rep if it is constFalse/constTrue; otherwise stop at sl.rep
				// so we don't pull in previous bit positions from a ripple-carry chain!
				repDepth := 0
				if sl.rep == b.constFalse || sl.rep == b.constTrue {
					repDepth = 1
				}
				repAST, repT, eqRep := expandWire(sl.rep, repDepth, false)
				if sl.isEq {
					return repAST, repT, transB(wv, wireT(sl.rep), repT, hSl, eqRep)
				}
				hNot := Apps(kernel.Const(autoBoolEqNotOfNe), wv, wireT(sl.rep), hSl)
				notRepT := kernel.App(kernel.Const(opsem.BoolNot), repT)
				hCong := congr1(kernel.Const(opsem.BoolNot), wireT(sl.rep), repT, eqRep)
				return &boolAST{kind: bastNot, a: repAST}, notRepT,
					transB(wv, kernel.App(kernel.Const(opsem.BoolNot), wireT(sl.rep)), notRepT, hNot, hCong)
			}
		}
		if depth <= 0 {
			return &boolAST{kind: bastWire, wireID: w}, wv, reflB(wv)
		}
		gb := b.bindings[w-b.numInputBit-1]
		hg := b.gateEqVar(w, extraOuter, curDepth)
		switch gb.kind {
		case gateNot:
			aAST, aT, eqA := expandWire(gb.arg1, depth-1, false)
			val0 := kernel.App(kernel.Const(opsem.BoolNot), wireT(gb.arg1))
			val1 := kernel.App(kernel.Const(opsem.BoolNot), aT)
			hCong := congr1(kernel.Const(opsem.BoolNot), wireT(gb.arg1), aT, eqA)
			return &boolAST{kind: bastNot, a: aAST}, val1, transB(wv, val0, val1, hg, hCong)
		case gateAnd, gateOr, gateXor:
			aAST, aT, eqA := expandWire(gb.arg1, depth-1, false)
			bAST, bT, eqB2 := expandWire(gb.arg2, depth-1, false)
			var opConst string
			var bKind boolASTKind
			switch gb.kind {
			case gateAnd:
				opConst, bKind = opsem.BoolAnd, bastAnd
			case gateOr:
				opConst, bKind = opsem.BoolOr, bastOr
			case gateXor:
				opConst, bKind = opsem.BoolXor, bastXor
			}
			op := func(x, y kernel.Term) kernel.Term { return Apps(kernel.Const(opConst), x, y) }
			x0, y0 := wireT(gb.arg1), wireT(gb.arg2)
			v0 := op(x0, y0)
			v1 := op(aT, y0)
			v2 := op(aT, bT)
			fnL := kernel.Lam("z", boolTy, op(kernel.Var(0), Shift(y0, 1, 0)))
			p1 := congr1(fnL, x0, aT, eqA)
			p2 := congr1(kernel.App(kernel.Const(opConst), aT), y0, bT, eqB2)
			return &boolAST{kind: bKind, a: aAST, b: bAST}, v2, transB(wv, v0, v2, hg, transB(v0, v1, v2, p1, p2))
		case gateFullSum, gateFullCarry:
			aAST, aT, eqA := expandWire(gb.arg1, depth-1, false)
			bAST, bT, eqB2 := expandWire(gb.arg2, depth-1, false)
			cAST, cT, eqC := expandWire(gb.arg3, depth-1, false)
			var op func(x, y, c kernel.Term) kernel.Term
			var bKind boolASTKind
			if gb.kind == gateFullSum {
				bKind = bastFullSum
				op = func(x, y, c kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.BoolXor), Apps(kernel.Const(opsem.BoolXor), x, y), c)
				}
			} else {
				bKind = bastFullCarry
				op = func(x, y, c kernel.Term) kernel.Term {
					xy := Apps(kernel.Const(opsem.BoolAnd), x, y)
					cx := Apps(kernel.Const(opsem.BoolAnd), c, Apps(kernel.Const(opsem.BoolXor), x, y))
					return Apps(kernel.Const(opsem.BoolOr), xy, cx)
				}
			}
			x0, y0, c0 := wireT(gb.arg1), wireT(gb.arg2), wireT(gb.arg3)
			v0 := op(x0, y0, c0)
			v1 := op(aT, y0, c0)
			v2 := op(aT, bT, c0)
			v3 := op(aT, bT, cT)
			fn1 := kernel.Lam("z", boolTy, op(kernel.Var(0), Shift(y0, 1, 0), Shift(c0, 1, 0)))
			fn2 := kernel.Lam("z", boolTy, op(Shift(aT, 1, 0), kernel.Var(0), Shift(c0, 1, 0)))
			fn3 := kernel.Lam("z", boolTy, op(Shift(aT, 1, 0), Shift(bT, 1, 0), kernel.Var(0)))
			p01 := congr1(fn1, x0, aT, eqA)
			p12 := congr1(fn2, y0, bT, eqB2)
			p23 := congr1(fn3, c0, cT, eqC)
			p03 := transB(v0, v1, v3, p01, transB(v1, v2, v3, p12, p23))
			return &boolAST{kind: bKind, a: aAST, b: bAST, c: cAST}, v3, transB(wv, v0, v3, hg, p03)
		default:
			return &boolAST{kind: bastWire, wireID: w}, wv, reflB(wv)
		}
	}

	var ast1, ast2 *boolAST
	var t1, t2, eq1, eq2 kernel.Term
	var leaves []int
	matched := false
	for _, maxD := range []int{1, 2, 3} {
		a1, term1, e1 := expandWire(w1, maxD, true)
		a2, term2, e2 := expandWire(w2, maxD, true)
		seen := make(map[int]bool)
		var lvs []int
		a1.collectLeaves(seen, &lvs)
		a2.collectLeaves(seen, &lvs)
		if len(lvs) > 3 {
			continue
		}
		n := len(lvs)
		env := make(map[int]bool, n)
		ok := true
		for mask := 0; mask < (1 << uint(n)); mask++ {
			for i, lw := range lvs {
				env[lw] = ((mask >> uint(i)) & 1) == 1
			}
			v1, v2 := a1.eval(env), a2.eval(env)
			if (isEq && v1 != v2) || (!isEq && v1 == v2) {
				ok = false
				break
			}
		}
		if ok {
			ast1, t1, eq1 = a1, term1, e1
			ast2, t2, eq2 = a2, term2, e2
			leaves = lvs
			matched = true
			break
		}
	}
	if !matched {
		return nil, false
	}
	n := len(leaves)

	// Build Bool.rec proof over leaves[0..n-1] at depth curDepth.
	assign := make(map[int]kernel.Term, n)
	assignBool := make(map[int]bool, n)
	var buildRec func(idx int) kernel.Term
	buildRec = func(idx int) kernel.Term {
		if idx == n {
			if isEq {
				if ast1.eval(assignBool) {
					return reflB(bTrue)
				}
				return reflB(bFalse)
			}
			// Not (Eq Bool lhs rhs) where eval(ast1) != eval(ast2)
			if !ast1.eval(assignBool) {
				// false = true -> False
				return kernel.Const(autoBoolFalseNeTrue)
			}
			// true = false -> False
			return kernel.Lam("h", eqB(bTrue, bFalse),
				kernel.App(kernel.Const(autoBoolFalseNeTrue), symmB(bTrue, bFalse, kernel.Var(0))),
			)
		}
		lw := leaves[idx]
		// Motive: fun (v : Bool) => rel(ast1[lw:=v], ast2[lw:=v])
		motiveWire := func(w int) kernel.Term {
			if w == lw {
				return kernel.Var(0)
			}
			if t, ok := assign[w]; ok {
				return t
			}
			return Shift(wireT(w), 1, 0)
		}
		mt1 := ast1.toTerm(motiveWire)
		mt2 := ast2.toTerm(motiveWire)
		var mBody kernel.Term
		if isEq {
			mBody = eqB(mt1, mt2)
		} else {
			mBody = MkNot(eqB(mt1, mt2))
		}
		motive := kernel.Lam("v", boolTy, mBody)

		assign[lw] = bFalse
		assignBool[lw] = false
		onFalse := buildRec(idx + 1)

		assign[lw] = bTrue
		assignBool[lw] = true
		onTrue := buildRec(idx + 1)

		delete(assign, lw)
		delete(assignBool, lw)

		return Apps(kernel.Const(opsem.BoolRec, LevelZero), motive, onFalse, onTrue, wireT(lw))
	}

	relProof := buildRec(0)
	w1T, w2T := wireT(w1), wireT(w2)
	if isEq {
		// w1 = t1 = t2 = w2
		return transB(w1T, t1, w2T, eq1, transB(t1, t2, w2T, relProof, symmB(w2T, t2, eq2))), true
	}
	// Not (Eq Bool w1 w2): fun (h : Eq Bool w1 w2) => relProof (symm eq1 . h . eq2)
	t1S, t2S := Shift(t1, 1, 0), Shift(t2, 1, 0)
	w1S, w2S := Shift(w1T, 1, 0), Shift(w2T, 1, 0)
	eq1S, eq2S := Shift(eq1, 1, 0), Shift(eq2, 1, 0)
	hT1T2 := transB(t1S, w1S, t2S, symmB(w1S, t1S, eq1S), transB(w1S, w2S, t2S, kernel.Var(0), eq2S))
	return kernel.Lam("h", eqB(w1T, w2T), kernel.App(Shift(relProof, 1, 0), hT1T2)), true
}

// proveWiresEq proves Eq CoreGo.BitVec (mk w lWires) (mk w rWires) using
// proof-producing SAT sweeping so carry-propagating arithmetic (BVAdd/BVSub)
// compiles in O(width) SAT resolution steps instead of blowing up!
func (b *bvBlaster) proveWiresEq(vars []string, lWires, rWires []int, extraOuter, extraInner int, extraClauses []extraSatClause) (kernel.Term, error) {
	boolTy := kernel.Const(opsem.BoolType)
	bTrue := kernel.Const(opsem.BoolTrue)
	numWires := b.nextWire - 1
	baseDepth := b.numInputBit + extraOuter + 2*len(b.bindings) + extraInner
	sweptByWire := make(map[int]*sweepLemma)

	// Helper to compile a single local SAT proof of either:
	//   isEq == true  : Eq Bool w1 w2
	//   isEq == false : Not (Eq Bool w1 w2)
	// at the current binder depth `curDepth` using `gateSet` + `activeSweeps` + `extraClauses`.
	proveWireRel := func(w1, w2 int, isEq bool, gateSet map[int]bool, activeSweeps []*sweepLemma, curDepth int) (kernel.Term, bool, []bool, error) {
		var gateCl []bvTseitinClause
		for _, cl := range b.clauses {
			if gateSet == nil || gateSet[cl.gateWire] {
				gateCl = append(gateCl, cl)
			}
		}

		// Collect relevant sweep lemmas (those whose wire or rep appears in gateSet or is w1/w2).
		var usedSweeps []*sweepLemma
		if gateSet == nil {
			usedSweeps = activeSweeps
		} else {
			// Include any sweep lemma whose wire is in gateSet or is an input of a gate in gateSet.
			relevantWires := map[int]bool{w1: true, w2: true}
			for gw := range gateSet {
				relevantWires[gw] = true
				gb := b.bindings[gw-b.numInputBit-1]
				if gb.arg1 > 0 {
					relevantWires[gb.arg1] = true
				}
				if gb.arg2 > 0 {
					relevantWires[gb.arg2] = true
				}
				if gb.arg3 > 0 {
					relevantWires[gb.arg3] = true
				}
			}
			for _, sl := range activeSweeps {
				if relevantWires[sl.wire] || relevantWires[sl.rep] {
					usedSweeps = append(usedSweeps, sl)
				}
			}
		}

		clauses := make([][]int, 0, len(gateCl)+2*len(usedSweeps)+len(extraClauses)+2)
		for _, cl := range gateCl {
			clauses = append(clauses, cl.lits)
		}
		for _, sl := range usedSweeps {
			if sl.isEq {
				clauses = append(clauses, []int{-sl.wire, sl.rep}, []int{sl.wire, -sl.rep})
			} else {
				clauses = append(clauses, []int{sl.wire, sl.rep}, []int{-sl.wire, -sl.rep})
			}
		}
		for _, ec := range extraClauses {
			clauses = append(clauses, ec.lits)
		}
		if isEq {
			// Negated goal: Not (Eq Bool w1 w2) -> (w1 v w2) and (~w1 v ~w2).
			clauses = append(clauses, []int{w1, w2}, []int{-w1, -w2})
		} else {
			// Negated goal: Eq Bool w1 w2 -> (~w1 v w2) and (w1 v ~w2).
			clauses = append(clauses, []int{-w1, w2}, []int{w1, -w2})
		}

		sat, model, trace := SolveCNF(numWires, clauses)
		if sat {
			return nil, true, model, nil
		}

		// Fast compact proof path: if <= 3 leaf variables suffice (true for every
		// ripple-carry / bitwise sweep lemma!), emit a tiny depth-<=6 Bool.rec proof
		// instead of a 30-step SAT resolution DAG!
		if len(extraClauses) == 0 {
			if compactPf, ok := b.tryProveLocalBoolRec(w1, w2, isEq, sweptByWire, extraOuter, curDepth); ok {
				return compactPf, false, nil, nil
			}
		}

		innerDepth := curDepth + 1
		atoms := make([]kernel.Term, numWires)
		for w := 1; w <= numWires; w++ {
			atoms[w-1] = MkEq(LevelOne, boolTy, b.wireVar(w, extraOuter, innerDepth), bTrue)
		}
		resProof, err := CompileResolutionProof(CNFGoal{Atoms: atoms, Clauses: clauses}, trace)
		if err != nil {
			return nil, false, nil, err
		}

		args := make([]kernel.Term, 0, len(clauses))
		for _, cl := range gateCl {
			args = append(args, b.clauseProof(cl, extraOuter, innerDepth))
		}
		for _, sl := range usedSweeps {
			wVar := b.wireVar(sl.wire, extraOuter, innerDepth)
			rVar := b.wireVar(sl.rep, extraOuter, innerDepth)
			hSl := kernel.Var(innerDepth - 1 - sl.pos)
			if sl.isEq {
				args = append(args,
					Apps(kernel.Const(autoBoolEqC1), wVar, rVar, hSl),
					Apps(kernel.Const(autoBoolEqC2), wVar, rVar, hSl),
				)
			} else {
				args = append(args,
					Apps(kernel.Const(autoBoolNeC1), wVar, rVar, hSl),
					Apps(kernel.Const(autoBoolNeC2), wVar, rVar, hSl),
				)
			}
		}
		for _, ec := range extraClauses {
			args = append(args, ec.proofFn(innerDepth))
		}
		w1In := b.wireVar(w1, extraOuter, innerDepth)
		w2In := b.wireVar(w2, extraOuter, innerDepth)
		w1Out := b.wireVar(w1, extraOuter, curDepth)
		w2Out := b.wireVar(w2, extraOuter, curDepth)
		if isEq {
			args = append(args,
				Apps(kernel.Const(autoBoolNeC1), w1In, w2In, kernel.Var(0)),
				Apps(kernel.Const(autoBoolNeC2), w1In, w2In, kernel.Var(0)),
			)
			hRefute := kernel.Lam("hneq", MkNot(MkEq(LevelOne, boolTy, w1Out, w2Out)), Apps(resProof, args...))
			return Apps(kernel.Const(autoBoolEqOfNotNe), w1Out, w2Out, hRefute), false, nil, nil
		}
		args = append(args,
			Apps(kernel.Const(autoBoolEqC1), w1In, w2In, kernel.Var(0)),
			Apps(kernel.Const(autoBoolEqC2), w1In, w2In, kernel.Var(0)),
		)
		return kernel.Lam("heq", MkEq(LevelOne, boolTy, w1Out, w2Out), Apps(resProof, args...)), false, nil, nil
	}

	// Step 1: Proof-producing SAT sweeping in topological gate order (only when extraClauses == nil,
	// so simulation signatures match unconstrained inputs).
	var sweeps []*sweepLemma
	if len(extraClauses) == 0 {
		sim := b.simulate64()
		simClass := make(map[uint64][]int, b.nextWire)
		simClass[sim[b.constFalse]] = []int{b.constFalse}
		simClass[sim[b.constTrue]] = []int{b.constTrue}
		for w := 1; w <= b.numInputBit; w++ {
			simClass[sim[w]] = append(simClass[sim[w]], w)
		}

		for _, gb := range b.bindings {
			w := gb.wireID
			if w == b.constFalse || w == b.constTrue {
				continue
			}
			type sweepCand struct {
				u    int
				isEq bool
			}
			var cands []sweepCand
			for _, u := range simClass[sim[w]] {
				cands = append(cands, sweepCand{u: u, isEq: true})
			}
			for _, u := range simClass[^sim[w]] {
				cands = append(cands, sweepCand{u: u, isEq: false})
			}

			sweptThis := false
			curDepth := baseDepth + len(sweeps)
			for _, c := range cands {
				cone := b.localCone(sweptByWire, 3, w, c.u)
				pf, sat, _, err := proveWireRel(w, c.u, c.isEq, cone, sweeps, curDepth)
				if err != nil {
					return nil, fmt.Errorf("auto/bv: sweep wire %d vs %d: %w", w, c.u, err)
				}
				if sat {
					continue
				}
				wVar := b.wireVar(w, extraOuter, curDepth)
				cVar := b.wireVar(c.u, extraOuter, curDepth)
				var propTy kernel.Term
				if c.isEq {
					propTy = MkEq(LevelOne, boolTy, wVar, cVar)
				} else {
					propTy = MkNot(MkEq(LevelOne, boolTy, wVar, cVar))
				}
				sl := &sweepLemma{
					wire:     w,
					rep:      c.u,
					isEq:     c.isEq,
					propTy:   propTy,
					proofVal: pf,
					pos:      curDepth,
				}
				sweeps = append(sweeps, sl)
				sweptByWire[w] = sl
				sweptThis = true
				break
			}
			if !sweptThis {
				simClass[sim[w]] = append(simClass[sim[w]], w)
			}
		}
	}

	// Step 2: Prove Eq Bool lWires[i] rWires[i] for each bit i = 0..W-1.
	finalDepth := baseDepth + len(sweeps)
	bitProofs := make([]kernel.Term, b.ws.bits)
	for i := 0; i < b.ws.bits; i++ {
		lw := lWires[i]
		rw := rWires[i]
		lVar := b.wireVar(lw, extraOuter, finalDepth)
		rVar := b.wireVar(rw, extraOuter, finalDepth)
		if lw == rw {
			bitProofs[i] = MkEqRefl(LevelOne, boolTy, lVar)
			continue
		}
		// Fast O(1) lookup if SAT sweeping already proved lw == rw (or rw == lw)!
		if sl := sweptByWire[lw]; sl != nil && sl.isEq && sl.rep == rw {
			bitProofs[i] = kernel.Var(finalDepth - 1 - sl.pos)
			continue
		}
		if sl := sweptByWire[rw]; sl != nil && sl.isEq && sl.rep == lw {
			bitProofs[i] = MkEqSymm(LevelOne, boolTy, rVar, lVar, kernel.Var(finalDepth - 1 - sl.pos))
			continue
		}
		if sl1, sl2 := sweptByWire[lw], sweptByWire[rw]; sl1 != nil && sl2 != nil && sl1.isEq && sl2.isEq && sl1.rep == sl2.rep {
			repVar := b.wireVar(sl1.rep, extraOuter, finalDepth)
			bitProofs[i] = MkEqTrans(LevelOne, boolTy, lVar, repVar, rVar,
				kernel.Var(finalDepth-1-sl1.pos),
				MkEqSymm(LevelOne, boolTy, rVar, repVar, kernel.Var(finalDepth-1-sl2.pos)),
			)
			continue
		}

		// Fall back to full SAT solve (with all sweeps available as lemmas).
		var gateSet map[int]bool
		if len(extraClauses) == 0 {
			gateSet = b.localCone(sweptByWire, 100, lw, rw)
		}
		pf, sat, model, err := proveWireRel(lw, rw, true, gateSet, sweeps, finalDepth)
		if err != nil {
			return nil, fmt.Errorf("auto/bv: compile bit %d SAT proof: %w", i, err)
		}
		if sat {
			// Verify against full circuit if localCone was used.
			if gateSet != nil {
				pf, sat, model, err = proveWireRel(lw, rw, true, nil, sweeps, finalDepth)
				if err != nil {
					return nil, fmt.Errorf("auto/bv: compile bit %d full SAT proof: %w", i, err)
				}
			}
			if sat {
				return nil, fmt.Errorf("auto/bv: equality does not hold at bit %d (counterexample: %s)", i, b.formatModelCounterexample(vars, model))
			}
		}
		bitProofs[i] = pf
	}

	// Step 3: Combine bitProofs into Eq CoreGo.BitVec (mk w lList) (mk w rList).
	listBoolTy := kernel.App(kernel.Const(opsem.ListType), boolTy)
	consBool := kernel.App(kernel.Const(opsem.ListCons), boolTy)
	curL := kernel.App(kernel.Const(opsem.ListNil), boolTy)
	curR := curL
	curProof := MkEqRefl(LevelOne, listBoolTy, curL)
	for i := b.ws.bits - 1; i >= 0; i-- {
		li := b.wireVar(lWires[i], extraOuter, finalDepth)
		ri := b.wireVar(rWires[i], extraOuter, finalDepth)
		curProof = Apps(kernel.Const(autoBoolConsCongr), li, ri, curL, curR, bitProofs[i], curProof)
		curL = Apps(consBool, li, curL)
		curR = Apps(consBool, ri, curR)
	}

	body := Apps(kernel.Const(autoBVMkCongr), kernel.Const(b.ws.constName), curL, curR, curProof)

	// Wrap sweep lemmas as opaque Lam beta-redexes from innermost to outermost.
	for i := len(sweeps) - 1; i >= 0; i-- {
		sl := sweeps[i]
		lam := kernel.Lam(fmt.Sprintf("hsw%d", i), sl.propTy, body)
		body = kernel.App(lam, sl.proofVal)
	}

	if extraInner == 0 {
		return b.wrapGateRedexes(body, extraOuter), nil
	}
	// Caller will wrap extraInner binders and wrapGateRedexes.
	return body, nil
}

// proveGroundBVNe proves Not (Eq CoreGo.BitVec lhs rhs) for ground unequal bitvectors.
func proveGroundBVNe(ws bvWidthSpec, width string, lhs, rhs BVExpr) (kernel.Term, kernel.Term, error) {
	lv, err := evalBVExprGround(ws, lhs, nil)
	if err != nil {
		return nil, nil, err
	}
	rv, err := evalBVExprGround(ws, rhs, nil)
	if err != nil {
		return nil, nil, err
	}
	if lv == rv {
		return nil, nil, fmt.Errorf("auto/bv: ground disequality false (%d == %d in %s)", lv, rv, width)
	}
	diffBit := -1
	for i := 0; i < ws.bits; i++ {
		if ((lv >> uint(i)) & 1) != ((rv >> uint(i)) & 1) {
			diffBit = i
			break
		}
	}
	lt, err := EncodeBVExpr(width, lhs, nil)
	if err != nil {
		return nil, nil, err
	}
	rt, err := EncodeBVExpr(width, rhs, nil)
	if err != nil {
		return nil, nil, err
	}
	bvTy := kernel.Const(opsem.BitVecType)
	boolTy := kernel.Const(opsem.BoolType)
	eqBV := MkEq(LevelOne, bvTy, lt, rt)

	proj := kernel.Lam("v", bvTy, Apps(kernel.Const(autoBoolListNth), EncodeNat(diffBit), kernel.App(kernel.Const(opsem.BitVecBits), kernel.Var(0))))
	hBit := MkCongrArg(LevelOne, LevelOne, bvTy, boolTy, proj, Shift(lt, 1, 0), Shift(rt, 1, 0), kernel.Var(0))

	var body kernel.Term
	if ((lv >> uint(diffBit)) & 1) == 0 {
		body = kernel.App(kernel.Const(autoBoolFalseNeTrue), hBit)
	} else {
		body = kernel.App(kernel.Const(autoBoolFalseNeTrue),
			MkEqSymm(LevelOne, boolTy, kernel.Const(opsem.BoolTrue), kernel.Const(opsem.BoolFalse), hBit))
	}
	return MkNot(eqBV), kernel.Lam("h", eqBV, body), nil
}

// ProveBitVecProp proves a fixed-width CoreGo.BitVec proposition (equalities,
// disequalities, conjunctions, implications, disjunctions, negations) and
// verifies the emitted zero-axiom DTT proof via env.Prove.
func ProveBitVecProp(env *kernel.Env, width string, vars []string, p BVProp) (prop kernel.Term, proof kernel.Term, err error) {
	ws, err := parseBitWidth(width)
	if err != nil {
		return nil, nil, err
	}
	seenVars := make(map[string]struct{}, len(vars))
	for _, v := range vars {
		if _, dup := seenVars[v]; dup {
			return nil, nil, fmt.Errorf("auto/bv: duplicate variable %q", v)
		}
		seenVars[v] = struct{}{}
	}
	if err := EnsureBVLemmasInEnv(env); err != nil {
		return nil, nil, err
	}

	if p.Kind == BVPropEq {
		return ProveBitVecEq(env, width, vars, p.LHS, p.RHS)
	}

	if len(vars) == 0 {
		prop, proof, err = proveGroundBVProp(ws, width, p)
		if err != nil {
			return nil, nil, err
		}
		if env != nil {
			if _, err := env.Clone().Prove("_auto_bv_gprop", prop, proof); err != nil {
				return nil, nil, fmt.Errorf("auto/bv: kernel rejected ground BVProp proof: %w", err)
			}
		}
		return prop, proof, nil
	}

	switch p.Kind {
	case BVPropAnd:
		_, lProof, err := ProveBitVecProp(nil, width, vars, *p.Left)
		if err != nil {
			return nil, nil, err
		}
		_, rProof, err := ProveBitVecProp(nil, width, vars, *p.Right)
		if err != nil {
			return nil, nil, err
		}
		nBits := len(vars) * ws.bits
		bitArgs := make([]kernel.Term, nBits)
		for i := 0; i < nBits; i++ {
			bitArgs[i] = kernel.Var(nBits - 1 - i)
		}
		varMap := buildBVVarMap(ws, vars, nBits)
		lProp, err := EncodeBVProp(width, *p.Left, varMap)
		if err != nil {
			return nil, nil, err
		}
		rProp, err := EncodeBVProp(width, *p.Right, varMap)
		if err != nil {
			return nil, nil, err
		}
		body := MkAndIntro(lProp, rProp, Apps(Shift(lProof, nBits, 0), bitArgs...), Apps(Shift(rProof, nBits, 0), bitArgs...))
		prop, proof = wrapBVBitTelescope(ws, vars, MkAnd(lProp, rProp), body)

	case BVPropImplies:
		if p.Left.Kind == BVPropEq && p.Right.Kind == BVPropEq {
			prop, proof, err = proveSymbolicBVImpliesEq(ws, width, vars, p.Left.LHS, p.Left.RHS, p.Right.LHS, p.Right.RHS)
			if err != nil {
				return nil, nil, err
			}
		} else {
			return nil, nil, fmt.Errorf("auto/bv: symbolic BVImplies currently supports Eq -> Eq")
		}

	case BVPropNe:
		prop, proof, err = proveSymbolicBVNe(ws, width, vars, p.LHS, p.RHS)
		if err != nil {
			return nil, nil, err
		}

	case BVPropNot:
		if p.Sub != nil && p.Sub.Kind == BVPropEq {
			prop, proof, err = proveSymbolicBVNe(ws, width, vars, p.Sub.LHS, p.Sub.RHS)
			if err != nil {
				return nil, nil, err
			}
		} else {
			return nil, nil, fmt.Errorf("auto/bv: unsupported symbolic BVPropNot sub-kind")
		}

	default:
		return nil, nil, fmt.Errorf("auto/bv: unsupported symbolic BVProp kind %d", p.Kind)
	}

	if env != nil {
		if _, err := env.Clone().Prove("_auto_bv_sprop", prop, proof); err != nil {
			return nil, nil, fmt.Errorf("auto/bv: kernel rejected symbolic BVProp proof: %w", err)
		}
	}
	return prop, proof, nil
}

func proveGroundBVProp(ws bvWidthSpec, width string, p BVProp) (kernel.Term, kernel.Term, error) {
	switch p.Kind {
	case BVPropEq:
		return ProveBitVecEq(nil, width, nil, p.LHS, p.RHS)
	case BVPropNe:
		return proveGroundBVNe(ws, width, p.LHS, p.RHS)
	case BVPropAnd:
		lp, lpf, err := proveGroundBVProp(ws, width, *p.Left)
		if err != nil {
			return nil, nil, err
		}
		rp, rpf, err := proveGroundBVProp(ws, width, *p.Right)
		if err != nil {
			return nil, nil, err
		}
		return MkAnd(lp, rp), MkAndIntro(lp, rp, lpf, rpf), nil
	case BVPropOr:
		lp, err := EncodeBVProp(width, *p.Left, nil)
		if err != nil {
			return nil, nil, err
		}
		rp, err := EncodeBVProp(width, *p.Right, nil)
		if err != nil {
			return nil, nil, err
		}
		if _, lpf, err := proveGroundBVProp(ws, width, *p.Left); err == nil {
			return MkOr(lp, rp), MkOrInl(lp, rp, lpf), nil
		}
		if _, rpf, err := proveGroundBVProp(ws, width, *p.Right); err == nil {
			return MkOr(lp, rp), MkOrInr(lp, rp, rpf), nil
		}
		return nil, nil, fmt.Errorf("auto/bv: ground disjunction is false")
	case BVPropImplies:
		lp, err := EncodeBVProp(width, *p.Left, nil)
		if err != nil {
			return nil, nil, err
		}
		rp, err := EncodeBVProp(width, *p.Right, nil)
		if err != nil {
			return nil, nil, err
		}
		if _, rpf, err := proveGroundBVProp(ws, width, *p.Right); err == nil {
			return kernel.Arrow(lp, rp), kernel.Lam("_", lp, Shift(rpf, 1, 0)), nil
		}
		if _, npf, err := proveGroundBVProp(ws, width, BVNotProp(*p.Left)); err == nil {
			return kernel.Arrow(lp, rp), kernel.Lam("hl", lp, MkFalseRec(LevelZero, Shift(rp, 1, 0), kernel.App(Shift(npf, 1, 0), kernel.Var(0)))), nil
		}
		return nil, nil, fmt.Errorf("auto/bv: ground implication is false")
	case BVPropNot:
		if p.Sub.Kind == BVPropEq {
			return proveGroundBVNe(ws, width, p.Sub.LHS, p.Sub.RHS)
		}
		if p.Sub.Kind == BVPropNe {
			eqP, eqPf, err := ProveBitVecEq(nil, width, nil, p.Sub.LHS, p.Sub.RHS)
			if err != nil {
				return nil, nil, err
			}
			return MkNot(MkNot(eqP)), kernel.Lam("hne", MkNot(eqP), kernel.App(kernel.Var(0), Shift(eqPf, 1, 0))), nil
		}
		return nil, nil, fmt.Errorf("auto/bv: unsupported ground negation of kind %d", p.Sub.Kind)
	default:
		return nil, nil, fmt.Errorf("auto/bv: unsupported ground BVProp kind %d", p.Kind)
	}
}

func proveSymbolicBVImpliesEq(ws bvWidthSpec, width string, vars []string, pLHS, pRHS, gLHS, gRHS BVExpr) (kernel.Term, kernel.Term, error) {
	bl := newBVBlaster(ws, vars)
	pLWires, err := bl.blastExpr(pLHS)
	if err != nil {
		return nil, nil, err
	}
	pRWires, err := bl.blastExpr(pRHS)
	if err != nil {
		return nil, nil, err
	}
	gLWires, err := bl.blastExpr(gLHS)
	if err != nil {
		return nil, nil, err
	}
	gRWires, err := bl.blastExpr(gRHS)
	if err != nil {
		return nil, nil, err
	}

	nBits := len(vars) * ws.bits
	varMap := buildBVVarMap(ws, vars, nBits)
	pLT, err := EncodeBVExpr(width, pLHS, varMap)
	if err != nil {
		return nil, nil, err
	}
	pRT, err := EncodeBVExpr(width, pRHS, varMap)
	if err != nil {
		return nil, nil, err
	}
	gLT, err := EncodeBVExpr(width, gLHS, varMap)
	if err != nil {
		return nil, nil, err
	}
	gRT, err := EncodeBVExpr(width, gRHS, varMap)
	if err != nil {
		return nil, nil, err
	}

	bvTy := kernel.Const(opsem.BitVecType)
	boolTy := kernel.Const(opsem.BoolType)
	premTy := MkEq(LevelOne, bvTy, pLT, pRT)
	goalTy := MkEq(LevelOne, bvTy, gLT, gRT)

	// Pass per-bit Eq hypotheses hbit_0 .. hbit_{W-1} as parameters inside wrapGateRedexes
	// (extraOuter = 1 for hprem, extraInner = ws.bits for hbit_0..hbit_{W-1}), and apply
	// them OUTSIDE wrapGateRedexes where opaque gates beta-reduce to definitional pLT/pRT bits!
	gateEnd := nBits + 1 + 2*len(bl.bindings)
	extraClauses := make([]extraSatClause, 0, 2*ws.bits)
	for i := 0; i < ws.bits; i++ {
		bitPos := gateEnd + i
		lw := pLWires[i]
		rw := pRWires[i]
		extraClauses = append(extraClauses,
			extraSatClause{
				lits: []int{-lw, rw},
				proofFn: func(totalBinders int) kernel.Term {
					return Apps(kernel.Const(autoBoolEqC1),
						bl.wireVar(lw, 1, totalBinders),
						bl.wireVar(rw, 1, totalBinders),
						kernel.Var(totalBinders-1-bitPos),
					)
				},
			},
			extraSatClause{
				lits: []int{lw, -rw},
				proofFn: func(totalBinders int) kernel.Term {
					return Apps(kernel.Const(autoBoolEqC2),
						bl.wireVar(lw, 1, totalBinders),
						bl.wireVar(rw, 1, totalBinders),
						kernel.Var(totalBinders-1-bitPos),
					)
				},
			},
		)
	}

	innerBody, err := bl.proveWiresEq(vars, gLWires, gRWires, 1, ws.bits, extraClauses)
	if err != nil {
		return nil, nil, err
	}
	// Wrap innerBody in `fun (hbit_0 : Eq Bool pL_0 pR_0) ... (hbit_{W-1} : Eq Bool pL_{W-1} pR_{W-1}) => innerBody`.
	cur := innerBody
	for i := ws.bits - 1; i >= 0; i-- {
		depth := gateEnd + i
		bitEqTy := MkEq(LevelOne, boolTy, bl.wireVar(pLWires[i], 1, depth), bl.wireVar(pRWires[i], 1, depth))
		cur = kernel.Lam(fmt.Sprintf("hbit%d", i), bitEqTy, cur)
	}
	// Wrap in gate redexes, THEN apply to projected bit equalities from hprem (Var(0) at depth nBits+1)!
	wrapped := bl.wrapGateRedexes(cur, 1)
	bitArgs := make([]kernel.Term, ws.bits)
	for i := 0; i < ws.bits; i++ {
		proj := kernel.Lam("v", bvTy, Apps(kernel.Const(autoBoolListNth), EncodeNat(i), kernel.App(kernel.Const(opsem.BitVecBits), kernel.Var(0))))
		bitArgs[i] = MkCongrArg(LevelOne, LevelOne, bvTy, boolTy, proj, Shift(pLT, 1, 0), Shift(pRT, 1, 0), kernel.Var(0))
	}
	proofBody := kernel.Lam("hprem", premTy, Apps(wrapped, bitArgs...))
	propBody := kernel.Arrow(premTy, goalTy)
	prop, proof := wrapBVBitTelescope(ws, vars, propBody, proofBody)
	return prop, proof, nil
}

func proveSymbolicBVNe(ws bvWidthSpec, width string, vars []string, lhs, rhs BVExpr) (kernel.Term, kernel.Term, error) {
	bl := newBVBlaster(ws, vars)
	lWires, err := bl.blastExpr(lhs)
	if err != nil {
		return nil, nil, err
	}
	rWires, err := bl.blastExpr(rhs)
	if err != nil {
		return nil, nil, err
	}

	nBits := len(vars) * ws.bits
	varMap := buildBVVarMap(ws, vars, nBits)
	lt, err := EncodeBVExpr(width, lhs, varMap)
	if err != nil {
		return nil, nil, err
	}
	rt, err := EncodeBVExpr(width, rhs, varMap)
	if err != nil {
		return nil, nil, err
	}

	bvTy := kernel.Const(opsem.BitVecType)
	boolTy := kernel.Const(opsem.BoolType)
	bTrue := kernel.Const(opsem.BoolTrue)
	eqTy := MkEq(LevelOne, bvTy, lt, rt)

	clauses := make([][]int, 0, len(bl.clauses)+2*ws.bits)
	for _, cl := range bl.clauses {
		clauses = append(clauses, cl.lits)
	}
	for i := 0; i < ws.bits; i++ {
		clauses = append(clauses,
			[]int{-lWires[i], rWires[i]},
			[]int{lWires[i], -rWires[i]},
		)
	}

	numWires := bl.nextWire - 1
	sat, model, trace := SolveCNF(numWires, clauses)
	if sat {
		return nil, nil, fmt.Errorf("auto/bv: disequality does not hold (counterexample: %s)", bl.formatModelCounterexample(vars, model))
	}

	// Extra outer binder: heq (pos nBits); extra inner binders: hbit_0..hbit_{W-1} (pos gateEnd..gateEnd+W-1).
	gateEnd := nBits + 1 + 2*len(bl.bindings)
	totalBinders := gateEnd + ws.bits
	atoms := make([]kernel.Term, numWires)
	for w := 1; w <= numWires; w++ {
		atoms[w-1] = MkEq(LevelOne, boolTy, bl.wireVar(w, 1, totalBinders), bTrue)
	}
	resProof, err := CompileResolutionProof(CNFGoal{Atoms: atoms, Clauses: clauses}, trace)
	if err != nil {
		return nil, nil, fmt.Errorf("auto/bv: compile symbolic BVNe SAT proof: %w", err)
	}

	args := make([]kernel.Term, 0, len(clauses))
	for _, cl := range bl.clauses {
		args = append(args, bl.clauseProof(cl, 1, totalBinders))
	}
	for i := 0; i < ws.bits; i++ {
		hBitEq := kernel.Var(totalBinders - 1 - (gateEnd + i))
		args = append(args,
			Apps(kernel.Const(autoBoolEqC1), bl.wireVar(lWires[i], 1, totalBinders), bl.wireVar(rWires[i], 1, totalBinders), hBitEq),
			Apps(kernel.Const(autoBoolEqC2), bl.wireVar(lWires[i], 1, totalBinders), bl.wireVar(rWires[i], 1, totalBinders), hBitEq),
		)
	}

	cur := Apps(resProof, args...)
	for i := ws.bits - 1; i >= 0; i-- {
		depth := gateEnd + i
		bitEqTy := MkEq(LevelOne, boolTy, bl.wireVar(lWires[i], 1, depth), bl.wireVar(rWires[i], 1, depth))
		cur = kernel.Lam(fmt.Sprintf("hbit%d", i), bitEqTy, cur)
	}
	wrapped := bl.wrapGateRedexes(cur, 1)
	bitArgs := make([]kernel.Term, ws.bits)
	for i := 0; i < ws.bits; i++ {
		proj := kernel.Lam("v", bvTy, Apps(kernel.Const(autoBoolListNth), EncodeNat(i), kernel.App(kernel.Const(opsem.BitVecBits), kernel.Var(0))))
		bitArgs[i] = MkCongrArg(LevelOne, LevelOne, bvTy, boolTy, proj, Shift(lt, 1, 0), Shift(rt, 1, 0), kernel.Var(0))
	}

	propBody := MkNot(eqTy)
	proofBody := kernel.Lam("heq", eqTy, Apps(wrapped, bitArgs...))
	prop, proof := wrapBVBitTelescope(ws, vars, propBody, proofBody)
	return prop, proof, nil
}
