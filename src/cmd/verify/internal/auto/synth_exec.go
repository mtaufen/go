// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package auto

import (
	"fmt"
	"strconv"
	"strings"

	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/opsem"
)

// assocEntry mirrors CoreGo's List (Prod Nat Val) / VClock association lists.
type assocEntry struct {
	k int
	v kernel.Term
}

func assocLookup(xs []assocEntry, k int) (kernel.Term, bool) {
	for _, e := range xs {
		if e.k == k {
			return e.v, true
		}
	}
	return nil, false
}

func assocWrite(xs []assocEntry, k int, v kernel.Term) []assocEntry {
	out := make([]assocEntry, len(xs))
	copy(out, xs)
	for i := range out {
		if out[i].k == k {
			out[i].v = v
			return out
		}
	}
	return append(out, assocEntry{k: k, v: v})
}

func assocClone(xs []assocEntry) []assocEntry {
	out := make([]assocEntry, len(xs))
	copy(out, xs)
	return out
}

func (e *execSynth) encodeHeap(xs []assocEntry) kernel.Term {
	pairTy := cgProdTy(cgNatTy(), cgValTy())
	cur := cgNil(pairTy)
	for i := len(xs) - 1; i >= 0; i-- {
		cur = cgCons(pairTy, cgPair(cgNatTy(), cgValTy(), e.internNat(xs[i].k), xs[i].v), cur)
	}
	return e.intern("hp", cgHeapTy(), cur)
}

func (e *execSynth) encodeVC(vc []assocEntry) kernel.Term {
	pairTy := cgProdTy(cgNatTy(), cgNatTy())
	cur := cgNil(pairTy)
	for i := len(vc) - 1; i >= 0; i-- {
		cur = cgCons(pairTy, cgPair(cgNatTy(), cgNatTy(), e.internNat(vc[i].k), vc[i].v), cur)
	}
	return e.intern("vc", cgVCTy(), cur)
}

func (e *execSynth) vcTick(vc []assocEntry, tid int) ([]assocEntry, int) {
	cur := 0
	if t, ok := assocLookup(vc, tid); ok {
		if n, ok := cgDecodeNat(t); ok {
			cur = n
		}
	}
	next := cur + 1
	return assocWrite(vc, tid, e.internNat(next)), next
}

type cgCallFrame struct {
	savedLocals []assocEntry
	savedDefers []kernel.Term
	dsts        []int
	rawTerm     kernel.Term
}

type execState struct {
	kind string // "running", "empty", "terminated"
	stmt kernel.Term
	lh   []assocEntry
	vc   []assocEntry
	fs   []cgCallFrame
	gh   []assocEntry
	na   int
	obs  []kernel.Term
}

func (s *execState) clone() *execState {
	out := &execState{
		kind: s.kind,
		stmt: s.stmt,
		lh:   assocClone(s.lh),
		vc:   assocClone(s.vc),
		fs:   append([]cgCallFrame(nil), s.fs...),
		gh:   assocClone(s.gh),
		na:   s.na,
		obs:  append([]kernel.Term(nil), s.obs...),
	}
	return out
}

func (e *execSynth) encodeLoc(s *execState) kernel.Term {
	var fTerms []kernel.Term
	for _, fr := range s.fs {
		fTerms = append(fTerms, fr.rawTerm)
	}
	return e.intern("loc", cgLocTy(),
		cgLoc(e.encodeHeap(s.lh), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), e.encodeVC(s.vc), cgList(cgFrTy(), fTerms...)))
}

func (e *execSynth) encodeObs(obs []kernel.Term) kernel.Term {
	return e.intern("obs", cgListTy(cgValTy()), cgList(cgValTy(), obs...))
}

func (e *execSynth) encodeGlobWithPS(s *execState, ps kernel.Term) kernel.Term {
	emptyMu := e.def(e.prefix+"eMu", cgMuMapTy(), cgNil(cgProdTy(cgNatTy(), cgMuTy())))
	emptyCh := e.def(e.prefix+"eCh", cgChMapTy(), cgNil(cgProdTy(cgNatTy(), cgChTy())))
	emptyAV := e.def(e.prefix+"eAV", cgVCMapTy(), cgNil(cgProdTy(cgNatTy(), cgVCTy())))
	g := cgGlob(e.encodeHeap(s.gh), emptyMu, emptyCh, emptyAV, ps, e.internNat(s.na), e.encodeObs(s.obs))
	if kernel.TermsAlphaEq(ps, cgNil(cgAccTy())) {
		return e.intern("g", cgGTy(), g)
	}
	return g
}

func (e *execSynth) encodeSysCfgFn(tag string, s *execState) kernel.Term {
	h := e.h
	return e.def(tag, h.arr(cgListTy(cgAccTy()), cgSysCfgTy()),
		h.lam("ps", cgListTy(cgAccTy()), func(ps kernel.Term) kernel.Term {
			g := e.encodeGlobWithPS(s, ps)
			switch s.kind {
			case "running":
				return cgSysRun(cgList(cgThTy(), cgTh(EncodeNat(0), e.intern("st", cgStmtTy(), s.stmt), e.encodeLoc(s))), g)
			case "empty":
				return cgSysRun(cgNil(cgThTy()), g)
			default:
				return kernel.App(kernel.Const(opsem.SysConfigTerminated), g)
			}
		}))
}

// noGlobalExprProof builds a proof of Auto.Exec.NoGlobalExpr ex (or error if ex contains Expr.global).
func (e *execSynth) noGlobalExprProof(ex kernel.Term) (kernel.Term, error) {
	hd, args := AppSpine(ex)
	nm, _ := cgConstName(hd)
	switch nm {
	case opsem.ExprGlobal:
		return nil, fmt.Errorf("auto/exec: global variable access in expression not supported in zero-global fast path")
	case opsem.ExprBinary:
		p1, err := e.noGlobalExprProof(args[1])
		if err != nil {
			return nil, err
		}
		p2, err := e.noGlobalExprProof(args[2])
		if err != nil {
			return nil, err
		}
		return MkAndIntro(kernel.App(e.c("NoGlobalExpr"), args[1]), kernel.App(e.c("NoGlobalExpr"), args[2]), p1, p2), nil
	case opsem.ExprUnary, opsem.ExprConv, opsem.ExprSelector:
		idx := 1
		if nm == opsem.ExprSelector {
			idx = 0
		}
		return e.noGlobalExprProof(args[idx])
	case opsem.ExprIndex:
		p1, err := e.noGlobalExprProof(args[0])
		if err != nil {
			return nil, err
		}
		p2, err := e.noGlobalExprProof(args[1])
		if err != nil {
			return nil, err
		}
		return MkAndIntro(kernel.App(e.c("NoGlobalExpr"), args[0]), kernel.App(e.c("NoGlobalExpr"), args[1]), p1, p2), nil
	default:
		return MkTrueIntro(), nil
	}
}

func (e *execSynth) noGlobalExprListProof(es []kernel.Term) (kernel.Term, error) {
	cur := MkTrueIntro()
	curProp := MkTrue()
	for i := len(es) - 1; i >= 0; i-- {
		p, err := e.noGlobalExprProof(es[i])
		if err != nil {
			return nil, err
		}
		pProp := kernel.App(e.c("NoGlobalExpr"), es[i])
		cur = MkAndIntro(pProp, curProp, p, cur)
		curProp = MkAnd(pProp, curProp)
	}
	return cur, nil
}

// buildNoExprRaceFwd constructs a forward proof of CoreGo.NoExprGlobalRace ps vc 0 ex ps.
func (e *execSynth) buildNoExprRaceFwd(ps, vc, ex kernel.Term) (kernel.Term, error) {
	hd, args := AppSpine(ex)
	nm, _ := cgConstName(hd)
	tid := EncodeNat(0)
	switch nm {
	case opsem.ExprIdent:
		return Apps(kernel.Const(opsem.NoExprGlobalRaceIdent), ps, vc, tid, args[0], args[1]), nil
	case opsem.ExprLit:
		return Apps(kernel.Const(opsem.NoExprGlobalRaceLit), ps, vc, tid, args[0]), nil
	case opsem.ExprNil:
		return Apps(kernel.Const(opsem.NoExprGlobalRaceNil), ps, vc, tid, args[0]), nil
	case opsem.ExprClosure:
		return Apps(kernel.Const(opsem.NoExprGlobalRaceClos), ps, vc, tid, args[0]), nil
	case opsem.ExprConv:
		sub, err := e.buildNoExprRaceFwd(ps, vc, args[1])
		if err != nil {
			return nil, err
		}
		return Apps(kernel.Const(opsem.NoExprGlobalRaceConv), ps, ps, vc, tid, args[0], args[1], sub), nil
	case opsem.ExprBinary:
		s1, err := e.buildNoExprRaceFwd(ps, vc, args[1])
		if err != nil {
			return nil, err
		}
		s2, err := e.buildNoExprRaceFwd(ps, vc, args[2])
		if err != nil {
			return nil, err
		}
		return Apps(kernel.Const(opsem.NoExprGlobalRaceBin), ps, ps, ps, vc, tid, args[0], args[1], args[2], s1, s2), nil
	case opsem.ExprUnary:
		sub, err := e.buildNoExprRaceFwd(ps, vc, args[1])
		if err != nil {
			return nil, err
		}
		return Apps(kernel.Const(opsem.NoExprGlobalRaceUn), ps, ps, vc, tid, args[0], args[1], sub), nil
	default:
		return nil, fmt.Errorf("auto/exec: unsupported expr in NoExprGlobalRace: %s", nm)
	}
}

func (e *execSynth) buildNoExprListRaceFwd(ps, vc kernel.Term, es []kernel.Term) (kernel.Term, error) {
	tid := EncodeNat(0)
	cur := Apps(kernel.Const(opsem.NoExprListGlobalRaceNil), ps, vc, tid)
	for i := len(es) - 1; i >= 0; i-- {
		sub, err := e.buildNoExprRaceFwd(ps, vc, es[i])
		if err != nil {
			return nil, err
		}
		tail := cgList(cgExprTy(), es[i+1:]...)
		cur = Apps(kernel.Const(opsem.NoExprListGlobalRaceCons), ps, ps, ps, vc, tid, es[i], tail, sub, cur)
	}
	return cur, nil
}

// buildBitsAddRelFwd builds a forward proof of CoreGo.BitsAddRel carry bs1 bs2 bs3.
func (e *execSynth) internBoolList(bs []bool) kernel.Term {
	if len(bs) == 0 {
		return cgNil(cgBoolTy())
	}
	tl := e.internBoolList(bs[1:])
	return e.intern("bl", cgListTy(cgBoolTy()), cgCons(cgBoolTy(), cgBool(bs[0]), tl))
}

func (e *execSynth) buildBitsAddRelFwd(carry bool, b1, b2 []bool) ([]bool, kernel.Term) {
	if len(b1) == 0 {
		return nil, Apps(kernel.Const(opsem.BitsAddRelNil), cgBool(carry), e.internBoolList(b2))
	}
	x := b1[0]
	var y bool
	var rest2 []bool
	hasY := len(b2) > 0
	if hasY {
		y = b2[0]
		rest2 = b2[1:]
	}
	sum := (x != y) != carry
	nextCarry := (x && y) || (carry && (x != y))
	rs, sub := e.buildBitsAddRelFwd(nextCarry, b1[1:], rest2)
	res := append([]bool{sum}, rs...)
	if !hasY {
		return res, Apps(kernel.Const(opsem.BitsAddRelCons0), cgBool(carry), cgBool(x), e.internBoolList(b1[1:]), e.internBoolList(rs), sub)
	}
	return res, Apps(kernel.Const(opsem.BitsAddRelCons1), cgBool(carry), cgBool(x), cgBool(y), e.internBoolList(b1[1:]), e.internBoolList(rest2), e.internBoolList(rs), sub)
}

func bvBits(width string, val uint64) []bool {
	n := 64
	switch width {
	case "w8":
		n = 8
	case "w16":
		n = 16
	case "w32":
		n = 32
	}
	out := make([]bool, n)
	for i := 0; i < n; i++ {
		out[i] = (val>>uint(i))&1 == 1
	}
	return out
}

func bvWidthConst(width string) kernel.Term {
	return kernel.Const("CoreGo.BitWidth." + width)
}

func maskForWidth(width string, v uint64) uint64 {
	switch width {
	case "w8":
		return v & 0xff
	case "w16":
		return v & 0xffff
	case "w32":
		return v & 0xffffffff
	default:
		return v
	}
}

func signedVal(width string, v uint64) int64 {
	switch width {
	case "w8":
		return int64(int8(v))
	case "w16":
		return int64(int16(v))
	case "w32":
		return int64(int32(v))
	default:
		return int64(v)
	}
}

// evalExprGo evaluates ex in (lh, gh) and returns (valTerm, EvalEq proof).
func (e *execSynth) evalExprGo(lh, gh []assocEntry, ex kernel.Term) (kernel.Term, kernel.Term, error) {
	lhT := e.encodeHeap(lh)
	ghT := e.encodeHeap(gh)
	hd, args := AppSpine(ex)
	nm, _ := cgConstName(hd)
	switch nm {
	case opsem.ExprIdent:
		id, ok := cgDecodeNat(args[0])
		if !ok {
			return nil, nil, fmt.Errorf("auto/exec: non-concrete ident id")
		}
		v, found := assocLookup(lh, id)
		if !found {
			return nil, nil, fmt.Errorf("auto/exec: unbound local var %d", id)
		}
		return v, Apps(kernel.Const(opsem.EvalEqIdent), lhT, ghT, args[0], args[1]), nil
	case opsem.ExprLit:
		lhd, largs := AppSpine(args[0])
		lnm, _ := cgConstName(lhd)
		switch lnm {
		case opsem.LitBool:
			v := kernel.App(kernel.Const(opsem.ValBool), largs[0])
			return v, Apps(kernel.Const(opsem.EvalEqLitBool), lhT, ghT, largs[0]), nil
		case opsem.LitInt:
			v := Apps(kernel.Const(opsem.ValInt), e.compactTerm(largs[0]), largs[1])
			return v, Apps(kernel.Const(opsem.EvalEqLitInt), lhT, ghT, e.compactTerm(largs[0]), largs[1]), nil
		case opsem.LitString:
			v := kernel.App(kernel.Const(opsem.ValString), largs[0])
			return v, Apps(kernel.Const(opsem.EvalEqLitString), lhT, ghT, largs[0]), nil
		}
	case opsem.ExprNil:
		return kernel.Const(opsem.ValNil), Apps(kernel.Const(opsem.EvalEqNil), lhT, ghT, args[0]), nil
	case opsem.ExprClosure:
		v := kernel.App(kernel.Const(opsem.ValClosure), args[0])
		return v, Apps(kernel.Const(opsem.EvalEqClosure), lhT, ghT, args[0]), nil
	case opsem.ExprConv:
		v, sub, err := e.evalExprGo(lh, gh, args[1])
		if err != nil {
			return nil, nil, err
		}
		return v, Apps(kernel.Const(opsem.EvalEqConv), lhT, ghT, args[0], args[1], cgSome(cgValTy(), v), sub), nil
	case opsem.ExprUnary:
		v, sub, err := e.evalExprGo(lh, gh, args[1])
		if err != nil {
			return nil, nil, err
		}
		opNm, _ := cgConstName(args[0])
		var res kernel.Term
		switch opNm {
		case opsem.UnOpNot:
			vhd, vargs := AppSpine(v)
			if vnm, _ := cgConstName(vhd); vnm == opsem.ValBool {
				b, _ := cgDecodeBool(vargs[0])
				res = kernel.App(kernel.Const(opsem.ValBool), cgBool(!b))
			}
		case opsem.UnOpNeg:
			vhd, vargs := AppSpine(v)
			if vnm, _ := cgConstName(vhd); vnm == opsem.ValInt {
				w, val, ok := e.decodeBVTerm(vargs[0])
				if ok {
					res = Apps(kernel.Const(opsem.ValInt), e.internBV(w, maskForWidth(w, uint64(-int64(val)))), vargs[1])
				}
			}
		}
		if res == nil {
			return nil, nil, fmt.Errorf("auto/exec: unsupported unary op %s on %s", opNm, v)
		}
		unPrf := Apps(kernel.Const(opsem.EvalUnOpEqMk), args[0], v, cgSome(cgValTy(), res), e.h.refl(cgOptTy(cgValTy()), cgSome(cgValTy(), res)))
		return res, Apps(kernel.Const(opsem.EvalEqUnary), lhT, ghT, args[0], args[1], v, cgSome(cgValTy(), res), sub, unPrf), nil
	case opsem.ExprBinary:
		v1, sub1, err := e.evalExprGo(lh, gh, args[1])
		if err != nil {
			return nil, nil, err
		}
		v2, sub2, err := e.evalExprGo(lh, gh, args[2])
		if err != nil {
			return nil, nil, err
		}
		res, binPrf, err := e.evalBinOpGo(args[0], v1, v2)
		if err != nil {
			return nil, nil, err
		}
		return res, Apps(kernel.Const(opsem.EvalEqBinary), lhT, ghT, args[0], args[1], args[2], v1, v2, cgSome(cgValTy(), res), sub1, sub2, binPrf), nil
	}
	return nil, nil, fmt.Errorf("auto/exec: unsupported expression %s", nm)
}

func (e *execSynth) decodeBVTerm(t kernel.Term) (string, uint64, bool) {
	if w, v, ok := cgDecodeBV(t); ok {
		return w, v, true
	}
	// Check if t is one of our interned Auto.Exec.bv_<w>_<v> constants.
	if c, ok := t.(kernel.ConstTerm); ok {
		for k, ct := range e.bvCache {
			if ctc, ok := ct.(kernel.ConstTerm); ok && ctc.Name == c.Name {
				if w, numStr, found := strings.Cut(k, "_"); found {
					if v, err := strconv.ParseUint(numStr, 10, 64); err == nil {
						return w, v, true
					}
				}
			}
		}
	}
	return "", 0, false
}

func (e *execSynth) evalBinOpGo(op, v1, v2 kernel.Term) (kernel.Term, kernel.Term, error) {
	opNm, _ := cgConstName(op)
	switch opNm {
	case opsem.BinOpAdd:
		h1, a1 := AppSpine(v1)
		h2, a2 := AppSpine(v2)
		n1, _ := cgConstName(h1)
		n2, _ := cgConstName(h2)
		if n1 != opsem.ValInt || n2 != opsem.ValInt {
			return nil, nil, fmt.Errorf("auto/exec: add expects ints")
		}
		w1, u1, ok1 := e.decodeBVTerm(a1[0])
		w2, u2, ok2 := e.decodeBVTerm(a2[0])
		if !ok1 || !ok2 || w1 != w2 {
			return nil, nil, fmt.Errorf("auto/exec: add bitvec mismatch")
		}
		b1, b2 := bvBits(w1, u1), bvBits(w2, u2)
		_, relPrf := e.buildBitsAddRelFwd(false, b1, b2)
		sumVal := maskForWidth(w1, u1+u2)
		sumBV := e.internBV(w1, sumVal)
		res := Apps(kernel.Const(opsem.ValInt), sumBV, a1[1])
		b1L, b2L, b3L := e.internBoolList(b1), e.internBoolList(b2), e.internBoolList(bvBits(w1, sumVal))
		prf := Apps(kernel.Const(opsem.EvalBinOpEqAdd), bvWidthConst(w1), a1[1], a2[1], b1L, b2L, b3L, relPrf)
		return res, prf, nil
	case opsem.BinOpSub:
		h1, a1 := AppSpine(v1)
		h2, a2 := AppSpine(v2)
		n1, _ := cgConstName(h1)
		n2, _ := cgConstName(h2)
		if n1 != opsem.ValInt || n2 != opsem.ValInt {
			return nil, nil, fmt.Errorf("auto/exec: sub expects ints")
		}
		w1, u1, ok1 := e.decodeBVTerm(a1[0])
		w2, u2, ok2 := e.decodeBVTerm(a2[0])
		if !ok1 || !ok2 || w1 != w2 {
			return nil, nil, fmt.Errorf("auto/exec: sub bitvec mismatch")
		}
		diffVal := maskForWidth(w1, u1-u2)
		res := Apps(kernel.Const(opsem.ValInt), e.internBV(w1, diffVal), a1[1])
		prf := Apps(kernel.Const(opsem.EvalBinOpEqSub), v1, v2, cgSome(cgValTy(), res), e.h.refl(cgOptTy(cgValTy()), cgSome(cgValTy(), res)))
		return res, prf, nil
	case opsem.BinOpMod:
		h1, a1 := AppSpine(v1)
		h2, a2 := AppSpine(v2)
		n1, _ := cgConstName(h1)
		n2, _ := cgConstName(h2)
		if n1 != opsem.ValInt || n2 != opsem.ValInt {
			return nil, nil, fmt.Errorf("auto/exec: mod expects ints")
		}
		w1, u1, ok1 := e.decodeBVTerm(a1[0])
		w2, u2, ok2 := e.decodeBVTerm(a2[0])
		if !ok1 || !ok2 || w1 != w2 || u2 == 0 {
			return nil, nil, fmt.Errorf("auto/exec: mod by zero or mismatch")
		}
		s1, _ := cgDecodeBool(a1[1])
		var rem uint64
		if s1 {
			rem = maskForWidth(w1, uint64(signedVal(w1, u1)%signedVal(w2, u2)))
		} else {
			rem = u1 % u2
		}
		res := Apps(kernel.Const(opsem.ValInt), e.internBV(w1, rem), a1[1])
		prf := Apps(kernel.Const(opsem.EvalBinOpEqMod), v1, v2, cgSome(cgValTy(), res), e.h.refl(cgOptTy(cgValTy()), cgSome(cgValTy(), res)))
		return res, prf, nil
	case opsem.BinOpEq, opsem.BinOpNe:
		eq := e.valsEqual(v1, v2)
		outB := eq
		ctor := opsem.EvalBinOpEqEq
		if opNm == opsem.BinOpNe {
			outB = !eq
			ctor = opsem.EvalBinOpEqNe
		}
		res := kernel.App(kernel.Const(opsem.ValBool), cgBool(outB))
		prf := Apps(kernel.Const(ctor), v1, v2, cgBool(eq), e.h.refl(cgBoolTy(), cgBool(eq)))
		return res, prf, nil
	case opsem.BinOpLt, opsem.BinOpLe:
		h1, a1 := AppSpine(v1)
		h2, a2 := AppSpine(v2)
		n1, _ := cgConstName(h1)
		n2, _ := cgConstName(h2)
		if n1 != opsem.ValInt || n2 != opsem.ValInt {
			return nil, nil, fmt.Errorf("auto/exec: cmp expects ints")
		}
		w1, u1, ok1 := e.decodeBVTerm(a1[0])
		w2, u2, ok2 := e.decodeBVTerm(a2[0])
		if !ok1 || !ok2 || w1 != w2 {
			return nil, nil, fmt.Errorf("auto/exec: cmp bitvec mismatch")
		}
		s1, _ := cgDecodeBool(a1[1])
		var outB bool
		if s1 {
			if opNm == opsem.BinOpLt {
				outB = signedVal(w1, u1) < signedVal(w2, u2)
			} else {
				outB = signedVal(w1, u1) <= signedVal(w2, u2)
			}
		} else {
			if opNm == opsem.BinOpLt {
				outB = u1 < u2
			} else {
				outB = u1 <= u2
			}
		}
		ctor := opsem.EvalBinOpEqLt
		if opNm == opsem.BinOpLe {
			ctor = opsem.EvalBinOpEqLe
		}
		res := kernel.App(kernel.Const(opsem.ValBool), cgBool(outB))
		prf := Apps(kernel.Const(ctor), bvWidthConst(w1), a1[1], a2[1], e.internBoolList(bvBits(w1, u1)), e.internBoolList(bvBits(w2, u2)), cgBool(outB), e.h.refl(cgBoolTy(), cgBool(outB)))
		return res, prf, nil
	case opsem.BinOpLogAnd, opsem.BinOpLogOr:
		h1, a1 := AppSpine(v1)
		h2, a2 := AppSpine(v2)
		n1, _ := cgConstName(h1)
		n2, _ := cgConstName(h2)
		if n1 != opsem.ValBool || n2 != opsem.ValBool {
			return nil, nil, fmt.Errorf("auto/exec: logop expects bools")
		}
		b1, _ := cgDecodeBool(a1[0])
		b2, _ := cgDecodeBool(a2[0])
		var outB bool
		ctor := opsem.EvalBinOpEqLogAnd
		if opNm == opsem.BinOpLogAnd {
			outB = b1 && b2
		} else {
			outB = b1 || b2
			ctor = opsem.EvalBinOpEqLogOr
		}
		res := kernel.App(kernel.Const(opsem.ValBool), cgBool(outB))
		prf := Apps(kernel.Const(ctor), a1[0], a2[0])
		return res, prf, nil
	}
	return nil, nil, fmt.Errorf("auto/exec: unsupported binary op %s", opNm)
}

func boolListTerm(bs []bool) kernel.Term {
	ts := make([]kernel.Term, len(bs))
	for i, b := range bs {
		ts[i] = cgBool(b)
	}
	return cgList(cgBoolTy(), ts...)
}

func (e *execSynth) valsEqual(v1, v2 kernel.Term) bool {
	if kernel.TermsAlphaEq(v1, v2) {
		return true
	}
	h1, a1 := AppSpine(v1)
	h2, a2 := AppSpine(v2)
	n1, _ := cgConstName(h1)
	n2, _ := cgConstName(h2)
	if n1 != n2 || len(a1) != len(a2) {
		return false
	}
	if n1 == opsem.ValInt {
		w1, u1, ok1 := e.decodeBVTerm(a1[0])
		w2, u2, ok2 := e.decodeBVTerm(a2[0])
		s1, _ := cgDecodeBool(a1[1])
		s2, _ := cgDecodeBool(a2[1])
		return ok1 && ok2 && w1 == w2 && u1 == u2 && s1 == s2
	}
	return false
}

func (e *execSynth) evalListGo(lh, gh []assocEntry, es []kernel.Term) ([]kernel.Term, kernel.Term, error) {
	lhT := e.encodeHeap(lh)
	ghT := e.encodeHeap(gh)
	vals := make([]kernel.Term, len(es))
	prfs := make([]kernel.Term, len(es))
	for i, ex := range es {
		v, p, err := e.evalExprGo(lh, gh, ex)
		if err != nil {
			return nil, nil, err
		}
		vals[i] = v
		prfs[i] = p
	}
	cur := Apps(kernel.Const(opsem.EvalListEqNil), lhT, ghT)
	for i := len(es) - 1; i >= 0; i-- {
		cur = Apps(kernel.Const(opsem.EvalListEqCons), lhT, ghT, es[i], cgList(cgExprTy(), es[i+1:]...), vals[i], cgList(cgValTy(), vals[i+1:]...), prfs[i], cur)
	}
	return vals, cur, nil
}

func (e *execSynth) zeroValForType(ty kernel.Term) kernel.Term {
	hd, args := AppSpine(ty)
	nm, _ := cgConstName(hd)
	switch nm {
	case opsem.TypeBool:
		return kernel.App(kernel.Const(opsem.ValBool), cgBool(false))
	case opsem.TypeInt:
		wNm, _ := cgConstName(args[0])
		w := "w64"
		switch wNm {
		case "CoreGo.BitWidth.w8":
			w = "w8"
		case "CoreGo.BitWidth.w16":
			w = "w16"
		case "CoreGo.BitWidth.w32":
			w = "w32"
		}
		return Apps(kernel.Const(opsem.ValInt), e.internBV(w, 0), args[1])
	case opsem.TypeString:
		return kernel.App(kernel.Const(opsem.ValString), EncodeNat(0))
	default:
		return kernel.Const(opsem.ValNil)
	}
}

type stepOutcome struct {
	next      *execState
	isRet     bool
	retVal    kernel.Term
	fwdStep   func(ps kernel.Term) kernel.Term // CoreGo.Step p 0 (run s l (g ps)) (nextCfg ps)
	detStep   func(ps, c2, hAll, hSt kernel.Term) kernel.Term
}

// stepStmtGo executes one CoreGo.Step on s (with s.kind == "running") and returns
// both the forward CoreGo.Step witness and a determinism proof using Auto.Exec.StepInv.
func (e *execSynth) stepStmtGo(pDef kernel.Term, funcs map[int]cgFuncInfo, s *execState) (*stepOutcome, error) {
	h := e.h
	shd, sargs := AppSpine(s.stmt)
	snm, _ := cgConstName(shd)

	// Helper to invoke Auto.Exec.StepInv on hSt and supply one handler per constructor in group gName.
	useGroup := func(gName string, ps, c2, hSt kernel.Term, goal kernel.Term, handlers map[int]func(v func(string) kernel.Term, prems []kernel.Term) kernel.Term) kernel.Term {
		g := cgGroupByName(gName)
		specs := cgStepSpecs()
		specByIdx := make(map[int]cgStepCtorSpec, len(specs))
		for _, sp := range specs {
			specByIdx[sp.idx] = sp
		}
		curCfg := func(ps0 kernel.Term) kernel.Term {
			return cgRunCfg(s.stmt, e.encodeLoc(s), e.encodeGlobWithPS(s, ps0))
		}
		// R : Prog -> Nat -> Cfg -> Cfg -> Prop := fun p0 tid0 c10 c20 => p0 = pDef -> tid0 = 0 -> c10 = curCfg ps -> c20 = c2 -> goal
		R := h.lams([]hBnd{{"p0", cgProgTy()}, {"tid0", cgNatTy()}, {"c10", cgCfgTy()}, {"c20", cgCfgTy()}}, func(w func(string) kernel.Term) kernel.Term {
			return h.arrs(
				h.eq(cgProgTy(), w("p0"), pDef),
				h.eq(cgNatTy(), w("tid0"), EncodeNat(0)),
				h.eq(cgCfgTy(), w("c10"), curCfg(ps)),
				h.eq(cgCfgTy(), w("c20"), c2),
				goal,
			)
		})
		gPrf := Apps(e.c("StepInv"), pDef, EncodeNat(0), curCfg(ps), c2, hSt)
		caseArgs := make([]kernel.Term, 0, len(g.idxs)+1)
		caseArgs = append(caseArgs, R)
		for _, idx := range g.idxs {
			sp := specByIdx[idx]
			fn := handlers[idx]
			caseArgs = append(caseArgs, h.lams(sp.binders, func(v func(string) kernel.Term) kernel.Term {
				prems, concl := sp.build(v)
				_, ca := AppSpine(concl)
				return h.lamPrems(prems, func(hs []kernel.Term) kernel.Term {
					return h.lamPrems([]kernel.Term{
						h.eq(cgProgTy(), ca[0], pDef),
						h.eq(cgNatTy(), ca[1], EncodeNat(0)),
						h.eq(cgCfgTy(), ca[2], curCfg(ps)),
						h.eq(cgCfgTy(), ca[3], c2),
					}, func(eqs []kernel.Term) kernel.Term {
						return fn(v, append(hs, eqs...))
					})
				})
			}))
		}
		return Apps(Apps(gPrf, caseArgs...), h.refl(cgProgTy(), pDef), h.refl(cgNatTy(), EncodeNat(0)), h.refl(cgCfgTy(), curCfg(ps)), h.refl(cgCfgTy(), c2))
	}
	_ = useGroup

	// Dispatch by statement constructor.
	switch snm {
	case opsem.StmtDecl:
		id, ok := cgDecodeNat(sargs[0])
		if !ok {
			return nil, fmt.Errorf("auto/exec: non-concrete decl var id")
		}
		initExpr, hasInit, ok := cgDecodeOpt(sargs[2])
		if !ok {
			return nil, fmt.Errorf("auto/exec: bad decl init option")
		}
		next := s.clone()
		next.stmt = kernel.Const(opsem.StmtSkip)
		if !hasInit {
			zv := e.zeroValForType(sargs[1])
			next.lh = assocWrite(s.lh, id, zv)
			return &stepOutcome{
				next: next,
				fwdStep: func(ps kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.StepDeclZero),
						pDef, EncodeNat(0), sargs[0], sargs[1], zv,
						e.encodeHeap(s.lh), e.encodeHeap(next.lh),
						cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), e.encodeVC(s.vc), cgList(cgFrTy(), frameTerms(s.fs)...),
						e.encodeGlobWithPS(s, ps),
						Apps(kernel.Const(opsem.ZeroValEq+".mk"), sargs[1], zv, e.h.refl(cgValTy(), zv)),
						Apps(kernel.Const(opsem.HeapWriteEqMk), e.encodeHeap(s.lh), sargs[0], zv))
				},
			}, nil
		}
		// StmtDecl with Option.some initExpr:
		nextVC, _ := e.vcTick(s.vc, 0)
		val, evPrf, err := e.evalExprGo(s.lh, s.gh, initExpr)
		if err != nil {
			return nil, err
		}
		next.lh = assocWrite(s.lh, id, val)
		next.vc = nextVC
		return &stepOutcome{
			next: next,
			fwdStep: func(ps kernel.Term) kernel.Term {
				nr, _ := e.buildNoExprRaceFwd(ps, e.encodeVC(nextVC), initExpr)
				return Apps(kernel.Const(opsem.StepDeclInit),
					pDef, EncodeNat(0), sargs[0], sargs[1], initExpr, val,
					e.encodeHeap(s.lh), e.encodeHeap(next.lh),
					cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), e.encodeVC(s.vc), e.encodeVC(nextVC), cgList(cgFrTy(), frameTerms(s.fs)...),
					e.encodeHeap(s.gh), e.c("eMu"), e.c("eCh"), e.c("eAV"), ps, ps, e.internNat(s.na), e.encodeObs(s.obs),
					Apps(kernel.Const(opsem.VCTickEqMk), e.encodeVC(s.vc), EncodeNat(0)),
					nr, evPrf,
					Apps(kernel.Const(opsem.HeapWriteEqMk), e.encodeHeap(s.lh), sargs[0], val))
			},
		}, nil

	case opsem.StmtAssign:
		lhd, largs := AppSpine(sargs[0])
		lnm, _ := cgConstName(lhd)
		if lnm != opsem.ExprIdent {
			return nil, fmt.Errorf("auto/exec: unsupported assign lhs %s", lnm)
		}
		id, ok := cgDecodeNat(largs[0])
		if !ok {
			return nil, fmt.Errorf("auto/exec: non-concrete assign var id")
		}
		nextVC, _ := e.vcTick(s.vc, 0)
		val, evPrf, err := e.evalExprGo(s.lh, s.gh, sargs[1])
		if err != nil {
			return nil, err
		}
		next := s.clone()
		next.stmt = kernel.Const(opsem.StmtSkip)
		next.lh = assocWrite(s.lh, id, val)
		next.vc = nextVC
		return &stepOutcome{
			next: next,
			fwdStep: func(ps kernel.Term) kernel.Term {
				nr, _ := e.buildNoExprRaceFwd(ps, e.encodeVC(nextVC), sargs[1])
				return Apps(kernel.Const(opsem.StepAssignLocal),
					pDef, EncodeNat(0), largs[0], largs[1], sargs[1], val,
					e.encodeHeap(s.lh), e.encodeHeap(next.lh),
					cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), e.encodeVC(s.vc), e.encodeVC(nextVC), cgList(cgFrTy(), frameTerms(s.fs)...),
					e.encodeHeap(s.gh), e.c("eMu"), e.c("eCh"), e.c("eAV"), ps, ps, e.internNat(s.na), e.encodeObs(s.obs),
					Apps(kernel.Const(opsem.VCTickEqMk), e.encodeVC(s.vc), EncodeNat(0)),
					nr, evPrf,
					Apps(kernel.Const(opsem.HeapWriteEqMk), e.encodeHeap(s.lh), largs[0], val))
			},
		}, nil

	case opsem.StmtExpr:
		nextVC, _ := e.vcTick(s.vc, 0)
		val, evPrf, err := e.evalExprGo(s.lh, s.gh, sargs[0])
		if err != nil {
			return nil, err
		}
		next := s.clone()
		next.stmt = kernel.Const(opsem.StmtSkip)
		next.vc = nextVC
		return &stepOutcome{
			next: next,
			fwdStep: func(ps kernel.Term) kernel.Term {
				nr, _ := e.buildNoExprRaceFwd(ps, e.encodeVC(nextVC), sargs[0])
				return Apps(kernel.Const(opsem.StepExprSkip),
					pDef, EncodeNat(0), sargs[0], val,
					e.encodeHeap(s.lh), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), e.encodeVC(s.vc), e.encodeVC(nextVC), cgList(cgFrTy(), frameTerms(s.fs)...),
					e.encodeHeap(s.gh), e.c("eMu"), e.c("eCh"), e.c("eAV"), ps, ps, e.internNat(s.na), e.encodeObs(s.obs),
					Apps(kernel.Const(opsem.VCTickEqMk), e.encodeVC(s.vc), EncodeNat(0)),
					nr, evPrf)
			},
		}, nil

	case opsem.StmtSeq:
		s1, s2 := sargs[0], sargs[1]
		s1hd, s1args := AppSpine(s1)
		s1nm, _ := cgConstName(s1hd)
		if s1nm == opsem.StmtSkip {
			next := s.clone()
			next.stmt = s2
			return &stepOutcome{
				next: next,
				fwdStep: func(ps kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.StepSeqSkip), pDef, EncodeNat(0), s2, e.encodeLoc(s), e.encodeGlobWithPS(s, ps))
				},
			}, nil
		}
		if s1nm == opsem.StmtReturnRun {
			next := s.clone()
			next.stmt = s1
			return &stepOutcome{
				next: next,
				fwdStep: func(ps kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.StepSeqAbortReturn), pDef, EncodeNat(0), s1args[0], s2, e.encodeLoc(s), e.encodeGlobWithPS(s, ps))
				},
			}, nil
		}
		if s1nm == opsem.StmtBranch {
			next := s.clone()
			next.stmt = s1
			return &stepOutcome{
				next: next,
				fwdStep: func(ps kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.StepSeqBranch), pDef, EncodeNat(0), s1args[0], s2, e.encodeLoc(s), e.encodeGlobWithPS(s, ps))
				},
			}, nil
		}
		subState := s.clone()
		subState.stmt = s1
		subOut, err := e.stepStmtGo(pDef, funcs, subState)
		if err != nil {
			return nil, err
		}
		next := subOut.next.clone()
		next.stmt = Apps(kernel.Const(opsem.StmtSeq), subOut.next.stmt, s2)
		return &stepOutcome{
			next: next,
			fwdStep: func(ps kernel.Term) kernel.Term {
				return Apps(kernel.Const(opsem.StepSeqLeft),
					pDef, EncodeNat(0), s1, subOut.next.stmt, s2,
					e.encodeLoc(s), e.encodeLoc(subOut.next),
					e.encodeGlobWithPS(s, ps), e.encodeGlobWithPS(subOut.next, ps),
					Apps(kernel.Const(opsem.CanSeqLeftEqMk), s1, cgBool(true), e.h.refl(cgBoolTy(), cgBool(true))),
					subOut.fwdStep(ps))
			},
		}, nil

	case opsem.StmtIf:
		nextVC, _ := e.vcTick(s.vc, 0)
		val, evPrf, err := e.evalExprGo(s.lh, s.gh, sargs[0])
		if err != nil {
			return nil, err
		}
		vhd, vargs := AppSpine(val)
		if vnm, _ := cgConstName(vhd); vnm != opsem.ValBool {
			return nil, fmt.Errorf("auto/exec: if condition did not evaluate to bool")
		}
		b, _ := cgDecodeBool(vargs[0])
		next := s.clone()
		next.vc = nextVC
		ctor := opsem.StepIfTrue
		if b {
			next.stmt = sargs[1]
		} else {
			next.stmt = sargs[2]
			ctor = opsem.StepIfFalse
		}
		return &stepOutcome{
			next: next,
			fwdStep: func(ps kernel.Term) kernel.Term {
				nr, _ := e.buildNoExprRaceFwd(ps, e.encodeVC(nextVC), sargs[0])
				return Apps(kernel.Const(ctor),
					pDef, EncodeNat(0), sargs[0], sargs[1], sargs[2],
					e.encodeHeap(s.lh), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), e.encodeVC(s.vc), e.encodeVC(nextVC), cgList(cgFrTy(), frameTerms(s.fs)...),
					e.encodeHeap(s.gh), e.c("eMu"), e.c("eCh"), e.c("eAV"), ps, ps, e.internNat(s.na), e.encodeObs(s.obs),
					Apps(kernel.Const(opsem.VCTickEqMk), e.encodeVC(s.vc), EncodeNat(0)),
					nr, evPrf)
			},
		}, nil

	case opsem.StmtFor:
		condExpr, hasCond, ok := cgDecodeOpt(sargs[0])
		if !ok {
			return nil, fmt.Errorf("auto/exec: bad for cond option")
		}
		if !hasCond {
			next := s.clone()
			next.stmt = Apps(kernel.Const(opsem.StmtForRun), sargs[0], sargs[1], sargs[1])
			return &stepOutcome{
				next: next,
				fwdStep: func(ps kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.StepForUncond), pDef, EncodeNat(0), sargs[1], e.encodeLoc(s), e.encodeGlobWithPS(s, ps))
				},
			}, nil
		}
		val, evPrf, err := e.evalExprGo(s.lh, s.gh, condExpr)
		if err != nil {
			return nil, err
		}
		vhd, vargs := AppSpine(val)
		if vnm, _ := cgConstName(vhd); vnm != opsem.ValBool {
			return nil, fmt.Errorf("auto/exec: for condition did not evaluate to bool")
		}
		b, _ := cgDecodeBool(vargs[0])
		next := s.clone()
		if b {
			next.stmt = Apps(kernel.Const(opsem.StmtForRun), sargs[0], sargs[1], sargs[1])
			return &stepOutcome{
				next: next,
				fwdStep: func(ps kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.StepForTrue), pDef, EncodeNat(0), condExpr, sargs[1], e.encodeLoc(s), e.encodeGlobWithPS(s, ps), evPrf)
				},
			}, nil
		}
		next.stmt = kernel.Const(opsem.StmtSkip)
		return &stepOutcome{
			next: next,
			fwdStep: func(ps kernel.Term) kernel.Term {
				return Apps(kernel.Const(opsem.StepForFalse), pDef, EncodeNat(0), condExpr, sargs[1], e.encodeLoc(s), e.encodeGlobWithPS(s, ps), evPrf)
			},
		}, nil

	case opsem.StmtForRun:
		cOpt, body, cur := sargs[0], sargs[1], sargs[2]
		chd, cargs := AppSpine(cur)
		cnm, _ := cgConstName(chd)
		if cnm == opsem.StmtSkip {
			next := s.clone()
			next.stmt = Apps(kernel.Const(opsem.StmtFor), cOpt, body)
			return &stepOutcome{
				next: next,
				fwdStep: func(ps kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.StepForRunSkip), pDef, EncodeNat(0), cOpt, body, e.encodeLoc(s), e.encodeGlobWithPS(s, ps))
				},
			}, nil
		}
		if cnm == opsem.StmtBranch {
			next := s.clone()
			next.stmt = kernel.Const(opsem.StmtSkip)
			return &stepOutcome{
				next: next,
				fwdStep: func(ps kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.StepForRunBreak), pDef, EncodeNat(0), cOpt, body, cargs[0], e.encodeLoc(s), e.encodeGlobWithPS(s, ps))
				},
			}, nil
		}
		if cnm == opsem.StmtReturnRun {
			next := s.clone()
			next.stmt = cur
			return &stepOutcome{
				next: next,
				fwdStep: func(ps kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.StepForRunReturn), pDef, EncodeNat(0), cOpt, body, cargs[0], e.encodeLoc(s), e.encodeGlobWithPS(s, ps))
				},
			}, nil
		}
		subState := s.clone()
		subState.stmt = cur
		subOut, err := e.stepStmtGo(pDef, funcs, subState)
		if err != nil {
			return nil, err
		}
		next := subOut.next.clone()
		next.stmt = Apps(kernel.Const(opsem.StmtForRun), cOpt, body, subOut.next.stmt)
		return &stepOutcome{
			next: next,
			fwdStep: func(ps kernel.Term) kernel.Term {
				return Apps(kernel.Const(opsem.StepForRunStep),
					pDef, EncodeNat(0), cOpt, body, cur, subOut.next.stmt,
					e.encodeLoc(s), e.encodeLoc(subOut.next),
					e.encodeGlobWithPS(s, ps), e.encodeGlobWithPS(subOut.next, ps),
					Apps(kernel.Const(opsem.CanSeqLeftEqMk), cur, cgBool(true), e.h.refl(cgBoolTy(), cgBool(true))),
					subOut.fwdStep(ps))
			},
		}, nil

	case opsem.StmtAssert:
		nextVC, _ := e.vcTick(s.vc, 0)
		val, evPrf, err := e.evalExprGo(s.lh, s.gh, sargs[0])
		if err != nil {
			return nil, err
		}
		vhd, vargs := AppSpine(val)
		if vnm, _ := cgConstName(vhd); vnm != opsem.ValBool {
			return nil, fmt.Errorf("auto/exec: assert expression did not evaluate to bool")
		}
		b, _ := cgDecodeBool(vargs[0])
		if !b {
			return nil, fmt.Errorf("assertion failed: condition evaluated to false")
		}
		next := s.clone()
		next.stmt = kernel.Const(opsem.StmtSkip)
		next.vc = nextVC
		return &stepOutcome{
			next: next,
			fwdStep: func(ps kernel.Term) kernel.Term {
				nr, _ := e.buildNoExprRaceFwd(ps, e.encodeVC(nextVC), sargs[0])
				return Apps(kernel.Const(opsem.StepAssertTrue),
					pDef, EncodeNat(0), sargs[0],
					e.encodeHeap(s.lh), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), e.encodeVC(s.vc), e.encodeVC(nextVC), cgList(cgFrTy(), frameTerms(s.fs)...),
					e.encodeHeap(s.gh), e.c("eMu"), e.c("eCh"), e.c("eAV"), ps, ps, e.internNat(s.na), e.encodeObs(s.obs),
					Apps(kernel.Const(opsem.VCTickEqMk), e.encodeVC(s.vc), EncodeNat(0)),
					nr, evPrf)
			},
		}, nil

	case opsem.StmtObserve:
		nextVC, _ := e.vcTick(s.vc, 0)
		es, ok := cgDecodeList(sargs[0])
		if !ok {
			return nil, fmt.Errorf("auto/exec: bad observe expr list")
		}
		vals, evLPrf, err := e.evalListGo(s.lh, s.gh, es)
		if err != nil {
			return nil, err
		}
		next := s.clone()
		next.stmt = kernel.Const(opsem.StmtSkip)
		next.vc = nextVC
		next.obs = append(append([]kernel.Term(nil), s.obs...), vals...)
		return &stepOutcome{
			next: next,
			fwdStep: func(ps kernel.Term) kernel.Term {
				nr, _ := e.buildNoExprListRaceFwd(ps, e.encodeVC(nextVC), es)
				return Apps(kernel.Const(opsem.StepObserve),
					pDef, EncodeNat(0), sargs[0], cgList(cgValTy(), vals...),
					e.encodeHeap(s.lh), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), e.encodeVC(s.vc), e.encodeVC(nextVC), cgList(cgFrTy(), frameTerms(s.fs)...),
					e.encodeHeap(s.gh), e.c("eMu"), e.c("eCh"), e.c("eAV"), ps, ps, e.internNat(s.na), e.encodeObs(s.obs),
					Apps(kernel.Const(opsem.VCTickEqMk), e.encodeVC(s.vc), EncodeNat(0)),
					nr, evLPrf)
			},
		}, nil

	case opsem.StmtCall:
		dstTerms, ok := cgDecodeList(sargs[0])
		if !ok {
			return nil, fmt.Errorf("auto/exec: bad call dsts")
		}
		var dsts []int
		for _, dt := range dstTerms {
			d, ok := cgDecodeNat(dt)
			if !ok {
				return nil, fmt.Errorf("auto/exec: non-concrete call dst")
			}
			dsts = append(dsts, d)
		}
		fid, ok := cgDecodeNat(sargs[1])
		if !ok {
			return nil, fmt.Errorf("auto/exec: non-concrete call funcId")
		}
		fnInfo, ok := funcs[fid]
		if !ok {
			return nil, fmt.Errorf("auto/exec: unknown callee funcId %d", fid)
		}
		argEs, ok := cgDecodeList(sargs[2])
		if !ok {
			return nil, fmt.Errorf("auto/exec: bad call args")
		}
		nextVC, _ := e.vcTick(s.vc, 0)
		argVs, evLPrf, err := e.evalListGo(s.lh, s.gh, argEs)
		if err != nil {
			return nil, err
		}
		// Bind parameters in reverse order matching CoreGo.BindParamsEq!
		var newLH []assocEntry
		bindPrf := e.buildBindParamsFwd(fnInfo.params, argVs, &newLH)
		frTerm := Apps(kernel.Const(opsem.CallFrameMk), sargs[0], e.encodeHeap(s.lh), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone))
		next := s.clone()
		next.stmt = Apps(kernel.Const(opsem.StmtCallRun), sargs[0], fnInfo.body)
		next.lh = newLH
		next.vc = nextVC
		next.fs = append([]cgCallFrame{{savedLocals: s.lh, dsts: dsts, rawTerm: frTerm}}, s.fs...)
		return &stepOutcome{
			next: next,
			fwdStep: func(ps kernel.Term) kernel.Term {
				nr, _ := e.buildNoExprListRaceFwd(ps, e.encodeVC(nextVC), argEs)
				fnDef := e.intern(fmt.Sprintf("fn%d", fid), cgFuncTy(), fnInfo.rawTerm)
				return Apps(kernel.Const(opsem.StepCall),
					pDef, EncodeNat(0), sargs[0], sargs[1], sargs[2], cgList(cgValTy(), argVs...), fnDef,
					e.encodeHeap(s.lh), e.encodeHeap(newLH),
					cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), e.encodeVC(s.vc), e.encodeVC(nextVC), cgList(cgFrTy(), frameTerms(s.fs)...),
					e.encodeHeap(s.gh), e.c("eMu"), e.c("eCh"), e.c("eAV"), ps, ps, e.internNat(s.na), e.encodeObs(s.obs),
					Apps(kernel.Const(opsem.VCTickEqMk), e.encodeVC(s.vc), EncodeNat(0)),
					nr,
					Apps(kernel.Const(opsem.FuncLookupEqMk), pDef, sargs[1]),
					evLPrf, bindPrf)
			},
		}, nil

	case opsem.StmtCallRun:
		dstsT, body := sargs[0], sargs[1]
		bhd, bargs := AppSpine(body)
		bnm, _ := cgConstName(bhd)
		if bnm == opsem.StmtSkip {
			if len(s.fs) == 0 {
				return nil, fmt.Errorf("auto/exec: callRun skip with empty call stack")
			}
			fr := s.fs[0]
			next := s.clone()
			next.stmt = kernel.Const(opsem.StmtSkip)
			next.lh = fr.savedLocals
			next.fs = s.fs[1:]
			return &stepOutcome{
				next: next,
				fwdStep: func(ps kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.StepCallRunSkip),
						pDef, EncodeNat(0), dstsT,
						e.encodeHeap(s.lh), e.encodeHeap(fr.savedLocals), cgNil(cgDefTy()),
						kernel.Const(opsem.PanicNone), e.encodeVC(s.vc), cgList(cgFrTy(), frameTerms(s.fs[1:])...),
						e.encodeGlobWithPS(s, ps))
				},
			}, nil
		}
		if bnm == opsem.StmtReturnRun {
			if len(s.fs) == 0 {
				return nil, fmt.Errorf("auto/exec: callRun return with empty call stack")
			}
			fr := s.fs[0]
			resEs, ok := cgDecodeList(bargs[0])
			if !ok {
				return nil, fmt.Errorf("auto/exec: bad returnRun expr list")
			}
			if len(resEs) == 0 {
				next := s.clone()
				next.stmt = kernel.Const(opsem.StmtSkip)
				next.lh = fr.savedLocals
				next.fs = s.fs[1:]
				return &stepOutcome{
					next: next,
					fwdStep: func(ps kernel.Term) kernel.Term {
						return Apps(kernel.Const(opsem.StepCallRunReturnVoid),
							pDef, EncodeNat(0), dstsT,
							e.encodeHeap(s.lh), e.encodeHeap(fr.savedLocals), cgNil(cgDefTy()),
							kernel.Const(opsem.PanicNone), e.encodeVC(s.vc), cgList(cgFrTy(), frameTerms(s.fs[1:])...),
							e.encodeGlobWithPS(s, ps))
					},
				}, nil
			}
			nextVC, _ := e.vcTick(s.vc, 0)
			resVs, evLPrf, err := e.evalListGo(s.lh, s.gh, resEs)
			if err != nil {
				return nil, err
			}
			retLH := assocClone(fr.savedLocals)
			bindPrf := e.buildBindParamsOnBaseFwd(fr.savedLocals, fr.dsts, resVs, &retLH)
			next := s.clone()
			next.stmt = kernel.Const(opsem.StmtSkip)
			next.lh = retLH
			next.vc = nextVC
			next.fs = s.fs[1:]
			return &stepOutcome{
				next: next,
				fwdStep: func(ps kernel.Term) kernel.Term {
					nr, _ := e.buildNoExprListRaceFwd(ps, e.encodeVC(nextVC), resEs)
					return Apps(kernel.Const(opsem.StepCallRunReturn),
						pDef, EncodeNat(0), dstsT, bargs[0], cgList(cgValTy(), resVs...),
						e.encodeHeap(s.lh), e.encodeHeap(fr.savedLocals), e.encodeHeap(retLH),
						cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), e.encodeVC(s.vc), e.encodeVC(nextVC), cgList(cgFrTy(), frameTerms(s.fs[1:])...),
						e.encodeHeap(s.gh), e.c("eMu"), e.c("eCh"), e.c("eAV"), ps, ps, e.internNat(s.na), e.encodeObs(s.obs),
						Apps(kernel.Const(opsem.VCTickEqMk), e.encodeVC(s.vc), EncodeNat(0)),
						nr, evLPrf, bindPrf)
				},
			}, nil
		}
		subState := s.clone()
		subState.stmt = body
		subOut, err := e.stepStmtGo(pDef, funcs, subState)
		if err != nil {
			return nil, err
		}
		next := subOut.next.clone()
		next.stmt = Apps(kernel.Const(opsem.StmtCallRun), dstsT, subOut.next.stmt)
		return &stepOutcome{
			next: next,
			fwdStep: func(ps kernel.Term) kernel.Term {
				return Apps(kernel.Const(opsem.StepCallRunStep),
					pDef, EncodeNat(0), dstsT, body, subOut.next.stmt,
					e.encodeLoc(s), e.encodeLoc(subOut.next),
					e.encodeGlobWithPS(s, ps), e.encodeGlobWithPS(subOut.next, ps),
					subOut.fwdStep(ps))
			},
		}, nil

	case opsem.StmtReturn:
		resEs, ok := cgDecodeList(sargs[0])
		if !ok {
			return nil, fmt.Errorf("auto/exec: bad return expr list")
		}
		next := s.clone()
		next.stmt = kernel.App(kernel.Const(opsem.StmtReturnRun), sargs[0])
		if len(resEs) == 0 {
			return &stepOutcome{
				next: next,
				fwdStep: func(ps kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.StepReturnVoidStart), pDef, EncodeNat(0), e.encodeLoc(s), e.encodeGlobWithPS(s, ps))
				},
			}, nil
		}
		return &stepOutcome{
			next: next,
			fwdStep: func(ps kernel.Term) kernel.Term {
				return Apps(kernel.Const(opsem.StepReturnStart), pDef, EncodeNat(0), resEs[0], cgList(cgExprTy(), resEs[1:]...), e.encodeLoc(s), e.encodeGlobWithPS(s, ps))
			},
		}, nil

	case opsem.StmtReturnRun:
		resEs, ok := cgDecodeList(sargs[0])
		if !ok {
			return nil, fmt.Errorf("auto/exec: bad returnRun expr list")
		}
		if len(resEs) == 0 {
			next := s.clone()
			next.kind = "empty"
			return &stepOutcome{
				next:   next,
				isRet:  true,
				retVal: kernel.Const(opsem.ValUnit),
				fwdStep: func(ps kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.StepReturnVoidDone), pDef, EncodeNat(0), e.encodeHeap(s.lh), kernel.Const(opsem.PanicNone), e.encodeVC(s.vc), cgList(cgFrTy(), frameTerms(s.fs)...), e.encodeGlobWithPS(s, ps))
				},
			}, nil
		}
		nextVC, _ := e.vcTick(s.vc, 0)
		val, evPrf, err := e.evalExprGo(s.lh, s.gh, resEs[0])
		if err != nil {
			return nil, err
		}
		next := s.clone()
		next.kind = "empty"
		next.vc = nextVC
		return &stepOutcome{
			next:   next,
			isRet:  true,
			retVal: val,
			fwdStep: func(ps kernel.Term) kernel.Term {
				nr, _ := e.buildNoExprRaceFwd(ps, e.encodeVC(nextVC), resEs[0])
				return Apps(kernel.Const(opsem.StepReturnDone),
					pDef, EncodeNat(0), resEs[0], cgList(cgExprTy(), resEs[1:]...), val,
					e.encodeHeap(s.lh), kernel.Const(opsem.PanicNone), e.encodeVC(s.vc), e.encodeVC(nextVC), cgList(cgFrTy(), frameTerms(s.fs)...),
					e.encodeHeap(s.gh), e.c("eMu"), e.c("eCh"), e.c("eAV"), ps, ps, e.internNat(s.na), e.encodeObs(s.obs),
					Apps(kernel.Const(opsem.VCTickEqMk), e.encodeVC(s.vc), EncodeNat(0)),
					nr, evPrf)
			},
		}, nil

	case opsem.StmtPanic:
		return nil, fmt.Errorf("panic statement reached during symbolic execution")
	}

	return nil, fmt.Errorf("auto/exec: unsupported statement %s", snm)
}

func frameTerms(fs []cgCallFrame) []kernel.Term {
	out := make([]kernel.Term, len(fs))
	for i, f := range fs {
		out[i] = f.rawTerm
	}
	return out
}

func (e *execSynth) buildBindParamsFwd(params []int, vs []kernel.Term, out *[]assocEntry) kernel.Term {
	return e.buildBindParamsOnBaseFwd(nil, params, vs, out)
}

func (e *execSynth) buildBindParamsOnBaseFwd(base []assocEntry, params []int, vs []kernel.Term, out *[]assocEntry) kernel.Term {
	baseT := e.encodeHeap(base)
	if len(params) == 0 {
		*out = assocClone(base)
		return Apps(kernel.Const(opsem.BindParamsEqNilL), baseT, cgList(cgValTy(), vs...))
	}
	if len(vs) == 0 {
		*out = assocClone(base)
		pRest := make([]kernel.Term, len(params)-1)
		for i, p := range params[1:] {
			pRest[i] = e.internNat(p)
		}
		return Apps(kernel.Const(opsem.BindParamsEqNilR), baseT, e.internNat(params[0]), cgList(cgNatTy(), pRest...))
	}
	var h1 []assocEntry
	sub := e.buildBindParamsOnBaseFwd(base, params[1:], vs[1:], &h1)
	h2 := assocWrite(h1, params[0], vs[0])
	*out = h2
	pRest := make([]kernel.Term, len(params)-1)
	for i, p := range params[1:] {
		pRest[i] = e.internNat(p)
	}
	return Apps(kernel.Const(opsem.BindParamsEqCons),
		baseT, e.encodeHeap(h1), e.encodeHeap(h2),
		e.internNat(params[0]), cgList(cgNatTy(), pRest...),
		vs[0], cgList(cgValTy(), vs[1:]...),
		sub, Apps(kernel.Const(opsem.HeapWriteEqMk), e.encodeHeap(h1), e.internNat(params[0]), vs[0]))
}
