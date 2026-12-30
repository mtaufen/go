// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package auto

import (
	"fmt"
	"slices"
	"strconv"
	"strings"

	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/opsem"
)

// hoasBuilder constructs closed kernel.Term values using Higher-Order Abstract
// Syntax (HOAS), eliminating manual de Bruijn index arithmetic.
//
// Each binder allocates a unique negative placeholder VarTerm{Index: -id}.
// When the binder closes, closeHOAS replaces VarTerm{Index: -id} with the
// exact de Bruijn index at the current binder depth.
type hoasBuilder struct {
	nextID   int
	eqPrefix string
}

func (h *hoasBuilder) fresh() (int, kernel.Term) {
	h.nextID++
	id := h.nextID
	return id, kernel.Var(-id)
}

func closeHOAS(t kernel.Term, id, depth int) kernel.Term {
	if t == nil {
		return nil
	}
	switch t := t.(type) {
	case kernel.VarTerm:
		if t.Index == -id {
			return kernel.Var(depth)
		}
		return t
	case kernel.AppTerm:
		return kernel.App(closeHOAS(t.Fn, id, depth), closeHOAS(t.Arg, id, depth))
	case kernel.LamTerm:
		return kernel.Lam(t.Name, closeHOAS(t.Type, id, depth), closeHOAS(t.Body, id, depth+1))
	case kernel.PiTerm:
		return kernel.Pi(t.Name, closeHOAS(t.Type, id, depth), closeHOAS(t.Body, id, depth+1))
	case kernel.LetTerm:
		return kernel.Let(t.Name, closeHOAS(t.Type, id, depth), closeHOAS(t.Val, id, depth), closeHOAS(t.Body, id, depth+1))
	default:
		return t
	}
}

func (h *hoasBuilder) lam(name string, ty kernel.Term, bodyFn func(kernel.Term) kernel.Term) kernel.Term {
	id, v := h.fresh()
	body := bodyFn(v)
	return kernel.Lam(name, ty, closeHOAS(body, id, 0))
}

func (h *hoasBuilder) pi(name string, ty kernel.Term, bodyFn func(kernel.Term) kernel.Term) kernel.Term {
	id, v := h.fresh()
	body := bodyFn(v)
	return kernel.Pi(name, ty, closeHOAS(body, id, 0))
}

func (h *hoasBuilder) arr(a, b kernel.Term) kernel.Term {
	return h.pi("_", a, func(kernel.Term) kernel.Term { return b })
}

func (h *hoasBuilder) arrs(ts ...kernel.Term) kernel.Term {
	if len(ts) == 0 {
		return nil
	}
	cur := ts[len(ts)-1]
	for i := len(ts) - 2; i >= 0; i-- {
		cur = h.arr(ts[i], cur)
	}
	return cur
}

type hBnd struct {
	n  string
	ty kernel.Term
}

func (h *hoasBuilder) pis(bs []hBnd, body func(v func(string) kernel.Term) kernel.Term) kernel.Term {
	env := make(map[string]kernel.Term, len(bs))
	var rec func(i int) kernel.Term
	rec = func(i int) kernel.Term {
		if i == len(bs) {
			return body(func(name string) kernel.Term {
				t, ok := env[name]
				if !ok {
					panic("auto/hoas: unknown binder " + name)
				}
				return t
			})
		}
		return h.pi(bs[i].n, bs[i].ty, func(x kernel.Term) kernel.Term {
			env[bs[i].n] = x
			return rec(i + 1)
		})
	}
	return rec(0)
}

func (h *hoasBuilder) lams(bs []hBnd, body func(v func(string) kernel.Term) kernel.Term) kernel.Term {
	env := make(map[string]kernel.Term, len(bs))
	var rec func(i int) kernel.Term
	rec = func(i int) kernel.Term {
		if i == len(bs) {
			return body(func(name string) kernel.Term {
				t, ok := env[name]
				if !ok {
					panic("auto/hoas: unknown binder " + name)
				}
				return t
			})
		}
		return h.lam(bs[i].n, bs[i].ty, func(x kernel.Term) kernel.Term {
			env[bs[i].n] = x
			return rec(i + 1)
		})
	}
	return rec(0)
}

func (h *hoasBuilder) lamPrems(prems []kernel.Term, body func([]kernel.Term) kernel.Term) kernel.Term {
	hs := make([]kernel.Term, len(prems))
	var rec func(i int) kernel.Term
	rec = func(i int) kernel.Term {
		if i == len(prems) {
			return body(hs)
		}
		return h.lam(fmt.Sprintf("h%d", i), prems[i], func(x kernel.Term) kernel.Term {
			hs[i] = x
			return rec(i + 1)
		})
	}
	return rec(0)
}

// Propositional & equality helpers using HOAS.
func (h *hoasBuilder) eq(ty, a, b kernel.Term) kernel.Term {
	return Apps(kernel.Const("Eq", LevelOne), ty, a, b)
}

func (h *hoasBuilder) refl(ty, a kernel.Term) kernel.Term {
	return Apps(kernel.Const("Eq.refl", LevelOne), ty, a)
}

func (h *hoasBuilder) eqRec(ty, a, mot, base, b, hab kernel.Term) kernel.Term {
	return Apps(kernel.Const("Eq.rec", LevelOne, LevelZero), ty, a, mot, base, b, hab)
}

func (h *hoasBuilder) eqSymm(ty, a, b, hab kernel.Term) kernel.Term {
	if h.eqPrefix != "" {
		return Apps(kernel.Const(h.eqPrefix+"eq_symm"), ty, a, b, hab)
	}
	mot := h.lam("y", ty, func(y kernel.Term) kernel.Term {
		return h.lam("_", h.eq(ty, a, y), func(kernel.Term) kernel.Term {
			return h.eq(ty, y, a)
		})
	})
	return h.eqRec(ty, a, mot, h.refl(ty, a), b, hab)
}

func (h *hoasBuilder) eqTrans(ty, a, b, c, hab, hbc kernel.Term) kernel.Term {
	if h.eqPrefix != "" {
		return Apps(kernel.Const(h.eqPrefix+"eq_trans"), ty, a, b, c, hab, hbc)
	}
	mot := h.lam("y", ty, func(y kernel.Term) kernel.Term {
		return h.lam("_", h.eq(ty, b, y), func(kernel.Term) kernel.Term {
			return h.eq(ty, a, y)
		})
	})
	return h.eqRec(ty, b, mot, hab, c, hbc)
}

func (h *hoasBuilder) eqSubst(ty, pred, a, b, hab, pa kernel.Term) kernel.Term {
	if h.eqPrefix != "" {
		return Apps(kernel.Const(h.eqPrefix+"eq_subst"), ty, pred, a, b, hab, pa)
	}
	mot := h.lam("y", ty, func(y kernel.Term) kernel.Term {
		return h.lam("_", h.eq(ty, a, y), func(kernel.Term) kernel.Term {
			return kernel.App(pred, y)
		})
	})
	return h.eqRec(ty, a, mot, pa, b, hab)
}

func (h *hoasBuilder) congrArg(tyA, tyB, f, a, b, hab kernel.Term) kernel.Term {
	if h.eqPrefix != "" {
		return Apps(kernel.Const(h.eqPrefix+"congr_arg"), tyA, tyB, f, a, b, hab)
	}
	mot := h.lam("y", tyA, func(y kernel.Term) kernel.Term {
		return h.lam("_", h.eq(tyA, a, y), func(kernel.Term) kernel.Term {
			return h.eq(tyB, kernel.App(f, a), kernel.App(f, y))
		})
	})
	return h.eqRec(tyA, a, mot, h.refl(tyB, kernel.App(f, a)), b, hab)
}

func (h *hoasBuilder) andL(a, b, hab kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.AndRec, LevelZero), a, b,
		h.lam("_", MkAnd(a, b), func(kernel.Term) kernel.Term { return a }),
		h.lam("ha", a, func(ha kernel.Term) kernel.Term {
			return h.lam("_", b, func(kernel.Term) kernel.Term { return ha })
		}),
		hab)
}

func (h *hoasBuilder) andR(a, b, hab kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.AndRec, LevelZero), a, b,
		h.lam("_", MkAnd(a, b), func(kernel.Term) kernel.Term { return b }),
		h.lam("_", a, func(kernel.Term) kernel.Term {
			return h.lam("hb", b, func(hb kernel.Term) kernel.Term { return hb })
		}),
		hab)
}

func (h *hoasBuilder) orRec(a, b, target, fl, fr, hab kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.OrRec), a, b,
		h.lam("_", MkOr(a, b), func(kernel.Term) kernel.Term { return target }),
		fl, fr, hab)
}

func (h *hoasBuilder) falseRec(target, hf kernel.Term) kernel.Term {
	return Apps(kernel.Const("False.rec", LevelZero),
		h.lam("_", MkFalse(), func(kernel.Term) kernel.Term { return target }),
		hf)
}

func (h *hoasBuilder) ex(ty, pred kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.Exists, LevelOne), ty, pred)
}

func (h *hoasBuilder) exI(ty, pred, w, hw kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.ExistsMk, LevelOne), ty, pred, w, hw)
}

func (h *hoasBuilder) exRec(ty, pred, target, elimFn, hex kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.ExistsRec, LevelOne), ty, pred,
		h.lam("_", h.ex(ty, pred), func(kernel.Term) kernel.Term { return target }),
		elimFn, hex)
}

// CoreGo type shorthands.
func cgNatTy() kernel.Term    { return kernel.Const(opsem.NatType) }
func cgBoolTy() kernel.Term   { return kernel.Const(opsem.BoolType) }
func cgTyTy() kernel.Term     { return kernel.Const(opsem.TypeType) }
func cgBVTy() kernel.Term     { return kernel.Const(opsem.BitVecType) }
func cgLitTy() kernel.Term    { return kernel.Const(opsem.LitType) }
func cgValTy() kernel.Term    { return kernel.Const(opsem.ValType) }
func cgExprTy() kernel.Term   { return kernel.Const(opsem.ExprType) }
func cgStmtTy() kernel.Term   { return kernel.Const(opsem.StmtType) }
func cgProgTy() kernel.Term   { return kernel.Const(opsem.ProgramType) }
func cgFuncTy() kernel.Term   { return kernel.Const(opsem.FuncType) }
func cgLocTy() kernel.Term    { return kernel.Const(opsem.LocalStateType) }
func cgGTy() kernel.Term      { return kernel.Const(opsem.GlobalStateType) }
func cgCfgTy() kernel.Term    { return kernel.Const(opsem.ConfigType) }
func cgThTy() kernel.Term     { return kernel.Const(opsem.ThreadStateType) }
func cgSysStTy() kernel.Term  { return kernel.Const(opsem.SysStateType) }
func cgSysCfgTy() kernel.Term { return kernel.Const(opsem.SysConfigType) }
func cgTrTy() kernel.Term     { return kernel.Const(opsem.InfTraceType) }
func cgDefTy() kernel.Term    { return kernel.Const(opsem.DeferFrameType) }
func cgFrTy() kernel.Term     { return kernel.Const(opsem.CallFrameType) }
func cgPanTy() kernel.Term    { return kernel.Const(opsem.PanicStateType) }
func cgMuTy() kernel.Term     { return kernel.Const(opsem.MutexStateType) }
func cgChTy() kernel.Term     { return kernel.Const(opsem.ChanStateType) }
func cgAccTy() kernel.Term    { return kernel.Const(opsem.AccessType) }
func cgBopTy() kernel.Term    { return kernel.Const(opsem.BinOpType) }
func cgUopTy() kernel.Term    { return kernel.Const(opsem.UnOpType) }
func cgCkTy() kernel.Term     { return kernel.Const(opsem.CallKindType) }
func cgAoTy() kernel.Term     { return kernel.Const(opsem.AtomicOpType) }
func cgCommTy() kernel.Term   { return kernel.Const(opsem.CommOpType) }
func cgVCTy() kernel.Term     { return kernel.Const(opsem.VClockType) }
func cgVCMapTy() kernel.Term  { return kernel.Const(opsem.VCMapType) }

func cgListTy(a kernel.Term) kernel.Term   { return kernel.App(kernel.Const(opsem.ListType), a) }
func cgOptTy(a kernel.Term) kernel.Term    { return kernel.App(kernel.Const(opsem.OptionType), a) }
func cgProdTy(a, b kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.ProdType), a, b) }
func cgHeapTy() kernel.Term                { return cgListTy(cgProdTy(cgNatTy(), cgValTy())) }
func cgChEntryTy() kernel.Term             { return cgProdTy(cgValTy(), cgVCTy()) }
func cgMuMapTy() kernel.Term               { return cgListTy(cgProdTy(cgNatTy(), cgMuTy())) }
func cgChMapTy() kernel.Term               { return cgListTy(cgProdTy(cgNatTy(), cgChTy())) }
func cgArmTy() kernel.Term                 { return cgProdTy(cgCommTy(), cgStmtTy()) }

func cgNil(ty kernel.Term) kernel.Term          { return kernel.App(kernel.Const(opsem.ListNil), ty) }
func cgCons(ty, hd, tl kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.ListCons), ty, hd, tl) }
func cgList(ty kernel.Term, es ...kernel.Term) kernel.Term {
	cur := cgNil(ty)
	for i := len(es) - 1; i >= 0; i-- {
		cur = cgCons(ty, es[i], cur)
	}
	return cur
}
func cgNone(ty kernel.Term) kernel.Term        { return kernel.App(kernel.Const(opsem.OptionNone), ty) }
func cgSome(ty, v kernel.Term) kernel.Term     { return Apps(kernel.Const(opsem.OptionSome), ty, v) }
func cgPair(a, b, x, y kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.ProdMk), a, b, x, y) }
func cgBool(b bool) kernel.Term {
	if b {
		return kernel.Const(opsem.BoolTrue)
	}
	return kernel.Const(opsem.BoolFalse)
}

func cgRunCfg(s, l, g kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.ConfigRunning), s, l, g)
}
func cgLoc(lh, ds, pan, vc, fs kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.LocalStateMk), lh, ds, pan, vc, fs)
}
func cgGlob(gh, ms, cs, av, ps, na, obs kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.GlobalStateMk), gh, ms, cs, av, ps, na, obs)
}
func cgTh(tid, s, l kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.ThreadStateMk), tid, s, l)
}
func cgSysRun(ths, g kernel.Term) kernel.Term {
	return kernel.App(kernel.Const(opsem.SysConfigRunning), Apps(kernel.Const(opsem.SysStateMk), ths, g))
}
func cgStep(p, tid, c1, c2 kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.Step), p, tid, c1, c2)
}
func cgSysStep(p, c1, c2 kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.SysStep), p, c1, c2)
}
func cgAcc(tid, addr, kind, tm kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.AccessMk), tid, addr, kind, tm)
}

// Term decoders for concrete CoreGo ASTs.
func cgConstName(t kernel.Term) (string, bool) {
	c, ok := t.(kernel.ConstTerm)
	if !ok {
		return "", false
	}
	return c.Name, true
}

func cgDecodeNat(t kernel.Term) (int, bool) {
	n := 0
	cur := t
	for {
		if c, ok := cur.(kernel.ConstTerm); ok {
			if c.Name == opsem.NatZero {
				return n, true
			}
			if rest, found := strings.CutPrefix(c.Name, "Auto.Exec.n_"); found {
				if k, err := strconv.Atoi(rest); err == nil {
					return n + k, true
				}
			}
			return 0, false
		}
		if app, ok := cur.(kernel.AppTerm); ok {
			if c, ok := app.Fn.(kernel.ConstTerm); ok && c.Name == opsem.NatSucc {
				n++
				cur = app.Arg
				continue
			}
		}
		return 0, false
	}
}

func cgDecodeBool(t kernel.Term) (bool, bool) {
	c, ok := t.(kernel.ConstTerm)
	if !ok {
		return false, false
	}
	if c.Name == opsem.BoolTrue {
		return true, true
	}
	if c.Name == opsem.BoolFalse {
		return false, true
	}
	return false, false
}

func cgDecodeList(t kernel.Term) ([]kernel.Term, bool) {
	var out []kernel.Term
	cur := t
	for {
		hd, args := AppSpine(cur)
		nm, ok := cgConstName(hd)
		if !ok {
			return nil, false
		}
		if nm == opsem.ListNil && len(args) == 1 {
			return out, true
		}
		if nm == opsem.ListCons && len(args) == 3 {
			out = append(out, args[1])
			cur = args[2]
			continue
		}
		return nil, false
	}
}

func cgDecodeOpt(t kernel.Term) (kernel.Term, bool, bool) {
	hd, args := AppSpine(t)
	nm, ok := cgConstName(hd)
	if !ok {
		return nil, false, false
	}
	if nm == opsem.OptionNone && len(args) == 1 {
		return nil, false, true
	}
	if nm == opsem.OptionSome && len(args) == 2 {
		return args[1], true, true
	}
	return nil, false, false
}

func cgDecodeBV(t kernel.Term) (width string, val uint64, ok bool) {
	hd, args := AppSpine(t)
	nm, isC := cgConstName(hd)
	if !isC || nm != opsem.BitVecMk || len(args) != 2 {
		return "", 0, false
	}
	wNm, isW := cgConstName(args[0])
	if !isW {
		return "", 0, false
	}
	bits, isL := cgDecodeList(args[1])
	if !isL {
		return "", 0, false
	}
	var v uint64
	for i, bt := range bits {
		b, isB := cgDecodeBool(bt)
		if !isB {
			return "", 0, false
		}
		if b {
			v |= (1 << uint(i))
		}
	}
	switch wNm {
	case "CoreGo.BitWidth.w8":
		return "w8", v, true
	case "CoreGo.BitWidth.w16":
		return "w16", v, true
	case "CoreGo.BitWidth.w32":
		return "w32", v, true
	case "CoreGo.BitWidth.w64":
		return "w64", v, true
	default:
		return "", 0, false
	}
}

type cgFuncInfo struct {
	id      int
	params  []int
	results []int
	body    kernel.Term
	rawTerm kernel.Term
}

func cgParseProgramFuncs(pTerm kernel.Term) (map[int]cgFuncInfo, []kernel.Term, error) {
	hd, args := AppSpine(pTerm)
	nm, ok := cgConstName(hd)
	if !ok || nm != opsem.ProgramMk || len(args) != 3 {
		return nil, nil, fmt.Errorf("auto/exec: unexpected CoreGo.Program term shape")
	}
	globals, ok := cgDecodeList(args[1])
	if !ok {
		return nil, nil, fmt.Errorf("auto/exec: failed to decode Program.globals")
	}
	funcsList, ok := cgDecodeList(args[2])
	if !ok {
		return nil, nil, fmt.Errorf("auto/exec: failed to decode Program.funcs")
	}
	out := make(map[int]cgFuncInfo, len(funcsList))
	for _, ft := range funcsList {
		fhd, fargs := AppSpine(ft)
		fnm, fok := cgConstName(fhd)
		if !fok || fnm != opsem.FuncMk || len(fargs) != 5 {
			return nil, nil, fmt.Errorf("auto/exec: unexpected CoreGo.Func term")
		}
		fid, ok := cgDecodeNat(fargs[0])
		if !ok {
			return nil, nil, fmt.Errorf("auto/exec: failed to decode Func.symId")
		}
		pTerms, ok := cgDecodeList(fargs[1])
		if !ok {
			return nil, nil, fmt.Errorf("auto/exec: failed to decode Func.params")
		}
		var params []int
		for _, pt := range pTerms {
			pid, ok := cgDecodeNat(pt)
			if !ok {
				return nil, nil, fmt.Errorf("auto/exec: failed to decode param id")
			}
			params = append(params, pid)
		}
		rTerms, ok := cgDecodeList(fargs[2])
		if !ok {
			return nil, nil, fmt.Errorf("auto/exec: failed to decode Func.results")
		}
		var results []int
		for _, rt := range rTerms {
			rid, ok := cgDecodeNat(rt)
			if !ok {
				return nil, nil, fmt.Errorf("auto/exec: failed to decode result id")
			}
			results = append(results, rid)
		}
		out[fid] = cgFuncInfo{
			id:      fid,
			params:  params,
			results: results,
			body:    fargs[4],
			rawTerm: ft,
		}
	}
	return out, globals, nil
}

// cgSysConfigObs builds the exact observation projection term used by elab.
func (h *hoasBuilder) sysConfigObs(c kernel.Term) kernel.Term {
	valListTy := cgListTy(cgValTy())
	thListTy := cgListTy(cgThTy())
	sysStateGlobal := func(s kernel.Term) kernel.Term {
		return Apps(kernel.Const(opsem.SysStateRec, LevelOne),
			h.lam("_", cgSysStTy(), func(kernel.Term) kernel.Term { return cgGTy() }),
			h.lam("_", thListTy, func(kernel.Term) kernel.Term {
				return h.lam("g", cgGTy(), func(g kernel.Term) kernel.Term { return g })
			}),
			s,
		)
	}
	return Apps(kernel.Const(opsem.SysConfigRec, LevelOne),
		h.lam("_", cgSysCfgTy(), func(kernel.Term) kernel.Term { return valListTy }),
		h.lam("s", cgSysStTy(), func(s kernel.Term) kernel.Term {
			return kernel.App(kernel.Const(opsem.GlobalObs), sysStateGlobal(s))
		}),
		cgNil(cgValTy()),
		h.lam("g", cgGTy(), func(g kernel.Term) kernel.Term {
			return kernel.App(kernel.Const(opsem.GlobalObs), g)
		}),
		h.lam("_", cgValTy(), func(kernel.Term) kernel.Term {
			return h.lam("g", cgGTy(), func(g kernel.Term) kernel.Term {
				return kernel.App(kernel.Const(opsem.GlobalObs), g)
			})
		}),
		c,
	)
}

// cgTermListEqual checks alpha-equality of two slices of kernel terms.
func cgTermListEqual(a, b []kernel.Term) bool {
	return slices.EqualFunc(a, b, kernel.TermsAlphaEq)
}
