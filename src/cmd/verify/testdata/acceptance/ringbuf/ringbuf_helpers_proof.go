//go:build verify

package ringbuf

import (
	"fmt"

	"github.com/mtaufen/go-verify/proof"
)

func tExE(ty, pred, c, h, fn proof.Term) proof.Term { return tExRec(ty, pred, c, fn, h) }

func tGUnpack(g proof.Term, fn func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term) proof.Term {
	return tApps(tC("CoreGo.GlobalState.rec", tL1),
		tLam("_", gTy(), func(proof.Term) proof.Term { return tProp }),
		tLams([]tBnd{{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}},
			func(w func(string) proof.Term) proof.Term { return fn(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs")) }), g)
}

// rbCtx bundles shared ringbuf proof context passed across state & PC builders.
type rbCtx struct {
	e           *tEnv
	p           proof.Term
	L           *rbVCLib
	I           *rbInvLib
	G           *rbGlobalLib
	fnDef       map[int]proof.Term
	fnBodyRaw   map[int]proof.Term
	fnBodyDef   map[int]proof.Term
	fnParamsDef map[int]proof.Term
	fnLkDef     map[int]proof.Term
	hlHWEq      proof.Term
	hlHWNe      proof.Term
	ghRead      [6]proof.Term
	ghWrite     [5]proof.Term
	ghReadIdx   proof.Term
	ghWriteIdx  proof.Term
	rw          func(proof.Term) proof.Term

	// Core types / constants
	intTy, boolT, akR, akW, emptyDS, emptyFS, pNone proof.Term
	emptyH, emptyMS, emptyCS, emptyAV, emptyPS      proof.Term
	emptyObs, thsTy, vPtr0, vCh10, vPtr6, vMu0      proof.Term
	skipS                                           proof.Term

	// Shared DeclDef lemmas
	eqRunNeUB      proof.Term
	eqRunNeRet     proof.Term
	eqRunNePan     proof.Term
	noGoMatch      proof.Term
	invSeqRet      proof.Term
	liftSeqStep    proof.Term
	liftCrStep     proof.Term
	noUBOfRun      proof.Term
	noPanOfRun     proof.Term
	splitSingleton proof.Term
	tidInMem       proof.Term
	chLk10         proof.Term
	chWr10         proof.Term
	killRend       proof.Term
	muLkNone       proof.Term
	muWrLock       proof.Term
	muLkSome       proof.Term
	muWrUnlock     proof.Term
	muLkOwner      proof.Term
	hlEvalIdent    proof.Term
	evalBinEqInt   proof.Term
	evalBinLeInt   proof.Term
	evalBinAddInt  proof.Term
	evalBinSubInt  proof.Term
	evalBinModInt  proof.Term
	evalListCons   proof.Term
	evalListNil    proof.Term
	frameProp      proof.Term // (owner owner' : Option Nat) (muVC muVC' : VClock) (tid : Nat) -> Prop
	thAllFrame     proof.Term // AllThOK update lemma across non-stepping threads
	accOKAddImm    proof.Term // AccOK tS muVC (tid, addr, read, tm) for addr ∈ {0,1,5}
	accOKAddData   proof.Term // AccOK tS vc (tid, addr, k, vcGet vc tid) for data addr
	stmtPredCache  map[int]proof.Term
	noGoStmtCache  map[string]proof.Term
	natNeCache     map[string]proof.Term
}

func (c *rbCtx) nat(n int) proof.Term                    { return c.rw(mkNat(n)) }
func (c *rbCtx) lApp(a, b proof.Term) proof.Term         { return tApps(tC("List.append"), thTy(), a, b) }
func (c *rbCtx) mkPtr(a proof.Term) proof.Term           { return tApp(tC("CoreGo.Val.ptr"), a) }
func (c *rbCtx) mkChV(a proof.Term) proof.Term           { return tApp(tC("CoreGo.Val.chan"), a) }
func (c *rbCtx) mkMuV(a proof.Term) proof.Term           { return tApp(tC("CoreGo.Val.mutex"), a) }
func (c *rbCtx) mkIntV(bv proof.Term) proof.Term         { return tApps(tC("CoreGo.Val.int"), bv, mkBool(true)) }
func (c *rbCtx) mkBoolV(b bool) proof.Term               { return tApp(tC("CoreGo.Val.bool"), mkBool(b)) }
func (c *rbCtx) lkH(h, id proof.Term) proof.Term         { return tApps(tC("CoreGo.heapLookup"), h, id) }
func (c *rbCtx) wrH(h, id, v proof.Term) proof.Term      { return tApps(tC("CoreGo.heapWrite"), h, id, v) }
func (c *rbCtx) evE(lh, gh, ex proof.Term) proof.Term    { return tApps(tC("CoreGo.evalExpr"), lh, gh, ex) }
func (c *rbCtx) evL(lh, gh, es proof.Term) proof.Term    { return tApps(tC("CoreGo.evalExprList"), lh, gh, es) }
func (c *rbCtx) noGlob(ex proof.Term) proof.Term         { return tApp(tC("T.NoGlobExpr"), ex) }
func (c *rbCtx) noGlobL(es proof.Term) proof.Term        { return tApp(tC("T.NoGlobList"), es) }
func (c *rbCtx) tidIn(t, xs proof.Term) proof.Term       { return tApps(tC("CoreGo.tidInThreads"), t, xs) }
func (c *rbCtx) seqS(a, b proof.Term) proof.Term         { return tApps(tC("CoreGo.Stmt.seq"), a, b) }
func (c *rbCtx) callRunS(ds, b proof.Term) proof.Term    { return tApps(tC("CoreGo.Stmt.callRun"), ds, b) }
func (c *rbCtx) retRunS(es proof.Term) proof.Term        { return tApp(tC("CoreGo.Stmt.returnRun"), es) }
var rbLocFDefs = map[*proof.Builder]proof.Term{}

func (c *rbCtx) mkLocF(lh, vc, fs proof.Term) proof.Term {
	if c.e == nil {
		return c.I.mkLocFree(lh, vc, fs)
	}
	def, ok := rbLocFDefs[c.e.b]
	if !ok {
		def = c.e.def("RB.locF",
			tArrs(heapTy(), vcTy(), listTy(frTy()), locTy()),
			tLams([]tBnd{{"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
				return c.I.mkLocFree(v("lh"), v("vc"), v("fs"))
			}))
		rbLocFDefs[c.e.b] = def
	}
	return tApps(def, lh, vc, fs)
}
func (c *rbCtx) mkStdG(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
	return mkG(gh, ms, cs, av, ps, na, obs)
}

func (c *rbCtx) orChain(ps []proof.Term) proof.Term {
	if len(ps) == 1 {
		return ps[0]
	}
	m := len(ps) / 2
	return tOr(c.orChain(ps[:m]), c.orChain(ps[m:]))
}

func (c *rbCtx) orElim(ps []proof.Term, goal, h proof.Term, fn func(i int, hp proof.Term) proof.Term) proof.Term {
	var rec func(lo, hi int, hp proof.Term) proof.Term
	rec = func(lo, hi int, hp proof.Term) proof.Term {
		if hi-lo == 1 {
			return fn(lo, hp)
		}
		m := lo + (hi-lo)/2
		pl, pr := c.orChain(ps[lo:m]), c.orChain(ps[m:hi])
		return tOrRec(pl, pr, goal,
			tLam("hl", pl, func(hl proof.Term) proof.Term { return rec(lo, m, hl) }),
			tLam("hr", pr, func(hr proof.Term) proof.Term { return rec(m, hi, hr) }), hp)
	}
	return rec(0, len(ps), h)
}

func (c *rbCtx) orIntro(ps []proof.Term, idx int, h proof.Term) proof.Term {
	var rec func(lo, hi int) proof.Term
	rec = func(lo, hi int) proof.Term {
		if hi-lo == 1 {
			return h
		}
		m := lo + (hi-lo)/2
		pl, pr := c.orChain(ps[lo:m]), c.orChain(ps[m:hi])
		if idx < m {
			return tOrInl(pl, pr, rec(lo, m))
		}
		return tOrInr(pl, pr, rec(m, hi))
	}
	return rec(0, len(ps))
}

func (c *rbCtx) natNe(a, b int) proof.Term {
	return tApps(c.L.natBeqFalseNe, c.nat(a), c.nat(b), tRefl(boolTy(), mkBool(false)))
}

func (c *rbCtx) stmtTag(s proof.Term) int {
	hd, _ := tUnfold(s)
	names := []string{
		"CoreGo.Stmt.skip", "CoreGo.Stmt.decl", "CoreGo.Stmt.assign", "CoreGo.Stmt.expr",
		"CoreGo.Stmt.seq", "CoreGo.Stmt.if", "CoreGo.Stmt.for", "CoreGo.Stmt.select",
		"CoreGo.Stmt.return", "CoreGo.Stmt.returnRun", "CoreGo.Stmt.send", "CoreGo.Stmt.close",
		"CoreGo.Stmt.go", "CoreGo.Stmt.defer", "CoreGo.Stmt.panic", "CoreGo.Stmt.panicRun",
		"CoreGo.Stmt.lock", "CoreGo.Stmt.unlock", "CoreGo.Stmt.atomicStore", "CoreGo.Stmt.atomicLoad",
		"CoreGo.Stmt.atomicAdd", "CoreGo.Stmt.atomicCAS", "CoreGo.Stmt.label", "CoreGo.Stmt.branch",
		"CoreGo.Stmt.assert", "CoreGo.Stmt.observe", "CoreGo.Stmt.call", "CoreGo.Stmt.callRun",
		"CoreGo.Stmt.forRun", "CoreGo.Stmt.recvOk", "CoreGo.Stmt.allocStruct", "CoreGo.Stmt.initMutex",
		"CoreGo.Stmt.makeSlice", "CoreGo.Stmt.len", "CoreGo.Stmt.copy", "CoreGo.Stmt.atomicLoadPtr",
		"CoreGo.Stmt.atomicAddPtr",
	}
	for i, nm := range names {
		if hd.Name == nm {
			return i
		}
	}
	return -1
}

func (c *rbCtx) stmtPred(tag int) proof.Term {
	if p, ok := c.stmtPredCache[tag]; ok {
		return p
	}
	p := c.e.def(fmt.Sprintf("RB.st_is_%d", tag), tArr(stmtTy(), tProp),
		tLam("x", stmtTy(), func(x proof.Term) proof.Term {
			return tStmtMatchProp(tFalse(), map[int]func([]proof.Term) proof.Term{
				tag: func([]proof.Term) proof.Term { return tTrue() },
			}, x)
		}))
	c.stmtPredCache[tag] = p
	return p
}

func (c *rbCtx) stmtNeSkip(s proof.Term) proof.Term {
	pr := c.stmtPred(c.stmtTag(s))
	return tLam("h", tEq(stmtTy(), s, c.skipS), func(h proof.Term) proof.Term {
		return tEqSubst(stmtTy(), s, c.skipS, func(x proof.Term) proof.Term { return tApp(pr, x) }, tTrueIntro(), h)
	})
}

func (c *rbCtx) stmtNePanicRun(s proof.Term) proof.Term {
	pr := c.stmtPred(c.stmtTag(s))
	return tLam("ve", exprTy(), func(ve proof.Term) proof.Term {
		tgt := tApp(tC("CoreGo.Stmt.panicRun"), ve)
		return tLam("h", tEq(stmtTy(), s, tgt), func(h proof.Term) proof.Term {
			return tEqSubst(stmtTy(), s, tgt, func(x proof.Term) proof.Term { return tApp(pr, x) }, tTrueIntro(), h)
		})
	})
}

func (c *rbCtx) stmtNeReturnRun(s proof.Term) proof.Term {
	pr := c.stmtPred(c.stmtTag(s))
	return tLam("res", listTy(exprTy()), func(res proof.Term) proof.Term {
		tgt := tApp(tC("CoreGo.Stmt.returnRun"), res)
		return tLam("h", tEq(stmtTy(), s, tgt), func(h proof.Term) proof.Term {
			return tEqSubst(stmtTy(), s, tgt, func(x proof.Term) proof.Term { return tApp(pr, x) }, tTrueIntro(), h)
		})
	})
}

func (c *rbCtx) stmtNeBranch(s proof.Term) proof.Term {
	pr := c.stmtPred(c.stmtTag(s))
	return tLam("lbl", natTy(), func(lbl proof.Term) proof.Term {
		tgt := tApp(tC("CoreGo.Stmt.branch"), lbl)
		return tLam("h", tEq(stmtTy(), s, tgt), func(h proof.Term) proof.Term {
			return tEqSubst(stmtTy(), s, tgt, func(x proof.Term) proof.Term { return tApp(pr, x) }, tTrueIntro(), h)
		})
	})
}

func (c *rbCtx) mkNoGoStmt(s proof.Term) proof.Term {
	var kb []byte
	tStructKey(s, &kb)
	k := string(kb)
	if pr, ok := c.noGoStmtCache[k]; ok {
		return pr
	}
	hd, sa := tUnfold(s)
	var pr proof.Term
	switch hd.Name {
	case "CoreGo.Stmt.seq":
		pr = c.mkNoGoStmt(sa[0])
	case "CoreGo.Stmt.callRun":
		pr = c.mkNoGoStmt(sa[1])
	case "CoreGo.Stmt.forRun":
		pr = c.mkNoGoStmt(sa[2])
	case "CoreGo.Stmt.go":
		panic("mkNoGoStmt called on Stmt.go")
	default:
		pr = tTrueIntro()
	}
	c.noGoStmtCache[k] = pr
	return pr
}

// mkNoGlobExprFixed proves T.NoGlobExpr for concrete ringbuf expressions.
func (c *rbCtx) mkNoGlobExprFixed(ex proof.Term) proof.Term {
	hd, ea := tUnfold(ex)
	switch hd.Name {
	case "CoreGo.Expr.global":
		panic("unexpected global expr in ringbuf")
	case "CoreGo.Expr.ident", "CoreGo.Expr.lit", "CoreGo.Expr.makeChan":
		return tTrueIntro()
	case "CoreGo.Expr.selector", "CoreGo.Expr.recv", "CoreGo.Expr.unary", "CoreGo.Expr.deref", "CoreGo.Expr.addrOf":
		return c.mkNoGlobExprFixed(ea[0])
	case "CoreGo.Expr.binary":
		return tAndI(c.noGlob(ea[1]), c.noGlob(ea[2]), c.mkNoGlobExprFixed(ea[1]), c.mkNoGlobExprFixed(ea[2]))
	case "CoreGo.Expr.index":
		return tAndI(c.noGlob(ea[0]), c.noGlob(ea[1]), c.mkNoGlobExprFixed(ea[0]), c.mkNoGlobExprFixed(ea[1]))
	default:
		return tTrueIntro()
	}
}

func (c *rbCtx) mkNoGlobList(es proof.Term) proof.Term {
	items, _ := tDecodeList(es)
	var rec func(i int) proof.Term
	rec = func(i int) proof.Term {
		if i == len(items) {
			return tTrueIntro()
		}
		rest := mkNil(exprTy())
		if i+1 < len(items) {
			rest = mkList(exprTy(), items[i+1:]...)
		}
		return tAndI(c.noGlob(items[i]), c.noGlobL(rest), c.mkNoGlobExprFixed(items[i]), rec(i+1))
	}
	return rec(0)
}

func (c *rbCtx) mkRunExists(c2 proof.Term, R func(s, l, g proof.Term) proof.Term) proof.Term {
	return tEx(stmtTy(), tLam("s'", stmtTy(), func(s proof.Term) proof.Term {
		return tEx(locTy(), tLam("l'", locTy(), func(l proof.Term) proof.Term {
			return tEx(gTy(), tLam("g'", gTy(), func(g proof.Term) proof.Term {
				return tAnd(tEq(cfgTy(), c2, mkRunCfg(s, l, g)), R(s, l, g))
			}))
		}))
	}))
}

func (c *rbCtx) mkRunExistsI(s, l, g, heq, hR proof.Term, R func(s, l, g proof.Term) proof.Term, c2 proof.Term) proof.Term {
	return tExI(stmtTy(), tLam("s'", stmtTy(), func(sx proof.Term) proof.Term {
		return tEx(locTy(), tLam("l'", locTy(), func(lx proof.Term) proof.Term {
			return tEx(gTy(), tLam("g'", gTy(), func(gx proof.Term) proof.Term {
				return tAnd(tEq(cfgTy(), c2, mkRunCfg(sx, lx, gx)), R(sx, lx, gx))
			}))
		}))
	}), s,
		tExI(locTy(), tLam("l'", locTy(), func(lx proof.Term) proof.Term {
			return tEx(gTy(), tLam("g'", gTy(), func(gx proof.Term) proof.Term {
				return tAnd(tEq(cfgTy(), c2, mkRunCfg(s, lx, gx)), R(s, lx, gx))
			}))
		}), l,
			tExI(gTy(), tLam("g'", gTy(), func(gx proof.Term) proof.Term {
				return tAnd(tEq(cfgTy(), c2, mkRunCfg(s, l, gx)), R(s, l, gx))
			}), g, tAndI(tEq(cfgTy(), c2, mkRunCfg(s, l, g)), R(s, l, g), heq, hR))))
}

func (c *rbCtx) initHelpers() {
	e, L, I, G := c.e, c.L, c.I, c.G
	c.intTy = tApps(tC("CoreGo.Type.int"), tC("CoreGo.BitWidth.w64"), mkBool(true))
	c.boolT = tC("CoreGo.Type.bool")
	c.akR = tC("CoreGo.AccessKind.read")
	c.akW = tC("CoreGo.AccessKind.write")
	c.emptyDS = mkNil(defTy())
	c.emptyFS = mkNil(frTy())
	c.pNone = tC("CoreGo.PanicState.none")
	c.emptyH = mkNil(prodTy(natTy(), valTy()))
	c.emptyMS = mkNil(prodTy(natTy(), muTy()))
	c.emptyCS = mkNil(prodTy(natTy(), chTy()))
	c.emptyAV = mkNil(prodTy(natTy(), vcTy()))
	c.emptyPS = mkNil(accTy())
	c.emptyObs = mkNil(valTy())
	c.thsTy = listTy(thTy())
	c.vPtr0 = c.mkPtr(L.nat0)
	c.vCh10 = c.mkChV(L.nat10)
	c.vPtr6 = c.mkPtr(L.nat6)
	c.vMu0 = c.mkMuV(L.nat0)
	c.skipS = tC("CoreGo.Stmt.skip")
	isCfgRunFn := func(cfg proof.Term) proof.Term {
		return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return tProp }),
			tLam("_", stmtTy(), func(proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tTrue() }) }) }),
			tFalse(),
			tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }),
			tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }),
			cfg)
	}
	c.eqRunNeUB = e.def("RB.eq_cfg_run_ne_ub",
		tPis([]tBnd{{"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tNot(tEq(cfgTy(), mkRunCfg(v("s"), v("l"), v("g")), tC("CoreGo.Config.ub")))
		}),
		tLams([]tBnd{{"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", tEq(cfgTy(), mkRunCfg(v("s"), v("l"), v("g")), tC("CoreGo.Config.ub")), func(h proof.Term) proof.Term {
				return tEqSubst(cfgTy(), mkRunCfg(v("s"), v("l"), v("g")), tC("CoreGo.Config.ub"), isCfgRunFn, tTrueIntro(), h)
			})
		}))
	c.eqRunNeRet = e.def("RB.eq_cfg_run_ne_ret",
		tPis([]tBnd{{"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"rv", valTy()}, {"gp", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tNot(tEq(cfgTy(), mkRunCfg(v("s"), v("l"), v("g")), tApps(tC("CoreGo.Config.returned"), v("rv"), v("gp"))))
		}),
		tLams([]tBnd{{"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"rv", valTy()}, {"gp", gTy()}}, func(v func(string) proof.Term) proof.Term {
			tgt := tApps(tC("CoreGo.Config.returned"), v("rv"), v("gp"))
			return tLam("h", tEq(cfgTy(), mkRunCfg(v("s"), v("l"), v("g")), tgt), func(h proof.Term) proof.Term {
				return tEqSubst(cfgTy(), mkRunCfg(v("s"), v("l"), v("g")), tgt, isCfgRunFn, tTrueIntro(), h)
			})
		}))
	c.eqRunNePan = e.def("RB.eq_cfg_run_ne_pan",
		tPis([]tBnd{{"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"pv", valTy()}, {"gp", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tNot(tEq(cfgTy(), mkRunCfg(v("s"), v("l"), v("g")), tApps(tC("CoreGo.Config.panicked"), v("pv"), v("gp"))))
		}),
		tLams([]tBnd{{"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"pv", valTy()}, {"gp", gTy()}}, func(v func(string) proof.Term) proof.Term {
			tgt := tApps(tC("CoreGo.Config.panicked"), v("pv"), v("gp"))
			return tLam("h", tEq(cfgTy(), mkRunCfg(v("s"), v("l"), v("g")), tgt), func(h proof.Term) proof.Term {
				return tEqSubst(cfgTy(), mkRunCfg(v("s"), v("l"), v("g")), tgt, isCfgRunFn, tTrueIntro(), h)
			})
		}))
	c.noGoMatch = tC("T.noGoMatch")
	c.stmtPredCache = map[int]proof.Term{}
	c.noGoStmtCache = map[string]proof.Term{}
	c.natNeCache = map[string]proof.Term{}

	// RB.canSeqLeft_ret_false & RB.inv_seq_ret
	canSeqFalse := e.def("RB.canSeqLeft_ret_false",
		tPi("res", listTy(exprTy()), func(res proof.Term) proof.Term {
			return tNot(tApps(tC("CoreGo.CanSeqLeftEq"), c.retRunS(res), mkBool(true)))
		}),
		tLam("res", listTy(exprTy()), func(res proof.Term) proof.Term {
			return tLam("h", tApps(tC("CoreGo.CanSeqLeftEq"), c.retRunS(res), mkBool(true)), func(h proof.Term) proof.Term {
				return tApp(L.eqBoolFNeT, h)
			})
		}))
	c.invSeqRet = e.def("RB.inv_seq_ret",
		tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"res", listTy(exprTy())}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			st := c.seqS(c.retRunS(v("res")), v("s2"))
			return tArrs(
				tNot(mkStep(v("p"), v("tid"), mkRunCfg(c.retRunS(v("res")), v("l"), v("g")), tC("CoreGo.Config.ub"))),
				mkStep(v("p"), v("tid"), mkRunCfg(st, v("l"), v("g")), v("c2")),
				tEq(cfgTy(), v("c2"), mkRunCfg(c.retRunS(v("res")), v("l"), v("g"))))
		}),
		tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"res", listTy(exprTy())}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			st := c.seqS(c.retRunS(v("res")), v("s2"))
			motTy := tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"c1", cfgTy()}, {"c2", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArr(mkStep(w("p"), w("tid"), w("c1"), w("c2")), tProp)
			})
			mot := e.def("RB.mot_seq_ret", motTy,
				tStepMotStmt(4, func(pp, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
					return tArr(
						tNot(mkStep(pp, tt, mkRunCfg(sa[0], ll, gg), tC("CoreGo.Config.ub"))),
						tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
							9: func(ra []proof.Term) proof.Term { return tEq(cfgTy(), cc2, mkRunCfg(c.retRunS(ra[0]), ll, gg)) },
						}, sa[0]))
				}))
			hs := map[int]tStepMinorHandler{
				0: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("_", tNot(mkStep(vv("p"), vv("tid"), mkRunCfg(vv("s1"), vv("l"), vv("g")), tC("CoreGo.Config.ub"))), func(proof.Term) proof.Term {
						return tStmtCases(vv("s1"), func(x proof.Term) proof.Term {
							return tArr(tApps(tC("CoreGo.CanSeqLeftEq"), x, mkBool(true)),
								tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
									9: func(ra []proof.Term) proof.Term {
										return tEq(cfgTy(), mkRunCfg(c.seqS(vv("s1'"), vv("s2")), vv("l'"), vv("g'")), mkRunCfg(c.retRunS(ra[0]), vv("l"), vv("g")))
									},
								}, x))
						}, func(idx int, sExpr proof.Term, xa []proof.Term) proof.Term {
							if idx == 9 {
								return tLam("hc", tApps(tC("CoreGo.CanSeqLeftEq"), c.retRunS(xa[0]), mkBool(true)), func(hc proof.Term) proof.Term {
									return tFalseRec(tEq(cfgTy(), mkRunCfg(c.seqS(vv("s1'"), vv("s2")), vv("l'"), vv("g'")), mkRunCfg(c.retRunS(xa[0]), vv("l"), vv("g"))),
										tApps(canSeqFalse, xa[0], hc))
								})
							}
							return tLam("_", tApps(tC("CoreGo.CanSeqLeftEq"), sExpr, mkBool(true)), func(proof.Term) proof.Term { return tTrueIntro() })
						}, ps[0])
					})
				},
				1: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("hnu", tNot(mkStep(vv("p"), vv("tid"), mkRunCfg(vv("s1"), vv("l"), vv("g")), tC("CoreGo.Config.ub"))), func(hnu proof.Term) proof.Term {
						goal := tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
							9: func(ra []proof.Term) proof.Term { return tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(c.retRunS(ra[0]), vv("l"), vv("g"))) },
						}, vv("s1"))
						return tFalseRec(goal, tApp(hnu, ps[0]))
					})
				},
				2: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLam("_", tNot(mkStep(vv("p"), vv("tid"), mkRunCfg(c.skipS, vv("l"), vv("g")), tC("CoreGo.Config.ub"))), func(proof.Term) proof.Term { return tTrueIntro() })
				},
				3: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLam("_", tNot(mkStep(vv("p"), vv("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.panicRun"), vv("ve")), vv("l"), vv("g")), tC("CoreGo.Config.ub"))), func(proof.Term) proof.Term { return tTrueIntro() })
				},
				4: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLam("_", tNot(mkStep(vv("p"), vv("tid"), mkRunCfg(c.retRunS(vv("res")), vv("l"), vv("g")), tC("CoreGo.Config.ub"))), func(proof.Term) proof.Term {
						return tRefl(cfgTy(), mkRunCfg(c.retRunS(vv("res")), vv("l"), vv("g")))
					})
				},
				89: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLam("_", tNot(mkStep(vv("p"), vv("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.branch"), vv("lbl")), vv("l"), vv("g")), tC("CoreGo.Config.ub"))), func(proof.Term) proof.Term { return tTrueIntro() })
				},
			}
			return tLamPrems([]proof.Term{
				tNot(mkStep(v("p"), v("tid"), mkRunCfg(c.retRunS(v("res")), v("l"), v("g")), tC("CoreGo.Config.ub"))),
				mkStep(v("p"), v("tid"), mkRunCfg(st, v("l"), v("g")), v("c2")),
			}, func(h []proof.Term) proof.Term {
				return tApp(tStepRecRaw(mot, hs, v("p"), v("tid"), mkRunCfg(st, v("l"), v("g")), v("c2"), h[1]), h[0])
			})
		}))

	// Generic run-existence helpers
	// Compact unpack helpers for existential triples.
	unpackTriple := func(goal, h proof.Term, mkP func(s, l, g proof.Term) proof.Term, body func(s, l, g, hp proof.Term) proof.Term) proof.Term {
		p2 := func(s, l proof.Term) proof.Term { return tEx(gTy(), tLam("g'", gTy(), func(g proof.Term) proof.Term { return mkP(s, l, g) })) }
		p1 := func(s proof.Term) proof.Term { return tEx(locTy(), tLam("l'", locTy(), func(l proof.Term) proof.Term { return p2(s, l) })) }
		return tExE(stmtTy(), tLam("s'", stmtTy(), p1), goal, h, tLam("s'", stmtTy(), func(s proof.Term) proof.Term {
			return tLam("e1", p1(s), func(e1 proof.Term) proof.Term {
				return tExE(locTy(), tLam("l'", locTy(), func(l proof.Term) proof.Term { return p2(s, l) }), goal, e1, tLam("l'", locTy(), func(l proof.Term) proof.Term {
					return tLam("e2", p2(s, l), func(e2 proof.Term) proof.Term {
						return tExE(gTy(), tLam("g'", gTy(), func(g proof.Term) proof.Term { return mkP(s, l, g) }), goal, e2, tLam("g'", gTy(), func(g proof.Term) proof.Term {
							return tLam("e3", mkP(s, l, g), func(e3 proof.Term) proof.Term { return body(s, l, g, e3) })
						}))
					})
				}))
			})
		}))
	}
	unpackRunEx := func(c2, goal, h proof.Term, R func(s, l, g proof.Term) proof.Term, body func(s, l, g, he, hr proof.Term) proof.Term) proof.Term {
		mkP := func(s, l, g proof.Term) proof.Term { return tAnd(tEq(cfgTy(), c2, mkRunCfg(s, l, g)), R(s, l, g)) }
		return unpackTriple(goal, h, mkP, func(s, l, g, hp proof.Term) proof.Term {
			return body(s, l, g, tAndL(tEq(cfgTy(), c2, mkRunCfg(s, l, g)), R(s, l, g), hp), tAndR(tEq(cfgTy(), c2, mkRunCfg(s, l, g)), R(s, l, g), hp))
		})
	}
	wrapCfgFn := func(wrapStmt func(sx proof.Term) proof.Term, fb proof.Term) proof.Term {
		return tLam("x", cfgTy(), func(x proof.Term) proof.Term {
			return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return cfgTy() }),
				tLams([]tBnd{{"sx", stmtTy()}, {"lx", locTy()}, {"gx", gTy()}}, func(w func(string) proof.Term) proof.Term {
					return mkRunCfg(wrapStmt(w("sx")), w("lx"), w("gx"))
				}),
				tC("CoreGo.Config.ub"),
				tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return fb }),
				tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return fb }),
				x)
		})
	}
	trueR := func(proof.Term, proof.Term, proof.Term) proof.Term { return tTrue() }

	c.noUBOfRun = e.def("RB.no_ub_of_run",
		tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(
				tPi("c2", cfgTy(), func(c2 proof.Term) proof.Term {
					return tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("s"), v("l"), v("g")), c2), c.mkRunExists(c2, trueR))
				}),
				tNot(mkStep(v("p"), v("tid"), mkRunCfg(v("s"), v("l"), v("g")), tC("CoreGo.Config.ub"))))
		}),
		tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tPi("c2", cfgTy(), func(c2 proof.Term) proof.Term {
					return tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("s"), v("l"), v("g")), c2), c.mkRunExists(c2, trueR))
				}),
				mkStep(v("p"), v("tid"), mkRunCfg(v("s"), v("l"), v("g")), tC("CoreGo.Config.ub")),
			}, func(h []proof.Term) proof.Term {
				return unpackRunEx(tC("CoreGo.Config.ub"), tFalse(), tApps(h[0], tC("CoreGo.Config.ub"), h[1]), trueR,
					func(sx, lx, gx, he, _ proof.Term) proof.Term {
						return tApps(c.eqRunNeUB, sx, lx, gx, tEqSymm(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(sx, lx, gx), he))
					})
			})
		}))
	c.noPanOfRun = e.def("RB.no_pan_of_run",
		tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(
				tPi("c2", cfgTy(), func(c2 proof.Term) proof.Term {
					return tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("s"), v("l"), v("g")), c2), c.mkRunExists(c2, trueR))
				}),
				tPis([]tBnd{{"pv", valTy()}, {"gx", gTy()}}, func(w func(string) proof.Term) proof.Term {
					return tNot(mkStep(v("p"), v("tid"), mkRunCfg(v("s"), v("l"), v("g")), tApps(tC("CoreGo.Config.panicked"), w("pv"), w("gx"))))
				}))
		}),
		tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hr", tPi("c2", cfgTy(), func(c2 proof.Term) proof.Term {
				return tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("s"), v("l"), v("g")), c2), c.mkRunExists(c2, trueR))
			}), func(hr proof.Term) proof.Term {
				return tLams([]tBnd{{"pv", valTy()}, {"gx", gTy()}}, func(w func(string) proof.Term) proof.Term {
					tgt := tApps(tC("CoreGo.Config.panicked"), w("pv"), w("gx"))
					return tLam("hp", mkStep(v("p"), v("tid"), mkRunCfg(v("s"), v("l"), v("g")), tgt), func(hp proof.Term) proof.Term {
						return unpackRunEx(tgt, tFalse(), tApps(hr, tgt, hp), trueR,
							func(sx, lx, gx, he, _ proof.Term) proof.Term {
								return tApps(c.eqRunNePan, sx, lx, gx, w("pv"), w("gx"), tEqSymm(cfgTy(), tgt, mkRunCfg(sx, lx, gx), he))
							})
					})
				})
			})
		}))

	// RB.lift_seq_step : given s1 runs to (s1', l', g') satisfying R, seq s1 s2 runs to (seq s1' s2, l', g') satisfying R!
	c.liftSeqStep = e.def("RB.lift_seq_step",
		tPis([]tBnd{
			{"p", progTy()}, {"tid", natTy()}, {"s1", stmtTy()}, {"s2", stmtTy()},
			{"l", locTy()}, {"g", gTy()}, {"R", tArrs(stmtTy(), locTy(), gTy(), tProp)},
		}, func(v func(string) proof.Term) proof.Term {
			R := func(s, l, g proof.Term) proof.Term { return tApps(v("R"), s, l, g) }
			return tArrs(
				tNot(tEq(stmtTy(), v("s1"), c.skipS)),
				tPi("ve", exprTy(), func(ve proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("s1"), tApp(tC("CoreGo.Stmt.panicRun"), ve))) }),
				tPi("res", listTy(exprTy()), func(res proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("s1"), c.retRunS(res))) }),
				tPi("lbl", natTy(), func(lbl proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("s1"), tApp(tC("CoreGo.Stmt.branch"), lbl))) }),
				tPi("c1", cfgTy(), func(c1 proof.Term) proof.Term {
					return tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), c1), c.mkRunExists(c1, R))
				}),
				tPi("c2", cfgTy(), func(c2 proof.Term) proof.Term {
					return tArr(mkStep(v("p"), v("tid"), mkRunCfg(c.seqS(v("s1"), v("s2")), v("l"), v("g")), c2),
						c.mkRunExists(c2, func(s, l, g proof.Term) proof.Term {
							return tEx(stmtTy(), tLam("s1'", stmtTy(), func(s1p proof.Term) proof.Term {
								return tAnd(tEq(stmtTy(), s, c.seqS(s1p, v("s2"))), R(s1p, l, g))
							}))
						}))
				}))
		}),
		tLams([]tBnd{
			{"p", progTy()}, {"tid", natTy()}, {"s1", stmtTy()}, {"s2", stmtTy()},
			{"l", locTy()}, {"g", gTy()}, {"R", tArrs(stmtTy(), locTy(), gTy(), tProp)},
		}, func(v func(string) proof.Term) proof.Term {
			R := func(s, l, g proof.Term) proof.Term { return tApps(v("R"), s, l, g) }
			Q := func(s, l, g proof.Term) proof.Term {
				return tEx(stmtTy(), tLam("s1'", stmtTy(), func(s1p proof.Term) proof.Term {
					return tAnd(tEq(stmtTy(), s, c.seqS(s1p, v("s2"))), R(s1p, l, g))
				}))
			}
			return tLamPrems([]proof.Term{
				tNot(tEq(stmtTy(), v("s1"), c.skipS)),
				tPi("ve", exprTy(), func(ve proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("s1"), tApp(tC("CoreGo.Stmt.panicRun"), ve))) }),
				tPi("res", listTy(exprTy()), func(res proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("s1"), c.retRunS(res))) }),
				tPi("lbl", natTy(), func(lbl proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("s1"), tApp(tC("CoreGo.Stmt.branch"), lbl))) }),
				tPi("c1", cfgTy(), func(c1 proof.Term) proof.Term {
					return tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), c1), c.mkRunExists(c1, R))
				}),
			}, func(h []proof.Term) proof.Term {
				return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
					return tLam("hs", mkStep(v("p"), v("tid"), mkRunCfg(c.seqS(v("s1"), v("s2")), v("l"), v("g")), c2), func(hs proof.Term) proof.Term {
						hNoUB := tLam("hu", mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), tC("CoreGo.Config.ub")), func(hu proof.Term) proof.Term {
							return unpackRunEx(tC("CoreGo.Config.ub"), tFalse(), tApps(h[4], tC("CoreGo.Config.ub"), hu), R,
								func(sx, lx, gx, he, _ proof.Term) proof.Term {
									return tApps(c.eqRunNeUB, sx, lx, gx, tEqSymm(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(sx, lx, gx), he))
								})
						})
						goal := c.mkRunExists(c2, Q)
						hex := tApps(I.invSeq, v("p"), v("tid"), v("s1"), v("s2"), v("l"), v("g"), c2, h[0], h[1], h[2], h[3], hNoUB, hs)
						mkP := func(s1p, lp, gp proof.Term) proof.Term {
							return tAnd(mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), mkRunCfg(s1p, lp, gp)),
								tEq(cfgTy(), c2, mkRunCfg(c.seqS(s1p, v("s2")), lp, gp)))
						}
						return unpackTriple(goal, hex, mkP, func(s1p, lp, gp, hp proof.Term) proof.Term {
							hSt := tAndL(mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), mkRunCfg(s1p, lp, gp)), tEq(cfgTy(), c2, mkRunCfg(c.seqS(s1p, v("s2")), lp, gp)), hp)
							hEq := tAndR(mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), mkRunCfg(s1p, lp, gp)), tEq(cfgTy(), c2, mkRunCfg(c.seqS(s1p, v("s2")), lp, gp)), hp)
							return unpackRunEx(mkRunCfg(s1p, lp, gp), goal, tApps(h[4], mkRunCfg(s1p, lp, gp), hSt), R,
								func(rx, rl, rg, he, hr proof.Term) proof.Term {
									wFn := wrapCfgFn(func(sx proof.Term) proof.Term { return c.seqS(sx, v("s2")) }, tC("CoreGo.Config.ub"))
									wrapEq := tCong(cfgTy(), cfgTy(), wFn, mkRunCfg(s1p, lp, gp), mkRunCfg(rx, rl, rg), he)
									fullEq := tEqTrans(cfgTy(), c2, mkRunCfg(c.seqS(s1p, v("s2")), lp, gp), mkRunCfg(c.seqS(rx, v("s2")), rl, rg), hEq, wrapEq)
									hq := tExI(stmtTy(), tLam("s1'", stmtTy(), func(sy proof.Term) proof.Term {
										return tAnd(tEq(stmtTy(), c.seqS(rx, v("s2")), c.seqS(sy, v("s2"))), R(sy, rl, rg))
									}), rx, tAndI(tEq(stmtTy(), c.seqS(rx, v("s2")), c.seqS(rx, v("s2"))), R(rx, rl, rg), tRefl(stmtTy(), c.seqS(rx, v("s2"))), hr))
									return c.mkRunExistsI(c.seqS(rx, v("s2")), rl, rg, fullEq, hq, Q, c2)
								})
						})
					})
				})
			})
		}))

	// RB.lift_cr_step : same for callRun dsts b!
	c.liftCrStep = e.def("RB.lift_cr_step",
		tPis([]tBnd{
			{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"b", stmtTy()},
			{"l", locTy()}, {"g", gTy()}, {"R", tArrs(stmtTy(), locTy(), gTy(), tProp)},
		}, func(v func(string) proof.Term) proof.Term {
			R := func(s, l, g proof.Term) proof.Term { return tApps(v("R"), s, l, g) }
			return tArrs(
				tNot(tEq(stmtTy(), v("b"), c.skipS)),
				tPi("res", listTy(exprTy()), func(res proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("b"), c.retRunS(res))) }),
				tPi("ve", exprTy(), func(ve proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("b"), tApp(tC("CoreGo.Stmt.panicRun"), ve))) }),
				tPi("c1", cfgTy(), func(c1 proof.Term) proof.Term {
					return tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("b"), v("l"), v("g")), c1), c.mkRunExists(c1, R))
				}),
				tPi("c2", cfgTy(), func(c2 proof.Term) proof.Term {
					return tArr(mkStep(v("p"), v("tid"), mkRunCfg(c.callRunS(v("dsts"), v("b")), v("l"), v("g")), c2),
						c.mkRunExists(c2, func(s, l, g proof.Term) proof.Term {
							return tEx(stmtTy(), tLam("b'", stmtTy(), func(bp proof.Term) proof.Term {
								return tAnd(tEq(stmtTy(), s, c.callRunS(v("dsts"), bp)), R(bp, l, g))
							}))
						}))
				}))
		}),
		tLams([]tBnd{
			{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"b", stmtTy()},
			{"l", locTy()}, {"g", gTy()}, {"R", tArrs(stmtTy(), locTy(), gTy(), tProp)},
		}, func(v func(string) proof.Term) proof.Term {
			R := func(s, l, g proof.Term) proof.Term { return tApps(v("R"), s, l, g) }
			Q := func(s, l, g proof.Term) proof.Term {
				return tEx(stmtTy(), tLam("b'", stmtTy(), func(bp proof.Term) proof.Term {
					return tAnd(tEq(stmtTy(), s, c.callRunS(v("dsts"), bp)), R(bp, l, g))
				}))
			}
			return tLamPrems([]proof.Term{
				tNot(tEq(stmtTy(), v("b"), c.skipS)),
				tPi("res", listTy(exprTy()), func(res proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("b"), c.retRunS(res))) }),
				tPi("ve", exprTy(), func(ve proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("b"), tApp(tC("CoreGo.Stmt.panicRun"), ve))) }),
				tPi("c1", cfgTy(), func(c1 proof.Term) proof.Term {
					return tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("b"), v("l"), v("g")), c1), c.mkRunExists(c1, R))
				}),
			}, func(h []proof.Term) proof.Term {
				return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
					return tLam("hs", mkStep(v("p"), v("tid"), mkRunCfg(c.callRunS(v("dsts"), v("b")), v("l"), v("g")), c2), func(hs proof.Term) proof.Term {
						hNoPan := tLams([]tBnd{{"pv", valTy()}, {"gy", gTy()}}, func(w func(string) proof.Term) proof.Term {
							tgt := tApps(tC("CoreGo.Config.panicked"), w("pv"), w("gy"))
							return tLam("hp", mkStep(v("p"), v("tid"), mkRunCfg(v("b"), v("l"), v("g")), tgt), func(hp proof.Term) proof.Term {
								return unpackRunEx(tgt, tFalse(), tApps(h[3], tgt, hp), R,
									func(sx, lx, gx, he, _ proof.Term) proof.Term {
										return tApps(c.eqRunNePan, sx, lx, gx, w("pv"), w("gy"), tEqSymm(cfgTy(), tgt, mkRunCfg(sx, lx, gx), he))
									})
							})
						})
						hNoUB := tLam("hu", mkStep(v("p"), v("tid"), mkRunCfg(v("b"), v("l"), v("g")), tC("CoreGo.Config.ub")), func(hu proof.Term) proof.Term {
							return unpackRunEx(tC("CoreGo.Config.ub"), tFalse(), tApps(h[3], tC("CoreGo.Config.ub"), hu), R,
								func(sx, lx, gx, he, _ proof.Term) proof.Term {
									return tApps(c.eqRunNeUB, sx, lx, gx, tEqSymm(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(sx, lx, gx), he))
								})
						})
						goal := c.mkRunExists(c2, Q)
						hex := tApps(I.invCallRun, v("p"), v("tid"), v("dsts"), v("b"), v("l"), v("g"), c2, h[0], h[1], h[2], hNoPan, hNoUB, hs)
						mkP := func(bp, lp, gp proof.Term) proof.Term {
							return tAnd(mkStep(v("p"), v("tid"), mkRunCfg(v("b"), v("l"), v("g")), mkRunCfg(bp, lp, gp)),
								tEq(cfgTy(), c2, mkRunCfg(c.callRunS(v("dsts"), bp), lp, gp)))
						}
						return unpackTriple(goal, hex, mkP, func(bp, lp, gp, hp proof.Term) proof.Term {
							hSt := tAndL(mkStep(v("p"), v("tid"), mkRunCfg(v("b"), v("l"), v("g")), mkRunCfg(bp, lp, gp)), tEq(cfgTy(), c2, mkRunCfg(c.callRunS(v("dsts"), bp), lp, gp)), hp)
							hEq := tAndR(mkStep(v("p"), v("tid"), mkRunCfg(v("b"), v("l"), v("g")), mkRunCfg(bp, lp, gp)), tEq(cfgTy(), c2, mkRunCfg(c.callRunS(v("dsts"), bp), lp, gp)), hp)
							return unpackRunEx(mkRunCfg(bp, lp, gp), goal, tApps(h[3], mkRunCfg(bp, lp, gp), hSt), R,
								func(rx, rl, rg, he, hr proof.Term) proof.Term {
									wFn := wrapCfgFn(func(sx proof.Term) proof.Term { return c.callRunS(v("dsts"), sx) }, tC("CoreGo.Config.ub"))
									wrapEq := tCong(cfgTy(), cfgTy(), wFn, mkRunCfg(bp, lp, gp), mkRunCfg(rx, rl, rg), he)
									fullEq := tEqTrans(cfgTy(), c2, mkRunCfg(c.callRunS(v("dsts"), bp), lp, gp), mkRunCfg(c.callRunS(v("dsts"), rx), rl, rg), hEq, wrapEq)
									hq := tExI(stmtTy(), tLam("b'", stmtTy(), func(sy proof.Term) proof.Term {
										return tAnd(tEq(stmtTy(), c.callRunS(v("dsts"), rx), c.callRunS(v("dsts"), sy)), R(sy, rl, rg))
									}), rx, tAndI(tEq(stmtTy(), c.callRunS(v("dsts"), rx), c.callRunS(v("dsts"), rx)), R(rx, rl, rg), tRefl(stmtTy(), c.callRunS(v("dsts"), rx)), hr))
									return c.mkRunExistsI(c.callRunS(v("dsts"), rx), rl, rg, fullEq, hq, Q, c2)
								})
						})
					})
				})
			})
		}))

	// List split singleton + tidIn_mem
	ths := c.thsTy
	c.splitSingleton = e.def("RB.list_split_singleton",
		tPis([]tBnd{{"b", ths}, {"t", thTy()}, {"a", ths}, {"x", thTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(ths, c.lApp(v("b"), mkCons(thTy(), v("t"), v("a"))), mkList(thTy(), v("x"))),
				tAnd(tEq(ths, v("b"), mkNil(thTy())), tAnd(tEq(thTy(), v("t"), v("x")), tEq(ths, v("a"), mkNil(thTy())))))
		}),
		tLams([]tBnd{{"b", ths}, {"t", thTy()}, {"a", ths}, {"x", thTy()}}, func(v func(string) proof.Term) proof.Term {
			mot := tLam("xs", ths, func(xs proof.Term) proof.Term {
				return tArr(tEq(ths, c.lApp(xs, mkCons(thTy(), v("t"), v("a"))), mkList(thTy(), v("x"))),
					tAnd(tEq(ths, xs, mkNil(thTy())), tAnd(tEq(thTy(), v("t"), v("x")), tEq(ths, v("a"), mkNil(thTy())))))
			})
			base := tLam("he", tEq(ths, mkCons(thTy(), v("t"), v("a")), mkList(thTy(), v("x"))), func(he proof.Term) proof.Term {
				hdP := tLam("ys", ths, func(ys proof.Term) proof.Term {
					return tApps(tC("List.rec", tL1), thTy(), tLam("_", ths, func(proof.Term) proof.Term { return thTy() }),
						v("t"), tLam("h", thTy(), func(h proof.Term) proof.Term { return tLam("_", ths, func(proof.Term) proof.Term { return tLam("_", thTy(), func(proof.Term) proof.Term { return h }) }) }), ys)
				})
				tlP := tLam("ys", ths, func(ys proof.Term) proof.Term {
					return tApps(tC("List.rec", tL1), thTy(), tLam("_", ths, func(proof.Term) proof.Term { return ths }),
						mkNil(thTy()), tLam("_", thTy(), func(proof.Term) proof.Term { return tLam("r", ths, func(r proof.Term) proof.Term { return tLam("_", ths, func(proof.Term) proof.Term { return r }) }) }), ys)
				})
				ht := tCong(ths, thTy(), hdP, mkCons(thTy(), v("t"), v("a")), mkList(thTy(), v("x")), he)
				ha := tCong(ths, ths, tlP, mkCons(thTy(), v("t"), v("a")), mkList(thTy(), v("x")), he)
				return tAndI(tEq(ths, mkNil(thTy()), mkNil(thTy())), tAnd(tEq(thTy(), v("t"), v("x")), tEq(ths, v("a"), mkNil(thTy()))),
					tRefl(ths, mkNil(thTy())), tAndI(tEq(thTy(), v("t"), v("x")), tEq(ths, v("a"), mkNil(thTy())), ht, ha))
			})
			step := tLam("h", thTy(), func(h proof.Term) proof.Term {
				return tLam("rest", ths, func(rest proof.Term) proof.Term {
					return tLam("_", tArr(tEq(ths, c.lApp(rest, mkCons(thTy(), v("t"), v("a"))), mkList(thTy(), v("x"))),
						tAnd(tEq(ths, rest, mkNil(thTy())), tAnd(tEq(thTy(), v("t"), v("x")), tEq(ths, v("a"), mkNil(thTy()))))), func(proof.Term) proof.Term {
						return tLam("he", tEq(ths, mkCons(thTy(), h, c.lApp(rest, mkCons(thTy(), v("t"), v("a")))), mkList(thTy(), v("x"))), func(he proof.Term) proof.Term {
							tlP := tLam("ys", ths, func(ys proof.Term) proof.Term {
								return tApps(tC("List.rec", tL1), thTy(), tLam("_", ths, func(proof.Term) proof.Term { return ths }),
									mkNil(thTy()), tLam("_", thTy(), func(proof.Term) proof.Term { return tLam("r", ths, func(r proof.Term) proof.Term { return tLam("_", ths, func(proof.Term) proof.Term { return r }) }) }), ys)
							})
							hNil := tCong(ths, ths, tlP, mkCons(thTy(), h, c.lApp(rest, mkCons(thTy(), v("t"), v("a")))), mkList(thTy(), v("x")), he)
							isCons := tLam("ys", ths, func(ys proof.Term) proof.Term {
								return tApps(tC("List.rec", tL1), thTy(), tLam("_", ths, func(proof.Term) proof.Term { return tProp }),
									tFalse(), tLam("_", thTy(), func(proof.Term) proof.Term { return tLam("_", ths, func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tTrue() }) }) }), ys)
							})
							nonEmpty := tApps(tC("List.rec", tL0), thTy(),
								tLam("rs", ths, func(rs proof.Term) proof.Term { return tApp(isCons, c.lApp(rs, mkCons(thTy(), v("t"), v("a")))) }),
								tTrueIntro(),
								tLam("_", thTy(), func(proof.Term) proof.Term {
									return tLam("rs", ths, func(rs proof.Term) proof.Term {
										return tLam("_", tApp(isCons, c.lApp(rs, mkCons(thTy(), v("t"), v("a")))), func(proof.Term) proof.Term { return tTrueIntro() })
									})
								}),
								rest)
							goal := tAnd(tEq(ths, mkCons(thTy(), h, rest), mkNil(thTy())), tAnd(tEq(thTy(), v("t"), v("x")), tEq(ths, v("a"), mkNil(thTy()))))
							return tFalseRec(goal, tEqSubst(ths, c.lApp(rest, mkCons(thTy(), v("t"), v("a"))), mkNil(thTy()), func(ys proof.Term) proof.Term { return tApp(isCons, ys) }, nonEmpty, hNil))
						})
					})
				})
			})
			return tApps(tC("List.rec", tL0), thTy(), mot, base, step, v("b"))
		}))
	c.tidInMem = e.def("RB.tidIn_mem",
		tPis([]tBnd{{"b", ths}, {"t", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tEq(boolTy(), c.tidIn(tApp(G.thGetTid, v("t")), c.lApp(v("b"), mkCons(thTy(), v("t"), v("a")))), mkBool(true))
		}),
		tLams([]tBnd{{"b", ths}, {"t", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			tid := tApp(G.thGetTid, v("t"))
			mid := tCong(boolTy(), boolTy(), tLam("x", boolTy(), func(x proof.Term) proof.Term { return L.boolOr(x, c.tidIn(tid, v("a"))) }),
				L.natBeq(tid, tid), mkBool(true), tApp(L.natBeqSelf, tid))
			orR := tApps(tC("Bool.rec", tL0),
				tLam("x", boolTy(), func(x proof.Term) proof.Term { return tEq(boolTy(), L.boolOr(x, mkBool(true)), mkBool(true)) }),
				tRefl(boolTy(), mkBool(true)), tRefl(boolTy(), mkBool(true)), c.tidIn(tid, v("b")))
			return tEqTrans(boolTy(),
				c.tidIn(tid, c.lApp(v("b"), mkCons(thTy(), v("t"), v("a")))),
				L.boolOr(c.tidIn(tid, v("b")), L.boolOr(L.natBeq(tid, tid), c.tidIn(tid, v("a")))), mkBool(true),
				tApps(G.tidInApp, tid, v("b"), mkCons(thTy(), v("t"), v("a"))),
				tEqTrans(boolTy(),
					L.boolOr(c.tidIn(tid, v("b")), L.boolOr(L.natBeq(tid, tid), c.tidIn(tid, v("a")))),
					L.boolOr(c.tidIn(tid, v("b")), mkBool(true)), mkBool(true),
					tCong(boolTy(), boolTy(), tLam("x", boolTy(), func(x proof.Term) proof.Term { return L.boolOr(c.tidIn(tid, v("b")), x) }),
						L.boolOr(L.natBeq(tid, tid), c.tidIn(tid, v("a"))), mkBool(true), mid), orR))
		}))

	// Chan / Mutex lemmas
	c.chLk10 = e.def("RB.ch_lk_10",
		tPi("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
			return tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), tApp(G.chEntry, buf), L.nat10),
				mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), L.nat2, mkBool(false), buf, L.emptyVC)))
		}),
		tLam("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
			return tRefl(optTy(chTy()), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), L.nat2, mkBool(false), buf, L.emptyVC)))
		}))
	c.chWr10 = e.def("RB.ch_wr_10",
		tPis([]tBnd{{"buf", listTy(chEntryTy())}, {"buf2", listTy(chEntryTy())}}, func(v func(string) proof.Term) proof.Term {
			return tEq(chMapTy(), tApps(tC("CoreGo.chanWrite"), tApp(G.chEntry, v("buf")), L.nat10,
				tApps(tC("CoreGo.ChanState.mk"), L.nat2, mkBool(false), v("buf2"), L.emptyVC)),
				tApp(G.chEntry, v("buf2")))
		}),
		tLams([]tBnd{{"buf", listTy(chEntryTy())}, {"buf2", listTy(chEntryTy())}}, func(v func(string) proof.Term) proof.Term {
			return tRefl(chMapTy(), tApp(G.chEntry, v("buf2")))
		}))
	c.killRend = e.def("RB.kill_rend",
		tPis([]tBnd{{"buf", listTy(chEntryTy())}, {"addr", natTy()}, {"cvc", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return tNot(tApps(tC("CoreGo.ChanLookupEq"), tApp(G.chEntry, v("buf")), v("addr"),
				mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), L.nat0, mkBool(false), mkNil(chEntryTy()), v("cvc")))))
		}),
		tLams([]tBnd{{"buf", listTy(chEntryTy())}, {"addr", natTy()}, {"cvc", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hc", tApps(tC("CoreGo.ChanLookupEq"), tApp(G.chEntry, v("buf")), v("addr"),
				mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), L.nat0, mkBool(false), mkNil(chEntryTy()), v("cvc")))), func(hc proof.Term) proof.Term {
				he := tApps(I.clToFn, tApp(G.chEntry, v("buf")), v("addr"),
					mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), L.nat0, mkBool(false), mkNil(chEntryTy()), v("cvc"))), hc)
				beq := L.natBeq(L.nat10, v("addr"))
				return tApps(tC("Bool.rec", tL0),
					tLam("b", boolTy(), func(b proof.Term) proof.Term {
						return tArr(tEq(boolTy(), beq, b),
							tArr(tEq(optTy(chTy()), tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return optTy(chTy()) }),
								mkNone(chTy()), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), L.nat2, mkBool(false), v("buf"), L.emptyVC)), b),
								mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), L.nat0, mkBool(false), mkNil(chEntryTy()), v("cvc")))), tFalse()))
					}),
					tLam("_", tEq(boolTy(), beq, mkBool(false)), func(proof.Term) proof.Term {
						return tLam("hn", tEq(optTy(chTy()), mkNone(chTy()), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), L.nat0, mkBool(false), mkNil(chEntryTy()), v("cvc")))), func(hn proof.Term) proof.Term {
							isNone := tLam("o", optTy(chTy()), func(o proof.Term) proof.Term {
								return tApps(tC("Option.rec", tL1), chTy(), tLam("_", optTy(chTy()), func(proof.Term) proof.Term { return tProp }),
									tTrue(), tLam("_", chTy(), func(proof.Term) proof.Term { return tFalse() }), o)
							})
							return tEqSubst(optTy(chTy()), mkNone(chTy()), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), L.nat0, mkBool(false), mkNil(chEntryTy()), v("cvc"))), func(o proof.Term) proof.Term { return tApp(isNone, o) }, tTrueIntro(), hn)
						})
					}),
					tLam("_", tEq(boolTy(), beq, mkBool(true)), func(proof.Term) proof.Term {
						return tLam("hs", tEq(optTy(chTy()), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), L.nat2, mkBool(false), v("buf"), L.emptyVC)),
							mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), L.nat0, mkBool(false), mkNil(chEntryTy()), v("cvc")))), func(hs proof.Term) proof.Term {
							eqCh := tApps(L.optChSomeInj, tApps(tC("CoreGo.ChanState.mk"), L.nat2, mkBool(false), v("buf"), L.emptyVC),
								tApps(tC("CoreGo.ChanState.mk"), L.nat0, mkBool(false), mkNil(chEntryTy()), v("cvc")), hs)
							return tApps(L.natSuccNeZero, L.nat1, tApps(L.chStateCapInj, L.nat2, mkBool(false), v("buf"), L.emptyVC, L.nat0, mkBool(false), mkNil(chEntryTy()), v("cvc"), eqCh))
						})
					}),
					beq, tRefl(boolTy(), beq), he)
			})
		}))
	c.muLkNone = e.def("RB.mu_lk_none",
		tPi("muVC", vcTy(), func(muVC proof.Term) proof.Term {
			return tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), tApps(G.muEntry, mkNone(natTy()), muVC), L.nat0),
				mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), muVC)))
		}),
		tLam("muVC", vcTy(), func(muVC proof.Term) proof.Term {
			return tRefl(optTy(muTy()), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), muVC)))
		}))
	c.muWrLock = e.def("RB.mu_wr_lock",
		tPis([]tBnd{{"muVC", vcTy()}, {"o", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tEq(muMapTy(), tApps(tC("CoreGo.mutexWrite"), tApps(G.muEntry, mkNone(natTy()), v("muVC")), L.nat0, tApp(tC("CoreGo.MutexState.locked"), v("o"))),
				tApps(G.muEntry, mkSome(natTy(), v("o")), v("muVC")))
		}),
		tLams([]tBnd{{"muVC", vcTy()}, {"o", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tRefl(muMapTy(), tApps(G.muEntry, mkSome(natTy(), v("o")), v("muVC")))
		}))
	c.muLkSome = e.def("RB.mu_lk_some",
		tPis([]tBnd{{"o", natTy()}, {"muVC", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), tApps(G.muEntry, mkSome(natTy(), v("o")), v("muVC")), L.nat0),
				mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), v("o"))))
		}),
		tLams([]tBnd{{"o", natTy()}, {"muVC", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return tRefl(optTy(muTy()), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), v("o"))))
		}))
	c.muWrUnlock = e.def("RB.mu_wr_unlock",
		tPis([]tBnd{{"o", natTy()}, {"m1", vcTy()}, {"m2", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return tEq(muMapTy(), tApps(tC("CoreGo.mutexWrite"), tApps(G.muEntry, mkSome(natTy(), v("o")), v("m1")), L.nat0, tApp(tC("CoreGo.MutexState.unlocked"), v("m2"))),
				tApps(G.muEntry, mkNone(natTy()), v("m2")))
		}),
		tLams([]tBnd{{"o", natTy()}, {"m1", vcTy()}, {"m2", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return tRefl(muMapTy(), tApps(G.muEntry, mkNone(natTy()), v("m2")))
		}))
	c.muLkOwner = e.def("RB.mu_lk_owner",
		tPis([]tBnd{{"owner", optTy(natTy())}, {"muVC", vcTy()}, {"relVC", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), tApps(G.muEntry, v("owner"), v("muVC")), L.nat0),
				mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), v("relVC")))),
				tAnd(tEq(optTy(natTy()), v("owner"), mkNone(natTy())), tEq(vcTy(), v("relVC"), v("muVC"))))
		}),
		tLams([]tBnd{{"owner", optTy(natTy())}, {"muVC", vcTy()}, {"relVC", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return tApps(tC("Option.rec", tL0), natTy(),
				tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term {
					return tArr(tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), tApps(G.muEntry, ox, v("muVC")), L.nat0),
						mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), v("relVC")))),
						tAnd(tEq(optTy(natTy()), ox, mkNone(natTy())), tEq(vcTy(), v("relVC"), v("muVC"))))
				}),
				tLam("h", tEq(optTy(muTy()), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), v("muVC"))), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), v("relVC")))), func(h proof.Term) proof.Term {
					eqV := tApps(L.muUnlkInj, v("muVC"), v("relVC"), tApps(L.eqOptMuSomeInj, tApp(tC("CoreGo.MutexState.unlocked"), v("muVC")), tApp(tC("CoreGo.MutexState.unlocked"), v("relVC")), h))
					return tAndI(tEq(optTy(natTy()), mkNone(natTy()), mkNone(natTy())), tEq(vcTy(), v("relVC"), v("muVC")),
						tRefl(optTy(natTy()), mkNone(natTy())), tEqSymm(vcTy(), v("muVC"), v("relVC"), eqV))
				}),
				tLam("o", natTy(), func(o proof.Term) proof.Term {
					return tLam("h", tEq(optTy(muTy()), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), o)), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), v("relVC")))), func(h proof.Term) proof.Term {
						eqM := tApps(L.eqOptMuSomeInj, tApp(tC("CoreGo.MutexState.locked"), o), tApp(tC("CoreGo.MutexState.unlocked"), v("relVC")), h)
						return tFalseRec(tAnd(tEq(optTy(natTy()), mkSome(natTy(), o), mkNone(natTy())), tEq(vcTy(), v("relVC"), v("muVC"))), tApps(L.muLckNeUnlk, o, v("relVC"), eqM))
					})
				}), v("owner"))
		}))

	// Expression evaluation helpers
	c.hlEvalIdent = e.def("RB.eval_ident",
		tPis([]tBnd{{"lh", heapTy()}, {"gh", heapTy()}, {"id", natTy()}, {"ty", tyTy()}, {"v", valTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(optTy(valTy()), c.lkH(v("lh"), v("id")), mkSome(valTy(), v("v"))),
				tEq(optTy(valTy()), c.evE(v("lh"), v("gh"), tApps(tC("CoreGo.Expr.ident"), v("id"), v("ty"))), mkSome(valTy(), v("v"))))
		}),
		tLams([]tBnd{{"lh", heapTy()}, {"gh", heapTy()}, {"id", natTy()}, {"ty", tyTy()}, {"v", valTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", tEq(optTy(valTy()), c.lkH(v("lh"), v("id")), mkSome(valTy(), v("v"))), func(h proof.Term) proof.Term { return h })
		}))
	// Use exact `tApps(tC("CoreGo.evalBinOp"), op, mkIntV b1, mkIntV b2)` in RHS so it works for ANY CoreGo.evalBinOp rule (including width/div-by-zero guards)!
	mkEvalBin := func(name, opName string, resFn func(b1, b2 proof.Term) proof.Term) proof.Term {
		op := tC(opName)
		return e.def(name,
			tPis([]tBnd{{"lh", heapTy()}, {"gh", heapTy()}, {"e1", exprTy()}, {"e2", exprTy()}, {"b1", bvTy()}, {"b2", bvTy()}}, func(v func(string) proof.Term) proof.Term {
				return tArrs(
					tEq(optTy(valTy()), c.evE(v("lh"), v("gh"), v("e1")), mkSome(valTy(), c.mkIntV(v("b1")))),
					tEq(optTy(valTy()), c.evE(v("lh"), v("gh"), v("e2")), mkSome(valTy(), c.mkIntV(v("b2")))),
					tEq(optTy(valTy()), c.evE(v("lh"), v("gh"), tApps(tC("CoreGo.Expr.binary"), op, v("e1"), v("e2"))), resFn(v("b1"), v("b2"))))
			}),
			tLams([]tBnd{{"lh", heapTy()}, {"gh", heapTy()}, {"e1", exprTy()}, {"e2", exprTy()}, {"b1", bvTy()}, {"b2", bvTy()}}, func(v func(string) proof.Term) proof.Term {
				return tLamPrems([]proof.Term{
					tEq(optTy(valTy()), c.evE(v("lh"), v("gh"), v("e1")), mkSome(valTy(), c.mkIntV(v("b1")))),
					tEq(optTy(valTy()), c.evE(v("lh"), v("gh"), v("e2")), mkSome(valTy(), c.mkIntV(v("b2")))),
				}, func(h []proof.Term) proof.Term {
					bin := func(o1, o2 proof.Term) proof.Term {
						return tApps(tC("Option.rec", tL1), valTy(), tLam("_", optTy(valTy()), func(proof.Term) proof.Term { return optTy(valTy()) }),
							mkNone(valTy()),
							tLam("v1", valTy(), func(v1 proof.Term) proof.Term {
								return tApps(tC("Option.rec", tL1), valTy(), tLam("_", optTy(valTy()), func(proof.Term) proof.Term { return optTy(valTy()) }),
									mkNone(valTy()),
									tLam("v2", valTy(), func(v2 proof.Term) proof.Term { return tApps(tC("CoreGo.evalBinOp"), op, v1, v2) }),
									o2)
							}), o1)
					}
					s1 := tCong(optTy(valTy()), optTy(valTy()), tLam("o", optTy(valTy()), func(o proof.Term) proof.Term { return bin(o, c.evE(v("lh"), v("gh"), v("e2"))) }),
						c.evE(v("lh"), v("gh"), v("e1")), mkSome(valTy(), c.mkIntV(v("b1"))), h[0])
					s2 := tCong(optTy(valTy()), optTy(valTy()), tLam("o", optTy(valTy()), func(o proof.Term) proof.Term { return bin(mkSome(valTy(), c.mkIntV(v("b1"))), o) }),
						c.evE(v("lh"), v("gh"), v("e2")), mkSome(valTy(), c.mkIntV(v("b2"))), h[1])
					return tEqTrans(optTy(valTy()), bin(c.evE(v("lh"), v("gh"), v("e1")), c.evE(v("lh"), v("gh"), v("e2"))),
						bin(mkSome(valTy(), c.mkIntV(v("b1"))), c.evE(v("lh"), v("gh"), v("e2"))),
						resFn(v("b1"), v("b2")), s1, s2)
				})
			}))
	}
	c.evalBinEqInt = mkEvalBin("RB.eval_bin_eq_int", "CoreGo.BinOp.eq", func(b1, b2 proof.Term) proof.Term {
		return tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.eq"), c.mkIntV(b1), c.mkIntV(b2))
	})
	c.evalBinLeInt = mkEvalBin("RB.eval_bin_le_int", "CoreGo.BinOp.le", func(b1, b2 proof.Term) proof.Term {
		return tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.le"), c.mkIntV(b1), c.mkIntV(b2))
	})
	c.evalBinAddInt = mkEvalBin("RB.eval_bin_add_int", "CoreGo.BinOp.add", func(b1, b2 proof.Term) proof.Term {
		return tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.add"), c.mkIntV(b1), c.mkIntV(b2))
	})
	c.evalBinSubInt = mkEvalBin("RB.eval_bin_sub_int", "CoreGo.BinOp.sub", func(b1, b2 proof.Term) proof.Term {
		return tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.sub"), c.mkIntV(b1), c.mkIntV(b2))
	})
	c.evalBinModInt = mkEvalBin("RB.eval_bin_mod_int", "CoreGo.BinOp.mod", func(b1, b2 proof.Term) proof.Term {
		return tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.mod"), c.mkIntV(b1), c.mkIntV(b2))
	})
	c.evalListNil = e.def("RB.eval_list_nil",
		tPis([]tBnd{{"lh", heapTy()}, {"gh", heapTy()}}, func(v func(string) proof.Term) proof.Term {
			return tEq(optTy(listTy(valTy())), c.evL(v("lh"), v("gh"), mkNil(exprTy())), mkSome(listTy(valTy()), mkNil(valTy())))
		}),
		tLams([]tBnd{{"lh", heapTy()}, {"gh", heapTy()}}, func(v func(string) proof.Term) proof.Term {
			return tRefl(optTy(listTy(valTy())), mkSome(listTy(valTy()), mkNil(valTy())))
		}))
	c.evalListCons = e.def("RB.eval_list_cons",
		tPis([]tBnd{{"lh", heapTy()}, {"gh", heapTy()}, {"hd", exprTy()}, {"tl", listTy(exprTy())}, {"hv", valTy()}, {"tv", listTy(valTy())}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tEq(optTy(valTy()), c.evE(v("lh"), v("gh"), v("hd")), mkSome(valTy(), v("hv"))),
				tEq(optTy(listTy(valTy())), c.evL(v("lh"), v("gh"), v("tl")), mkSome(listTy(valTy()), v("tv"))),
				tEq(optTy(listTy(valTy())), c.evL(v("lh"), v("gh"), mkCons(exprTy(), v("hd"), v("tl"))), mkSome(listTy(valTy()), mkCons(valTy(), v("hv"), v("tv")))))
		}),
		tLams([]tBnd{{"lh", heapTy()}, {"gh", heapTy()}, {"hd", exprTy()}, {"tl", listTy(exprTy())}, {"hv", valTy()}, {"tv", listTy(valTy())}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tEq(optTy(valTy()), c.evE(v("lh"), v("gh"), v("hd")), mkSome(valTy(), v("hv"))),
				tEq(optTy(listTy(valTy())), c.evL(v("lh"), v("gh"), v("tl")), mkSome(listTy(valTy()), v("tv"))),
			}, func(h []proof.Term) proof.Term {
				comb := func(o1, o2 proof.Term) proof.Term {
					return tApps(tC("Option.rec", tL1), valTy(), tLam("_", optTy(valTy()), func(proof.Term) proof.Term { return optTy(listTy(valTy())) }),
						mkNone(listTy(valTy())),
						tLam("x", valTy(), func(x proof.Term) proof.Term {
							return tApps(tC("Option.rec", tL1), listTy(valTy()), tLam("_", optTy(listTy(valTy())), func(proof.Term) proof.Term { return optTy(listTy(valTy())) }),
								mkNone(listTy(valTy())),
								tLam("xs", listTy(valTy()), func(xs proof.Term) proof.Term { return mkSome(listTy(valTy()), mkCons(valTy(), x, xs)) }),
								o2)
						}), o1)
				}
				s1 := tCong(optTy(valTy()), optTy(listTy(valTy())), tLam("o", optTy(valTy()), func(o proof.Term) proof.Term { return comb(o, c.evL(v("lh"), v("gh"), v("tl"))) }),
					c.evE(v("lh"), v("gh"), v("hd")), mkSome(valTy(), v("hv")), h[0])
				s2 := tCong(optTy(listTy(valTy())), optTy(listTy(valTy())), tLam("o", optTy(listTy(valTy())), func(o proof.Term) proof.Term { return comb(mkSome(valTy(), v("hv")), o) }),
					c.evL(v("lh"), v("gh"), v("tl")), mkSome(listTy(valTy()), v("tv")), h[1])
				return tEqTrans(optTy(listTy(valTy())), comb(c.evE(v("lh"), v("gh"), v("hd")), c.evL(v("lh"), v("gh"), v("tl"))),
					comb(mkSome(valTy(), v("hv")), c.evL(v("lh"), v("gh"), v("tl"))),
					mkSome(listTy(valTy()), mkCons(valTy(), v("hv"), v("tv"))), s1, s2)
			})
		}))

	// RB.FrameOK owner owner' muVC muVC' gh gh' tid
	c.frameProp = e.def("RB.FrameOK", tArrs(optTy(natTy()), optTy(natTy()), vcTy(), vcTy(), heapTy(), heapTy(), natTy(), tProp),
		tLams([]tBnd{{"o1", optTy(natTy())}, {"o2", optTy(natTy())}, {"m1", vcTy()}, {"m2", vcTy()}, {"gh1", heapTy()}, {"gh2", heapTy()}, {"tid", natTy()}}, func(v func(string) proof.Term) proof.Term {
			c1 := tAnd(tEq(optTy(natTy()), v("o1"), v("o2")), tAnd(tEq(vcTy(), v("m1"), v("m2")), tEq(heapTy(), v("gh1"), v("gh2"))))
			c2 := tAnd(tEq(optTy(natTy()), v("o1"), mkNone(natTy())), tAnd(tEq(optTy(natTy()), v("o2"), mkSome(natTy(), v("tid"))), tAnd(L.vcLess(v("m1"), v("m2")), tEq(heapTy(), v("gh1"), v("gh2")))))
			c3 := tAnd(tEq(optTy(natTy()), v("o1"), mkSome(natTy(), v("tid"))), tAnd(tEq(optTy(natTy()), v("o2"), mkNone(natTy())), tAnd(L.vcLess(v("m1"), v("m2")), tEq(heapTy(), v("gh1"), v("gh2")))))
			c4 := tAnd(tEq(optTy(natTy()), v("o1"), mkSome(natTy(), v("tid"))), tAnd(tEq(optTy(natTy()), v("o2"), mkSome(natTy(), v("tid"))), L.vcLess(v("m1"), v("m2"))))
			return c.orChain([]proof.Term{c1, c2, c3, c4})
		}))

	// RB.accOK_add_imm : addr ∈ {0,1,5} -> AccOK tS muVC (tid, addr, read, tm)
	c.accOKAddImm = e.def("RB.accOK_add_imm",
		tPis([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"tid", natTy()}, {"addr", natTy()}, {"tm", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApp(L.isImmAddr, v("addr")), tApps(L.accOK, v("tS"), v("muVC"), mkAcc(v("tid"), v("addr"), c.akR, v("tm"))))
		}),
		tLams([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"tid", natTy()}, {"addr", natTy()}, {"tm", natTy()}}, func(v func(string) proof.Term) proof.Term {
			isR := tEq(tC("CoreGo.AccessKind"), c.akR, c.akR)
			pre := tAnd(tEq(natTy(), v("tid"), L.nat0), L.natLe(v("tm"), v("tS")))
			p0 := tAnd(tEq(natTy(), v("addr"), L.nat0), isR)
			p1 := tAnd(tEq(natTy(), v("addr"), L.nat1), tOr(isR, pre))
			p5 := tAnd(tEq(natTy(), v("addr"), L.nat5), isR)
			pd := tAnd(tApp(L.isDataAddr, v("addr")), tOr(pre, L.natLe(v("tm"), L.vcGet(v("muVC"), v("tid")))))
			r5d := tOr(p5, pd)
			r15d := tOr(p1, r5d)
			imm := []proof.Term{tEq(natTy(), v("addr"), L.nat0), tEq(natTy(), v("addr"), L.nat1), tEq(natTy(), v("addr"), L.nat5)}
			return tLam("hi", tOr(imm[0], tOr(imm[1], imm[2])), func(hi proof.Term) proof.Term {
				return tOrRec(imm[0], tOr(imm[1], imm[2]), tOr(p0, r15d),
					tLam("h0", imm[0], func(h0 proof.Term) proof.Term {
						return tOrInl(p0, r15d, tAndI(imm[0], isR, h0, tRefl(tC("CoreGo.AccessKind"), c.akR)))
					}),
					tLam("h15", tOr(imm[1], imm[2]), func(h15 proof.Term) proof.Term {
						return tOrRec(imm[1], imm[2], tOr(p0, r15d),
							tLam("h1", imm[1], func(h1 proof.Term) proof.Term {
								return tOrInr(p0, r15d, tOrInl(p1, r5d, tAndI(imm[1], tOr(isR, pre), h1, tOrInl(isR, pre, tRefl(tC("CoreGo.AccessKind"), c.akR)))))
							}),
							tLam("h5", imm[2], func(h5 proof.Term) proof.Term {
								return tOrInr(p0, r15d, tOrInr(p1, r5d, tOrInl(p5, pd, tAndI(imm[2], isR, h5, tRefl(tC("CoreGo.AccessKind"), c.akR)))))
							}), h15)
					}), hi)
			})
		}))

	// RB.accOK_add_data : isDataAddr addr -> AccOK tS vc (tid, addr, k, vcGet vc tid)
	c.accOKAddData = e.def("RB.accOK_add_data",
		tPis([]tBnd{{"tS", natTy()}, {"vc", vcTy()}, {"tid", natTy()}, {"addr", natTy()}, {"k", tC("CoreGo.AccessKind")}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApp(L.isDataAddr, v("addr")), tApps(L.accOK, v("tS"), v("vc"), mkAcc(v("tid"), v("addr"), v("k"), L.vcGet(v("vc"), v("tid")))))
		}),
		tLams([]tBnd{{"tS", natTy()}, {"vc", vcTy()}, {"tid", natTy()}, {"addr", natTy()}, {"k", tC("CoreGo.AccessKind")}}, func(v func(string) proof.Term) proof.Term {
			tm := L.vcGet(v("vc"), v("tid"))
			isR := tEq(tC("CoreGo.AccessKind"), v("k"), c.akR)
			pre := tAnd(tEq(natTy(), v("tid"), L.nat0), L.natLe(tm, v("tS")))
			p0 := tAnd(tEq(natTy(), v("addr"), L.nat0), isR)
			p1 := tAnd(tEq(natTy(), v("addr"), L.nat1), tOr(isR, pre))
			p5 := tAnd(tEq(natTy(), v("addr"), L.nat5), isR)
			pd := tAnd(tApp(L.isDataAddr, v("addr")), tOr(pre, L.natLe(tm, tm)))
			return tLam("hd", tApp(L.isDataAddr, v("addr")), func(hd proof.Term) proof.Term {
				return tOrInr(p0, tOr(p1, tOr(p5, pd)),
					tOrInr(p1, tOr(p5, pd),
						tOrInr(p5, pd,
							tAndI(tApp(L.isDataAddr, v("addr")), tOr(pre, L.natLe(tm, tm)), hd, tOrInr(pre, L.natLe(tm, tm), L.natLeRefl(tm))))))
			})
		}))
}
