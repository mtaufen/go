//go:build verify

package ringbuf

import "github.com/mtaufen/go-verify/proof"

// Small projection, discriminator, and GoMatch helpers used by MainPre and Post.

func (c *rbCtx) sysRunThs(sc proof.Term) proof.Term {
	return tApps(tC("CoreGo.SysConfig.rec", tL1), tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return c.thsTy }),
		tLam("st", tC("CoreGo.SysState"), func(st proof.Term) proof.Term {
			return tApps(tC("CoreGo.SysState.rec", tL1), tLam("_", tC("CoreGo.SysState"), func(proof.Term) proof.Term { return c.thsTy }),
				tLams([]tBnd{{"ths", c.thsTy}, {"g", gTy()}}, func(w func(string) proof.Term) proof.Term { return w("ths") }), st)
		}),
		mkNil(thTy()),
		tLam("g", gTy(), func(proof.Term) proof.Term { return mkNil(thTy()) }),
		tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return mkNil(thTy()) }),
		sc)
}

func (c *rbCtx) sysRunG(sc, defG proof.Term) proof.Term {
	return tApps(tC("CoreGo.SysConfig.rec", tL1), tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return gTy() }),
		tLam("st", tC("CoreGo.SysState"), func(st proof.Term) proof.Term {
			return tApps(tC("CoreGo.SysState.rec", tL1), tLam("_", tC("CoreGo.SysState"), func(proof.Term) proof.Term { return gTy() }),
				tLams([]tBnd{{"ths", c.thsTy}, {"g", gTy()}}, func(w func(string) proof.Term) proof.Term { return w("g") }), st)
		}),
		defG,
		tLam("g", gTy(), func(g proof.Term) proof.Term { return g }),
		tLams([]tBnd{{"_", valTy()}, {"g", gTy()}}, func(w func(string) proof.Term) proof.Term { return w("g") }),
		sc)
}

func (c *rbCtx) thTid(th proof.Term) proof.Term  { return tApp(c.G.thGetTid, th) }
func (c *rbCtx) thStmt(th proof.Term) proof.Term {
	return tApps(tC("CoreGo.ThreadState.rec", tL1), tLam("_", thTy(), func(proof.Term) proof.Term { return stmtTy() }),
		tLams([]tBnd{{"tid", natTy()}, {"s", stmtTy()}, {"l", locTy()}}, func(w func(string) proof.Term) proof.Term { return w("s") }), th)
}
func (c *rbCtx) thLoc(th proof.Term) proof.Term {
	return tApps(tC("CoreGo.ThreadState.rec", tL1), tLam("_", thTy(), func(proof.Term) proof.Term { return locTy() }),
		tLams([]tBnd{{"tid", natTy()}, {"s", stmtTy()}, {"l", locTy()}}, func(w func(string) proof.Term) proof.Term { return w("l") }), th)
}

func (c *rbCtx) tSysRunThsEq(he proof.Term) proof.Term {
	_, args := tUnfold(he) // Eq ty lhs rhs? Wait: inspect via helper or pass explicitly!
	_ = args
	panic("use sysRunThsEq(lhs, rhs, he)")
}

func (c *rbCtx) sysRunThsEq(t1, t2, g1, g2, he proof.Term) proof.Term {
	return tCong(sysCfgTy(), c.thsTy, tLam("x", sysCfgTy(), func(x proof.Term) proof.Term { return c.sysRunThs(x) }), mkSysRun(t1, g1), mkSysRun(t2, g2), he)
}

func (c *rbCtx) sysRunGEq(t1, t2, g1, g2, he proof.Term) proof.Term {
	return tCong(sysCfgTy(), gTy(), tLam("x", sysCfgTy(), func(x proof.Term) proof.Term { return c.sysRunG(x, g1) }), mkSysRun(t1, g1), mkSysRun(t2, g2), he)
}

func (c *rbCtx) thTidEq(th1, th2, he proof.Term) proof.Term {
	return tCong(thTy(), natTy(), tLam("x", thTy(), func(x proof.Term) proof.Term { return c.thTid(x) }), th1, th2, he)
}

func (c *rbCtx) thStmtEq(th1, th2, he proof.Term) proof.Term {
	return tCong(thTy(), stmtTy(), tLam("x", thTy(), func(x proof.Term) proof.Term { return c.thStmt(x) }), th1, th2, he)
}

func (c *rbCtx) thLocEq(th1, th2, he proof.Term) proof.Term {
	return tCong(thTy(), locTy(), tLam("x", thTy(), func(x proof.Term) proof.Term { return c.thLoc(x) }), th1, th2, he)
}

func (c *rbCtx) listNilNeCons(h, tl, he proof.Term) proof.Term {
	isNil := tLam("xs", c.thsTy, func(xs proof.Term) proof.Term {
		return tApps(tC("List.rec", tL1), thTy(), tLam("_", c.thsTy, func(proof.Term) proof.Term { return tProp }),
			tTrue(), tLam("_", thTy(), func(proof.Term) proof.Term { return tLam("_", c.thsTy, func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tFalse() }) }) }), xs)
	})
	return tEqSubst(c.thsTy, mkNil(thTy()), mkCons(thTy(), h, tl), func(xs proof.Term) proof.Term { return tApp(isNil, xs) }, tTrueIntro(), he)
}

func (c *rbCtx) listLen1Ne2(h1, h2, tl, x, he proof.Term) proof.Term {
	tlP := tLam("xs", c.thsTy, func(xs proof.Term) proof.Term {
		return tApps(tC("List.rec", tL1), thTy(), tLam("_", c.thsTy, func(proof.Term) proof.Term { return c.thsTy }),
			mkNil(thTy()), tLam("_", thTy(), func(proof.Term) proof.Term { return tLam("r", c.thsTy, func(r proof.Term) proof.Term { return tLam("_", c.thsTy, func(proof.Term) proof.Term { return r }) }) }), xs)
	})
	// he : cons h1 (cons h2 tl) = [x]  ==>  cons h2 tl = []
	hBad := tCong(c.thsTy, c.thsTy, tlP, mkCons(thTy(), h1, mkCons(thTy(), h2, tl)), mkList(thTy(), x), he)
	return c.listNilNeCons(h2, tl, tEqSymm(c.thsTy, mkCons(thTy(), h2, tl), mkNil(thTy()), hBad))
}

func (c *rbCtx) listExprNeNil(hd, tl, he proof.Term) proof.Term {
	isNil := tLam("xs", listTy(exprTy()), func(xs proof.Term) proof.Term {
		return tApps(tC("List.rec", tL1), exprTy(), tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
			tTrue(), tLam("_", exprTy(), func(proof.Term) proof.Term { return tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tFalse() }) }) }), xs)
	})
	return tEqSubst(listTy(exprTy()), mkNil(exprTy()), mkCons(exprTy(), hd, tl), func(xs proof.Term) proof.Term { return tApp(isNil, xs) }, tTrueIntro(), tEqSymm(listTy(exprTy()), mkCons(exprTy(), hd, tl), mkNil(exprTy()), he))
}

func (c *rbCtx) sysRunNeUB(ths, g, he proof.Term) proof.Term {
	isRun := tLam("x", sysCfgTy(), func(x proof.Term) proof.Term {
		return tApps(tC("CoreGo.SysConfig.rec", tL1), tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return tProp }),
			tLam("_", tC("CoreGo.SysState"), func(proof.Term) proof.Term { return tTrue() }),
			tFalse(),
			tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }),
			tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return tFalse() }),
			x)
	})
	return tEqSubst(sysCfgTy(), mkSysRun(ths, g), tC("CoreGo.SysConfig.ub"), func(x proof.Term) proof.Term { return tApp(isRun, x) }, tTrueIntro(), he)
}

func (c *rbCtx) sysRunNePan(ths, g, pv, g2, he proof.Term) proof.Term {
	isRun := tLam("x", sysCfgTy(), func(x proof.Term) proof.Term {
		return tApps(tC("CoreGo.SysConfig.rec", tL1), tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return tProp }),
			tLam("_", tC("CoreGo.SysState"), func(proof.Term) proof.Term { return tTrue() }),
			tFalse(),
			tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }),
			tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return tFalse() }),
			x)
	})
	return tEqSubst(sysCfgTy(), mkSysRun(ths, g), tApps(tC("CoreGo.SysConfig.panicked"), pv, g2), func(x proof.Term) proof.Term { return tApp(isRun, x) }, tTrueIntro(), he)
}

func (c *rbCtx) sysTermNeUB(g, he proof.Term) proof.Term {
	isTerm := tLam("x", sysCfgTy(), func(x proof.Term) proof.Term {
		return tApps(tC("CoreGo.SysConfig.rec", tL1), tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return tProp }),
			tLam("_", tC("CoreGo.SysState"), func(proof.Term) proof.Term { return tFalse() }),
			tFalse(),
			tLam("_", gTy(), func(proof.Term) proof.Term { return tTrue() }),
			tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return tFalse() }),
			x)
	})
	return tEqSubst(sysCfgTy(), tApp(tC("CoreGo.SysConfig.terminated"), g), tC("CoreGo.SysConfig.ub"), func(x proof.Term) proof.Term { return tApp(isTerm, x) }, tTrueIntro(), he)
}

func (c *rbCtx) sysTermNePan(g, pv, g2, he proof.Term) proof.Term {
	isTerm := tLam("x", sysCfgTy(), func(x proof.Term) proof.Term {
		return tApps(tC("CoreGo.SysConfig.rec", tL1), tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return tProp }),
			tLam("_", tC("CoreGo.SysState"), func(proof.Term) proof.Term { return tFalse() }),
			tFalse(),
			tLam("_", gTy(), func(proof.Term) proof.Term { return tTrue() }),
			tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return tFalse() }),
			x)
	})
	return tEqSubst(sysCfgTy(), tApp(tC("CoreGo.SysConfig.terminated"), g), tApps(tC("CoreGo.SysConfig.panicked"), pv, g2), func(x proof.Term) proof.Term { return tApp(isTerm, x) }, tTrueIntro(), he)
}

// liftThroughFramesFalse proves False when a thread executes Step on `wrapFrames fs leaf` where `leaf` cannot Step at all (e.g. Stmt.go).
func (c *rbCtx) liftThroughFramesFalse(fs []seqFrame, tid, leaf, l, g, c2, hStep proof.Term, leafFalse func(c1, h1 proof.Term) proof.Term) proof.Term {
	var rec func(i int, curC2, curH proof.Term) proof.Term
	rec = func(i int, curC2, curH proof.Term) proof.Term {
		if i == len(fs) {
			return leafFalse(curC2, curH)
		}
		fr := fs[i]
		inner := c.wrapFrames(fs[i+1:], leaf)
		if fr.isSeq {
			noUB := tLam("hu", mkStep(c.p, tid, mkRunCfg(inner, l, g), tC("CoreGo.Config.ub")), func(hu proof.Term) proof.Term {
				return rec(i+1, tC("CoreGo.Config.ub"), hu)
			})
			hex := tApps(c.I.invSeq, c.p, tid, inner, fr.arg, l, g, curC2,
				c.stmtNeSkip(inner), c.stmtNePanicRun(inner), c.stmtNeReturnRun(inner), c.stmtNeBranch(inner), noUB, curH)
			return tExE(stmtTy(), tLam("s1'", stmtTy(), func(s1p proof.Term) proof.Term {
				return tEx(locTy(), tLam("l'", locTy(), func(lp proof.Term) proof.Term {
					return tEx(gTy(), tLam("g'", gTy(), func(gp proof.Term) proof.Term {
						return tAnd(mkStep(c.p, tid, mkRunCfg(inner, l, g), mkRunCfg(s1p, lp, gp)), tEq(cfgTy(), curC2, mkRunCfg(c.seqS(s1p, fr.arg), lp, gp)))
					}))
				}))
			}), tFalse(), hex, tLam("s1'", stmtTy(), func(s1p proof.Term) proof.Term {
				return tLam("e1", tEx(locTy(), tLam("l'", locTy(), func(lp proof.Term) proof.Term {
					return tEx(gTy(), tLam("g'", gTy(), func(gp proof.Term) proof.Term {
						return tAnd(mkStep(c.p, tid, mkRunCfg(inner, l, g), mkRunCfg(s1p, lp, gp)), tEq(cfgTy(), curC2, mkRunCfg(c.seqS(s1p, fr.arg), lp, gp)))
					}))
				})), func(e1 proof.Term) proof.Term {
					return tExE(locTy(), tLam("l'", locTy(), func(lp proof.Term) proof.Term {
						return tEx(gTy(), tLam("g'", gTy(), func(gp proof.Term) proof.Term {
							return tAnd(mkStep(c.p, tid, mkRunCfg(inner, l, g), mkRunCfg(s1p, lp, gp)), tEq(cfgTy(), curC2, mkRunCfg(c.seqS(s1p, fr.arg), lp, gp)))
						}))
					}), tFalse(), e1, tLam("l'", locTy(), func(lp proof.Term) proof.Term {
						return tLam("e2", tEx(gTy(), tLam("g'", gTy(), func(gp proof.Term) proof.Term {
							return tAnd(mkStep(c.p, tid, mkRunCfg(inner, l, g), mkRunCfg(s1p, lp, gp)), tEq(cfgTy(), curC2, mkRunCfg(c.seqS(s1p, fr.arg), lp, gp)))
						})), func(e2 proof.Term) proof.Term {
							return tExE(gTy(), tLam("g'", gTy(), func(gp proof.Term) proof.Term {
								return tAnd(mkStep(c.p, tid, mkRunCfg(inner, l, g), mkRunCfg(s1p, lp, gp)), tEq(cfgTy(), curC2, mkRunCfg(c.seqS(s1p, fr.arg), lp, gp)))
							}), tFalse(), e2, tLam("g'", gTy(), func(gp proof.Term) proof.Term {
								return tLam("e3", tAnd(mkStep(c.p, tid, mkRunCfg(inner, l, g), mkRunCfg(s1p, lp, gp)), tEq(cfgTy(), curC2, mkRunCfg(c.seqS(s1p, fr.arg), lp, gp))), func(e3 proof.Term) proof.Term {
									return rec(i+1, mkRunCfg(s1p, lp, gp), tAndL(mkStep(c.p, tid, mkRunCfg(inner, l, g), mkRunCfg(s1p, lp, gp)), tEq(cfgTy(), curC2, mkRunCfg(c.seqS(s1p, fr.arg), lp, gp)), e3))
								})
							}))
						})
					}))
				})
			}))
		}
		// callRun frame
		noPan := tLams([]tBnd{{"pv", valTy()}, {"gx", gTy()}}, func(w func(string) proof.Term) proof.Term {
			return tLam("hp", mkStep(c.p, tid, mkRunCfg(inner, l, g), tApps(tC("CoreGo.Config.panicked"), w("pv"), w("gx"))), func(hp proof.Term) proof.Term {
				return rec(i+1, tApps(tC("CoreGo.Config.panicked"), w("pv"), w("gx")), hp)
			})
		})
		noUB := tLam("hu", mkStep(c.p, tid, mkRunCfg(inner, l, g), tC("CoreGo.Config.ub")), func(hu proof.Term) proof.Term {
			return rec(i+1, tC("CoreGo.Config.ub"), hu)
		})
		hex := tApps(c.I.invCallRun, c.p, tid, fr.arg, inner, l, g, curC2, c.stmtNeSkip(inner), c.stmtNeReturnRun(inner), c.stmtNePanicRun(inner), noPan, noUB, curH)
		return tExE(stmtTy(), tLam("b'", stmtTy(), func(bp proof.Term) proof.Term {
			return tEx(locTy(), tLam("l'", locTy(), func(lp proof.Term) proof.Term {
				return tEx(gTy(), tLam("g'", gTy(), func(gp proof.Term) proof.Term {
					return tAnd(mkStep(c.p, tid, mkRunCfg(inner, l, g), mkRunCfg(bp, lp, gp)), tEq(cfgTy(), curC2, mkRunCfg(c.callRunS(fr.arg, bp), lp, gp)))
				}))
			}))
		}), tFalse(), hex, tLam("b'", stmtTy(), func(bp proof.Term) proof.Term {
			return tLam("e1", tEx(locTy(), tLam("l'", locTy(), func(lp proof.Term) proof.Term {
				return tEx(gTy(), tLam("g'", gTy(), func(gp proof.Term) proof.Term {
					return tAnd(mkStep(c.p, tid, mkRunCfg(inner, l, g), mkRunCfg(bp, lp, gp)), tEq(cfgTy(), curC2, mkRunCfg(c.callRunS(fr.arg, bp), lp, gp)))
				}))
			})), func(e1 proof.Term) proof.Term {
				return tExE(locTy(), tLam("l'", locTy(), func(lp proof.Term) proof.Term {
					return tEx(gTy(), tLam("g'", gTy(), func(gp proof.Term) proof.Term {
						return tAnd(mkStep(c.p, tid, mkRunCfg(inner, l, g), mkRunCfg(bp, lp, gp)), tEq(cfgTy(), curC2, mkRunCfg(c.callRunS(fr.arg, bp), lp, gp)))
					}))
				}), tFalse(), e1, tLam("l'", locTy(), func(lp proof.Term) proof.Term {
					return tLam("e2", tEx(gTy(), tLam("g'", gTy(), func(gp proof.Term) proof.Term {
						return tAnd(mkStep(c.p, tid, mkRunCfg(inner, l, g), mkRunCfg(bp, lp, gp)), tEq(cfgTy(), curC2, mkRunCfg(c.callRunS(fr.arg, bp), lp, gp)))
					})), func(e2 proof.Term) proof.Term {
						return tExE(gTy(), tLam("g'", gTy(), func(gp proof.Term) proof.Term {
							return tAnd(mkStep(c.p, tid, mkRunCfg(inner, l, g), mkRunCfg(bp, lp, gp)), tEq(cfgTy(), curC2, mkRunCfg(c.callRunS(fr.arg, bp), lp, gp)))
						}), tFalse(), e2, tLam("g'", gTy(), func(gp proof.Term) proof.Term {
							return tLam("e3", tAnd(mkStep(c.p, tid, mkRunCfg(inner, l, g), mkRunCfg(bp, lp, gp)), tEq(cfgTy(), curC2, mkRunCfg(c.callRunS(fr.arg, bp), lp, gp))), func(e3 proof.Term) proof.Term {
								return rec(i+1, mkRunCfg(bp, lp, gp), tAndL(mkStep(c.p, tid, mkRunCfg(inner, l, g), mkRunCfg(bp, lp, gp)), tEq(cfgTy(), curC2, mkRunCfg(c.callRunS(fr.arg, bp), lp, gp)), e3))
							})
						}))
					})
				}))
			})
		}))
	}
	return rec(0, c2, hStep)
}

// goMatchEq proves (fid = expFid ∧ argEs = expArgs ∧ sp = expSp) for a concrete stmt `s` whose leftmost leaf is `Stmt.go expFid expArgs`.
func (c *rbCtx) goMatchEq(s, expFid, expArgs, expSp, fid, argEs, sp, hGM proof.Term) proof.Term {
	return c.goMatchSeqInvert(s, expFid, expArgs, expSp, fid, argEs, sp, hGM)
}

func (c *rbCtx) goMatchSeqInvert(s, expFid, expArgs, expSp, fid, argEs, sp, hGM proof.Term) proof.Term {
	tag := c.stmtTag(s)
	concl := func(fx, ax, sx proof.Term) proof.Term {
		return tAnd(tEq(natTy(), fx, expFid), tAnd(tEq(listTy(exprTy()), ax, expArgs), tEq(stmtTy(), sx, expSp)))
	}
	if tag == 12 {
		// Stmt.go expFid expArgs
		m := tLams([]tBnd{{"sx", stmtTy()}, {"fx", natTy()}, {"ax", listTy(exprTy())}, {"spx", stmtTy()}}, func(w func(string) proof.Term) proof.Term {
			return tLam("_", tApps(tC("CoreGo.GoMatch"), w("sx"), w("fx"), w("ax"), w("spx")), func(proof.Term) proof.Term {
				return tArr(tEq(stmtTy(), w("sx"), s), concl(w("fx"), w("ax"), w("spx")))
			})
		})
		bStmt := tLams([]tBnd{{"f", natTy()}, {"a", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
			return tLam("he", tEq(stmtTy(), tApps(tC("CoreGo.Stmt.go"), w("f"), w("a")), s), func(he proof.Term) proof.Term {
				fP := tLam("x", stmtTy(), func(x proof.Term) proof.Term {
					return tStmtCasesType(x, func(proof.Term) proof.Term { return natTy() }, func(idx int, _ proof.Term, xa []proof.Term) proof.Term {
						if idx == 12 {
							return xa[0]
						}
						return c.L.nat0
					})
				})
				aP := tLam("x", stmtTy(), func(x proof.Term) proof.Term {
					return tStmtCasesType(x, func(proof.Term) proof.Term { return listTy(exprTy()) }, func(idx int, _ proof.Term, xa []proof.Term) proof.Term {
						if idx == 12 {
							return xa[1]
						}
						return mkNil(exprTy())
					})
				})
				hf := tCong(stmtTy(), natTy(), fP, tApps(tC("CoreGo.Stmt.go"), w("f"), w("a")), s, he)
				ha := tCong(stmtTy(), listTy(exprTy()), aP, tApps(tC("CoreGo.Stmt.go"), w("f"), w("a")), s, he)
				return tAndI(tEq(natTy(), w("f"), expFid), tAnd(tEq(listTy(exprTy()), w("a"), expArgs), tEq(stmtTy(), c.skipS, expSp)),
					hf, tAndI(tEq(listTy(exprTy()), w("a"), expArgs), tEq(stmtTy(), c.skipS, expSp), ha, tRefl(stmtTy(), c.skipS)))
			})
		})
		bSeq := tLams([]tBnd{{"s1", stmtTy()}, {"s1p", stmtTy()}, {"s2", stmtTy()}, {"f", natTy()}, {"a", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
			return tLam("_", tApps(tC("CoreGo.GoMatch"), w("s1"), w("f"), w("a"), w("s1p")), func(proof.Term) proof.Term {
				return tLam("_", tArr(tEq(stmtTy(), w("s1"), s), concl(w("f"), w("a"), w("s1p"))), func(proof.Term) proof.Term {
					return tLam("he", tEq(stmtTy(), c.seqS(w("s1"), w("s2")), s), func(he proof.Term) proof.Term {
						return tFalseRec(concl(w("f"), w("a"), c.seqS(w("s1p"), w("s2"))), tEqSubst(stmtTy(), c.seqS(w("s1"), w("s2")), s, func(x proof.Term) proof.Term { return tApp(c.stmtPred(4), x) }, tTrueIntro(), he))
					})
				})
			})
		})
		bCR := tLams([]tBnd{{"ds", listTy(natTy())}, {"b", stmtTy()}, {"bp", stmtTy()}, {"f", natTy()}, {"a", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
			return tLam("_", tApps(tC("CoreGo.GoMatch"), w("b"), w("f"), w("a"), w("bp")), func(proof.Term) proof.Term {
				return tLam("_", tArr(tEq(stmtTy(), w("b"), s), concl(w("f"), w("a"), w("bp"))), func(proof.Term) proof.Term {
					return tLam("he", tEq(stmtTy(), c.callRunS(w("ds"), w("b")), s), func(he proof.Term) proof.Term {
						return tFalseRec(concl(w("f"), w("a"), c.callRunS(w("ds"), w("bp"))), tEqSubst(stmtTy(), c.callRunS(w("ds"), w("b")), s, func(x proof.Term) proof.Term { return tApp(c.stmtPred(27), x) }, tTrueIntro(), he))
					})
				})
			})
		})
		bFR := tLams([]tBnd{{"co", optTy(exprTy())}, {"b", stmtTy()}, {"cur", stmtTy()}, {"curp", stmtTy()}, {"f", natTy()}, {"a", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
			return tLam("_", tApps(tC("CoreGo.GoMatch"), w("cur"), w("f"), w("a"), w("curp")), func(proof.Term) proof.Term {
				return tLam("_", tArr(tEq(stmtTy(), w("cur"), s), concl(w("f"), w("a"), w("curp"))), func(proof.Term) proof.Term {
					return tLam("he", tEq(stmtTy(), tApps(tC("CoreGo.Stmt.forRun"), w("co"), w("b"), w("cur")), s), func(he proof.Term) proof.Term {
						return tFalseRec(concl(w("f"), w("a"), tApps(tC("CoreGo.Stmt.forRun"), w("co"), w("b"), w("curp"))), tEqSubst(stmtTy(), tApps(tC("CoreGo.Stmt.forRun"), w("co"), w("b"), w("cur")), s, func(x proof.Term) proof.Term { return tApp(c.stmtPred(28), x) }, tTrueIntro(), he))
					})
				})
			})
		})
		return tApps(tC("CoreGo.GoMatch.rec"), m, bStmt, bSeq, bCR, bFR, s, fid, argEs, sp, hGM, tRefl(stmtTy(), s))
	}
	// tag == 4: s = seq a b, expSp = seq subSp b
	_, sa := tUnfold(s)
	_, ea := tUnfold(expSp)
	aS, bS, subSp := c.rw(sa[0]), c.rw(sa[1]), c.rw(ea[0])
	m := tLams([]tBnd{{"sx", stmtTy()}, {"fx", natTy()}, {"ax", listTy(exprTy())}, {"spx", stmtTy()}}, func(w func(string) proof.Term) proof.Term {
		return tLam("_", tApps(tC("CoreGo.GoMatch"), w("sx"), w("fx"), w("ax"), w("spx")), func(proof.Term) proof.Term {
			return tArr(tEq(stmtTy(), w("sx"), s), concl(w("fx"), w("ax"), w("spx")))
		})
	})
	bStmt := tLams([]tBnd{{"f", natTy()}, {"a", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
		return tLam("he", tEq(stmtTy(), tApps(tC("CoreGo.Stmt.go"), w("f"), w("a")), s), func(he proof.Term) proof.Term {
			return tFalseRec(concl(w("f"), w("a"), c.skipS), tEqSubst(stmtTy(), tApps(tC("CoreGo.Stmt.go"), w("f"), w("a")), s, func(x proof.Term) proof.Term { return tApp(c.stmtPred(12), x) }, tTrueIntro(), he))
		})
	})
	bSeq := tLams([]tBnd{{"s1", stmtTy()}, {"s1p", stmtTy()}, {"s2", stmtTy()}, {"f", natTy()}, {"a", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
		return tLam("hg1", tApps(tC("CoreGo.GoMatch"), w("s1"), w("f"), w("a"), w("s1p")), func(hg1 proof.Term) proof.Term {
			return tLam("_", tArr(tEq(stmtTy(), w("s1"), s), tAnd(tEq(natTy(), w("f"), expFid), tAnd(tEq(listTy(exprTy()), w("a"), expArgs), tEq(stmtTy(), w("s1p"), expSp)))), func(proof.Term) proof.Term {
				return tLam("he", tEq(stmtTy(), c.seqS(w("s1"), w("s2")), s), func(he proof.Term) proof.Term {
					s1P := tLam("x", stmtTy(), func(x proof.Term) proof.Term {
						return tStmtCasesType(x, func(proof.Term) proof.Term { return stmtTy() }, func(idx int, _ proof.Term, xa []proof.Term) proof.Term {
							if idx == 4 {
								return xa[0]
							}
							return c.skipS
						})
					})
					s2P := tLam("x", stmtTy(), func(x proof.Term) proof.Term {
						return tStmtCasesType(x, func(proof.Term) proof.Term { return stmtTy() }, func(idx int, _ proof.Term, xa []proof.Term) proof.Term {
							if idx == 4 {
								return xa[1]
							}
							return c.skipS
						})
					})
					h1 := tCong(stmtTy(), stmtTy(), s1P, c.seqS(w("s1"), w("s2")), s, he)
					h2 := tCong(stmtTy(), stmtTy(), s2P, c.seqS(w("s1"), w("s2")), s, he)
					hgSub := tEqSubst(stmtTy(), w("s1"), aS, func(sx proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), sx, w("f"), w("a"), w("s1p")) }, hg1, h1)
					hSub := c.goMatchSeqInvert(aS, expFid, expArgs, subSp, w("f"), w("a"), w("s1p"), hgSub)
					hf := tAndL(tEq(natTy(), w("f"), expFid), tAnd(tEq(listTy(exprTy()), w("a"), expArgs), tEq(stmtTy(), w("s1p"), subSp)), hSub)
					ha := tAndL(tEq(listTy(exprTy()), w("a"), expArgs), tEq(stmtTy(), w("s1p"), subSp), tAndR(tEq(natTy(), w("f"), expFid), tAnd(tEq(listTy(exprTy()), w("a"), expArgs), tEq(stmtTy(), w("s1p"), subSp)), hSub))
					hsp := tAndR(tEq(listTy(exprTy()), w("a"), expArgs), tEq(stmtTy(), w("s1p"), subSp), tAndR(tEq(natTy(), w("f"), expFid), tAnd(tEq(listTy(exprTy()), w("a"), expArgs), tEq(stmtTy(), w("s1p"), subSp)), hSub))
					hFullSp := tEqTrans(stmtTy(), c.seqS(w("s1p"), w("s2")), c.seqS(subSp, w("s2")), c.seqS(subSp, bS),
						tCong(stmtTy(), stmtTy(), tLam("x", stmtTy(), func(x proof.Term) proof.Term { return c.seqS(x, w("s2")) }), w("s1p"), subSp, hsp),
						tCong(stmtTy(), stmtTy(), tLam("y", stmtTy(), func(y proof.Term) proof.Term { return c.seqS(subSp, y) }), w("s2"), bS, h2))
					return tAndI(tEq(natTy(), w("f"), expFid), tAnd(tEq(listTy(exprTy()), w("a"), expArgs), tEq(stmtTy(), c.seqS(w("s1p"), w("s2")), expSp)),
						hf, tAndI(tEq(listTy(exprTy()), w("a"), expArgs), tEq(stmtTy(), c.seqS(w("s1p"), w("s2")), expSp), ha, hFullSp))
				})
			})
		})
	})
	bCR := tLams([]tBnd{{"ds", listTy(natTy())}, {"b", stmtTy()}, {"bp", stmtTy()}, {"f", natTy()}, {"a", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
		return tLam("_", tApps(tC("CoreGo.GoMatch"), w("b"), w("f"), w("a"), w("bp")), func(proof.Term) proof.Term {
			return tLam("_", tArr(tEq(stmtTy(), w("b"), s), concl(w("f"), w("a"), w("bp"))), func(proof.Term) proof.Term {
				return tLam("he", tEq(stmtTy(), c.callRunS(w("ds"), w("b")), s), func(he proof.Term) proof.Term {
					return tFalseRec(concl(w("f"), w("a"), c.callRunS(w("ds"), w("bp"))), tEqSubst(stmtTy(), c.callRunS(w("ds"), w("b")), s, func(x proof.Term) proof.Term { return tApp(c.stmtPred(27), x) }, tTrueIntro(), he))
				})
			})
		})
	})
	bFR := tLams([]tBnd{{"co", optTy(exprTy())}, {"b", stmtTy()}, {"cur", stmtTy()}, {"curp", stmtTy()}, {"f", natTy()}, {"a", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
		return tLam("_", tApps(tC("CoreGo.GoMatch"), w("cur"), w("f"), w("a"), w("curp")), func(proof.Term) proof.Term {
			return tLam("_", tArr(tEq(stmtTy(), w("cur"), s), concl(w("f"), w("a"), w("curp"))), func(proof.Term) proof.Term {
				return tLam("he", tEq(stmtTy(), tApps(tC("CoreGo.Stmt.forRun"), w("co"), w("b"), w("cur")), s), func(he proof.Term) proof.Term {
					return tFalseRec(concl(w("f"), w("a"), tApps(tC("CoreGo.Stmt.forRun"), w("co"), w("b"), w("curp"))), tEqSubst(stmtTy(), tApps(tC("CoreGo.Stmt.forRun"), w("co"), w("b"), w("cur")), s, func(x proof.Term) proof.Term { return tApp(c.stmtPred(28), x) }, tTrueIntro(), he))
				})
			})
		})
	})
	return tApps(tC("CoreGo.GoMatch.rec"), m, bStmt, bSeq, bCR, bFR, s, fid, argEs, sp, hGM, tRefl(stmtTy(), s))
}
