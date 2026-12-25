//go:build verify

package ringbuf

import (
	"fmt"

	"github.com/mtaufen/go-verify/proof"
)

// seqFrame represents a single outer Stmt.seq(_, rhs) or Stmt.callRun(dsts, _) wrapper.
type seqFrame struct {
	isSeq bool
	arg   proof.Term
}

func (c *rbCtx) wrapFrames(fs []seqFrame, leaf proof.Term) proof.Term {
	cur := leaf
	for i := len(fs) - 1; i >= 0; i-- {
		if fs[i].isSeq {
			cur = c.seqS(cur, fs[i].arg)
		} else {
			cur = c.callRunS(fs[i].arg, cur)
		}
	}
	return cur
}

// liftStepThroughFrames lifts a leaf step lemma:
//   hLeaf : ∀ c1, Step p tid (running leaf l g) c1 -> mkRunExists c1 R
// into:
//   ∀ c2, Step p tid (running (wrapFrames fs leaf) l g) c2 -> mkRunExists c2 (fun s l' g' => s = wrapFrames fs s_new ∧ R s_new l' g')
// Actually returns the lifted proof for a specific (c2, hStep), keeping each frame a single `tApps` of liftSeqStep/liftCrStep!
func (c *rbCtx) liftThroughFrames(
	fs []seqFrame, leaf, l, g proof.Term,
	R func(s, l, g proof.Term) proof.Term,
	leafFn func(c1, hStep1 proof.Term) proof.Term,
) func(c2, hStep2 proof.Term) proof.Term {
	// Build lifted R predicates bottom-up (from innermost frame i = len(fs)-1 to 0).
	// Wait: `liftSeqStep` wraps `R` into `fun s l g => ∃ s1', s = seq s1' s2 ∧ R s1' l g`.
	// Calling `curR` directly as a lambda keeps terms tiny and exact.
	type layer struct {
		inner proof.Term
		R     func(s, l, g proof.Term) proof.Term
		fn    func(c1, h1 proof.Term) proof.Term
	}
	cur := layer{inner: leaf, R: R, fn: leafFn}
	for i := len(fs) - 1; i >= 0; i-- {
		fr := fs[i]
		prev := cur
		if fr.isSeq {
			nextInner := c.seqS(prev.inner, fr.arg)
			prevRFn := tLams([]tBnd{{"sx", stmtTy()}, {"lx", locTy()}, {"gx", gTy()}}, func(w func(string) proof.Term) proof.Term {
				return prev.R(w("sx"), w("lx"), w("gx"))
			})
			nextR := func(s, lx, gx proof.Term) proof.Term {
				return tEx(stmtTy(), tLam("s1'", stmtTy(), func(s1p proof.Term) proof.Term {
					return tAnd(tEq(stmtTy(), s, c.seqS(s1p, fr.arg)), prev.R(s1p, lx, gx))
				}))
			}
			nextFn := func(c2, h2 proof.Term) proof.Term {
				hPrev := tLams([]tBnd{{"c1", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLam("h1", mkStep(c.p, tC("Nat.zero"), mkRunCfg(prev.inner, l, g), w("c1")), func(h1 proof.Term) proof.Term {
						return prev.fn(w("c1"), h1)
					})
				})
				_ = hPrev
				panic("use liftThroughFramesTid")
			}
			_ = nextInner; _ = prevRFn; _ = nextR; _ = nextFn
		}
	}
	return cur.fn
}

// liftThroughFramesTid is the real thread-ID-parameterized frame lifter.
// Returns (wrappedR, liftedProof) where liftedProof has type:
//   ∀ c2, Step p tid (running (wrapFrames fs leaf) l g) c2 -> mkRunExists c2 wrappedR.
func (c *rbCtx) liftThroughFramesTid(
	fs []seqFrame, tid, leaf, l, g proof.Term,
	R func(s, l, g proof.Term) proof.Term,
	leafFn func(c1, h1 proof.Term) proof.Term,
) (func(s, l, g proof.Term) proof.Term, func(c2, h2 proof.Term) proof.Term) {
	curInner := leaf
	curR := R
	curFn := leafFn
	for i := len(fs) - 1; i >= 0; i-- {
		fr := fs[i]
		pInner, pR, pFn := curInner, curR, curFn
		pRLam := tLams([]tBnd{{"sx", stmtTy()}, {"lx", locTy()}, {"gx", gTy()}}, func(w func(string) proof.Term) proof.Term {
			return pR(w("sx"), w("lx"), w("gx"))
		})
		if fr.isSeq {
			curInner = c.seqS(pInner, fr.arg)
			curR = func(s, lx, gx proof.Term) proof.Term {
				return tEx(stmtTy(), tLam("s1'", stmtTy(), func(s1p proof.Term) proof.Term {
					return tAnd(tEq(stmtTy(), s, c.seqS(s1p, fr.arg)), pR(s1p, lx, gx))
				}))
			}
			curFn = func(c2, h2 proof.Term) proof.Term {
				hPrev := tLam("c1", cfgTy(), func(c1 proof.Term) proof.Term {
					return tLam("h1", mkStep(c.p, tid, mkRunCfg(pInner, l, g), c1), func(h1 proof.Term) proof.Term {
						return pFn(c1, h1)
					})
				})
				return tApps(c.liftSeqStep, c.p, tid, pInner, fr.arg, l, g, pRLam,
					c.stmtNeSkip(pInner), c.stmtNePanicRun(pInner), c.stmtNeReturnRun(pInner), c.stmtNeBranch(pInner),
					hPrev, c2, h2)
			}
		} else {
			curInner = c.callRunS(fr.arg, pInner)
			curR = func(s, lx, gx proof.Term) proof.Term {
				return tEx(stmtTy(), tLam("b'", stmtTy(), func(bp proof.Term) proof.Term {
					return tAnd(tEq(stmtTy(), s, c.callRunS(fr.arg, bp)), pR(bp, lx, gx))
				}))
			}
			curFn = func(c2, h2 proof.Term) proof.Term {
				hPrev := tLam("c1", cfgTy(), func(c1 proof.Term) proof.Term {
					return tLam("h1", mkStep(c.p, tid, mkRunCfg(pInner, l, g), c1), func(h1 proof.Term) proof.Term {
						return pFn(c1, h1)
					})
				})
				return tApps(c.liftCrStep, c.p, tid, fr.arg, pInner, l, g, pRLam,
					c.stmtNeSkip(pInner), c.stmtNeReturnRun(pInner), c.stmtNePanicRun(pInner),
					hPrev, c2, h2)
			}
		}
	}
	return curR, curFn
}

// unpackWrappedRun unpacks a proof of `mkRunExists c2 wrappedR` produced by liftThroughFramesTid,
// giving the caller (sNew, lNew, gNew, heqCfg, hLeafR) where `heqCfg : c2 = running (wrapFrames fs sNew) lNew gNew`!
func (c *rbCtx) unpackWrappedRun(
	fs []seqFrame, c2, goal proof.Term,
	R func(s, l, g proof.Term) proof.Term,
	wrappedR func(s, l, g proof.Term) proof.Term,
	h proof.Term,
	body func(sNew, lNew, gNew, heqCfg, hR proof.Term) proof.Term,
) proof.Term {
	var peel func(i int, s, lx, gx, heqCfg, hw proof.Term) proof.Term
	peel = func(i int, s, lx, gx, heqCfg, hw proof.Term) proof.Term {
		if i == len(fs) {
			return body(s, lx, gx, heqCfg, hw)
		}
		fr := fs[i]
		var nextR func(sx, lx2, gx2 proof.Term) proof.Term
		nextR = R
		for j := len(fs) - 1; j > i; j-- {
			prev := nextR
			fj := fs[j]
			if fj.isSeq {
				nextR = func(sx, lx2, gx2 proof.Term) proof.Term {
					return tEx(stmtTy(), tLam("s1'", stmtTy(), func(s1p proof.Term) proof.Term {
						return tAnd(tEq(stmtTy(), sx, c.seqS(s1p, fj.arg)), prev(s1p, lx2, gx2))
					}))
				}
			} else {
				nextR = func(sx, lx2, gx2 proof.Term) proof.Term {
					return tEx(stmtTy(), tLam("b'", stmtTy(), func(bp proof.Term) proof.Term {
						return tAnd(tEq(stmtTy(), sx, c.callRunS(fj.arg, bp)), prev(bp, lx2, gx2))
					}))
				}
			}
		}
		wrap := func(sp proof.Term) proof.Term {
			if fr.isSeq {
				return c.seqS(sp, fr.arg)
			}
			return c.callRunS(fr.arg, sp)
		}
		return tExE(stmtTy(), tLam("sp", stmtTy(), func(sp proof.Term) proof.Term {
			return tAnd(tEq(stmtTy(), s, wrap(sp)), nextR(sp, lx, gx))
		}), goal, hw, tLam("sp", stmtTy(), func(sp proof.Term) proof.Term {
			return tLam("hp", tAnd(tEq(stmtTy(), s, wrap(sp)), nextR(sp, lx, gx)), func(hp proof.Term) proof.Term {
				hs := tAndL(tEq(stmtTy(), s, wrap(sp)), nextR(sp, lx, gx), hp)
				hr := tAndR(tEq(stmtTy(), s, wrap(sp)), nextR(sp, lx, gx), hp)
				eq2 := tEqTrans(cfgTy(), c2, mkRunCfg(s, lx, gx), mkRunCfg(wrap(sp), lx, gx), heqCfg,
					tCong(stmtTy(), cfgTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term { return mkRunCfg(sx, lx, gx) }), s, wrap(sp), hs))
				return peel(i+1, sp, lx, gx, eq2, hr)
			})
		}))
	}
	return tExE(stmtTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
		return tEx(locTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term {
			return tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term {
				return tAnd(tEq(cfgTy(), c2, mkRunCfg(sx, lx, gx)), wrappedR(sx, lx, gx))
			}))
		}))
	}), goal, h, tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
		return tLam("e1", tEx(locTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term {
			return tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term {
				return tAnd(tEq(cfgTy(), c2, mkRunCfg(sx, lx, gx)), wrappedR(sx, lx, gx))
			}))
		})), func(e1 proof.Term) proof.Term {
			return tExE(locTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term {
				return tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term {
					return tAnd(tEq(cfgTy(), c2, mkRunCfg(sx, lx, gx)), wrappedR(sx, lx, gx))
				}))
			}), goal, e1, tLam("lx", locTy(), func(lx proof.Term) proof.Term {
				return tLam("e2", tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term {
					return tAnd(tEq(cfgTy(), c2, mkRunCfg(sx, lx, gx)), wrappedR(sx, lx, gx))
				})), func(e2 proof.Term) proof.Term {
					return tExE(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term {
						return tAnd(tEq(cfgTy(), c2, mkRunCfg(sx, lx, gx)), wrappedR(sx, lx, gx))
					}), goal, e2, tLam("gx", gTy(), func(gx proof.Term) proof.Term {
						return tLam("e3", tAnd(tEq(cfgTy(), c2, mkRunCfg(sx, lx, gx)), wrappedR(sx, lx, gx)), func(e3 proof.Term) proof.Term {
							he := tAndL(tEq(cfgTy(), c2, mkRunCfg(sx, lx, gx)), wrappedR(sx, lx, gx), e3)
							hw := tAndR(tEq(cfgTy(), c2, mkRunCfg(sx, lx, gx)), wrappedR(sx, lx, gx), e3)
							return peel(0, sx, lx, gx, he, hw)
						})
					}))
				})
			}))
		})
	}))
}

// eqStepFrames wraps a leaf equality `hEq : c1 = running sNew lNew gNew` through `fs` when
// `c2 = running (wrapFrames fs sNew) lNew gNew` is needed directly (e.g. from an atomic step lemma).
func (c *rbCtx) liftEqStep(
	fs []seqFrame, tid, leaf, l, g, c2, h2, goal proof.Term,
	R func(s, l, g proof.Term) proof.Term,
	leafFn func(c1, h1 proof.Term) proof.Term,
	body func(sNew, lNew, gNew, heqCfg, hR proof.Term) proof.Term,
) proof.Term {
	// Wait: for seq(s1, s2), peelFrames keeps `wrapFrames` consistent across nested seqs.
	wR, wFn := c.liftThroughFramesTid(fs, tid, leaf, l, g, R, leafFn)
	hRes := wFn(c2, h2)
	return c.unpackWrappedRun(fs, c2, goal, R, wR, hRes, body)
}

// Helper: prove `c1 = running sNew lNew gNew` gives `mkRunExists c1 (fun s l g => s = sNew ∧ l = lNew ∧ g = gNew)`.
func (c *rbCtx) eqToRunExists(c1, sNew, lNew, gNew, heq proof.Term) proof.Term {
	R := func(s, l, g proof.Term) proof.Term {
		return tAnd(tEq(stmtTy(), s, sNew), tAnd(tEq(locTy(), l, lNew), tEq(gTy(), g, gNew)))
	}
	return c.mkRunExistsI(sNew, lNew, gNew, heq,
		tAndI(tEq(stmtTy(), sNew, sNew), tAnd(tEq(locTy(), lNew, lNew), tEq(gTy(), gNew, gNew)),
			tRefl(stmtTy(), sNew), tAndI(tEq(locTy(), lNew, lNew), tEq(gTy(), gNew, gNew), tRefl(locTy(), lNew), tRefl(gTy(), gNew))),
		R, c1)
}

// eqRunUnpack wraps `body` by replacing `s, l, g` using `s = sNew ∧ l = lNew ∧ g = gNew`.
func (c *rbCtx) runEqPred(sNew, lNew, gNew proof.Term) func(s, l, g proof.Term) proof.Term {
	return func(s, l, g proof.Term) proof.Term {
		return tAnd(tEq(stmtTy(), s, sNew), tAnd(tEq(locTy(), l, lNew), tEq(gTy(), g, gNew)))
	}
}

type rbLiftEqCache struct {
	seqEq proof.Term
	crEq  proof.Term
}

var rbLiftEqCaches = map[*proof.Builder]*rbLiftEqCache{}

func (c *rbCtx) liftEqCache() *rbLiftEqCache {
	if lc, ok := rbLiftEqCaches[c.e.b]; ok {
		return lc
	}
	lc := &rbLiftEqCache{}
	rbLiftEqCaches[c.e.b] = lc
	e, I := c.e, c.I
	unpackT := func(goal, h proof.Term, mkP func(s, l, g proof.Term) proof.Term, body func(s, l, g, hp proof.Term) proof.Term) proof.Term {
		p2 := func(s, l proof.Term) proof.Term { return tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return mkP(s, l, gx) })) }
		p1 := func(s proof.Term) proof.Term { return tEx(locTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return p2(s, lx) })) }
		return tExE(stmtTy(), tLam("sx", stmtTy(), p1), goal, h, tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
			return tLam("e1", p1(sx), func(e1 proof.Term) proof.Term {
				return tExE(locTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return p2(sx, lx) }), goal, e1, tLam("lx", locTy(), func(lx proof.Term) proof.Term {
					return tLam("e2", p2(sx, lx), func(e2 proof.Term) proof.Term {
						return tExE(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return mkP(sx, lx, gx) }), goal, e2, tLam("gx", gTy(), func(gx proof.Term) proof.Term {
							return tLam("hp", mkP(sx, lx, gx), func(hp proof.Term) proof.Term { return body(sx, lx, gx, hp) })
						}))
					})
				}))
			})
		}))
	}
	wrapCfgFn := func(f func(proof.Term) proof.Term, dflt proof.Term) proof.Term {
		return tLam("cfg", cfgTy(), func(cfg proof.Term) proof.Term {
			return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return cfgTy() }),
				tLams([]tBnd{{"s0", stmtTy()}, {"l0", locTy()}, {"g0", gTy()}}, func(z func(string) proof.Term) proof.Term {
					return mkRunCfg(f(z("s0")), z("l0"), z("g0"))
				}),
				dflt,
				tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return dflt }),
				tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return dflt }),
				cfg)
		})
	}
	lc.seqEq = e.def("RB.lift_seq_eq",
		tPis([]tBnd{
			{"p", progTy()}, {"tid", natTy()}, {"s1", stmtTy()}, {"s2", stmtTy()},
			{"l", locTy()}, {"g", gTy()}, {"sNew", stmtTy()}, {"lNew", locTy()}, {"gNew", gTy()},
		}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tNot(tEq(stmtTy(), v("s1"), c.skipS)),
				tPi("ve", exprTy(), func(ve proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("s1"), tApp(tC("CoreGo.Stmt.panicRun"), ve))) }),
				tPi("res", listTy(exprTy()), func(res proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("s1"), c.retRunS(res))) }),
				tPi("lbl", natTy(), func(lbl proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("s1"), tApp(tC("CoreGo.Stmt.branch"), lbl))) }),
				tPi("c1", cfgTy(), func(c1 proof.Term) proof.Term {
					return tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), c1), tEq(cfgTy(), c1, mkRunCfg(v("sNew"), v("lNew"), v("gNew"))))
				}),
				tPi("c2", cfgTy(), func(c2 proof.Term) proof.Term {
					return tArr(mkStep(v("p"), v("tid"), mkRunCfg(c.seqS(v("s1"), v("s2")), v("l"), v("g")), c2),
						tEq(cfgTy(), c2, mkRunCfg(c.seqS(v("sNew"), v("s2")), v("lNew"), v("gNew"))))
				}))
		}),
		tLams([]tBnd{
			{"p", progTy()}, {"tid", natTy()}, {"s1", stmtTy()}, {"s2", stmtTy()},
			{"l", locTy()}, {"g", gTy()}, {"sNew", stmtTy()}, {"lNew", locTy()}, {"gNew", gTy()},
		}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tNot(tEq(stmtTy(), v("s1"), c.skipS)),
				tPi("ve", exprTy(), func(ve proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("s1"), tApp(tC("CoreGo.Stmt.panicRun"), ve))) }),
				tPi("res", listTy(exprTy()), func(res proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("s1"), c.retRunS(res))) }),
				tPi("lbl", natTy(), func(lbl proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("s1"), tApp(tC("CoreGo.Stmt.branch"), lbl))) }),
				tPi("c1", cfgTy(), func(c1 proof.Term) proof.Term {
					return tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), c1), tEq(cfgTy(), c1, mkRunCfg(v("sNew"), v("lNew"), v("gNew"))))
				}),
			}, func(h []proof.Term) proof.Term {
				return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
					return tLam("hs", mkStep(v("p"), v("tid"), mkRunCfg(c.seqS(v("s1"), v("s2")), v("l"), v("g")), c2), func(hs proof.Term) proof.Term {
						hNoUB := tLam("hu", mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), tC("CoreGo.Config.ub")), func(hu proof.Term) proof.Term {
							he := tApps(h[4], tC("CoreGo.Config.ub"), hu)
							return tApps(c.eqRunNeUB, v("sNew"), v("lNew"), v("gNew"), tEqSymm(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(v("sNew"), v("lNew"), v("gNew")), he))
						})
						goal := tEq(cfgTy(), c2, mkRunCfg(c.seqS(v("sNew"), v("s2")), v("lNew"), v("gNew")))
						hex := tApps(I.invSeq, v("p"), v("tid"), v("s1"), v("s2"), v("l"), v("g"), c2, h[0], h[1], h[2], h[3], hNoUB, hs)
						mkP := func(s1p, lp, gp proof.Term) proof.Term {
							return tAnd(mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), mkRunCfg(s1p, lp, gp)),
								tEq(cfgTy(), c2, mkRunCfg(c.seqS(s1p, v("s2")), lp, gp)))
						}
						return unpackT(goal, hex, mkP, func(s1p, lp, gp, hp proof.Term) proof.Term {
							hSt := tAndL(mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), mkRunCfg(s1p, lp, gp)), tEq(cfgTy(), c2, mkRunCfg(c.seqS(s1p, v("s2")), lp, gp)), hp)
							hEq := tAndR(mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), mkRunCfg(s1p, lp, gp)), tEq(cfgTy(), c2, mkRunCfg(c.seqS(s1p, v("s2")), lp, gp)), hp)
							he := tApps(h[4], mkRunCfg(s1p, lp, gp), hSt)
							wFn := wrapCfgFn(func(sx proof.Term) proof.Term { return c.seqS(sx, v("s2")) }, tC("CoreGo.Config.ub"))
							return tEqTrans(cfgTy(), c2, mkRunCfg(c.seqS(s1p, v("s2")), lp, gp), mkRunCfg(c.seqS(v("sNew"), v("s2")), v("lNew"), v("gNew")),
								hEq, tCong(cfgTy(), cfgTy(), wFn, mkRunCfg(s1p, lp, gp), mkRunCfg(v("sNew"), v("lNew"), v("gNew")), he))
						})
					})
				})
			})
		}))
	lc.crEq = e.def("RB.lift_cr_eq",
		tPis([]tBnd{
			{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"b", stmtTy()},
			{"l", locTy()}, {"g", gTy()}, {"sNew", stmtTy()}, {"lNew", locTy()}, {"gNew", gTy()},
		}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tNot(tEq(stmtTy(), v("b"), c.skipS)),
				tPi("res", listTy(exprTy()), func(res proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("b"), c.retRunS(res))) }),
				tPi("ve", exprTy(), func(ve proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("b"), tApp(tC("CoreGo.Stmt.panicRun"), ve))) }),
				tPi("c1", cfgTy(), func(c1 proof.Term) proof.Term {
					return tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("b"), v("l"), v("g")), c1), tEq(cfgTy(), c1, mkRunCfg(v("sNew"), v("lNew"), v("gNew"))))
				}),
				tPi("c2", cfgTy(), func(c2 proof.Term) proof.Term {
					return tArr(mkStep(v("p"), v("tid"), mkRunCfg(c.callRunS(v("dsts"), v("b")), v("l"), v("g")), c2),
						tEq(cfgTy(), c2, mkRunCfg(c.callRunS(v("dsts"), v("sNew")), v("lNew"), v("gNew"))))
				}))
		}),
		tLams([]tBnd{
			{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"b", stmtTy()},
			{"l", locTy()}, {"g", gTy()}, {"sNew", stmtTy()}, {"lNew", locTy()}, {"gNew", gTy()},
		}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tNot(tEq(stmtTy(), v("b"), c.skipS)),
				tPi("res", listTy(exprTy()), func(res proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("b"), c.retRunS(res))) }),
				tPi("ve", exprTy(), func(ve proof.Term) proof.Term { return tNot(tEq(stmtTy(), v("b"), tApp(tC("CoreGo.Stmt.panicRun"), ve))) }),
				tPi("c1", cfgTy(), func(c1 proof.Term) proof.Term {
					return tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("b"), v("l"), v("g")), c1), tEq(cfgTy(), c1, mkRunCfg(v("sNew"), v("lNew"), v("gNew"))))
				}),
			}, func(h []proof.Term) proof.Term {
				return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
					return tLam("hs", mkStep(v("p"), v("tid"), mkRunCfg(c.callRunS(v("dsts"), v("b")), v("l"), v("g")), c2), func(hs proof.Term) proof.Term {
						hNoPan := tLams([]tBnd{{"pv", valTy()}, {"gx", gTy()}}, func(w func(string) proof.Term) proof.Term {
							tgt := tApps(tC("CoreGo.Config.panicked"), w("pv"), w("gx"))
							return tLam("hp", mkStep(v("p"), v("tid"), mkRunCfg(v("b"), v("l"), v("g")), tgt), func(hp proof.Term) proof.Term {
								he := tApps(h[3], tgt, hp)
								return tApps(c.eqRunNePan, v("sNew"), v("lNew"), v("gNew"), w("pv"), w("gx"), tEqSymm(cfgTy(), tgt, mkRunCfg(v("sNew"), v("lNew"), v("gNew")), he))
							})
						})
						hNoUB := tLam("hu", mkStep(v("p"), v("tid"), mkRunCfg(v("b"), v("l"), v("g")), tC("CoreGo.Config.ub")), func(hu proof.Term) proof.Term {
							he := tApps(h[3], tC("CoreGo.Config.ub"), hu)
							return tApps(c.eqRunNeUB, v("sNew"), v("lNew"), v("gNew"), tEqSymm(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(v("sNew"), v("lNew"), v("gNew")), he))
						})
						goal := tEq(cfgTy(), c2, mkRunCfg(c.callRunS(v("dsts"), v("sNew")), v("lNew"), v("gNew")))
						hex := tApps(I.invCallRun, v("p"), v("tid"), v("dsts"), v("b"), v("l"), v("g"), c2, h[0], h[1], h[2], hNoPan, hNoUB, hs)
						mkP := func(bp, lp, gp proof.Term) proof.Term {
							return tAnd(mkStep(v("p"), v("tid"), mkRunCfg(v("b"), v("l"), v("g")), mkRunCfg(bp, lp, gp)),
								tEq(cfgTy(), c2, mkRunCfg(c.callRunS(v("dsts"), bp), lp, gp)))
						}
						return unpackT(goal, hex, mkP, func(bp, lp, gp, hp proof.Term) proof.Term {
							hSt := tAndL(mkStep(v("p"), v("tid"), mkRunCfg(v("b"), v("l"), v("g")), mkRunCfg(bp, lp, gp)), tEq(cfgTy(), c2, mkRunCfg(c.callRunS(v("dsts"), bp), lp, gp)), hp)
							hEq := tAndR(mkStep(v("p"), v("tid"), mkRunCfg(v("b"), v("l"), v("g")), mkRunCfg(bp, lp, gp)), tEq(cfgTy(), c2, mkRunCfg(c.callRunS(v("dsts"), bp), lp, gp)), hp)
							he := tApps(h[3], mkRunCfg(bp, lp, gp), hSt)
							wFn := wrapCfgFn(func(sx proof.Term) proof.Term { return c.callRunS(v("dsts"), sx) }, tC("CoreGo.Config.ub"))
							return tEqTrans(cfgTy(), c2, mkRunCfg(c.callRunS(v("dsts"), bp), lp, gp), mkRunCfg(c.callRunS(v("dsts"), v("sNew")), v("lNew"), v("gNew")),
								hEq, tCong(cfgTy(), cfgTy(), wFn, mkRunCfg(bp, lp, gp), mkRunCfg(v("sNew"), v("lNew"), v("gNew")), he))
						})
					})
				})
			})
		}))
	return lc
}

// liftSimpleEq lifts a deterministic leaf equality `hLeaf : ∀ c1, Step leaf c1 -> c1 = running sNew lNew gNew`
// through `fs` to prove `c2 = running (wrapFrames fs sNew) lNew gNew`!
func (c *rbCtx) liftSimpleEq(
	fs []seqFrame, tid, leaf, l, g, c2, h2, sNew, lNew, gNew proof.Term,
	hLeaf func(c1, h1 proof.Term) proof.Term,
) proof.Term {
	_ = c.liftThroughFrames
	if len(fs) == 0 {
		return hLeaf(c2, h2)
	}
	lc := c.liftEqCache()
	curInner := leaf
	curNew := sNew
	curFn := hLeaf
	for i := len(fs) - 1; i >= 0; i-- {
		fr := fs[i]
		pInner, pNew, pFn := curInner, curNew, curFn
		if fr.isSeq {
			curInner = c.seqS(pInner, fr.arg)
			curNew = c.seqS(pNew, fr.arg)
			curFn = func(cx, hx proof.Term) proof.Term {
				hPrev := tLam("c1", cfgTy(), func(c1 proof.Term) proof.Term {
					return tLam("h1", mkStep(c.p, tid, mkRunCfg(pInner, l, g), c1), func(h1 proof.Term) proof.Term {
						return pFn(c1, h1)
					})
				})
				return tApps(lc.seqEq, c.p, tid, pInner, fr.arg, l, g, pNew, lNew, gNew,
					c.stmtNeSkip(pInner), c.stmtNePanicRun(pInner), c.stmtNeReturnRun(pInner), c.stmtNeBranch(pInner),
					hPrev, cx, hx)
			}
		} else {
			curInner = c.callRunS(fr.arg, pInner)
			curNew = c.callRunS(fr.arg, pNew)
			curFn = func(cx, hx proof.Term) proof.Term {
				hPrev := tLam("c1", cfgTy(), func(c1 proof.Term) proof.Term {
					return tLam("h1", mkStep(c.p, tid, mkRunCfg(pInner, l, g), c1), func(h1 proof.Term) proof.Term {
						return pFn(c1, h1)
					})
				})
				return tApps(lc.crEq, c.p, tid, fr.arg, pInner, l, g, pNew, lNew, gNew,
					c.stmtNeSkip(pInner), c.stmtNeReturnRun(pInner), c.stmtNePanicRun(pInner),
					hPrev, cx, hx)
			}
		}
	}
	return curFn(c2, h2)
}

// ---- AST decomposition helpers ----
func (c *rbCtx) seqSpine(s proof.Term) ([]seqFrame, proof.Term) {
	var fs []seqFrame
	cur := s
	for {
		hd, sa := tUnfold(cur)
		if hd.Name == "CoreGo.Stmt.seq" && len(sa) == 2 {
			fs = append(fs, seqFrame{isSeq: true, arg: c.rw(sa[1])})
			cur = sa[0]
		} else if hd.Name == "CoreGo.Stmt.callRun" && len(sa) == 2 {
			fs = append(fs, seqFrame{isSeq: false, arg: c.rw(sa[0])})
			cur = sa[1]
		} else {
			return fs, c.rw(cur)
		}
	}
}

// stepSkipFrame proves `c2 = running (wrapFrames fs[:k] fs[k].arg) l g` when `s = wrapFrames fs skip`.
// Actually, only the innermost seq frame `fs[len-1]` needs to be `isSeq`!
func (c *rbCtx) stepSkipOne(fs []seqFrame, tid, l, g, c2, h2 proof.Term) proof.Term {
	n := len(fs)
	if n == 0 || !fs[n-1].isSeq {
		panic("stepSkipOne expects innermost seq frame")
	}
	rhs := fs[n-1].arg
	outer := fs[:n-1]
	leaf := c.seqS(c.skipS, rhs)
	return c.liftSimpleEq(outer, tid, leaf, l, g, c2, h2, rhs, l, g, func(c1, h1 proof.Term) proof.Term {
		return tApps(c.I.invSeqUB, c.p, tid, rhs, l, g, c1, h1)
	})
}

// stepRetAbortOne proves `c2 = running (wrapFrames fs[:k] (returnRun res)) l g` when `s = wrapFrames fs (returnRun res)`.
func (c *rbCtx) stepRetAbortOne(fs []seqFrame, tid, res, l, g, c2, h2 proof.Term) proof.Term {
	n := len(fs)
	if n == 0 || !fs[n-1].isSeq {
		panic("stepRetAbortOne expects innermost seq frame")
	}
	rhs := fs[n-1].arg
	outer := fs[:n-1]
	rr := c.retRunS(res)
	leaf := c.seqS(rr, rhs)
	// No UB on returnRun res because `res` is always local-only and all idents in `res` are in `lh`!
	return c.liftSimpleEq(outer, tid, leaf, l, g, c2, h2, rr, l, g, func(c1, h1 proof.Term) proof.Term {
		// Wait: caller must guarantee `noUB` on `rr`! We'll pass it in a variant `stepRetAbortOneGuarded`.
		return tApps(c.invSeqRet, c.p, tid, res, rhs, l, g, c1,
			tLam("hu", mkStep(c.p, tid, mkRunCfg(rr, l, g), tC("CoreGo.Config.ub")), func(proof.Term) proof.Term {
				panic("use stepRetAbortOneGuarded")
			}), h1)
	})
}

func (c *rbCtx) stepRetAbortOneGuarded(fs []seqFrame, tid, res, l, g, c2, h2, hNoUB proof.Term) proof.Term {
	n := len(fs)
	if n == 0 || !fs[n-1].isSeq {
		panic("stepRetAbortOneGuarded expects innermost seq frame")
	}
	rhs := fs[n-1].arg
	outer := fs[:n-1]
	rr := c.retRunS(res)
	leaf := c.seqS(rr, rhs)
	return c.liftSimpleEq(outer, tid, leaf, l, g, c2, h2, rr, l, g, func(c1, h1 proof.Term) proof.Term {
		return tApps(c.invSeqRet, c.p, tid, res, rhs, l, g, c1, hNoUB, h1)
	})
}

// invReturnRunNoUB builds `¬ Step p tid (running (returnRun res) (mkLocF lh vc fs) g) ub` cleanly via I.invReturnRun.
func (c *rbCtx) invReturnRunNoUB(tid, res, lh, vc, fs, gh, ms, cs, av, ps, na, obs, hNoGlob proof.Term) proof.Term {
	l := c.mkLocF(lh, vc, fs)
	g := mkG(gh, ms, cs, av, ps, na, obs)
	return tLam("hu", mkStep(c.p, tid, mkRunCfg(c.retRunS(res), l, g), tC("CoreGo.Config.ub")), func(hu proof.Term) proof.Term {
		hex := tApps(c.I.invReturnRun, c.p, tid, lh, vc, fs, gh, ms, cs, av, ps, na, obs, res, tC("CoreGo.Config.ub"), hNoGlob, hu)
		isUB := tLam("x", cfgTy(), func(x proof.Term) proof.Term {
			return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return tProp }),
				tLams([]tBnd{{"_", stmtTy()}, {"_", locTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return tFalse() }),
				tTrue(),
				tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return tFalse() }),
				tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return tFalse() }),
				x)
		})
		return tExE(valTy(), tLam("rv", valTy(), func(rv proof.Term) proof.Term {
			return tEq(cfgTy(), tC("CoreGo.Config.ub"), tApps(tC("CoreGo.Config.returned"), rv, g))
		}), tFalse(), hex, tLam("rv", valTy(), func(rv proof.Term) proof.Term {
			return tLam("he", tEq(cfgTy(), tC("CoreGo.Config.ub"), tApps(tC("CoreGo.Config.returned"), rv, g)), func(he proof.Term) proof.Term {
				return tEqSubst(cfgTy(), tC("CoreGo.Config.ub"), tApps(tC("CoreGo.Config.returned"), rv, g), func(x proof.Term) proof.Term { return tApp(isUB, x) }, tTrueIntro(), he)
			})
		}))
	})
}

func _rbFmtPlaceholder() { _ = fmt.Sprintf }
