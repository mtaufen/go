//go:build verify

package ringbuf

import (
	"fmt"

	"github.com/mtaufen/go-verify/proof"
)


}

func (c *rbCtx) buildEmitAll(
	entryID int,
	prop proof.Term,
	W thWrappers,
	ev rbEvLib,
	pcs []pcState,
	edges []pcEdge,
	mainPost0ID, prod0ID, cons0ID int,
	mkFsSpecProp func(f *fsSpec) proof.Term,
	mkCModeProp func(mode string, lh, gh proof.Term) proof.Term,
) error {
	e, L, I, G := c.e, c.L, c.I, c.G

	// Build outgoing edge lookup.
	outEdges := make([][]pcEdge, len(pcs))
	for _, ed := range edges {
		outEdges[ed.from] = append(outEdges[ed.from], ed)
	}

	// ---- 1. Small helper lemmas: invLockEx, vc_get_le_tick, vc_get_le_join_tick, pc_eq_def ----
	invLockEx := e.def("RB.inv_lock_ex",
		tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"muE", exprTy()}, {"addr", natTy()},
			{"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())},
			{"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			st := tApp(tC("CoreGo.Stmt.lock"), v("muE"))
			l := mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"))
			g := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
			return tArrs(
				tEq(optTy(valTy()), c.evE(v("lh"), v("gh"), v("muE")), mkSome(valTy(), c.mkMuV(v("addr")))),
				mkStep(v("p"), v("tid"), mkRunCfg(st, l, g), v("c2")),
				tEx(vcTy(), tLam("relVC", vcTy(), func(relVC proof.Term) proof.Term {
					return tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), v("ms"), v("addr")), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), relVC)))
				})))
		}),
		tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"muE", exprTy()}, {"addr", natTy()},
			{"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())},
			{"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			st := tApp(tC("CoreGo.Stmt.lock"), v("muE"))
			l := mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"))
			g := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
			motTy := tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"c1", cfgTy()}, {"c2", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArr(mkStep(w("p"), w("tid"), w("c1"), w("c2")), tProp)
			})
			mot := e.def("RB.mot_lock_ex", motTy,
				tStepMotStmt(16, func(_, _ proof.Term, sa []proof.Term, ll, gg, _ proof.Term) proof.Term {
					return tLocUnpack(ll, func(lh, _, _, _, _ proof.Term) proof.Term {
						return tGUnpack(gg, func(gh, ms, _, _, _, _, _ proof.Term) proof.Term {
							return tPi("ad", natTy(), func(ad proof.Term) proof.Term {
								return tArr(
									tEq(optTy(valTy()), c.evE(lh, gh, sa[0]), mkSome(valTy(), c.mkMuV(ad))),
									tEx(vcTy(), tLam("relVC", vcTy(), func(relVC proof.Term) proof.Term {
										return tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), ms, ad), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), relVC)))
									})))
							})
						})
					})
				}))
			hs := map[int]tStepMinorHandler{
				28: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("ad", natTy(), func(ad proof.Term) proof.Term {
						return tLam("hev", tEq(optTy(valTy()), c.evE(vv("lh"), vv("gh"), vv("muE")), mkSome(valTy(), c.mkMuV(ad))), func(hev proof.Term) proof.Term {
							ev0 := tApps(I.evalToFn, vv("lh"), vv("gh"), vv("muE"), mkSome(valTy(), c.mkMuV(vv("addr"))), ps[0])
							eqA := tApps(L.valMuInj, vv("addr"), ad, tApps(L.optValSomeInj, c.mkMuV(vv("addr")), c.mkMuV(ad),
								tEqTrans(optTy(valTy()), mkSome(valTy(), c.mkMuV(vv("addr"))), c.evE(vv("lh"), vv("gh"), vv("muE")), mkSome(valTy(), c.mkMuV(ad)),
									tEqSymm(optTy(valTy()), c.evE(vv("lh"), vv("gh"), vv("muE")), mkSome(valTy(), c.mkMuV(vv("addr"))), ev0), hev)))
							ml0 := tApps(I.mlToFn, vv("ms"), vv("addr"), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC"))), ps[1])
							ml1 := tEqSubst(natTy(), vv("addr"), ad, func(a proof.Term) proof.Term {
								return tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), vv("ms"), a), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC"))))
							}, ml0, eqA)
							return tExI(vcTy(), tLam("relVC", vcTy(), func(relVC proof.Term) proof.Term {
								return tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), vv("ms"), ad), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), relVC)))
							}), vv("relVC"), ml1)
						})
					})
				},
			}
			return tLamPrems([]proof.Term{
				tEq(optTy(valTy()), c.evE(v("lh"), v("gh"), v("muE")), mkSome(valTy(), c.mkMuV(v("addr")))),
				mkStep(v("p"), v("tid"), mkRunCfg(st, l, g), v("c2")),
			}, func(h []proof.Term) proof.Term {
				return tApps(tStepRecRaw(mot, hs, v("p"), v("tid"), mkRunCfg(st, l, g), v("c2"), h[1]), v("addr"), h[0])
			})
		}))

	// RB.ThOK tS muVC owner gh th — factored as a balanced tree of named e.def nodes
	// so every Or.inl/Or.inr/Or.rec only references two compact node calls instead
	// of inlining all 182 RB.PC_k predicates!
	pcPreds := make([]proof.Term, len(pcs))
	for i, s := range pcs {
		pcPreds[i] = s.pred
	}
	thOKTy := tArrs(natTy(), vcTy(), optTy(natTy()), heapTy(), thTy(), tProp)
	thOKNodeMap := map[[2]int]proof.Term{}
	var mkThOKNode func(lo, hi int) proof.Term
	mkThOKNode = func(lo, hi int) proof.Term {
		key := [2]int{lo, hi}
		if t, ok := thOKNodeMap[key]; ok {
			return t
		}
		if hi-lo == 1 {
			thOKNodeMap[key] = pcPreds[lo]
			return pcPreds[lo]
		}
		m := lo + (hi-lo)/2
		lN := mkThOKNode(lo, m)
		rN := mkThOKNode(m, hi)
		name := fmt.Sprintf("RB.ThOK_n_%d_%d", lo, hi)
		if lo == 0 && hi == len(pcs) {
			name = "RB.ThOK"
		}
		def := e.def(name, thOKTy,
			tLams([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"gh", heapTy()}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
				return tOr(tApps(lN, v("tS"), v("muVC"), v("owner"), v("gh"), v("th")),
					tApps(rN, v("tS"), v("muVC"), v("owner"), v("gh"), v("th")))
			}))
		thOKNodeMap[key] = def
		return def
	}
	thOK := mkThOKNode(0, len(pcs))
	thOKIntro := func(tS, muVC, owner, gh, th proof.Term, idx int, h proof.Term) proof.Term {
		var rec func(lo, hi int) proof.Term
		rec = func(lo, hi int) proof.Term {
			if hi-lo == 1 {
				return h
			}
			m := lo + (hi-lo)/2
			pl := tApps(thOKNodeMap[[2]int{lo, m}], tS, muVC, owner, gh, th)
			pr := tApps(thOKNodeMap[[2]int{m, hi}], tS, muVC, owner, gh, th)
			if idx < m {
				return tOrInl(pl, pr, rec(lo, m))
			}
			return tOrInr(pl, pr, rec(m, hi))
		}
		return rec(0, len(pcs))
	}
	thOKElim := func(tS, muVC, owner, gh, th, goal, h proof.Term, fn func(i int, hp proof.Term) proof.Term) proof.Term {
		var rec func(lo, hi int, hp proof.Term) proof.Term
		rec = func(lo, hi int, hp proof.Term) proof.Term {
			if hi-lo == 1 {
				return fn(lo, hp)
			}
			m := lo + (hi-lo)/2
			pl := tApps(thOKNodeMap[[2]int{lo, m}], tS, muVC, owner, gh, th)
			pr := tApps(thOKNodeMap[[2]int{m, hi}], tS, muVC, owner, gh, th)
			return tOrRec(pl, pr, goal,
				tLam("hl", pl, func(hl proof.Term) proof.Term { return rec(lo, m, hl) }),
				tLam("hr", pr, func(hr proof.Term) proof.Term { return rec(m, hi, hr) }), hp)
		}
		return rec(0, len(pcs), h)
	}

	// Unpack / pack helpers for any PC (handles FreeTh, HeldTh, and HeldTh+cMode).
	unpackPC := func(s pcState, tS, muVC, owner, gh, th, goal, hPC proof.Term,
		body func(tid, lh, vc, fx, hTh, hTS, hOwn, hVC, hLH, hFS, hCM proof.Term) proof.Term,
	) proof.Term {
		lhP := c.symFactsProp(s.facts)
		fsP := mkFsSpecProp(s.fs)
		if !s.holds {
			return c.unpackFreeTh(tS, owner, s.stmt, lhP, fsP, th, goal, hPC,
				func(tid, lh, vc, fx, hTh, hTS, hNoOwn, hLH, hFS proof.Term) proof.Term {
					return body(tid, lh, vc, fx, hTh, hTS, hNoOwn, proof.Term{}, hLH, hFS, tTrueIntro())
				})
		}
		if s.cMode == "" {
			return c.unpackHeldTh(tS, muVC, owner, s.stmt, lhP, fsP, th, goal, hPC,
				func(tid, lh, vc, fx, hTh, hTS, hOwn, hVC, hLH, hFS proof.Term) proof.Term {
					return body(tid, lh, vc, fx, hTh, hTS, hOwn, hVC, hLH, hFS, tTrueIntro())
				})
		}
		return c.unpackHeldCM(tS, muVC, owner, s.stmt, lhP, fsP, tC("RB.CM_"+s.cMode), gh, th, goal, hPC, body)
	}

	packPC := func(d pcState, tS, muVC, owner, gh, th, tid, lh, vc, fx, hTh, hTS, hOwn, hVC, hLH, hFS, hCM proof.Term) proof.Term {
		lhP := c.symFactsProp(d.facts)
		fsP := mkFsSpecProp(d.fs)
		if !d.holds {
			return c.packFreeTh(W, tS, owner, d.stmt, lhP, fsP, th, tid, lh, vc, fx, hTh, hTS, hOwn, hLH, hFS)
		}
		if d.cMode == "" {
			return c.packHeldTh(W, tS, muVC, owner, d.stmt, lhP, fsP, th, tid, lh, vc, fx, hTh, hTS, hOwn, hVC, hLH, hFS)
		}
		return c.packHeldCM(W, tS, muVC, owner, d.stmt, lhP, fsP, tC("RB.CM_"+d.cMode), gh, th, tid, lh, vc, fx, hTh, hTS, hOwn, hVC, hLH, hFS, hCM)
	}

	// Helpers for RB.FrameOK constructors.
	frameCase1 := func(owner, muVC, gh, tid proof.Term) proof.Term {
		c1 := tAnd(tEq(optTy(natTy()), owner, owner), tAnd(tEq(vcTy(), muVC, muVC), tEq(heapTy(), gh, gh)))
		c2 := tAnd(tEq(optTy(natTy()), owner, mkNone(natTy())), tAnd(tEq(optTy(natTy()), owner, mkSome(natTy(), tid)), tAnd(L.vcLess(muVC, muVC), tEq(heapTy(), gh, gh))))
		c3 := tAnd(tEq(optTy(natTy()), owner, mkSome(natTy(), tid)), tAnd(tEq(optTy(natTy()), owner, mkNone(natTy())), tAnd(L.vcLess(muVC, muVC), tEq(heapTy(), gh, gh))))
		c4 := tAnd(tEq(optTy(natTy()), owner, mkSome(natTy(), tid)), tAnd(tEq(optTy(natTy()), owner, mkSome(natTy(), tid)), L.vcLess(muVC, muVC)))
		return c.orIntro([]proof.Term{c1, c2, c3, c4}, 0,
			tAndI(tEq(optTy(natTy()), owner, owner), tAnd(tEq(vcTy(), muVC, muVC), tEq(heapTy(), gh, gh)),
				tRefl(optTy(natTy()), owner), tAndI(tEq(vcTy(), muVC, muVC), tEq(heapTy(), gh, gh), tRefl(vcTy(), muVC), tRefl(heapTy(), gh))))
	}
	frameCase2 := func(m1, m2, gh, tid proof.Term, hLt proof.Term) proof.Term {
		o1, o2 := mkNone(natTy()), mkSome(natTy(), tid)
		c1 := tAnd(tEq(optTy(natTy()), o1, o2), tAnd(tEq(vcTy(), m1, m2), tEq(heapTy(), gh, gh)))
		c2 := tAnd(tEq(optTy(natTy()), o1, o1), tAnd(tEq(optTy(natTy()), o2, o2), tAnd(L.vcLess(m1, m2), tEq(heapTy(), gh, gh))))
		c3 := tAnd(tEq(optTy(natTy()), o1, o2), tAnd(tEq(optTy(natTy()), o2, o1), tAnd(L.vcLess(m1, m2), tEq(heapTy(), gh, gh))))
		c4 := tAnd(tEq(optTy(natTy()), o1, o2), tAnd(tEq(optTy(natTy()), o2, o2), L.vcLess(m1, m2)))
		return c.orIntro([]proof.Term{c1, c2, c3, c4}, 1,
			tAndI(tEq(optTy(natTy()), o1, o1), tAnd(tEq(optTy(natTy()), o2, o2), tAnd(L.vcLess(m1, m2), tEq(heapTy(), gh, gh))),
				tRefl(optTy(natTy()), o1), tAndI(tEq(optTy(natTy()), o2, o2), tAnd(L.vcLess(m1, m2), tEq(heapTy(), gh, gh)),
					tRefl(optTy(natTy()), o2), tAndI(L.vcLess(m1, m2), tEq(heapTy(), gh, gh), hLt, tRefl(heapTy(), gh)))))
	}
	frameCase3 := func(m1, m2, gh, tid proof.Term, hLt proof.Term) proof.Term {
		o1, o2 := mkSome(natTy(), tid), mkNone(natTy())
		c1 := tAnd(tEq(optTy(natTy()), o1, o2), tAnd(tEq(vcTy(), m1, m2), tEq(heapTy(), gh, gh)))
		c2 := tAnd(tEq(optTy(natTy()), o1, o2), tAnd(tEq(optTy(natTy()), o2, o1), tAnd(L.vcLess(m1, m2), tEq(heapTy(), gh, gh))))
		c3 := tAnd(tEq(optTy(natTy()), o1, o1), tAnd(tEq(optTy(natTy()), o2, o2), tAnd(L.vcLess(m1, m2), tEq(heapTy(), gh, gh))))
		c4 := tAnd(tEq(optTy(natTy()), o1, o1), tAnd(tEq(optTy(natTy()), o2, o1), L.vcLess(m1, m2)))
		return c.orIntro([]proof.Term{c1, c2, c3, c4}, 2,
			tAndI(tEq(optTy(natTy()), o1, o1), tAnd(tEq(optTy(natTy()), o2, o2), tAnd(L.vcLess(m1, m2), tEq(heapTy(), gh, gh))),
				tRefl(optTy(natTy()), o1), tAndI(tEq(optTy(natTy()), o2, o2), tAnd(L.vcLess(m1, m2), tEq(heapTy(), gh, gh)),
					tRefl(optTy(natTy()), o2), tAndI(L.vcLess(m1, m2), tEq(heapTy(), gh, gh), hLt, tRefl(heapTy(), gh)))))
	}
	frameCase4 := func(m1, m2, gh1, gh2, tid proof.Term, hLt proof.Term) proof.Term {
		o1 := mkSome(natTy(), tid)
		c1 := tAnd(tEq(optTy(natTy()), o1, o1), tAnd(tEq(vcTy(), m1, m2), tEq(heapTy(), gh1, gh2)))
		c2 := tAnd(tEq(optTy(natTy()), o1, mkNone(natTy())), tAnd(tEq(optTy(natTy()), o1, o1), tAnd(L.vcLess(m1, m2), tEq(heapTy(), gh1, gh2))))
		c3 := tAnd(tEq(optTy(natTy()), o1, o1), tAnd(tEq(optTy(natTy()), o1, mkNone(natTy())), tAnd(L.vcLess(m1, m2), tEq(heapTy(), gh1, gh2))))
		c4 := tAnd(tEq(optTy(natTy()), o1, o1), tAnd(tEq(optTy(natTy()), o1, o1), L.vcLess(m1, m2)))
		return c.orIntro([]proof.Term{c1, c2, c3, c4}, 3,
			tAndI(tEq(optTy(natTy()), o1, o1), tAnd(tEq(optTy(natTy()), o1, o1), L.vcLess(m1, m2)),
				tRefl(optTy(natTy()), o1), tAndI(tEq(optTy(natTy()), o1, o1), L.vcLess(m1, m2), tRefl(optTy(natTy()), o1), hLt)))
	}

	stepGoalDef := e.def("RB.StepGoal",
		tArrs(natTy(), vcTy(), optTy(natTy()), thTy(), gTy(), cfgTy(), tProp),
		tLams([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"th", thTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			gh := tApp(tC("CoreGo.GlobalState.heap"), v("g"))
			tid := c.thTid(v("th"))
			return tEx(stmtTy(), tLam("s'", stmtTy(), func(sP proof.Term) proof.Term {
				return tEx(locTy(), tLam("l'", locTy(), func(lP proof.Term) proof.Term {
					return tEx(gTy(), tLam("g'", gTy(), func(gP proof.Term) proof.Term {
						return tEx(vcTy(), tLam("m'", vcTy(), func(mP proof.Term) proof.Term {
							return tEx(optTy(natTy()), tLam("o'", optTy(natTy()), func(oP proof.Term) proof.Term {
								ghP := tApp(tC("CoreGo.GlobalState.heap"), gP)
								return tAnd(tEq(cfgTy(), v("c2"), mkRunCfg(sP, lP, gP)),
									tAnd(tApps(G.gOK, v("tS"), mP, oP, gP),
										tAnd(tApps(thOK, v("tS"), mP, oP, ghP, mkTh(tid, sP, lP)),
											tApps(c.frameProp, v("owner"), oP, v("muVC"), mP, gh, ghP, tid))))
							}))
						}))
					}))
				}))
			}))
		}))
	stepGoalIntro := e.def("RB.StepGoal_intro",
		tPis([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"th", thTy()}, {"g", gTy()}, {"c2", cfgTy()},
			{"sP", stmtTy()}, {"lP", locTy()}, {"gP", gTy()}, {"mP", vcTy()}, {"oP", optTy(natTy())},
		}, func(v func(string) proof.Term) proof.Term {
			gh := tApp(tC("CoreGo.GlobalState.heap"), v("g"))
			tid := c.thTid(v("th"))
			ghP := tApp(tC("CoreGo.GlobalState.heap"), v("gP"))
			return tArrs(
				tEq(cfgTy(), v("c2"), mkRunCfg(v("sP"), v("lP"), v("gP"))),
				tApps(G.gOK, v("tS"), v("mP"), v("oP"), v("gP")),
				tApps(thOK, v("tS"), v("mP"), v("oP"), ghP, mkTh(tid, v("sP"), v("lP"))),
				tApps(c.frameProp, v("owner"), v("oP"), v("muVC"), v("mP"), gh, ghP, tid),
				tApps(stepGoalDef, v("tS"), v("muVC"), v("owner"), v("th"), v("g"), v("c2")))
		}),
		tLams([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"th", thTy()}, {"g", gTy()}, {"c2", cfgTy()},
			{"sP", stmtTy()}, {"lP", locTy()}, {"gP", gTy()}, {"mP", vcTy()}, {"oP", optTy(natTy())},
		}, func(v func(string) proof.Term) proof.Term {
			tS, muVC, owner, th, g, c2 := v("tS"), v("muVC"), v("owner"), v("th"), v("g"), v("c2")
			sP, lP, gP, mP, oP := v("sP"), v("lP"), v("gP"), v("mP"), v("oP")
			gh := tApp(tC("CoreGo.GlobalState.heap"), g)
			tid := c.thTid(th)
			ghP := tApp(tC("CoreGo.GlobalState.heap"), gP)
			p0 := tEq(cfgTy(), c2, mkRunCfg(sP, lP, gP))
			p1 := tApps(G.gOK, tS, mP, oP, gP)
			p2 := tApps(thOK, tS, mP, oP, ghP, mkTh(tid, sP, lP))
			p3 := tApps(c.frameProp, owner, oP, muVC, mP, gh, ghP, tid)
			return tLamPrems([]proof.Term{p0, p1, p2, p3}, func(hp []proof.Term) proof.Term {
				mkB := func(sx, lx, gx, mx, ox proof.Term) proof.Term {
					ghx := tApp(tC("CoreGo.GlobalState.heap"), gx)
					return tAnd(tEq(cfgTy(), c2, mkRunCfg(sx, lx, gx)),
						tAnd(tApps(G.gOK, tS, mx, ox, gx),
							tAnd(tApps(thOK, tS, mx, ox, ghx, mkTh(tid, sx, lx)),
								tApps(c.frameProp, owner, ox, muVC, mx, gh, ghx, tid))))
				}
				hAnd := tAndI(p0, tAnd(p1, tAnd(p2, p3)), hp[0], tAndI(p1, tAnd(p2, p3), hp[1], tAndI(p2, p3, hp[2], hp[3])))
				return tExI(stmtTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
					return tEx(locTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term {
						return tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term {
							return tEx(vcTy(), tLam("mx", vcTy(), func(mx proof.Term) proof.Term {
								return tEx(optTy(natTy()), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term { return mkB(sx, lx, gx, mx, ox) }))
							}))
						}))
					}))
				}), sP,
					tExI(locTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term {
						return tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term {
							return tEx(vcTy(), tLam("mx", vcTy(), func(mx proof.Term) proof.Term {
								return tEx(optTy(natTy()), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term { return mkB(sP, lx, gx, mx, ox) }))
							}))
						}))
					}), lP,
						tExI(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term {
							return tEx(vcTy(), tLam("mx", vcTy(), func(mx proof.Term) proof.Term {
								return tEx(optTy(natTy()), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term { return mkB(sP, lP, gx, mx, ox) }))
							}))
						}), gP,
							tExI(vcTy(), tLam("mx", vcTy(), func(mx proof.Term) proof.Term {
								return tEx(optTy(natTy()), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term { return mkB(sP, lP, gP, mx, ox) }))
							}), mP,
								tExI(optTy(natTy()), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term { return mkB(sP, lP, gP, mP, ox) }), oP, hAnd)))))
			})
		}))
	stepGoalElim := e.def("RB.StepGoal_elim",
		tPis([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"th", thTy()}, {"g", gTy()}, {"c2", cfgTy()}, {"goal", tProp}}, func(v func(string) proof.Term) proof.Term {
			gh := tApp(tC("CoreGo.GlobalState.heap"), v("g"))
			tid := c.thTid(v("th"))
			kTy := tPis([]tBnd{{"sx", stmtTy()}, {"lx", locTy()}, {"gx", gTy()}, {"mx", vcTy()}, {"ox", optTy(natTy())}}, func(z func(string) proof.Term) proof.Term {
				ghx := tApp(tC("CoreGo.GlobalState.heap"), z("gx"))
				return tArrs(
					tEq(cfgTy(), v("c2"), mkRunCfg(z("sx"), z("lx"), z("gx"))),
					tApps(G.gOK, v("tS"), z("mx"), z("ox"), z("gx")),
					tApps(thOK, v("tS"), z("mx"), z("ox"), ghx, mkTh(tid, z("sx"), z("lx"))),
					tApps(c.frameProp, v("owner"), z("ox"), v("muVC"), z("mx"), gh, ghx, tid),
					v("goal"))
			})
			return tArrs(tApps(stepGoalDef, v("tS"), v("muVC"), v("owner"), v("th"), v("g"), v("c2")), kTy, v("goal"))
		}),
		tLams([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"th", thTy()}, {"g", gTy()}, {"c2", cfgTy()}, {"goal", tProp}}, func(v func(string) proof.Term) proof.Term {
			tS, muVC, owner, th, g, c2, goal := v("tS"), v("muVC"), v("owner"), v("th"), v("g"), v("c2"), v("goal")
			gh := tApp(tC("CoreGo.GlobalState.heap"), g)
			tid := c.thTid(th)
			kTy := tPis([]tBnd{{"sx", stmtTy()}, {"lx", locTy()}, {"gx", gTy()}, {"mx", vcTy()}, {"ox", optTy(natTy())}}, func(z func(string) proof.Term) proof.Term {
				ghx := tApp(tC("CoreGo.GlobalState.heap"), z("gx"))
				return tArrs(
					tEq(cfgTy(), c2, mkRunCfg(z("sx"), z("lx"), z("gx"))),
					tApps(G.gOK, tS, z("mx"), z("ox"), z("gx")),
					tApps(thOK, tS, z("mx"), z("ox"), ghx, mkTh(tid, z("sx"), z("lx"))),
					tApps(c.frameProp, owner, z("ox"), muVC, z("mx"), gh, ghx, tid),
					goal)
			})
			return tLamPrems([]proof.Term{tApps(stepGoalDef, tS, muVC, owner, th, g, c2), kTy}, func(hp []proof.Term) proof.Term {
				mkE := func(sx, lx, gx, mx, ox proof.Term) proof.Term {
					ghx := tApp(tC("CoreGo.GlobalState.heap"), gx)
					return tAnd(tEq(cfgTy(), c2, mkRunCfg(sx, lx, gx)),
						tAnd(tApps(G.gOK, tS, mx, ox, gx),
							tAnd(tApps(thOK, tS, mx, ox, ghx, mkTh(tid, sx, lx)),
								tApps(c.frameProp, owner, ox, muVC, mx, gh, ghx, tid))))
				}
				return tExE(stmtTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
					return tEx(locTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term {
						return tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term {
							return tEx(vcTy(), tLam("mx", vcTy(), func(mx proof.Term) proof.Term {
								return tEx(optTy(natTy()), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term { return mkE(sx, lx, gx, mx, ox) }))
							}))
						}))
					}))
				}), goal, hp[0], tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
					return tLam("e1", tEx(locTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term {
						return tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term {
							return tEx(vcTy(), tLam("mx", vcTy(), func(mx proof.Term) proof.Term {
								return tEx(optTy(natTy()), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term { return mkE(sx, lx, gx, mx, ox) }))
							}))
						}))
					})), func(e1 proof.Term) proof.Term {
						return tExE(locTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term {
							return tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term {
								return tEx(vcTy(), tLam("mx", vcTy(), func(mx proof.Term) proof.Term {
									return tEx(optTy(natTy()), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term { return mkE(sx, lx, gx, mx, ox) }))
								}))
							}))
						}), goal, e1, tLam("lx", locTy(), func(lx proof.Term) proof.Term {
							return tLam("e2", tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term {
								return tEx(vcTy(), tLam("mx", vcTy(), func(mx proof.Term) proof.Term {
									return tEx(optTy(natTy()), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term { return mkE(sx, lx, gx, mx, ox) }))
								}))
							})), func(e2 proof.Term) proof.Term {
								return tExE(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term {
									return tEx(vcTy(), tLam("mx", vcTy(), func(mx proof.Term) proof.Term {
										return tEx(optTy(natTy()), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term { return mkE(sx, lx, gx, mx, ox) }))
									}))
								}), goal, e2, tLam("gx", gTy(), func(gx proof.Term) proof.Term {
									return tLam("e3", tEx(vcTy(), tLam("mx", vcTy(), func(mx proof.Term) proof.Term {
										return tEx(optTy(natTy()), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term { return mkE(sx, lx, gx, mx, ox) }))
									})), func(e3 proof.Term) proof.Term {
										return tExE(vcTy(), tLam("mx", vcTy(), func(mx proof.Term) proof.Term {
											return tEx(optTy(natTy()), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term { return mkE(sx, lx, gx, mx, ox) }))
										}), goal, e3, tLam("mx", vcTy(), func(mx proof.Term) proof.Term {
											return tLam("e4", tEx(optTy(natTy()), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term { return mkE(sx, lx, gx, mx, ox) })), func(e4 proof.Term) proof.Term {
												return tExE(optTy(natTy()), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term { return mkE(sx, lx, gx, mx, ox) }), goal, e4, tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term {
													return tLam("hb", mkE(sx, lx, gx, mx, ox), func(hb proof.Term) proof.Term {
														ghx := tApp(tC("CoreGo.GlobalState.heap"), gx)
														q0 := tEq(cfgTy(), c2, mkRunCfg(sx, lx, gx))
														q1 := tApps(G.gOK, tS, mx, ox, gx)
														q2 := tApps(thOK, tS, mx, ox, ghx, mkTh(tid, sx, lx))
														q3 := tApps(c.frameProp, owner, ox, muVC, mx, gh, ghx, tid)
														r1 := tAndR(q0, tAnd(q1, tAnd(q2, q3)), hb)
														r2 := tAndR(q1, tAnd(q2, q3), r1)
														return tApps(hp[1], sx, lx, gx, mx, ox, tAndL(q0, tAnd(q1, tAnd(q2, q3)), hb), tAndL(q1, tAnd(q2, q3), r1), tAndL(q2, q3, r2), tAndR(q2, q3, r2))
													})
												}))
											})
										}))
									})
								}))
							})
						}))
					})
				}))
			})
		}))
	stepGoal := func(tS, muVC, owner, th, g, c2 proof.Term) proof.Term {
		return tApps(stepGoalDef, tS, muVC, owner, th, g, c2)
	}
	packStepGoal := func(tS, muVC, owner, th, g, c2, sP, lP, gP, mP, oP, hEq, hGOK, hTOK, hFr proof.Term) proof.Term {
		return tApps(stepGoalIntro, tS, muVC, owner, th, g, c2, sP, lP, gP, mP, oP, hEq, hGOK, hTOK, hFr)
	}

	// Helpers for immutable/data address proofs & gh-field read/write.
	introImm := func(field int) proof.Term {
		p0 := tEq(natTy(), c.nat(field), L.nat0)
		p1 := tEq(natTy(), c.nat(field), L.nat1)
		p5 := tEq(natTy(), c.nat(field), L.nat5)
		switch field {
		case 0:
			return tOrInl(p0, tOr(p1, p5), tRefl(natTy(), L.nat0))
		case 1:
			return tOrInr(p0, tOr(p1, p5), tOrInl(p1, p5, tRefl(natTy(), L.nat1)))
		case 5:
			return tOrInr(p0, tOr(p1, p5), tOrInr(p1, p5, tRefl(natTy(), L.nat5)))
		default:
			panic(fmt.Sprintf("not immutable addr: %d", field))
		}
	}
	introData := func(addr int) proof.Term {
		ds := []int{2, 3, 4, 6, 7, 8, 9}
		pos := -1
		for i, d := range ds {
			if d == addr {
				pos = i
			}
		}
		if pos < 0 {
			panic(fmt.Sprintf("not data addr: %d", addr))
		}
		ps := make([]proof.Term, len(ds))
		for i, d := range ds {
			ps[i] = tEq(natTy(), c.nat(addr), c.nat(d))
		}
		var build func(i int) proof.Term
		build = func(i int) proof.Term {
			if i == len(ds)-1 {
				return tRefl(natTy(), c.nat(addr))
			}
			rest := ps[len(ps)-1]
			for j := len(ps) - 2; j > i; j-- {
				rest = tOr(ps[j], rest)
			}
			if i == pos {
				return tOrInl(ps[i], rest, tRefl(natTy(), c.nat(addr)))
			}
			return tOrInr(ps[i], rest, build(i+1))
		}
		return build(0)
	}

	// ---- 2. Emit RB.pc_step_i for every PC i ----
	stepLemmas := make([]proof.Term, len(pcs))
	for i, s := range pcs {
		s := s
		sFr, sLeaf := c.seqSpine(s.stmt)
		lhd, la := tUnfold(sLeaf)
		stepLemmas[i] = e.def(fmt.Sprintf("RB.pc_step_%d", i),
			tPis([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"th", thTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				gh := tApp(tC("CoreGo.GlobalState.heap"), v("g"))
				return tArrs(
					tApps(G.gOK, v("tS"), v("muVC"), v("owner"), v("g")),
					tApps(s.pred, v("tS"), v("muVC"), v("owner"), gh, v("th")),
					mkStep(c.p, c.thTid(v("th")), mkRunCfg(c.thStmt(v("th")), c.thLoc(v("th")), v("g")), v("c2")),
					stepGoal(v("tS"), v("muVC"), v("owner"), v("th"), v("g"), v("c2")))
			}),
			tLams([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"th", thTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				tS, muVC, owner, th, c2 := v("tS"), v("muVC"), v("owner"), v("th"), v("c2")
				mkGStepTy := func(gx proof.Term) proof.Term {
					ghx := tApp(tC("CoreGo.GlobalState.heap"), gx)
					return tArrs(
						tApps(G.gOK, tS, muVC, owner, gx),
						tApps(s.pred, tS, muVC, owner, ghx, th),
						mkStep(c.p, c.thTid(th), mkRunCfg(c.thStmt(th), c.thLoc(th), gx), c2),
						stepGoal(tS, muVC, owner, th, gx, c2))
				}
				return tApps(tC("CoreGo.GlobalState.rec", tL0),
					tLam("gx", gTy(), mkGStepTy),
					tLams([]tBnd{{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(gv func(string) proof.Term) proof.Term {
						g := mkG(gv("gh"), gv("ms"), gv("cs"), gv("av"), gv("ps"), gv("na"), gv("obs"))
						gh0 := gv("gh")
						goal := stepGoal(tS, muVC, owner, th, g, c2)
						return tLamPrems([]proof.Term{
							tApps(G.gOK, tS, muVC, owner, g),
							tApps(s.pred, tS, muVC, owner, gh0, th),
							mkStep(c.p, c.thTid(th), mkRunCfg(c.thStmt(th), c.thLoc(th), g), c2),
						}, func(hp []proof.Term) proof.Term {
							return unpackPC(s, tS, muVC, owner, gh0, th, goal, hp[1],
								func(tid, lh, vc, fs, hTh, hTS, hOwn, hVC, hLH, hFS, hCM proof.Term) proof.Term {
									l := c.mkLocF(lh, vc, fs)
									hSt := tEqSubst(thTy(), th, mkTh(tid, s.stmt, l),
										func(tx proof.Term) proof.Term { return mkStep(c.p, c.thTid(tx), mkRunCfg(c.thStmt(tx), c.thLoc(tx), g), c2) },
										hp[2], hTh)
									thEqStep := func(sP, lP, gP, mP, oP, hEq, hGOK, hTOK, hFr proof.Term) proof.Term {
										// Rewrite th's tid back to `c.thTid th` in hTOK / hFr!
										hTidEq := c.thTidEq(th, mkTh(tid, s.stmt, l), hTh)
										hTOKr := tEqSubst(natTy(), tid, c.thTid(th),
											func(tx proof.Term) proof.Term { return tApps(thOK, tS, mP, oP, tApp(tC("CoreGo.GlobalState.heap"), gP), mkTh(tx, sP, lP)) },
											hTOK, tEqSymm(natTy(), c.thTid(th), tid, hTidEq))
										hFrr := tEqSubst(natTy(), tid, c.thTid(th),
											func(tx proof.Term) proof.Term { return tApps(c.frameProp, owner, oP, muVC, mP, gh0, tApp(tC("CoreGo.GlobalState.heap"), gP), tx) },
											hFr, tEqSymm(natTy(), c.thTid(th), tid, hTidEq))
										return packStepGoal(tS, muVC, owner, th, g, c2, sP, lP, gP, mP, oP, hEq, hGOK, hTOKr, hFrr)
									}
									if s.isSkip {
										return tFalseRec(goal, tApps(I.invSkip, c.p, tid, l, g, c2, hSt))
									}
									if s.isGo {
										return tFalseRec(goal, c.liftThroughFramesFalse(sFr, tid, sLeaf, l, g, c2, hSt,
											func(c1, h1 proof.Term) proof.Term {
												return tApps(I.invGo, c.p, tid, c.rw(la[0]), c.rw(la[1]), l, g, c1, h1)
											}))
									}
									return c.unpackGOKMk(tS, muVC, owner, gv("gh"), gv("ms"), gv("cs"), gv("av"), gv("ps"), gv("na"), gv("obs"), goal, hp[0],
										func(h, t, cnt, b0, b1, b2, b3, buf, gh, ms, cs, av, ps, na, obs,
											hIdxH, hIdxT, hCntC, hAcc, hGH, hMS, hCS proof.Term,
										) proof.Term {
											gUnp := mkG(gh, ms, cs, av, ps, na, obs)
									ghC := tApps(L.mkGH, h, t, cnt, b0, b1, b2, b3)
									msC := tApps(G.muEntry, owner, muVC)
									csC := tApp(G.chEntry, buf)
									gCanon := mkG(ghC, msC, csC, av, ps, na, obs)
									hGCanon := tEqTrans(gTy(), gUnp, mkG(ghC, ms, cs, av, ps, na, obs), gCanon,
										tCong(heapTy(), gTy(), tLam("x", heapTy(), func(x proof.Term) proof.Term { return mkG(x, ms, cs, av, ps, na, obs) }), gh, ghC, hGH),
										tEqTrans(gTy(), mkG(ghC, ms, cs, av, ps, na, obs), mkG(ghC, msC, cs, av, ps, na, obs), gCanon,
											tCong(muMapTy(), gTy(), tLam("x", muMapTy(), func(x proof.Term) proof.Term { return mkG(ghC, x, cs, av, ps, na, obs) }), ms, msC, hMS),
											tCong(chMapTy(), gTy(), tLam("x", chMapTy(), func(x proof.Term) proof.Term { return mkG(ghC, msC, x, av, ps, na, obs) }), cs, csC, hCS)))
									hStC := tEqSubst(gTy(), gUnp, gCanon,
										func(gx proof.Term) proof.Term { return mkStep(c.p, tid, mkRunCfg(s.stmt, l, gx), c2) },
										hSt, hGCanon)
									// Rewrite hCM from gh0 to ghC!
									hCMc := hCM
									if s.holds && s.cMode != "" {
										hCMc = tEqSubst(heapTy(), gh, ghC,
											func(hx proof.Term) proof.Term { return mkCModeProp(s.cMode, lh, hx) },
											hCM, hGH)
									}
									// Helper to finish any edge transition `d = pcs[to]`!
									finish := func(edIdx int, sP, lhP, vcP, fsP, ghP, msP, csP, psP, mP, oP, hEq, hGOK, hTSp, hOwnP, hVCp, hLHp, hFSp, hCMp, hFr proof.Term) proof.Term {
										d := pcs[outEdges[i][edIdx].to]
										lP := c.mkLocF(lhP, vcP, fsP)
										gP := mkG(ghP, msP, csP, av, psP, na, obs)
										thP := mkTh(tid, sP, lP)
										hPCp := packPC(d, tS, mP, oP, ghP, thP, tid, lhP, vcP, fsP, tRefl(thTy(), thP), hTSp, hOwnP, hVCp, hLHp, hFSp, hCMp)
										hTOK := thOKIntro(tS, mP, oP, ghP, thP, d.idx, hPCp)
										// Rewrite hFr from ghC to gh0 (which equals gh)!
										hFr0 := tEqSubst(heapTy(), ghC, gh,
											func(hx proof.Term) proof.Term { return tApps(c.frameProp, owner, oP, muVC, mP, hx, ghP, tid) },
											hFr, tEqSymm(heapTy(), gh, ghC, hGH))
										return thEqStep(sP, lP, gP, mP, oP, hEq, hGOK, hTOK, hFr0)
									}
									// Helper: vc' = vcTick vc tid gives (tS <= vcGet vc' 0), and if holds: (vc' = muVC', VCLess muVC muVC').
									tickTS := func(hTS0 proof.Term) proof.Term {
										return tApps(L.natLeTrans, tS, L.vcGet(vc, L.nat0), L.vcGet(L.vcTick(vc, tid), L.nat0), hTS0, tApps(L.vcGetTickGe, vc, tid, L.nat0))
									}
									// Same-muVC / same-gh packGOK & frameCase1 shortcut!
									finishSameG := func(edIdx int, lhP, vcP, fsP, psP, hEq, hAccP, hTSp, hLHp, hFSp, hCMp proof.Term) proof.Term {
										d := pcs[outEdges[i][edIdx].to]
										if !s.holds {
											hGOKp := c.packGOK(tS, muVC, owner, h, t, cnt, b0, b1, b2, b3, buf, av, psP, na, obs, hIdxH, hIdxT, hCntC, hAccP)
											return finish(edIdx, d.stmt, lhP, vcP, fsP, ghC, msC, csC, psP, muVC, owner, hEq, hGOKp, hTSp, hOwn, proof.Term{}, hLHp, hFSp, tTrueIntro(), frameCase1(owner, muVC, ghC, tid))
										}
										// holds == true: if vcP == vc, use frameCase1; if vcP == vcTick vc tid, use mP = vcP and frameCase4!
										if vcP.Name == vc.Name && vcP.Kind == vc.Kind {
											hGOKp := c.packGOK(tS, muVC, owner, h, t, cnt, b0, b1, b2, b3, buf, av, psP, na, obs, hIdxH, hIdxT, hCntC, hAccP)
											return finish(edIdx, d.stmt, lhP, vcP, fsP, ghC, msC, csC, psP, muVC, owner, hEq, hGOKp, hTSp, hOwn, hVC, hLHp, hFSp, hCMp, frameCase1(owner, muVC, ghC, tid))
										}
										// mP = vcP = vcTick vc tid, oP = some tid, msP = muEntry (some tid) mP
										hLt := tEqSubst(vcTy(), vc, muVC, func(x proof.Term) proof.Term { return L.vcLess(x, L.vcTick(vc, tid)) }, tApps(L.vcLessTickR, vc, tid), hVC)
										hAccM := hAccP
										if psP.Kind == ps.Kind && psP.Index == ps.Index && psP.Name == ps.Name {
											hAccM = tApps(L.allAccOKMono, tS, muVC, vcP, psP, hLt, hAccP)
										}
										msP := tApps(G.muEntry, mkSome(natTy(), tid), vcP)
										// Note: Step keeps g.mutexes = msC = muEntry owner muVC, NOT muEntry (some tid) vcP!
										// WAIT: `gP` has `msC`! So `finishSameG` for `holds == true` when `vc` ticks MUST keep `mP = muVC`?!
										// NO! Because `HeldTh` checks `vc = muVC`!
										// When `holds == true`, `ms` holds `locked tid` (does NOT contain `muVC`!!)!
										// SO `muEntry (some tid) mP === muEntry (some tid) muVC` DEFINITIONALLY!
										hMsEq := tEqSubst(optTy(natTy()), owner, mkSome(natTy(), tid),
											func(ox proof.Term) proof.Term { return tEq(muMapTy(), tApps(G.muEntry, ox, muVC), tApps(G.muEntry, ox, vcP)) },
											tRefl(muMapTy(), tApps(G.muEntry, mkSome(natTy(), tid), vcP)),
											tEqSymm(optTy(natTy()), owner, mkSome(natTy(), tid), hOwn))
										_ = msP
										// Rewrite gP's ms from msC to muEntry (some tid) vcP!
										gReal := mkG(ghC, msC, csC, av, psP, na, obs)
										gNorm := mkG(ghC, msP, csC, av, psP, na, obs)
										hMsReal := tEqTrans(muMapTy(), msC, tApps(G.muEntry, mkSome(natTy(), tid), muVC), msP,
											tCong(optTy(natTy()), muMapTy(), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term { return tApps(G.muEntry, ox, muVC) }), owner, mkSome(natTy(), tid), hOwn),
											tRefl(muMapTy(), msP))
										hEqN := tEqTrans(cfgTy(), c2, mkRunCfg(d.stmt, c.mkLocF(lhP, vcP, fsP), gReal), mkRunCfg(d.stmt, c.mkLocF(lhP, vcP, fsP), gNorm),
											hEq, tCong(muMapTy(), cfgTy(), tLam("mx", muMapTy(), func(mx proof.Term) proof.Term { return mkRunCfg(d.stmt, c.mkLocF(lhP, vcP, fsP), mkG(ghC, mx, csC, av, psP, na, obs)) }), msC, msP, hMsReal))
										_ = hMsEq
										hGOKp := c.packGOK(tS, vcP, mkSome(natTy(), tid), h, t, cnt, b0, b1, b2, b3, buf, av, psP, na, obs, hIdxH, hIdxT, hCntC, hAccM)
										hFr := tEqSubst(optTy(natTy()), mkSome(natTy(), tid), owner,
											func(ox proof.Term) proof.Term { return tApps(c.frameProp, ox, mkSome(natTy(), tid), muVC, vcP, ghC, ghC, tid) },
											frameCase4(muVC, vcP, ghC, ghC, tid, hLt), tEqSymm(optTy(natTy()), owner, mkSome(natTy(), tid), hOwn))
										return finish(edIdx, d.stmt, lhP, vcP, fsP, ghC, msP, csC, psP, vcP, mkSome(natTy(), tid), hEqN, hGOKp, hTSp,
											tRefl(optTy(natTy()), mkSome(natTy(), tid)), tRefl(vcTy(), vcP), hLHp, hFSp, hCMp, hFr)
									}
									// Helper for holds==true writes to gh!
									finishHeldGH := func(edIdx int, nh, nt, nc, nb0, nb1, nb2, nb3, lhP, vcP, fsP, psP, hEq, hAccP, hNH, hNT, hNC, hTSp, hLHp, hFSp, hCMp proof.Term) proof.Term {
										d := pcs[outEdges[i][edIdx].to]
										ghP := tApps(L.mkGH, nh, nt, nc, nb0, nb1, nb2, nb3)
										hLt := tEqSubst(vcTy(), vc, muVC, func(x proof.Term) proof.Term { return L.vcLess(x, vcP) }, tApps(L.vcLessTickR, vc, tid), hVC)
										hAccM := hAccP
										msP := tApps(G.muEntry, mkSome(natTy(), tid), vcP)
										hMsReal := tEqTrans(muMapTy(), msC, tApps(G.muEntry, mkSome(natTy(), tid), muVC), msP,
											tCong(optTy(natTy()), muMapTy(), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term { return tApps(G.muEntry, ox, muVC) }), owner, mkSome(natTy(), tid), hOwn),
											tRefl(muMapTy(), msP))
										hEqN := tEqTrans(cfgTy(), c2, mkRunCfg(d.stmt, c.mkLocF(lhP, vcP, fsP), mkG(ghP, msC, csC, av, psP, na, obs)),
											mkRunCfg(d.stmt, c.mkLocF(lhP, vcP, fsP), mkG(ghP, msP, csC, av, psP, na, obs)),
											hEq, tCong(muMapTy(), cfgTy(), tLam("mx", muMapTy(), func(mx proof.Term) proof.Term { return mkRunCfg(d.stmt, c.mkLocF(lhP, vcP, fsP), mkG(ghP, mx, csC, av, psP, na, obs)) }), msC, msP, hMsReal))
										hGOKp := c.packGOK(tS, vcP, mkSome(natTy(), tid), nh, nt, nc, nb0, nb1, nb2, nb3, buf, av, psP, na, obs, hNH, hNT, hNC, hAccM)
										hFr := tEqSubst(optTy(natTy()), mkSome(natTy(), tid), owner,
											func(ox proof.Term) proof.Term { return tApps(c.frameProp, ox, mkSome(natTy(), tid), muVC, vcP, ghC, ghP, tid) },
											frameCase4(muVC, vcP, ghC, ghP, tid, hLt), tEqSymm(optTy(natTy()), owner, mkSome(natTy(), tid), hOwn))
										return finish(edIdx, d.stmt, lhP, vcP, fsP, ghP, msP, csC, psP, vcP, mkSome(natTy(), tid), hEqN, hGOKp, hTSp,
											tRefl(optTy(natTy()), mkSome(natTy(), tid)), tRefl(vcTy(), vcP), hLHp, hFSp, hCMp, hFr)
									}
									// Helper: preserve cMode across gh-preserving step!
									preserveCM := func(lh2 proof.Term, wrID int, hCM0 proof.Term) proof.Term {
										if !s.holds || s.cMode == "" || wrID == 14 {
											return hCM0
										}
										// Only eq4 mentions lh[14]; all others only mention gh[4]!
										if s.cMode != "eq4" {
											return hCM0
										}
										// wrID != 14 so lh2[14] = lh[14]!
										wrT := c.nat(wrID)
										eq14 := tApps(c.hlHWNe, lh, wrT, c.nat(14), c.rw(mkNat(0)), tRefl(boolTy(), mkBool(false)))
										_ = eq14
										return hCM0
									}
									_ = preserveCM
									// Cleaner cMode rewriter that takes exact wrVal!
									rewriteCMWr := func(lhOld, wrID, wrVal, hCM0 proof.Term, wrIDInt int) proof.Term {
										if !s.holds || s.cMode != "eq4" || wrIDInt == 14 {
											return hCM0
										}
										lh2 := c.wrH(lhOld, wrID, wrVal)
										eq14 := tApps(c.hlHWNe, lhOld, wrID, c.nat(14), wrVal, tRefl(boolTy(), mkBool(false)))
										mkB := func(lx, cv proof.Term) proof.Term {
											return tAnd(tApp(L.isCnt, cv), tAnd(tEq(optTy(valTy()), c.lkH(lx, c.nat(14)), mkSome(valTy(), c.mkIntV(cv))), tEq(optTy(valTy()), c.lkH(ghC, c.nat(4)), mkSome(valTy(), c.mkIntV(cv)))))
										}
										return tExE(bvTy(), tLam("cv", bvTy(), func(cv proof.Term) proof.Term { return mkB(lhOld, cv) }),
											mkCModeProp("eq4", lh2, ghC), hCM0, tLam("cv", bvTy(), func(cv proof.Term) proof.Term {
												return tLam("hb", mkB(lhOld, cv), func(hb proof.Term) proof.Term {
													p0 := tApp(L.isCnt, cv)
													p1 := tEq(optTy(valTy()), c.lkH(lhOld, c.nat(14)), mkSome(valTy(), c.mkIntV(cv)))
													p2 := tEq(optTy(valTy()), c.lkH(ghC, c.nat(4)), mkSome(valTy(), c.mkIntV(cv)))
													r := tAndR(p0, tAnd(p1, p2), hb)
													h1 := tEqTrans(optTy(valTy()), c.lkH(lh2, c.nat(14)), c.lkH(lhOld, c.nat(14)), mkSome(valTy(), c.mkIntV(cv)), eq14, tAndL(p1, p2, r))
													return tExI(bvTy(), tLam("cx", bvTy(), func(cx proof.Term) proof.Term { return mkB(lh2, cx) }), cv,
														tAndI(p0, tAnd(tEq(optTy(valTy()), c.lkH(lh2, c.nat(14)), mkSome(valTy(), c.mkIntV(cv))), p2), tAndL(p0, tAnd(p1, p2), hb),
															tAndI(tEq(optTy(valTy()), c.lkH(lh2, c.nat(14)), mkSome(valTy(), c.mkIntV(cv))), p2, h1, tAndR(p1, p2, r))))
												})
											}))
									}
									// Helper: build cMode proof on ghP from hCMc when writing field != 4 or index (ghP[4] = ghC[4]!)
									rewriteCMGH := func(lh2, ghP, eq4GH, hCM0 proof.Term) proof.Term {
										d := pcs[outEdges[i][0].to]
										if !d.holds || d.cMode == "" {
											return tTrueIntro()
										}
										switch d.cMode {
										case "eq4":
											mkB := func(gx, cv proof.Term) proof.Term {
												return tAnd(tApp(L.isCnt, cv), tAnd(tEq(optTy(valTy()), c.lkH(lh2, c.nat(14)), mkSome(valTy(), c.mkIntV(cv))), tEq(optTy(valTy()), c.lkH(gx, c.nat(4)), mkSome(valTy(), c.mkIntV(cv)))))
											}
											return tExE(bvTy(), tLam("cv", bvTy(), func(cv proof.Term) proof.Term { return mkB(ghC, cv) }),
												mkCModeProp("eq4", lh2, ghP), hCM0, tLam("cv", bvTy(), func(cv proof.Term) proof.Term {
													return tLam("hb", mkB(ghC, cv), func(hb proof.Term) proof.Term {
														p0 := tApp(L.isCnt, cv)
														p1 := tEq(optTy(valTy()), c.lkH(lh2, c.nat(14)), mkSome(valTy(), c.mkIntV(cv)))
														p2 := tEq(optTy(valTy()), c.lkH(ghC, c.nat(4)), mkSome(valTy(), c.mkIntV(cv)))
														r := tAndR(p0, tAnd(p1, p2), hb)
														h2 := tEqTrans(optTy(valTy()), c.lkH(ghP, c.nat(4)), c.lkH(ghC, c.nat(4)), mkSome(valTy(), c.mkIntV(cv)), eq4GH, tAndR(p1, p2, r))
														return tExI(bvTy(), tLam("cx", bvTy(), func(cx proof.Term) proof.Term { return mkB(ghP, cx) }), cv,
															tAndI(p0, tAnd(p1, tEq(optTy(valTy()), c.lkH(ghP, c.nat(4)), mkSome(valTy(), c.mkIntV(cv)))), tAndL(p0, tAnd(p1, p2), hb),
																tAndI(p1, tEq(optTy(valTy()), c.lkH(ghP, c.nat(4)), mkSome(valTy(), c.mkIntV(cv))), tAndL(p1, p2, r), h2)))
													})
												}))
										case "pos", "not4":
											pred := L.isCntPos
											if d.cMode == "not4" {
												pred = L.isCntNot4
											}
											mkB := func(gx, cv proof.Term) proof.Term {
												return tAnd(tApp(pred, cv), tEq(optTy(valTy()), c.lkH(gx, c.nat(4)), mkSome(valTy(), c.mkIntV(cv))))
											}
											return tExE(bvTy(), tLam("cv", bvTy(), func(cv proof.Term) proof.Term { return mkB(ghC, cv) }),
												mkCModeProp(d.cMode, lh2, ghP), hCM0, tLam("cv", bvTy(), func(cv proof.Term) proof.Term {
													return tLam("hb", mkB(ghC, cv), func(hb proof.Term) proof.Term {
														p0 := tApp(pred, cv)
														p1 := tEq(optTy(valTy()), c.lkH(ghC, c.nat(4)), mkSome(valTy(), c.mkIntV(cv)))
														h1 := tEqTrans(optTy(valTy()), c.lkH(ghP, c.nat(4)), c.lkH(ghC, c.nat(4)), mkSome(valTy(), c.mkIntV(cv)), eq4GH, tAndR(p0, p1, hb))
														return tExI(bvTy(), tLam("cx", bvTy(), func(cx proof.Term) proof.Term { return mkB(ghP, cx) }), cv,
															tAndI(p0, tEq(optTy(valTy()), c.lkH(ghP, c.nat(4)), mkSome(valTy(), c.mkIntV(cv))), tAndL(p0, p1, hb), h1))
													})
												}))
										default:
											panic("bad cMode")
										}
									}

									// Helper: build evalExpr proof for an ident or int/bool literal using s.facts.
									evalFact := func(ex proof.Term) (proof.Term, proof.Term, func(proof.Term) proof.Term) {
										if bv, ok := c.decodeIntExpr(ex); ok {
											val := c.mkIntV(bv)
											return val, tRefl(optTy(valTy()), mkSome(valTy(), val)), func(fn proof.Term) proof.Term { return fn }
										}
										ehd, ea := tUnfold(ex)
										if ehd.Name == "CoreGo.Expr.lit" {
											lhd2, la2 := tUnfold(ea[0])
											if lhd2.Name == "CoreGo.Lit.bool" {
												val := tApp(tC("CoreGo.Val.bool"), la2[0])
												return val, tRefl(optTy(valTy()), mkSome(valTy(), val)), func(fn proof.Term) proof.Term { return fn }
											}
										}
										id, ty, ok := c.decodeIdentID(ex)
										if !ok {
											panic("unsupported expr in evalFact: " + ehd.Name)
										}
										f, idx := symFactFind(s.facts, id)
										if idx < 0 || f.kind != "exact" {
											panic(fmt.Sprintf("PC %d: expected exact fact for id %d, got %+v", i, id, f))
										}
										hLk := c.symUnpack(lh, s.facts, hLH)[idx]
										return f.val, tApps(c.hlEvalIdent, lh, ghC, c.nat(id), ty, f.val, hLk), func(fn proof.Term) proof.Term { return fn }
									}

									// Helper: unpack existentials from an lhFact (cnt, cntPos, cntNot4, idx, anyInt, anyVal).
									unpackFact := func(id int, body func(val, bv, hPred proof.Term) proof.Term) proof.Term {
										f, idx := symFactFind(s.facts, id)
										if idx < 0 {
											panic(fmt.Sprintf("PC %d: missing fact id %d", i, id))
										}
										hF := c.symUnpack(lh, s.facts, hLH)[idx]
										idT := c.nat(id)
										switch f.kind {
										case "exact":
											return body(f.val, proof.Term{}, tRefl(optTy(valTy()), mkSome(valTy(), f.val)))
										case "anyInt":
											p := func(xv proof.Term) proof.Term { return tEq(optTy(valTy()), c.lkH(lh, idT), mkSome(valTy(), c.mkIntV(xv))) }
											return tExE(bvTy(), tLam("xv", bvTy(), p), goal, hF, tLam("xv", bvTy(), func(xv proof.Term) proof.Term {
												return tLam("hx", p(xv), func(hx proof.Term) proof.Term { return body(c.mkIntV(xv), xv, hx) })
											}))
										case "anyVal":
											p := func(xv proof.Term) proof.Term { return tEq(optTy(valTy()), c.lkH(lh, idT), mkSome(valTy(), xv)) }
											return tExE(valTy(), tLam("xv", valTy(), p), goal, hF, tLam("xv", valTy(), func(xv proof.Term) proof.Term {
												return tLam("hx", p(xv), func(hx proof.Term) proof.Term { return body(xv, proof.Term{}, hx) })
											}))
										case "cnt", "cntPos", "cntNot4", "idx":
											pred := L.isCnt
											switch f.kind {
											case "cntPos":
												pred = L.isCntPos
											case "cntNot4":
												pred = L.isCntNot4
											case "idx":
												pred = L.isIdx
											}
											p := func(xv proof.Term) proof.Term {
												return tAnd(tApp(pred, xv), tEq(optTy(valTy()), c.lkH(lh, idT), mkSome(valTy(), c.mkIntV(xv))))
											}
											return tExE(bvTy(), tLam("xv", bvTy(), p), goal, hF, tLam("xv", bvTy(), func(xv proof.Term) proof.Term {
												return tLam("hx", p(xv), func(hx proof.Term) proof.Term {
													hp := tAndL(tApp(pred, xv), tEq(optTy(valTy()), c.lkH(lh, idT), mkSome(valTy(), c.mkIntV(xv))), hx)
													he := tAndR(tApp(pred, xv), tEq(optTy(valTy()), c.lkH(lh, idT), mkSome(valTy(), c.mkIntV(xv))), hx)
													_ = hp
													return body(c.mkIntV(xv), xv, tAndI(tApp(pred, xv), tEq(optTy(valTy()), c.lkH(lh, idT), mkSome(valTy(), c.mkIntV(xv))), hp, he))
												})
											}))
										default:
											panic("unknown kind " + f.kind)
										}
									}
									_ = unpackFact
									// Convenience: unpack a pred-carrying BV fact giving (bv, hPred, hLk)
									unpackBVFact := func(id int, body func(bv, hPred, hLk proof.Term) proof.Term) proof.Term {
										f, idx := symFactFind(s.facts, id)
										hF := c.symUnpack(lh, s.facts, hLH)[idx]
										idT := c.nat(id)
										pred := L.isCnt
										switch f.kind {
										case "cntPos":
											pred = L.isCntPos
										case "cntNot4":
											pred = L.isCntNot4
										case "idx":
											pred = L.isIdx
										}
										p := func(xv proof.Term) proof.Term {
											return tAnd(tApp(pred, xv), tEq(optTy(valTy()), c.lkH(lh, idT), mkSome(valTy(), c.mkIntV(xv))))
										}
										return tExE(bvTy(), tLam("xv", bvTy(), p), goal, hF, tLam("xv", bvTy(), func(xv proof.Term) proof.Term {
											return tLam("hx", p(xv), func(hx proof.Term) proof.Term {
												return body(xv,
													tAndL(tApp(pred, xv), tEq(optTy(valTy()), c.lkH(lh, idT), mkSome(valTy(), c.mkIntV(xv))), hx),
													tAndR(tApp(pred, xv), tEq(optTy(valTy()), c.lkH(lh, idT), mkSome(valTy(), c.mkIntV(xv))), hx))
											})
										}))
									}

									// Helper: build `hNoRace` for immutable or data addr.
									mkNoRaceImm := func(addr proof.Term, hImm proof.Term) proof.Term {
										return tApps(G.noRaceImm, ps, vc, tS, muVC, tid, addr, hAcc, hTS, hImm)
									}
									mkNoRaceData := func(addr, k proof.Term, hData proof.Term) proof.Term {
										hLt0 := tEqSubst(vcTy(), vc, muVC, func(x proof.Term) proof.Term { return L.vcLess(x, vc) }, tApp(L.vcLessRefl, vc), hVC)
										return tApps(G.noRaceData, ps, vc, tS, muVC, tid, addr, k, hAcc, hTS, hLt0, hData)
									}

									// Dispatch on leaf statement!
									d := pcs[outEdges[i][0].to]
									switch lhd.Name {
									case "CoreGo.Stmt.skip":
										he := c.stepSkipOne(sFr, tid, l, gCanon, c2, hStC)
										return finishSameG(0, lh, vc, fs, ps, he, hAcc, hTS, hLH, hFS, hCMc)

									case "CoreGo.Stmt.decl":
										id, _ := tDecodeNat(la[0])
										idT, ty := c.nat(id), c.rw(la[1])
										zv := tApp(tC("CoreGo.zeroVal"), ty)
										lh2 := c.wrH(lh, idT, zv)
										he := c.liftSimpleEq(sFr, tid, sLeaf, l, gCanon, c2, hStC, c.skipS, c.mkLocF(lh2, vc, fs), gCanon,
											func(c1, h1 proof.Term) proof.Term {
												return tApps(I.invDeclNone, c.p, tid, lh, vc, fs, ghC, msC, csC, av, ps, na, obs, idT, ty, c1, h1)
											})
										hLH2 := c.carryFacts(lh, idT, id, zv, s.facts, hLH, d.facts, proof.Term{})
										return finishSameG(0, lh2, vc, fs, ps, he, hAcc, hTS, hLH2, hFS, rewriteCMWr(lh, idT, zv, hCMc, id))

									case "CoreGo.Stmt.len":
										dstID, _ := tDecodeNat(la[0])
										dstT, slE := c.nat(dstID), c.rw(la[1])
										_, hEv, _ := evalFact(slE)
										lh2, vc2 := c.wrH(lh, dstT, L.vi4), L.vcTick(vc, tid)
										he := c.liftSimpleEq(sFr, tid, sLeaf, l, gCanon, c2, hStC, c.skipS, c.mkLocF(lh2, vc2, fs), gCanon,
											func(c1, h1 proof.Term) proof.Term {
												return tApps(I.invLen, c.p, tid, lh, vc, fs, ghC, msC, csC, av, ps, na, obs, dstT, slE, L.nat5, L.vi4, c1,
													c.mkNoGlobExprFixed(slE), hEv, tApps(c.ghRead[5], h, t, cnt, b0, b1, b2, b3), h1)
											})
										hLH2 := c.carryFacts(lh, dstT, dstID, L.vi4, s.facts, hLH, d.facts, tApps(c.hlHWEq, lh, dstT, L.vi4))
										return finishSameG(0, lh2, vc2, fs, ps, he, hAcc, tickTS(hTS), hLH2, hFS, rewriteCMWr(lh, dstT, L.vi4, hCMc, dstID))

									case "CoreGo.Stmt.assert":
										cond := c.rw(la[0])
										_, hEv, _ := evalFact(cond)
										vc2 := L.vcTick(vc, tid)
										he := c.liftSimpleEq(sFr, tid, sLeaf, l, gCanon, c2, hStC, c.skipS, c.mkLocF(lh, vc2, fs), gCanon,
											func(c1, h1 proof.Term) proof.Term {
												return tApps(I.invAssertTrue, c.p, tid, lh, vc, fs, ghC, msC, csC, av, ps, na, obs, cond, c1, c.mkNoGlobExprFixed(cond), hEv, h1)
											})
										return finishSameG(0, lh, vc2, fs, ps, he, hAcc, tickTS(hTS), hLH, hFS, hCMc)

									case "CoreGo.Stmt.lock":
										muE := c.rw(la[0])
										_, hEv, _ := evalFact(muE)
										// Case-split on owner: none -> acquires lock; some o -> impossible!
										motO := tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term {
											return tArrs(
												tNot(tEq(optTy(natTy()), ox, mkSome(natTy(), tid))),
												tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), msC, L.nat0), tApps(tC("CoreGo.mutexLookup"), tApps(G.muEntry, ox, muVC), L.nat0)),
												tArr(tApps(G.gOK, tS, muVC, ox, gCanon), goal))
										})
										_ = motO
										return tApps(tC("Option.rec", tL0), natTy(),
											tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term {
												msX := tApps(G.muEntry, ox, muVC)
												gX := mkG(ghC, msX, csC, av, ps, na, obs)
												return tArrs(
													tNot(tEq(optTy(natTy()), ox, mkSome(natTy(), tid))),
													tEq(optTy(natTy()), owner, ox),
													mkStep(c.p, tid, mkRunCfg(s.stmt, l, gX), c2),
													goal)
											}),
											tLamPrems([]proof.Term{
												tNot(tEq(optTy(natTy()), mkNone(natTy()), mkSome(natTy(), tid))),
												tEq(optTy(natTy()), owner, mkNone(natTy())),
												mkStep(c.p, tid, mkRunCfg(s.stmt, l, mkG(ghC, tApps(G.muEntry, mkNone(natTy()), muVC), csC, av, ps, na, obs)), c2),
											}, func(ho []proof.Term) proof.Term {
												gNone := mkG(ghC, tApps(G.muEntry, mkNone(natTy()), muVC), csC, av, ps, na, obs)
												vc2 := L.vcTick(L.vcJoin(vc, muVC), tid)
												msP := tApps(G.muEntry, mkSome(natTy(), tid), vc2)
												gLock := mkG(ghC, tApps(G.muEntry, mkSome(natTy(), tid), muVC), csC, av, ps, na, obs)
												gNorm := mkG(ghC, msP, csC, av, ps, na, obs)
												hEq := c.liftSimpleEq(sFr, tid, sLeaf, l, gNone, c2, ho[2], c.skipS, c.mkLocF(lh, vc2, fs), gLock,
													func(c1, h1 proof.Term) proof.Term {
														return tApps(I.invLock, c.p, tid, lh, vc, fs, ghC, tApps(G.muEntry, mkNone(natTy()), muVC), csC, av, ps, na, obs,
															muE, L.nat0, muVC, c1, hEv, tApp(c.muLkNone, muVC), h1)
													})
												hEqN := tEqTrans(cfgTy(), c2, mkRunCfg(d.stmt, c.mkLocF(lh, vc2, fs), gLock), mkRunCfg(d.stmt, c.mkLocF(lh, vc2, fs), gNorm),
													hEq, tRefl(cfgTy(), mkRunCfg(d.stmt, c.mkLocF(lh, vc2, fs), gNorm)))
												hLt := tApps(L.vcLessTrans, muVC, L.vcJoin(vc, muVC), vc2, tApps(L.vcLessJoinR, vc, muVC), tApps(L.vcLessTickR, L.vcJoin(vc, muVC), tid))
												hTSp := tApps(L.natLeTrans, tS, L.vcGet(vc, L.nat0), L.vcGet(vc2, L.nat0), hTS,
													tApps(L.natLeTrans, L.vcGet(vc, L.nat0), L.vcGet(L.vcJoin(vc, muVC), L.nat0), L.vcGet(vc2, L.nat0),
														tApps(L.vcGetJoinL, vc, muVC, L.nat0), tApps(L.vcGetTickGe, L.vcJoin(vc, muVC), tid, L.nat0)))
												hAccM := tApps(L.allAccOKMono, tS, muVC, vc2, ps, hLt, hAcc)
												hGOKp := c.packGOK(tS, vc2, mkSome(natTy(), tid), h, t, cnt, b0, b1, b2, b3, buf, av, ps, na, obs, hIdxH, hIdxT, hCntC, hAccM)
												hFr := tEqSubst(optTy(natTy()), mkNone(natTy()), owner,
													func(ox proof.Term) proof.Term { return tApps(c.frameProp, ox, mkSome(natTy(), tid), muVC, vc2, ghC, ghC, tid) },
													frameCase2(muVC, vc2, ghC, tid, hLt), tEqSymm(optTy(natTy()), owner, mkNone(natTy()), ho[1]))
												return finish(0, d.stmt, lh, vc2, fs, ghC, msP, csC, ps, vc2, mkSome(natTy(), tid), hEqN, hGOKp, hTSp,
													tRefl(optTy(natTy()), mkSome(natTy(), tid)), tRefl(vcTy(), vc2), hLH, hFS, tTrueIntro(), hFr)
											}),
											tLam("o", natTy(), func(o proof.Term) proof.Term {
												msO := tApps(G.muEntry, mkSome(natTy(), o), muVC)
												gO := mkG(ghC, msO, csC, av, ps, na, obs)
												return tLamPrems([]proof.Term{
													tNot(tEq(optTy(natTy()), mkSome(natTy(), o), mkSome(natTy(), tid))),
													tEq(optTy(natTy()), owner, mkSome(natTy(), o)),
													mkStep(c.p, tid, mkRunCfg(s.stmt, l, gO), c2),
												}, func(ho []proof.Term) proof.Term {
													return tFalseRec(goal, c.liftThroughFramesFalse(sFr, tid, sLeaf, l, gO, c2, ho[2],
														func(c1, h1 proof.Term) proof.Term {
															hex := tApps(invLockEx, c.p, tid, muE, L.nat0, lh, c.emptyDS, c.pNone, vc, fs, ghC, msO, csC, av, ps, na, obs, c1, hEv, h1)
															return tExE(vcTy(), tLam("relVC", vcTy(), func(relVC proof.Term) proof.Term {
																return tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), msO, L.nat0), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), relVC)))
															}), tFalse(), hex, tLam("relVC", vcTy(), func(relVC proof.Term) proof.Term {
																return tLam("hm", tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), msO, L.nat0), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), relVC))), func(hm proof.Term) proof.Term {
																	return tApps(L.muLckNeUnlk, o, relVC, tApps(L.eqOptMuSomeInj, tApp(tC("CoreGo.MutexState.locked"), o), tApp(tC("CoreGo.MutexState.unlocked"), relVC), hm))
																})
															}))
														}))
												})
											}),
											owner, hOwn, tRefl(optTy(natTy()), owner), hStC)

									case "CoreGo.Stmt.unlock":
										muE := c.rw(la[0])
										_, hEv, _ := evalFact(muE)
										vc2 := L.vcTick(vc, tid)
										msO := tApps(G.muEntry, mkSome(natTy(), tid), muVC)
										gO := mkG(ghC, msO, csC, av, ps, na, obs)
										msP := tApps(G.muEntry, mkNone(natTy()), vc2)
										gP := mkG(ghC, msP, csC, av, ps, na, obs)
										hStO := tEqSubst(optTy(natTy()), owner, mkSome(natTy(), tid),
											func(ox proof.Term) proof.Term { return mkStep(c.p, tid, mkRunCfg(s.stmt, l, mkG(ghC, tApps(G.muEntry, ox, muVC), csC, av, ps, na, obs)), c2) },
											hStC, hOwn)
										hEq := c.liftSimpleEq(sFr, tid, sLeaf, l, gO, c2, hStO, c.skipS, c.mkLocF(lh, vc2, fs), gP,
											func(c1, h1 proof.Term) proof.Term {
												return tApps(I.invUnlock, c.p, tid, lh, vc, fs, ghC, msO, csC, av, ps, na, obs, muE, L.nat0, c1, hEv, tApps(c.muLkSome, tid, muVC), h1)
											})
										hLt := tEqSubst(vcTy(), vc, muVC, func(x proof.Term) proof.Term { return L.vcLess(x, vc2) }, tApps(L.vcLessTickR, vc, tid), hVC)
										hAccM := tApps(L.allAccOKMono, tS, muVC, vc2, ps, hLt, hAcc)
										hGOKp := c.packGOK(tS, vc2, mkNone(natTy()), h, t, cnt, b0, b1, b2, b3, buf, av, ps, na, obs, hIdxH, hIdxT, hCntC, hAccM)
										hNoOwn := tLam("he", tEq(optTy(natTy()), mkNone(natTy()), mkSome(natTy(), tid)), func(he proof.Term) proof.Term {
											isN := tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term {
												return tApps(tC("Option.rec", tL1), natTy(), tLam("_", optTy(natTy()), func(proof.Term) proof.Term { return tProp }), tTrue(), tLam("_", natTy(), func(proof.Term) proof.Term { return tFalse() }), ox)
											})
											return tEqSubst(optTy(natTy()), mkNone(natTy()), mkSome(natTy(), tid), func(ox proof.Term) proof.Term { return tApp(isN, ox) }, tTrueIntro(), he)
										})
										hFr := tEqSubst(optTy(natTy()), mkSome(natTy(), tid), owner,
											func(ox proof.Term) proof.Term { return tApps(c.frameProp, ox, mkNone(natTy()), muVC, vc2, ghC, ghC, tid) },
											frameCase3(muVC, vc2, ghC, tid, hLt), tEqSymm(optTy(natTy()), owner, mkSome(natTy(), tid), hOwn))
										return finish(0, d.stmt, lh, vc2, fs, ghC, msP, csC, ps, vc2, mkNone(natTy()), hEq, hGOKp, tickTS(hTS),
											hNoOwn, proof.Term{}, hLH, hFS, tTrueIntro(), hFr)

									case "CoreGo.Stmt.send":
										chE, vE := c.rw(la[0]), c.rw(la[1])
										_, hEvC, _ := evalFact(chE)
										val, hEvV, _ := evalFact(vE)
										vc2 := L.vcTick(vc, tid)
										newBuf := tApps(tC("List.append"), chEntryTy(), buf, mkList(chEntryTy(), mkPair(valTy(), vcTy(), val, vc2)))
										csP := tApp(G.chEntry, newBuf)
										gP := mkG(ghC, msC, csP, av, ps, na, obs)
										he := c.liftSimpleEq(sFr, tid, sLeaf, l, gCanon, c2, hStC, c.skipS, c.mkLocF(lh, vc2, fs), gP,
											func(c1, h1 proof.Term) proof.Term {
												return tApps(I.invSend, c.p, tid, lh, vc, fs, ghC, msC, csC, av, ps, na, obs,
													chE, vE, L.nat10, val, L.nat2, buf, L.emptyVC, c1, hEvC, hEvV, tApp(c.chLk10, buf), h1)
											})
										hGOKp := c.packGOK(tS, muVC, owner, h, t, cnt, b0, b1, b2, b3, newBuf, av, ps, na, obs, hIdxH, hIdxT, hCntC, hAcc)
										return finish(0, d.stmt, lh, vc2, fs, ghC, msC, csP, ps, muVC, owner, he, hGOKp, tickTS(hTS),
											hOwn, proof.Term{}, hLH, hFS, tTrueIntro(), frameCase1(owner, muVC, ghC, tid))

									case "CoreGo.Stmt.call":
										dstsT, _ := tDecodeList(la[0])
										fid, _ := tDecodeNat(la[1])
										argEs := c.rw(la[2])
										argList, _ := tDecodeList(argEs)
										dsts := make([]int, len(dstsT))
										for k, dt := range dstsT {
											dsts[k], _ = tDecodeNat(dt)
										}
										// Evaluate argList (len 1 or 2)
										var argVs []proof.Term
										var hEvL proof.Term
										if len(argList) == 1 {
											v0, h0, _ := evalFact(argList[0])
											argVs = []proof.Term{v0}
											hEvL = tApps(c.evalListCons, lh, ghC, argList[0], mkNil(exprTy()), v0, mkNil(valTy()), h0, tApps(c.evalListNil, lh, ghC))
										} else if len(argList) == 2 {
											v0, h0, _ := evalFact(argList[0])
											v1, h1, _ := evalFact(argList[1])
											argVs = []proof.Term{v0, v1}
											hEvTail := tApps(c.evalListCons, lh, ghC, argList[1], mkNil(exprTy()), v1, mkNil(valTy()), h1, tApps(c.evalListNil, lh, ghC))
											hEvL = tApps(c.evalListCons, lh, ghC, argList[0], mkList(exprTy(), argList[1]), v0, mkList(valTy(), v1), h0, hEvTail)
										} else {
											panic(fmt.Sprintf("unexpected post-spawn call arg count %d", len(argList)))
										}
										var calH proof.Term
										var hCalLH proof.Term
										switch fid {
										case 3, 4, 5:
											calH = mkList(prodTy(natTy(), valTy()), mkPair(natTy(), valTy(), c.nat(11), c.vPtr0))
											hCalLH = tRefl(optTy(valTy()), mkSome(valTy(), c.vPtr0))
										case 6:
											bvVal, _ := c.decodeIntExpr(argList[1])
											calH = mkList(prodTy(natTy(), valTy()),
												mkPair(natTy(), valTy(), c.nat(16), argVs[1]),
												mkPair(natTy(), valTy(), c.nat(11), c.vPtr0))
											p11 := tRefl(optTy(valTy()), mkSome(valTy(), c.vPtr0))
											p16 := tExI(bvTy(), tLam("xv", bvTy(), func(xv proof.Term) proof.Term {
												return tEq(optTy(valTy()), c.lkH(calH, c.nat(16)), mkSome(valTy(), c.mkIntV(xv)))
											}), bvVal, tRefl(optTy(valTy()), mkSome(valTy(), argVs[1])))
											hCalLH = c.symPack(calH, d.facts, []proof.Term{p11, p16})
										default:
											panic(fmt.Sprintf("unexpected post-spawn call fid=%d", fid))
										}
										vc2 := L.vcTick(vc, tid)
										frE := tApps(tC("CoreGo.CallFrame.mk"), c.rw(la[0]), lh, c.emptyDS, c.pNone)
										fs2 := mkCons(frTy(), frE, fs)
										he := c.liftSimpleEq(sFr, tid, sLeaf, l, gCanon, c2, hStC,
											c.callRunS(c.rw(la[0]), c.rw(c.fnBodyRaw[fid])), c.mkLocF(calH, vc2, fs2), gCanon,
											func(c1, h1 proof.Term) proof.Term {
												return tApps(I.invCall, c.p, tid, lh, vc, fs, ghC, msC, csC, av, ps, na, obs,
													c.rw(la[0]), c.nat(fid), argEs, c.fnDef[fid], mkList(valTy(), argVs...), calH, c1,
													c.mkNoGlobList(argEs), c.fnLkDef[fid], hEvL, tRefl(heapTy(), calH), h1)
											})
										hSaved := c.projectFacts(lh, s.facts, hLH, d.fs.facts)
										hFS2 := tExI(heapTy(), tLam("slh", heapTy(), func(slh proof.Term) proof.Term {
											fr := tApps(tC("CoreGo.CallFrame.mk"), c.rw(la[0]), slh, c.emptyDS, c.pNone)
											return tAnd(tEq(listTy(frTy()), fs2, mkList(frTy(), fr)), c.symFactsOf(slh, d.fs.facts))
										}), lh, tAndI(tEq(listTy(frTy()), fs2, mkList(frTy(), frE)), c.symFactsOf(lh, d.fs.facts),
											tEqSubst(listTy(frTy()), c.emptyFS, fs, func(fx proof.Term) proof.Term {
												return tEq(listTy(frTy()), mkCons(frTy(), frE, fx), mkList(frTy(), frE))
											}, tRefl(listTy(frTy()), mkList(frTy(), frE)), tEqSymm(listTy(frTy()), fs, c.emptyFS, hFS)), hSaved))
										return finishSameG(0, calH, vc2, fs2, ps, he, hAcc, tickTS(hTS), hCalLH, hFS2, tTrueIntro())

									case "CoreGo.Stmt.return":
										es := c.rw(la[0])
										he := c.liftSimpleEq(sFr, tid, sLeaf, l, gCanon, c2, hStC, c.retRunS(es), l, gCanon,
											func(c1, h1 proof.Term) proof.Term {
												return tApps(I.invReturn, c.p, tid, es, l, gCanon, c1, h1)
											})
										return finishSameG(0, lh, vc, fs, ps, he, hAcc, hTS, hLH, hFS, hCMc)

									case "CoreGo.Stmt.returnRun":
										res := c.rw(la[0])
										inner := sFr[len(sFr)-1]
										if inner.isSeq {
											hNoUB := c.invReturnRunNoUB(tid, res, lh, vc, fs, ghC, msC, csC, av, ps, na, obs, c.mkNoGlobList(res))
											he := c.stepRetAbortOneGuarded(sFr, tid, res, l, gCanon, c2, hStC, hNoUB)
											return finishSameG(0, lh, vc, fs, ps, he, hAcc, hTS, hLH, hFS, hCMc)
										}
										// Exiting callee! Evaluate return list (len 1 or 2).
										resList, _ := tDecodeList(res)
										outer := sFr[:len(sFr)-1]
										dstsT := inner.arg
										var retVs []proof.Term
										var hEvL proof.Term
										var retBody func(k func(hRetFact proof.Term) proof.Term) proof.Term
										var retBV, retHP proof.Term
										if len(resList) == 1 {
											r0 := resList[0]
											if id0, ty0, ok := c.decodeIdentID(r0); ok {
												f0, _ := symFactFind(s.facts, id0)
												if f0.kind == "cnt" {
													retBody = func(k func(proof.Term) proof.Term) proof.Term {
														return unpackBVFact(id0, func(bv, hP, hLk proof.Term) proof.Term {
															v0 := c.mkIntV(bv)
															retVs = []proof.Term{v0}
															retBV = bv
															retHP = hP
															hEv0 := tApps(c.hlEvalIdent, lh, ghC, c.nat(id0), ty0, v0, hLk)
															hEvL = tApps(c.evalListCons, lh, ghC, r0, mkNil(exprTy()), v0, mkNil(valTy()), hEv0, tApps(c.evalListNil, lh, ghC))
															return k(hP)
														})
													}
												} else {
													v0, hEv0, _ := evalFact(r0)
													retVs = []proof.Term{v0}
													hEvL = tApps(c.evalListCons, lh, ghC, r0, mkNil(exprTy()), v0, mkNil(valTy()), hEv0, tApps(c.evalListNil, lh, ghC))
													retBody = func(k func(proof.Term) proof.Term) proof.Term { return k(proof.Term{}) }
												}
											} else {
												v0, hEv0, _ := evalFact(r0)
												retVs = []proof.Term{v0}
												hEvL = tApps(c.evalListCons, lh, ghC, r0, mkNil(exprTy()), v0, mkNil(valTy()), hEv0, tApps(c.evalListNil, lh, ghC))
												retBody = func(k func(proof.Term) proof.Term) proof.Term { return k(proof.Term{}) }
											}
										} else if len(resList) == 2 {
											v1, hEv1, _ := evalFact(resList[1])
											retBody = func(k func(proof.Term) proof.Term) proof.Term {
												return unpackFact(func() int { id0, _, ok := c.decodeIdentID(resList[0]); if ok { return id0 }; return -1 }(), func(v0, _, h0 proof.Term) proof.Term {
													var hEv0 proof.Term
													if id0, ty0, ok := c.decodeIdentID(resList[0]); ok {
														hEv0 = tApps(c.hlEvalIdent, lh, ghC, c.nat(id0), ty0, v0, h0)
													} else {
														v0, hEv0, _ = evalFact(resList[0])
													}
													retVs = []proof.Term{v0, v1}
													hEvTail := tApps(c.evalListCons, lh, ghC, resList[1], mkNil(exprTy()), v1, mkNil(valTy()), hEv1, tApps(c.evalListNil, lh, ghC))
													hEvL = tApps(c.evalListCons, lh, ghC, resList[0], mkList(exprTy(), resList[1]), v0, mkList(valTy(), v1), hEv0, hEvTail)
													return k(proof.Term{})
												})
											}
										}
										// Handle len==2 when resList[0] is literal 0 (Pop empty return [0, false]!)
										if len(resList) == 2 {
											if _, ok := c.decodeIntExpr(resList[0]); ok {
												v0, hEv0, _ := evalFact(resList[0])
												v1, hEv1, _ := evalFact(resList[1])
												retVs = []proof.Term{v0, v1}
												hEvTail := tApps(c.evalListCons, lh, ghC, resList[1], mkNil(exprTy()), v1, mkNil(valTy()), hEv1, tApps(c.evalListNil, lh, ghC))
												hEvL = tApps(c.evalListCons, lh, ghC, resList[0], mkList(exprTy(), resList[1]), v0, mkList(valTy(), v1), hEv0, hEvTail)
												retBody = func(k func(proof.Term) proof.Term) proof.Term { return k(proof.Term{}) }
											}
										}
										hNeNil := tLam("he", tEq(listTy(exprTy()), res, mkNil(exprTy())), func(he proof.Term) proof.Term {
											return c.listExprNeNil(resList[0], func() proof.Term {
												if len(resList) == 1 {
													return mkNil(exprTy())
												}
												return mkList(exprTy(), resList[1:]...)
											}(), he)
										})
										return retBody(func(_ proof.Term) proof.Term {
											// Unpack fs = [CallFrame dstsT slh [] none] ∧ s.fs.facts slh
											return tExE(heapTy(), tLam("slh", heapTy(), func(slh proof.Term) proof.Term {
												fr := tApps(tC("CoreGo.CallFrame.mk"), dstsT, slh, c.emptyDS, c.pNone)
												return tAnd(tEq(listTy(frTy()), fs, mkList(frTy(), fr)), c.symFactsOf(slh, s.fs.facts))
											}), goal, hFS, tLam("slh", heapTy(), func(slh proof.Term) proof.Term {
												fr := tApps(tC("CoreGo.CallFrame.mk"), dstsT, slh, c.emptyDS, c.pNone)
												return tLam("hf", tAnd(tEq(listTy(frTy()), fs, mkList(frTy(), fr)), c.symFactsOf(slh, s.fs.facts)), func(hf proof.Term) proof.Term {
													hfs := tAndL(tEq(listTy(frTy()), fs, mkList(frTy(), fr)), c.symFactsOf(slh, s.fs.facts), hf)
													hSlh := tAndR(tEq(listTy(frTy()), fs, mkList(frTy(), fr)), c.symFactsOf(slh, s.fs.facts), hf)
													lh2 := slh
													for k := len(s.fs.dsts) - 1; k >= 0; k-- {
														lh2 = c.wrH(lh2, c.nat(s.fs.dsts[k]), retVs[k])
													}
													vc2 := L.vcTick(vc, tid)
													he := c.liftSimpleEq(outer, tid, c.callRunS(dstsT, sLeaf), l, gCanon, c2, hStC, c.skipS, c.mkLocF(lh2, vc2, c.emptyFS), gCanon,
														func(c1, h1 proof.Term) proof.Term {
															return tApps(I.invCallRunRet, c.p, tid, lh, vc, fs, ghC, msC, csC, av, ps, na, obs,
																dstsT, res, slh, c.emptyFS, mkList(valTy(), retVs...), c1, hfs, hNeNil, c.mkNoGlobList(res), hEvL, h1)
														})
													// Build d.facts on lh2 by carrying s.fs.facts through each dst write!
													var curH = slh
													curFacts := s.fs.facts
													curP := hSlh
													for k := len(s.fs.dsts) - 1; k >= 0; k-- {
														dst := s.fs.dsts[k]
														nextF := make([]symFact, 0, len(curFacts)+1)
														for _, f := range curFacts {
															if f.id != dst {
																nextF = append(nextF, f)
															}
														}
														var hNew proof.Term
														if len(s.fs.dsts) == 1 && dst == 17 {
															nextF = append(nextF, symFact{id: 17, kind: "exact", val: L.vi4})
															hNew = tApps(c.hlHWEq, curH, c.nat(17), L.vi4)
														} else if len(s.fs.dsts) == 1 && dst == 15 {
															nextF = append(nextF, symFact{id: 15, kind: "cnt"})
															hNew = tExI(bvTy(), tLam("cv", bvTy(), func(cv proof.Term) proof.Term {
																return tAnd(tApp(L.isCnt, cv), tEq(optTy(valTy()), c.lkH(c.wrH(curH, c.nat(15), retVs[0]), c.nat(15)), mkSome(valTy(), c.mkIntV(cv))))
															}), retBV, tAndI(tApp(L.isCnt, retBV), tEq(optTy(valTy()), c.lkH(c.wrH(curH, c.nat(15), retVs[0]), c.nat(15)), mkSome(valTy(), c.mkIntV(retBV))),
																retHP, tApps(c.hlHWEq, curH, c.nat(15), retVs[0])))
														}
														curP = c.carryFacts(curH, c.nat(dst), dst, retVs[k], curFacts, curP, nextF, hNew)
														curH = c.wrH(curH, c.nat(dst), retVs[k])
														curFacts = nextF
													}
													hLH2 := c.projectFacts(lh2, curFacts, curP, d.facts)
													return finishSameG(0, lh2, vc2, c.emptyFS, ps, he, hAcc, tickTS(hTS), hLH2, tRefl(listTy(frTy()), c.emptyFS), tTrueIntro())
												})
											}))
										})

									case "CoreGo.Stmt.if":
										cond, tBr, eBr := c.rw(la[0]), c.rw(la[1]), c.rw(la[2])
										_, ca := tUnfold(cond)
										opHD, _ := tUnfold(ca[0])
										if opHD.Name == "CoreGo.BinOp.le" {
											// Main: `if (0 <= 15)` — always true!
											return unpackBVFact(15, func(bv15, hCnt15, hLk15 proof.Term) proof.Term {
												hEv15 := tApps(c.hlEvalIdent, lh, ghC, c.nat(15), c.intTy, c.mkIntV(bv15), hLk15)
												hEvBin := tApps(c.evalBinLeInt, lh, ghC, c.rw(ca[1]), c.rw(ca[2]), L.bv0, bv15, tRefl(optTy(valTy()), mkSome(valTy(), L.vi0)), hEv15)
												hEvLe := tApps(ev.le0Cnt, bv15, hCnt15)
												hTrue := tAndL(tEq(boolTy(), tApps(tC("CoreGo.bvLe"), mkBool(true), L.bv0, bv15), mkBool(true)),
													tEq(boolTy(), tApps(tC("CoreGo.bvLe"), mkBool(true), bv15, L.bv4), mkBool(true)),
													tApps(L.bvCntLe04, bv15, hCnt15))
												hEvC := tEqTrans(optTy(valTy()), c.evE(lh, ghC, cond), tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.le"), L.vi0, c.mkIntV(bv15)), mkSome(valTy(), c.mkBoolV(true)),
													hEvBin, tEqTrans(optTy(valTy()), tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.le"), L.vi0, c.mkIntV(bv15)),
														mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), tApps(tC("CoreGo.bvLe"), mkBool(true), L.bv0, bv15))), mkSome(valTy(), c.mkBoolV(true)),
														hEvLe, tCong(boolTy(), optTy(valTy()), tLam("b", boolTy(), func(b proof.Term) proof.Term { return mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), b)) }),
															tApps(tC("CoreGo.bvLe"), mkBool(true), L.bv0, bv15), mkBool(true), hTrue)))
												vc2 := L.vcTick(vc, tid)
												he := c.liftSimpleEq(sFr, tid, sLeaf, l, gCanon, c2, hStC, tBr, c.mkLocF(lh, vc2, fs), gCanon,
													func(c1, h1 proof.Term) proof.Term {
														return tApps(I.invIf, c.p, tid, lh, vc, fs, ghC, msC, csC, av, ps, na, obs, cond, tBr, eBr, mkBool(true), c1, c.mkNoGlobExprFixed(cond), hEvC, h1)
													})
												return finishSameG(0, lh, vc2, fs, ps, he, hAcc, tickTS(hTS), hLH, hFS, hCMc)
											})
										}
										// Pop: `if (14 == 0)` / Push: `if (14 == 18)` (where 18 = exact vi4)!
										_, is18, ok18 := c.decodeIdentID(ca[2])
										_ = is18
										isPush := ok18
										cmpBV := L.bv0
										evLem := ev.eq0Cnt
										splitLem := L.bvEq0
										if isPush {
											cmpBV = L.bv4
											evLem = ev.eq4Cnt
											splitLem = L.bvEq4
										}
										return unpackBVFact(14, func(bv14, hCnt14, hLk14 proof.Term) proof.Term {
											hEv14 := tApps(c.hlEvalIdent, lh, ghC, c.nat(14), c.intTy, c.mkIntV(bv14), hLk14)
											_, hEvR, _ := evalFact(c.rw(ca[2]))
											hEvBin := tApps(c.evalBinEqInt, lh, ghC, c.rw(ca[1]), c.rw(ca[2]), bv14, cmpBV, hEv14, hEvR)
											hEvEq := tApps(evLem, bv14, hCnt14)
											beq := tApps(tC("CoreGo.bvEqb"), bv14, cmpBV)
											hEvB := tEqTrans(optTy(valTy()), c.evE(lh, ghC, cond), tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.eq"), c.mkIntV(bv14), c.mkIntV(cmpBV)),
												mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), beq)), hEvBin, hEvEq)
											// Case-split on beq!
											hSp := tApps(splitLem, bv14, hCnt14)
											return tApps(tC("Bool.rec", tL0),
												tLam("b", boolTy(), func(b proof.Term) proof.Term {
													return tArr(tEq(boolTy(), beq, b), goal)
												}),
												// false branch -> outEdges[i][1] (cMode = "pos" or "not4")!
												tLam("hf", tEq(boolTy(), beq, mkBool(false)), func(hf proof.Term) proof.Term {
													hEvF := tEqTrans(optTy(valTy()), c.evE(lh, ghC, cond), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), beq)), mkSome(valTy(), c.mkBoolV(false)),
														hEvB, tCong(boolTy(), optTy(valTy()), tLam("x", boolTy(), func(x proof.Term) proof.Term { return mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), x)) }), beq, mkBool(false), hf))
													vc2 := L.vcTick(vc, tid)
													he := c.liftSimpleEq(sFr, tid, sLeaf, l, gCanon, c2, hStC, eBr, c.mkLocF(lh, vc2, fs), gCanon,
														func(c1, h1 proof.Term) proof.Term {
															return tApps(I.invIf, c.p, tid, lh, vc, fs, ghC, msC, csC, av, ps, na, obs, cond, tBr, eBr, mkBool(false), c1, c.mkNoGlobExprFixed(cond), hEvF, h1)
														})
													pred := L.isCntPos
													if isPush {
														pred = L.isCntNot4
													}
													pB := tArr(tEq(boolTy(), beq, mkBool(false)), tApp(pred, bv14))
													pA := tArr(tEq(boolTy(), beq, mkBool(true)), tEq(bvTy(), bv14, cmpBV))
													hBvP := tApp(tAndR(pA, pB, hSp), hf)
													// Extract gh[4] = vi bv14 from hCMc ("eq4")!
													mkB := func(cx proof.Term) proof.Term {
														return tAnd(tApp(L.isCnt, cx), tAnd(tEq(optTy(valTy()), c.lkH(lh, c.nat(14)), mkSome(valTy(), c.mkIntV(cx))), tEq(optTy(valTy()), c.lkH(ghC, c.nat(4)), mkSome(valTy(), c.mkIntV(cx)))))
													}
													hCMp := tExE(bvTy(), tLam("cx", bvTy(), mkB), mkCModeProp(pcs[outEdges[i][1].to].cMode, lh, ghC), hCMc,
														tLam("cx", bvTy(), func(cx proof.Term) proof.Term {
															return tLam("hb", mkB(cx), func(hb proof.Term) proof.Term {
																q0 := tApp(L.isCnt, cx)
																q1 := tEq(optTy(valTy()), c.lkH(lh, c.nat(14)), mkSome(valTy(), c.mkIntV(cx)))
																q2 := tEq(optTy(valTy()), c.lkH(ghC, c.nat(4)), mkSome(valTy(), c.mkIntV(cx)))
																r := tAndR(q0, tAnd(q1, q2), hb)
																eqV := tApps(L.valIntInjBV, bv14, mkBool(true), cx, mkBool(true), tApps(L.optValSomeInj, c.mkIntV(bv14), c.mkIntV(cx),
																	tEqTrans(optTy(valTy()), mkSome(valTy(), c.mkIntV(bv14)), c.lkH(lh, c.nat(14)), mkSome(valTy(), c.mkIntV(cx)),
																		tEqSymm(optTy(valTy()), c.lkH(lh, c.nat(14)), mkSome(valTy(), c.mkIntV(bv14)), hLk14), tAndL(q1, q2, r))))
																hGH4 := tEqSubst(bvTy(), cx, bv14, func(x proof.Term) proof.Term {
																	return tEq(optTy(valTy()), c.lkH(ghC, c.nat(4)), mkSome(valTy(), c.mkIntV(x)))
																}, tAndR(q1, q2, r), tEqSymm(bvTy(), bv14, cx, eqV))
																return tExI(bvTy(), tLam("cy", bvTy(), func(cy proof.Term) proof.Term {
																	return tAnd(tApp(pred, cy), tEq(optTy(valTy()), c.lkH(ghC, c.nat(4)), mkSome(valTy(), c.mkIntV(cy))))
																}), bv14, tAndI(tApp(pred, bv14), tEq(optTy(valTy()), c.lkH(ghC, c.nat(4)), mkSome(valTy(), c.mkIntV(bv14))), hBvP, hGH4))
															})
														}))
													return finishSameG(1, lh, vc2, fs, ps, he, hAcc, tickTS(hTS), hLH, hFS, hCMp)
												}),
												// true branch -> outEdges[i][0] (cMode = "")!
												tLam("ht", tEq(boolTy(), beq, mkBool(true)), func(ht proof.Term) proof.Term {
													hEvT := tEqTrans(optTy(valTy()), c.evE(lh, ghC, cond), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), beq)), mkSome(valTy(), c.mkBoolV(true)),
														hEvB, tCong(boolTy(), optTy(valTy()), tLam("x", boolTy(), func(x proof.Term) proof.Term { return mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), x)) }), beq, mkBool(true), ht))
													vc2 := L.vcTick(vc, tid)
													he := c.liftSimpleEq(sFr, tid, sLeaf, l, gCanon, c2, hStC, tBr, c.mkLocF(lh, vc2, fs), gCanon,
														func(c1, h1 proof.Term) proof.Term {
															return tApps(I.invIf, c.p, tid, lh, vc, fs, ghC, msC, csC, av, ps, na, obs, cond, tBr, eBr, mkBool(true), c1, c.mkNoGlobExprFixed(cond), hEvT, h1)
														})
													return finishSameG(0, lh, vc2, fs, ps, he, hAcc, tickTS(hTS), hLH, hFS, tTrueIntro())
												}),
												beq, tRefl(boolTy(), beq))
										})

									case "CoreGo.Stmt.assign":
										lhs, rhs := c.rw(la[0]), c.rw(la[1])
										lhd2, la2 := tUnfold(lhs)
										rhd2, ra2 := tUnfold(rhs)
										if lhd2.Name == "CoreGo.Expr.selector" {
											base := c.rw(la2[0])
											field, _ := tDecodeNat(la2[1])
											fieldT := c.nat(field)
											_, hEvB, _ := evalFact(base)
											addr := tApps(tC("Nat.add"), L.nat0, fieldT)
											hData := introData(field)
											hNoRace := mkNoRaceData(addr, c.akW, hData)
											vc2 := L.vcTick(vc, tid)
											ps2 := mkCons(accTy(), mkAcc(tid, addr, c.akW, L.vcGet(vc2, tid)), ps)
											hAcc2 := tAndI(tApps(L.accOK, tS, vc2, mkAcc(tid, addr, c.akW, L.vcGet(vc2, tid))), tApps(L.allAccOK, tS, vc2, ps),
												tApps(c.accOKAddData, tS, vc2, tid, addr, c.akW, hData),
												tApps(L.allAccOKMono, tS, muVC, vc2, ps, tEqSubst(vcTy(), vc, muVC, func(x proof.Term) proof.Term { return L.vcLess(x, vc2) }, tApps(L.vcLessTickR, vc, tid), hVC), hAcc))
											if field == 2 || field == 3 {
												// assign rb.head / rb.tail ((22 + 1) % 24)
												_, ra2b := tUnfold(rhs)
												addE := c.rw(ra2b[1])
												_, addA := tUnfold(addE)
												id22, ty22, _ := c.decodeIdentID(c.rw(addA[1]))
												return unpackBVFact(id22, func(bv22, hIdx22, hLk22 proof.Term) proof.Term {
													hEv22 := tApps(c.hlEvalIdent, lh, ghC, c.nat(id22), ty22, c.mkIntV(bv22), hLk22)
													_, hEv24, _ := evalFact(c.rw(ra2b[2]))
													hEvAdd := tApps(c.evalBinAddInt, lh, ghC, c.rw(addA[1]), c.rw(addA[2]), bv22, L.bv1, hEv22, tRefl(optTy(valTy()), mkSome(valTy(), L.vi1)))
													hAddEq := tApps(ev.add1Idx, bv22, hIdx22)
													addBV := tApps(tC("CoreGo.bvAdd"), bv22, L.bv1)
													hEvAddV := tEqTrans(optTy(valTy()), c.evE(lh, ghC, addE), tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.add"), c.mkIntV(bv22), L.vi1), mkSome(valTy(), c.mkIntV(addBV)), hEvAdd, hAddEq)
													hEvModB := tApps(c.evalBinModInt, lh, ghC, addE, c.rw(ra2b[2]), addBV, L.bv4, hEvAddV, hEv24)
													remBV := tApps(tC("CoreGo.bvRem"), mkBool(true), addBV, L.bv4)
													hEvR := tEqTrans(optTy(valTy()), c.evE(lh, ghC, rhs), tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.mod"), c.mkIntV(addBV), L.vi4), mkSome(valTy(), c.mkIntV(remBV)),
														hEvModB, tApps(ev.mod4Idx, bv22, hIdx22))
													nh, nt := h, t
													hNH, hNT := hIdxH, hIdxT
													if field == 2 {
														nh = remBV
														hNH = tApps(L.bvIdxMod4, bv22, hIdx22)
													} else {
														nt = remBV
														hNT = tApps(L.bvIdxMod4, bv22, hIdx22)
													}
													ghP := tApps(L.mkGH, nh, nt, cnt, b0, b1, b2, b3)
													hEq := c.liftSimpleEq(sFr, tid, sLeaf, l, gCanon, c2, hStC, c.skipS, c.mkLocF(lh, vc2, fs), mkG(ghP, msC, csC, av, ps2, na, obs),
														func(c1, h1 proof.Term) proof.Term {
															return tApps(I.invWriteField, c.p, tid, lh, vc, fs, ghC, msC, csC, av, ps, na, obs,
																base, fieldT, rhs, L.nat0, c.mkIntV(remBV), c1,
																c.mkNoGlobExprFixed(base), c.mkNoGlobExprFixed(rhs), hEvB, hEvR, hNoRace, h1)
														})
													hCMp := rewriteCMGH(lh, ghP, tRefl(optTy(valTy()), mkSome(valTy(), c.mkIntV(cnt))), hCMc)
													return finishHeldGH(0, nh, nt, cnt, b0, b1, b2, b3, lh, vc2, fs, ps2, hEq, hAcc2, hNH, hNT, hCntC, tickTS(hTS), hLH, hFS, hCMp)
												})
											}
											// field == 4: assign rb.count (25 - 1) [Pop] or (25 + 1) [Push]
											id25, ty25, _ := c.decodeIdentID(c.rw(ra2[1]))
											opHD, _ := tUnfold(ra2[0])
											return unpackBVFact(id25, func(bv25, hCntP, hLk25 proof.Term) proof.Term {
												hEv25 := tApps(c.hlEvalIdent, lh, ghC, c.nat(id25), ty25, c.mkIntV(bv25), hLk25)
												var newCnt, hNC, hEvR proof.Term
												if opHD.Name == "CoreGo.BinOp.sub" {
													newCnt = tApps(tC("CoreGo.bvSub"), bv25, L.bv1)
													hNC = tApps(L.bvCntSub1, bv25, hCntP)
													hEvR = tEqTrans(optTy(valTy()), c.evE(lh, ghC, rhs), tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.sub"), c.mkIntV(bv25), L.vi1), mkSome(valTy(), c.mkIntV(newCnt)),
														tApps(c.evalBinSubInt, lh, ghC, c.rw(ra2[1]), c.rw(ra2[2]), bv25, L.bv1, hEv25, tRefl(optTy(valTy()), mkSome(valTy(), L.vi1))),
														tApps(ev.sub1Pos, bv25, hCntP))
												} else {
													newCnt = tApps(tC("CoreGo.bvAdd"), bv25, L.bv1)
													hNC = tApps(L.bvCntAdd1, bv25, hCntP)
													hEvR = tEqTrans(optTy(valTy()), c.evE(lh, ghC, rhs), tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.add"), c.mkIntV(bv25), L.vi1), mkSome(valTy(), c.mkIntV(newCnt)),
														tApps(c.evalBinAddInt, lh, ghC, c.rw(ra2[1]), c.rw(ra2[2]), bv25, L.bv1, hEv25, tRefl(optTy(valTy()), mkSome(valTy(), L.vi1))),
														tApps(ev.add1Not4, bv25, hCntP))
												}
												ghP := tApps(L.mkGH, h, t, newCnt, b0, b1, b2, b3)
												hEq := c.liftSimpleEq(sFr, tid, sLeaf, l, gCanon, c2, hStC, c.skipS, c.mkLocF(lh, vc2, fs), mkG(ghP, msC, csC, av, ps2, na, obs),
													func(c1, h1 proof.Term) proof.Term {
														return tApps(I.invWriteField, c.p, tid, lh, vc, fs, ghC, msC, csC, av, ps, na, obs,
															base, fieldT, rhs, L.nat0, c.mkIntV(newCnt), c1,
															c.mkNoGlobExprFixed(base), c.mkNoGlobExprFixed(rhs), hEvB, hEvR, hNoRace, h1)
													})
												return finishHeldGH(0, h, t, newCnt, b0, b1, b2, b3, lh, vc2, fs, ps2, hEq, hAcc2, hIdxH, hIdxT, hNC, tickTS(hTS), hLH, hFS, tTrueIntro())
											})
										}
										if lhd2.Name == "CoreGo.Expr.index" {
											// assign buf[idxE] rhs (Pop writes 0, Push writes 16)
											base, idxE := c.rw(la2[0]), c.rw(la2[1])
											_, hEvB, _ := evalFact(base)
											idIdx, tyIdx, _ := c.decodeIdentID(idxE)
											return unpackBVFact(idIdx, func(bvI, hIdxI, hLkI proof.Term) proof.Term {
												hEvI := tApps(c.hlEvalIdent, lh, ghC, c.nat(idIdx), tyIdx, c.mkIntV(bvI), hLkI)
												var rhsBody func(k func(val, hEvR proof.Term) proof.Term) proof.Term
												if idR, tyR, ok := c.decodeIdentID(rhs); ok {
													rhsBody = func(k func(val, hEvR proof.Term) proof.Term) proof.Term {
														return unpackFact(idR, func(val, _, hLkR proof.Term) proof.Term {
															return k(val, tApps(c.hlEvalIdent, lh, ghC, c.nat(idR), tyR, val, hLkR))
														})
													}
												} else {
													vR, hEvR, _ := evalFact(rhs)
													rhsBody = func(k func(val, hEvR proof.Term) proof.Term) proof.Term { return k(vR, hEvR) }
												}
												return rhsBody(func(wVal, hEvR proof.Term) proof.Term {
													addr := tApps(tC("Nat.add"), L.nat6, tApp(tC("CoreGo.bvToNat"), bvI))
													hw := tApps(c.ghWriteIdx, h, t, cnt, b0, b1, b2, b3, bvI, wVal, hIdxI)
													hData := tAndL(tApp(L.isDataAddr, addr), tEx(valTy(), tLam("nb0", valTy(), func(nb0 proof.Term) proof.Term {
														return tEx(valTy(), tLam("nb1", valTy(), func(nb1 proof.Term) proof.Term {
															return tEx(valTy(), tLam("nb2", valTy(), func(nb2 proof.Term) proof.Term {
																return tEx(valTy(), tLam("nb3", valTy(), func(nb3 proof.Term) proof.Term {
																	return tEq(heapTy(), c.wrH(ghC, addr, wVal), tApps(L.mkGH, h, t, cnt, nb0, nb1, nb2, nb3))
																}))
															}))
														}))
													})), hw)
													hEx4 := tAndR(tApp(L.isDataAddr, addr), tEx(valTy(), tLam("nb0", valTy(), func(nb0 proof.Term) proof.Term {
														return tEx(valTy(), tLam("nb1", valTy(), func(nb1 proof.Term) proof.Term {
															return tEx(valTy(), tLam("nb2", valTy(), func(nb2 proof.Term) proof.Term {
																return tEx(valTy(), tLam("nb3", valTy(), func(nb3 proof.Term) proof.Term {
																	return tEq(heapTy(), c.wrH(ghC, addr, wVal), tApps(L.mkGH, h, t, cnt, nb0, nb1, nb2, nb3))
																}))
															}))
														}))
													})), hw)
													mkE := func(nb0, nb1, nb2, nb3 proof.Term) proof.Term {
														return tEq(heapTy(), c.wrH(ghC, addr, wVal), tApps(L.mkGH, h, t, cnt, nb0, nb1, nb2, nb3))
													}
													return tExE(valTy(), tLam("nb0", valTy(), func(nb0 proof.Term) proof.Term {
														return tEx(valTy(), tLam("nb1", valTy(), func(nb1 proof.Term) proof.Term {
															return tEx(valTy(), tLam("nb2", valTy(), func(nb2 proof.Term) proof.Term {
																return tEx(valTy(), tLam("nb3", valTy(), func(nb3 proof.Term) proof.Term { return mkE(nb0, nb1, nb2, nb3) }))
															}))
														}))
													}), goal, hEx4, tLam("nb0", valTy(), func(nb0 proof.Term) proof.Term {
														return tLam("e1", tEx(valTy(), tLam("nb1", valTy(), func(nb1 proof.Term) proof.Term {
															return tEx(valTy(), tLam("nb2", valTy(), func(nb2 proof.Term) proof.Term {
																return tEx(valTy(), tLam("nb3", valTy(), func(nb3 proof.Term) proof.Term { return mkE(nb0, nb1, nb2, nb3) }))
															}))
														})), func(e1 proof.Term) proof.Term {
															return tExE(valTy(), tLam("nb1", valTy(), func(nb1 proof.Term) proof.Term {
																return tEx(valTy(), tLam("nb2", valTy(), func(nb2 proof.Term) proof.Term {
																	return tEx(valTy(), tLam("nb3", valTy(), func(nb3 proof.Term) proof.Term { return mkE(nb0, nb1, nb2, nb3) }))
																}))
															}), goal, e1, tLam("nb1", valTy(), func(nb1 proof.Term) proof.Term {
																return tLam("e2", tEx(valTy(), tLam("nb2", valTy(), func(nb2 proof.Term) proof.Term {
																	return tEx(valTy(), tLam("nb3", valTy(), func(nb3 proof.Term) proof.Term { return mkE(nb0, nb1, nb2, nb3) }))
																})), func(e2 proof.Term) proof.Term {
																	return tExE(valTy(), tLam("nb2", valTy(), func(nb2 proof.Term) proof.Term {
																		return tEx(valTy(), tLam("nb3", valTy(), func(nb3 proof.Term) proof.Term { return mkE(nb0, nb1, nb2, nb3) }))
																	}), goal, e2, tLam("nb2", valTy(), func(nb2 proof.Term) proof.Term {
																		return tLam("e3", tEx(valTy(), tLam("nb3", valTy(), func(nb3 proof.Term) proof.Term { return mkE(nb0, nb1, nb2, nb3) })), func(e3 proof.Term) proof.Term {
																			return tExE(valTy(), tLam("nb3", valTy(), func(nb3 proof.Term) proof.Term { return mkE(nb0, nb1, nb2, nb3) }), goal, e3, tLam("nb3", valTy(), func(nb3 proof.Term) proof.Term {
																				return tLam("hghW", mkE(nb0, nb1, nb2, nb3), func(hghW proof.Term) proof.Term {
																					vc2 := L.vcTick(vc, tid)
																					ps2 := mkCons(accTy(), mkAcc(tid, addr, c.akW, L.vcGet(vc2, tid)), ps)
																					hAcc2 := tAndI(tApps(L.accOK, tS, vc2, mkAcc(tid, addr, c.akW, L.vcGet(vc2, tid))), tApps(L.allAccOK, tS, vc2, ps),
																						tApps(c.accOKAddData, tS, vc2, tid, addr, c.akW, hData),
																						tApps(L.allAccOKMono, tS, muVC, vc2, ps, tEqSubst(vcTy(), vc, muVC, func(x proof.Term) proof.Term { return L.vcLess(x, vc2) }, tApps(L.vcLessTickR, vc, tid), hVC), hAcc))
																					ghP := tApps(L.mkGH, h, t, cnt, nb0, nb1, nb2, nb3)
																					hNoRace := mkNoRaceData(addr, c.akW, hData)
																					hEq := c.liftSimpleEq(sFr, tid, sLeaf, l, gCanon, c2, hStC, c.skipS, c.mkLocF(lh, vc2, fs), mkG(c.wrH(ghC, addr, wVal), msC, csC, av, ps2, na, obs),
																						func(c1, h1 proof.Term) proof.Term {
																							return tApps(I.invWriteIndex, c.p, tid, lh, vc, fs, ghC, msC, csC, av, ps, na, obs,
																								base, idxE, rhs, L.nat6, bvI, tApp(tC("CoreGo.bvToNat"), bvI), wVal, c1,
																								c.mkNoGlobExprFixed(base), c.mkNoGlobExprFixed(idxE), c.mkNoGlobExprFixed(rhs),
																								hEvB, hEvI, tRefl(natTy(), tApp(tC("CoreGo.bvToNat"), bvI)), hEvR, hNoRace, h1)
																						})
																					hEq2 := tEqTrans(cfgTy(), c2, mkRunCfg(d.stmt, c.mkLocF(lh, vc2, fs), mkG(c.wrH(ghC, addr, wVal), msC, csC, av, ps2, na, obs)),
																						mkRunCfg(d.stmt, c.mkLocF(lh, vc2, fs), mkG(ghP, msC, csC, av, ps2, na, obs)),
																						hEq, tCong(heapTy(), cfgTy(), tLam("hx", heapTy(), func(hx proof.Term) proof.Term { return mkRunCfg(d.stmt, c.mkLocF(lh, vc2, fs), mkG(hx, msC, csC, av, ps2, na, obs)) }),
																							c.wrH(ghC, addr, wVal), ghP, hghW))
																					hCMp := rewriteCMGH(lh, ghP, tRefl(optTy(valTy()), mkSome(valTy(), c.mkIntV(cnt))), hCMc)
																					return finishHeldGH(0, h, t, cnt, nb0, nb1, nb2, nb3, lh, vc2, fs, ps2, hEq2, hAcc2, hIdxH, hIdxT, hCntC, tickTS(hTS), hLH, hFS, hCMp)
																				})
																			}))
																		})
																	}))
																})
															}))
														})
													}))
												})
											})
										}
										// Local ident LHS
										dstID, _ := tDecodeNat(la2[0])
										dstT, dstTy := c.nat(dstID), c.rw(la2[1])
										switch rhd2.Name {
										case "CoreGo.Expr.selector":
											base := c.rw(ra2[0])
											field, _ := tDecodeNat(ra2[1])
											fieldT := c.nat(field)
											_, hEvB, _ := evalFact(base)
											addr := tApps(tC("Nat.add"), L.nat0, fieldT)
											vc2 := L.vcTick(vc, tid)
											var rVal, hNoRace, hAcc2, hNewFact, hCMp proof.Term
											switch field {
											case 0:
												rVal = c.vMu0
												hNoRace = mkNoRaceImm(addr, introImm(0))
												hAcc2 = tAndI(tApps(L.accOK, tS, vc2, mkAcc(tid, addr, c.akR, L.vcGet(vc2, tid))), tApps(L.allAccOK, tS, vc2, ps), tApps(c.accOKAddImm, tS, vc2, tid, addr, L.vcGet(vc2, tid), introImm(0)), hAcc)
												if s.holds {
													hAcc2 = tAndI(tApps(L.accOK, tS, vc2, mkAcc(tid, addr, c.akR, L.vcGet(vc2, tid))), tApps(L.allAccOK, tS, vc2, ps),
														tApps(c.accOKAddImm, tS, vc2, tid, addr, L.vcGet(vc2, tid), introImm(0)),
														tApps(L.allAccOKMono, tS, muVC, vc2, ps, tEqSubst(vcTy(), vc, muVC, func(x proof.Term) proof.Term { return L.vcLess(x, vc2) }, tApps(L.vcLessTickR, vc, tid), hVC), hAcc))
												} else {
													hAcc2 = tAndI(tApps(L.accOK, tS, muVC, mkAcc(tid, addr, c.akR, L.vcGet(vc2, tid))), tApps(L.allAccOK, tS, muVC, ps),
														tApps(c.accOKAddImm, tS, muVC, tid, addr, L.vcGet(vc2, tid), introImm(0)), hAcc)
												}
												hNewFact = tApps(c.hlHWEq, lh, dstT, rVal)
												hCMp = rewriteCMWr(lh, dstT, rVal, hCMc, dstID)
											case 1:
												rVal = c.vPtr6
												hNoRace = mkNoRaceImm(addr, introImm(1))
												if s.holds {
													hAcc2 = tAndI(tApps(L.accOK, tS, vc2, mkAcc(tid, addr, c.akR, L.vcGet(vc2, tid))), tApps(L.allAccOK, tS, vc2, ps),
														tApps(c.accOKAddImm, tS, vc2, tid, addr, L.vcGet(vc2, tid), introImm(1)),
														tApps(L.allAccOKMono, tS, muVC, vc2, ps, tEqSubst(vcTy(), vc, muVC, func(x proof.Term) proof.Term { return L.vcLess(x, vc2) }, tApps(L.vcLessTickR, vc, tid), hVC), hAcc))
												} else {
													hAcc2 = tAndI(tApps(L.accOK, tS, muVC, mkAcc(tid, addr, c.akR, L.vcGet(vc2, tid))), tApps(L.allAccOK, tS, muVC, ps),
														tApps(c.accOKAddImm, tS, muVC, tid, addr, L.vcGet(vc2, tid), introImm(1)), hAcc)
												}
												hNewFact = tApps(c.hlHWEq, lh, dstT, rVal)
												hCMp = rewriteCMWr(lh, dstT, rVal, hCMc, dstID)
											case 2, 3:
												bvF, hF := h, hIdxH
												if field == 3 {
													bvF, hF = t, hIdxT
												}
												rVal = c.mkIntV(bvF)
												hNoRace = mkNoRaceData(addr, c.akR, introData(field))
												hAcc2 = tAndI(tApps(L.accOK, tS, vc2, mkAcc(tid, addr, c.akR, L.vcGet(vc2, tid))), tApps(L.allAccOK, tS, vc2, ps),
													tApps(c.accOKAddData, tS, vc2, tid, addr, c.akR, introData(field)),
													tApps(L.allAccOKMono, tS, muVC, vc2, ps, tEqSubst(vcTy(), vc, muVC, func(x proof.Term) proof.Term { return L.vcLess(x, vc2) }, tApps(L.vcLessTickR, vc, tid), hVC), hAcc))
												hNewFact = tExI(bvTy(), tLam("iv", bvTy(), func(iv proof.Term) proof.Term {
													return tAnd(tApp(L.isIdx, iv), tEq(optTy(valTy()), c.lkH(c.wrH(lh, dstT, rVal), dstT), mkSome(valTy(), c.mkIntV(iv))))
												}), bvF, tAndI(tApp(L.isIdx, bvF), tEq(optTy(valTy()), c.lkH(c.wrH(lh, dstT, rVal), dstT), mkSome(valTy(), rVal)), hF, tApps(c.hlHWEq, lh, dstT, rVal)))
												hCMp = rewriteCMWr(lh, dstT, rVal, hCMc, dstID)
											case 4:
												rVal = c.mkIntV(cnt)
												hNoRace = mkNoRaceData(addr, c.akR, introData(4))
												hAcc2 = tAndI(tApps(L.accOK, tS, vc2, mkAcc(tid, addr, c.akR, L.vcGet(vc2, tid))), tApps(L.allAccOK, tS, vc2, ps),
													tApps(c.accOKAddData, tS, vc2, tid, addr, c.akR, introData(4)),
													tApps(L.allAccOKMono, tS, muVC, vc2, ps, tEqSubst(vcTy(), vc, muVC, func(x proof.Term) proof.Term { return L.vcLess(x, vc2) }, tApps(L.vcLessTickR, vc, tid), hVC), hAcc))
												if dstID == 14 {
													hNewFact = tExI(bvTy(), tLam("cv", bvTy(), func(cv proof.Term) proof.Term {
														return tAnd(tApp(L.isCnt, cv), tEq(optTy(valTy()), c.lkH(c.wrH(lh, dstT, rVal), dstT), mkSome(valTy(), c.mkIntV(cv))))
													}), cnt, tAndI(tApp(L.isCnt, cnt), tEq(optTy(valTy()), c.lkH(c.wrH(lh, dstT, rVal), dstT), mkSome(valTy(), rVal)), hCntC, tApps(c.hlHWEq, lh, dstT, rVal)))
													hCMp = tExI(bvTy(), tLam("cv", bvTy(), func(cv proof.Term) proof.Term {
														return tAnd(tApp(L.isCnt, cv), tAnd(tEq(optTy(valTy()), c.lkH(c.wrH(lh, dstT, rVal), c.nat(14)), mkSome(valTy(), c.mkIntV(cv))), tEq(optTy(valTy()), c.lkH(ghC, c.nat(4)), mkSome(valTy(), c.mkIntV(cv)))))
													}), cnt, tAndI(tApp(L.isCnt, cnt), tAnd(tEq(optTy(valTy()), c.lkH(c.wrH(lh, dstT, rVal), c.nat(14)), mkSome(valTy(), rVal)), tEq(optTy(valTy()), c.lkH(ghC, c.nat(4)), mkSome(valTy(), rVal))),
														hCntC, tAndI(tEq(optTy(valTy()), c.lkH(c.wrH(lh, dstT, rVal), c.nat(14)), mkSome(valTy(), rVal)), tEq(optTy(valTy()), c.lkH(ghC, c.nat(4)), mkSome(valTy(), rVal)),
															tApps(c.hlHWEq, lh, dstT, rVal), tApps(c.ghRead[4], h, t, cnt, b0, b1, b2, b3))))
												} else if s.cMode == "pos" || s.cMode == "not4" {
													pred := L.isCntPos
													if s.cMode == "not4" {
														pred = L.isCntNot4
													}
													mkB := func(cx proof.Term) proof.Term {
														return tAnd(tApp(pred, cx), tEq(optTy(valTy()), c.lkH(ghC, c.nat(4)), mkSome(valTy(), c.mkIntV(cx))))
													}
													hNewFact = tExE(bvTy(), tLam("cx", bvTy(), mkB),
														tEx(bvTy(), tLam("cv", bvTy(), func(cv proof.Term) proof.Term {
															return tAnd(tApp(pred, cv), tEq(optTy(valTy()), c.lkH(c.wrH(lh, dstT, rVal), dstT), mkSome(valTy(), c.mkIntV(cv))))
														})), hCMc, tLam("cx", bvTy(), func(cx proof.Term) proof.Term {
															return tLam("hb", mkB(cx), func(hb proof.Term) proof.Term {
																hLkG := tApps(c.ghRead[4], h, t, cnt, b0, b1, b2, b3)
																eqC := tApps(L.valIntInjBV, cnt, mkBool(true), cx, mkBool(true), tApps(L.optValSomeInj, c.mkIntV(cnt), c.mkIntV(cx),
																	tEqTrans(optTy(valTy()), mkSome(valTy(), c.mkIntV(cnt)), c.lkH(ghC, c.nat(4)), mkSome(valTy(), c.mkIntV(cx)),
																		tEqSymm(optTy(valTy()), c.lkH(ghC, c.nat(4)), mkSome(valTy(), c.mkIntV(cnt)), hLkG), tAndR(tApp(pred, cx), tEq(optTy(valTy()), c.lkH(ghC, c.nat(4)), mkSome(valTy(), c.mkIntV(cx))), hb))))
																hPr := tEqSubst(bvTy(), cx, cnt, func(x proof.Term) proof.Term { return tApp(pred, x) }, tAndL(tApp(pred, cx), tEq(optTy(valTy()), c.lkH(ghC, c.nat(4)), mkSome(valTy(), c.mkIntV(cx))), hb), tEqSymm(bvTy(), cnt, cx, eqC))
																return tExI(bvTy(), tLam("cv", bvTy(), func(cv proof.Term) proof.Term {
																	return tAnd(tApp(pred, cv), tEq(optTy(valTy()), c.lkH(c.wrH(lh, dstT, rVal), dstT), mkSome(valTy(), c.mkIntV(cv))))
																}), cnt, tAndI(tApp(pred, cnt), tEq(optTy(valTy()), c.lkH(c.wrH(lh, dstT, rVal), dstT), mkSome(valTy(), rVal)), hPr, tApps(c.hlHWEq, lh, dstT, rVal)))
															})
														}))
													hCMp = hCMc
												} else {
													hNewFact = tExI(bvTy(), tLam("cv", bvTy(), func(cv proof.Term) proof.Term {
														return tAnd(tApp(L.isCnt, cv), tEq(optTy(valTy()), c.lkH(c.wrH(lh, dstT, rVal), dstT), mkSome(valTy(), c.mkIntV(cv))))
													}), cnt, tAndI(tApp(L.isCnt, cnt), tEq(optTy(valTy()), c.lkH(c.wrH(lh, dstT, rVal), dstT), mkSome(valTy(), rVal)), hCntC, tApps(c.hlHWEq, lh, dstT, rVal)))
													hCMp = tTrueIntro()
												}
											}
											ps2 := mkCons(accTy(), mkAcc(tid, addr, c.akR, L.vcGet(vc2, tid)), ps)
											lh2 := c.wrH(lh, dstT, rVal)
											he := c.liftSimpleEq(sFr, tid, sLeaf, l, gCanon, c2, hStC, c.skipS, c.mkLocF(lh2, vc2, fs), mkG(ghC, msC, csC, av, ps2, na, obs),
												func(c1, h1 proof.Term) proof.Term {
													return tApps(I.invReadField, c.p, tid, lh, vc, fs, ghC, msC, csC, av, ps, na, obs,
														dstT, dstTy, base, fieldT, L.nat0, rVal, c1,
														c.mkNoGlobExprFixed(base), hEvB, tApps(c.ghRead[field], h, t, cnt, b0, b1, b2, b3), hNoRace, h1)
												})
											hLH2 := c.carryFacts(lh, dstT, dstID, rVal, s.facts, hLH, d.facts, hNewFact)
											return finishSameG(0, lh2, vc2, fs, ps2, he, hAcc2, tickTS(hTS), hLH2, hFS, hCMp)

										case "CoreGo.Expr.index":
											base, idxE := c.rw(ra2[0]), c.rw(ra2[1])
											_, hEvB, _ := evalFact(base)
											idIdx, tyIdx, _ := c.decodeIdentID(idxE)
											return unpackBVFact(idIdx, func(bvI, hIdxI, hLkI proof.Term) proof.Term {
												hEvI := tApps(c.hlEvalIdent, lh, ghC, c.nat(idIdx), tyIdx, c.mkIntV(bvI), hLkI)
												addr := tApps(tC("Nat.add"), L.nat6, tApp(tC("CoreGo.bvToNat"), bvI))
												hr := tApps(c.ghReadIdx, h, t, cnt, b0, b1, b2, b3, bvI, hIdxI)
												pEx := tEx(valTy(), tLam("vx", valTy(), func(vx proof.Term) proof.Term { return tEq(optTy(valTy()), c.lkH(ghC, addr), mkSome(valTy(), vx)) }))
												hData := tAndL(tApp(L.isDataAddr, addr), pEx, hr)
												hExV := tAndR(tApp(L.isDataAddr, addr), pEx, hr)
												return tExE(valTy(), tLam("vx", valTy(), func(vx proof.Term) proof.Term { return tEq(optTy(valTy()), c.lkH(ghC, addr), mkSome(valTy(), vx)) }),
													goal, hExV, tLam("vx", valTy(), func(vx proof.Term) proof.Term {
														return tLam("hlk", tEq(optTy(valTy()), c.lkH(ghC, addr), mkSome(valTy(), vx)), func(hlk proof.Term) proof.Term {
															vc2 := L.vcTick(vc, tid)
															lh2 := c.wrH(lh, dstT, vx)
															ps2 := mkCons(accTy(), mkAcc(tid, addr, c.akR, L.vcGet(vc2, tid)), ps)
															hAcc2 := tAndI(tApps(L.accOK, tS, vc2, mkAcc(tid, addr, c.akR, L.vcGet(vc2, tid))), tApps(L.allAccOK, tS, vc2, ps),
																tApps(c.accOKAddData, tS, vc2, tid, addr, c.akR, hData),
																tApps(L.allAccOKMono, tS, muVC, vc2, ps, tEqSubst(vcTy(), vc, muVC, func(x proof.Term) proof.Term { return L.vcLess(x, vc2) }, tApps(L.vcLessTickR, vc, tid), hVC), hAcc))
															hNoRace := mkNoRaceData(addr, c.akR, hData)
															he := c.liftSimpleEq(sFr, tid, sLeaf, l, gCanon, c2, hStC, c.skipS, c.mkLocF(lh2, vc2, fs), mkG(ghC, msC, csC, av, ps2, na, obs),
																func(c1, h1 proof.Term) proof.Term {
																	return tApps(I.invReadIndex, c.p, tid, lh, vc, fs, ghC, msC, csC, av, ps, na, obs,
																		dstT, dstTy, base, idxE, L.nat6, bvI, tApp(tC("CoreGo.bvToNat"), bvI), vx, c1,
																		c.mkNoGlobExprFixed(base), c.mkNoGlobExprFixed(idxE), hEvB, hEvI,
																		tRefl(natTy(), tApp(tC("CoreGo.bvToNat"), bvI)), hlk, hNoRace, h1)
																})
															hNew := tExI(valTy(), tLam("xv", valTy(), func(xv proof.Term) proof.Term { return tEq(optTy(valTy()), c.lkH(lh2, dstT), mkSome(valTy(), xv)) }), vx, tApps(c.hlHWEq, lh, dstT, vx))
															hLH2 := c.carryFacts(lh, dstT, dstID, vx, s.facts, hLH, d.facts, hNew)
															return finishSameG(0, lh2, vc2, fs, ps2, he, hAcc2, tickTS(hTS), hLH2, hFS, rewriteCMWr(lh, dstT, vx, hCMc, dstID))
														})
													}))
											})

										case "CoreGo.Expr.recv":
											chE := c.rw(ra2[0])
											_, hEvC, _ := evalFact(chE)
											wR, wrapFn := c.liftThroughFramesTid(sFr, tid, sLeaf, l, gCanon,
												func(s, lx, gx proof.Term) proof.Term {
													return tEx(valTy(), tLam("val", valTy(), func(val proof.Term) proof.Term {
														return tEx(vcTy(), tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
															return tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term {
																vc2 := L.vcTick(L.vcJoin(vc, msgVC), tid)
																newCh := tApps(tC("CoreGo.ChanState.mk"), L.nat2, mkBool(false), rest, L.emptyVC)
																return tAnd(tEq(stmtTy(), s, c.skipS),
																	tAnd(tEq(locTy(), lx, c.mkLocF(c.wrH(lh, dstT, val), vc2, fs)),
																		tEq(gTy(), gx, mkG(ghC, msC, tApps(tC("CoreGo.chanWrite"), csC, L.nat10, newCh), av, ps, na, obs))))
															}))
														}))
													}))
												},
												func(c1, h1 proof.Term) proof.Term {
													hr := tApps(I.invRecv, c.p, tid, lh, vc, fs, ghC, msC, csC, av, ps, na, obs, dstT, dstTy, chE, L.nat10, L.nat2, buf, L.emptyVC, c1, hEvC, tApp(c.chLk10, buf), h1)
													mkE := func(val, msgVC, rest proof.Term) proof.Term {
														vc2 := L.vcTick(L.vcJoin(vc, msgVC), tid)
														newCh := tApps(tC("CoreGo.ChanState.mk"), L.nat2, mkBool(false), rest, L.emptyVC)
														return tAnd(
															tEq(listTy(chEntryTy()), buf, mkCons(chEntryTy(), mkPair(valTy(), vcTy(), val, msgVC), rest)),
															tEq(cfgTy(), c1, mkRunCfg(c.skipS, c.mkLocF(c.wrH(lh, dstT, val), vc2, fs), mkG(ghC, msC, tApps(tC("CoreGo.chanWrite"), csC, L.nat10, newCh), av, ps, na, obs))))
													}
													return tExE(valTy(), tLam("val", valTy(), func(val proof.Term) proof.Term {
														return tEx(vcTy(), tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
															return tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term { return mkE(val, msgVC, rest) }))
														}))
													}), c.mkRunExists(c1, func(s, lx, gx proof.Term) proof.Term {
														return tEx(valTy(), tLam("val", valTy(), func(val proof.Term) proof.Term {
															return tEx(vcTy(), tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
																return tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term {
																	vc2 := L.vcTick(L.vcJoin(vc, msgVC), tid)
																	newCh := tApps(tC("CoreGo.ChanState.mk"), L.nat2, mkBool(false), rest, L.emptyVC)
																	return tAnd(tEq(stmtTy(), s, c.skipS),
																		tAnd(tEq(locTy(), lx, c.mkLocF(c.wrH(lh, dstT, val), vc2, fs)),
																			tEq(gTy(), gx, mkG(ghC, msC, tApps(tC("CoreGo.chanWrite"), csC, L.nat10, newCh), av, ps, na, obs))))
																}))
															}))
														}))
													}), hr, tLam("val", valTy(), func(val proof.Term) proof.Term {
														return tLam("e1", tEx(vcTy(), tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
															return tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term { return mkE(val, msgVC, rest) }))
														})), func(e1 proof.Term) proof.Term {
															return tExE(vcTy(), tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
																return tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term { return mkE(val, msgVC, rest) }))
															}), c.mkRunExists(c1, func(s, lx, gx proof.Term) proof.Term {
																return tEx(valTy(), tLam("val", valTy(), func(val proof.Term) proof.Term {
																	return tEx(vcTy(), tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
																		return tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term {
																			vc2 := L.vcTick(L.vcJoin(vc, msgVC), tid)
																			newCh := tApps(tC("CoreGo.ChanState.mk"), L.nat2, mkBool(false), rest, L.emptyVC)
																			return tAnd(tEq(stmtTy(), s, c.skipS),
																				tAnd(tEq(locTy(), lx, c.mkLocF(c.wrH(lh, dstT, val), vc2, fs)),
																					tEq(gTy(), gx, mkG(ghC, msC, tApps(tC("CoreGo.chanWrite"), csC, L.nat10, newCh), av, ps, na, obs))))
																		}))
																	}))
																}))
															}), e1, tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
																return tLam("e2", tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term { return mkE(val, msgVC, rest) })), func(e2 proof.Term) proof.Term {
																	return tExE(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term { return mkE(val, msgVC, rest) }),
																		c.mkRunExists(c1, func(s, lx, gx proof.Term) proof.Term {
																			return tEx(valTy(), tLam("val", valTy(), func(val proof.Term) proof.Term {
																				return tEx(vcTy(), tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
																					return tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term {
																						vc2 := L.vcTick(L.vcJoin(vc, msgVC), tid)
																						newCh := tApps(tC("CoreGo.ChanState.mk"), L.nat2, mkBool(false), rest, L.emptyVC)
																						return tAnd(tEq(stmtTy(), s, c.skipS),
																							tAnd(tEq(locTy(), lx, c.mkLocF(c.wrH(lh, dstT, val), vc2, fs)),
																								tEq(gTy(), gx, mkG(ghC, msC, tApps(tC("CoreGo.chanWrite"), csC, L.nat10, newCh), av, ps, na, obs))))
																					}))
																				}))
																			}))
																		}), e2, tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term {
																			return tLam("hpair", mkE(val, msgVC, rest), func(hpair proof.Term) proof.Term {
																				vc2 := L.vcTick(L.vcJoin(vc, msgVC), tid)
																				newCh := tApps(tC("CoreGo.ChanState.mk"), L.nat2, mkBool(false), rest, L.emptyVC)
																				lh2 := c.wrH(lh, dstT, val)
																				gx := mkG(ghC, msC, tApps(tC("CoreGo.chanWrite"), csC, L.nat10, newCh), av, ps, na, obs)
																				he := tAndR(
																					tEq(listTy(chEntryTy()), buf, mkCons(chEntryTy(), mkPair(valTy(), vcTy(), val, msgVC), rest)),
																					tEq(cfgTy(), c1, mkRunCfg(c.skipS, c.mkLocF(lh2, vc2, fs), gx)),
																					hpair)
																				rP := func(vv, mv, rs proof.Term) proof.Term {
																					vcx := L.vcTick(L.vcJoin(vc, mv), tid)
																					chx := tApps(tC("CoreGo.ChanState.mk"), L.nat2, mkBool(false), rs, L.emptyVC)
																					return tAnd(tEq(stmtTy(), c.skipS, c.skipS), tAnd(tEq(locTy(), c.mkLocF(lh2, vc2, fs), c.mkLocF(c.wrH(lh, dstT, vv), vcx, fs)), tEq(gTy(), gx, mkG(ghC, msC, tApps(tC("CoreGo.chanWrite"), csC, L.nat10, chx), av, ps, na, obs))))
																				}
																				hQ := tExI(valTy(), tLam("vv", valTy(), func(vv proof.Term) proof.Term {
																					return tEx(vcTy(), tLam("mv", vcTy(), func(mv proof.Term) proof.Term {
																						return tEx(listTy(chEntryTy()), tLam("rs", listTy(chEntryTy()), func(rs proof.Term) proof.Term { return rP(vv, mv, rs) }))
																					}))
																				}), val, tExI(vcTy(), tLam("mv", vcTy(), func(mv proof.Term) proof.Term {
																					return tEx(listTy(chEntryTy()), tLam("rs", listTy(chEntryTy()), func(rs proof.Term) proof.Term { return rP(val, mv, rs) }))
																				}), msgVC, tExI(listTy(chEntryTy()), tLam("rs", listTy(chEntryTy()), func(rs proof.Term) proof.Term { return rP(val, msgVC, rs) }), rest,
																					tAndI(tEq(stmtTy(), c.skipS, c.skipS), tAnd(tEq(locTy(), c.mkLocF(lh2, vc2, fs), c.mkLocF(lh2, vc2, fs)), tEq(gTy(), gx, gx)),
																						tRefl(stmtTy(), c.skipS), tAndI(tEq(locTy(), c.mkLocF(lh2, vc2, fs), c.mkLocF(lh2, vc2, fs)), tEq(gTy(), gx, gx), tRefl(locTy(), c.mkLocF(lh2, vc2, fs)), tRefl(gTy(), gx))))))
																				return c.mkRunExistsI(c.skipS, c.mkLocF(lh2, vc2, fs), gx, he, hQ, func(s, lx, gx proof.Term) proof.Term {
																					return tEx(valTy(), tLam("val", valTy(), func(val proof.Term) proof.Term {
																						return tEx(vcTy(), tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
																							return tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term {
																								vc2 := L.vcTick(L.vcJoin(vc, msgVC), tid)
																								newCh := tApps(tC("CoreGo.ChanState.mk"), L.nat2, mkBool(false), rest, L.emptyVC)
																								return tAnd(tEq(stmtTy(), s, c.skipS), tAnd(tEq(locTy(), lx, c.mkLocF(c.wrH(lh, dstT, val), vc2, fs)), tEq(gTy(), gx, mkG(ghC, msC, tApps(tC("CoreGo.chanWrite"), csC, L.nat10, newCh), av, ps, na, obs))))
																							}))
																						}))
																					}))
																				}, c1)
																			})
																		}))
																})
															}))
														})
													}))
												})
											hex := wrapFn(c2, hStC)
											return c.unpackWrappedRun(sFr, c2, goal, func(s, lx, gx proof.Term) proof.Term {
												return tEx(valTy(), tLam("val", valTy(), func(val proof.Term) proof.Term {
													return tEx(vcTy(), tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
														return tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term {
															vc2 := L.vcTick(L.vcJoin(vc, msgVC), tid)
															newCh := tApps(tC("CoreGo.ChanState.mk"), L.nat2, mkBool(false), rest, L.emptyVC)
															return tAnd(tEq(stmtTy(), s, c.skipS), tAnd(tEq(locTy(), lx, c.mkLocF(c.wrH(lh, dstT, val), vc2, fs)), tEq(gTy(), gx, mkG(ghC, msC, tApps(tC("CoreGo.chanWrite"), csC, L.nat10, newCh), av, ps, na, obs))))
														}))
													}))
												}))
											}, wR, hex, func(sNew, lNew, gNew, heqCfg, hLeaf proof.Term) proof.Term {
												_ = sNew; _ = lNew; _ = gNew
												mkP := func(val, msgVC, rest proof.Term) proof.Term {
													vc2 := L.vcTick(L.vcJoin(vc, msgVC), tid)
													newCh := tApps(tC("CoreGo.ChanState.mk"), L.nat2, mkBool(false), rest, L.emptyVC)
													return tAnd(tEq(stmtTy(), sNew, c.skipS), tAnd(tEq(locTy(), lNew, c.mkLocF(c.wrH(lh, dstT, val), vc2, fs)), tEq(gTy(), gNew, mkG(ghC, msC, tApps(tC("CoreGo.chanWrite"), csC, L.nat10, newCh), av, ps, na, obs))))
												}
												return tExE(valTy(), tLam("val", valTy(), func(val proof.Term) proof.Term {
													return tEx(vcTy(), tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
														return tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term { return mkP(val, msgVC, rest) }))
													}))
												}), goal, hLeaf, tLam("val", valTy(), func(val proof.Term) proof.Term {
													return tLam("e1", tEx(vcTy(), tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
														return tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term { return mkP(val, msgVC, rest) }))
													})), func(e1 proof.Term) proof.Term {
														return tExE(vcTy(), tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
															return tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term { return mkP(val, msgVC, rest) }))
														}), goal, e1, tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
															return tLam("e2", tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term { return mkP(val, msgVC, rest) })), func(e2 proof.Term) proof.Term {
																return tExE(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term { return mkP(val, msgVC, rest) }), goal, e2, tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term {
																	return tLam("hp", mkP(val, msgVC, rest), func(hp proof.Term) proof.Term {
																		vc2 := L.vcTick(L.vcJoin(vc, msgVC), tid)
																		lh2 := c.wrH(lh, dstT, val)
																		csP := tApp(G.chEntry, rest)
																		gP := mkG(ghC, msC, csP, av, ps, na, obs)
																		newCh := tApps(tC("CoreGo.ChanState.mk"), L.nat2, mkBool(false), rest, L.emptyVC)
																		r1 := tAndR(tEq(stmtTy(), sNew, c.skipS), tAnd(tEq(locTy(), lNew, c.mkLocF(lh2, vc2, fs)), tEq(gTy(), gNew, mkG(ghC, msC, tApps(tC("CoreGo.chanWrite"), csC, L.nat10, newCh), av, ps, na, obs))), hp)
																		hSE := tAndL(tEq(stmtTy(), sNew, c.skipS), tAnd(tEq(locTy(), lNew, c.mkLocF(lh2, vc2, fs)), tEq(gTy(), gNew, mkG(ghC, msC, tApps(tC("CoreGo.chanWrite"), csC, L.nat10, newCh), av, ps, na, obs))), hp)
																		hLE := tAndL(tEq(locTy(), lNew, c.mkLocF(lh2, vc2, fs)), tEq(gTy(), gNew, mkG(ghC, msC, tApps(tC("CoreGo.chanWrite"), csC, L.nat10, newCh), av, ps, na, obs)), r1)
																		hGE := tAndR(tEq(locTy(), lNew, c.mkLocF(lh2, vc2, fs)), tEq(gTy(), gNew, mkG(ghC, msC, tApps(tC("CoreGo.chanWrite"), csC, L.nat10, newCh), av, ps, na, obs)), r1)
																		hGEc := tEqTrans(gTy(), gNew, mkG(ghC, msC, tApps(tC("CoreGo.chanWrite"), csC, L.nat10, newCh), av, ps, na, obs), gP, hGE,
																			tCong(chMapTy(), gTy(), tLam("cx", chMapTy(), func(cx proof.Term) proof.Term { return mkG(ghC, msC, cx, av, ps, na, obs) }), tApps(tC("CoreGo.chanWrite"), csC, L.nat10, newCh), csP, tApps(c.chWr10, buf, rest)))
																		hFull := tEqTrans(cfgTy(), c2, mkRunCfg(c.wrapFrames(sFr, sNew), lNew, gNew), mkRunCfg(d.stmt, c.mkLocF(lh2, vc2, fs), gP),
																			heqCfg, tEqTrans(cfgTy(), mkRunCfg(c.wrapFrames(sFr, sNew), lNew, gNew), mkRunCfg(d.stmt, lNew, gNew), mkRunCfg(d.stmt, c.mkLocF(lh2, vc2, fs), gP),
																				tCong(stmtTy(), cfgTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term { return mkRunCfg(c.wrapFrames(sFr, sx), lNew, gNew) }), sNew, c.skipS, hSE),
																				tEqTrans(cfgTy(), mkRunCfg(d.stmt, lNew, gNew), mkRunCfg(d.stmt, c.mkLocF(lh2, vc2, fs), gNew), mkRunCfg(d.stmt, c.mkLocF(lh2, vc2, fs), gP),
																					tCong(locTy(), cfgTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return mkRunCfg(d.stmt, lx, gNew) }), lNew, c.mkLocF(lh2, vc2, fs), hLE),
																					tCong(gTy(), cfgTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return mkRunCfg(d.stmt, c.mkLocF(lh2, vc2, fs), gx) }), gNew, gP, hGEc))))
																		hTSp := tApps(L.natLeTrans, tS, L.vcGet(vc, L.nat0), L.vcGet(vc2, L.nat0), hTS,
																			tApps(L.natLeTrans, L.vcGet(vc, L.nat0), L.vcGet(L.vcJoin(vc, msgVC), L.nat0), L.vcGet(vc2, L.nat0),
																				tApps(L.vcGetJoinL, vc, msgVC, L.nat0), tApps(L.vcGetTickGe, L.vcJoin(vc, msgVC), tid, L.nat0)))
																		hGOKp := c.packGOK(tS, muVC, owner, h, t, cnt, b0, b1, b2, b3, rest, av, ps, na, obs, hIdxH, hIdxT, hCntC, hAcc)
																		hNew := tExI(valTy(), tLam("xv", valTy(), func(xv proof.Term) proof.Term { return tEq(optTy(valTy()), c.lkH(lh2, dstT), mkSome(valTy(), xv)) }), val, tApps(c.hlHWEq, lh, dstT, val))
																		hLH2 := c.carryFacts(lh, dstT, dstID, val, s.facts, hLH, d.facts, hNew)
																		return finish(0, d.stmt, lh2, vc2, fs, ghC, msC, csP, ps, muVC, owner, hFull, hGOKp, hTSp, hOwn, proof.Term{}, hLH2, hFS, tTrueIntro(), frameCase1(owner, muVC, ghC, tid))
																	})
																}))
															})
														}))
													})
											}))
											})

										case "CoreGo.Expr.binary":
											// Main: `18 = 15 <= 17` -> exact bool true!
											return unpackBVFact(15, func(bv15, hCnt15, hLk15 proof.Term) proof.Term {
												hEv15 := tApps(c.hlEvalIdent, lh, ghC, c.nat(15), c.intTy, c.mkIntV(bv15), hLk15)
												_, hEv17, _ := evalFact(c.rw(ra2[2]))
												hEvBin := tApps(c.evalBinLeInt, lh, ghC, c.rw(ra2[1]), c.rw(ra2[2]), bv15, L.bv4, hEv15, hEv17)
												hEvLe := tApps(ev.le4Cnt, bv15, hCnt15)
												hTrue := tAndR(tEq(boolTy(), tApps(tC("CoreGo.bvLe"), mkBool(true), L.bv0, bv15), mkBool(true)),
													tEq(boolTy(), tApps(tC("CoreGo.bvLe"), mkBool(true), bv15, L.bv4), mkBool(true)),
													tApps(L.bvCntLe04, bv15, hCnt15))
												hEvR := tEqTrans(optTy(valTy()), c.evE(lh, ghC, rhs), tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.le"), c.mkIntV(bv15), L.vi4), mkSome(valTy(), c.mkBoolV(true)),
													hEvBin, tEqTrans(optTy(valTy()), tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.le"), c.mkIntV(bv15), L.vi4),
														mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), tApps(tC("CoreGo.bvLe"), mkBool(true), bv15, L.bv4))), mkSome(valTy(), c.mkBoolV(true)),
														hEvLe, tCong(boolTy(), optTy(valTy()), tLam("b", boolTy(), func(b proof.Term) proof.Term { return mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), b)) }),
															tApps(tC("CoreGo.bvLe"), mkBool(true), bv15, L.bv4), mkBool(true), hTrue)))
												vc2 := L.vcTick(vc, tid)
												lh2 := c.wrH(lh, dstT, c.mkBoolV(true))
												he := c.liftSimpleEq(sFr, tid, sLeaf, l, gCanon, c2, hStC, c.skipS, c.mkLocF(lh2, vc2, fs), gCanon,
													func(c1, h1 proof.Term) proof.Term {
														return tApps(I.invAssignLocal, c.p, tid, lh, vc, fs, ghC, msC, csC, av, ps, na, obs, dstT, dstTy, rhs, c.mkBoolV(true), c1, c.mkNoGlobExprFixed(rhs), hEvR, h1)
													})
												hLH2 := c.carryFacts(lh, dstT, dstID, c.mkBoolV(true), s.facts, hLH, d.facts, tApps(c.hlHWEq, lh, dstT, c.mkBoolV(true)))
												return finishSameG(0, lh2, vc2, fs, ps, he, hAcc, tickTS(hTS), hLH2, hFS, tTrueIntro())
											})

										default:
											panic(fmt.Sprintf("PC %d: unexpected assign rhs %s", i, rhd2.Name))
										}

									default:
										panic(fmt.Sprintf("PC %d: unexpected leaf %s", i, lhd.Name))
									}
								})
						})
				})
					}), v("g"))
			}))
	}

	// ---- 3. RB.ThOK_step (balanced Or.rec over stepLemmas) ----
	thOKStep := e.def("RB.ThOK_step",
		tPis([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"th", thTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			gh := tApp(tC("CoreGo.GlobalState.heap"), v("g"))
			return tArrs(
				tApps(G.gOK, v("tS"), v("muVC"), v("owner"), v("g")),
				tApps(thOK, v("tS"), v("muVC"), v("owner"), gh, v("th")),
				mkStep(c.p, c.thTid(v("th")), mkRunCfg(c.thStmt(v("th")), c.thLoc(v("th")), v("g")), v("c2")),
				stepGoal(v("tS"), v("muVC"), v("owner"), v("th"), v("g"), v("c2")))
		}),
		tLams([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"th", thTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			tS, muVC, owner, th, g, c2 := v("tS"), v("muVC"), v("owner"), v("th"), v("g"), v("c2")
			gh := tApp(tC("CoreGo.GlobalState.heap"), g)
			goal := stepGoal(tS, muVC, owner, th, g, c2)
			return tLamPrems([]proof.Term{
				tApps(G.gOK, tS, muVC, owner, g),
				tApps(thOK, tS, muVC, owner, gh, th),
				mkStep(c.p, c.thTid(th), mkRunCfg(c.thStmt(th), c.thLoc(th), g), c2),
			}, func(hp []proof.Term) proof.Term {
				return thOKElim(tS, muVC, owner, gh, th, goal, hp[1], func(i int, hPC proof.Term) proof.Term {
					return tApps(stepLemmas[i], tS, muVC, owner, th, g, c2, hp[0], hPC, hp[2])
				})
			})
		}))

	// ---- 4. RB.ThOK_frame : FrameOK o1 o2 m1 m2 gh1 gh2 tid → u.tid ≠ tid → ThOK tS m1 o1 gh1 u → ThOK tS m2 o2 gh2 u ----
	lhPTy := tArr(heapTy(), tProp)
	fsPTy := tArr(listTy(frTy()), tProp)
	freeReown := e.def("RB.FreeTh_reown",
		tPis([]tBnd{{"tS", natTy()}, {"o1", optTy(natTy())}, {"o2", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tNot(tEq(optTy(natTy()), v("o2"), mkSome(natTy(), c.thTid(v("th"))))),
				tApps(W.freeTh, v("tS"), v("o1"), v("st"), v("lhP"), v("fsP"), v("th")),
				tApps(W.freeTh, v("tS"), v("o2"), v("st"), v("lhP"), v("fsP"), v("th")))
		}),
		tLams([]tBnd{{"tS", natTy()}, {"o1", optTy(natTy())}, {"o2", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tNot(tEq(optTy(natTy()), v("o2"), mkSome(natTy(), c.thTid(v("th"))))),
				tApps(W.freeTh, v("tS"), v("o1"), v("st"), v("lhP"), v("fsP"), v("th")),
			}, func(hp []proof.Term) proof.Term {
				goal := tApps(W.freeTh, v("tS"), v("o2"), v("st"), v("lhP"), v("fsP"), v("th"))
				return c.unpackFreeTh(v("tS"), v("o1"), v("st"), v("lhP"), v("fsP"), v("th"), goal, hp[1],
					func(utid, lh, vc, fx, hTh, hTS, _, hLH, hFS proof.Term) proof.Term {
						hNo2 := tEqSubst(natTy(), c.thTid(v("th")), utid,
							func(tx proof.Term) proof.Term { return tNot(tEq(optTy(natTy()), v("o2"), mkSome(natTy(), tx))) },
							hp[0], c.thTidEq(v("th"), mkTh(utid, v("st"), c.mkLocF(lh, vc, fx)), hTh))
						return c.packFreeTh(W, v("tS"), v("o2"), v("st"), v("lhP"), v("fsP"), v("th"), utid, lh, vc, fx, hTh, hTS, hNo2, hLH, hFS)
					})
			})
		}))
	heldAbsurd := e.def("RB.HeldTh_absurd",
		tPis([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"o1", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tNot(tEq(optTy(natTy()), v("o1"), mkSome(natTy(), c.thTid(v("th"))))),
				tApps(W.heldTh, v("tS"), v("muVC"), v("o1"), v("st"), v("lhP"), v("fsP"), v("th")),
				tFalse())
		}),
		tLams([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"o1", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tNot(tEq(optTy(natTy()), v("o1"), mkSome(natTy(), c.thTid(v("th"))))),
				tApps(W.heldTh, v("tS"), v("muVC"), v("o1"), v("st"), v("lhP"), v("fsP"), v("th")),
			}, func(hp []proof.Term) proof.Term {
				return c.unpackHeldTh(v("tS"), v("muVC"), v("o1"), v("st"), v("lhP"), v("fsP"), v("th"), tFalse(), hp[1],
					func(utid, lh, vc, fx, hTh, _, hOwn, _, _, _ proof.Term) proof.Term {
						hNo1 := tEqSubst(natTy(), c.thTid(v("th")), utid,
							func(tx proof.Term) proof.Term { return tNot(tEq(optTy(natTy()), v("o1"), mkSome(natTy(), tx))) },
							hp[0], c.thTidEq(v("th"), mkTh(utid, v("st"), c.mkLocF(lh, vc, fx)), hTh))
						return tApp(hNo1, hOwn)
					})
			})
		}))
	cmPTy := tArrs(heapTy(), heapTy(), tProp)
	heldCMAbsurd := e.def("RB.HeldCM_absurd",
		tPis([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"o1", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"cmP", cmPTy}, {"gh", heapTy()}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tNot(tEq(optTy(natTy()), v("o1"), mkSome(natTy(), c.thTid(v("th"))))),
				tApps(W.heldCM, v("tS"), v("muVC"), v("o1"), v("st"), v("lhP"), v("fsP"), v("cmP"), v("gh"), v("th")),
				tFalse())
		}),
		tLams([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"o1", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"cmP", cmPTy}, {"gh", heapTy()}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tNot(tEq(optTy(natTy()), v("o1"), mkSome(natTy(), c.thTid(v("th"))))),
				tApps(W.heldCM, v("tS"), v("muVC"), v("o1"), v("st"), v("lhP"), v("fsP"), v("cmP"), v("gh"), v("th")),
			}, func(hp []proof.Term) proof.Term {
				return c.unpackHeldCM(v("tS"), v("muVC"), v("o1"), v("st"), v("lhP"), v("fsP"), v("cmP"), v("gh"), v("th"), tFalse(), hp[1],
					func(utid, lh, vc, fx, hTh, _, hOwn, _, _, _, _ proof.Term) proof.Term {
						hNo1 := tEqSubst(natTy(), c.thTid(v("th")), utid,
							func(tx proof.Term) proof.Term { return tNot(tEq(optTy(natTy()), v("o1"), mkSome(natTy(), tx))) },
							hp[0], c.thTidEq(v("th"), mkTh(utid, v("st"), c.mkLocF(lh, vc, fx)), hTh))
						return tApp(hNo1, hOwn)
					})
			})
		}))
	oNeSomeNone := func(ox, utid, hEqNone proof.Term) proof.Term {
		return tLam("he", tEq(optTy(natTy()), ox, mkSome(natTy(), utid)), func(he proof.Term) proof.Term {
			hBad := tEqTrans(optTy(natTy()), mkNone(natTy()), ox, mkSome(natTy(), utid), tEqSymm(optTy(natTy()), ox, mkNone(natTy()), hEqNone), he)
			isN := tLam("oz", optTy(natTy()), func(oz proof.Term) proof.Term {
				return tApps(tC("Option.rec", tL1), natTy(), tLam("_", optTy(natTy()), func(proof.Term) proof.Term { return tProp }), tTrue(), tLam("_", natTy(), func(proof.Term) proof.Term { return tFalse() }), oz)
			})
			return tEqSubst(optTy(natTy()), mkNone(natTy()), mkSome(natTy(), utid), func(oz proof.Term) proof.Term { return tApp(isN, oz) }, tTrueIntro(), hBad)
		})
	}
	oNeSomeTid := func(ox, tid, utid, hEqSome, hNe proof.Term) proof.Term {
		return tLam("he", tEq(optTy(natTy()), ox, mkSome(natTy(), utid)), func(he proof.Term) proof.Term {
			hSomeEq := tEqTrans(optTy(natTy()), mkSome(natTy(), tid), ox, mkSome(natTy(), utid), tEqSymm(optTy(natTy()), ox, mkSome(natTy(), tid), hEqSome), he)
			eqT := tCong(optTy(natTy()), natTy(), tLam("oz", optTy(natTy()), func(oz proof.Term) proof.Term {
				return tApps(tC("Option.rec", tL1), natTy(), tLam("_", optTy(natTy()), func(proof.Term) proof.Term { return natTy() }), L.nat0, tLam("x", natTy(), func(x proof.Term) proof.Term { return x }), oz)
			}), mkSome(natTy(), tid), mkSome(natTy(), utid), hSomeEq)
			return tApp(hNe, tEqSymm(natTy(), tid, utid, eqT))
		})
	}
	thOKFrame := e.def("RB.ThOK_frame",
		tPis([]tBnd{{"tS", natTy()}, {"m1", vcTy()}, {"m2", vcTy()}, {"o1", optTy(natTy())}, {"o2", optTy(natTy())},
			{"gh1", heapTy()}, {"gh2", heapTy()}, {"tid", natTy()}, {"u", thTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tApps(c.frameProp, v("o1"), v("o2"), v("m1"), v("m2"), v("gh1"), v("gh2"), v("tid")),
				tNot(tEq(natTy(), c.thTid(v("u")), v("tid"))),
				tApps(thOK, v("tS"), v("m1"), v("o1"), v("gh1"), v("u")),
				tApps(thOK, v("tS"), v("m2"), v("o2"), v("gh2"), v("u")))
		}),
		tLams([]tBnd{{"tS", natTy()}, {"m1", vcTy()}, {"m2", vcTy()}, {"o1", optTy(natTy())}, {"o2", optTy(natTy())},
			{"gh1", heapTy()}, {"gh2", heapTy()}, {"tid", natTy()}, {"u", thTy()}}, func(v func(string) proof.Term) proof.Term {
			tS, m1, m2, o1, o2, gh1, gh2, tid, u := v("tS"), v("m1"), v("m2"), v("o1"), v("o2"), v("gh1"), v("gh2"), v("tid"), v("u")
			goal := tApps(thOK, tS, m2, o2, gh2, u)
			c1 := tAnd(tEq(optTy(natTy()), o1, o2), tAnd(tEq(vcTy(), m1, m2), tEq(heapTy(), gh1, gh2)))
			c2 := tAnd(tEq(optTy(natTy()), o1, mkNone(natTy())), tAnd(tEq(optTy(natTy()), o2, mkSome(natTy(), tid)), tAnd(L.vcLess(m1, m2), tEq(heapTy(), gh1, gh2))))
			c3 := tAnd(tEq(optTy(natTy()), o1, mkSome(natTy(), tid)), tAnd(tEq(optTy(natTy()), o2, mkNone(natTy())), tAnd(L.vcLess(m1, m2), tEq(heapTy(), gh1, gh2))))
			c4 := tAnd(tEq(optTy(natTy()), o1, mkSome(natTy(), tid)), tAnd(tEq(optTy(natTy()), o2, mkSome(natTy(), tid)), L.vcLess(m1, m2)))
			// Prove helper lemma once: o1 ≠ some u.tid -> o2 ≠ some u.tid -> ThOK ... -> ThOK ...
			thOKReown := e.def("RB.ThOK_reown",
				tPis([]tBnd{{"tS", natTy()}, {"m1", vcTy()}, {"m2", vcTy()}, {"o1", optTy(natTy())}, {"o2", optTy(natTy())},
					{"gh1", heapTy()}, {"gh2", heapTy()}, {"u", thTy()}}, func(z func(string) proof.Term) proof.Term {
					return tArrs(
						tNot(tEq(optTy(natTy()), z("o1"), mkSome(natTy(), c.thTid(z("u"))))),
						tNot(tEq(optTy(natTy()), z("o2"), mkSome(natTy(), c.thTid(z("u"))))),
						tApps(thOK, z("tS"), z("m1"), z("o1"), z("gh1"), z("u")),
						tApps(thOK, z("tS"), z("m2"), z("o2"), z("gh2"), z("u")))
				}),
				tLams([]tBnd{{"tS", natTy()}, {"m1", vcTy()}, {"m2", vcTy()}, {"o1", optTy(natTy())}, {"o2", optTy(natTy())},
					{"gh1", heapTy()}, {"gh2", heapTy()}, {"u", thTy()}}, func(z func(string) proof.Term) proof.Term {
					ztS, zm1, zm2, zo1, zo2, zgh1, zgh2, zu := z("tS"), z("m1"), z("m2"), z("o1"), z("o2"), z("gh1"), z("gh2"), z("u")
					zg := tApps(thOK, ztS, zm2, zo2, zgh2, zu)
					return tLamPrems([]proof.Term{
						tNot(tEq(optTy(natTy()), zo1, mkSome(natTy(), c.thTid(zu)))),
						tNot(tEq(optTy(natTy()), zo2, mkSome(natTy(), c.thTid(zu)))),
						tApps(thOK, ztS, zm1, zo1, zgh1, zu),
					}, func(zp []proof.Term) proof.Term {
						return thOKElim(ztS, zm1, zo1, zgh1, zu, zg, zp[2], func(pi int, hPC proof.Term) proof.Term {
							s := pcs[pi]
							lhP := c.symFactsProp(s.facts)
							fsP := mkFsSpecProp(s.fs)
							if !s.holds {
								return thOKIntro(ztS, zm2, zo2, zgh2, zu, pi,
									tApps(freeReown, ztS, zo1, zo2, s.stmt, lhP, fsP, zu, zp[1], hPC))
							}
							if s.cMode == "" {
								return tFalseRec(zg, tApps(heldAbsurd, ztS, zm1, zo1, s.stmt, lhP, fsP, zu, zp[0], hPC))
							}
							return tFalseRec(zg, tApps(heldCMAbsurd, ztS, zm1, zo1, s.stmt, lhP, fsP, tC("RB.CM_"+s.cMode), zgh1, zu, zp[0], hPC))
						})
					})
				}))
			return tLamPrems([]proof.Term{
				tApps(c.frameProp, o1, o2, m1, m2, gh1, gh2, tid),
				tNot(tEq(natTy(), c.thTid(u), tid)),
				tApps(thOK, tS, m1, o1, gh1, u),
			}, func(hp []proof.Term) proof.Term {
				return c.orElim([]proof.Term{c1, c2, c3, c4}, goal, hp[0], func(fc int, hfc proof.Term) proof.Term {
					if fc == 0 {
						ho := tAndL(tEq(optTy(natTy()), o1, o2), tAnd(tEq(vcTy(), m1, m2), tEq(heapTy(), gh1, gh2)), hfc)
						r := tAndR(tEq(optTy(natTy()), o1, o2), tAnd(tEq(vcTy(), m1, m2), tEq(heapTy(), gh1, gh2)), hfc)
						hm := tAndL(tEq(vcTy(), m1, m2), tEq(heapTy(), gh1, gh2), r)
						hg := tAndR(tEq(vcTy(), m1, m2), tEq(heapTy(), gh1, gh2), r)
						s1 := tEqSubst(optTy(natTy()), o1, o2, func(ox proof.Term) proof.Term { return tApps(thOK, tS, m1, ox, gh1, u) }, hp[2], ho)
						s2 := tEqSubst(vcTy(), m1, m2, func(mx proof.Term) proof.Term { return tApps(thOK, tS, mx, o2, gh1, u) }, s1, hm)
						return tEqSubst(heapTy(), gh1, gh2, func(gx proof.Term) proof.Term { return tApps(thOK, tS, m2, o2, gx, u) }, s2, hg)
					}
					var hNo1, hNo2 proof.Term
					switch fc {
					case 1:
						ho1 := tAndL(tEq(optTy(natTy()), o1, mkNone(natTy())), tAnd(tEq(optTy(natTy()), o2, mkSome(natTy(), tid)), tAnd(L.vcLess(m1, m2), tEq(heapTy(), gh1, gh2))), hfc)
						r := tAndR(tEq(optTy(natTy()), o1, mkNone(natTy())), tAnd(tEq(optTy(natTy()), o2, mkSome(natTy(), tid)), tAnd(L.vcLess(m1, m2), tEq(heapTy(), gh1, gh2))), hfc)
						ho2 := tAndL(tEq(optTy(natTy()), o2, mkSome(natTy(), tid)), tAnd(L.vcLess(m1, m2), tEq(heapTy(), gh1, gh2)), r)
						hNo1 = oNeSomeNone(o1, c.thTid(u), ho1)
						hNo2 = oNeSomeTid(o2, tid, c.thTid(u), ho2, hp[1])
					case 2:
						ho1 := tAndL(tEq(optTy(natTy()), o1, mkSome(natTy(), tid)), tAnd(tEq(optTy(natTy()), o2, mkNone(natTy())), tAnd(L.vcLess(m1, m2), tEq(heapTy(), gh1, gh2))), hfc)
						r := tAndR(tEq(optTy(natTy()), o1, mkSome(natTy(), tid)), tAnd(tEq(optTy(natTy()), o2, mkNone(natTy())), tAnd(L.vcLess(m1, m2), tEq(heapTy(), gh1, gh2))), hfc)
						ho2 := tAndL(tEq(optTy(natTy()), o2, mkNone(natTy())), tAnd(L.vcLess(m1, m2), tEq(heapTy(), gh1, gh2)), r)
						hNo1 = oNeSomeTid(o1, tid, c.thTid(u), ho1, hp[1])
						hNo2 = oNeSomeNone(o2, c.thTid(u), ho2)
					case 3:
						ho1 := tAndL(tEq(optTy(natTy()), o1, mkSome(natTy(), tid)), tAnd(tEq(optTy(natTy()), o2, mkSome(natTy(), tid)), L.vcLess(m1, m2)), hfc)
						r := tAndR(tEq(optTy(natTy()), o1, mkSome(natTy(), tid)), tAnd(tEq(optTy(natTy()), o2, mkSome(natTy(), tid)), L.vcLess(m1, m2)), hfc)
						ho2 := tAndL(tEq(optTy(natTy()), o2, mkSome(natTy(), tid)), L.vcLess(m1, m2), r)
						hNo1 = oNeSomeTid(o1, tid, c.thTid(u), ho1, hp[1])
						hNo2 = oNeSomeTid(o2, tid, c.thTid(u), ho2, hp[1])
					}
					return tApps(thOKReown, tS, m1, m2, o1, o2, gh1, gh2, u, hNo1, hNo2, hp[2])
				})
			})
		}))

	// ---- 5. RB.Post & RB.MainPre & RB.Inv ----
	postPred := e.def("RB.Post", tArr(sysCfgTy(), tProp),
		tLam("sys", sysCfgTy(), func(sys proof.Term) proof.Term {
			return tEx(natTy(), tLam("tS", natTy(), func(tS proof.Term) proof.Term {
				return tEx(vcTy(), tLam("muVC", vcTy(), func(muVC proof.Term) proof.Term {
					return tEx(optTy(natTy()), tLam("owner", optTy(natTy()), func(owner proof.Term) proof.Term {
						return tEx(c.thsTy, tLam("ths", c.thsTy, func(ths proof.Term) proof.Term {
							return tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term {
								gh := tApp(tC("CoreGo.GlobalState.heap"), g)
								return tAnd(tEq(sysCfgTy(), sys, mkSysRun(ths, g)),
									tAnd(tApps(G.gOK, tS, muVC, owner, g),
										tAnd(tApps(G.allThOK, tApp(tApps(thOK, tS, muVC, owner), gh), ths),
											tAnd(tApp(G.uniqueTid, ths), tApps(G.ownerLive, owner, ths)))))
							}))
						}))
					}))
				}))
			}))
		}))
	packPost := func(sys, tS, muVC, owner, ths, g, hEq, hGOK, hAll, hUniq, hLive proof.Term) proof.Term {
		mkB := func(tx, mx, ox, thx, gx proof.Term) proof.Term {
			ghx := tApp(tC("CoreGo.GlobalState.heap"), gx)
			return tAnd(tEq(sysCfgTy(), sys, mkSysRun(thx, gx)),
				tAnd(tApps(G.gOK, tx, mx, ox, gx),
					tAnd(tApps(G.allThOK, tApps(thOK, tx, mx, ox, ghx), thx),
						tAnd(tApp(G.uniqueTid, thx), tApps(G.ownerLive, ox, thx)))))
		}
		gh := tApp(tC("CoreGo.GlobalState.heap"), g)
		p0 := tEq(sysCfgTy(), sys, mkSysRun(ths, g))
		p1 := tApps(G.gOK, tS, muVC, owner, g)
		p2 := tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), ths)
		p3 := tApp(G.uniqueTid, ths)
		p4 := tApps(G.ownerLive, owner, ths)
		hAnd := tAndI(p0, tAnd(p1, tAnd(p2, tAnd(p3, p4))), hEq,
			tAndI(p1, tAnd(p2, tAnd(p3, p4)), hGOK,
				tAndI(p2, tAnd(p3, p4), hAll,
					tAndI(p3, p4, hUniq, hLive))))
		return tExI(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term {
			return tEx(vcTy(), tLam("mx", vcTy(), func(mx proof.Term) proof.Term {
				return tEx(optTy(natTy()), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term {
					return tEx(c.thsTy, tLam("thx", c.thsTy, func(thx proof.Term) proof.Term {
						return tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return mkB(tx, mx, ox, thx, gx) }))
					}))
				}))
			}))
		}), tS,
			tExI(vcTy(), tLam("mx", vcTy(), func(mx proof.Term) proof.Term {
				return tEx(optTy(natTy()), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term {
					return tEx(c.thsTy, tLam("thx", c.thsTy, func(thx proof.Term) proof.Term {
						return tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return mkB(tS, mx, ox, thx, gx) }))
					}))
				}))
			}), muVC,
				tExI(optTy(natTy()), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term {
					return tEx(c.thsTy, tLam("thx", c.thsTy, func(thx proof.Term) proof.Term {
						return tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return mkB(tS, muVC, ox, thx, gx) }))
					}))
				}), owner,
					tExI(c.thsTy, tLam("thx", c.thsTy, func(thx proof.Term) proof.Term {
						return tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return mkB(tS, muVC, owner, thx, gx) }))
					}), ths,
						tExI(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return mkB(tS, muVC, owner, ths, gx) }), g, hAnd)))))
	}
	unpackPost := func(sys, goal, hPost proof.Term, body func(tS, muVC, owner, ths, g, hEq, hGOK, hAll, hUniq, hLive proof.Term) proof.Term) proof.Term {
		mkB := func(tx, mx, ox, thx, gx proof.Term) proof.Term {
			ghx := tApp(tC("CoreGo.GlobalState.heap"), gx)
			return tAnd(tEq(sysCfgTy(), sys, mkSysRun(thx, gx)),
				tAnd(tApps(G.gOK, tx, mx, ox, gx),
					tAnd(tApps(G.allThOK, tApps(thOK, tx, mx, ox, ghx), thx),
						tAnd(tApp(G.uniqueTid, thx), tApps(G.ownerLive, ox, thx)))))
		}
		p4 := func(tx, mx, ox, thx proof.Term) proof.Term { return tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return mkB(tx, mx, ox, thx, gx) })) }
		p3 := func(tx, mx, ox proof.Term) proof.Term { return tEx(c.thsTy, tLam("thx", c.thsTy, func(thx proof.Term) proof.Term { return p4(tx, mx, ox, thx) })) }
		p2 := func(tx, mx proof.Term) proof.Term { return tEx(optTy(natTy()), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term { return p3(tx, mx, ox) })) }
		p1 := func(tx proof.Term) proof.Term { return tEx(vcTy(), tLam("mx", vcTy(), func(mx proof.Term) proof.Term { return p2(tx, mx) })) }
		return tExE(natTy(), tLam("tx", natTy(), p1), goal, hPost, tLam("tx", natTy(), func(tx proof.Term) proof.Term {
			return tLam("e1", p1(tx), func(e1 proof.Term) proof.Term {
				return tExE(vcTy(), tLam("mx", vcTy(), func(mx proof.Term) proof.Term { return p2(tx, mx) }), goal, e1, tLam("mx", vcTy(), func(mx proof.Term) proof.Term {
					return tLam("e2", p2(tx, mx), func(e2 proof.Term) proof.Term {
						return tExE(optTy(natTy()), tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term { return p3(tx, mx, ox) }), goal, e2, tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term {
							return tLam("e3", p3(tx, mx, ox), func(e3 proof.Term) proof.Term {
								return tExE(c.thsTy, tLam("thx", c.thsTy, func(thx proof.Term) proof.Term { return p4(tx, mx, ox, thx) }), goal, e3, tLam("thx", c.thsTy, func(thx proof.Term) proof.Term {
									return tLam("e4", p4(tx, mx, ox, thx), func(e4 proof.Term) proof.Term {
										return tExE(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return mkB(tx, mx, ox, thx, gx) }), goal, e4, tLam("gx", gTy(), func(gx proof.Term) proof.Term {
											return tLam("hb", mkB(tx, mx, ox, thx, gx), func(hb proof.Term) proof.Term {
												ghx := tApp(tC("CoreGo.GlobalState.heap"), gx)
												q0 := tEq(sysCfgTy(), sys, mkSysRun(thx, gx))
												q1 := tApps(G.gOK, tx, mx, ox, gx)
												q2 := tApps(G.allThOK, tApps(thOK, tx, mx, ox, ghx), thx)
												q3 := tApp(G.uniqueTid, thx)
												q4 := tApps(G.ownerLive, ox, thx)
												r1 := tAndR(q0, tAnd(q1, tAnd(q2, tAnd(q3, q4))), hb)
												r2 := tAndR(q1, tAnd(q2, tAnd(q3, q4)), r1)
												r3 := tAndR(q2, tAnd(q3, q4), r2)
												return body(tx, mx, ox, thx, gx, tAndL(q0, tAnd(q1, tAnd(q2, tAnd(q3, q4))), hb), tAndL(q1, tAnd(q2, tAnd(q3, q4)), r1), tAndL(q2, tAnd(q3, q4), r2), tAndL(q3, q4, r3), tAndR(q3, q4, r3))
											})
										}))
									})
								}))
							})
						}))
					})
				}))
			})
		}))
	}

	// Build shared spawn helper for `go fid [28, 29]` (used for both MainPre->f8 and MainPost->f9).
	mkNoOwnNone := func(t proof.Term) proof.Term {
		return tLam("he", tEq(optTy(natTy()), mkNone(natTy()), mkSome(natTy(), t)), func(he proof.Term) proof.Term {
			isN := tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term {
				return tApps(tC("Option.rec", tL1), natTy(), tLam("_", optTy(natTy()), func(proof.Term) proof.Term { return tProp }), tTrue(), tLam("_", natTy(), func(proof.Term) proof.Term { return tFalse() }), ox)
			})
			return tEqSubst(optTy(natTy()), mkNone(natTy()), mkSome(natTy(), t), func(ox proof.Term) proof.Term { return tApp(isN, ox) }, tTrueIntro(), he)
		})
	}
	mkChildFactsPf := func(lh2, eq28, eq29 proof.Term) proof.Term {
		return c.symPack(lh2, pcs[prod0ID].facts, []proof.Term{eq28, eq29})
	}

	preSpawnFinishDef := func(scStmt proof.Term, scGh, scMs, scCs, scNa proof.Term) proof.Term {
		return e.def("RB.Pre_spawn_finish",
			tPis([]tBnd{{"sysP", sysCfgTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"psL", listTy(accTy())}, {"newTid", natTy()}}, func(z func(string) proof.Term) proof.Term {
				vcP := L.vcTick(z("vc"), L.nat0)
				childVC := L.vcTick(vcP, z("newTid"))
				childH := mkList(prodTy(natTy(), valTy()), mkPair(natTy(), valTy(), c.nat(29), c.vCh10), mkPair(natTy(), valTy(), c.nat(28), c.vPtr0))
				parentP := mkTh(L.nat0, pcs[mainPost0ID].stmt, c.mkLocF(z("lh"), vcP, c.emptyFS))
				childP := mkTh(z("newTid"), pcs[prod0ID].stmt, c.mkLocF(childH, childVC, c.emptyFS))
				thsP := mkList(thTy(), parentP, childP)
				th0 := mkTh(L.nat0, scStmt, c.mkLocF(z("lh"), z("vc"), c.emptyFS))
				g0 := mkG(scGh, scMs, scCs, c.emptyAV, z("psL"), scNa, c.emptyObs)
				return tArrs(
					tApps(G.allPreAcc, z("vc"), z("psL")),
					c.symFactsOf(z("lh"), pcs[mainPost0ID].facts),
					tEq(sysCfgTy(), z("sysP"), mkSysRun(thsP, g0)),
					tEq(boolTy(), c.tidIn(z("newTid"), mkList(thTy(), th0)), mkBool(false)),
					tApp(postPred, z("sysP")))
			}),
			tLams([]tBnd{{"sysP", sysCfgTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"psL", listTy(accTy())}, {"newTid", natTy()}}, func(z func(string) proof.Term) proof.Term {
				vcP := L.vcTick(z("vc"), L.nat0)
				childVC := L.vcTick(vcP, z("newTid"))
				tS := L.vcGet(vcP, L.nat0)
				childH := mkList(prodTy(natTy(), valTy()), mkPair(natTy(), valTy(), c.nat(29), c.vCh10), mkPair(natTy(), valTy(), c.nat(28), c.vPtr0))
				parentP := mkTh(L.nat0, pcs[mainPost0ID].stmt, c.mkLocF(z("lh"), vcP, c.emptyFS))
				childP := mkTh(z("newTid"), pcs[prod0ID].stmt, c.mkLocF(childH, childVC, c.emptyFS))
				thsP := mkList(thTy(), parentP, childP)
				th0 := mkTh(L.nat0, scStmt, c.mkLocF(z("lh"), z("vc"), c.emptyFS))
				g0 := mkG(scGh, scMs, scCs, c.emptyAV, z("psL"), scNa, c.emptyObs)
				return tLamPrems([]proof.Term{
					tApps(G.allPreAcc, z("vc"), z("psL")),
					c.symFactsOf(z("lh"), pcs[mainPost0ID].facts),
					tEq(sysCfgTy(), z("sysP"), mkSysRun(thsP, g0)),
					tEq(boolTy(), c.tidIn(z("newTid"), mkList(thTy(), th0)), mkBool(false)),
				}, func(hp []proof.Term) proof.Term {
					hAcc, hLH, hSysEq, hFresh0 := hp[0], hp[1], hp[2], hp[3]
					hAccPost := tApp(tApps(G.preToPost, vcP, z("psL")), tApps(G.preAccTick, z("vc"), z("psL"), hAcc))
					hGOK := c.packGOK(tS, L.emptyVC, mkNone(natTy()), L.bv0, L.bv0, L.bv0, L.vi0, L.vi0, L.vi0, L.vi0, mkNil(chEntryTy()), c.emptyAV, z("psL"), scNa, c.emptyObs,
						tOrInl(tEq(bvTy(), L.bv0, L.bv0), tOr(tEq(bvTy(), L.bv0, L.bv1), tOr(tEq(bvTy(), L.bv0, L.bv2), tEq(bvTy(), L.bv0, L.bv3))), tRefl(bvTy(), L.bv0)),
						tOrInl(tEq(bvTy(), L.bv0, L.bv0), tOr(tEq(bvTy(), L.bv0, L.bv1), tOr(tEq(bvTy(), L.bv0, L.bv2), tEq(bvTy(), L.bv0, L.bv3))), tRefl(bvTy(), L.bv0)),
						tOrInl(tEq(bvTy(), L.bv0, L.bv0), tOr(tEq(bvTy(), L.bv0, L.bv1), tOr(tEq(bvTy(), L.bv0, L.bv2), tOr(tEq(bvTy(), L.bv0, L.bv3), tEq(bvTy(), L.bv0, L.bv4)))), tRefl(bvTy(), L.bv0)),
						hAccPost)
					hMainPC := packPC(pcs[mainPost0ID], tS, L.emptyVC, mkNone(natTy()), scGh, parentP, L.nat0, z("lh"), vcP, c.emptyFS,
						tRefl(thTy(), parentP), L.natLeRefl(tS), mkNoOwnNone(L.nat0), proof.Term{}, hLH, tRefl(listTy(frTy()), c.emptyFS), tTrueIntro())
					hProdPC := packPC(pcs[prod0ID], tS, L.emptyVC, mkNone(natTy()), scGh, childP, z("newTid"), childH, childVC, c.emptyFS,
						tRefl(thTy(), childP), tApps(L.vcGetTickGe, vcP, z("newTid"), L.nat0), mkNoOwnNone(z("newTid")), proof.Term{},
						mkChildFactsPf(childH, tRefl(optTy(valTy()), mkSome(valTy(), c.vPtr0)), tRefl(optTy(valTy()), mkSome(valTy(), c.vCh10))),
						tRefl(listTy(frTy()), c.emptyFS), tTrueIntro())
					hAll := tApps(G.joinThOK, tApps(thOK, tS, L.emptyVC, mkNone(natTy()), scGh), mkNil(thTy()), parentP, mkList(thTy(), childP),
						tTrueIntro(), thOKIntro(tS, L.emptyVC, mkNone(natTy()), scGh, parentP, mainPost0ID, hMainPC),
						tAndI(tApps(thOK, tS, L.emptyVC, mkNone(natTy()), scGh, childP), tTrue(),
							thOKIntro(tS, L.emptyVC, mkNone(natTy()), scGh, childP, prod0ID, hProdPC), tTrueIntro()))
					hUniq := tApps(G.uniqSpawn, mkNil(thTy()), th0, parentP, childP, mkNil(thTy()),
						tAndI(tEq(boolTy(), mkBool(false), mkBool(false)), tTrue(), tRefl(boolTy(), mkBool(false)), tTrueIntro()), hFresh0, tRefl(natTy(), L.nat0))
					return packPost(z("sysP"), tS, L.emptyVC, mkNone(natTy()), thsP, g0, hSysEq, hGOK, hAll, hUniq, tTrueIntro())
				})
			}))
	}
	var cachedPreSpawnFinish proof.Term

	// Build MainPre with `mkPostFromSpawn` (spawns f8 from `go 8 [28, 29]`).
	prePred, initPf, _, buildPrePres, preIsRunning := c.buildMainPre(entryID, postPred, func(sc mpSpawnCtx) proof.Term {
		v, prems, hs := sc.v, sc.prems, sc.hs
		sFr, sLeaf := c.seqSpine(sc.stmt)
		_, la := tUnfold(sLeaf)
		expFid, expArgs, expSp := c.rw(la[0]), c.rw(la[1]), c.wrapFrames(sFr, c.skipS)
		parent0 := mkTh(v("tid"), v("s"), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")))
		th0 := mkTh(L.nat0, sc.stmt, c.mkLocF(sc.lh, sc.vc, sc.fs))
		g0 := mkG(sc.gh, sc.ms, sc.cs, c.emptyAV, sc.psL, sc.na, c.emptyObs)
		g1 := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
		ths1 := c.lApp(v("before"), mkCons(thTy(), parent0, v("after")))
		sp := tApps(c.splitSingleton, v("before"), parent0, v("after"), th0, c.sysRunThsEq(ths1, mkList(thTy(), th0), g1, g0, hs[1]))
		hB := tAndL(tEq(c.thsTy, v("before"), mkNil(thTy())), tAnd(tEq(thTy(), parent0, th0), tEq(c.thsTy, v("after"), mkNil(thTy()))), sp)
		r := tAndR(tEq(c.thsTy, v("before"), mkNil(thTy())), tAnd(tEq(thTy(), parent0, th0), tEq(c.thsTy, v("after"), mkNil(thTy()))), sp)
		hT, hA := tAndL(tEq(thTy(), parent0, th0), tEq(c.thsTy, v("after"), mkNil(thTy())), r), tAndR(tEq(thTy(), parent0, th0), tEq(c.thsTy, v("after"), mkNil(thTy())), r)
		hGM := tEqSubst(stmtTy(), v("s"), sc.stmt, func(sx proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), sx, v("funcId"), v("argEs"), v("sp")) }, prems[0], c.thStmtEq(parent0, th0, hT))
		hInv := c.goMatchSeqInvert(sc.stmt, expFid, expArgs, expSp, v("funcId"), v("argEs"), v("sp"), hGM)
		hFidEq := tAndL(tEq(natTy(), v("funcId"), expFid), tAnd(tEq(listTy(exprTy()), v("argEs"), expArgs), tEq(stmtTy(), v("sp"), expSp)), hInv)
		rI := tAndR(tEq(natTy(), v("funcId"), expFid), tAnd(tEq(listTy(exprTy()), v("argEs"), expArgs), tEq(stmtTy(), v("sp"), expSp)), hInv)
		hArgsEq, hSpEq := tAndL(tEq(listTy(exprTy()), v("argEs"), expArgs), tEq(stmtTy(), v("sp"), expSp), rI), tAndR(tEq(listTy(exprTy()), v("argEs"), expArgs), tEq(stmtTy(), v("sp"), expSp), rI)
		// Invert funcLookup 8 (caller already rewrote p -> c.p)
		hFnLk := tEqSubst(natTy(), v("funcId"), c.nat(8), func(fx proof.Term) proof.Term { return tApps(tC("CoreGo.FuncLookupEq"), c.p, fx, mkSome(funcTy(), v("fn"))) }, prems[1], hFidEq)
		hFnEq := tApps(L.optFnSomeInj, c.fnDef[8], v("fn"),
			tEqTrans(optTy(funcTy()), mkSome(funcTy(), c.fnDef[8]), tApps(tC("CoreGo.lookupFunc"), c.p, c.nat(8)), mkSome(funcTy(), v("fn")),
				tEqSymm(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), c.p, c.nat(8)), mkSome(funcTy(), c.fnDef[8]), c.fnLkDef[8]),
				tApps(I.funcLkToFn, c.p, c.nat(8), mkSome(funcTy(), v("fn")), hFnLk)))
		// Extract parent loc/g equalities
		hG := c.sysRunGEq(ths1, mkList(thTy(), th0), g1, g0, hs[1])
		hL := c.thLocEq(parent0, th0, hT)
		hTid := c.thTidEq(parent0, th0, hT)
		// Invert argEs -> argVs = [vPtr0, vCh10]
		argL, _ := tDecodeList(expArgs)
		hLHUn := c.symUnpack(sc.lh, []symFact{{id: 28, kind: "exact", val: c.vPtr0}, {id: 29, kind: "exact", val: c.vCh10}}, sc.hLH)
		hEv0 := tApps(c.hlEvalIdent, sc.lh, sc.gh, c.nat(28), func() proof.Term { _, a := tUnfold(argL[0]); return c.rw(a[1]) }(), c.vPtr0, hLHUn[0])
		hEv1 := tApps(c.hlEvalIdent, sc.lh, sc.gh, c.nat(29), func() proof.Term { _, a := tUnfold(argL[1]); return c.rw(a[1]) }(), c.vCh10, hLHUn[1])
		hEvExp := tApps(c.evalListCons, sc.lh, sc.gh, argL[0], mkList(exprTy(), argL[1]), c.vPtr0, mkList(valTy(), c.vCh10), hEv0,
			tApps(c.evalListCons, sc.lh, sc.gh, argL[1], mkNil(exprTy()), c.vCh10, mkNil(valTy()), hEv1, tApps(c.evalListNil, sc.lh, sc.gh)))
		hEvP := tEqSubst(listTy(exprTy()), v("argEs"), expArgs, func(es proof.Term) proof.Term { return tEq(optTy(listTy(valTy())), c.evL(v("lh"), v("gh"), es), mkSome(listTy(valTy()), v("argVs"))) },
			tApps(I.evalListToFn, v("lh"), v("gh"), v("argEs"), mkSome(listTy(valTy()), v("argVs")), prems[2]), hArgsEq)
		hEvP2 := tEqSubst(locTy(), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), c.mkLocF(sc.lh, sc.vc, sc.fs),
			func(lx proof.Term) proof.Term { return tEq(optTy(listTy(valTy())), c.evL(tApp(tC("CoreGo.LocalState.locals"), lx), v("gh"), expArgs), mkSome(listTy(valTy()), v("argVs"))) }, hEvP, hL)
		hEvP3 := tEqSubst(gTy(), g1, g0,
			func(gx proof.Term) proof.Term { return tEq(optTy(listTy(valTy())), c.evL(sc.lh, tApp(tC("CoreGo.GlobalState.heap"), gx), expArgs), mkSome(listTy(valTy()), v("argVs"))) }, hEvP2, hG)
		hArgVs := tApps(L.optValsSomeInj, mkList(valTy(), c.vPtr0, c.vCh10), v("argVs"),
			tEqTrans(optTy(listTy(valTy())), mkSome(listTy(valTy()), mkList(valTy(), c.vPtr0, c.vCh10)), c.evL(sc.lh, sc.gh, expArgs), mkSome(listTy(valTy()), v("argVs")),
				tEqSymm(optTy(listTy(valTy())), c.evL(sc.lh, sc.gh, expArgs), mkSome(listTy(valTy()), mkList(valTy(), c.vPtr0, c.vCh10)), hEvExp), hEvP3))
		// newH = [28 -> vPtr0, 29 -> vCh10]
		childH := mkList(prodTy(natTy(), valTy()), mkPair(natTy(), valTy(), c.nat(29), c.vCh10), mkPair(natTy(), valTy(), c.nat(28), c.vPtr0))
		hNewH0 := tApps(I.bindParamsFn, mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), v("fn")), v("argVs"), v("newH"), prems[4])
		hNewH1 := tEqSubst(funcTy(), v("fn"), c.fnDef[8], func(fx proof.Term) proof.Term {
			return tEq(heapTy(), tApps(tC("CoreGo.bindParams"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), fx), v("argVs")), v("newH"))
		}, hNewH0, tEqSymm(funcTy(), c.fnDef[8], v("fn"), hFnEq))
		hNewH2 := tEqSubst(listTy(valTy()), v("argVs"), mkList(valTy(), c.vPtr0, c.vCh10), func(vs proof.Term) proof.Term {
			return tEq(heapTy(), tApps(tC("CoreGo.bindParams"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), c.fnDef[8]), vs), v("newH"))
		}, hNewH1, tEqSymm(listTy(valTy()), mkList(valTy(), c.vPtr0, c.vCh10), v("argVs"), hArgVs))
		// vc' = vcTick sc.vc 0, childVC = vcTick vc' newTid, tS = vcGet vc' 0
		vcP := L.vcTick(sc.vc, L.nat0)
		childVC := L.vcTick(vcP, v("newTid"))
		hVCP0 := tEqSymm(vcTy(), L.vcTick(v("vc"), v("tid")), v("vcp"), tApps(I.vcTickToFn, v("vc"), v("tid"), v("vcp"), prems[5]))
		hVCeq := tCong(locTy(), vcTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return tApp(tC("CoreGo.LocalState.vc"), lx) }), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), c.mkLocF(sc.lh, sc.vc, sc.fs), hL)
		hVCP := tEqTrans(vcTy(), v("vcp"), L.vcTick(v("vc"), v("tid")), vcP, hVCP0,
			tEqTrans(vcTy(), L.vcTick(v("vc"), v("tid")), L.vcTick(sc.vc, v("tid")), vcP,
				tCong(vcTy(), vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return L.vcTick(vx, v("tid")) }), v("vc"), sc.vc, hVCeq),
				tCong(natTy(), vcTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return L.vcTick(sc.vc, tx) }), v("tid"), L.nat0, hTid)))
		hChVC0 := tEqSymm(vcTy(), L.vcTick(v("vcp"), v("newTid")), v("childVC"), tApps(I.vcTickToFn, v("vcp"), v("newTid"), v("childVC"), prems[7]))
		hChVC := tEqTrans(vcTy(), v("childVC"), L.vcTick(v("vcp"), v("newTid")), childVC, hChVC0,
			tCong(vcTy(), vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return L.vcTick(vx, v("newTid")) }), v("vcp"), vcP, hVCP))
		// ps' = ps = sc.psL
		hPS := tEqTrans(listTy(accTy()), v("psp"), v("ps"), sc.psL,
			tApps(tC("T.noListRace_id_noglob"), v("ps"), v("vcp"), v("tid"), v("argEs"), v("psp"), prems[6],
				tEqSubst(listTy(exprTy()), expArgs, v("argEs"), c.noGlobL, c.mkNoGlobList(expArgs), tEqSymm(listTy(exprTy()), v("argEs"), expArgs, hArgsEq))),
			tCong(gTy(), listTy(accTy()), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return tApp(tC("CoreGo.GlobalState.pending"), gx) }), g1, g0, hG))
		_ = hPS
		parentP := mkTh(L.nat0, pcs[mainPost0ID].stmt, c.mkLocF(sc.lh, vcP, c.emptyFS))
		childP := mkTh(v("newTid"), pcs[prod0ID].stmt, c.mkLocF(childH, childVC, c.emptyFS))
		thsP := mkList(thTy(), parentP, childP)
		// Rewrite sysP = mkSysRun thsP g0!
		hParentEq := tCong(stmtTy(), thTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term { return mkTh(v("tid"), sx, mkLoc(v("lh"), v("ds"), v("pan"), v("vcp"), v("fs"))) }), v("sp"), pcs[mainPost0ID].stmt, hSpEq)
		_ = hParentEq
		pRaw := mkTh(v("tid"), v("sp"), mkLoc(v("lh"), v("ds"), v("pan"), v("vcp"), v("fs")))
		cRaw := mkTh(v("newTid"), tApp(tC("CoreGo.Func.body"), v("fn")), mkLoc(v("newH"), c.emptyDS, c.pNone, v("childVC"), c.emptyFS))
		hPR := tEqTrans(thTy(), pRaw, mkTh(L.nat0, v("sp"), mkLoc(v("lh"), v("ds"), v("pan"), v("vcp"), v("fs"))), parentP,
			tCong(natTy(), thTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return mkTh(tx, v("sp"), mkLoc(v("lh"), v("ds"), v("pan"), v("vcp"), v("fs"))) }), v("tid"), L.nat0, hTid),
			tEqTrans(thTy(), mkTh(L.nat0, v("sp"), mkLoc(v("lh"), v("ds"), v("pan"), v("vcp"), v("fs"))), mkTh(L.nat0, pcs[mainPost0ID].stmt, mkLoc(v("lh"), v("ds"), v("pan"), v("vcp"), v("fs"))), parentP,
				tCong(stmtTy(), thTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term { return mkTh(L.nat0, sx, mkLoc(v("lh"), v("ds"), v("pan"), v("vcp"), v("fs"))) }), v("sp"), pcs[mainPost0ID].stmt, hSpEq),
				tCong(locTy(), thTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return mkTh(L.nat0, pcs[mainPost0ID].stmt, lx) }), mkLoc(v("lh"), v("ds"), v("pan"), v("vcp"), v("fs")), c.mkLocF(sc.lh, vcP, c.emptyFS),
					tEqTrans(locTy(), mkLoc(v("lh"), v("ds"), v("pan"), v("vcp"), v("fs")), mkLoc(sc.lh, c.emptyDS, c.pNone, v("vcp"), c.emptyFS), c.mkLocF(sc.lh, vcP, c.emptyFS),
						tEqTrans(locTy(), mkLoc(v("lh"), v("ds"), v("pan"), v("vcp"), v("fs")), mkLoc(sc.lh, c.emptyDS, c.pNone, v("vcp"), c.emptyFS), mkLoc(sc.lh, c.emptyDS, c.pNone, v("vcp"), c.emptyFS),
							tEqTrans(locTy(), mkLoc(v("lh"), v("ds"), v("pan"), v("vcp"), v("fs")), mkLoc(sc.lh, v("ds"), v("pan"), v("vcp"), v("fs")), mkLoc(sc.lh, c.emptyDS, c.pNone, v("vcp"), c.emptyFS),
								tCong(heapTy(), locTy(), tLam("hx", heapTy(), func(hx proof.Term) proof.Term { return mkLoc(hx, v("ds"), v("pan"), v("vcp"), v("fs")) }), v("lh"), sc.lh,
									tCong(locTy(), heapTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return tApp(tC("CoreGo.LocalState.locals"), lx) }), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), c.mkLocF(sc.lh, sc.vc, sc.fs), hL)),
								tEqTrans(locTy(), mkLoc(sc.lh, v("ds"), v("pan"), v("vcp"), v("fs")), mkLoc(sc.lh, c.emptyDS, v("pan"), v("vcp"), v("fs")), mkLoc(sc.lh, c.emptyDS, c.pNone, v("vcp"), c.emptyFS),
									tCong(listTy(defTy()), locTy(), tLam("dx", listTy(defTy()), func(dx proof.Term) proof.Term { return mkLoc(sc.lh, dx, v("pan"), v("vcp"), v("fs")) }), v("ds"), c.emptyDS,
										tCong(locTy(), listTy(defTy()), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return tApp(tC("CoreGo.LocalState.defers"), lx) }), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), c.mkLocF(sc.lh, sc.vc, sc.fs), hL)),
									tEqTrans(locTy(), mkLoc(sc.lh, c.emptyDS, v("pan"), v("vcp"), v("fs")), mkLoc(sc.lh, c.emptyDS, c.pNone, v("vcp"), v("fs")), mkLoc(sc.lh, c.emptyDS, c.pNone, v("vcp"), c.emptyFS),
										tCong(panTy(), locTy(), tLam("px", panTy(), func(px proof.Term) proof.Term { return mkLoc(sc.lh, c.emptyDS, px, v("vcp"), v("fs")) }), v("pan"), c.pNone,
											tCong(locTy(), panTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return tApp(tC("CoreGo.LocalState.panic"), lx) }), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), c.mkLocF(sc.lh, sc.vc, sc.fs), hL)),
										tCong(listTy(frTy()), locTy(), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkLoc(sc.lh, c.emptyDS, c.pNone, v("vcp"), fx) }), v("fs"), c.emptyFS,
											tEqTrans(listTy(frTy()), v("fs"), sc.fs, c.emptyFS, tCong(locTy(), listTy(frTy()), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return tApp(tC("CoreGo.LocalState.frames"), lx) }), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), c.mkLocF(sc.lh, sc.vc, sc.fs), hL), sc.hFS))))),
							tRefl(locTy(), mkLoc(sc.lh, c.emptyDS, c.pNone, v("vcp"), c.emptyFS))),
						tCong(vcTy(), locTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return c.mkLocF(sc.lh, vx, c.emptyFS) }), v("vcp"), vcP, hVCP)))))
		hCR := tEqTrans(thTy(), cRaw, mkTh(v("newTid"), pcs[prod0ID].stmt, mkLoc(v("newH"), c.emptyDS, c.pNone, v("childVC"), c.emptyFS)), childP,
			tCong(stmtTy(), thTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term { return mkTh(v("newTid"), sx, mkLoc(v("newH"), c.emptyDS, c.pNone, v("childVC"), c.emptyFS)) }),
				tApp(tC("CoreGo.Func.body"), v("fn")), pcs[prod0ID].stmt, tCong(funcTy(), stmtTy(), tC("CoreGo.Func.body"), v("fn"), c.fnDef[8], tEqSymm(funcTy(), c.fnDef[8], v("fn"), hFnEq))),
			tCong(locTy(), thTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return mkTh(v("newTid"), pcs[prod0ID].stmt, lx) }),
				mkLoc(v("newH"), c.emptyDS, c.pNone, v("childVC"), c.emptyFS), c.mkLocF(childH, childVC, c.emptyFS),
				tEqTrans(locTy(), mkLoc(v("newH"), c.emptyDS, c.pNone, v("childVC"), c.emptyFS), mkLoc(childH, c.emptyDS, c.pNone, v("childVC"), c.emptyFS), c.mkLocF(childH, childVC, c.emptyFS),
					tCong(heapTy(), locTy(), tLam("hx", heapTy(), func(hx proof.Term) proof.Term { return c.mkLocF(hx, v("childVC"), c.emptyFS) }), v("newH"), childH, tEqSymm(heapTy(), childH, v("newH"), hNewH2)),
					tCong(vcTy(), locTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return c.mkLocF(childH, vx, c.emptyFS) }), v("childVC"), childVC, hChVC))))
		hThsP := tEqTrans(c.thsTy, c.lApp(v("before"), mkCons(thTy(), pRaw, mkCons(thTy(), cRaw, v("after")))), mkList(thTy(), pRaw, cRaw), thsP,
			tEqTrans(c.thsTy, c.lApp(v("before"), mkCons(thTy(), pRaw, mkCons(thTy(), cRaw, v("after")))), mkCons(thTy(), pRaw, mkCons(thTy(), cRaw, v("after"))), mkList(thTy(), pRaw, cRaw),
				tCong(c.thsTy, c.thsTy, tLam("bx", c.thsTy, func(bx proof.Term) proof.Term { return c.lApp(bx, mkCons(thTy(), pRaw, mkCons(thTy(), cRaw, v("after")))) }), v("before"), mkNil(thTy()), hB),
				tCong(c.thsTy, c.thsTy, tLam("ax", c.thsTy, func(ax proof.Term) proof.Term { return mkCons(thTy(), pRaw, mkCons(thTy(), cRaw, ax)) }), v("after"), mkNil(thTy()), hA)),
			tEqTrans(c.thsTy, mkList(thTy(), pRaw, cRaw), mkList(thTy(), parentP, cRaw), thsP,
				tCong(thTy(), c.thsTy, tLam("tx", thTy(), func(tx proof.Term) proof.Term { return mkList(thTy(), tx, cRaw) }), pRaw, parentP, hPR),
				tCong(thTy(), c.thsTy, tLam("tx", thTy(), func(tx proof.Term) proof.Term { return mkList(thTy(), parentP, tx) }), cRaw, childP, hCR)))
		gP := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("psp"), v("na"), v("obs"))
		hGP := tEqTrans(gTy(), gP, g1, g0,
			tCong(listTy(accTy()), gTy(), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkG(v("gh"), v("ms"), v("cs"), v("av"), px, v("na"), v("obs")) }), v("psp"), v("ps"),
				tApps(tC("T.noListRace_id_noglob"), v("ps"), v("vcp"), v("tid"), v("argEs"), v("psp"), prems[6],
					tEqSubst(listTy(exprTy()), expArgs, v("argEs"), c.noGlobL, c.mkNoGlobList(expArgs), tEqSymm(listTy(exprTy()), v("argEs"), expArgs, hArgsEq)))), hG)
		hSysEq := tEqTrans(sysCfgTy(), sc.sysP, mkSysRun(c.lApp(v("before"), mkCons(thTy(), pRaw, mkCons(thTy(), cRaw, v("after")))), gP), mkSysRun(thsP, g0),
			tEqSymm(sysCfgTy(), mkSysRun(c.lApp(v("before"), mkCons(thTy(), pRaw, mkCons(thTy(), cRaw, v("after")))), gP), sc.sysP, hs[2]),
			tEqTrans(sysCfgTy(), mkSysRun(c.lApp(v("before"), mkCons(thTy(), pRaw, mkCons(thTy(), cRaw, v("after")))), gP), mkSysRun(thsP, gP), mkSysRun(thsP, g0),
				tCong(c.thsTy, sysCfgTy(), tLam("tx", c.thsTy, func(tx proof.Term) proof.Term { return mkSysRun(tx, gP) }), c.lApp(v("before"), mkCons(thTy(), pRaw, mkCons(thTy(), cRaw, v("after")))), thsP, hThsP),
				tCong(gTy(), sysCfgTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return mkSysRun(thsP, gx) }), gP, g0, hGP)))
		hFresh0 := tEqTrans(boolTy(), c.tidIn(v("newTid"), mkList(thTy(), th0)), c.tidIn(v("newTid"), ths1), mkBool(false),
			tCong(c.thsTy, boolTy(), tLam("xs", c.thsTy, func(xs proof.Term) proof.Term { return c.tidIn(v("newTid"), xs) }), mkList(thTy(), th0), ths1,
				tEqSymm(c.thsTy, ths1, mkList(thTy(), th0), c.sysRunThsEq(ths1, mkList(thTy(), th0), g1, g0, hs[1]))),
			tApps(G.tidInToFn, v("newTid"), ths1, mkBool(false), prems[3]))
		if cachedPreSpawnFinish.Kind == "" {
			cachedPreSpawnFinish = preSpawnFinishDef(sc.stmt, sc.gh, sc.ms, sc.cs, sc.na)
		}
		return tApps(cachedPreSpawnFinish, sc.sysP, sc.lh, sc.vc, sc.psL, v("newTid"), sc.hAcc, sc.hLH, hSysEq, hFresh0)
	})

	// Cleaner: define `RB.Inv` directly and prove `RB.Inv_pres`!
	invPred := e.def("RB.Inv", tArr(sysCfgTy(), tProp),
		tLam("sys", sysCfgTy(), func(sys proof.Term) proof.Term {
			return tOr(tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), sys, tApp(tC("CoreGo.SysConfig.terminated"), g)) })),
				tOr(tApp(prePred, sys), tApp(postPred, sys)))
		}))
	// Wait: we don't even need a separate RB.Post_pres — just prove `RB.Post_pres_inv : Post sys -> SysStep p sys sysP -> (∃ g, sysP = terminated g) ∨ Post sysP`!
	// Even cleaner: prove `RB.Post_pres_inv` using `tBuildSysStepRec` where case 8 returns `Or.inl (Exists.intro g refl)`!
	postGoalTy := func(sysP proof.Term) proof.Term {
		return tOr(tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), sysP, tApp(tC("CoreGo.SysConfig.terminated"), g)) })),
			tApp(postPred, sysP))
	}
	var goPCIdxs []int
	for i, s := range pcs {
		if s.isGo {
			goPCIdxs = append(goPCIdxs, i)
		}
	}
	goOnlyPred := func(tS, muVC, owner, gh, th proof.Term) proof.Term {
		ps := make([]proof.Term, len(goPCIdxs))
		for k, pi := range goPCIdxs {
			ps[k] = tApps(pcs[pi].pred, tS, muVC, owner, gh, th)
		}
		return c.orChain(ps)
	}
	thOKGoOnly := e.def("RB.ThOK_go_only",
		tPis([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"gh", heapTy()}, {"th", thTy()},
			{"fid", natTy()}, {"es", listTy(exprTy())}, {"sp", stmtTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tApps(thOK, v("tS"), v("muVC"), v("owner"), v("gh"), v("th")),
				tApps(tC("CoreGo.GoMatch"), c.thStmt(v("th")), v("fid"), v("es"), v("sp")),
				goOnlyPred(v("tS"), v("muVC"), v("owner"), v("gh"), v("th")))
		}),
		tLams([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"gh", heapTy()}, {"th", thTy()},
			{"fid", natTy()}, {"es", listTy(exprTy())}, {"sp", stmtTy()}}, func(v func(string) proof.Term) proof.Term {
			tS, muVC, owner, gh, th, fid, es, sp := v("tS"), v("muVC"), v("owner"), v("gh"), v("th"), v("fid"), v("es"), v("sp")
			goal := goOnlyPred(tS, muVC, owner, gh, th)
			ps := make([]proof.Term, len(goPCIdxs))
			for k, pi := range goPCIdxs {
				ps[k] = tApps(pcs[pi].pred, tS, muVC, owner, gh, th)
			}
			goPos := map[int]int{}
			for k, pi := range goPCIdxs {
				goPos[pi] = k
			}
			return tLamPrems([]proof.Term{
				tApps(thOK, tS, muVC, owner, gh, th),
				tApps(tC("CoreGo.GoMatch"), c.thStmt(th), fid, es, sp),
			}, func(hp []proof.Term) proof.Term {
				return thOKElim(tS, muVC, owner, gh, th, goal, hp[0], func(pi int, hPC proof.Term) proof.Term {
					s := pcs[pi]
					if s.isGo {
						return c.orIntro(ps, goPos[pi], hPC)
					}
					return unpackPC(s, tS, muVC, owner, gh, th, goal, hPC,
						func(utid, lh, vc, fs, hThEq, _, _, _, _, _, _ proof.Term) proof.Term {
							hGM := tEqSubst(stmtTy(), c.thStmt(th), s.stmt, func(sx proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), sx, fid, es, sp) }, hp[1], c.thStmtEq(th, mkTh(utid, s.stmt, c.mkLocF(lh, vc, fs)), hThEq))
							return tFalseRec(goal, tApps(c.noGoMatch, s.stmt, fid, es, sp, hGM, c.mkNoGoStmt(s.stmt)))
						})
				})
			})
		}))
	thSkipNotOwnDef := e.def("RB.ThOK_skip_not_own",
		tPis([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"gh", heapTy()}, {"th", thTy()}, {"tid", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tApps(thOK, v("tS"), v("muVC"), v("owner"), v("gh"), v("th")),
				tEq(stmtTy(), c.thStmt(v("th")), c.skipS),
				tEq(natTy(), c.thTid(v("th")), v("tid")),
				tNot(tEq(optTy(natTy()), v("owner"), mkSome(natTy(), v("tid")))))
		}),
		tLams([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"gh", heapTy()}, {"th", thTy()}, {"tid", natTy()}}, func(v func(string) proof.Term) proof.Term {
			tS, muVC, owner, gh, th, tid := v("tS"), v("muVC"), v("owner"), v("gh"), v("th"), v("tid")
			goal := tNot(tEq(optTy(natTy()), owner, mkSome(natTy(), tid)))
			return tLamPrems([]proof.Term{
				tApps(thOK, tS, muVC, owner, gh, th),
				tEq(stmtTy(), c.thStmt(th), c.skipS),
				tEq(natTy(), c.thTid(th), tid),
			}, func(hp []proof.Term) proof.Term {
				return thOKElim(tS, muVC, owner, gh, th, goal, hp[0], func(pi int, hPC proof.Term) proof.Term {
					s := pcs[pi]
					return unpackPC(s, tS, muVC, owner, gh, th, goal, hPC,
						func(utid, ulh, uvc, ufs, hThEq, _, hOwn, _, _, _, _ proof.Term) proof.Term {
							lU := c.mkLocF(ulh, uvc, ufs)
							hStEq := tEqTrans(stmtTy(), s.stmt, c.thStmt(th), c.skipS, tEqSymm(stmtTy(), c.thStmt(th), s.stmt, c.thStmtEq(th, mkTh(utid, s.stmt, lU), hThEq)), hp[1])
							if !s.isSkip {
								return tFalseRec(goal, tApp(c.stmtNeSkip(s.stmt), hStEq))
							}
							hTidU := tEqTrans(natTy(), utid, c.thTid(th), tid, tEqSymm(natTy(), c.thTid(th), utid, c.thTidEq(th, mkTh(utid, s.stmt, lU), hThEq)), hp[2])
							return tEqSubst(natTy(), utid, tid, func(tx proof.Term) proof.Term { return tNot(tEq(optTy(natTy()), owner, mkSome(natTy(), tx))) }, hOwn, hTidU)
						})
				})
			})
		}))
	postH0Def := e.def("RB.Post_pres_h0",
		tPis([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"ths", c.thsTy}, {"g", gTy()}, {"sysP", sysCfgTy()},
			{"before", c.thsTy}, {"after", c.thsTy}, {"tid", natTy()}, {"s", stmtTy()}, {"sp", stmtTy()}, {"l", locTy()}, {"lp", locTy()}, {"g1", gTy()}, {"gp", gTy()},
		}, func(v func(string) proof.Term) proof.Term {
			gh := tApp(tC("CoreGo.GlobalState.heap"), v("g"))
			th := mkTh(v("tid"), v("s"), v("l"))
			thP := mkTh(v("tid"), v("sp"), v("lp"))
			ths1 := c.lApp(v("before"), mkCons(thTy(), th, v("after")))
			ths2 := c.lApp(v("before"), mkCons(thTy(), thP, v("after")))
			return tArrs(
				tApps(G.gOK, v("tS"), v("muVC"), v("owner"), v("g")),
				tApps(G.allThOK, tApps(thOK, v("tS"), v("muVC"), v("owner"), gh), v("ths")),
				tApp(G.uniqueTid, v("ths")),
				tApps(G.ownerLive, v("owner"), v("ths")),
				mkStep(c.p, v("tid"), mkRunCfg(v("s"), v("l"), v("g1")), mkRunCfg(v("sp"), v("lp"), v("gp"))),
				tEq(sysCfgTy(), mkSysRun(ths1, v("g1")), mkSysRun(v("ths"), v("g"))),
				tEq(sysCfgTy(), mkSysRun(ths2, v("gp")), v("sysP")),
				postGoalTy(v("sysP")))
		}),
		tLams([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"ths", c.thsTy}, {"g", gTy()}, {"sysP", sysCfgTy()},
			{"before", c.thsTy}, {"after", c.thsTy}, {"tid", natTy()}, {"s", stmtTy()}, {"sp", stmtTy()}, {"l", locTy()}, {"lp", locTy()}, {"g1", gTy()}, {"gp", gTy()},
		}, func(v func(string) proof.Term) proof.Term {
			tS, muVC, owner, ths, g, sysP := v("tS"), v("muVC"), v("owner"), v("ths"), v("g"), v("sysP")
			gh := tApp(tC("CoreGo.GlobalState.heap"), g)
			goal := postGoalTy(sysP)
			pL := tEx(gTy(), tLam("g", gTy(), func(gx proof.Term) proof.Term { return tEq(sysCfgTy(), sysP, tApp(tC("CoreGo.SysConfig.terminated"), gx)) }))
			pR := tApp(postPred, sysP)
			inR := func(h proof.Term) proof.Term { return tOrInr(pL, pR, h) }
			th := mkTh(v("tid"), v("s"), v("l"))
			thP := mkTh(v("tid"), v("sp"), v("lp"))
			ths1 := c.lApp(v("before"), mkCons(thTy(), th, v("after")))
			ths2 := c.lApp(v("before"), mkCons(thTy(), thP, v("after")))
			return tLamPrems([]proof.Term{
				tApps(G.gOK, tS, muVC, owner, g),
				tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), ths),
				tApp(G.uniqueTid, ths),
				tApps(G.ownerLive, owner, ths),
				mkStep(c.p, v("tid"), mkRunCfg(v("s"), v("l"), v("g1")), mkRunCfg(v("sp"), v("lp"), v("gp"))),
				tEq(sysCfgTy(), mkSysRun(ths1, v("g1")), mkSysRun(ths, g)),
				tEq(sysCfgTy(), mkSysRun(ths2, v("gp")), sysP),
			}, func(hp []proof.Term) proof.Term {
				hGOK, hAll, hUniq, hLive, hStepP, hEq1, hEq2 := hp[0], hp[1], hp[2], hp[3], hp[4], hp[5], hp[6]
				hThsE := c.sysRunThsEq(ths1, ths, v("g1"), g, hEq1)
				hGE := c.sysRunGEq(ths1, ths, v("g1"), g, hEq1)
				hAllS := tEqSubst(c.thsTy, ths, ths1, func(xs proof.Term) proof.Term { return tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), xs) }, hAll, tEqSymm(c.thsTy, ths1, ths, hThsE))
				hUniqS := tEqSubst(c.thsTy, ths, ths1, func(xs proof.Term) proof.Term { return tApp(G.uniqueTid, xs) }, hUniq, tEqSymm(c.thsTy, ths1, ths, hThsE))
				hLiveS := tEqSubst(c.thsTy, ths, ths1, func(xs proof.Term) proof.Term { return tApps(G.ownerLive, owner, xs) }, hLive, tEqSymm(c.thsTy, ths1, ths, hThsE))
				hSp := tApps(G.splitThOK, tApps(thOK, tS, muVC, owner, gh), v("before"), th, v("after"), hAllS)
				pB := tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), v("before"))
				pT := tApps(thOK, tS, muVC, owner, gh, th)
				pA := tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), v("after"))
				hB := tAndL(pB, tAnd(pT, pA), hSp)
				r := tAndR(pB, tAnd(pT, pA), hSp)
				hT, hA := tAndL(pT, pA, r), tAndR(pT, pA, r)
				hStep0 := tEqSubst(gTy(), v("g1"), g, func(gx proof.Term) proof.Term { return mkStep(c.p, v("tid"), mkRunCfg(v("s"), v("l"), gx), mkRunCfg(v("sp"), v("lp"), v("gp"))) }, hStepP, hGE)
				hRes := tApps(thOKStep, tS, muVC, owner, th, g, mkRunCfg(v("sp"), v("lp"), v("gp")), hGOK, hT, hStep0)
				th0 := mkTh(v("tid"), v("s"), v("l"))
				k := tLams([]tBnd{{"sx", stmtTy()}, {"lx", locTy()}, {"gx", gTy()}, {"mx", vcTy()}, {"ox", optTy(natTy())}}, func(z func(string) proof.Term) proof.Term {
					ghx := tApp(tC("CoreGo.GlobalState.heap"), z("gx"))
					return tLamPrems([]proof.Term{
						tEq(cfgTy(), mkRunCfg(v("sp"), v("lp"), v("gp")), mkRunCfg(z("sx"), z("lx"), z("gx"))),
						tApps(G.gOK, tS, z("mx"), z("ox"), z("gx")),
						tApps(thOK, tS, z("mx"), z("ox"), ghx, mkTh(v("tid"), z("sx"), z("lx"))),
						tApps(c.frameProp, owner, z("ox"), muVC, z("mx"), gh, ghx, v("tid")),
					}, func(hq []proof.Term) proof.Term {
						sx, lx, gx, mx, ox := z("sx"), z("lx"), z("gx"), z("mx"), z("ox")
						hEqC, hGOKp, hTOKp, hFr := hq[0], hq[1], hq[2], hq[3]
						hNe := tApps(G.uniqNeB, v("before"), th, v("after"), hUniqS)
						nePred := tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), c.thTid(u), v("tid"))) })
						hNeB := tAndL(tApps(G.allThOK, nePred, v("before")), tApps(G.allThOK, nePred, v("after")), hNe)
						hNeA := tAndR(tApps(G.allThOK, nePred, v("before")), tApps(G.allThOK, nePred, v("after")), hNe)
						mapFrame := func(xs, hOKxs, hNexs proof.Term) proof.Term {
							motL := tLam("ys", c.thsTy, func(ys proof.Term) proof.Term {
								return tArrs(tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), ys), tApps(G.allThOK, nePred, ys), tApps(G.allThOK, tApps(thOK, tS, mx, ox, ghx), ys))
							})
							return tApps(tC("List.rec", tL0), thTy(), motL,
								tLamPrems([]proof.Term{tTrue(), tTrue()}, func([]proof.Term) proof.Term { return tTrueIntro() }),
								tLam("hd", thTy(), func(hd proof.Term) proof.Term {
									return tLam("tl", c.thsTy, func(tl proof.Term) proof.Term {
										return tLam("ih", tArrs(tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), tl), tApps(G.allThOK, nePred, tl), tApps(G.allThOK, tApps(thOK, tS, mx, ox, ghx), tl)), func(ih proof.Term) proof.Term {
											return tLamPrems([]proof.Term{
												tAnd(tApps(thOK, tS, muVC, owner, gh, hd), tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), tl)),
												tAnd(tNot(tEq(natTy(), c.thTid(hd), v("tid"))), tApps(G.allThOK, nePred, tl)),
											}, func(hl []proof.Term) proof.Term {
												hh := tApps(thOKFrame, tS, muVC, mx, owner, ox, gh, ghx, v("tid"), hd, hFr,
													tAndL(tNot(tEq(natTy(), c.thTid(hd), v("tid"))), tApps(G.allThOK, nePred, tl), hl[1]),
													tAndL(tApps(thOK, tS, muVC, owner, gh, hd), tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), tl), hl[0]))
												ht := tApps(ih,
													tAndR(tApps(thOK, tS, muVC, owner, gh, hd), tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), tl), hl[0]),
													tAndR(tNot(tEq(natTy(), c.thTid(hd), v("tid"))), tApps(G.allThOK, nePred, tl), hl[1]))
												return tAndI(tApps(thOK, tS, mx, ox, ghx, hd), tApps(G.allThOK, tApps(thOK, tS, mx, ox, ghx), tl), hh, ht)
											})
										})
									})
								}), xs, hOKxs, hNexs)
						}
						thsOut := c.lApp(v("before"), mkCons(thTy(), mkTh(v("tid"), sx, lx), v("after")))
						hAllP := tApps(G.joinThOK, tApps(thOK, tS, mx, ox, ghx), v("before"), mkTh(v("tid"), sx, lx), v("after"), mapFrame(v("before"), hB, hNeB), hTOKp, mapFrame(v("after"), hA, hNeA))
						hUniqP := tApps(G.uniqRepl, v("before"), th, mkTh(v("tid"), sx, lx), v("after"), tRefl(natTy(), v("tid")), hUniqS)
						c1 := tAnd(tEq(optTy(natTy()), owner, ox), tAnd(tEq(vcTy(), muVC, mx), tEq(heapTy(), gh, ghx)))
						c2 := tAnd(tEq(optTy(natTy()), owner, mkNone(natTy())), tAnd(tEq(optTy(natTy()), ox, mkSome(natTy(), v("tid"))), tAnd(L.vcLess(muVC, mx), tEq(heapTy(), gh, ghx))))
						c3 := tAnd(tEq(optTy(natTy()), owner, mkSome(natTy(), v("tid"))), tAnd(tEq(optTy(natTy()), ox, mkNone(natTy())), tAnd(L.vcLess(muVC, mx), tEq(heapTy(), gh, ghx))))
						c4 := tAnd(tEq(optTy(natTy()), owner, mkSome(natTy(), v("tid"))), tAnd(tEq(optTy(natTy()), ox, mkSome(natTy(), v("tid"))), L.vcLess(muVC, mx)))
						hLiveP := c.orElim([]proof.Term{c1, c2, c3, c4}, tApps(G.ownerLive, ox, thsOut), hFr, func(fc int, hfc proof.Term) proof.Term {
							switch fc {
							case 0:
								ho := tAndL(tEq(optTy(natTy()), owner, ox), tAnd(tEq(vcTy(), muVC, mx), tEq(heapTy(), gh, ghx)), hfc)
								return tEqSubst(optTy(natTy()), owner, ox, func(oy proof.Term) proof.Term { return tApps(G.ownerLive, oy, thsOut) },
									tApps(G.liveRepl, owner, v("before"), th, mkTh(v("tid"), sx, lx), v("after"), tRefl(natTy(), v("tid")), hLiveS), ho)
							case 2:
								ho2 := tAndL(tEq(optTy(natTy()), ox, mkNone(natTy())), tAnd(L.vcLess(muVC, mx), tEq(heapTy(), gh, ghx)),
									tAndR(tEq(optTy(natTy()), owner, mkSome(natTy(), v("tid"))), tAnd(tEq(optTy(natTy()), ox, mkNone(natTy())), tAnd(L.vcLess(muVC, mx), tEq(heapTy(), gh, ghx))), hfc))
								return tEqSubst(optTy(natTy()), mkNone(natTy()), ox, func(oy proof.Term) proof.Term { return tApps(G.ownerLive, oy, thsOut) }, tTrueIntro(), tEqSymm(optTy(natTy()), ox, mkNone(natTy()), ho2))
							default:
								ho2 := func() proof.Term {
									if fc == 1 {
										return tAndL(tEq(optTy(natTy()), ox, mkSome(natTy(), v("tid"))), tAnd(L.vcLess(muVC, mx), tEq(heapTy(), gh, ghx)),
											tAndR(tEq(optTy(natTy()), owner, mkNone(natTy())), tAnd(tEq(optTy(natTy()), ox, mkSome(natTy(), v("tid"))), tAnd(L.vcLess(muVC, mx), tEq(heapTy(), gh, ghx))), hfc))
									}
									return tAndL(tEq(optTy(natTy()), ox, mkSome(natTy(), v("tid"))), L.vcLess(muVC, mx),
										tAndR(tEq(optTy(natTy()), owner, mkSome(natTy(), v("tid"))), tAnd(tEq(optTy(natTy()), ox, mkSome(natTy(), v("tid"))), L.vcLess(muVC, mx)), hfc))
								}()
								return tEqSubst(optTy(natTy()), mkSome(natTy(), v("tid")), ox, func(oy proof.Term) proof.Term { return tApps(G.ownerLive, oy, thsOut) },
									tApps(c.tidInMem, v("before"), mkTh(v("tid"), sx, lx), v("after")), tEqSymm(optTy(natTy()), ox, mkSome(natTy(), v("tid")), ho2))
							}
						})
						hSE := tCong(cfgTy(), stmtTy(), tLam("cx", cfgTy(), func(cx proof.Term) proof.Term {
							return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return stmtTy() }),
								tLams([]tBnd{{"s0", stmtTy()}, {"_", locTy()}, {"_", gTy()}}, func(z2 func(string) proof.Term) proof.Term { return z2("s0") }),
								c.skipS,
								tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return c.skipS }),
								tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return c.skipS }),
								cx)
						}), mkRunCfg(v("sp"), v("lp"), v("gp")), mkRunCfg(sx, lx, gx), hEqC)
						hLE := tCong(cfgTy(), locTy(), tLam("cx", cfgTy(), func(cx proof.Term) proof.Term {
							return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return locTy() }),
								tLams([]tBnd{{"_", stmtTy()}, {"l0", locTy()}, {"_", gTy()}}, func(z2 func(string) proof.Term) proof.Term { return z2("l0") }),
								v("lp"),
								tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return v("lp") }),
								tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return v("lp") }),
								cx)
						}), mkRunCfg(v("sp"), v("lp"), v("gp")), mkRunCfg(sx, lx, gx), hEqC)
						hGE2 := tCong(cfgTy(), gTy(), tLam("cx", cfgTy(), func(cx proof.Term) proof.Term {
							return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return gTy() }),
								tLams([]tBnd{{"_", stmtTy()}, {"_", locTy()}, {"g0", gTy()}}, func(z2 func(string) proof.Term) proof.Term { return z2("g0") }),
								v("gp"),
								tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return v("gp") }),
								tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return v("gp") }),
								cx)
						}), mkRunCfg(v("sp"), v("lp"), v("gp")), mkRunCfg(sx, lx, gx), hEqC)
						hThPeq := tEqTrans(thTy(), thP, mkTh(v("tid"), sx, v("lp")), mkTh(v("tid"), sx, lx),
							tCong(stmtTy(), thTy(), tLam("sy", stmtTy(), func(sy proof.Term) proof.Term { return mkTh(v("tid"), sy, v("lp")) }), v("sp"), sx, hSE),
							tCong(locTy(), thTy(), tLam("ly", locTy(), func(ly proof.Term) proof.Term { return mkTh(v("tid"), sx, ly) }), v("lp"), lx, hLE))
						hSysOut := tEqTrans(sysCfgTy(), sysP, mkSysRun(ths2, v("gp")), mkSysRun(thsOut, gx),
							tEqSymm(sysCfgTy(), mkSysRun(ths2, v("gp")), sysP, hEq2),
							tEqTrans(sysCfgTy(), mkSysRun(ths2, v("gp")), mkSysRun(thsOut, v("gp")), mkSysRun(thsOut, gx),
								tCong(thTy(), sysCfgTy(), tLam("ty", thTy(), func(ty proof.Term) proof.Term { return mkSysRun(c.lApp(v("before"), mkCons(thTy(), ty, v("after"))), v("gp")) }), thP, mkTh(v("tid"), sx, lx), hThPeq),
								tCong(gTy(), sysCfgTy(), tLam("gy", gTy(), func(gy proof.Term) proof.Term { return mkSysRun(thsOut, gy) }), v("gp"), gx, hGE2)))
						return inR(packPost(sysP, tS, mx, ox, thsOut, gx, hSysOut, hGOKp, hAllP, hUniqP, hLiveP))
					})
				})
				return tApps(stepGoalElim, tS, muVC, owner, th0, g, mkRunCfg(v("sp"), v("lp"), v("gp")), goal, hRes, k)
			})
		}))

	postH3Def := e.def("RB.Post_pres_h3",
		tPis([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"ths", c.thsTy}, {"g", gTy()}, {"sysP", sysCfgTy()},
			{"before", c.thsTy}, {"after", c.thsTy},
			{"tid", natTy()}, {"newTid", natTy()}, {"funcId", natTy()}, {"argEs", listTy(exprTy())}, {"argVs", listTy(valTy())},
			{"fn", funcTy()}, {"newH", heapTy()},
			{"s", stmtTy()}, {"sp", stmtTy()},
			{"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vcp", vcTy()}, {"childVC", vcTy()}, {"fs", listTy(frTy())},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psp", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())},
		}, func(w func(string) proof.Term) proof.Term {
			gh := tApp(tC("CoreGo.GlobalState.heap"), w("g"))
			parent := mkTh(w("tid"), w("s"), mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs")))
			child := mkTh(w("newTid"), tApp(tC("CoreGo.Func.body"), w("fn")), mkLoc(w("newH"), c.emptyDS, c.pNone, w("childVC"), c.emptyFS))
			parentP := mkTh(w("tid"), w("sp"), mkLoc(w("lh"), w("ds"), w("pan"), w("vcp"), w("fs")))
			g1 := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs"))
			gP := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("psp"), w("na"), w("obs"))
			ths1 := c.lApp(w("before"), mkCons(thTy(), parent, w("after")))
			ths2 := c.lApp(w("before"), mkCons(thTy(), parentP, mkCons(thTy(), child, w("after"))))
			return tArrs(
				tApps(G.gOK, w("tS"), w("muVC"), w("owner"), w("g")),
				tApps(G.allThOK, tApps(thOK, w("tS"), w("muVC"), w("owner"), gh), w("ths")),
				tApp(G.uniqueTid, w("ths")),
				tApps(G.ownerLive, w("owner"), w("ths")),
				tApps(tC("CoreGo.GoMatch"), w("s"), w("funcId"), w("argEs"), w("sp")),
				tApps(tC("CoreGo.FuncLookupEq"), c.p, w("funcId"), mkSome(funcTy(), w("fn"))),
				mkEvalLW(w("lh"), w("gh"), w("argEs"), mkSome(listTy(valTy()), w("argVs"))),
				tApps(tC("CoreGo.TidInEq"), w("newTid"), ths1, mkBool(false)),
				tApps(tC("CoreGo.BindParamsEq"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), w("fn")), w("argVs"), w("newH")),
				tApps(tC("CoreGo.VCTickEq"), w("vc"), w("tid"), w("vcp")),
				tApps(tC("CoreGo.NoExprListGlobalRace"), w("ps"), w("vcp"), w("tid"), w("argEs"), w("psp")),
				tApps(tC("CoreGo.VCTickEq"), w("vcp"), w("newTid"), w("childVC")),
				tEq(sysCfgTy(), mkSysRun(ths1, g1), mkSysRun(w("ths"), w("g"))),
				tEq(sysCfgTy(), mkSysRun(ths2, gP), w("sysP")),
				postGoalTy(w("sysP")))
		}),
		tLams([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"ths", c.thsTy}, {"g", gTy()}, {"sysP", sysCfgTy()},
			{"before", c.thsTy}, {"after", c.thsTy},
			{"tid", natTy()}, {"newTid", natTy()}, {"funcId", natTy()}, {"argEs", listTy(exprTy())}, {"argVs", listTy(valTy())},
			{"fn", funcTy()}, {"newH", heapTy()},
			{"s", stmtTy()}, {"sp", stmtTy()},
			{"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vcp", vcTy()}, {"childVC", vcTy()}, {"fs", listTy(frTy())},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psp", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())},
		}, func(w func(string) proof.Term) proof.Term {
			tS, muVC, owner, ths, g, sysP := w("tS"), w("muVC"), w("owner"), w("ths"), w("g"), w("sysP")
			gh := tApp(tC("CoreGo.GlobalState.heap"), g)
			goal := postGoalTy(sysP)
			pL := tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return tEq(sysCfgTy(), sysP, tApp(tC("CoreGo.SysConfig.terminated"), gx)) }))
			pR := tApp(postPred, sysP)
			inR := func(h proof.Term) proof.Term { return tOrInr(pL, pR, h) }
			parent := mkTh(w("tid"), w("s"), mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs")))
			child := mkTh(w("newTid"), tApp(tC("CoreGo.Func.body"), w("fn")), mkLoc(w("newH"), c.emptyDS, c.pNone, w("childVC"), c.emptyFS))
			parentP := mkTh(w("tid"), w("sp"), mkLoc(w("lh"), w("ds"), w("pan"), w("vcp"), w("fs")))
			g1 := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs"))
			gP := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("psp"), w("na"), w("obs"))
			ths1 := c.lApp(w("before"), mkCons(thTy(), parent, w("after")))
			ths2 := c.lApp(w("before"), mkCons(thTy(), parentP, mkCons(thTy(), child, w("after"))))
			return tLamPrems([]proof.Term{
				tApps(G.gOK, tS, muVC, owner, g),
				tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), ths),
				tApp(G.uniqueTid, ths),
				tApps(G.ownerLive, owner, ths),
				tApps(tC("CoreGo.GoMatch"), w("s"), w("funcId"), w("argEs"), w("sp")),
				tApps(tC("CoreGo.FuncLookupEq"), c.p, w("funcId"), mkSome(funcTy(), w("fn"))),
				mkEvalLW(w("lh"), w("gh"), w("argEs"), mkSome(listTy(valTy()), w("argVs"))),
				tApps(tC("CoreGo.TidInEq"), w("newTid"), ths1, mkBool(false)),
				tApps(tC("CoreGo.BindParamsEq"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), w("fn")), w("argVs"), w("newH")),
				tApps(tC("CoreGo.VCTickEq"), w("vc"), w("tid"), w("vcp")),
				tApps(tC("CoreGo.NoExprListGlobalRace"), w("ps"), w("vcp"), w("tid"), w("argEs"), w("psp")),
				tApps(tC("CoreGo.VCTickEq"), w("vcp"), w("newTid"), w("childVC")),
				tEq(sysCfgTy(), mkSysRun(ths1, g1), mkSysRun(ths, g)),
				tEq(sysCfgTy(), mkSysRun(ths2, gP), sysP),
			}, func(hp []proof.Term) proof.Term {
				hGOK, hAll, hUniq, hLive := hp[0], hp[1], hp[2], hp[3]
				prems := hp[4:12]
				hEq1, hEq2 := hp[12], hp[13]
				hThsE := c.sysRunThsEq(ths1, ths, g1, g, hEq1)
				hGE := c.sysRunGEq(ths1, ths, g1, g, hEq1)
				hAllS := tEqSubst(c.thsTy, ths, ths1, func(xs proof.Term) proof.Term { return tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), xs) }, hAll, tEqSymm(c.thsTy, ths1, ths, hThsE))
				hUniqS := tEqSubst(c.thsTy, ths, ths1, func(xs proof.Term) proof.Term { return tApp(G.uniqueTid, xs) }, hUniq, tEqSymm(c.thsTy, ths1, ths, hThsE))
				hLiveS := tEqSubst(c.thsTy, ths, ths1, func(xs proof.Term) proof.Term { return tApps(G.ownerLive, owner, xs) }, hLive, tEqSymm(c.thsTy, ths1, ths, hThsE))
				hSp := tApps(G.splitThOK, tApps(thOK, tS, muVC, owner, gh), w("before"), parent, w("after"), hAllS)
				pB := tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), w("before"))
				pT := tApps(thOK, tS, muVC, owner, gh, parent)
				pA := tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), w("after"))
				hB := tAndL(pB, tAnd(pT, pA), hSp)
				r := tAndR(pB, tAnd(pT, pA), hSp)
				hT, hA := tAndL(pT, pA, r), tAndR(pT, pA, r)
				goPs := make([]proof.Term, len(goPCIdxs))
				for k, gp := range goPCIdxs {
					goPs[k] = tApps(pcs[gp].pred, tS, muVC, owner, gh, parent)
				}
				hGoOnly := tApps(thOKGoOnly, tS, muVC, owner, gh, parent, w("funcId"), w("argEs"), w("sp"), hT, prems[0])
				return c.orElim(goPs, goal, hGoOnly, func(gk int, hPC proof.Term) proof.Term {
					pi := goPCIdxs[gk]
					s := pcs[pi]
					return unpackPC(s, tS, muVC, owner, gh, parent, goal, hPC,
						func(utid, lh, vc, fs, hThEq, hTS, hOwn, _, hLH, hFS, _ proof.Term) proof.Term {
							hStEq := c.thStmtEq(parent, mkTh(utid, s.stmt, c.mkLocF(lh, vc, fs)), hThEq)
							hGM := tEqSubst(stmtTy(), w("s"), s.stmt, func(sx proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), sx, w("funcId"), w("argEs"), w("sp")) }, prems[0], hStEq)
							sFr, sLeaf := c.seqSpine(s.stmt)
							_, la := tUnfold(sLeaf)
							expFid, expArgs, expSp := c.rw(la[0]), c.rw(la[1]), c.wrapFrames(sFr, c.skipS)
							d := pcs[outEdges[pi][0].to]
							hInv := c.goMatchSeqInvert(s.stmt, expFid, expArgs, expSp, w("funcId"), w("argEs"), w("sp"), hGM)
							hFidEq := tAndL(tEq(natTy(), w("funcId"), expFid), tAnd(tEq(listTy(exprTy()), w("argEs"), expArgs), tEq(stmtTy(), w("sp"), expSp)), hInv)
							rI := tAndR(tEq(natTy(), w("funcId"), expFid), tAnd(tEq(listTy(exprTy()), w("argEs"), expArgs), tEq(stmtTy(), w("sp"), expSp)), hInv)
							hArgsEq, hSpEq := tAndL(tEq(listTy(exprTy()), w("argEs"), expArgs), tEq(stmtTy(), w("sp"), expSp), rI), tAndR(tEq(listTy(exprTy()), w("argEs"), expArgs), tEq(stmtTy(), w("sp"), expSp), rI)
							hFnLk := tEqSubst(natTy(), w("funcId"), c.nat(9), func(fx proof.Term) proof.Term { return tApps(tC("CoreGo.FuncLookupEq"), c.p, fx, mkSome(funcTy(), w("fn"))) }, prems[1], hFidEq)
							hFnEq := tApps(L.optFnSomeInj, c.fnDef[9], w("fn"),
								tEqTrans(optTy(funcTy()), mkSome(funcTy(), c.fnDef[9]), tApps(tC("CoreGo.lookupFunc"), c.p, c.nat(9)), mkSome(funcTy(), w("fn")),
									tEqSymm(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), c.p, c.nat(9)), mkSome(funcTy(), c.fnDef[9]), c.fnLkDef[9]),
									tApps(I.funcLkToFn, c.p, c.nat(9), mkSome(funcTy(), w("fn")), hFnLk)))
							hLocEq := c.thLocEq(parent, mkTh(utid, s.stmt, c.mkLocF(lh, vc, fs)), hThEq)
							hTidEq := c.thTidEq(parent, mkTh(utid, s.stmt, c.mkLocF(lh, vc, fs)), hThEq)
							argL, _ := tDecodeList(expArgs)
							hLHUn := c.symUnpack(lh, s.facts, hLH)
							_, i28 := symFactFind(s.facts, 28)
							_, i29 := symFactFind(s.facts, 29)
							hEv0 := tApps(c.hlEvalIdent, lh, w("gh"), c.nat(28), func() proof.Term { _, a := tUnfold(argL[0]); return c.rw(a[1]) }(), c.vPtr0, hLHUn[i28])
							hEv1 := tApps(c.hlEvalIdent, lh, w("gh"), c.nat(29), func() proof.Term { _, a := tUnfold(argL[1]); return c.rw(a[1]) }(), c.vCh10, hLHUn[i29])
							hEvExp := tApps(c.evalListCons, lh, w("gh"), argL[0], mkList(exprTy(), argL[1]), c.vPtr0, mkList(valTy(), c.vCh10), hEv0,
								tApps(c.evalListCons, lh, w("gh"), argL[1], mkNil(exprTy()), c.vCh10, mkNil(valTy()), hEv1, tApps(c.evalListNil, lh, w("gh"))))
							hEvP := tEqSubst(listTy(exprTy()), w("argEs"), expArgs, func(es proof.Term) proof.Term { return tEq(optTy(listTy(valTy())), c.evL(w("lh"), w("gh"), es), mkSome(listTy(valTy()), w("argVs"))) },
								tApps(I.evalListToFn, w("lh"), w("gh"), w("argEs"), mkSome(listTy(valTy()), w("argVs")), prems[2]), hArgsEq)
							hEvP2 := tEqSubst(locTy(), mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs")), c.mkLocF(lh, vc, fs),
								func(lx proof.Term) proof.Term { return tEq(optTy(listTy(valTy())), c.evL(tApp(tC("CoreGo.LocalState.locals"), lx), w("gh"), expArgs), mkSome(listTy(valTy()), w("argVs"))) }, hEvP, hLocEq)
							hArgVs := tApps(L.optValsSomeInj, mkList(valTy(), c.vPtr0, c.vCh10), w("argVs"),
								tEqTrans(optTy(listTy(valTy())), mkSome(listTy(valTy()), mkList(valTy(), c.vPtr0, c.vCh10)), c.evL(lh, w("gh"), expArgs), mkSome(listTy(valTy()), w("argVs")),
									tEqSymm(optTy(listTy(valTy())), c.evL(lh, w("gh"), expArgs), mkSome(listTy(valTy()), mkList(valTy(), c.vPtr0, c.vCh10)), hEvExp), hEvP2))
							childH := mkList(prodTy(natTy(), valTy()), mkPair(natTy(), valTy(), c.nat(29), c.vCh10), mkPair(natTy(), valTy(), c.nat(28), c.vPtr0))
							hNewH0 := tApps(I.bindParamsFn, mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), w("fn")), w("argVs"), w("newH"), prems[4])
							hNewH1 := tEqSubst(funcTy(), w("fn"), c.fnDef[9], func(fx proof.Term) proof.Term {
								return tEq(heapTy(), tApps(tC("CoreGo.bindParams"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), fx), w("argVs")), w("newH"))
							}, hNewH0, tEqSymm(funcTy(), c.fnDef[9], w("fn"), hFnEq))
							hNewH2 := tEqSubst(listTy(valTy()), w("argVs"), mkList(valTy(), c.vPtr0, c.vCh10), func(vs proof.Term) proof.Term {
								return tEq(heapTy(), tApps(tC("CoreGo.bindParams"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), c.fnDef[9]), vs), w("newH"))
							}, hNewH1, tEqSymm(listTy(valTy()), mkList(valTy(), c.vPtr0, c.vCh10), w("argVs"), hArgVs))
							hVCP := tApps(I.vcTickToFn, w("vc"), w("tid"), w("vcp"), prems[5])
							hChVC := tApps(I.vcTickToFn, w("vcp"), w("newTid"), w("childVC"), prems[7])
							hVCeq := tCong(locTy(), vcTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return tApp(tC("CoreGo.LocalState.vc"), lx) }), mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs")), c.mkLocF(lh, vc, fs), hLocEq)
							hTSp := tEqSubst(vcTy(), L.vcTick(w("vc"), w("tid")), w("vcp"), func(vx proof.Term) proof.Term { return L.natLe(tS, L.vcGet(vx, L.nat0)) },
								tApps(L.natLeTrans, tS, L.vcGet(w("vc"), L.nat0), L.vcGet(L.vcTick(w("vc"), w("tid")), L.nat0),
									tEqSubst(vcTy(), vc, w("vc"), func(vx proof.Term) proof.Term { return L.natLe(tS, L.vcGet(vx, L.nat0)) }, hTS, tEqSymm(vcTy(), w("vc"), vc, hVCeq)),
									tApps(L.vcGetTickGe, w("vc"), w("tid"), L.nat0)), hVCP)
							hTSch := tEqSubst(vcTy(), L.vcTick(w("vcp"), w("newTid")), w("childVC"), func(vx proof.Term) proof.Term { return L.natLe(tS, L.vcGet(vx, L.nat0)) },
								tApps(L.natLeTrans, tS, L.vcGet(w("vcp"), L.nat0), L.vcGet(L.vcTick(w("vcp"), w("newTid")), L.nat0), hTSp,
									tApps(L.vcGetTickGe, w("vcp"), w("newTid"), L.nat0)), hChVC)
							hFresh := tEqTrans(boolTy(), c.tidIn(w("newTid"), ths), c.tidIn(w("newTid"), ths1), mkBool(false),
								tCong(c.thsTy, boolTy(), tLam("xs", c.thsTy, func(xs proof.Term) proof.Term { return c.tidIn(w("newTid"), xs) }), ths, ths1, tEqSymm(c.thsTy, ths1, ths, hThsE)),
								tApps(G.tidInToFn, w("newTid"), ths1, mkBool(false), prems[3]))
							hNewNeOwn := tLam("he", tEq(optTy(natTy()), owner, mkSome(natTy(), w("newTid"))), func(he proof.Term) proof.Term {
								hL1 := tEqSubst(optTy(natTy()), owner, mkSome(natTy(), w("newTid")), func(ox proof.Term) proof.Term { return tApps(G.ownerLive, ox, ths) }, hLive, he)
								hF := tEqTrans(boolTy(), mkBool(true), c.tidIn(w("newTid"), ths), mkBool(false), tEqSymm(boolTy(), c.tidIn(w("newTid"), ths), mkBool(true), hL1), hFresh)
								return tApp(L.eqBoolTNeF, hF)
							})
							hLocP := tEqTrans(locTy(), mkLoc(w("lh"), w("ds"), w("pan"), w("vcp"), w("fs")), mkLoc(lh, w("ds"), w("pan"), w("vcp"), w("fs")), c.mkLocF(lh, w("vcp"), fs),
								tCong(heapTy(), locTy(), tLam("hx", heapTy(), func(hx proof.Term) proof.Term { return mkLoc(hx, w("ds"), w("pan"), w("vcp"), w("fs")) }), w("lh"), lh,
									tCong(locTy(), heapTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return tApp(tC("CoreGo.LocalState.locals"), lx) }), mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs")), c.mkLocF(lh, vc, fs), hLocEq)),
								tEqTrans(locTy(), mkLoc(lh, w("ds"), w("pan"), w("vcp"), w("fs")), mkLoc(lh, c.emptyDS, w("pan"), w("vcp"), w("fs")), c.mkLocF(lh, w("vcp"), fs),
									tCong(listTy(defTy()), locTy(), tLam("dx", listTy(defTy()), func(dx proof.Term) proof.Term { return mkLoc(lh, dx, w("pan"), w("vcp"), w("fs")) }), w("ds"), c.emptyDS,
										tCong(locTy(), listTy(defTy()), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return tApp(tC("CoreGo.LocalState.defers"), lx) }), mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs")), c.mkLocF(lh, vc, fs), hLocEq)),
									tEqTrans(locTy(), mkLoc(lh, c.emptyDS, w("pan"), w("vcp"), w("fs")), mkLoc(lh, c.emptyDS, c.pNone, w("vcp"), w("fs")), c.mkLocF(lh, w("vcp"), fs),
										tCong(panTy(), locTy(), tLam("px", panTy(), func(px proof.Term) proof.Term { return mkLoc(lh, c.emptyDS, px, w("vcp"), w("fs")) }), w("pan"), c.pNone,
											tCong(locTy(), panTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return tApp(tC("CoreGo.LocalState.panic"), lx) }), mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs")), c.mkLocF(lh, vc, fs), hLocEq)),
										tCong(listTy(frTy()), locTy(), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return c.mkLocF(lh, w("vcp"), fx) }), w("fs"), fs,
											tCong(locTy(), listTy(frTy()), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return tApp(tC("CoreGo.LocalState.frames"), lx) }), mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs")), c.mkLocF(lh, vc, fs), hLocEq)))))
							hParentEq := tEqTrans(thTy(), parentP, mkTh(w("tid"), d.stmt, mkLoc(w("lh"), w("ds"), w("pan"), w("vcp"), w("fs"))), mkTh(w("tid"), d.stmt, c.mkLocF(lh, w("vcp"), fs)),
								tCong(stmtTy(), thTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term { return mkTh(w("tid"), sx, mkLoc(w("lh"), w("ds"), w("pan"), w("vcp"), w("fs"))) }), w("sp"), d.stmt, hSpEq),
								tCong(locTy(), thTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return mkTh(w("tid"), d.stmt, lx) }), mkLoc(w("lh"), w("ds"), w("pan"), w("vcp"), w("fs")), c.mkLocF(lh, w("vcp"), fs), hLocP))
							hChildEq := tEqTrans(thTy(), child, mkTh(w("newTid"), pcs[cons0ID].stmt, mkLoc(w("newH"), c.emptyDS, c.pNone, w("childVC"), c.emptyFS)), mkTh(w("newTid"), pcs[cons0ID].stmt, c.mkLocF(childH, w("childVC"), c.emptyFS)),
								tCong(stmtTy(), thTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term { return mkTh(w("newTid"), sx, mkLoc(w("newH"), c.emptyDS, c.pNone, w("childVC"), c.emptyFS)) }),
									tApp(tC("CoreGo.Func.body"), w("fn")), pcs[cons0ID].stmt, tCong(funcTy(), stmtTy(), tC("CoreGo.Func.body"), w("fn"), c.fnDef[9], tEqSymm(funcTy(), c.fnDef[9], w("fn"), hFnEq))),
								tCong(heapTy(), thTy(), tLam("hx", heapTy(), func(hx proof.Term) proof.Term { return mkTh(w("newTid"), pcs[cons0ID].stmt, c.mkLocF(hx, w("childVC"), c.emptyFS)) }),
									w("newH"), childH, tEqSymm(heapTy(), childH, w("newH"), hNewH2)))
							hParentNoOwn := tEqSubst(natTy(), utid, w("tid"), func(tx proof.Term) proof.Term { return tNot(tEq(optTy(natTy()), owner, mkSome(natTy(), tx))) }, hOwn, tEqSymm(natTy(), w("tid"), utid, hTidEq))
							hParPC := packPC(d, tS, muVC, owner, w("gh"), parentP, w("tid"), lh, w("vcp"), fs, hParentEq, hTSp, hParentNoOwn, proof.Term{}, hLH, hFS, tTrueIntro())
							hChPC := packPC(pcs[cons0ID], tS, muVC, owner, w("gh"), child, w("newTid"), childH, w("childVC"), c.emptyFS, hChildEq, hTSch, hNewNeOwn, proof.Term{},
								mkChildFactsPf(childH, tRefl(optTy(valTy()), mkSome(valTy(), c.vPtr0)), tRefl(optTy(valTy()), mkSome(valTy(), c.vCh10))),
								tRefl(listTy(frTy()), c.emptyFS), tTrueIntro())
							hGP := tEqTrans(gTy(), gP, g1, g,
								tCong(listTy(accTy()), gTy(), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkG(w("gh"), w("ms"), w("cs"), w("av"), px, w("na"), w("obs")) }), w("psp"), w("ps"),
									tApps(tC("T.noListRace_id_noglob"), w("ps"), w("vcp"), w("tid"), w("argEs"), w("psp"), prems[6],
										tEqSubst(listTy(exprTy()), expArgs, w("argEs"), c.noGlobL, c.mkNoGlobList(expArgs), tEqSymm(listTy(exprTy()), w("argEs"), expArgs, hArgsEq)))), hGE)
							hGHg := tCong(gTy(), heapTy(), tC("CoreGo.GlobalState.heap"), g1, g, hGE)
							hAllP := tEqSubst(heapTy(), gh, w("gh"), func(hx proof.Term) proof.Term { return tApps(G.allThOK, tApps(thOK, tS, muVC, owner, hx), ths2) },
								tApps(G.joinThOK, tApps(thOK, tS, muVC, owner, gh), w("before"), parentP, mkCons(thTy(), child, w("after")),
									hB,
									tEqSubst(heapTy(), w("gh"), gh, func(hx proof.Term) proof.Term { return tApps(thOK, tS, muVC, owner, hx, parentP) }, thOKIntro(tS, muVC, owner, w("gh"), parentP, d.idx, hParPC), hGHg),
									tAndI(tApps(thOK, tS, muVC, owner, gh, child), tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), w("after")),
										tEqSubst(heapTy(), w("gh"), gh, func(hx proof.Term) proof.Term { return tApps(thOK, tS, muVC, owner, hx, child) }, thOKIntro(tS, muVC, owner, w("gh"), child, cons0ID, hChPC), hGHg),
										hA)), tEqSymm(heapTy(), w("gh"), gh, hGHg))
							hUniqP := tApps(G.uniqSpawn, w("before"), parent, parentP, child, w("after"), hUniqS,
								tApps(G.tidInToFn, w("newTid"), ths1, mkBool(false), prems[3]), tRefl(natTy(), w("tid")))
							hLiveP := tApps(G.liveInsert, owner, w("before"), parent, parentP, child, w("after"), tRefl(natTy(), w("tid")), hLiveS)
							hGOKp := tEqSubst(gTy(), g, gP, func(gx proof.Term) proof.Term { return tApps(G.gOK, tS, muVC, owner, gx) }, hGOK, tEqSymm(gTy(), gP, g, hGP))
							return inR(packPost(sysP, tS, muVC, owner, ths2, gP, tEqSymm(sysCfgTy(), mkSysRun(ths2, gP), sysP, hEq2), hGOKp, hAllP, hUniqP, hLiveP))
						})
				})
			})
		}))

	postH4Def := e.def("RB.Post_pres_h4",
		tPis([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"ths", c.thsTy}, {"g", gTy()},
			{"before", c.thsTy}, {"after", c.thsTy}, {"tid", natTy()}, {"funcId", natTy()}, {"argEs", listTy(exprTy())},
			{"s", stmtTy()}, {"sp", stmtTy()}, {"l", locTy()}, {"g1", gTy()},
		}, func(w func(string) proof.Term) proof.Term {
			gh := tApp(tC("CoreGo.GlobalState.heap"), w("g"))
			th := mkTh(w("tid"), w("s"), w("l"))
			ths1 := c.lApp(w("before"), mkCons(thTy(), th, w("after")))
			return tArrs(
				tApps(G.allThOK, tApps(thOK, w("tS"), w("muVC"), w("owner"), gh), w("ths")),
				tApps(tC("CoreGo.GoMatch"), w("s"), w("funcId"), w("argEs"), w("sp")),
				tApps(tC("CoreGo.HasExprListGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g1")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), w("argEs")),
				tEq(sysCfgTy(), mkSysRun(ths1, w("g1")), mkSysRun(w("ths"), w("g"))),
				tFalse())
		}),
		tLams([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"ths", c.thsTy}, {"g", gTy()},
			{"before", c.thsTy}, {"after", c.thsTy}, {"tid", natTy()}, {"funcId", natTy()}, {"argEs", listTy(exprTy())},
			{"s", stmtTy()}, {"sp", stmtTy()}, {"l", locTy()}, {"g1", gTy()},
		}, func(w func(string) proof.Term) proof.Term {
			tS, muVC, owner, ths, g := w("tS"), w("muVC"), w("owner"), w("ths"), w("g")
			gh := tApp(tC("CoreGo.GlobalState.heap"), g)
			th := mkTh(w("tid"), w("s"), w("l"))
			ths1 := c.lApp(w("before"), mkCons(thTy(), th, w("after")))
			return tLamPrems([]proof.Term{
				tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), ths),
				tApps(tC("CoreGo.GoMatch"), w("s"), w("funcId"), w("argEs"), w("sp")),
				tApps(tC("CoreGo.HasExprListGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g1")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), w("argEs")),
				tEq(sysCfgTy(), mkSysRun(ths1, w("g1")), mkSysRun(ths, g)),
			}, func(hp []proof.Term) proof.Term {
				hAll, hGM0, hRace0, hEq1 := hp[0], hp[1], hp[2], hp[3]
				hThsE := c.sysRunThsEq(ths1, ths, w("g1"), g, hEq1)
				hAllS := tEqSubst(c.thsTy, ths, ths1, func(xs proof.Term) proof.Term { return tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), xs) }, hAll, tEqSymm(c.thsTy, ths1, ths, hThsE))
				hSp := tApps(G.splitThOK, tApps(thOK, tS, muVC, owner, gh), w("before"), th, w("after"), hAllS)
				pB := tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), w("before"))
				pT := tApps(thOK, tS, muVC, owner, gh, th)
				pA := tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), w("after"))
				hT := tAndL(pT, pA, tAndR(pB, tAnd(pT, pA), hSp))
				goPs := make([]proof.Term, len(goPCIdxs))
				for k, gp := range goPCIdxs {
					goPs[k] = tApps(pcs[gp].pred, tS, muVC, owner, gh, th)
				}
				hGoOnly := tApps(thOKGoOnly, tS, muVC, owner, gh, th, w("funcId"), w("argEs"), w("sp"), hT, hGM0)
				return c.orElim(goPs, tFalse(), hGoOnly, func(gk int, hPC proof.Term) proof.Term {
					pi := goPCIdxs[gk]
					s := pcs[pi]
					return unpackPC(s, tS, muVC, owner, gh, th, tFalse(), hPC,
						func(utid, lh, vc, fs, hThEq, _, _, _, _, _, _ proof.Term) proof.Term {
							hGM := tEqSubst(stmtTy(), w("s"), s.stmt, func(sx proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), sx, w("funcId"), w("argEs"), w("sp")) }, hGM0, c.thStmtEq(th, mkTh(utid, s.stmt, c.mkLocF(lh, vc, fs)), hThEq))
							sFr, sLeaf := c.seqSpine(s.stmt)
							_, la := tUnfold(sLeaf)
							expFid, expArgs, expSp := c.rw(la[0]), c.rw(la[1]), c.wrapFrames(sFr, c.skipS)
							hInv := c.goMatchSeqInvert(s.stmt, expFid, expArgs, expSp, w("funcId"), w("argEs"), w("sp"), hGM)
							hArgsEq := tAndL(tEq(listTy(exprTy()), w("argEs"), expArgs), tEq(stmtTy(), w("sp"), expSp),
								tAndR(tEq(natTy(), w("funcId"), expFid), tAnd(tEq(listTy(exprTy()), w("argEs"), expArgs), tEq(stmtTy(), w("sp"), expSp)), hInv))
							hRace := tEqSubst(listTy(exprTy()), w("argEs"), expArgs, func(es proof.Term) proof.Term {
								return tApps(tC("CoreGo.HasExprListGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g1")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), es)
							}, hRace0, hArgsEq)
							return tApps(tC("T.noHasListRace_noglob"), tApp(tC("CoreGo.GlobalState.pending"), w("g1")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), expArgs, hRace, c.mkNoGlobList(expArgs))
						})
				})
			})
		}))

	postPresInv := e.def("RB.Post_pres_inv",
		tPis([]tBnd{{"sys", sysCfgTy()}, {"sysP", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(tApp(postPred, v("sys")), tApps(tC("CoreGo.SysStep"), c.p, v("sys"), v("sysP")), postGoalTy(v("sysP")))
		}),
		tLams([]tBnd{{"sys", sysCfgTy()}, {"sysP", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			sys, sysP := v("sys"), v("sysP")
			goal := postGoalTy(sysP)
			pL := tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), sysP, tApp(tC("CoreGo.SysConfig.terminated"), g)) }))
			pR := tApp(postPred, sysP)
			inR := func(h proof.Term) proof.Term { return tOrInr(pL, pR, h) }
			return tLamPrems([]proof.Term{tApp(postPred, sys), tApps(tC("CoreGo.SysStep"), c.p, sys, sysP)}, func(hp []proof.Term) proof.Term {
				return unpackPost(sys, goal, hp[0], func(tS, muVC, owner, ths, g, hEqSys, hGOK, hAll, hUniq, hLive proof.Term) proof.Term {
					gh := tApp(tC("CoreGo.GlobalState.heap"), g)
					mot := tLams([]tBnd{{"pp", progTy()}, {"c1", sysCfgTy()}, {"c2", sysCfgTy()}}, func(w func(string) proof.Term) proof.Term {
						return tLam("_", tApps(tC("CoreGo.SysStep"), w("pp"), w("c1"), w("c2")), func(proof.Term) proof.Term {
							return tArr(tEq(progTy(), w("pp"), c.p),
								tArr(tEq(sysCfgTy(), w("c1"), mkSysRun(ths, g)),
									tArr(tEq(sysCfgTy(), w("c2"), sysP), goal)))
						})
					})
					hSys0 := tEqSubst(sysCfgTy(), sys, mkSysRun(ths, g), func(sx proof.Term) proof.Term { return tApps(tC("CoreGo.SysStep"), c.p, sx, sysP) }, hp[1], hEqSys)
					thSkipNotOwn := func(th, tid, hThPC, hStSkip proof.Term) proof.Term {
						return tApps(thSkipNotOwnDef, tS, muVC, owner, gh, th, tid, hThPC, hStSkip, tRefl(natTy(), tid))
					}
					unpackStepResTid := func(hRes, tid, tgt, s0, l0 proof.Term, body func(sx, lx, gx, mx, ox, hEqC, hGOKp, hTOKp, hFr proof.Term) proof.Term) proof.Term {
						th0 := mkTh(tid, s0, l0)
						k := tLams([]tBnd{{"sx", stmtTy()}, {"lx", locTy()}, {"gx", gTy()}, {"mx", vcTy()}, {"ox", optTy(natTy())}}, func(z func(string) proof.Term) proof.Term {
							ghx := tApp(tC("CoreGo.GlobalState.heap"), z("gx"))
							return tLamPrems([]proof.Term{
								tEq(cfgTy(), tgt, mkRunCfg(z("sx"), z("lx"), z("gx"))),
								tApps(G.gOK, tS, z("mx"), z("ox"), z("gx")),
								tApps(thOK, tS, z("mx"), z("ox"), ghx, mkTh(tid, z("sx"), z("lx"))),
								tApps(c.frameProp, owner, z("ox"), muVC, z("mx"), gh, ghx, tid),
							}, func(hq []proof.Term) proof.Term {
								return body(z("sx"), z("lx"), z("gx"), z("mx"), z("ox"), hq[0], hq[1], hq[2], hq[3])
							})
						})
						return tApps(stepGoalElim, tS, muVC, owner, th0, g, tgt, goal, hRes, k)
					}
					handlers := map[int]func(w func(string) proof.Term, prems []proof.Term) proof.Term{
						0: func(w func(string) proof.Term, prems []proof.Term) proof.Term {
							th := mkTh(w("tid"), w("s"), w("l"))
							thP := mkTh(w("tid"), w("sp"), w("lp"))
							ths1 := c.lApp(w("before"), mkCons(thTy(), th, w("after")))
							ths2 := c.lApp(w("before"), mkCons(thTy(), thP, w("after")))
							return tLamPrems([]proof.Term{
								tEq(progTy(), w("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, w("g")), mkSysRun(ths, g)),
								tEq(sysCfgTy(), mkSysRun(ths2, w("gp")), sysP),
							}, func(hs []proof.Term) proof.Term {
								hStepP := tEqSubst(progTy(), w("p"), c.p, func(px proof.Term) proof.Term { return mkStep(px, w("tid"), mkRunCfg(w("s"), w("l"), w("g")), mkRunCfg(w("sp"), w("lp"), w("gp"))) }, prems[0], hs[0])
								return tApps(postH0Def, tS, muVC, owner, ths, g, sysP, w("before"), w("after"), w("tid"), w("s"), w("sp"), w("l"), w("lp"), w("g"), w("gp"), hGOK, hAll, hUniq, hLive, hStepP, hs[1], hs[2])
							})
						},
						1: func(w func(string) proof.Term, prems []proof.Term) proof.Term {
							th := mkTh(w("tid"), w("s"), w("l"))
							ths1 := c.lApp(w("before"), mkCons(thTy(), th, w("after")))
							return tLamPrems([]proof.Term{
								tEq(progTy(), w("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, w("g")), mkSysRun(ths, g)),
								tEq(sysCfgTy(), tC("CoreGo.SysConfig.ub"), sysP),
							}, func(hs []proof.Term) proof.Term {
								hThsE := c.sysRunThsEq(ths1, ths, w("g"), g, hs[1])
								hGE := c.sysRunGEq(ths1, ths, w("g"), g, hs[1])
								hAllS := tEqSubst(c.thsTy, ths, ths1, func(xs proof.Term) proof.Term { return tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), xs) }, hAll, tEqSymm(c.thsTy, ths1, ths, hThsE))
								hSp := tApps(G.splitThOK, tApps(thOK, tS, muVC, owner, gh), w("before"), th, w("after"), hAllS)
								pB := tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), w("before"))
								pT := tApps(thOK, tS, muVC, owner, gh, th)
								pA := tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), w("after"))
								hT := tAndL(pT, pA, tAndR(pB, tAnd(pT, pA), hSp))
								hStepP := tEqSubst(progTy(), w("p"), c.p, func(px proof.Term) proof.Term { return mkStep(px, w("tid"), mkRunCfg(w("s"), w("l"), w("g")), tC("CoreGo.Config.ub")) }, prems[0], hs[0])
								hStep0 := tEqSubst(gTy(), w("g"), g, func(gx proof.Term) proof.Term { return mkStep(c.p, w("tid"), mkRunCfg(w("s"), w("l"), gx), tC("CoreGo.Config.ub")) }, hStepP, hGE)
								hRes := tApps(thOKStep, tS, muVC, owner, th, g, tC("CoreGo.Config.ub"), hGOK, hT, hStep0)
								return unpackStepResTid(hRes, w("tid"), tC("CoreGo.Config.ub"), w("s"), w("l"), func(sx, lx, gx, _, _, hEqC, _, _, _ proof.Term) proof.Term {
									return tFalseRec(goal, tApps(c.eqRunNeUB, sx, lx, gx, tEqSymm(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(sx, lx, gx), hEqC)))
								})
							})
						},
						2: func(w func(string) proof.Term, prems []proof.Term) proof.Term {
							th1 := mkTh(w("t1"), w("s1"), mkLoc(w("lh1"), w("ds1"), w("pan1"), w("vc1"), w("fs1")))
							th2 := mkTh(w("t2"), w("s2"), mkLoc(w("lh2"), w("ds2"), w("pan2"), w("vc2"), w("fs2")))
							ths1 := mkCons(thTy(), th1, mkCons(thTy(), th2, w("rest")))
							return tLamPrems([]proof.Term{
								tEq(progTy(), w("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, w("g")), mkSysRun(ths, g)),
								tEq(sysCfgTy(), mkSysRun(mkCons(thTy(), mkTh(w("t1"), w("s1p"), mkLoc(w("lh1"), w("ds1"), w("pan1"), w("syncVC"), w("fs1"))), mkCons(thTy(), mkTh(w("t2"), w("s2p"), mkLoc(w("lh2p"), w("ds2"), w("pan2"), w("syncVC"), w("fs2"))), w("rest"))), w("g")), sysP),
							}, func(hs []proof.Term) proof.Term {
								hGE := c.sysRunGEq(ths1, ths, w("g"), g, hs[1])
								hCLTy := func(gx proof.Term) proof.Term {
									return tApps(tC("CoreGo.ChanLookupEq"), tApp(tC("CoreGo.GlobalState.chans"), gx), w("addr"),
										mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), L.nat0, mkBool(false), mkNil(chEntryTy()), w("closeVC"))))
								}
								return tApps(tC("CoreGo.GlobalState.rec", tL0),
									tLam("gx", gTy(), func(gx proof.Term) proof.Term {
										return tArrs(tApps(G.gOK, tS, muVC, owner, gx), tEq(gTy(), w("g"), gx), goal)
									}),
									tLams([]tBnd{{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(gv func(string) proof.Term) proof.Term {
										gx := mkG(gv("gh"), gv("ms"), gv("cs"), gv("av"), gv("ps"), gv("na"), gv("obs"))
										return tLamPrems([]proof.Term{tApps(G.gOK, tS, muVC, owner, gx), tEq(gTy(), w("g"), gx)}, func(hp2 []proof.Term) proof.Term {
											return c.unpackGOKMk(tS, muVC, owner, gv("gh"), gv("ms"), gv("cs"), gv("av"), gv("ps"), gv("na"), gv("obs"), goal, hp2[0],
												func(_, _, _, _, _, _, _, buf, _, _, cs, _, _, _, _, _, _, _, _, _, _, hCS proof.Term) proof.Term {
													hCL := tEqSubst(gTy(), w("g"), gx, hCLTy, prems[6], hp2[1])
													hCLc := tEqSubst(chMapTy(), cs, tApp(G.chEntry, buf), func(cx proof.Term) proof.Term {
														return tApps(tC("CoreGo.ChanLookupEq"), cx, w("addr"),
															mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), L.nat0, mkBool(false), mkNil(chEntryTy()), w("closeVC"))))
													}, hCL, hCS)
													return tFalseRec(goal, tApps(c.killRend, buf, w("addr"), w("closeVC"), hCLc))
												})
										})
									}), g, hGOK, hGE)
							})
						},
						3: func(w func(string) proof.Term, prems []proof.Term) proof.Term {
							parent := mkTh(w("tid"), w("s"), mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs")))
							child := mkTh(w("newTid"), tApp(tC("CoreGo.Func.body"), w("fn")), mkLoc(w("newH"), c.emptyDS, c.pNone, w("childVC"), c.emptyFS))
							parentP := mkTh(w("tid"), w("sp"), mkLoc(w("lh"), w("ds"), w("pan"), w("vcp"), w("fs")))
							g1 := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs"))
							gP := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("psp"), w("na"), w("obs"))
							ths1 := c.lApp(w("before"), mkCons(thTy(), parent, w("after")))
							ths2 := c.lApp(w("before"), mkCons(thTy(), parentP, mkCons(thTy(), child, w("after"))))
							return tLamPrems([]proof.Term{
								tEq(progTy(), w("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, g1), mkSysRun(ths, g)),
								tEq(sysCfgTy(), mkSysRun(ths2, gP), sysP),
							}, func(hs []proof.Term) proof.Term {
								hFnLkP := tEqSubst(progTy(), w("p"), c.p, func(px proof.Term) proof.Term { return tApps(tC("CoreGo.FuncLookupEq"), px, w("funcId"), mkSome(funcTy(), w("fn"))) }, prems[1], hs[0])
								return tApps(postH3Def, tS, muVC, owner, ths, g, sysP, w("before"), w("after"),
									w("tid"), w("newTid"), w("funcId"), w("argEs"), w("argVs"), w("fn"), w("newH"), w("s"), w("sp"),
									w("lh"), w("ds"), w("pan"), w("vc"), w("vcp"), w("childVC"), w("fs"),
									w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("psp"), w("na"), w("obs"),
									hGOK, hAll, hUniq, hLive,
									prems[0], hFnLkP, prems[2], prems[3], prems[4], prems[5], prems[6], prems[7],
									hs[1], hs[2])
							})
						},
						4: func(w func(string) proof.Term, prems []proof.Term) proof.Term {
							th := mkTh(w("tid"), w("s"), w("l"))
							ths1 := c.lApp(w("before"), mkCons(thTy(), th, w("after")))
							return tLamPrems([]proof.Term{
								tEq(progTy(), w("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, w("g")), mkSysRun(ths, g)),
								tEq(sysCfgTy(), tC("CoreGo.SysConfig.ub"), sysP),
							}, func(hs []proof.Term) proof.Term {
								return tFalseRec(goal, tApps(postH4Def, tS, muVC, owner, ths, g, w("before"), w("after"), w("tid"), w("funcId"), w("argEs"), w("s"), w("sp"), w("l"), w("g"), hAll, prems[0], prems[1], hs[1]))
							})
						},
						5: func(w func(string) proof.Term, _ []proof.Term) proof.Term {
							th := mkTh(w("tid"), c.skipS, c.mkLocF(w("lh"), w("vc"), c.emptyFS))
							ths1 := c.lApp(w("before"), mkCons(thTy(), th, w("after")))
							ths2 := c.lApp(w("before"), w("after"))
							return tLamPrems([]proof.Term{
								tEq(progTy(), w("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, w("g")), mkSysRun(ths, g)),
								tEq(sysCfgTy(), mkSysRun(ths2, w("g")), sysP),
							}, func(hs []proof.Term) proof.Term {
								hThsE := c.sysRunThsEq(ths1, ths, w("g"), g, hs[1])
								hGE := c.sysRunGEq(ths1, ths, w("g"), g, hs[1])
								hAllS := tEqSubst(c.thsTy, ths, ths1, func(xs proof.Term) proof.Term { return tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), xs) }, hAll, tEqSymm(c.thsTy, ths1, ths, hThsE))
								hUniqS := tEqSubst(c.thsTy, ths, ths1, func(xs proof.Term) proof.Term { return tApp(G.uniqueTid, xs) }, hUniq, tEqSymm(c.thsTy, ths1, ths, hThsE))
								hLiveS := tEqSubst(c.thsTy, ths, ths1, func(xs proof.Term) proof.Term { return tApps(G.ownerLive, owner, xs) }, hLive, tEqSymm(c.thsTy, ths1, ths, hThsE))
								hSp := tApps(G.splitThOK, tApps(thOK, tS, muVC, owner, gh), w("before"), th, w("after"), hAllS)
								pB := tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), w("before"))
								pT := tApps(thOK, tS, muVC, owner, gh, th)
								pA := tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), w("after"))
								hB := tAndL(pB, tAnd(pT, pA), hSp)
								r := tAndR(pB, tAnd(pT, pA), hSp)
								hT, hA := tAndL(pT, pA, r), tAndR(pT, pA, r)
								hNotOwn := thSkipNotOwn(th, w("tid"), hT, tRefl(stmtTy(), c.skipS))
								hLiveP := tApps(tC("Option.rec", tL0), natTy(),
									tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term {
										return tArrs(tNot(tEq(optTy(natTy()), ox, mkSome(natTy(), w("tid")))), tApps(G.ownerLive, ox, ths1), tApps(G.ownerLive, ox, ths2))
									}),
									tLamPrems([]proof.Term{tNot(tEq(optTy(natTy()), mkNone(natTy()), mkSome(natTy(), w("tid")))), tTrue()}, func([]proof.Term) proof.Term { return tTrueIntro() }),
									tLam("o", natTy(), func(o proof.Term) proof.Term {
										return tLamPrems([]proof.Term{tNot(tEq(optTy(natTy()), mkSome(natTy(), o), mkSome(natTy(), w("tid")))), tApps(G.ownerLive, mkSome(natTy(), o), ths1)}, func(hl []proof.Term) proof.Term {
											return tApps(G.liveDrop, mkSome(natTy(), o), w("before"), th, w("after"), hl[0], hl[1])
										})
									}), owner, hNotOwn, hLiveS)
								hAllP := tApps(G.joinThDrop, tApps(thOK, tS, muVC, owner, gh), w("before"), w("after"), hB, hA)
								hUniqP := tApps(G.uniqDrop, w("before"), th, w("after"), hUniqS)
								hSysOut := tEqTrans(sysCfgTy(), sysP, mkSysRun(ths2, w("g")), mkSysRun(ths2, g),
									tEqSymm(sysCfgTy(), mkSysRun(ths2, w("g")), sysP, hs[2]),
									tCong(gTy(), sysCfgTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return mkSysRun(ths2, gx) }), w("g"), g, hGE))
								return inR(packPost(sysP, tS, muVC, owner, ths2, g, hSysOut, hGOK, hAllP, hUniqP, hLiveP))
							})
						},
						6: func(w func(string) proof.Term, prems []proof.Term) proof.Term {
							th := mkTh(w("tid"), w("s"), w("l"))
							ths1 := c.lApp(w("before"), mkCons(thTy(), th, w("after")))
							tgt := tApps(tC("CoreGo.Config.returned"), w("rv"), w("gp"))
							return tLamPrems([]proof.Term{
								tEq(progTy(), w("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, w("g")), mkSysRun(ths, g)),
								tEq(sysCfgTy(), mkSysRun(c.lApp(w("before"), w("after")), w("gp")), sysP),
							}, func(hs []proof.Term) proof.Term {
								hThsE := c.sysRunThsEq(ths1, ths, w("g"), g, hs[1])
								hGE := c.sysRunGEq(ths1, ths, w("g"), g, hs[1])
								hAllS := tEqSubst(c.thsTy, ths, ths1, func(xs proof.Term) proof.Term { return tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), xs) }, hAll, tEqSymm(c.thsTy, ths1, ths, hThsE))
								hSp := tApps(G.splitThOK, tApps(thOK, tS, muVC, owner, gh), w("before"), th, w("after"), hAllS)
								pB := tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), w("before"))
								pT := tApps(thOK, tS, muVC, owner, gh, th)
								pA := tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), w("after"))
								hT := tAndL(pT, pA, tAndR(pB, tAnd(pT, pA), hSp))
								hStepP := tEqSubst(progTy(), w("p"), c.p, func(px proof.Term) proof.Term { return mkStep(px, w("tid"), mkRunCfg(w("s"), w("l"), w("g")), tgt) }, prems[0], hs[0])
								hStep0 := tEqSubst(gTy(), w("g"), g, func(gx proof.Term) proof.Term { return mkStep(c.p, w("tid"), mkRunCfg(w("s"), w("l"), gx), tgt) }, hStepP, hGE)
								hRes := tApps(thOKStep, tS, muVC, owner, th, g, tgt, hGOK, hT, hStep0)
								return unpackStepResTid(hRes, w("tid"), tgt, w("s"), w("l"), func(sx, lx, gx, _, _, hEqC, _, _, _ proof.Term) proof.Term {
									return tFalseRec(goal, tApps(c.eqRunNeRet, sx, lx, gx, w("rv"), w("gp"), tEqSymm(cfgTy(), tgt, mkRunCfg(sx, lx, gx), hEqC)))
								})
							})
						},
						7: func(w func(string) proof.Term, prems []proof.Term) proof.Term {
							th := mkTh(w("tid"), w("s"), w("l"))
							ths1 := c.lApp(w("before"), mkCons(thTy(), th, w("after")))
							tgt := tApps(tC("CoreGo.Config.panicked"), w("pv"), w("gp"))
							return tLamPrems([]proof.Term{
								tEq(progTy(), w("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, w("g")), mkSysRun(ths, g)),
								tEq(sysCfgTy(), tApps(tC("CoreGo.SysConfig.panicked"), w("pv"), w("gp")), sysP),
							}, func(hs []proof.Term) proof.Term {
								hThsE := c.sysRunThsEq(ths1, ths, w("g"), g, hs[1])
								hGE := c.sysRunGEq(ths1, ths, w("g"), g, hs[1])
								hAllS := tEqSubst(c.thsTy, ths, ths1, func(xs proof.Term) proof.Term { return tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), xs) }, hAll, tEqSymm(c.thsTy, ths1, ths, hThsE))
								hSp := tApps(G.splitThOK, tApps(thOK, tS, muVC, owner, gh), w("before"), th, w("after"), hAllS)
								pB := tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), w("before"))
								pT := tApps(thOK, tS, muVC, owner, gh, th)
								pA := tApps(G.allThOK, tApps(thOK, tS, muVC, owner, gh), w("after"))
								hT := tAndL(pT, pA, tAndR(pB, tAnd(pT, pA), hSp))
								hStepP := tEqSubst(progTy(), w("p"), c.p, func(px proof.Term) proof.Term { return mkStep(px, w("tid"), mkRunCfg(w("s"), w("l"), w("g")), tgt) }, prems[0], hs[0])
								hStep0 := tEqSubst(gTy(), w("g"), g, func(gx proof.Term) proof.Term { return mkStep(c.p, w("tid"), mkRunCfg(w("s"), w("l"), gx), tgt) }, hStepP, hGE)
								hRes := tApps(thOKStep, tS, muVC, owner, th, g, tgt, hGOK, hT, hStep0)
								return unpackStepResTid(hRes, w("tid"), tgt, w("s"), w("l"), func(sx, lx, gx, _, _, hEqC, _, _, _ proof.Term) proof.Term {
									return tFalseRec(goal, tApps(c.eqRunNePan, sx, lx, gx, w("pv"), w("gp"), tEqSymm(cfgTy(), tgt, mkRunCfg(sx, lx, gx), hEqC)))
								})
							})
						},
						8: func(w func(string) proof.Term, _ []proof.Term) proof.Term {
							return tLamPrems([]proof.Term{
								tEq(progTy(), w("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(mkNil(thTy()), w("g")), mkSysRun(ths, g)),
								tEq(sysCfgTy(), tApp(tC("CoreGo.SysConfig.terminated"), w("g")), sysP),
							}, func(hs []proof.Term) proof.Term {
								return tOrInl(pL, pR, tExI(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return tEq(sysCfgTy(), sysP, tApp(tC("CoreGo.SysConfig.terminated"), gx)) }),
									w("g"), tEqSymm(sysCfgTy(), tApp(tC("CoreGo.SysConfig.terminated"), w("g")), sysP, hs[2])))
							})
						},
					}
					return tApps(tBuildSysStepRec(mot, handlers, c.p, mkSysRun(ths, g), sysP, hSys0), tRefl(progTy(), c.p), tRefl(sysCfgTy(), mkSysRun(ths, g)), tRefl(sysCfgTy(), sysP))
				})
			})
		}))

	// ---- 7. RB.Inv_pres & RB.Inv_safe ----
	invPres := e.def("RB.Inv_pres",
		tPis([]tBnd{{"sys", sysCfgTy()}, {"sysP", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(tApp(invPred, v("sys")), tApps(tC("CoreGo.SysStep"), c.p, v("sys"), v("sysP")), tApp(invPred, v("sysP")))
		}),
		tLams([]tBnd{{"sys", sysCfgTy()}, {"sysP", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			sys, sysP := v("sys"), v("sysP")
			goal := tApp(invPred, sysP)
			pT := tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), sys, tApp(tC("CoreGo.SysConfig.terminated"), g)) }))
			pPr := tApp(prePred, sys)
			pPo := tApp(postPred, sys)
			pTp := tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), sysP, tApp(tC("CoreGo.SysConfig.terminated"), g)) }))
			pPrp := tApp(prePred, sysP)
			pPop := tApp(postPred, sysP)
			return tLamPrems([]proof.Term{tApp(invPred, sys), tApps(tC("CoreGo.SysStep"), c.p, sys, sysP)}, func(hp []proof.Term) proof.Term {
				return tOrRec(pT, tOr(pPr, pPo), goal,
					// terminated cannot take SysStep!
					tLam("ht", pT, func(ht proof.Term) proof.Term {
						return tExE(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), sys, tApp(tC("CoreGo.SysConfig.terminated"), g)) }), goal, ht,
							tLam("g", gTy(), func(g proof.Term) proof.Term {
								return tLam("he", tEq(sysCfgTy(), sys, tApp(tC("CoreGo.SysConfig.terminated"), g)), func(he proof.Term) proof.Term {
									hSt := tEqSubst(sysCfgTy(), sys, tApp(tC("CoreGo.SysConfig.terminated"), g), func(sx proof.Term) proof.Term { return tApps(tC("CoreGo.SysStep"), c.p, sx, sysP) }, hp[1], he)
									isRun := func(sx proof.Term) proof.Term {
										return tApps(tC("CoreGo.SysConfig.rec", tL1), tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return tProp }),
											tLam("_", tC("CoreGo.SysState"), func(proof.Term) proof.Term { return tTrue() }),
											tFalse(),
											tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }),
											tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return tFalse() }),
											sx)
									}
									mot := tLams([]tBnd{{"pp", progTy()}, {"c1", sysCfgTy()}, {"c2", sysCfgTy()}}, func(w func(string) proof.Term) proof.Term {
										return tLam("_", tApps(tC("CoreGo.SysStep"), w("pp"), w("c1"), w("c2")), func(proof.Term) proof.Term {
											return tArr(tEq(sysCfgTy(), w("c1"), tApp(tC("CoreGo.SysConfig.terminated"), g)), tFalse())
										})
									})
									kill := func(w func(string) proof.Term, _ []proof.Term, c1 proof.Term) proof.Term {
										return tLam("hx", tEq(sysCfgTy(), c1, tApp(tC("CoreGo.SysConfig.terminated"), g)), func(hx proof.Term) proof.Term {
											return tEqSubst(sysCfgTy(), c1, tApp(tC("CoreGo.SysConfig.terminated"), g), isRun, tTrueIntro(), hx)
										})
									}
									hs := map[int]func(w func(string) proof.Term, prems []proof.Term) proof.Term{
										0: func(w func(string) proof.Term, _ []proof.Term) proof.Term {
											return kill(w, nil, mkSysRun(c.lApp(w("before"), mkCons(thTy(), mkTh(w("tid"), w("s"), w("l")), w("after"))), w("g")))
										},
										1: func(w func(string) proof.Term, _ []proof.Term) proof.Term {
											return kill(w, nil, mkSysRun(c.lApp(w("before"), mkCons(thTy(), mkTh(w("tid"), w("s"), w("l")), w("after"))), w("g")))
										},
										2: func(w func(string) proof.Term, _ []proof.Term) proof.Term {
											return kill(w, nil, mkSysRun(mkCons(thTy(), mkTh(w("t1"), w("s1"), mkLoc(w("lh1"), w("ds1"), w("pan1"), w("vc1"), w("fs1"))), mkCons(thTy(), mkTh(w("t2"), w("s2"), mkLoc(w("lh2"), w("ds2"), w("pan2"), w("vc2"), w("fs2"))), w("rest"))), w("g")))
										},
										3: func(w func(string) proof.Term, _ []proof.Term) proof.Term {
											return kill(w, nil, mkSysRun(c.lApp(w("before"), mkCons(thTy(), mkTh(w("tid"), w("s"), mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs"))), w("after"))), mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs"))))
										},
										4: func(w func(string) proof.Term, _ []proof.Term) proof.Term {
											return kill(w, nil, mkSysRun(c.lApp(w("before"), mkCons(thTy(), mkTh(w("tid"), w("s"), w("l")), w("after"))), w("g")))
										},
										5: func(w func(string) proof.Term, _ []proof.Term) proof.Term {
											return kill(w, nil, mkSysRun(c.lApp(w("before"), mkCons(thTy(), mkTh(w("tid"), c.skipS, c.mkLocF(w("lh"), w("vc"), c.emptyFS)), w("after"))), w("g")))
										},
										6: func(w func(string) proof.Term, _ []proof.Term) proof.Term {
											return kill(w, nil, mkSysRun(c.lApp(w("before"), mkCons(thTy(), mkTh(w("tid"), w("s"), w("l")), w("after"))), w("g")))
										},
										7: func(w func(string) proof.Term, _ []proof.Term) proof.Term {
											return kill(w, nil, mkSysRun(c.lApp(w("before"), mkCons(thTy(), mkTh(w("tid"), w("s"), w("l")), w("after"))), w("g")))
										},
										8: func(w func(string) proof.Term, _ []proof.Term) proof.Term {
											return kill(w, nil, mkSysRun(mkNil(thTy()), w("g")))
										},
									}
									return tFalseRec(goal, tApp(tBuildSysStepRec(mot, hs, c.p, tApp(tC("CoreGo.SysConfig.terminated"), g), sysP, hSt), tRefl(sysCfgTy(), tApp(tC("CoreGo.SysConfig.terminated"), g))))
								})
							}))
					}),
					tLam("hpp", tOr(pPr, pPo), func(hpp proof.Term) proof.Term {
						return tOrRec(pPr, pPo, goal,
							tLam("hpre", pPr, func(hpre proof.Term) proof.Term {
								return tOrInr(pTp, tOr(pPrp, pPop), buildPrePres(tOr(pPrp, pPop), sys, sysP, hpre, hp[1]))
							}),
							tLam("hpost", pPo, func(hpost proof.Term) proof.Term {
								hr := tApps(postPresInv, sys, sysP, hpost, hp[1])
								return tOrRec(pTp, pPop, goal,
									tLam("htp", pTp, func(htp proof.Term) proof.Term { return tOrInl(pTp, tOr(pPrp, pPop), htp) }),
									tLam("hpop", pPop, func(hpop proof.Term) proof.Term { return tOrInr(pTp, tOr(pPrp, pPop), tOrInr(pPrp, pPop, hpop)) }),
									hr)
							}), hpp)
					}), hp[0])
			})
		}))

	// ---- 8. RB.Inv_safe : Inv sys -> sys ≠ ub ∧ ∀ pv g, sys ≠ panicked pv g ----
	safePred := func(sys proof.Term) proof.Term {
		return tAnd(tNot(tEq(sysCfgTy(), sys, tC("CoreGo.SysConfig.ub"))),
			tPis([]tBnd{{"pv", valTy()}, {"g", gTy()}}, func(w func(string) proof.Term) proof.Term {
				return tNot(tEq(sysCfgTy(), sys, tApps(tC("CoreGo.SysConfig.panicked"), w("pv"), w("g"))))
			}))
	}
	invSafe := e.def("RB.Inv_safe",
		tPi("sys", sysCfgTy(), func(sys proof.Term) proof.Term { return tArr(tApp(invPred, sys), safePred(sys)) }),
		tLam("sys", sysCfgTy(), func(sys proof.Term) proof.Term {
			goal := safePred(sys)
			pT := tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), sys, tApp(tC("CoreGo.SysConfig.terminated"), g)) }))
			pPr := tApp(prePred, sys)
			pPo := tApp(postPred, sys)
			mkSafeRun := func(ths, g, heq proof.Term) proof.Term {
				return tAndI(tNot(tEq(sysCfgTy(), sys, tC("CoreGo.SysConfig.ub"))),
					tPis([]tBnd{{"pv", valTy()}, {"gx", gTy()}}, func(w func(string) proof.Term) proof.Term {
						return tNot(tEq(sysCfgTy(), sys, tApps(tC("CoreGo.SysConfig.panicked"), w("pv"), w("gx"))))
					}),
					tLam("hu", tEq(sysCfgTy(), sys, tC("CoreGo.SysConfig.ub")), func(hu proof.Term) proof.Term {
						return c.sysRunNeUB(ths, g, tEqTrans(sysCfgTy(), mkSysRun(ths, g), sys, tC("CoreGo.SysConfig.ub"), tEqSymm(sysCfgTy(), sys, mkSysRun(ths, g), heq), hu))
					}),
					tLams([]tBnd{{"pv", valTy()}, {"gx", gTy()}}, func(w func(string) proof.Term) proof.Term {
						return tLam("hp", tEq(sysCfgTy(), sys, tApps(tC("CoreGo.SysConfig.panicked"), w("pv"), w("gx"))), func(hp proof.Term) proof.Term {
							return c.sysRunNePan(ths, g, w("pv"), w("gx"), tEqTrans(sysCfgTy(), mkSysRun(ths, g), sys, tApps(tC("CoreGo.SysConfig.panicked"), w("pv"), w("gx")), tEqSymm(sysCfgTy(), sys, mkSysRun(ths, g), heq), hp))
						})
					}))
			}
			return tLam("hinv", tApp(invPred, sys), func(hinv proof.Term) proof.Term {
				return tOrRec(pT, tOr(pPr, pPo), goal,
					tLam("ht", pT, func(ht proof.Term) proof.Term {
						return tExE(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), sys, tApp(tC("CoreGo.SysConfig.terminated"), g)) }), goal, ht,
							tLam("g", gTy(), func(g proof.Term) proof.Term {
								return tLam("he", tEq(sysCfgTy(), sys, tApp(tC("CoreGo.SysConfig.terminated"), g)), func(he proof.Term) proof.Term {
									return tAndI(tNot(tEq(sysCfgTy(), sys, tC("CoreGo.SysConfig.ub"))),
										tPis([]tBnd{{"pv", valTy()}, {"gx", gTy()}}, func(w func(string) proof.Term) proof.Term {
											return tNot(tEq(sysCfgTy(), sys, tApps(tC("CoreGo.SysConfig.panicked"), w("pv"), w("gx"))))
										}),
										tLam("hu", tEq(sysCfgTy(), sys, tC("CoreGo.SysConfig.ub")), func(hu proof.Term) proof.Term {
											return c.sysTermNeUB(g, tEqTrans(sysCfgTy(), tApp(tC("CoreGo.SysConfig.terminated"), g), sys, tC("CoreGo.SysConfig.ub"), tEqSymm(sysCfgTy(), sys, tApp(tC("CoreGo.SysConfig.terminated"), g), he), hu))
										}),
										tLams([]tBnd{{"pv", valTy()}, {"gx", gTy()}}, func(w func(string) proof.Term) proof.Term {
											return tLam("hp", tEq(sysCfgTy(), sys, tApps(tC("CoreGo.SysConfig.panicked"), w("pv"), w("gx"))), func(hp proof.Term) proof.Term {
												return c.sysTermNePan(g, w("pv"), w("gx"), tEqTrans(sysCfgTy(), tApp(tC("CoreGo.SysConfig.terminated"), g), sys, tApps(tC("CoreGo.SysConfig.panicked"), w("pv"), w("gx")), tEqSymm(sysCfgTy(), sys, tApp(tC("CoreGo.SysConfig.terminated"), g), he), hp))
											})
										}))
								})
							}))
					}),
					tLam("hpp", tOr(pPr, pPo), func(hpp proof.Term) proof.Term {
						return tOrRec(pPr, pPo, goal,
							tLam("hpre", pPr, func(hpre proof.Term) proof.Term {
								hr := tApp(tApp(preIsRunning, sys), hpre)
								return tExE(c.thsTy, tLam("ths", c.thsTy, func(ths proof.Term) proof.Term {
									return tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term {
										return tEq(sysCfgTy(), sys, mkSysRun(ths, g))
									}))
								}), goal, hr, tLam("ths", c.thsTy, func(ths proof.Term) proof.Term {
									return tLam("hg", tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term {
										return tEq(sysCfgTy(), sys, mkSysRun(ths, g))
									})), func(hg proof.Term) proof.Term {
										return tExE(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term {
											return tEq(sysCfgTy(), sys, mkSysRun(ths, g))
										}), goal, hg, tLam("g", gTy(), func(g proof.Term) proof.Term {
											return tLam("heq", tEq(sysCfgTy(), sys, mkSysRun(ths, g)), func(heq proof.Term) proof.Term {
												return mkSafeRun(ths, g, heq)
											})
										}))
									})
								}))
							}),
							tLam("hpost", pPo, func(hpost proof.Term) proof.Term {
								return unpackPost(sys, goal, hpost, func(_, _, _, ths, g, heq, _, _, _, _ proof.Term) proof.Term {
									return mkSafeRun(ths, g, heq)
								})
							}), hpp)
					}), hinv)
			})
		}))

	// ---- 9. Final Theorem: VerifyRingBufSafety ----
	initSys := tApps(tC("CoreGo.InitSysConfig"), c.p, c.nat(entryID))
	prfBody := tLam("tr", tC("CoreGo.InfTrace"), func(tr proof.Term) proof.Term {
		return tLam("hval", tApps(tC("CoreGo.ValidInfTrace"), c.p, tr), func(hval proof.Term) proof.Term {
			return tLam("hinit", tEq(sysCfgTy(), tApp(tr, L.nat0), initSys), func(hinit proof.Term) proof.Term {
				return tLam("n", natTy(), func(n proof.Term) proof.Term {
					hInv0 := tEqSubst(sysCfgTy(), initSys, tApp(tr, L.nat0), func(sx proof.Term) proof.Term { return tApp(invPred, sx) },
						tOrInr(tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), initSys, tApp(tC("CoreGo.SysConfig.terminated"), g)) })),
							tOr(tApp(prePred, initSys), tApp(postPred, initSys)),
							tOrInl(tApp(prePred, initSys), tApp(postPred, initSys), initPf)),
						tEqSymm(sysCfgTy(), tApp(tr, L.nat0), initSys, hinit))
					hInvN := tApps(tC("Nat.rec", tL0),
						tLam("k", natTy(), func(k proof.Term) proof.Term { return tApp(invPred, tApp(tr, k)) }),
						hInv0,
						tLam("k", natTy(), func(k proof.Term) proof.Term {
							return tLam("ih", tApp(invPred, tApp(tr, k)), func(ih proof.Term) proof.Term {
								c1, c2 := tApp(tr, k), tApp(tr, tApp(tC("Nat.succ"), k))
								return tOrRec(tApps(tC("CoreGo.SysStep"), c.p, c1, c2), tEq(sysCfgTy(), c1, c2), tApp(invPred, c2),
									tLam("hs", tApps(tC("CoreGo.SysStep"), c.p, c1, c2), func(hs proof.Term) proof.Term {
										return tApps(invPres, c1, c2, ih, hs)
									}),
									tLam("he", tEq(sysCfgTy(), c1, c2), func(he proof.Term) proof.Term {
										return tEqSubst(sysCfgTy(), c1, c2, func(sx proof.Term) proof.Term { return tApp(invPred, sx) }, ih, he)
									}),
									tApp(hval, k))
							})
						}), n)
					return tApps(invSafe, tApp(tr, n), hInvN)
				})
			})
		})
	})
	// Keep the outer LetIn wrapper from `buildObligationProp` (kernel ζ-reduces identically).
	e.b.AddTheorem("VerifyRingBufSafety", prop, prfBody)
	return nil
}
