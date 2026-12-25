//go:build verify

package ringbuf

import "github.com/mtaufen/go-verify/proof"

func (e *tEnv) buildRingBufInvLibPart2(L *rbVCLib, I *rbInvLib) {
	emptyDS := mkNil(defTy())
	pNone := tC("CoreGo.PanicState.none")
	isOptNone := func(elemTy, o proof.Term) proof.Term {
		return tApps(tC("Option.rec", tL1), elemTy, tLam("_", optTy(elemTy), func(proof.Term) proof.Term { return tProp }), tTrue(), tLam("_", elemTy, func(proof.Term) proof.Term { return tFalse() }), o)
	}
	noGlob := func(ex proof.Term) proof.Term { return tApp(tC("T.NoGlobExpr"), ex) }
	noGlobL := func(es proof.Term) proof.Term { return tApp(tC("T.NoGlobList"), es) }
	noHasRace := func(ps, vc, tid, ex, hr, hng proof.Term) proof.Term { return tApps(tC("T.noHasExprRace_noglob"), ps, vc, tid, ex, hr, hng) }
	noRaceId := func(ps, vc, tid, ex, ps2, hn, hng proof.Term) proof.Term { return tApps(tC("T.noExprRace_id_noglob"), ps, vc, tid, ex, ps2, hn, hng) }
	noHasListRace := func(ps, vc, tid, es, hr, hng proof.Term) proof.Term { return tApps(tC("T.noHasListRace_noglob"), ps, vc, tid, es, hr, hng) }
	noListRaceId := func(ps, vc, tid, es, ps2, hn, hng proof.Term) proof.Term { return tApps(tC("T.noListRace_id_noglob"), ps, vc, tid, es, ps2, hn, hng) }
	defMot := func(name string, tag int, body func(p, tid proof.Term, sa []proof.Term, l, g, c2 proof.Term) proof.Term) proof.Term {
		motTy := tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"c1", cfgTy()}, {"c2", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
			return tArr(mkStep(w("p"), w("tid"), w("c1"), w("c2")), tProp)
		})
		return e.def(name, motTy, tStepMotStmt(tag, body))
	}
	noRaceEq := func(ps, vc, tid, addr, k proof.Term) proof.Term {
		return tPis([]tBnd{{"vcx", vcTy()}, {"tm", natTy()}, {"res", boolTy()}}, func(w func(string) proof.Term) proof.Term {
			return tArr(L.vcLess(vc, w("vcx")),
				tArr(tApps(tC("CoreGo.HasRaceEq"), ps, w("vcx"), mkAcc(tid, addr, k, w("tm")), w("res")),
					tEq(boolTy(), w("res"), mkBool(false))))
		})
	}
	stdGBnds := func(extra ...tBnd) []tBnd {
		bs := []tBnd{{"p", progTy()}, {"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}
		bs = append(bs, extra...)
		bs = append(bs, tBnd{"c2", cfgTy()})
		return bs
	}
	mkStdG := func(v func(string) proof.Term) proof.Term {
		return mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
	}
	mkStdL := func(v func(string) proof.Term) proof.Term { return I.mkLocFree(v("lh"), v("vc"), v("fs")) }
	mkStdCfg := func(v func(string) proof.Term, st proof.Term) proof.Term { return mkRunCfg(st, mkStdL(v), mkStdG(v)) }

	// 13. RB.inv_writeField (Steps 76, 77, 78, 79)
	{
		wfPost := e.def("RB.wf_post", tArrs(natTy(), exprTy(), natTy(), exprTy(), locTy(), gTy(), cfgTy(), tProp),
			tLams([]tBnd{{"tt", natTy()}, {"base", exprTy()}, {"field", natTy()}, {"rhs", exprTy()}, {"ll", locTy()}, {"gg", gTy()}, {"cc2", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
				return rbLocUnpack(w("ll"), func(lh, ds, pan, vc, fs proof.Term) proof.Term {
					return rbGUnpack(w("gg"), func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
						return tPis([]tBnd{{"ba", natTy()}, {"val", valTy()}}, func(u func(string) proof.Term) proof.Term {
							addr := tApps(tC("Nat.add"), u("ba"), w("field"))
							vc2 := L.vcTick(vc, w("tt"))
							return tArrs(noGlob(w("base")), noGlob(w("rhs")),
								tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, w("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba")))),
								tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, w("rhs")), mkSome(valTy(), u("val"))),
								noRaceEq(ps, vc, w("tt"), addr, tC("CoreGo.AccessKind.write")),
								tEq(cfgTy(), w("cc2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
									mkLoc(lh, ds, pan, vc2, fs),
									mkG(tApps(tC("CoreGo.heapWrite"), gh, addr, u("val")), ms, cs, av, mkCons(accTy(), mkAcc(w("tt"), addr, tC("CoreGo.AccessKind.write"), L.vcGet(vc2, w("tt"))), ps), na, obs))))
						})
					})
				})
			}))
		mot := defMot("RB.mot_writeField", 2, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
				8: func(la, _ []proof.Term) proof.Term { return tApps(wfPost, tt, la[0], la[1], sa[1], ll, gg, cc2) },
			}, sa[0])
		})
		hs := map[int]tStepMinorHandler{
			76: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLams([]tBnd{{"ba", natTy()}, {"val2", valTy()}}, func(u func(string) proof.Term) proof.Term {
					addr := tApps(tC("Nat.add"), u("ba"), vv("field"))
					vc2 := L.vcTick(vv("vc"), vv("tid"))
					return tLamPrems([]proof.Term{
						noGlob(vv("base")), noGlob(vv("rhs")),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba")))),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("rhs")), mkSome(valTy(), u("val2"))),
						noRaceEq(vv("ps"), vv("vc"), vv("tid"), addr, tC("CoreGo.AccessKind.write")),
					}, func(h []proof.Term) proof.Term {
						hvt := tEqSymm(vcTy(), vc2, vv("vc'"), tApps(I.vcTickToFn, vv("vc"), vv("tid"), vv("vc'"), ps[0]))
						htm := tEqTrans(natTy(), vv("tm"), L.vcGet(vv("vc'"), vv("tid")), L.vcGet(vc2, vv("tid")),
							tEqSymm(natTy(), L.vcGet(vv("vc'"), vv("tid")), vv("tm"), tApps(I.vcGetToFn, vv("vc'"), vv("tid"), vv("tm"), ps[1])),
							tCong(vcTy(), natTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return L.vcGet(x, vv("tid")) }), vv("vc'"), vc2, hvt))
						hp1 := noRaceId(vv("ps"), vv("vc'"), vv("tid"), vv("base"), vv("psB"), ps[2], h[0])
						hp2 := noRaceId(vv("psB"), vv("vc'"), vv("tid"), vv("rhs"), vv("psR"), ps[3], h[1])
						hpR := tEqTrans(listTy(accTy()), vv("psR"), vv("psB"), vv("ps"), hp2, hp1)
						evB := tApps(I.evalToFn, vv("lh"), vv("gh"), vv("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), vv("bAddr"))), ps[4])
						eqBA := tApps(L.valPtrInj, vv("bAddr"), u("ba"), tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.ptr"), vv("bAddr")), tApp(tC("CoreGo.Val.ptr"), u("ba")),
							tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), vv("bAddr"))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba"))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), vv("bAddr"))), evB), h[2])))
						eqAd := tEqTrans(natTy(), vv("addr"), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), addr,
							tEqSymm(natTy(), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), vv("addr"), tApps(I.natAddToFn, vv("bAddr"), vv("field"), vv("addr"), ps[5])),
							tCong(natTy(), natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tApps(tC("Nat.add"), x, vv("field")) }), vv("bAddr"), u("ba"), eqBA))
						evR := tApps(I.evalToFn, vv("lh"), vv("gh"), vv("rhs"), mkSome(valTy(), vv("val")), ps[7])
						eqVal := tApps(L.optValSomeInj, vv("val"), u("val2"),
							tEqTrans(optTy(valTy()), mkSome(valTy(), vv("val")), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("rhs")), mkSome(valTy(), u("val2")),
								tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("rhs")), mkSome(valTy(), vv("val")), evR), h[3]))
						gh2 := tApps(tC("CoreGo.heapWrite"), vv("gh"), addr, u("val2"))
						hgh := tEqTrans(heapTy(), vv("gh'"), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("addr"), vv("val")), gh2,
							tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("addr"), vv("val")), vv("gh'"), tApps(I.hwToFn, vv("gh"), vv("addr"), vv("val"), vv("gh'"), ps[8])),
							tEqTrans(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("addr"), vv("val")), tApps(tC("CoreGo.heapWrite"), vv("gh"), addr, vv("val")), gh2,
								tCong(natTy(), heapTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("gh"), a, vv("val")) }), vv("addr"), addr, eqAd),
								tCong(valTy(), heapTy(), tLam("v0", valTy(), func(v0 proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("gh"), addr, v0) }), vv("val"), u("val2"), eqVal)))
						acc1 := mkAcc(vv("tid"), vv("addr"), tC("CoreGo.AccessKind.write"), vv("tm"))
						acc2 := mkAcc(vv("tid"), addr, tC("CoreGo.AccessKind.write"), L.vcGet(vc2, vv("tid")))
						eqAcc := tEqTrans(accTy(), acc1, mkAcc(vv("tid"), addr, tC("CoreGo.AccessKind.write"), vv("tm")), acc2,
							tCong(natTy(), accTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return mkAcc(vv("tid"), a, tC("CoreGo.AccessKind.write"), vv("tm")) }), vv("addr"), addr, eqAd),
							tCong(natTy(), accTy(), tLam("t", natTy(), func(t proof.Term) proof.Term { return mkAcc(vv("tid"), addr, tC("CoreGo.AccessKind.write"), t) }), vv("tm"), L.vcGet(vc2, vv("tid")), htm))
						eqPS := tEqTrans(listTy(accTy()), mkCons(accTy(), acc1, vv("psR")), mkCons(accTy(), acc2, vv("psR")), mkCons(accTy(), acc2, vv("ps")),
							tCong(accTy(), listTy(accTy()), tLam("a", accTy(), func(a proof.Term) proof.Term { return mkCons(accTy(), a, vv("psR")) }), acc1, acc2, eqAcc),
							tCong(listTy(accTy()), listTy(accTy()), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return mkCons(accTy(), acc2, p0) }), vv("psR"), vv("ps"), hpR))
						return tEqTrans(cfgTy(),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh'"), vv("ms"), vv("cs"), vv("av"), mkCons(accTy(), acc1, vv("psR")), vv("na"), vv("obs"))),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh'"), vv("ms"), vv("cs"), vv("av"), mkCons(accTy(), acc1, vv("psR")), vv("na"), vv("obs"))),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(gh2, vv("ms"), vv("cs"), vv("av"), mkCons(accTy(), acc2, vv("ps")), vv("na"), vv("obs"))),
							tCong(vcTy(), cfgTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), x, vv("fs")), mkG(vv("gh'"), vv("ms"), vv("cs"), vv("av"), mkCons(accTy(), acc1, vv("psR")), vv("na"), vv("obs"))) }), vv("vc'"), vc2, hvt),
							tEqTrans(cfgTy(),
								mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh'"), vv("ms"), vv("cs"), vv("av"), mkCons(accTy(), acc1, vv("psR")), vv("na"), vv("obs"))),
								mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(gh2, vv("ms"), vv("cs"), vv("av"), mkCons(accTy(), acc1, vv("psR")), vv("na"), vv("obs"))),
								mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(gh2, vv("ms"), vv("cs"), vv("av"), mkCons(accTy(), acc2, vv("ps")), vv("na"), vv("obs"))),
								tCong(heapTy(), cfgTy(), tLam("h0", heapTy(), func(h0 proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(h0, vv("ms"), vv("cs"), vv("av"), mkCons(accTy(), acc1, vv("psR")), vv("na"), vv("obs"))) }), vv("gh'"), gh2, hgh),
								tCong(listTy(accTy()), cfgTy(), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(gh2, vv("ms"), vv("cs"), vv("av"), p0, vv("na"), vv("obs"))) }), mkCons(accTy(), acc1, vv("psR")), mkCons(accTy(), acc2, vv("ps")), eqPS)))
					})
				})
			},
			77: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLams([]tBnd{{"ba", natTy()}, {"val2", valTy()}}, func(u func(string) proof.Term) proof.Term {
					vc := tApp(tC("CoreGo.LocalState.vc"), vv("l"))
					psG := tApp(tC("CoreGo.GlobalState.pending"), vv("g"))
					addr := tApps(tC("Nat.add"), u("ba"), vv("field"))
					vc2 := L.vcTick(vc, vv("tid"))
					goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"),
						mkLoc(tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")), vc2, tApp(tC("CoreGo.LocalState.frames"), vv("l"))),
						mkG(tApps(tC("CoreGo.heapWrite"), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), addr, u("val2")), tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), tApp(tC("CoreGo.GlobalState.chans"), vv("g")), tApp(tC("CoreGo.GlobalState.atomicVC"), vv("g")), mkCons(accTy(), mkAcc(vv("tid"), addr, tC("CoreGo.AccessKind.write"), L.vcGet(vc2, vv("tid"))), psG), tApp(tC("CoreGo.GlobalState.nextAddr"), vv("g")), tApp(tC("CoreGo.GlobalState.obs"), vv("g")))))
					return tLamPrems([]proof.Term{
						noGlob(vv("base")), noGlob(vv("rhs")),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba")))),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("rhs")), mkSome(valTy(), u("val2"))),
						noRaceEq(psG, vc, vv("tid"), addr, tC("CoreGo.AccessKind.write")),
					}, func(h []proof.Term) proof.Term {
						ev := tApps(I.evalToFn, tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), vv("bAddr"))), ps[0])
						eqBA := tApps(L.valPtrInj, vv("bAddr"), u("ba"), tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.ptr"), vv("bAddr")), tApp(tC("CoreGo.Val.ptr"), u("ba")),
							tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), vv("bAddr"))), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba"))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), vv("bAddr"))), ev), h[2])))
						eqAd := tEqTrans(natTy(), vv("addr"), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), addr,
							tEqSymm(natTy(), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), vv("addr"), tApps(I.natAddToFn, vv("bAddr"), vv("field"), vv("addr"), ps[1])),
							tCong(natTy(), natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tApps(tC("Nat.add"), x, vv("field")) }), vv("bAddr"), u("ba"), eqBA))
						hr := tEqSubst(natTy(), vv("addr"), addr, func(a proof.Term) proof.Term { return tApps(tC("CoreGo.HasRaceEq"), psG, vc, mkAcc(vv("tid"), a, tC("CoreGo.AccessKind.write"), vv("tm")), mkBool(true)) }, ps[3], eqAd)
						return tFalseRec(goal, tApp(L.eqBoolTNeF, tApps(h[4], vc, vv("tm"), mkBool(true), tApp(L.vcLessRefl, vc), hr)))
					})
				})
			},
		}
		mkWFExprRace := func(isBase bool) tStepMinorHandler {
			return func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLams([]tBnd{{"ba", natTy()}, {"val2", valTy()}}, func(u func(string) proof.Term) proof.Term {
					vc := tApp(tC("CoreGo.LocalState.vc"), vv("l"))
					psG := tApp(tC("CoreGo.GlobalState.pending"), vv("g"))
					addr := tApps(tC("Nat.add"), u("ba"), vv("field"))
					vc2 := L.vcTick(vc, vv("tid"))
					goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"),
						mkLoc(tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")), vc2, tApp(tC("CoreGo.LocalState.frames"), vv("l"))),
						mkG(tApps(tC("CoreGo.heapWrite"), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), addr, u("val2")), tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), tApp(tC("CoreGo.GlobalState.chans"), vv("g")), tApp(tC("CoreGo.GlobalState.atomicVC"), vv("g")), mkCons(accTy(), mkAcc(vv("tid"), addr, tC("CoreGo.AccessKind.write"), L.vcGet(vc2, vv("tid"))), psG), tApp(tC("CoreGo.GlobalState.nextAddr"), vv("g")), tApp(tC("CoreGo.GlobalState.obs"), vv("g")))))
					return tLamPrems([]proof.Term{
						noGlob(vv("base")), noGlob(vv("rhs")),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba")))),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("rhs")), mkSome(valTy(), u("val2"))),
						noRaceEq(psG, vc, vv("tid"), addr, tC("CoreGo.AccessKind.write")),
					}, func(h []proof.Term) proof.Term {
						if isBase {
							return tFalseRec(goal, noHasRace(psG, vc, vv("tid"), vv("base"), ps[0], h[0]))
						}
						return tFalseRec(goal, noHasRace(psG, vc, vv("tid"), vv("rhs"), ps[0], h[1]))
					})
				})
			}
		}
		hs[78] = mkWFExprRace(true)
		hs[79] = mkWFExprRace(false)
		I.invWriteField = e.def("RB.inv_writeField",
			tPis(stdGBnds(tBnd{"base", exprTy()}, tBnd{"field", natTy()}, tBnd{"rhs", exprTy()}, tBnd{"ba", natTy()}, tBnd{"val", valTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.selector"), v("base"), v("field")), v("rhs"))
				addr := tApps(tC("Nat.add"), v("ba"), v("field"))
				vc2 := L.vcTick(v("vc"), v("tid"))
				return tArrs(noGlob(v("base")), noGlob(v("rhs")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("ba")))),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("rhs")), mkSome(valTy(), v("val"))),
					noRaceEq(v("ps"), v("vc"), v("tid"), addr, tC("CoreGo.AccessKind.write")),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
					tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
						I.mkLocFree(v("lh"), vc2, v("fs")),
						mkG(tApps(tC("CoreGo.heapWrite"), v("gh"), addr, v("val")), v("ms"), v("cs"), v("av"), mkCons(accTy(), mkAcc(v("tid"), addr, tC("CoreGo.AccessKind.write"), L.vcGet(vc2, v("tid"))), v("ps")), v("na"), v("obs")))))
			}),
			tLams(stdGBnds(tBnd{"base", exprTy()}, tBnd{"field", natTy()}, tBnd{"rhs", exprTy()}, tBnd{"ba", natTy()}, tBnd{"val", valTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.selector"), v("base"), v("field")), v("rhs"))
				return tLamPrems([]proof.Term{
					noGlob(v("base")), noGlob(v("rhs")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("ba")))),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("rhs")), mkSome(valTy(), v("val"))),
					noRaceEq(v("ps"), v("vc"), v("tid"), tApps(tC("Nat.add"), v("ba"), v("field")), tC("CoreGo.AccessKind.write")),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
				}, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(mot, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h[5]), v("ba"), v("val"), h[0], h[1], h[2], h[3], h[4])
				})
			}))
	}

	// 14. RB.inv_readIndex (Steps 80, 81, 82, 83; also kills Step 5/6 on Expr.index)
	{
		riPost := e.def("RB.ri_post", tArrs(natTy(), natTy(), exprTy(), exprTy(), locTy(), gTy(), cfgTy(), tProp),
			tLams([]tBnd{{"tt", natTy()}, {"dst", natTy()}, {"base", exprTy()}, {"idxE", exprTy()}, {"ll", locTy()}, {"gg", gTy()}, {"cc2", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
				return rbLocUnpack(w("ll"), func(lh, ds, pan, vc, fs proof.Term) proof.Term {
					return rbGUnpack(w("gg"), func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
						return tPis([]tBnd{{"ba", natTy()}, {"bv", bvTy()}, {"idx", natTy()}, {"val", valTy()}}, func(u func(string) proof.Term) proof.Term {
							addr := tApps(tC("Nat.add"), u("ba"), u("idx"))
							vc2 := L.vcTick(vc, w("tt"))
							return tArrs(noGlob(w("base")), noGlob(w("idxE")),
								tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, w("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba")))),
								tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, w("idxE")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), u("bv"), mkBool(true)))),
								tEq(natTy(), tApp(tC("CoreGo.bvToNat"), u("bv")), u("idx")),
								tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), gh, addr), mkSome(valTy(), u("val"))),
								noRaceEq(ps, vc, w("tt"), addr, tC("CoreGo.AccessKind.read")),
								tEq(cfgTy(), w("cc2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
									mkLoc(tApps(tC("CoreGo.heapWrite"), lh, w("dst"), u("val")), ds, pan, vc2, fs),
									mkG(gh, ms, cs, av, mkCons(accTy(), mkAcc(w("tt"), addr, tC("CoreGo.AccessKind.read"), L.vcGet(vc2, w("tt"))), ps), na, obs))))
						})
					})
				})
			}))
		mot := defMot("RB.mot_readIndex", 2, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
				1: func(la, _ []proof.Term) proof.Term {
					return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
						9: func(ra, _ []proof.Term) proof.Term { return tApps(riPost, tt, la[0], ra[0], ra[1], ll, gg, cc2) },
					}, sa[1])
				},
			}, sa[0])
		})
		riBnds := []tBnd{{"ba", natTy()}, {"bv2", bvTy()}, {"idx2", natTy()}, {"val2", valTy()}}
		riPrems := func(lh, gh, ps, vc, tid, base, idxE proof.Term, u func(string) proof.Term) []proof.Term {
			addr := tApps(tC("Nat.add"), u("ba"), u("idx2"))
			return []proof.Term{
				noGlob(base), noGlob(idxE),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, base), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba")))),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, idxE), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), u("bv2"), mkBool(true)))),
				tEq(natTy(), tApp(tC("CoreGo.bvToNat"), u("bv2")), u("idx2")),
				tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), gh, addr), mkSome(valTy(), u("val2"))),
				noRaceEq(ps, vc, tid, addr, tC("CoreGo.AccessKind.read")),
			}
		}
		c5Bnds := []tBnd{{"tid", natTy()}, {"id", natTy()}, {"rhs", exprTy()}, {"v", valTy()},
			{"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()},
			{"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()},
			{"ps", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}
		c6Bnds := []tBnd{{"tid", natTy()}, {"id", natTy()}, {"rhs", exprTy()}, {"l", locTy()}, {"g", gTy()}}
		ri5 := e.def("RB.ri_case5",
			tPis(c5Bnds, func(w func(string) proof.Term) proof.Term {
				return tArr(mkEvalW(w("lh"), w("gh"), w("rhs"), mkSome(valTy(), w("v"))),
					tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
						9: func(ra, _ []proof.Term) proof.Term {
							return tApps(riPost, w("tid"), w("id"), ra[0], ra[1], mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs")),
								mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs"))))
						},
					}, w("rhs")))
			}),
			tLams(c5Bnds, func(w func(string) proof.Term) proof.Term {
				return tLam("hEv", mkEvalW(w("lh"), w("gh"), w("rhs"), mkSome(valTy(), w("v"))), func(hEv proof.Term) proof.Term {
					return tApp(tExprCases(w("rhs"), func(rx proof.Term) proof.Term {
						return tArr(mkEvalW(w("lh"), w("gh"), rx, mkSome(valTy(), w("v"))),
							tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
								9: func(ra, _ []proof.Term) proof.Term {
									return tApps(riPost, w("tid"), w("id"), ra[0], ra[1], mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs")),
										mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs"))))
								},
							}, rx))
					}, func(idx int, rx proof.Term, ra []proof.Term) proof.Term {
						return tLam("hev", mkEvalW(w("lh"), w("gh"), rx, mkSome(valTy(), w("v"))), func(hev proof.Term) proof.Term {
							if idx != 9 {
								return tTrueIntro()
							}
							return tLams(riBnds, func(u func(string) proof.Term) proof.Term {
								addr := tApps(tC("Nat.add"), u("ba"), u("idx2"))
								vc2 := L.vcTick(w("vc"), w("tid"))
								goal := tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs"))),
									mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), w("lh"), w("id"), u("val2")), w("ds"), w("pan"), vc2, w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), mkCons(accTy(), mkAcc(w("tid"), addr, tC("CoreGo.AccessKind.read"), L.vcGet(vc2, w("tid"))), w("ps")), w("na"), w("obs"))))
								return tLamPrems(riPrems(w("lh"), w("gh"), w("ps"), w("vc"), w("tid"), ra[0], ra[1], u), func([]proof.Term) proof.Term {
									return tFalseRec(goal, tEqSubst(optTy(valTy()), mkNone(valTy()), mkSome(valTy(), w("v")), func(o proof.Term) proof.Term { return isOptNone(valTy(), o) }, tTrueIntro(), tApps(I.evalToFn, w("lh"), w("gh"), rx, mkSome(valTy(), w("v")), hev)))
								})
							})
						})
					}), hEv)
				})
			}))
		ri6 := e.def("RB.ri_case6",
			tPis(c6Bnds, func(w func(string) proof.Term) proof.Term {
				return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), w("rhs")),
					tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
						9: func(ra, _ []proof.Term) proof.Term { return tApps(riPost, w("tid"), w("id"), ra[0], ra[1], w("l"), w("g"), tC("CoreGo.Config.ub")) },
					}, w("rhs")))
			}),
			tLams(c6Bnds, func(w func(string) proof.Term) proof.Term {
				return tLam("hR", tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), w("rhs")), func(hR proof.Term) proof.Term {
					return tApp(tExprCases(w("rhs"), func(rx proof.Term) proof.Term {
						return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), rx),
							tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
								9: func(ra, _ []proof.Term) proof.Term { return tApps(riPost, w("tid"), w("id"), ra[0], ra[1], w("l"), w("g"), tC("CoreGo.Config.ub")) },
							}, rx))
					}, func(idx int, rx proof.Term, ra []proof.Term) proof.Term {
						return tLam("hr", tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), rx), func(hr proof.Term) proof.Term {
							if idx != 9 {
								return tTrueIntro()
							}
							return rbLocUnpack(w("l"), func(lh, ds, pan, vc, fs proof.Term) proof.Term {
								return rbGUnpack(w("g"), func(gh, ms, cs, av, ps2, na, obs proof.Term) proof.Term {
									return tLams(riBnds, func(u func(string) proof.Term) proof.Term {
										addr := tApps(tC("Nat.add"), u("ba"), u("idx2"))
										vc2 := L.vcTick(vc, w("tid"))
										goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), lh, w("id"), u("val2")), ds, pan, vc2, fs), mkG(gh, ms, cs, av, mkCons(accTy(), mkAcc(w("tid"), addr, tC("CoreGo.AccessKind.read"), L.vcGet(vc2, w("tid"))), ps2), na, obs)))
										return tLamPrems(riPrems(lh, gh, ps2, vc, w("tid"), ra[0], ra[1], u), func([]proof.Term) proof.Term {
											return tFalseRec(goal, tApps(tC("RB.no_race_sir"), ps2, vc, w("tid"), rx, hr, tTrueIntro()))
										})
									})
								})
							})
						})
					}), hR)
				})
			}))
		c80Bnds := []tBnd{{"tid", natTy()}, {"dst", natTy()}, {"base", exprTy()}, {"idxE", exprTy()}, {"bAddr", natTy()}, {"bv", bvTy()}, {"s", boolTy()}, {"idx", natTy()}, {"addr", natTy()}, {"val", valTy()},
			{"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"tm", natTy()},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psB", listTy(accTy())}, {"psI", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}
		c80Prems := func(w func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApps(tC("CoreGo.VCTickEq"), w("vc"), w("tid"), w("vc'")),
				tApps(tC("CoreGo.VCGetEq"), w("vc'"), w("tid"), w("tm")),
				tApps(tC("CoreGo.NoExprGlobalRace"), w("ps"), w("vc'"), w("tid"), w("base"), w("psB")),
				tApps(tC("CoreGo.NoExprGlobalRace"), w("psB"), w("vc'"), w("tid"), w("idxE"), w("psI")),
				mkEvalW(w("lh"), w("gh"), w("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bAddr")))),
				mkEvalW(w("lh"), w("gh"), w("idxE"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bv"), w("s")))),
				tApps(tC("CoreGo.BVToNatEq"), w("bv"), w("idx")),
				tApps(tC("CoreGo.NatAddEq"), w("bAddr"), w("idx"), w("addr")),
				tApps(tC("CoreGo.HeapLookupEq"), w("gh"), w("addr"), mkSome(valTy(), w("val"))),
				tApps(tC("CoreGo.HeapWriteEq"), w("lh"), w("dst"), w("val"), w("lh'")),
			}
		}
		ri80 := e.def("RB.ri_case80",
			tPis(c80Bnds, func(w func(string) proof.Term) proof.Term {
				acc1 := mkAcc(w("tid"), w("addr"), tC("CoreGo.AccessKind.read"), w("tm"))
				return tArrs(append(c80Prems(w),
					tApps(riPost, w("tid"), w("dst"), w("base"), w("idxE"),
						mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs")),
						mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs")),
						mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), mkCons(accTy(), acc1, w("psI")), w("na"), w("obs")))))...)
			}),
			tLams(c80Bnds, func(w func(string) proof.Term) proof.Term {
				return tLamPrems(c80Prems(w), func(ps []proof.Term) proof.Term {
					return tLams(riBnds, func(u func(string) proof.Term) proof.Term {
						addr := tApps(tC("Nat.add"), u("ba"), u("idx2"))
						vc2 := L.vcTick(w("vc"), w("tid"))
						return tLamPrems(riPrems(w("lh"), w("gh"), w("ps"), w("vc"), w("tid"), w("base"), w("idxE"), u), func(h []proof.Term) proof.Term {
							hvt := tEqSymm(vcTy(), vc2, w("vc'"), tApps(I.vcTickToFn, w("vc"), w("tid"), w("vc'"), ps[0]))
							htm := tEqTrans(natTy(), w("tm"), L.vcGet(w("vc'"), w("tid")), L.vcGet(vc2, w("tid")),
								tEqSymm(natTy(), L.vcGet(w("vc'"), w("tid")), w("tm"), tApps(I.vcGetToFn, w("vc'"), w("tid"), w("tm"), ps[1])),
								tCong(vcTy(), natTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return L.vcGet(x, w("tid")) }), w("vc'"), vc2, hvt))
							hp1 := noRaceId(w("ps"), w("vc'"), w("tid"), w("base"), w("psB"), ps[2], h[0])
							hp2 := noRaceId(w("psB"), w("vc'"), w("tid"), w("idxE"), w("psI"), ps[3], h[1])
							hpI := tEqTrans(listTy(accTy()), w("psI"), w("psB"), w("ps"), hp2, hp1)
							evB := tApps(I.evalToFn, w("lh"), w("gh"), w("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bAddr"))), ps[4])
							eqBA := tApps(L.valPtrInj, w("bAddr"), u("ba"), tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.ptr"), w("bAddr")), tApp(tC("CoreGo.Val.ptr"), u("ba")),
								tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bAddr"))), tApps(tC("CoreGo.evalExpr"), w("lh"), w("gh"), w("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba"))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), w("lh"), w("gh"), w("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bAddr"))), evB), h[2])))
							evI := tApps(I.evalToFn, w("lh"), w("gh"), w("idxE"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bv"), w("s"))), ps[5])
							eqBV := tApps(L.valIntInjBV, w("bv"), w("s"), u("bv2"), mkBool(true), tApps(L.optValSomeInj, tApps(tC("CoreGo.Val.int"), w("bv"), w("s")), tApps(tC("CoreGo.Val.int"), u("bv2"), mkBool(true)),
								tEqTrans(optTy(valTy()), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bv"), w("s"))), tApps(tC("CoreGo.evalExpr"), w("lh"), w("gh"), w("idxE")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), u("bv2"), mkBool(true))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), w("lh"), w("gh"), w("idxE")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bv"), w("s"))), evI), h[3])))
							eqIdx := tEqTrans(natTy(), w("idx"), tApp(tC("CoreGo.bvToNat"), w("bv")), u("idx2"),
								tEqSymm(natTy(), tApp(tC("CoreGo.bvToNat"), w("bv")), w("idx"), tApps(I.bvToNatToFn, w("bv"), w("idx"), ps[6])),
								tEqTrans(natTy(), tApp(tC("CoreGo.bvToNat"), w("bv")), tApp(tC("CoreGo.bvToNat"), u("bv2")), u("idx2"), tCong(bvTy(), natTy(), tC("CoreGo.bvToNat"), w("bv"), u("bv2"), eqBV), h[4]))
							eqAd := tEqTrans(natTy(), w("addr"), tApps(tC("Nat.add"), w("bAddr"), w("idx")), addr,
								tEqSymm(natTy(), tApps(tC("Nat.add"), w("bAddr"), w("idx")), w("addr"), tApps(I.natAddToFn, w("bAddr"), w("idx"), w("addr"), ps[7])),
								tEqTrans(natTy(), tApps(tC("Nat.add"), w("bAddr"), w("idx")), tApps(tC("Nat.add"), u("ba"), w("idx")), addr,
									tCong(natTy(), natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tApps(tC("Nat.add"), x, w("idx")) }), w("bAddr"), u("ba"), eqBA),
									tCong(natTy(), natTy(), tApp(tC("Nat.add"), u("ba")), w("idx"), u("idx2"), eqIdx)))
							hl := tApps(I.hlToFn, w("gh"), w("addr"), mkSome(valTy(), w("val")), ps[8])
							eqVal := tApps(L.optValSomeInj, w("val"), u("val2"),
								tEqTrans(optTy(valTy()), mkSome(valTy(), w("val")), tApps(tC("CoreGo.heapLookup"), w("gh"), addr), mkSome(valTy(), u("val2")),
									tEqSymm(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), w("gh"), addr), mkSome(valTy(), w("val")),
										tEqSubst(natTy(), w("addr"), addr, func(a proof.Term) proof.Term { return tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), w("gh"), a), mkSome(valTy(), w("val"))) }, hl, eqAd)), h[5]))
							lh2 := tApps(tC("CoreGo.heapWrite"), w("lh"), w("dst"), u("val2"))
							hhw := tEqTrans(heapTy(), w("lh'"), tApps(tC("CoreGo.heapWrite"), w("lh"), w("dst"), w("val")), lh2,
								tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), w("lh"), w("dst"), w("val")), w("lh'"), tApps(I.hwToFn, w("lh"), w("dst"), w("val"), w("lh'"), ps[9])),
								tCong(valTy(), heapTy(), tLam("v0", valTy(), func(v0 proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), w("lh"), w("dst"), v0) }), w("val"), u("val2"), eqVal))
							acc1 := mkAcc(w("tid"), w("addr"), tC("CoreGo.AccessKind.read"), w("tm"))
							acc2 := mkAcc(w("tid"), addr, tC("CoreGo.AccessKind.read"), L.vcGet(vc2, w("tid")))
							eqAcc := tEqTrans(accTy(), acc1, mkAcc(w("tid"), addr, tC("CoreGo.AccessKind.read"), w("tm")), acc2,
								tCong(natTy(), accTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return mkAcc(w("tid"), a, tC("CoreGo.AccessKind.read"), w("tm")) }), w("addr"), addr, eqAd),
								tCong(natTy(), accTy(), tLam("t", natTy(), func(t proof.Term) proof.Term { return mkAcc(w("tid"), addr, tC("CoreGo.AccessKind.read"), t) }), w("tm"), L.vcGet(vc2, w("tid")), htm))
							eqPS := tEqTrans(listTy(accTy()), mkCons(accTy(), acc1, w("psI")), mkCons(accTy(), acc2, w("psI")), mkCons(accTy(), acc2, w("ps")),
								tCong(accTy(), listTy(accTy()), tLam("a", accTy(), func(a proof.Term) proof.Term { return mkCons(accTy(), a, w("psI")) }), acc1, acc2, eqAcc),
								tCong(listTy(accTy()), listTy(accTy()), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return mkCons(accTy(), acc2, p0) }), w("psI"), w("ps"), hpI))
							return tEqTrans(cfgTy(),
								mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), mkCons(accTy(), acc1, w("psI")), w("na"), w("obs"))),
								mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, w("ds"), w("pan"), vc2, w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), mkCons(accTy(), acc1, w("psI")), w("na"), w("obs"))),
								mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, w("ds"), w("pan"), vc2, w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), mkCons(accTy(), acc2, w("ps")), w("na"), w("obs"))),
								tCong(locTy(), cfgTy(), tLam("l0", locTy(), func(l0 proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), l0, mkG(w("gh"), w("ms"), w("cs"), w("av"), mkCons(accTy(), acc1, w("psI")), w("na"), w("obs"))) }),
									mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs")), mkLoc(lh2, w("ds"), w("pan"), vc2, w("fs")),
									tEqTrans(locTy(), mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs")), mkLoc(lh2, w("ds"), w("pan"), w("vc'"), w("fs")), mkLoc(lh2, w("ds"), w("pan"), vc2, w("fs")),
										tCong(heapTy(), locTy(), tLam("h0", heapTy(), func(h0 proof.Term) proof.Term { return mkLoc(h0, w("ds"), w("pan"), w("vc'"), w("fs")) }), w("lh'"), lh2, hhw),
										tCong(vcTy(), locTy(), tLam("v0", vcTy(), func(v0 proof.Term) proof.Term { return mkLoc(lh2, w("ds"), w("pan"), v0, w("fs")) }), w("vc'"), vc2, hvt))),
								tCong(listTy(accTy()), cfgTy(), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, w("ds"), w("pan"), vc2, w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), p0, w("na"), w("obs"))) }), mkCons(accTy(), acc1, w("psI")), mkCons(accTy(), acc2, w("ps")), eqPS))
						})
					})
				})
			}))
		c81Bnds := []tBnd{{"tid", natTy()}, {"dst", natTy()}, {"base", exprTy()}, {"idxE", exprTy()}, {"bAddr", natTy()}, {"bv", bvTy()}, {"s", boolTy()}, {"idx", natTy()}, {"addr", natTy()}, {"tm", natTy()}, {"l", locTy()}, {"g", gTy()}}
		c81Prems := func(w func(string) proof.Term) []proof.Term {
			lh := tApp(tC("CoreGo.LocalState.locals"), w("l"))
			gh := tApp(tC("CoreGo.GlobalState.heap"), w("g"))
			vc := tApp(tC("CoreGo.LocalState.vc"), w("l"))
			psG := tApp(tC("CoreGo.GlobalState.pending"), w("g"))
			return []proof.Term{
				mkEvalW(lh, gh, w("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bAddr")))),
				mkEvalW(lh, gh, w("idxE"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bv"), w("s")))),
				tApps(tC("CoreGo.BVToNatEq"), w("bv"), w("idx")),
				tApps(tC("CoreGo.NatAddEq"), w("bAddr"), w("idx"), w("addr")),
				mkRaceW(psG, vc, mkAcc(w("tid"), w("addr"), tC("CoreGo.AccessKind.read"), w("tm")), tC("Bool.true")),
			}
		}
		ri81 := e.def("RB.ri_case81",
			tPis(c81Bnds, func(w func(string) proof.Term) proof.Term {
				return tArrs(append(c81Prems(w), tApps(riPost, w("tid"), w("dst"), w("base"), w("idxE"), w("l"), w("g"), tC("CoreGo.Config.ub")))...)
			}),
			tLams(c81Bnds, func(w func(string) proof.Term) proof.Term {
				return tLamPrems(c81Prems(w), func(ps []proof.Term) proof.Term {
					return tLams(riBnds, func(u func(string) proof.Term) proof.Term {
						vc := tApp(tC("CoreGo.LocalState.vc"), w("l"))
						psG := tApp(tC("CoreGo.GlobalState.pending"), w("g"))
						addr := tApps(tC("Nat.add"), u("ba"), u("idx2"))
						vc2 := L.vcTick(vc, w("tid"))
						goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"),
							mkLoc(tApps(tC("CoreGo.heapWrite"), tApp(tC("CoreGo.LocalState.locals"), w("l")), w("dst"), u("val2")), tApp(tC("CoreGo.LocalState.defers"), w("l")), tApp(tC("CoreGo.LocalState.panic"), w("l")), vc2, tApp(tC("CoreGo.LocalState.frames"), w("l"))),
							mkG(tApp(tC("CoreGo.GlobalState.heap"), w("g")), tApp(tC("CoreGo.GlobalState.mutexes"), w("g")), tApp(tC("CoreGo.GlobalState.chans"), w("g")), tApp(tC("CoreGo.GlobalState.atomicVC"), w("g")), mkCons(accTy(), mkAcc(w("tid"), addr, tC("CoreGo.AccessKind.read"), L.vcGet(vc2, w("tid"))), psG), tApp(tC("CoreGo.GlobalState.nextAddr"), w("g")), tApp(tC("CoreGo.GlobalState.obs"), w("g")))))
						return tLamPrems(riPrems(tApp(tC("CoreGo.LocalState.locals"), w("l")), tApp(tC("CoreGo.GlobalState.heap"), w("g")), psG, vc, w("tid"), w("base"), w("idxE"), u), func(h []proof.Term) proof.Term {
							lh := tApp(tC("CoreGo.LocalState.locals"), w("l"))
							gh := tApp(tC("CoreGo.GlobalState.heap"), w("g"))
							evB := tApps(I.evalToFn, lh, gh, w("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bAddr"))), ps[0])
							eqBA := tApps(L.valPtrInj, w("bAddr"), u("ba"), tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.ptr"), w("bAddr")), tApp(tC("CoreGo.Val.ptr"), u("ba")),
								tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bAddr"))), tApps(tC("CoreGo.evalExpr"), lh, gh, w("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba"))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, w("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bAddr"))), evB), h[2])))
							evI := tApps(I.evalToFn, lh, gh, w("idxE"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bv"), w("s"))), ps[1])
							eqBV := tApps(L.valIntInjBV, w("bv"), w("s"), u("bv2"), mkBool(true), tApps(L.optValSomeInj, tApps(tC("CoreGo.Val.int"), w("bv"), w("s")), tApps(tC("CoreGo.Val.int"), u("bv2"), mkBool(true)),
								tEqTrans(optTy(valTy()), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bv"), w("s"))), tApps(tC("CoreGo.evalExpr"), lh, gh, w("idxE")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), u("bv2"), mkBool(true))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, w("idxE")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bv"), w("s"))), evI), h[3])))
							eqIdx := tEqTrans(natTy(), w("idx"), tApp(tC("CoreGo.bvToNat"), w("bv")), u("idx2"),
								tEqSymm(natTy(), tApp(tC("CoreGo.bvToNat"), w("bv")), w("idx"), tApps(I.bvToNatToFn, w("bv"), w("idx"), ps[2])),
								tEqTrans(natTy(), tApp(tC("CoreGo.bvToNat"), w("bv")), tApp(tC("CoreGo.bvToNat"), u("bv2")), u("idx2"), tCong(bvTy(), natTy(), tC("CoreGo.bvToNat"), w("bv"), u("bv2"), eqBV), h[4]))
							eqAd := tEqTrans(natTy(), w("addr"), tApps(tC("Nat.add"), w("bAddr"), w("idx")), addr,
								tEqSymm(natTy(), tApps(tC("Nat.add"), w("bAddr"), w("idx")), w("addr"), tApps(I.natAddToFn, w("bAddr"), w("idx"), w("addr"), ps[3])),
								tEqTrans(natTy(), tApps(tC("Nat.add"), w("bAddr"), w("idx")), tApps(tC("Nat.add"), u("ba"), w("idx")), addr,
									tCong(natTy(), natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tApps(tC("Nat.add"), x, w("idx")) }), w("bAddr"), u("ba"), eqBA),
									tCong(natTy(), natTy(), tApp(tC("Nat.add"), u("ba")), w("idx"), u("idx2"), eqIdx)))
							hr := tEqSubst(natTy(), w("addr"), addr, func(a proof.Term) proof.Term { return tApps(tC("CoreGo.HasRaceEq"), psG, vc, mkAcc(w("tid"), a, tC("CoreGo.AccessKind.read"), w("tm")), mkBool(true)) }, ps[4], eqAd)
							return tFalseRec(goal, tApp(L.eqBoolTNeF, tApps(h[6], vc, w("tm"), mkBool(true), tApp(L.vcLessRefl, vc), hr)))
						})
					})
				})
			}))
		hs := map[int]tStepMinorHandler{
			5: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tApps(ri5, vv("tid"), vv("id"), vv("rhs"), vv("v"), vv("lh"), vv("lh'"), vv("ds"), vv("pan"), vv("vc"), vv("vc'"), vv("fs"), vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("ps'"), vv("na"), vv("obs"), ps[2])
			},
			6: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tApps(ri6, vv("tid"), vv("id"), vv("rhs"), vv("l"), vv("g"), ps[0])
			},
			80: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tApps(ri80, vv("tid"), vv("dst"), vv("base"), vv("idxE"), vv("bAddr"), vv("bv"), vv("s"), vv("idx"), vv("addr"), vv("val"),
					vv("lh"), vv("lh'"), vv("ds"), vv("pan"), vv("vc"), vv("vc'"), vv("fs"), vv("tm"),
					vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("psB"), vv("psI"), vv("na"), vv("obs"),
					ps[0], ps[1], ps[2], ps[3], ps[4], ps[5], ps[6], ps[7], ps[9], ps[10])
			},
			81: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tApps(ri81, vv("tid"), vv("dst"), vv("base"), vv("idxE"), vv("bAddr"), vv("bv"), vv("s"), vv("idx"), vv("addr"), vv("tm"), vv("l"), vv("g"),
					ps[0], ps[1], ps[2], ps[3], ps[5])
			},
		}
		mkRIRace := func(isBase bool) tStepMinorHandler {
			return func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLams(riBnds, func(u func(string) proof.Term) proof.Term {
					vc := tApp(tC("CoreGo.LocalState.vc"), vv("l"))
					psG := tApp(tC("CoreGo.GlobalState.pending"), vv("g"))
					addr := tApps(tC("Nat.add"), u("ba"), u("idx2"))
					vc2 := L.vcTick(vc, vv("tid"))
					goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"),
						mkLoc(tApps(tC("CoreGo.heapWrite"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), vv("dst"), u("val2")), tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")), vc2, tApp(tC("CoreGo.LocalState.frames"), vv("l"))),
						mkG(tApp(tC("CoreGo.GlobalState.heap"), vv("g")), tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), tApp(tC("CoreGo.GlobalState.chans"), vv("g")), tApp(tC("CoreGo.GlobalState.atomicVC"), vv("g")), mkCons(accTy(), mkAcc(vv("tid"), addr, tC("CoreGo.AccessKind.read"), L.vcGet(vc2, vv("tid"))), psG), tApp(tC("CoreGo.GlobalState.nextAddr"), vv("g")), tApp(tC("CoreGo.GlobalState.obs"), vv("g")))))
					return tLamPrems(riPrems(tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), psG, vc, vv("tid"), vv("base"), vv("idxE"), u), func(h []proof.Term) proof.Term {
						if isBase {
							return tFalseRec(goal, noHasRace(psG, vc, vv("tid"), vv("base"), ps[0], h[0]))
						}
						return tFalseRec(goal, noHasRace(psG, vc, vv("tid"), vv("idxE"), ps[0], h[1]))
					})
				})
			}
		}
		hs[82] = mkRIRace(true)
		hs[83] = mkRIRace(false)
		I.invReadIndex = e.def("RB.inv_readIndex",
			tPis(stdGBnds(tBnd{"dst", natTy()}, tBnd{"dstTy", tyTy()}, tBnd{"base", exprTy()}, tBnd{"idxE", exprTy()}, tBnd{"ba", natTy()}, tBnd{"bv", bvTy()}, tBnd{"idx", natTy()}, tBnd{"val", valTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApps(tC("CoreGo.Expr.index"), v("base"), v("idxE")))
				addr := tApps(tC("Nat.add"), v("ba"), v("idx"))
				vc2 := L.vcTick(v("vc"), v("tid"))
				return tArrs(noGlob(v("base")), noGlob(v("idxE")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("ba")))),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("idxE")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), v("bv"), mkBool(true)))),
					tEq(natTy(), tApp(tC("CoreGo.bvToNat"), v("bv")), v("idx")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), v("gh"), addr), mkSome(valTy(), v("val"))),
					noRaceEq(v("ps"), v("vc"), v("tid"), addr, tC("CoreGo.AccessKind.read")),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
					tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
						I.mkLocFree(tApps(tC("CoreGo.heapWrite"), v("lh"), v("dst"), v("val")), vc2, v("fs")),
						mkG(v("gh"), v("ms"), v("cs"), v("av"), mkCons(accTy(), mkAcc(v("tid"), addr, tC("CoreGo.AccessKind.read"), L.vcGet(vc2, v("tid"))), v("ps")), v("na"), v("obs")))))
			}),
			tLams(stdGBnds(tBnd{"dst", natTy()}, tBnd{"dstTy", tyTy()}, tBnd{"base", exprTy()}, tBnd{"idxE", exprTy()}, tBnd{"ba", natTy()}, tBnd{"bv", bvTy()}, tBnd{"idx", natTy()}, tBnd{"val", valTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApps(tC("CoreGo.Expr.index"), v("base"), v("idxE")))
				addr := tApps(tC("Nat.add"), v("ba"), v("idx"))
				return tLamPrems([]proof.Term{
					noGlob(v("base")), noGlob(v("idxE")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("ba")))),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("idxE")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), v("bv"), mkBool(true)))),
					tEq(natTy(), tApp(tC("CoreGo.bvToNat"), v("bv")), v("idx")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), v("gh"), addr), mkSome(valTy(), v("val"))),
					noRaceEq(v("ps"), v("vc"), v("tid"), addr, tC("CoreGo.AccessKind.read")),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
				}, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(mot, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h[7]), v("ba"), v("bv"), v("idx"), v("val"), h[0], h[1], h[2], h[3], h[4], h[5], h[6])
				})
			}))
	}

	// 15. RB.inv_writeIndex (Steps 84, 85, 86, 87, 88)
	{
		wiPost := e.def("RB.wi_post", tArrs(natTy(), exprTy(), exprTy(), exprTy(), locTy(), gTy(), cfgTy(), tProp),
			tLams([]tBnd{{"tt", natTy()}, {"base", exprTy()}, {"idxE", exprTy()}, {"rhs", exprTy()}, {"ll", locTy()}, {"gg", gTy()}, {"cc2", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
				return rbLocUnpack(w("ll"), func(lh, ds, pan, vc, fs proof.Term) proof.Term {
					return rbGUnpack(w("gg"), func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
						return tPis([]tBnd{{"ba", natTy()}, {"bv", bvTy()}, {"idx", natTy()}, {"val", valTy()}}, func(u func(string) proof.Term) proof.Term {
							addr := tApps(tC("Nat.add"), u("ba"), u("idx"))
							vc2 := L.vcTick(vc, w("tt"))
							return tArrs(noGlob(w("base")), noGlob(w("idxE")), noGlob(w("rhs")),
								tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, w("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba")))),
								tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, w("idxE")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), u("bv"), mkBool(true)))),
								tEq(natTy(), tApp(tC("CoreGo.bvToNat"), u("bv")), u("idx")),
								tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, w("rhs")), mkSome(valTy(), u("val"))),
								noRaceEq(ps, vc, w("tt"), addr, tC("CoreGo.AccessKind.write")),
								tEq(cfgTy(), w("cc2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
									mkLoc(lh, ds, pan, vc2, fs),
									mkG(tApps(tC("CoreGo.heapWrite"), gh, addr, u("val")), ms, cs, av, mkCons(accTy(), mkAcc(w("tt"), addr, tC("CoreGo.AccessKind.write"), L.vcGet(vc2, w("tt"))), ps), na, obs))))
						})
					})
				})
			}))
		mot := defMot("RB.mot_writeIndex", 2, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
				9: func(la, _ []proof.Term) proof.Term { return tApps(wiPost, tt, la[0], la[1], sa[1], ll, gg, cc2) },
			}, sa[0])
		})
		wiBnds := []tBnd{{"ba", natTy()}, {"bv2", bvTy()}, {"idx2", natTy()}, {"val2", valTy()}}
		wiPrems := func(lh, gh, ps, vc, tid, base, idxE, rhs proof.Term, u func(string) proof.Term) []proof.Term {
			addr := tApps(tC("Nat.add"), u("ba"), u("idx2"))
			return []proof.Term{
				noGlob(base), noGlob(idxE), noGlob(rhs),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, base), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba")))),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, idxE), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), u("bv2"), mkBool(true)))),
				tEq(natTy(), tApp(tC("CoreGo.bvToNat"), u("bv2")), u("idx2")),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, rhs), mkSome(valTy(), u("val2"))),
				noRaceEq(ps, vc, tid, addr, tC("CoreGo.AccessKind.write")),
			}
		}
		c84Bnds := []tBnd{{"tid", natTy()}, {"base", exprTy()}, {"idxE", exprTy()}, {"rhs", exprTy()}, {"bAddr", natTy()}, {"bv", bvTy()}, {"s", boolTy()}, {"idx", natTy()}, {"addr", natTy()}, {"val", valTy()},
			{"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"tm", natTy()},
			{"gh", heapTy()}, {"gh'", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psB", listTy(accTy())}, {"psI", listTy(accTy())}, {"psR", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}
		c84Prems := func(w func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApps(tC("CoreGo.VCTickEq"), w("vc"), w("tid"), w("vc'")),
				tApps(tC("CoreGo.VCGetEq"), w("vc'"), w("tid"), w("tm")),
				tApps(tC("CoreGo.NoExprGlobalRace"), w("ps"), w("vc'"), w("tid"), w("base"), w("psB")),
				tApps(tC("CoreGo.NoExprGlobalRace"), w("psB"), w("vc'"), w("tid"), w("idxE"), w("psI")),
				tApps(tC("CoreGo.NoExprGlobalRace"), w("psI"), w("vc'"), w("tid"), w("rhs"), w("psR")),
				mkEvalW(w("lh"), w("gh"), w("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bAddr")))),
				mkEvalW(w("lh"), w("gh"), w("idxE"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bv"), w("s")))),
				tApps(tC("CoreGo.BVToNatEq"), w("bv"), w("idx")),
				tApps(tC("CoreGo.NatAddEq"), w("bAddr"), w("idx"), w("addr")),
				mkEvalW(w("lh"), w("gh"), w("rhs"), mkSome(valTy(), w("val"))),
				tApps(tC("CoreGo.HeapWriteEq"), w("gh"), w("addr"), w("val"), w("gh'")),
			}
		}
		wi84 := e.def("RB.wi_case84",
			tPis(c84Bnds, func(w func(string) proof.Term) proof.Term {
				acc1 := mkAcc(w("tid"), w("addr"), tC("CoreGo.AccessKind.write"), w("tm"))
				return tArrs(append(c84Prems(w),
					tApps(wiPost, w("tid"), w("base"), w("idxE"), w("rhs"),
						mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs")),
						mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs")),
						mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh"), w("ds"), w("pan"), w("vc'"), w("fs")), mkG(w("gh'"), w("ms"), w("cs"), w("av"), mkCons(accTy(), acc1, w("psR")), w("na"), w("obs")))))...)
			}),
			tLams(c84Bnds, func(w func(string) proof.Term) proof.Term {
				return tLamPrems(c84Prems(w), func(ps []proof.Term) proof.Term {
					return tLams(wiBnds, func(u func(string) proof.Term) proof.Term {
						addr := tApps(tC("Nat.add"), u("ba"), u("idx2"))
						vc2 := L.vcTick(w("vc"), w("tid"))
						return tLamPrems(wiPrems(w("lh"), w("gh"), w("ps"), w("vc"), w("tid"), w("base"), w("idxE"), w("rhs"), u), func(h []proof.Term) proof.Term {
							hvt := tEqSymm(vcTy(), vc2, w("vc'"), tApps(I.vcTickToFn, w("vc"), w("tid"), w("vc'"), ps[0]))
							htm := tEqTrans(natTy(), w("tm"), L.vcGet(w("vc'"), w("tid")), L.vcGet(vc2, w("tid")),
								tEqSymm(natTy(), L.vcGet(w("vc'"), w("tid")), w("tm"), tApps(I.vcGetToFn, w("vc'"), w("tid"), w("tm"), ps[1])),
								tCong(vcTy(), natTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return L.vcGet(x, w("tid")) }), w("vc'"), vc2, hvt))
							hp1 := noRaceId(w("ps"), w("vc'"), w("tid"), w("base"), w("psB"), ps[2], h[0])
							hp2 := noRaceId(w("psB"), w("vc'"), w("tid"), w("idxE"), w("psI"), ps[3], h[1])
							hp3 := noRaceId(w("psI"), w("vc'"), w("tid"), w("rhs"), w("psR"), ps[4], h[2])
							hpR := tEqTrans(listTy(accTy()), w("psR"), w("psI"), w("ps"), hp3, tEqTrans(listTy(accTy()), w("psI"), w("psB"), w("ps"), hp2, hp1))
							evB := tApps(I.evalToFn, w("lh"), w("gh"), w("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bAddr"))), ps[5])
							eqBA := tApps(L.valPtrInj, w("bAddr"), u("ba"), tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.ptr"), w("bAddr")), tApp(tC("CoreGo.Val.ptr"), u("ba")),
								tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bAddr"))), tApps(tC("CoreGo.evalExpr"), w("lh"), w("gh"), w("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba"))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), w("lh"), w("gh"), w("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bAddr"))), evB), h[3])))
							evI := tApps(I.evalToFn, w("lh"), w("gh"), w("idxE"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bv"), w("s"))), ps[6])
							eqBV := tApps(L.valIntInjBV, w("bv"), w("s"), u("bv2"), mkBool(true), tApps(L.optValSomeInj, tApps(tC("CoreGo.Val.int"), w("bv"), w("s")), tApps(tC("CoreGo.Val.int"), u("bv2"), mkBool(true)),
								tEqTrans(optTy(valTy()), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bv"), w("s"))), tApps(tC("CoreGo.evalExpr"), w("lh"), w("gh"), w("idxE")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), u("bv2"), mkBool(true))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), w("lh"), w("gh"), w("idxE")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bv"), w("s"))), evI), h[4])))
							eqIdx := tEqTrans(natTy(), w("idx"), tApp(tC("CoreGo.bvToNat"), w("bv")), u("idx2"),
								tEqSymm(natTy(), tApp(tC("CoreGo.bvToNat"), w("bv")), w("idx"), tApps(I.bvToNatToFn, w("bv"), w("idx"), ps[7])),
								tEqTrans(natTy(), tApp(tC("CoreGo.bvToNat"), w("bv")), tApp(tC("CoreGo.bvToNat"), u("bv2")), u("idx2"), tCong(bvTy(), natTy(), tC("CoreGo.bvToNat"), w("bv"), u("bv2"), eqBV), h[5]))
							eqAd := tEqTrans(natTy(), w("addr"), tApps(tC("Nat.add"), w("bAddr"), w("idx")), addr,
								tEqSymm(natTy(), tApps(tC("Nat.add"), w("bAddr"), w("idx")), w("addr"), tApps(I.natAddToFn, w("bAddr"), w("idx"), w("addr"), ps[8])),
								tEqTrans(natTy(), tApps(tC("Nat.add"), w("bAddr"), w("idx")), tApps(tC("Nat.add"), u("ba"), w("idx")), addr,
									tCong(natTy(), natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tApps(tC("Nat.add"), x, w("idx")) }), w("bAddr"), u("ba"), eqBA),
									tCong(natTy(), natTy(), tApp(tC("Nat.add"), u("ba")), w("idx"), u("idx2"), eqIdx)))
							evR := tApps(I.evalToFn, w("lh"), w("gh"), w("rhs"), mkSome(valTy(), w("val")), ps[9])
							eqVal := tApps(L.optValSomeInj, w("val"), u("val2"),
								tEqTrans(optTy(valTy()), mkSome(valTy(), w("val")), tApps(tC("CoreGo.evalExpr"), w("lh"), w("gh"), w("rhs")), mkSome(valTy(), u("val2")), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), w("lh"), w("gh"), w("rhs")), mkSome(valTy(), w("val")), evR), h[6]))
							gh2 := tApps(tC("CoreGo.heapWrite"), w("gh"), addr, u("val2"))
							hgh := tEqTrans(heapTy(), w("gh'"), tApps(tC("CoreGo.heapWrite"), w("gh"), w("addr"), w("val")), gh2,
								tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), w("gh"), w("addr"), w("val")), w("gh'"), tApps(I.hwToFn, w("gh"), w("addr"), w("val"), w("gh'"), ps[10])),
								tEqTrans(heapTy(), tApps(tC("CoreGo.heapWrite"), w("gh"), w("addr"), w("val")), tApps(tC("CoreGo.heapWrite"), w("gh"), addr, w("val")), gh2,
									tCong(natTy(), heapTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), w("gh"), a, w("val")) }), w("addr"), addr, eqAd),
									tCong(valTy(), heapTy(), tLam("v0", valTy(), func(v0 proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), w("gh"), addr, v0) }), w("val"), u("val2"), eqVal)))
							acc1 := mkAcc(w("tid"), w("addr"), tC("CoreGo.AccessKind.write"), w("tm"))
							acc2 := mkAcc(w("tid"), addr, tC("CoreGo.AccessKind.write"), L.vcGet(vc2, w("tid")))
							eqAcc := tEqTrans(accTy(), acc1, mkAcc(w("tid"), addr, tC("CoreGo.AccessKind.write"), w("tm")), acc2,
								tCong(natTy(), accTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return mkAcc(w("tid"), a, tC("CoreGo.AccessKind.write"), w("tm")) }), w("addr"), addr, eqAd),
								tCong(natTy(), accTy(), tLam("t", natTy(), func(t proof.Term) proof.Term { return mkAcc(w("tid"), addr, tC("CoreGo.AccessKind.write"), t) }), w("tm"), L.vcGet(vc2, w("tid")), htm))
							eqPS := tEqTrans(listTy(accTy()), mkCons(accTy(), acc1, w("psR")), mkCons(accTy(), acc2, w("psR")), mkCons(accTy(), acc2, w("ps")),
								tCong(accTy(), listTy(accTy()), tLam("a", accTy(), func(a proof.Term) proof.Term { return mkCons(accTy(), a, w("psR")) }), acc1, acc2, eqAcc),
								tCong(listTy(accTy()), listTy(accTy()), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return mkCons(accTy(), acc2, p0) }), w("psR"), w("ps"), hpR))
							return tEqTrans(cfgTy(),
								mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh"), w("ds"), w("pan"), w("vc'"), w("fs")), mkG(w("gh'"), w("ms"), w("cs"), w("av"), mkCons(accTy(), acc1, w("psR")), w("na"), w("obs"))),
								mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh"), w("ds"), w("pan"), vc2, w("fs")), mkG(w("gh'"), w("ms"), w("cs"), w("av"), mkCons(accTy(), acc1, w("psR")), w("na"), w("obs"))),
								mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh"), w("ds"), w("pan"), vc2, w("fs")), mkG(gh2, w("ms"), w("cs"), w("av"), mkCons(accTy(), acc2, w("ps")), w("na"), w("obs"))),
								tCong(vcTy(), cfgTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh"), w("ds"), w("pan"), x, w("fs")), mkG(w("gh'"), w("ms"), w("cs"), w("av"), mkCons(accTy(), acc1, w("psR")), w("na"), w("obs"))) }), w("vc'"), vc2, hvt),
								tEqTrans(cfgTy(),
									mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh"), w("ds"), w("pan"), vc2, w("fs")), mkG(w("gh'"), w("ms"), w("cs"), w("av"), mkCons(accTy(), acc1, w("psR")), w("na"), w("obs"))),
									mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh"), w("ds"), w("pan"), vc2, w("fs")), mkG(gh2, w("ms"), w("cs"), w("av"), mkCons(accTy(), acc1, w("psR")), w("na"), w("obs"))),
									mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh"), w("ds"), w("pan"), vc2, w("fs")), mkG(gh2, w("ms"), w("cs"), w("av"), mkCons(accTy(), acc2, w("ps")), w("na"), w("obs"))),
									tCong(heapTy(), cfgTy(), tLam("h0", heapTy(), func(h0 proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh"), w("ds"), w("pan"), vc2, w("fs")), mkG(h0, w("ms"), w("cs"), w("av"), mkCons(accTy(), acc1, w("psR")), w("na"), w("obs"))) }), w("gh'"), gh2, hgh),
									tCong(listTy(accTy()), cfgTy(), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh"), w("ds"), w("pan"), vc2, w("fs")), mkG(gh2, w("ms"), w("cs"), w("av"), p0, w("na"), w("obs"))) }), mkCons(accTy(), acc1, w("psR")), mkCons(accTy(), acc2, w("ps")), eqPS)))
						})
					})
				})
			}))
		c85Bnds := []tBnd{{"tid", natTy()}, {"base", exprTy()}, {"idxE", exprTy()}, {"rhs", exprTy()}, {"bAddr", natTy()}, {"bv", bvTy()}, {"s", boolTy()}, {"idx", natTy()}, {"addr", natTy()}, {"tm", natTy()}, {"l", locTy()}, {"g", gTy()}}
		c85Prems := func(w func(string) proof.Term) []proof.Term {
			lh := tApp(tC("CoreGo.LocalState.locals"), w("l"))
			gh := tApp(tC("CoreGo.GlobalState.heap"), w("g"))
			vc := tApp(tC("CoreGo.LocalState.vc"), w("l"))
			psG := tApp(tC("CoreGo.GlobalState.pending"), w("g"))
			return []proof.Term{
				mkEvalW(lh, gh, w("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bAddr")))),
				mkEvalW(lh, gh, w("idxE"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bv"), w("s")))),
				tApps(tC("CoreGo.BVToNatEq"), w("bv"), w("idx")),
				tApps(tC("CoreGo.NatAddEq"), w("bAddr"), w("idx"), w("addr")),
				mkRaceW(psG, vc, mkAcc(w("tid"), w("addr"), tC("CoreGo.AccessKind.write"), w("tm")), tC("Bool.true")),
			}
		}
		wi85 := e.def("RB.wi_case85",
			tPis(c85Bnds, func(w func(string) proof.Term) proof.Term {
				return tArrs(append(c85Prems(w), tApps(wiPost, w("tid"), w("base"), w("idxE"), w("rhs"), w("l"), w("g"), tC("CoreGo.Config.ub")))...)
			}),
			tLams(c85Bnds, func(w func(string) proof.Term) proof.Term {
				return tLamPrems(c85Prems(w), func(ps []proof.Term) proof.Term {
					return tLams(wiBnds, func(u func(string) proof.Term) proof.Term {
						vc := tApp(tC("CoreGo.LocalState.vc"), w("l"))
						psG := tApp(tC("CoreGo.GlobalState.pending"), w("g"))
						addr := tApps(tC("Nat.add"), u("ba"), u("idx2"))
						vc2 := L.vcTick(vc, w("tid"))
						goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"),
							mkLoc(tApp(tC("CoreGo.LocalState.locals"), w("l")), tApp(tC("CoreGo.LocalState.defers"), w("l")), tApp(tC("CoreGo.LocalState.panic"), w("l")), vc2, tApp(tC("CoreGo.LocalState.frames"), w("l"))),
							mkG(tApps(tC("CoreGo.heapWrite"), tApp(tC("CoreGo.GlobalState.heap"), w("g")), addr, u("val2")), tApp(tC("CoreGo.GlobalState.mutexes"), w("g")), tApp(tC("CoreGo.GlobalState.chans"), w("g")), tApp(tC("CoreGo.GlobalState.atomicVC"), w("g")), mkCons(accTy(), mkAcc(w("tid"), addr, tC("CoreGo.AccessKind.write"), L.vcGet(vc2, w("tid"))), psG), tApp(tC("CoreGo.GlobalState.nextAddr"), w("g")), tApp(tC("CoreGo.GlobalState.obs"), w("g")))))
						return tLamPrems(wiPrems(tApp(tC("CoreGo.LocalState.locals"), w("l")), tApp(tC("CoreGo.GlobalState.heap"), w("g")), psG, vc, w("tid"), w("base"), w("idxE"), w("rhs"), u), func(h []proof.Term) proof.Term {
							lh := tApp(tC("CoreGo.LocalState.locals"), w("l"))
							gh := tApp(tC("CoreGo.GlobalState.heap"), w("g"))
							evB := tApps(I.evalToFn, lh, gh, w("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bAddr"))), ps[0])
							eqBA := tApps(L.valPtrInj, w("bAddr"), u("ba"), tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.ptr"), w("bAddr")), tApp(tC("CoreGo.Val.ptr"), u("ba")),
								tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bAddr"))), tApps(tC("CoreGo.evalExpr"), lh, gh, w("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba"))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, w("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bAddr"))), evB), h[3])))
							evI := tApps(I.evalToFn, lh, gh, w("idxE"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bv"), w("s"))), ps[1])
							eqBV := tApps(L.valIntInjBV, w("bv"), w("s"), u("bv2"), mkBool(true), tApps(L.optValSomeInj, tApps(tC("CoreGo.Val.int"), w("bv"), w("s")), tApps(tC("CoreGo.Val.int"), u("bv2"), mkBool(true)),
								tEqTrans(optTy(valTy()), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bv"), w("s"))), tApps(tC("CoreGo.evalExpr"), lh, gh, w("idxE")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), u("bv2"), mkBool(true))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, w("idxE")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bv"), w("s"))), evI), h[4])))
							eqIdx := tEqTrans(natTy(), w("idx"), tApp(tC("CoreGo.bvToNat"), w("bv")), u("idx2"),
								tEqSymm(natTy(), tApp(tC("CoreGo.bvToNat"), w("bv")), w("idx"), tApps(I.bvToNatToFn, w("bv"), w("idx"), ps[2])),
								tEqTrans(natTy(), tApp(tC("CoreGo.bvToNat"), w("bv")), tApp(tC("CoreGo.bvToNat"), u("bv2")), u("idx2"), tCong(bvTy(), natTy(), tC("CoreGo.bvToNat"), w("bv"), u("bv2"), eqBV), h[5]))
							eqAd := tEqTrans(natTy(), w("addr"), tApps(tC("Nat.add"), w("bAddr"), w("idx")), addr,
								tEqSymm(natTy(), tApps(tC("Nat.add"), w("bAddr"), w("idx")), w("addr"), tApps(I.natAddToFn, w("bAddr"), w("idx"), w("addr"), ps[3])),
								tEqTrans(natTy(), tApps(tC("Nat.add"), w("bAddr"), w("idx")), tApps(tC("Nat.add"), u("ba"), w("idx")), addr,
									tCong(natTy(), natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tApps(tC("Nat.add"), x, w("idx")) }), w("bAddr"), u("ba"), eqBA),
									tCong(natTy(), natTy(), tApp(tC("Nat.add"), u("ba")), w("idx"), u("idx2"), eqIdx)))
							hr := tEqSubst(natTy(), w("addr"), addr, func(a proof.Term) proof.Term { return tApps(tC("CoreGo.HasRaceEq"), psG, vc, mkAcc(w("tid"), a, tC("CoreGo.AccessKind.write"), w("tm")), mkBool(true)) }, ps[4], eqAd)
							return tFalseRec(goal, tApp(L.eqBoolTNeF, tApps(h[7], vc, w("tm"), mkBool(true), tApp(L.vcLessRefl, vc), hr)))
						})
					})
				})
			}))
		hs := map[int]tStepMinorHandler{
			84: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tApps(wi84, vv("tid"), vv("base"), vv("idxE"), vv("rhs"), vv("bAddr"), vv("bv"), vv("s"), vv("idx"), vv("addr"), vv("val"),
					vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("vc'"), vv("fs"), vv("tm"),
					vv("gh"), vv("gh'"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("psB"), vv("psI"), vv("psR"), vv("na"), vv("obs"),
					ps[0], ps[1], ps[2], ps[3], ps[4], ps[5], ps[6], ps[7], ps[8], ps[10], ps[11])
			},
			85: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tApps(wi85, vv("tid"), vv("base"), vv("idxE"), vv("rhs"), vv("bAddr"), vv("bv"), vv("s"), vv("idx"), vv("addr"), vv("tm"), vv("l"), vv("g"),
					ps[0], ps[1], ps[2], ps[3], ps[5])
			},
		}
		mkWIRace := func(which int) tStepMinorHandler {
			return func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLams(wiBnds, func(u func(string) proof.Term) proof.Term {
					vc := tApp(tC("CoreGo.LocalState.vc"), vv("l"))
					psG := tApp(tC("CoreGo.GlobalState.pending"), vv("g"))
					addr := tApps(tC("Nat.add"), u("ba"), u("idx2"))
					vc2 := L.vcTick(vc, vv("tid"))
					goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"),
						mkLoc(tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")), vc2, tApp(tC("CoreGo.LocalState.frames"), vv("l"))),
						mkG(tApps(tC("CoreGo.heapWrite"), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), addr, u("val2")), tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), tApp(tC("CoreGo.GlobalState.chans"), vv("g")), tApp(tC("CoreGo.GlobalState.atomicVC"), vv("g")), mkCons(accTy(), mkAcc(vv("tid"), addr, tC("CoreGo.AccessKind.write"), L.vcGet(vc2, vv("tid"))), psG), tApp(tC("CoreGo.GlobalState.nextAddr"), vv("g")), tApp(tC("CoreGo.GlobalState.obs"), vv("g")))))
					return tLamPrems(wiPrems(tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), psG, vc, vv("tid"), vv("base"), vv("idxE"), vv("rhs"), u), func(h []proof.Term) proof.Term {
						names := []string{"base", "idxE", "rhs"}
						return tFalseRec(goal, noHasRace(psG, vc, vv("tid"), vv(names[which]), ps[0], h[which]))
					})
				})
			}
		}
		hs[86] = mkWIRace(0)
		hs[87] = mkWIRace(1)
		hs[88] = mkWIRace(2)
		I.invWriteIndex = e.def("RB.inv_writeIndex",
			tPis(stdGBnds(tBnd{"base", exprTy()}, tBnd{"idxE", exprTy()}, tBnd{"rhs", exprTy()}, tBnd{"ba", natTy()}, tBnd{"bv", bvTy()}, tBnd{"idx", natTy()}, tBnd{"val", valTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.index"), v("base"), v("idxE")), v("rhs"))
				addr := tApps(tC("Nat.add"), v("ba"), v("idx"))
				vc2 := L.vcTick(v("vc"), v("tid"))
				return tArrs(noGlob(v("base")), noGlob(v("idxE")), noGlob(v("rhs")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("ba")))),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("idxE")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), v("bv"), mkBool(true)))),
					tEq(natTy(), tApp(tC("CoreGo.bvToNat"), v("bv")), v("idx")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("rhs")), mkSome(valTy(), v("val"))),
					noRaceEq(v("ps"), v("vc"), v("tid"), addr, tC("CoreGo.AccessKind.write")),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
					tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
						I.mkLocFree(v("lh"), vc2, v("fs")),
						mkG(tApps(tC("CoreGo.heapWrite"), v("gh"), addr, v("val")), v("ms"), v("cs"), v("av"), mkCons(accTy(), mkAcc(v("tid"), addr, tC("CoreGo.AccessKind.write"), L.vcGet(vc2, v("tid"))), v("ps")), v("na"), v("obs")))))
			}),
			tLams(stdGBnds(tBnd{"base", exprTy()}, tBnd{"idxE", exprTy()}, tBnd{"rhs", exprTy()}, tBnd{"ba", natTy()}, tBnd{"bv", bvTy()}, tBnd{"idx", natTy()}, tBnd{"val", valTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.index"), v("base"), v("idxE")), v("rhs"))
				addr := tApps(tC("Nat.add"), v("ba"), v("idx"))
				return tLamPrems([]proof.Term{
					noGlob(v("base")), noGlob(v("idxE")), noGlob(v("rhs")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("ba")))),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("idxE")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), v("bv"), mkBool(true)))),
					tEq(natTy(), tApp(tC("CoreGo.bvToNat"), v("bv")), v("idx")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("rhs")), mkSome(valTy(), v("val"))),
					noRaceEq(v("ps"), v("vc"), v("tid"), addr, tC("CoreGo.AccessKind.write")),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
				}, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(mot, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h[8]), v("ba"), v("bv"), v("idx"), v("val"), h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7])
				})
			}))
	}

	// 16. RB.inv_send (tag 10, Steps 32, 33; requires chan is open!)
	{
		mot := defMot("RB.mot_send", 10, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return rbLocUnpack(ll, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
				return rbGUnpack(gg, func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
					return tPis([]tBnd{{"addr", natTy()}, {"val", valTy()}, {"cap", natTy()}, {"buf", listTy(chEntryTy())}, {"cvc", vcTy()}}, func(u func(string) proof.Term) proof.Term {
						vc2 := L.vcTick(vc, tt)
						newBuf := tApps(tC("List.append"), chEntryTy(), u("buf"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), u("val"), vc2), mkNil(chEntryTy())))
						newCh := tApps(tC("CoreGo.ChanState.mk"), u("cap"), mkBool(false), newBuf, u("cvc"))
						return tArrs(
							tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, sa[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), u("addr")))),
							tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, sa[1]), mkSome(valTy(), u("val"))),
							tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), cs, u("addr")), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), u("cap"), mkBool(false), u("buf"), u("cvc")))),
							tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh, ds, pan, vc2, fs),
								mkG(gh, ms, tApps(tC("CoreGo.chanWrite"), cs, u("addr"), newCh), av, ps, na, obs))))
					})
				})
			})
		})
		hs := map[int]tStepMinorHandler{
			32: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLams([]tBnd{{"ad2", natTy()}, {"v2", valTy()}, {"c2", natTy()}, {"b2", listTy(chEntryTy())}, {"cv2", vcTy()}}, func(u func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), u("ad2")))),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("vE")), mkSome(valTy(), u("v2"))),
						tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), vv("cs"), u("ad2")), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), u("b2"), u("cv2")))),
					}, func(h []proof.Term) proof.Term {
						evC := tApps(I.evalToFn, vv("lh"), vv("gh"), vv("chE"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), ps[0])
						eqA := tApps(L.valChInj, vv("addr"), u("ad2"), tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.chan"), vv("addr")), tApp(tC("CoreGo.Val.chan"), u("ad2")),
							tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), u("ad2"))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), evC), h[0])))
						evV := tApps(I.evalToFn, vv("lh"), vv("gh"), vv("vE"), mkSome(valTy(), vv("val")), ps[1])
						eqV := tApps(L.optValSomeInj, vv("val"), u("v2"), tEqTrans(optTy(valTy()), mkSome(valTy(), vv("val")), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("vE")), mkSome(valTy(), u("v2")), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("vE")), mkSome(valTy(), vv("val")), evV), h[1]))
						cl := tApps(I.clToFn, vv("cs"), vv("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), vv("buf"), vv("closeVC"))), ps[2])
						eqSt := tApps(L.optChSomeInj, tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), vv("buf"), vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), u("b2"), u("cv2")),
							tEqTrans(optTy(chTy()), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), vv("buf"), vv("closeVC"))), tApps(tC("CoreGo.chanLookup"), vv("cs"), u("ad2")), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), u("b2"), u("cv2"))),
								tEqSymm(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), vv("cs"), u("ad2")), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), vv("buf"), vv("closeVC"))),
									tEqSubst(natTy(), vv("addr"), u("ad2"), func(a proof.Term) proof.Term { return tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), vv("cs"), a), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), vv("buf"), vv("closeVC")))) }, cl, eqA)), h[2]))
						// Extract cap, buf, closeVC equalities from eqSt
						projCh := func(resTy proof.Term, pick func(func(string) proof.Term) proof.Term) proof.Term {
							return tLam("s", chTy(), func(s proof.Term) proof.Term {
								return tApps(tC("CoreGo.ChanState.rec", tL1), tLam("_", chTy(), func(proof.Term) proof.Term { return resTy }),
									tLams([]tBnd{{"c", natTy()}, {"cl", boolTy()}, {"b", listTy(chEntryTy())}, {"cv", vcTy()}}, pick), s)
							})
						}
						eqCap := tCong(chTy(), natTy(), projCh(natTy(), func(w func(string) proof.Term) proof.Term { return w("c") }), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), vv("buf"), vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), u("b2"), u("cv2")), eqSt)
						eqBuf := tCong(chTy(), listTy(chEntryTy()), projCh(listTy(chEntryTy()), func(w func(string) proof.Term) proof.Term { return w("b") }), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), vv("buf"), vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), u("b2"), u("cv2")), eqSt)
						eqCVC := tCong(chTy(), vcTy(), projCh(vcTy(), func(w func(string) proof.Term) proof.Term { return w("cv") }), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), vv("buf"), vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), u("b2"), u("cv2")), eqSt)
						vc2 := L.vcTick(vv("vc"), vv("tid"))
						hvt := tEqSymm(vcTy(), vc2, vv("vc'"), tApps(I.vcTickToFn, vv("vc"), vv("tid"), vv("vc'"), ps[4]))
						nb1 := tApps(tC("List.append"), chEntryTy(), vv("buf"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), vv("vc'")), mkNil(chEntryTy())))
						nb2 := tApps(tC("List.append"), chEntryTy(), u("b2"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), u("v2"), vc2), mkNil(chEntryTy())))
						eqNB := tEqTrans(listTy(chEntryTy()), nb1,
							tApps(tC("List.append"), chEntryTy(), u("b2"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), vv("vc'")), mkNil(chEntryTy()))), nb2,
							tCong(listTy(chEntryTy()), listTy(chEntryTy()), tLam("b", listTy(chEntryTy()), func(b proof.Term) proof.Term { return tApps(tC("List.append"), chEntryTy(), b, mkCons(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), vv("vc'")), mkNil(chEntryTy()))) }), vv("buf"), u("b2"), eqBuf),
							tEqTrans(listTy(chEntryTy()),
								tApps(tC("List.append"), chEntryTy(), u("b2"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), vv("vc'")), mkNil(chEntryTy()))),
								tApps(tC("List.append"), chEntryTy(), u("b2"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), u("v2"), vv("vc'")), mkNil(chEntryTy()))), nb2,
								tCong(valTy(), listTy(chEntryTy()), tLam("x", valTy(), func(x proof.Term) proof.Term { return tApps(tC("List.append"), chEntryTy(), u("b2"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), x, vv("vc'")), mkNil(chEntryTy()))) }), vv("val"), u("v2"), eqV),
								tCong(vcTy(), listTy(chEntryTy()), tLam("x", vcTy(), func(x proof.Term) proof.Term { return tApps(tC("List.append"), chEntryTy(), u("b2"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), u("v2"), x), mkNil(chEntryTy()))) }), vv("vc'"), vc2, hvt)))
						ch1 := tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), nb1, vv("closeVC"))
						ch2 := tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), nb2, u("cv2"))
						eqCh := tEqTrans(chTy(), ch1, tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), nb1, vv("closeVC")), ch2,
							tCong(natTy(), chTy(), tLam("c", natTy(), func(c proof.Term) proof.Term { return tApps(tC("CoreGo.ChanState.mk"), c, mkBool(false), nb1, vv("closeVC")) }), vv("cap"), u("c2"), eqCap),
							tEqTrans(chTy(), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), nb1, vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), nb2, vv("closeVC")), ch2,
								tCong(listTy(chEntryTy()), chTy(), tLam("b", listTy(chEntryTy()), func(b proof.Term) proof.Term { return tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), b, vv("closeVC")) }), nb1, nb2, eqNB),
								tCong(vcTy(), chTy(), tLam("cv", vcTy(), func(cv proof.Term) proof.Term { return tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), nb2, cv) }), vv("closeVC"), u("cv2"), eqCVC)))
						cs2 := tApps(tC("CoreGo.chanWrite"), vv("cs"), u("ad2"), ch2)
						hcs := tEqTrans(chMapTy(), vv("cs'"), tApps(tC("CoreGo.chanWrite"), vv("cs"), vv("addr"), ch1), cs2,
							tEqSymm(chMapTy(), tApps(tC("CoreGo.chanWrite"), vv("cs"), vv("addr"), ch1), vv("cs'"), tApps(I.cwToFn, vv("cs"), vv("addr"), ch1, vv("cs'"), ps[5])),
							tEqTrans(chMapTy(), tApps(tC("CoreGo.chanWrite"), vv("cs"), vv("addr"), ch1), tApps(tC("CoreGo.chanWrite"), vv("cs"), u("ad2"), ch1), cs2,
								tCong(natTy(), chMapTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return tApps(tC("CoreGo.chanWrite"), vv("cs"), a, ch1) }), vv("addr"), u("ad2"), eqA),
								tCong(chTy(), chMapTy(), tLam("ch", chTy(), func(ch proof.Term) proof.Term { return tApps(tC("CoreGo.chanWrite"), vv("cs"), u("ad2"), ch) }), ch1, ch2, eqCh)))
						return tEqTrans(cfgTy(),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs"))),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs"))),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), cs2, vv("av"), vv("ps"), vv("na"), vv("obs"))),
							tCong(vcTy(), cfgTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), x, vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs"))) }), vv("vc'"), vc2, hvt),
							tCong(chMapTy(), cfgTy(), tLam("c", chMapTy(), func(c proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), c, vv("av"), vv("ps"), vv("na"), vv("obs"))) }), vv("cs'"), cs2, hcs))
					})
				})
			},
			33: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLams([]tBnd{{"ad2", natTy()}, {"v2", valTy()}, {"c2", natTy()}, {"b2", listTy(chEntryTy())}, {"cv2", vcTy()}}, func(u func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), u("ad2")))),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("vE")), mkSome(valTy(), u("v2"))),
						tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), tApp(tC("CoreGo.GlobalState.chans"), vv("g")), u("ad2")), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), u("b2"), u("cv2")))),
					}, func(h []proof.Term) proof.Term {
						evC := tApps(I.evalToFn, tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("chE"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), ps[0])
						eqA := tApps(L.valChInj, vv("addr"), u("ad2"), tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.chan"), vv("addr")), tApp(tC("CoreGo.Val.chan"), u("ad2")),
							tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), u("ad2"))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), evC), h[0])))
						cl := tApps(I.clToFn, tApp(tC("CoreGo.GlobalState.chans"), vv("g")), vv("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("closeVC"))), ps[1])
						eqSt := tApps(L.optChSomeInj, tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), u("b2"), u("cv2")),
							tEqTrans(optTy(chTy()), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("closeVC"))), tApps(tC("CoreGo.chanLookup"), tApp(tC("CoreGo.GlobalState.chans"), vv("g")), u("ad2")), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), u("b2"), u("cv2"))),
								tEqSymm(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), tApp(tC("CoreGo.GlobalState.chans"), vv("g")), u("ad2")), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("closeVC"))),
									tEqSubst(natTy(), vv("addr"), u("ad2"), func(a proof.Term) proof.Term { return tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), tApp(tC("CoreGo.GlobalState.chans"), vv("g")), a), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("closeVC")))) }, cl, eqA)), h[2]))
						hTF := tApps(L.chStateClosedI, vv("cap"), mkBool(true), vv("buf"), vv("closeVC"), u("c2"), mkBool(false), u("b2"), u("cv2"), eqSt)
						vc2 := L.vcTick(tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid"))
						newBuf := tApps(tC("List.append"), chEntryTy(), u("b2"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), u("v2"), vc2), mkNil(chEntryTy())))
						newCh := tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), newBuf, u("cv2"))
						goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"),
							mkLoc(tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")), vc2, tApp(tC("CoreGo.LocalState.frames"), vv("l"))),
							mkG(tApp(tC("CoreGo.GlobalState.heap"), vv("g")), tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), tApps(tC("CoreGo.chanWrite"), tApp(tC("CoreGo.GlobalState.chans"), vv("g")), u("ad2"), newCh), tApp(tC("CoreGo.GlobalState.atomicVC"), vv("g")), tApp(tC("CoreGo.GlobalState.pending"), vv("g")), tApp(tC("CoreGo.GlobalState.nextAddr"), vv("g")), tApp(tC("CoreGo.GlobalState.obs"), vv("g")))))
						return tFalseRec(goal, tApp(L.eqBoolTNeF, hTF))
					})
				})
			},
		}
		I.invSend = e.def("RB.inv_send",
			tPis(stdGBnds(tBnd{"chE", exprTy()}, tBnd{"vE", exprTy()}, tBnd{"addr", natTy()}, tBnd{"val", valTy()}, tBnd{"cap", natTy()}, tBnd{"buf", listTy(chEntryTy())}, tBnd{"cvc", vcTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.send"), v("chE"), v("vE"))
				vc2 := L.vcTick(v("vc"), v("tid"))
				newBuf := tApps(tC("List.append"), chEntryTy(), v("buf"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), v("val"), vc2), mkNil(chEntryTy())))
				newCh := tApps(tC("CoreGo.ChanState.mk"), v("cap"), mkBool(false), newBuf, v("cvc"))
				return tArrs(
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), v("addr")))),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("vE")), mkSome(valTy(), v("val"))),
					tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), v("cs"), v("addr")), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), v("cap"), mkBool(false), v("buf"), v("cvc")))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
					tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), I.mkLocFree(v("lh"), vc2, v("fs")),
						mkG(v("gh"), v("ms"), tApps(tC("CoreGo.chanWrite"), v("cs"), v("addr"), newCh), v("av"), v("ps"), v("na"), v("obs")))))
			}),
			tLams(stdGBnds(tBnd{"chE", exprTy()}, tBnd{"vE", exprTy()}, tBnd{"addr", natTy()}, tBnd{"val", valTy()}, tBnd{"cap", natTy()}, tBnd{"buf", listTy(chEntryTy())}, tBnd{"cvc", vcTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.send"), v("chE"), v("vE"))
				return tLamPrems([]proof.Term{
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), v("addr")))),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("vE")), mkSome(valTy(), v("val"))),
					tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), v("cs"), v("addr")), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), v("cap"), mkBool(false), v("buf"), v("cvc")))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
				}, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(mot, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h[3]), v("addr"), v("val"), v("cap"), v("buf"), v("cvc"), h[0], h[1], h[2])
				})
			}))
	}

	// 17. RB.inv_recv (Steps 34, 35; also kills Step 5/6 on Expr.recv; chan is open!)
	{
		rcPost := e.def("RB.rc_post", tArrs(natTy(), natTy(), exprTy(), locTy(), gTy(), cfgTy(), tProp),
			tLams([]tBnd{{"tt", natTy()}, {"dst", natTy()}, {"chE", exprTy()}, {"ll", locTy()}, {"gg", gTy()}, {"cc2", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
				return rbLocUnpack(w("ll"), func(lh, ds, pan, vc, fs proof.Term) proof.Term {
					return rbGUnpack(w("gg"), func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
						return tPis([]tBnd{{"addr", natTy()}, {"cap", natTy()}, {"buf", listTy(chEntryTy())}, {"cvc", vcTy()}}, func(u func(string) proof.Term) proof.Term {
							return tArrs(
								tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, w("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), u("addr")))),
								tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), cs, u("addr")), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), u("cap"), mkBool(false), u("buf"), u("cvc")))),
								tEx(valTy(), tLam("val", valTy(), func(val proof.Term) proof.Term {
									return tEx(vcTy(), tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
										return tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term {
											vc2 := L.vcTick(L.vcJoin(vc, msgVC), w("tt"))
											newCh := tApps(tC("CoreGo.ChanState.mk"), u("cap"), mkBool(false), rest, u("cvc"))
											return tAnd(tEq(listTy(chEntryTy()), u("buf"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), val, msgVC), rest)),
												tEq(cfgTy(), w("cc2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
													mkLoc(tApps(tC("CoreGo.heapWrite"), lh, w("dst"), val), ds, pan, vc2, fs),
													mkG(gh, ms, tApps(tC("CoreGo.chanWrite"), cs, u("addr"), newCh), av, ps, na, obs))))
										}))
									}))
								})))
						})
					})
				})
			}))
		mot := defMot("RB.mot_recv", 2, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
				1: func(la, _ []proof.Term) proof.Term {
					return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
						13: func(ra, _ []proof.Term) proof.Term { return tApps(rcPost, tt, la[0], ra[0], ll, gg, cc2) },
					}, sa[1])
				},
			}, sa[0])
		})
		rcBnds := []tBnd{{"ad2", natTy()}, {"c2", natTy()}, {"b2", listTy(chEntryTy())}, {"cv2", vcTy()}}
		rcGoal := func(lh, ds, pan, vc, fs, gh, ms, cs, av, ps, na, obs, tid, dst proof.Term, u func(string) proof.Term) proof.Term {
			return tEx(valTy(), tLam("val", valTy(), func(val proof.Term) proof.Term {
				return tEx(vcTy(), tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
					return tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term {
						vc2 := L.vcTick(L.vcJoin(vc, msgVC), tid)
						newCh := tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), rest, u("cv2"))
						return tAnd(tEq(listTy(chEntryTy()), u("b2"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), val, msgVC), rest)),
							tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"),
								mkLoc(tApps(tC("CoreGo.heapWrite"), lh, dst, val), ds, pan, vc2, fs),
								mkG(gh, ms, tApps(tC("CoreGo.chanWrite"), cs, u("ad2"), newCh), av, ps, na, obs))))
					}))
				}))
			}))
		}
		_ = rcGoal
		c5Bnds := []tBnd{{"tid", natTy()}, {"id", natTy()}, {"rhs", exprTy()}, {"v", valTy()},
			{"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()},
			{"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()},
			{"ps", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}
		c6Bnds := []tBnd{{"tid", natTy()}, {"id", natTy()}, {"rhs", exprTy()}, {"l", locTy()}, {"g", gTy()}}
		rc5 := e.def("RB.rc_case5",
			tPis(c5Bnds, func(w func(string) proof.Term) proof.Term {
				return tArr(mkEvalW(w("lh"), w("gh"), w("rhs"), mkSome(valTy(), w("v"))),
					tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
						13: func(ra, _ []proof.Term) proof.Term {
							return tApps(rcPost, w("tid"), w("id"), ra[0], mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs")),
								mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs"))))
						},
					}, w("rhs")))
			}),
			tLams(c5Bnds, func(w func(string) proof.Term) proof.Term {
				return tLam("hEv", mkEvalW(w("lh"), w("gh"), w("rhs"), mkSome(valTy(), w("v"))), func(hEv proof.Term) proof.Term {
					return tApp(tExprCases(w("rhs"), func(rx proof.Term) proof.Term {
						return tArr(mkEvalW(w("lh"), w("gh"), rx, mkSome(valTy(), w("v"))),
							tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
								13: func(ra, _ []proof.Term) proof.Term {
									return tApps(rcPost, w("tid"), w("id"), ra[0], mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs")),
										mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs"))))
								},
							}, rx))
					}, func(idx int, rx proof.Term, ra []proof.Term) proof.Term {
						return tLam("hev", mkEvalW(w("lh"), w("gh"), rx, mkSome(valTy(), w("v"))), func(hev proof.Term) proof.Term {
							if idx != 13 {
								return tTrueIntro()
							}
							return tLams(rcBnds, func(u func(string) proof.Term) proof.Term {
								goal := tEx(valTy(), tLam("val", valTy(), func(val proof.Term) proof.Term {
									return tEx(vcTy(), tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
										return tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term {
											vc2 := L.vcTick(L.vcJoin(w("vc"), msgVC), w("tid"))
											newCh := tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), rest, u("cv2"))
											return tAnd(tEq(listTy(chEntryTy()), u("b2"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), val, msgVC), rest)),
												tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs"))),
													mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), w("lh"), w("id"), val), w("ds"), w("pan"), vc2, w("fs")), mkG(w("gh"), w("ms"), tApps(tC("CoreGo.chanWrite"), w("cs"), u("ad2"), newCh), w("av"), w("ps"), w("na"), w("obs")))))
										}))
									}))
								}))
								return tLamPrems([]proof.Term{
									tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), w("lh"), w("gh"), ra[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), u("ad2")))),
									tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), w("cs"), u("ad2")), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), u("b2"), u("cv2")))),
								}, func([]proof.Term) proof.Term {
									return tFalseRec(goal, tEqSubst(optTy(valTy()), mkNone(valTy()), mkSome(valTy(), w("v")), func(o proof.Term) proof.Term { return isOptNone(valTy(), o) }, tTrueIntro(), tApps(I.evalToFn, w("lh"), w("gh"), rx, mkSome(valTy(), w("v")), hev)))
								})
							})
						})
					}), hEv)
				})
			}))
		rc6 := e.def("RB.rc_case6",
			tPis(c6Bnds, func(w func(string) proof.Term) proof.Term {
				return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), w("rhs")),
					tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
						13: func(ra, _ []proof.Term) proof.Term { return tApps(rcPost, w("tid"), w("id"), ra[0], w("l"), w("g"), tC("CoreGo.Config.ub")) },
					}, w("rhs")))
			}),
			tLams(c6Bnds, func(w func(string) proof.Term) proof.Term {
				return tLam("hR", tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), w("rhs")), func(hR proof.Term) proof.Term {
					return tApp(tExprCases(w("rhs"), func(rx proof.Term) proof.Term {
						return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), rx),
							tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
								13: func(ra, _ []proof.Term) proof.Term { return tApps(rcPost, w("tid"), w("id"), ra[0], w("l"), w("g"), tC("CoreGo.Config.ub")) },
							}, rx))
					}, func(idx int, rx proof.Term, ra []proof.Term) proof.Term {
						return tLam("hr", tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), rx), func(hr proof.Term) proof.Term {
							if idx != 13 {
								return tTrueIntro()
							}
							return rbLocUnpack(w("l"), func(lh, ds, pan, vc, fs proof.Term) proof.Term {
								return rbGUnpack(w("g"), func(gh, ms, cs, av, ps2, na, obs proof.Term) proof.Term {
									return tLams(rcBnds, func(u func(string) proof.Term) proof.Term {
										return tLamPrems([]proof.Term{
											tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, ra[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), u("ad2")))),
											tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), cs, u("ad2")), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), u("b2"), u("cv2")))),
										}, func([]proof.Term) proof.Term {
											return tFalseRec(rcGoal(lh, ds, pan, vc, fs, gh, ms, cs, av, ps2, na, obs, w("tid"), w("id"), u), tApps(tC("RB.no_race_sir"), ps2, vc, w("tid"), rx, hr, tTrueIntro()))
										})
									})
								})
							})
						})
					}), hR)
				})
			}))
		hs := map[int]tStepMinorHandler{
			5: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tApps(rc5, vv("tid"), vv("id"), vv("rhs"), vv("v"), vv("lh"), vv("lh'"), vv("ds"), vv("pan"), vv("vc"), vv("vc'"), vv("fs"), vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("ps'"), vv("na"), vv("obs"), ps[2])
			},
			6: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tApps(rc6, vv("tid"), vv("id"), vv("rhs"), vv("l"), vv("g"), ps[0])
			},
			34: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLams(rcBnds, func(u func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), u("ad2")))),
						tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), vv("cs"), u("ad2")), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), u("b2"), u("cv2")))),
					}, func(h []proof.Term) proof.Term {
						evC := tApps(I.evalToFn, vv("lh"), vv("gh"), vv("chE"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), ps[0])
						eqA := tApps(L.valChInj, vv("addr"), u("ad2"), tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.chan"), vv("addr")), tApp(tC("CoreGo.Val.chan"), u("ad2")),
							tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), u("ad2"))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), evC), h[0])))
						cl := tApps(I.clToFn, vv("cs"), vv("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), vv("msgVC")), vv("rest")), vv("closeVC"))), ps[1])
						eqSt := tApps(L.optChSomeInj,
							tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), vv("msgVC")), vv("rest")), vv("closeVC")),
							tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), u("b2"), u("cv2")),
							tEqTrans(optTy(chTy()),
								mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), vv("msgVC")), vv("rest")), vv("closeVC"))),
								tApps(tC("CoreGo.chanLookup"), vv("cs"), u("ad2")),
								mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), u("b2"), u("cv2"))),
								tEqSymm(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), vv("cs"), u("ad2")),
									mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), vv("msgVC")), vv("rest")), vv("closeVC"))),
									tEqSubst(natTy(), vv("addr"), u("ad2"), func(a proof.Term) proof.Term { return tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), vv("cs"), a), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), vv("msgVC")), vv("rest")), vv("closeVC")))) }, cl, eqA)),
								h[1]))
						projCh := func(resTy proof.Term, pick func(func(string) proof.Term) proof.Term) proof.Term {
							return tLam("s", chTy(), func(s proof.Term) proof.Term {
								return tApps(tC("CoreGo.ChanState.rec", tL1), tLam("_", chTy(), func(proof.Term) proof.Term { return resTy }),
									tLams([]tBnd{{"c", natTy()}, {"cl", boolTy()}, {"b", listTy(chEntryTy())}, {"cv", vcTy()}}, pick), s)
							})
						}
						st1 := tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), vv("msgVC")), vv("rest")), vv("closeVC"))
						st2 := tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), u("b2"), u("cv2"))
						eqCap := tCong(chTy(), natTy(), projCh(natTy(), func(w func(string) proof.Term) proof.Term { return w("c") }), st1, st2, eqSt)
						eqCl := tCong(chTy(), boolTy(), projCh(boolTy(), func(w func(string) proof.Term) proof.Term { return w("cl") }), st1, st2, eqSt)
						eqBuf := tEqSymm(listTy(chEntryTy()), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), vv("msgVC")), vv("rest")), u("b2"),
							tCong(chTy(), listTy(chEntryTy()), projCh(listTy(chEntryTy()), func(w func(string) proof.Term) proof.Term { return w("b") }), st1, st2, eqSt))
						eqCVC := tCong(chTy(), vcTy(), projCh(vcTy(), func(w func(string) proof.Term) proof.Term { return w("cv") }), st1, st2, eqSt)
						eqJ := tEqSymm(vcTy(), L.vcJoin(vv("vc"), vv("msgVC")), vv("vcJ"), tApps(I.vcJoinToFn, vv("vc"), vv("msgVC"), vv("vcJ"), ps[2]))
						vc2 := L.vcTick(L.vcJoin(vv("vc"), vv("msgVC")), vv("tid"))
						hvt := tEqTrans(vcTy(), vv("vc'"), L.vcTick(vv("vcJ"), vv("tid")), vc2,
							tEqSymm(vcTy(), L.vcTick(vv("vcJ"), vv("tid")), vv("vc'"), tApps(I.vcTickToFn, vv("vcJ"), vv("tid"), vv("vc'"), ps[3])),
							tCong(vcTy(), vcTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return L.vcTick(x, vv("tid")) }), vv("vcJ"), L.vcJoin(vv("vc"), vv("msgVC")), eqJ))
						lh2 := tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vv("val"))
						hhw := tEqSymm(heapTy(), lh2, vv("lh'"), tApps(I.hwToFn, vv("lh"), vv("dst"), vv("val"), vv("lh'"), ps[4]))
						ch1 := tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), vv("rest"), vv("closeVC"))
						ch2 := tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), vv("rest"), u("cv2"))
						eqCh := tEqTrans(chTy(), ch1, tApps(tC("CoreGo.ChanState.mk"), u("c2"), vv("closed"), vv("rest"), vv("closeVC")), ch2,
							tCong(natTy(), chTy(), tLam("c", natTy(), func(c proof.Term) proof.Term { return tApps(tC("CoreGo.ChanState.mk"), c, vv("closed"), vv("rest"), vv("closeVC")) }), vv("cap"), u("c2"), eqCap),
							tEqTrans(chTy(), tApps(tC("CoreGo.ChanState.mk"), u("c2"), vv("closed"), vv("rest"), vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), vv("rest"), vv("closeVC")), ch2,
								tCong(boolTy(), chTy(), tLam("b", boolTy(), func(b proof.Term) proof.Term { return tApps(tC("CoreGo.ChanState.mk"), u("c2"), b, vv("rest"), vv("closeVC")) }), vv("closed"), mkBool(false), eqCl),
								tCong(vcTy(), chTy(), tLam("cv", vcTy(), func(cv proof.Term) proof.Term { return tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), vv("rest"), cv) }), vv("closeVC"), u("cv2"), eqCVC)))
						cs2 := tApps(tC("CoreGo.chanWrite"), vv("cs"), u("ad2"), ch2)
						hcs := tEqTrans(chMapTy(), vv("cs'"), tApps(tC("CoreGo.chanWrite"), vv("cs"), vv("addr"), ch1), cs2,
							tEqSymm(chMapTy(), tApps(tC("CoreGo.chanWrite"), vv("cs"), vv("addr"), ch1), vv("cs'"), tApps(I.cwToFn, vv("cs"), vv("addr"), ch1, vv("cs'"), ps[5])),
							tEqTrans(chMapTy(), tApps(tC("CoreGo.chanWrite"), vv("cs"), vv("addr"), ch1), tApps(tC("CoreGo.chanWrite"), vv("cs"), u("ad2"), ch1), cs2,
								tCong(natTy(), chMapTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return tApps(tC("CoreGo.chanWrite"), vv("cs"), a, ch1) }), vv("addr"), u("ad2"), eqA),
								tCong(chTy(), chMapTy(), tLam("ch", chTy(), func(ch proof.Term) proof.Term { return tApps(tC("CoreGo.chanWrite"), vv("cs"), u("ad2"), ch) }), ch1, ch2, eqCh)))
						eqCfg := tEqTrans(cfgTy(),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs"))),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs"))),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), cs2, vv("av"), vv("ps"), vv("na"), vv("obs"))),
							tCong(locTy(), cfgTy(), tLam("l0", locTy(), func(l0 proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), l0, mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs"))) }),
								mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")),
								tEqTrans(locTy(), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(lh2, vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")),
									tCong(heapTy(), locTy(), tLam("h0", heapTy(), func(h0 proof.Term) proof.Term { return mkLoc(h0, vv("ds"), vv("pan"), vv("vc'"), vv("fs")) }), vv("lh'"), lh2, hhw),
									tCong(vcTy(), locTy(), tLam("v0", vcTy(), func(v0 proof.Term) proof.Term { return mkLoc(lh2, vv("ds"), vv("pan"), v0, vv("fs")) }), vv("vc'"), vc2, hvt))),
							tCong(chMapTy(), cfgTy(), tLam("c", chMapTy(), func(c proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), c, vv("av"), vv("ps"), vv("na"), vv("obs"))) }), vv("cs'"), cs2, hcs))
						pR := func(rest proof.Term) proof.Term {
							return tAnd(tEq(listTy(chEntryTy()), u("b2"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), vv("msgVC")), rest)),
								tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs"))),
									mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), tApps(tC("CoreGo.chanWrite"), vv("cs"), u("ad2"), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), rest, u("cv2"))), vv("av"), vv("ps"), vv("na"), vv("obs")))))
						}
						pM := func(msgVC proof.Term) proof.Term {
							return tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term {
								v2 := L.vcTick(L.vcJoin(vv("vc"), msgVC), vv("tid"))
								return tAnd(tEq(listTy(chEntryTy()), u("b2"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), msgVC), rest)),
									tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs"))),
										mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), v2, vv("fs")), mkG(vv("gh"), vv("ms"), tApps(tC("CoreGo.chanWrite"), vv("cs"), u("ad2"), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), rest, u("cv2"))), vv("av"), vv("ps"), vv("na"), vv("obs")))))
							}))
						}
						pV := func(val proof.Term) proof.Term {
							return tEx(vcTy(), tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
								return tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term {
									v2 := L.vcTick(L.vcJoin(vv("vc"), msgVC), vv("tid"))
									return tAnd(tEq(listTy(chEntryTy()), u("b2"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), val, msgVC), rest)),
										tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs"))),
											mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), val), vv("ds"), vv("pan"), v2, vv("fs")), mkG(vv("gh"), vv("ms"), tApps(tC("CoreGo.chanWrite"), vv("cs"), u("ad2"), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), rest, u("cv2"))), vv("av"), vv("ps"), vv("na"), vv("obs")))))
								}))
							}))
						}
						return tExI(valTy(), tLam("val", valTy(), pV), vv("val"),
							tExI(vcTy(), tLam("msgVC", vcTy(), pM), vv("msgVC"),
								tExI(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), pR), vv("rest"),
									tAndI(tEq(listTy(chEntryTy()), u("b2"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), vv("msgVC")), vv("rest"))),
										tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs"))),
											mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), cs2, vv("av"), vv("ps"), vv("na"), vv("obs")))),
										eqBuf, eqCfg))))
					})
				})
			},
			35: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLams(rcBnds, func(u func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), u("ad2")))),
						tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), vv("cs"), u("ad2")), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), u("b2"), u("cv2")))),
					}, func(h []proof.Term) proof.Term {
						evC := tApps(I.evalToFn, vv("lh"), vv("gh"), vv("chE"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), ps[0])
						eqA := tApps(L.valChInj, vv("addr"), u("ad2"), tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.chan"), vv("addr")), tApp(tC("CoreGo.Val.chan"), u("ad2")),
							tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), u("ad2"))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), evC), h[0])))
						cl := tApps(I.clToFn, vv("cs"), vv("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), mkNil(chEntryTy()), vv("closeVC"))), ps[1])
						eqSt := tApps(L.optChSomeInj, tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), mkNil(chEntryTy()), vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), u("b2"), u("cv2")),
							tEqTrans(optTy(chTy()), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), mkNil(chEntryTy()), vv("closeVC"))), tApps(tC("CoreGo.chanLookup"), vv("cs"), u("ad2")), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), u("b2"), u("cv2"))),
								tEqSymm(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), vv("cs"), u("ad2")), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), mkNil(chEntryTy()), vv("closeVC"))),
									tEqSubst(natTy(), vv("addr"), u("ad2"), func(a proof.Term) proof.Term { return tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), vv("cs"), a), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), mkNil(chEntryTy()), vv("closeVC")))) }, cl, eqA)), h[1]))
						hTF := tApps(L.chStateClosedI, vv("cap"), mkBool(true), mkNil(chEntryTy()), vv("closeVC"), u("c2"), mkBool(false), u("b2"), u("cv2"), eqSt)
						goal := tEx(valTy(), tLam("val", valTy(), func(val proof.Term) proof.Term {
							return tEx(vcTy(), tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
								return tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term {
									v2 := L.vcTick(L.vcJoin(vv("vc"), msgVC), vv("tid"))
									return tAnd(tEq(listTy(chEntryTy()), u("b2"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), val, msgVC), rest)),
										tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))),
											mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), val), vv("ds"), vv("pan"), v2, vv("fs")), mkG(vv("gh"), vv("ms"), tApps(tC("CoreGo.chanWrite"), vv("cs"), u("ad2"), tApps(tC("CoreGo.ChanState.mk"), u("c2"), mkBool(false), rest, u("cv2"))), vv("av"), vv("ps"), vv("na"), vv("obs")))))
								}))
							}))
						}))
						return tFalseRec(goal, tApp(L.eqBoolTNeF, hTF))
					})
				})
			},
		}
		I.invRecv = e.def("RB.inv_recv",
			tPis(stdGBnds(tBnd{"dst", natTy()}, tBnd{"dstTy", tyTy()}, tBnd{"chE", exprTy()}, tBnd{"addr", natTy()}, tBnd{"cap", natTy()}, tBnd{"buf", listTy(chEntryTy())}, tBnd{"cvc", vcTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApp(tC("CoreGo.Expr.recv"), v("chE")))
				return tArrs(
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), v("addr")))),
					tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), v("cs"), v("addr")), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), v("cap"), mkBool(false), v("buf"), v("cvc")))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
					tEx(valTy(), tLam("val", valTy(), func(val proof.Term) proof.Term {
						return tEx(vcTy(), tLam("msgVC", vcTy(), func(msgVC proof.Term) proof.Term {
							return tEx(listTy(chEntryTy()), tLam("rest", listTy(chEntryTy()), func(rest proof.Term) proof.Term {
								vc2 := L.vcTick(L.vcJoin(v("vc"), msgVC), v("tid"))
								newCh := tApps(tC("CoreGo.ChanState.mk"), v("cap"), mkBool(false), rest, v("cvc"))
								return tAnd(tEq(listTy(chEntryTy()), v("buf"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), val, msgVC), rest)),
									tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
										I.mkLocFree(tApps(tC("CoreGo.heapWrite"), v("lh"), v("dst"), val), vc2, v("fs")),
										mkG(v("gh"), v("ms"), tApps(tC("CoreGo.chanWrite"), v("cs"), v("addr"), newCh), v("av"), v("ps"), v("na"), v("obs")))))
							}))
						}))
					})))
			}),
			tLams(stdGBnds(tBnd{"dst", natTy()}, tBnd{"dstTy", tyTy()}, tBnd{"chE", exprTy()}, tBnd{"addr", natTy()}, tBnd{"cap", natTy()}, tBnd{"buf", listTy(chEntryTy())}, tBnd{"cvc", vcTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApp(tC("CoreGo.Expr.recv"), v("chE")))
				return tLamPrems([]proof.Term{
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), v("addr")))),
					tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), v("cs"), v("addr")), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), v("cap"), mkBool(false), v("buf"), v("cvc")))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
				}, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(mot, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h[2]), v("addr"), v("cap"), v("buf"), v("cvc"), h[0], h[1])
				})
			}))
	}

	// 18. RB.inv_if (Steps 12, 13, 14)
	{
		mot := defMot("RB.mot_if", 5, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return rbLocUnpack(ll, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
				return rbGUnpack(gg, func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
					return tPi("b", boolTy(), func(b proof.Term) proof.Term {
						target := tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return stmtTy() }), sa[2], sa[1], b)
						return tArrs(noGlob(sa[0]),
							tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, sa[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), b))),
							tEq(cfgTy(), cc2, mkRunCfg(target, mkLoc(lh, ds, pan, L.vcTick(vc, tt), fs), gg)))
					})
				})
			})
		})
		hs := map[int]tStepMinorHandler{
			12: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				vc2 := L.vcTick(vv("vc"), vv("tid"))
				g0 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
				l1 := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs"))
				g1 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))
				l0t := mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs"))
				return tLam("b", boolTy(), func(b proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						noGlob(vv("c")),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), b))),
					}, func(h []proof.Term) proof.Term {
						ev := tApps(I.evalToFn, vv("lh"), vv("gh"), vv("c"), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true))), ps[2])
						eqB := tApps(L.valBoolInj, mkBool(true), b, tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.bool"), mkBool(true)), tApp(tC("CoreGo.Val.bool"), b),
							tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), b)), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true))), ev), h[1])))
						hvt := tEqSymm(vcTy(), vc2, vv("vc'"), tApps(I.vcTickToFn, vv("vc"), vv("tid"), vv("vc'"), ps[0]))
						hpse := noRaceId(vv("ps"), vv("vc'"), vv("tid"), vv("c"), vv("ps'"), ps[1], h[0])
						eqSt := tEqTrans(cfgTy(),
							mkRunCfg(vv("s1"), l1, g1),
							mkRunCfg(vv("s1"), l0t, g1),
							mkRunCfg(vv("s1"), l0t, g0),
							tCong(vcTy(), cfgTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return mkRunCfg(vv("s1"), mkLoc(vv("lh"), vv("ds"), vv("pan"), x, vv("fs")), g1) }), vv("vc'"), vc2, hvt),
							tCong(listTy(accTy()), cfgTy(), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return mkRunCfg(vv("s1"), l0t, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), p0, vv("na"), vv("obs"))) }), vv("ps'"), vv("ps"), hpse))
						return tEqSubst(boolTy(), mkBool(true), b, func(bx proof.Term) proof.Term {
							return tEq(cfgTy(), mkRunCfg(vv("s1"), l1, g1), mkRunCfg(tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return stmtTy() }), vv("s2"), vv("s1"), bx), l0t, g0))
						}, eqSt, eqB)
					})
				})
			},
			13: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				vc2 := L.vcTick(vv("vc"), vv("tid"))
				g0 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
				l1 := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs"))
				g1 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))
				l0t := mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs"))
				return tLam("b", boolTy(), func(b proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						noGlob(vv("c")),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), b))),
					}, func(h []proof.Term) proof.Term {
						ev := tApps(I.evalToFn, vv("lh"), vv("gh"), vv("c"), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false))), ps[2])
						eqB := tApps(L.valBoolInj, mkBool(false), b, tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.bool"), mkBool(false)), tApp(tC("CoreGo.Val.bool"), b),
							tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), b)), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false))), ev), h[1])))
						hvt := tEqSymm(vcTy(), vc2, vv("vc'"), tApps(I.vcTickToFn, vv("vc"), vv("tid"), vv("vc'"), ps[0]))
						hpse := noRaceId(vv("ps"), vv("vc'"), vv("tid"), vv("c"), vv("ps'"), ps[1], h[0])
						eqSt := tEqTrans(cfgTy(),
							mkRunCfg(vv("s2"), l1, g1),
							mkRunCfg(vv("s2"), l0t, g1),
							mkRunCfg(vv("s2"), l0t, g0),
							tCong(vcTy(), cfgTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return mkRunCfg(vv("s2"), mkLoc(vv("lh"), vv("ds"), vv("pan"), x, vv("fs")), g1) }), vv("vc'"), vc2, hvt),
							tCong(listTy(accTy()), cfgTy(), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return mkRunCfg(vv("s2"), l0t, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), p0, vv("na"), vv("obs"))) }), vv("ps'"), vv("ps"), hpse))
						return tEqSubst(boolTy(), mkBool(false), b, func(bx proof.Term) proof.Term {
							return tEq(cfgTy(), mkRunCfg(vv("s2"), l1, g1), mkRunCfg(tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return stmtTy() }), vv("s2"), vv("s1"), bx), l0t, g0))
						}, eqSt, eqB)
					})
				})
			},
			14: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLam("b", boolTy(), func(b proof.Term) proof.Term {
					target := tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return stmtTy() }), vv("s2"), vv("s1"), b)
					l0t := mkLoc(tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")), L.vcTick(tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid")), tApp(tC("CoreGo.LocalState.frames"), vv("l")))
					return tLamPrems([]proof.Term{
						noGlob(vv("c")),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), b))),
					}, func(h []proof.Term) proof.Term {
						return tFalseRec(tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(target, l0t, vv("g"))), noHasRace(tApp(tC("CoreGo.GlobalState.pending"), vv("g")), tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid"), vv("c"), ps[0], h[0]))
					})
				})
			},
		}
		I.invIf = e.def("RB.inv_if",
			tPis(stdGBnds(tBnd{"cond", exprTy()}, tBnd{"tBr", stmtTy()}, tBnd{"eBr", stmtTy()}, tBnd{"b", boolTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.if"), v("cond"), v("tBr"), v("eBr"))
				target := tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return stmtTy() }), v("eBr"), v("tBr"), v("b"))
				return tArrs(noGlob(v("cond")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("cond")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), v("b")))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
					tEq(cfgTy(), v("c2"), mkRunCfg(target, I.mkLocFree(v("lh"), L.vcTick(v("vc"), v("tid")), v("fs")), mkStdG(v))))
			}),
			tLams(stdGBnds(tBnd{"cond", exprTy()}, tBnd{"tBr", stmtTy()}, tBnd{"eBr", stmtTy()}, tBnd{"b", boolTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.if"), v("cond"), v("tBr"), v("eBr"))
				return tLamPrems([]proof.Term{
					noGlob(v("cond")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("cond")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), v("b")))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
				}, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(mot, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h[2]), v("b"), h[0], h[1])
				})
			}))
	}

	// 19. RB.inv_assertTrue (Steps 58, 59, 60)
	{
		mot := defMot("RB.mot_assertTrue", 24, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return rbLocUnpack(ll, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
				return rbGUnpack(gg, func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
					return tArrs(noGlob(sa[0]),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, sa[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))),
						tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh, ds, pan, L.vcTick(vc, tt), fs), gg)))
				})
			})
		})
		hs := map[int]tStepMinorHandler{
			58: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLamPrems([]proof.Term{
					noGlob(vv("c")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))),
				}, func(h []proof.Term) proof.Term {
					vc2 := L.vcTick(vv("vc"), vv("tid"))
					hvt := tEqSymm(vcTy(), vc2, vv("vc'"), tApps(I.vcTickToFn, vv("vc"), vv("tid"), vv("vc'"), ps[0]))
					hpse := noRaceId(vv("ps"), vv("vc'"), vv("tid"), vv("c"), vv("ps'"), ps[1], h[0])
					return tEqTrans(cfgTy(),
						mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))),
						mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))),
						mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))),
						tCong(vcTy(), cfgTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), x, vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))) }), vv("vc'"), vc2, hvt),
						tCong(listTy(accTy()), cfgTy(), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), p0, vv("na"), vv("obs"))) }), vv("ps'"), vv("ps"), hpse))
				})
			},
			59: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLamPrems([]proof.Term{
					noGlob(vv("c")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))),
				}, func(h []proof.Term) proof.Term {
					ev := tApps(I.evalToFn, vv("lh"), vv("gh"), vv("c"), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false))), ps[2])
					hFT := tApps(L.valBoolInj, mkBool(false), mkBool(true), tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.bool"), mkBool(false)), tApp(tC("CoreGo.Val.bool"), mkBool(true)),
						tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false))), ev), h[1])))
					goal := tEq(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.panic"), tApp(tC("CoreGo.Expr.lit"), tApp(tC("CoreGo.Lit.string"), L.nat0))), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))),
						mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), L.vcTick(vv("vc"), vv("tid")), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))))
					return tFalseRec(goal, tApp(L.eqBoolFNeT, hFT))
				})
			},
			60: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLamPrems([]proof.Term{
					noGlob(vv("c")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))),
				}, func(h []proof.Term) proof.Term {
					goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")), L.vcTick(tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid")), tApp(tC("CoreGo.LocalState.frames"), vv("l"))), vv("g")))
					return tFalseRec(goal, noHasRace(tApp(tC("CoreGo.GlobalState.pending"), vv("g")), tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid"), vv("c"), ps[0], h[0]))
				})
			},
		}
		I.invAssertTrue = e.def("RB.inv_assertTrue",
			tPis(stdGBnds(tBnd{"cond", exprTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApp(tC("CoreGo.Stmt.assert"), v("cond"))
				return tArrs(noGlob(v("cond")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("cond")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
					tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), I.mkLocFree(v("lh"), L.vcTick(v("vc"), v("tid")), v("fs")), mkStdG(v))))
			}),
			tLams(stdGBnds(tBnd{"cond", exprTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApp(tC("CoreGo.Stmt.assert"), v("cond"))
				return tLamPrems([]proof.Term{
					noGlob(v("cond")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("cond")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
				}, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(mot, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h[2]), h[0], h[1])
				})
			}))
	}

	// 20. RB.inv_call (Steps 63, 64)
	{
		mot := defMot("RB.mot_call", 26, func(pp, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return rbLocUnpack(ll, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
				return rbGUnpack(gg, func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
					return tPis([]tBnd{{"fn", funcTy()}, {"argVs", listTy(valTy())}, {"calH", heapTy()}}, func(u func(string) proof.Term) proof.Term {
						fr := tApps(tC("CoreGo.CallFrame.mk"), sa[0], lh, ds, pan)
						return tArrs(noGlobL(sa[2]),
							tEq(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), pp, sa[1]), mkSome(funcTy(), u("fn"))),
							tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), lh, gh, sa[2]), mkSome(listTy(valTy()), u("argVs"))),
							tEq(heapTy(), tApps(tC("CoreGo.bindParams"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), u("fn")), u("argVs")), u("calH")),
							tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), sa[0], tApp(tC("CoreGo.Func.body"), u("fn"))),
								mkLoc(u("calH"), emptyDS, pNone, L.vcTick(vc, tt), mkCons(frTy(), fr, fs)), gg)))
					})
				})
			})
		})
		hs := map[int]tStepMinorHandler{
			63: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLams([]tBnd{{"fn2", funcTy()}, {"vs2", listTy(valTy())}, {"ch2", heapTy()}}, func(u func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						noGlobL(vv("argEs")),
						tEq(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), vv("p"), vv("funcId")), mkSome(funcTy(), u("fn2"))),
						tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), vv("lh"), vv("gh"), vv("argEs")), mkSome(listTy(valTy()), u("vs2"))),
						tEq(heapTy(), tApps(tC("CoreGo.bindParams"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), u("fn2")), u("vs2")), u("ch2")),
					}, func(h []proof.Term) proof.Term {
						vc2 := L.vcTick(vv("vc"), vv("tid"))
						hvt := tEqSymm(vcTy(), vc2, vv("vc'"), tApps(I.vcTickToFn, vv("vc"), vv("tid"), vv("vc'"), ps[0]))
						hpse := noListRaceId(vv("ps"), vv("vc'"), vv("tid"), vv("argEs"), vv("ps'"), ps[1], h[0])
						fl := tApps(I.funcLkToFn, vv("p"), vv("funcId"), mkSome(funcTy(), vv("fn")), ps[2])
						eqFn := tApps(L.optFnSomeInj, vv("fn"), u("fn2"), tEqTrans(optTy(funcTy()), mkSome(funcTy(), vv("fn")), tApps(tC("CoreGo.lookupFunc"), vv("p"), vv("funcId")), mkSome(funcTy(), u("fn2")), tEqSymm(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), vv("p"), vv("funcId")), mkSome(funcTy(), vv("fn")), fl), h[1]))
						evL := tApps(I.evalListToFn, vv("lh"), vv("gh"), vv("argEs"), mkSome(listTy(valTy()), vv("argVs")), ps[3])
						eqVs := tApps(L.optValsSomeInj, vv("argVs"), u("vs2"), tEqTrans(optTy(listTy(valTy())), mkSome(listTy(valTy()), vv("argVs")), tApps(tC("CoreGo.evalExprList"), vv("lh"), vv("gh"), vv("argEs")), mkSome(listTy(valTy()), u("vs2")), tEqSymm(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), vv("lh"), vv("gh"), vv("argEs")), mkSome(listTy(valTy()), vv("argVs")), evL), h[2]))
						bp := tApps(I.bindParamsFn, mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), vv("fn")), vv("argVs"), vv("calleeH"), ps[4])
						eqCH := tEqTrans(heapTy(), vv("calleeH"), tApps(tC("CoreGo.bindParams"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), vv("fn")), vv("argVs")), u("ch2"),
							tEqSymm(heapTy(), tApps(tC("CoreGo.bindParams"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), vv("fn")), vv("argVs")), vv("calleeH"), bp),
							tEqTrans(heapTy(), tApps(tC("CoreGo.bindParams"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), vv("fn")), vv("argVs")), tApps(tC("CoreGo.bindParams"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), u("fn2")), vv("argVs")), u("ch2"),
								tCong(funcTy(), heapTy(), tLam("f", funcTy(), func(f proof.Term) proof.Term { return tApps(tC("CoreGo.bindParams"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), f), vv("argVs")) }), vv("fn"), u("fn2"), eqFn),
								tEqTrans(heapTy(), tApps(tC("CoreGo.bindParams"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), u("fn2")), vv("argVs")), tApps(tC("CoreGo.bindParams"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), u("fn2")), u("vs2")), u("ch2"),
									tCong(listTy(valTy()), heapTy(), tApp(tApps(tC("CoreGo.bindParams"), mkNil(prodTy(natTy(), valTy()))), tApp(tC("CoreGo.Func.params"), u("fn2"))), vv("argVs"), u("vs2"), eqVs), h[3])))
						fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("lh"), vv("ds"), vv("pan"))
						s1 := mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), vv("fn"))), mkLoc(vv("calleeH"), emptyDS, pNone, vv("vc'"), mkCons(frTy(), fr, vv("fs"))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")))
						s2 := mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), u("fn2"))), mkLoc(vv("calleeH"), emptyDS, pNone, vv("vc'"), mkCons(frTy(), fr, vv("fs"))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")))
						s3 := mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), u("fn2"))), mkLoc(u("ch2"), emptyDS, pNone, vc2, mkCons(frTy(), fr, vv("fs"))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")))
						s4 := mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), u("fn2"))), mkLoc(u("ch2"), emptyDS, pNone, vc2, mkCons(frTy(), fr, vv("fs"))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")))
						return tEqTrans(cfgTy(), s1, s2, s4,
							tCong(funcTy(), cfgTy(), tLam("f", funcTy(), func(f proof.Term) proof.Term { return mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), f)), mkLoc(vv("calleeH"), emptyDS, pNone, vv("vc'"), mkCons(frTy(), fr, vv("fs"))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))) }), vv("fn"), u("fn2"), eqFn),
							tEqTrans(cfgTy(), s2, s3, s4,
								tCong(locTy(), cfgTy(), tLam("l0", locTy(), func(l0 proof.Term) proof.Term { return mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), u("fn2"))), l0, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))) }),
									mkLoc(vv("calleeH"), emptyDS, pNone, vv("vc'"), mkCons(frTy(), fr, vv("fs"))), mkLoc(u("ch2"), emptyDS, pNone, vc2, mkCons(frTy(), fr, vv("fs"))),
									tEqTrans(locTy(), mkLoc(vv("calleeH"), emptyDS, pNone, vv("vc'"), mkCons(frTy(), fr, vv("fs"))), mkLoc(u("ch2"), emptyDS, pNone, vv("vc'"), mkCons(frTy(), fr, vv("fs"))), mkLoc(u("ch2"), emptyDS, pNone, vc2, mkCons(frTy(), fr, vv("fs"))),
										tCong(heapTy(), locTy(), tLam("h0", heapTy(), func(h0 proof.Term) proof.Term { return mkLoc(h0, emptyDS, pNone, vv("vc'"), mkCons(frTy(), fr, vv("fs"))) }), vv("calleeH"), u("ch2"), eqCH),
										tCong(vcTy(), locTy(), tLam("v0", vcTy(), func(v0 proof.Term) proof.Term { return mkLoc(u("ch2"), emptyDS, pNone, v0, mkCons(frTy(), fr, vv("fs"))) }), vv("vc'"), vc2, hvt))),
								tCong(listTy(accTy()), cfgTy(), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), u("fn2"))), mkLoc(u("ch2"), emptyDS, pNone, vc2, mkCons(frTy(), fr, vv("fs"))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), p0, vv("na"), vv("obs"))) }), vv("ps'"), vv("ps"), hpse)))
					})
				})
			},
			64: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLams([]tBnd{{"fn2", funcTy()}, {"vs2", listTy(valTy())}, {"ch2", heapTy()}}, func(u func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						noGlobL(vv("argEs")),
						tEq(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), vv("p"), vv("funcId")), mkSome(funcTy(), u("fn2"))),
						tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("argEs")), mkSome(listTy(valTy()), u("vs2"))),
						tEq(heapTy(), tApps(tC("CoreGo.bindParams"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), u("fn2")), u("vs2")), u("ch2")),
					}, func(h []proof.Term) proof.Term {
						fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")))
						goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), u("fn2"))),
							mkLoc(u("ch2"), emptyDS, pNone, L.vcTick(tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid")), mkCons(frTy(), fr, tApp(tC("CoreGo.LocalState.frames"), vv("l")))), vv("g")))
						return tFalseRec(goal, noHasListRace(tApp(tC("CoreGo.GlobalState.pending"), vv("g")), tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid"), vv("argEs"), ps[0], h[0]))
					})
				})
			},
		}
		I.invCall = e.def("RB.inv_call",
			tPis(stdGBnds(tBnd{"dsts", listTy(natTy())}, tBnd{"fid", natTy()}, tBnd{"argEs", listTy(exprTy())}, tBnd{"fn", funcTy()}, tBnd{"argVs", listTy(valTy())}, tBnd{"calH", heapTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.call"), v("dsts"), v("fid"), v("argEs"))
				fr := tApps(tC("CoreGo.CallFrame.mk"), v("dsts"), v("lh"), emptyDS, pNone)
				return tArrs(noGlobL(v("argEs")),
					tEq(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), v("p"), v("fid")), mkSome(funcTy(), v("fn"))),
					tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), v("lh"), v("gh"), v("argEs")), mkSome(listTy(valTy()), v("argVs"))),
					tEq(heapTy(), tApps(tC("CoreGo.bindParams"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), v("fn")), v("argVs")), v("calH")),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
					tEq(cfgTy(), v("c2"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), tApp(tC("CoreGo.Func.body"), v("fn"))),
						I.mkLocFree(v("calH"), L.vcTick(v("vc"), v("tid")), mkCons(frTy(), fr, v("fs"))), mkStdG(v))))
			}),
			tLams(stdGBnds(tBnd{"dsts", listTy(natTy())}, tBnd{"fid", natTy()}, tBnd{"argEs", listTy(exprTy())}, tBnd{"fn", funcTy()}, tBnd{"argVs", listTy(valTy())}, tBnd{"calH", heapTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.call"), v("dsts"), v("fid"), v("argEs"))
				return tLamPrems([]proof.Term{
					noGlobL(v("argEs")),
					tEq(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), v("p"), v("fid")), mkSome(funcTy(), v("fn"))),
					tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), v("lh"), v("gh"), v("argEs")), mkSome(listTy(valTy()), v("argVs"))),
					tEq(heapTy(), tApps(tC("CoreGo.bindParams"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), v("fn")), v("argVs")), v("calH")),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
				}, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(mot, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h[4]), v("fn"), v("argVs"), v("calH"), h[0], h[1], h[2], h[3])
				})
			}))
	}

	// 21. RB.inv_return (tag 8, Steps 42, 43)
	{
		mot := defMot("RB.mot_return", 8, func(_, _ proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return tEq(cfgTy(), cc2, mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), sa[0]), ll, gg))
		})
		hs := map[int]tStepMinorHandler{
			42: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				res := mkCons(exprTy(), vv("re"), vv("rest"))
				return tRefl(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), res), vv("l"), vv("g")))
			},
			43: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				return tRefl(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), mkNil(exprTy())), vv("l"), vv("g")))
			},
		}
		I.invReturn = e.def("RB.inv_return",
			tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"es", listTy(exprTy())}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				st := tApp(tC("CoreGo.Stmt.return"), v("es"))
				return tArr(mkStep(v("p"), v("tid"), mkRunCfg(st, v("l"), v("g")), v("c2")),
					tEq(cfgTy(), v("c2"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), v("es")), v("l"), v("g"))))
			}),
			tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"es", listTy(exprTy())}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				st := tApp(tC("CoreGo.Stmt.return"), v("es"))
				return tLam("h", mkStep(v("p"), v("tid"), mkRunCfg(st, v("l"), v("g")), v("c2")), func(h proof.Term) proof.Term {
					return tStepRecRaw(mot, hs, v("p"), v("tid"), mkRunCfg(st, v("l"), v("g")), v("c2"), h)
				})
			}))
	}

	// 22. RB.inv_returnRun (tag 9, Steps 44, 45, 46, 47 — used inside seq/callRun!)
	{
		mot := defMot("RB.mot_returnRun", 9, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return rbLocUnpack(ll, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
				return rbGUnpack(gg, func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
					return tArrs(tEq(listTy(defTy()), ds, emptyDS), noGlobL(sa[0]),
						tEx(valTy(), tLam("rv", valTy(), func(rv proof.Term) proof.Term { return tEq(cfgTy(), cc2, tApps(tC("CoreGo.Config.returned"), rv, gg)) })))
				})
			})
		})
		hs := map[int]tStepMinorHandler{
			44: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				return tLam("hds", tEq(listTy(defTy()), mkCons(defTy(), tApps(tC("CoreGo.DeferFrame.mk"), vv("funcId"), vv("argVs")), vv("rest")), emptyDS), func(hds proof.Term) proof.Term {
					return tLam("_", noGlobL(vv("res")), func(proof.Term) proof.Term {
						isNil := func(xs proof.Term) proof.Term {
							return tApps(tC("List.rec", tL1), defTy(), tLam("_", listTy(defTy()), func(proof.Term) proof.Term { return tProp }), tTrue(), tLam("_", defTy(), func(proof.Term) proof.Term { return tLam("_", listTy(defTy()), func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tFalse() }) }) }), xs)
						}
						goal := tEx(valTy(), tLam("rv", valTy(), func(rv proof.Term) proof.Term { return tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tApp(tC("CoreGo.Func.body"), vv("fn")), tApp(tC("CoreGo.Stmt.returnRun"), vv("res"))), mkLoc(vv("lh'"), vv("rest"), vv("pan"), vv("vc"), vv("fs")), vv("g")), tApps(tC("CoreGo.Config.returned"), rv, vv("g"))) }))
						return tFalseRec(goal, tEqSubst(listTy(defTy()), emptyDS, mkCons(defTy(), tApps(tC("CoreGo.DeferFrame.mk"), vv("funcId"), vv("argVs")), vv("rest")), isNil, tTrueIntro(), tEqSymm(listTy(defTy()), mkCons(defTy(), tApps(tC("CoreGo.DeferFrame.mk"), vv("funcId"), vv("argVs")), vv("rest")), emptyDS, hds)))
					})
				})
			},
			45: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				res := mkCons(exprTy(), vv("re"), vv("rest"))
				return tLam("_", tEq(listTy(defTy()), emptyDS, emptyDS), func(proof.Term) proof.Term {
					return tLam("hng", noGlobL(res), func(hng proof.Term) proof.Term {
						hpse := noListRaceId(vv("ps"), vv("vc'"), vv("tid"), res, vv("ps'"), ps[1], hng)
						g0 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
						g1 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))
						return tExI(valTy(), tLam("rv", valTy(), func(rv proof.Term) proof.Term { return tEq(cfgTy(), tApps(tC("CoreGo.Config.returned"), vv("val"), g1), tApps(tC("CoreGo.Config.returned"), rv, g0)) }),
							vv("val"), tCong(listTy(accTy()), cfgTy(), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return tApps(tC("CoreGo.Config.returned"), vv("val"), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), p0, vv("na"), vv("obs"))) }), vv("ps'"), vv("ps"), hpse))
					})
				})
			},
			46: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				res := mkCons(exprTy(), vv("re"), vv("rest"))
				return tLam("_", tEq(listTy(defTy()), emptyDS, emptyDS), func(proof.Term) proof.Term {
					return tLam("hng", noGlobL(res), func(hng proof.Term) proof.Term {
						goal := tEx(valTy(), tLam("rv", valTy(), func(rv proof.Term) proof.Term { return tEq(cfgTy(), tC("CoreGo.Config.ub"), tApps(tC("CoreGo.Config.returned"), rv, vv("g"))) }))
						return tFalseRec(goal, noHasListRace(tApp(tC("CoreGo.GlobalState.pending"), vv("g")), vv("vc'"), vv("tid"), res, ps[1], hng))
					})
				})
			},
			47: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				return tLam("_", tEq(listTy(defTy()), emptyDS, emptyDS), func(proof.Term) proof.Term {
					return tLam("_", noGlobL(mkNil(exprTy())), func(proof.Term) proof.Term {
						return tExI(valTy(), tLam("rv", valTy(), func(rv proof.Term) proof.Term { return tEq(cfgTy(), tApps(tC("CoreGo.Config.returned"), tC("CoreGo.Val.nil"), vv("g")), tApps(tC("CoreGo.Config.returned"), rv, vv("g"))) }),
							tC("CoreGo.Val.nil"), tRefl(cfgTy(), tApps(tC("CoreGo.Config.returned"), tC("CoreGo.Val.nil"), vv("g"))))
					})
				})
			},
		}
		I.invReturnRun = e.def("RB.inv_returnRun",
			tPis(stdGBnds(tBnd{"res", listTy(exprTy())}), func(v func(string) proof.Term) proof.Term {
				st := tApp(tC("CoreGo.Stmt.returnRun"), v("res"))
				return tArrs(noGlobL(v("res")), mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
					tEx(valTy(), tLam("rv", valTy(), func(rv proof.Term) proof.Term { return tEq(cfgTy(), v("c2"), tApps(tC("CoreGo.Config.returned"), rv, mkStdG(v))) })))
			}),
			tLams(stdGBnds(tBnd{"res", listTy(exprTy())}), func(v func(string) proof.Term) proof.Term {
				st := tApp(tC("CoreGo.Stmt.returnRun"), v("res"))
				return tLamPrems([]proof.Term{noGlobL(v("res")), mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2"))}, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(mot, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h[1]), tRefl(listTy(defTy()), emptyDS), h[0])
				})
			}))
	}

	// 23. RB.inv_seq (Steps 0, 1, 2, 3, 4, 89)
	{
		mot := defMot("RB.mot_seq", 4, func(pp, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return tArrs(
				tNot(tEq(stmtTy(), sa[0], tC("CoreGo.Stmt.skip"))),
				tPis([]tBnd{{"rv", valTy()}, {"gx", gTy()}}, func(w func(string) proof.Term) proof.Term { return tNot(mkStep(pp, tt, mkRunCfg(sa[0], ll, gg), tApps(tC("CoreGo.Config.returned"), w("rv"), w("gx")))) }),
				tPis([]tBnd{{"pv", valTy()}, {"gx", gTy()}}, func(w func(string) proof.Term) proof.Term { return tNot(mkStep(pp, tt, mkRunCfg(sa[0], ll, gg), tApps(tC("CoreGo.Config.panicked"), w("pv"), w("gx")))) }),
				tNot(mkStep(pp, tt, mkRunCfg(sa[0], ll, gg), tC("CoreGo.Config.ub"))),
				tEx(stmtTy(), tLam("s1'", stmtTy(), func(s1P proof.Term) proof.Term {
					return tEx(locTy(), tLam("l'", locTy(), func(lP proof.Term) proof.Term {
						return tEx(gTy(), tLam("g'", gTy(), func(gP proof.Term) proof.Term {
							return tAnd(mkStep(pp, tt, mkRunCfg(sa[0], ll, gg), mkRunCfg(s1P, lP, gP)),
								tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), s1P, sa[1]), lP, gP)))
						}))
					}))
				})))
		})
		seqGoal := func(pp, tt, s1, s2, ll, gg, cc2 proof.Term) proof.Term {
			return tEx(stmtTy(), tLam("s1'", stmtTy(), func(s1P proof.Term) proof.Term {
				return tEx(locTy(), tLam("l'", locTy(), func(lP proof.Term) proof.Term {
					return tEx(gTy(), tLam("g'", gTy(), func(gP proof.Term) proof.Term {
						return tAnd(mkStep(pp, tt, mkRunCfg(s1, ll, gg), mkRunCfg(s1P, lP, gP)),
							tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), s1P, s2), lP, gP)))
					}))
				}))
			}))
		}
		premsTy := func(pp, tt, s1, ll, gg proof.Term) []proof.Term {
			return []proof.Term{
				tNot(tEq(stmtTy(), s1, tC("CoreGo.Stmt.skip"))),
				tPis([]tBnd{{"rv", valTy()}, {"gx", gTy()}}, func(w func(string) proof.Term) proof.Term { return tNot(mkStep(pp, tt, mkRunCfg(s1, ll, gg), tApps(tC("CoreGo.Config.returned"), w("rv"), w("gx")))) }),
				tPis([]tBnd{{"pv", valTy()}, {"gx", gTy()}}, func(w func(string) proof.Term) proof.Term { return tNot(mkStep(pp, tt, mkRunCfg(s1, ll, gg), tApps(tC("CoreGo.Config.panicked"), w("pv"), w("gx")))) }),
				tNot(mkStep(pp, tt, mkRunCfg(s1, ll, gg), tC("CoreGo.Config.ub"))),
			}
		}
		hs := map[int]tStepMinorHandler{
			0: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLamPrems(premsTy(vv("p"), vv("tid"), vv("s1"), vv("l"), vv("g")), func([]proof.Term) proof.Term {
					cc2 := mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), vv("l'"), vv("g'"))
					return tExI(stmtTy(), tLam("s1'", stmtTy(), func(s1P proof.Term) proof.Term {
						return tEx(locTy(), tLam("l'", locTy(), func(lP proof.Term) proof.Term {
							return tEx(gTy(), tLam("g'", gTy(), func(gP proof.Term) proof.Term {
								return tAnd(mkStep(vv("p"), vv("tid"), mkRunCfg(vv("s1"), vv("l"), vv("g")), mkRunCfg(s1P, lP, gP)), tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), s1P, vv("s2")), lP, gP)))
							}))
						}))
					}), vv("s1'"),
						tExI(locTy(), tLam("l'", locTy(), func(lP proof.Term) proof.Term {
							return tEx(gTy(), tLam("g'", gTy(), func(gP proof.Term) proof.Term {
								return tAnd(mkStep(vv("p"), vv("tid"), mkRunCfg(vv("s1"), vv("l"), vv("g")), mkRunCfg(vv("s1'"), lP, gP)), tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), lP, gP)))
							}))
						}), vv("l'"),
							tExI(gTy(), tLam("g'", gTy(), func(gP proof.Term) proof.Term {
								return tAnd(mkStep(vv("p"), vv("tid"), mkRunCfg(vv("s1"), vv("l"), vv("g")), mkRunCfg(vv("s1'"), vv("l'"), gP)), tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), vv("l'"), gP)))
							}), vv("g'"), tAndI(mkStep(vv("p"), vv("tid"), mkRunCfg(vv("s1"), vv("l"), vv("g")), mkRunCfg(vv("s1'"), vv("l'"), vv("g'"))), tEq(cfgTy(), cc2, cc2), ps[0], tRefl(cfgTy(), cc2)))))
				})
			},
			1: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLamPrems(premsTy(vv("p"), vv("tid"), vv("s1"), vv("l"), vv("g")), func(h []proof.Term) proof.Term {
					return tFalseRec(seqGoal(vv("p"), vv("tid"), vv("s1"), vv("s2"), vv("l"), vv("g"), tC("CoreGo.Config.ub")), tApp(h[3], ps[0]))
				})
			},
			2: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				return tLamPrems(premsTy(vv("p"), vv("tid"), tC("CoreGo.Stmt.skip"), vv("l"), vv("g")), func(h []proof.Term) proof.Term {
					return tFalseRec(seqGoal(vv("p"), vv("tid"), tC("CoreGo.Stmt.skip"), vv("s2"), vv("l"), vv("g"), mkRunCfg(vv("s2"), vv("l"), vv("g"))), tApp(h[0], tRefl(stmtTy(), tC("CoreGo.Stmt.skip"))))
				})
			},
			3: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLamPrems(premsTy(vv("p"), vv("tid"), vv("s1"), vv("l"), vv("g")), func(h []proof.Term) proof.Term {
					return tFalseRec(seqGoal(vv("p"), vv("tid"), vv("s1"), vv("s2"), vv("l"), vv("g"), tApps(tC("CoreGo.Config.panicked"), vv("pv"), vv("g'"))), tApps(h[2], vv("pv"), vv("g'"), ps[0]))
				})
			},
			4: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLamPrems(premsTy(vv("p"), vv("tid"), vv("s1"), vv("l"), vv("g")), func(h []proof.Term) proof.Term {
					return tFalseRec(seqGoal(vv("p"), vv("tid"), vv("s1"), vv("s2"), vv("l"), vv("g"), tApps(tC("CoreGo.Config.returned"), vv("rv"), vv("g'"))), tApps(h[1], vv("rv"), vv("g'"), ps[0]))
				})
			},
			89: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				return tLamPrems(premsTy(vv("p"), vv("tid"), tApp(tC("CoreGo.Stmt.branch"), vv("lbl")), vv("l"), vv("g")), func([]proof.Term) proof.Term {
					// Ringbuf has no Stmt.branch; wait — we only invoke invSeq on concrete s1 != branch, so invSeq takes hNeBranch!
					return tTrueIntro()
				})
			},
		}
		// Add guards for panicRun, returnRun, and branch to kill Steps 3, 4, 89 cleanly!
		mot2 := defMot("RB.mot_seq2", 4, func(pp, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return tArrs(
				tNot(tEq(stmtTy(), sa[0], tC("CoreGo.Stmt.skip"))),
				tPi("ve", exprTy(), func(ve proof.Term) proof.Term { return tNot(tEq(stmtTy(), sa[0], tApp(tC("CoreGo.Stmt.panicRun"), ve))) }),
				tPi("res", listTy(exprTy()), func(res proof.Term) proof.Term { return tNot(tEq(stmtTy(), sa[0], tApp(tC("CoreGo.Stmt.returnRun"), res))) }),
				tPi("lbl", natTy(), func(lbl proof.Term) proof.Term { return tNot(tEq(stmtTy(), sa[0], tApp(tC("CoreGo.Stmt.branch"), lbl))) }),
				tNot(mkStep(pp, tt, mkRunCfg(sa[0], ll, gg), tC("CoreGo.Config.ub"))),
				seqGoal(pp, tt, sa[0], sa[1], ll, gg, cc2))
		})
		premsTy2 := func(pp, tt, s1, ll, gg proof.Term) []proof.Term {
			return []proof.Term{
				tNot(tEq(stmtTy(), s1, tC("CoreGo.Stmt.skip"))),
				tPi("ve", exprTy(), func(ve proof.Term) proof.Term { return tNot(tEq(stmtTy(), s1, tApp(tC("CoreGo.Stmt.panicRun"), ve))) }),
				tPi("res", listTy(exprTy()), func(res proof.Term) proof.Term { return tNot(tEq(stmtTy(), s1, tApp(tC("CoreGo.Stmt.returnRun"), res))) }),
				tPi("lbl", natTy(), func(lbl proof.Term) proof.Term { return tNot(tEq(stmtTy(), s1, tApp(tC("CoreGo.Stmt.branch"), lbl))) }),
				tNot(mkStep(pp, tt, mkRunCfg(s1, ll, gg), tC("CoreGo.Config.ub"))),
			}
		}
		_ = mot; _ = hs
		hs2 := map[int]tStepMinorHandler{
			0: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLamPrems(premsTy2(vv("p"), vv("tid"), vv("s1"), vv("l"), vv("g")), func([]proof.Term) proof.Term {
					cc2 := mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), vv("l'"), vv("g'"))
					return tExI(stmtTy(), tLam("s1'", stmtTy(), func(s1P proof.Term) proof.Term {
						return tEx(locTy(), tLam("l'", locTy(), func(lP proof.Term) proof.Term {
							return tEx(gTy(), tLam("g'", gTy(), func(gP proof.Term) proof.Term {
								return tAnd(mkStep(vv("p"), vv("tid"), mkRunCfg(vv("s1"), vv("l"), vv("g")), mkRunCfg(s1P, lP, gP)), tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), s1P, vv("s2")), lP, gP)))
							}))
						}))
					}), vv("s1'"),
						tExI(locTy(), tLam("l'", locTy(), func(lP proof.Term) proof.Term {
							return tEx(gTy(), tLam("g'", gTy(), func(gP proof.Term) proof.Term {
								return tAnd(mkStep(vv("p"), vv("tid"), mkRunCfg(vv("s1"), vv("l"), vv("g")), mkRunCfg(vv("s1'"), lP, gP)), tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), lP, gP)))
							}))
						}), vv("l'"),
							tExI(gTy(), tLam("g'", gTy(), func(gP proof.Term) proof.Term {
								return tAnd(mkStep(vv("p"), vv("tid"), mkRunCfg(vv("s1"), vv("l"), vv("g")), mkRunCfg(vv("s1'"), vv("l'"), gP)), tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), vv("l'"), gP)))
							}), vv("g'"), tAndI(mkStep(vv("p"), vv("tid"), mkRunCfg(vv("s1"), vv("l"), vv("g")), mkRunCfg(vv("s1'"), vv("l'"), vv("g'"))), tEq(cfgTy(), cc2, cc2), ps[1], tRefl(cfgTy(), cc2)))))
				})
			},
			1: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLamPrems(premsTy2(vv("p"), vv("tid"), vv("s1"), vv("l"), vv("g")), func(h []proof.Term) proof.Term {
					return tFalseRec(seqGoal(vv("p"), vv("tid"), vv("s1"), vv("s2"), vv("l"), vv("g"), tC("CoreGo.Config.ub")), tApp(h[4], ps[0]))
				})
			},
			2: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				return tLamPrems(premsTy2(vv("p"), vv("tid"), tC("CoreGo.Stmt.skip"), vv("l"), vv("g")), func(h []proof.Term) proof.Term {
					return tFalseRec(seqGoal(vv("p"), vv("tid"), tC("CoreGo.Stmt.skip"), vv("s2"), vv("l"), vv("g"), mkRunCfg(vv("s2"), vv("l"), vv("g"))), tApp(h[0], tRefl(stmtTy(), tC("CoreGo.Stmt.skip"))))
				})
			},
			3: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				sp := tApp(tC("CoreGo.Stmt.panicRun"), vv("ve"))
				return tLamPrems(premsTy2(vv("p"), vv("tid"), sp, vv("l"), vv("g")), func(h []proof.Term) proof.Term {
					return tFalseRec(seqGoal(vv("p"), vv("tid"), sp, vv("s2"), vv("l"), vv("g"), mkRunCfg(sp, vv("l"), vv("g"))), tApps(h[1], vv("ve"), tRefl(stmtTy(), sp)))
				})
			},
			4: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				sr := tApp(tC("CoreGo.Stmt.returnRun"), vv("res"))
				return tLamPrems(premsTy2(vv("p"), vv("tid"), sr, vv("l"), vv("g")), func(h []proof.Term) proof.Term {
					return tFalseRec(seqGoal(vv("p"), vv("tid"), sr, vv("s2"), vv("l"), vv("g"), mkRunCfg(sr, vv("l"), vv("g"))), tApps(h[2], vv("res"), tRefl(stmtTy(), sr)))
				})
			},
			89: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				sb := tApp(tC("CoreGo.Stmt.branch"), vv("lbl"))
				return tLamPrems(premsTy2(vv("p"), vv("tid"), sb, vv("l"), vv("g")), func(h []proof.Term) proof.Term {
					return tFalseRec(seqGoal(vv("p"), vv("tid"), sb, vv("s2"), vv("l"), vv("g"), mkRunCfg(sb, vv("l"), vv("g"))), tApps(h[3], vv("lbl"), tRefl(stmtTy(), sb)))
				})
			},
		}
		I.invSeq = e.def("RB.inv_seq",
			tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"s1", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.seq"), v("s1"), v("s2"))
				ps := premsTy2(v("p"), v("tid"), v("s1"), v("l"), v("g"))
				ps = append(ps, mkStep(v("p"), v("tid"), mkRunCfg(st, v("l"), v("g")), v("c2")))
				return tArrs(append(ps, seqGoal(v("p"), v("tid"), v("s1"), v("s2"), v("l"), v("g"), v("c2")))...)
			}),
			tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"s1", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.seq"), v("s1"), v("s2"))
				ps := premsTy2(v("p"), v("tid"), v("s1"), v("l"), v("g"))
				ps = append(ps, mkStep(v("p"), v("tid"), mkRunCfg(st, v("l"), v("g")), v("c2")))
				return tLamPrems(ps, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(mot2, hs2, v("p"), v("tid"), mkRunCfg(st, v("l"), v("g")), v("c2"), h[5]), h[0], h[1], h[2], h[3], h[4])
				})
			}))
	}

	// 24. RB.inv_seq_skip : Step p tid (running (seq skip s2) l g) c2 -> c2 = running s2 l g
	{
		mot := defMot("RB.mot_seq_skip", 4, func(_, _ proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return tArr(tEq(stmtTy(), sa[0], tC("CoreGo.Stmt.skip")), tEq(cfgTy(), cc2, mkRunCfg(sa[1], ll, gg)))
		})
		hs := map[int]tStepMinorHandler{
			0: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLam("hs", tEq(stmtTy(), vv("s1"), tC("CoreGo.Stmt.skip")), func(hs proof.Term) proof.Term {
					return tFalseRec(tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), vv("l'"), vv("g'")), mkRunCfg(vv("s2"), vv("l"), vv("g"))),
						tApps(I.invSkip, vv("p"), vv("tid"), vv("l"), vv("g"), mkRunCfg(vv("s1'"), vv("l'"), vv("g'")), tEqSubst(stmtTy(), vv("s1"), tC("CoreGo.Stmt.skip"), func(x proof.Term) proof.Term { return mkStep(vv("p"), vv("tid"), mkRunCfg(x, vv("l"), vv("g")), mkRunCfg(vv("s1'"), vv("l'"), vv("g'"))) }, ps[1], hs)))
				})
			},
			1: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLam("hs", tEq(stmtTy(), vv("s1"), tC("CoreGo.Stmt.skip")), func(hs proof.Term) proof.Term {
					return tFalseRec(tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(vv("s2"), vv("l"), vv("g"))),
						tApps(I.invSkip, vv("p"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), tEqSubst(stmtTy(), vv("s1"), tC("CoreGo.Stmt.skip"), func(x proof.Term) proof.Term { return mkStep(vv("p"), vv("tid"), mkRunCfg(x, vv("l"), vv("g")), tC("CoreGo.Config.ub")) }, ps[0], hs)))
				})
			},
			2: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				return tLam("_", tEq(stmtTy(), tC("CoreGo.Stmt.skip"), tC("CoreGo.Stmt.skip")), func(proof.Term) proof.Term { return tRefl(cfgTy(), mkRunCfg(vv("s2"), vv("l"), vv("g"))) })
			},
			3: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				pr := tApp(tC("CoreGo.Stmt.panicRun"), vv("ve"))
				return tLam("hs", tEq(stmtTy(), pr, tC("CoreGo.Stmt.skip")), func(hs proof.Term) proof.Term {
					isPR := func(s proof.Term) proof.Term { return tStmtMatchProp(tFalse(), map[int]func([]proof.Term) proof.Term{15: func([]proof.Term) proof.Term { return tTrue() }}, s) }
					return tFalseRec(tEq(cfgTy(), mkRunCfg(pr, vv("l"), vv("g")), mkRunCfg(vv("s2"), vv("l"), vv("g"))), tEqSubst(stmtTy(), pr, tC("CoreGo.Stmt.skip"), isPR, tTrueIntro(), hs))
				})
			},
			4: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				rr := tApp(tC("CoreGo.Stmt.returnRun"), vv("res"))
				return tLam("hs", tEq(stmtTy(), rr, tC("CoreGo.Stmt.skip")), func(hs proof.Term) proof.Term {
					isRR := func(s proof.Term) proof.Term { return tStmtMatchProp(tFalse(), map[int]func([]proof.Term) proof.Term{9: func([]proof.Term) proof.Term { return tTrue() }}, s) }
					return tFalseRec(tEq(cfgTy(), mkRunCfg(rr, vv("l"), vv("g")), mkRunCfg(vv("s2"), vv("l"), vv("g"))), tEqSubst(stmtTy(), rr, tC("CoreGo.Stmt.skip"), isRR, tTrueIntro(), hs))
				})
			},
			89: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				return tLam("hs", tEq(stmtTy(), tApp(tC("CoreGo.Stmt.branch"), vv("lbl")), tC("CoreGo.Stmt.skip")), func(hs proof.Term) proof.Term {
					isBr := func(s proof.Term) proof.Term { return tStmtMatchProp(tFalse(), map[int]func([]proof.Term) proof.Term{23: func([]proof.Term) proof.Term { return tTrue() }}, s) }
					return tFalseRec(tEq(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.branch"), vv("lbl")), vv("l"), vv("g")), mkRunCfg(vv("s2"), vv("l"), vv("g"))), tEqSubst(stmtTy(), tApp(tC("CoreGo.Stmt.branch"), vv("lbl")), tC("CoreGo.Stmt.skip"), isBr, tTrueIntro(), hs))
				})
			},
		}
		I.invSeqUB = e.def("RB.inv_seq_skip",
			tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.seq"), tC("CoreGo.Stmt.skip"), v("s2"))
				return tArr(mkStep(v("p"), v("tid"), mkRunCfg(st, v("l"), v("g")), v("c2")), tEq(cfgTy(), v("c2"), mkRunCfg(v("s2"), v("l"), v("g"))))
			}),
			tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.seq"), tC("CoreGo.Stmt.skip"), v("s2"))
				return tLam("h", mkStep(v("p"), v("tid"), mkRunCfg(st, v("l"), v("g")), v("c2")), func(h proof.Term) proof.Term {
					return tApp(tStepRecRaw(mot, hs, v("p"), v("tid"), mkRunCfg(st, v("l"), v("g")), v("c2"), h), tRefl(stmtTy(), tC("CoreGo.Stmt.skip")))
				})
			}))
	}

	// 25. RB.inv_callRun (Steps 65..72 — for body step b -> b')
	{
		crGoal := func(pp, tt, dsts, b, ll, gg, cc2 proof.Term) proof.Term {
			return tEx(stmtTy(), tLam("b'", stmtTy(), func(bP proof.Term) proof.Term {
				return tEx(locTy(), tLam("l'", locTy(), func(lP proof.Term) proof.Term {
					return tEx(gTy(), tLam("g'", gTy(), func(gP proof.Term) proof.Term {
						return tAnd(mkStep(pp, tt, mkRunCfg(b, ll, gg), mkRunCfg(bP, lP, gP)),
							tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), dsts, bP), lP, gP)))
					}))
				}))
			}))
		}
		premsTy := func(pp, tt, b, ll, gg proof.Term) []proof.Term {
			return []proof.Term{
				tNot(tEq(stmtTy(), b, tC("CoreGo.Stmt.skip"))),
				tPi("es", listTy(exprTy()), func(es proof.Term) proof.Term { return tNot(tEq(stmtTy(), b, tApp(tC("CoreGo.Stmt.returnRun"), es))) }),
				tPi("ve", exprTy(), func(ve proof.Term) proof.Term { return tNot(tEq(stmtTy(), b, tApp(tC("CoreGo.Stmt.panicRun"), ve))) }),
				tPis([]tBnd{{"pv", valTy()}, {"gx", gTy()}}, func(w func(string) proof.Term) proof.Term { return tNot(mkStep(pp, tt, mkRunCfg(b, ll, gg), tApps(tC("CoreGo.Config.panicked"), w("pv"), w("gx")))) }),
				tNot(mkStep(pp, tt, mkRunCfg(b, ll, gg), tC("CoreGo.Config.ub"))),
			}
		}
		mot := defMot("RB.mot_callRun", 27, func(pp, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return tArrs(append(premsTy(pp, tt, sa[1], ll, gg), crGoal(pp, tt, sa[0], sa[1], ll, gg, cc2))...)
		})
		hs := map[int]tStepMinorHandler{
			65: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLamPrems(premsTy(vv("p"), vv("tid"), vv("b"), vv("l"), vv("g")), func([]proof.Term) proof.Term {
					cc2 := mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), vv("b'")), vv("l'"), vv("g'"))
					return tExI(stmtTy(), tLam("b'", stmtTy(), func(bP proof.Term) proof.Term {
						return tEx(locTy(), tLam("l'", locTy(), func(lP proof.Term) proof.Term {
							return tEx(gTy(), tLam("g'", gTy(), func(gP proof.Term) proof.Term {
								return tAnd(mkStep(vv("p"), vv("tid"), mkRunCfg(vv("b"), vv("l"), vv("g")), mkRunCfg(bP, lP, gP)), tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), bP), lP, gP)))
							}))
						}))
					}), vv("b'"),
						tExI(locTy(), tLam("l'", locTy(), func(lP proof.Term) proof.Term {
							return tEx(gTy(), tLam("g'", gTy(), func(gP proof.Term) proof.Term {
								return tAnd(mkStep(vv("p"), vv("tid"), mkRunCfg(vv("b"), vv("l"), vv("g")), mkRunCfg(vv("b'"), lP, gP)), tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), vv("b'")), lP, gP)))
							}))
						}), vv("l'"),
							tExI(gTy(), tLam("g'", gTy(), func(gP proof.Term) proof.Term {
								return tAnd(mkStep(vv("p"), vv("tid"), mkRunCfg(vv("b"), vv("l"), vv("g")), mkRunCfg(vv("b'"), vv("l'"), gP)), tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), vv("b'")), vv("l'"), gP)))
							}), vv("g'"), tAndI(mkStep(vv("p"), vv("tid"), mkRunCfg(vv("b"), vv("l"), vv("g")), mkRunCfg(vv("b'"), vv("l'"), vv("g'"))), tEq(cfgTy(), cc2, cc2), ps[0], tRefl(cfgTy(), cc2)))))
				})
			},
			66: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLamPrems(premsTy(vv("p"), vv("tid"), vv("b"), vv("l"), vv("g")), func(h []proof.Term) proof.Term {
					return tFalseRec(crGoal(vv("p"), vv("tid"), vv("dsts"), vv("b"), vv("l"), vv("g"), tC("CoreGo.Config.ub")), tApp(h[4], ps[0]))
				})
			},
			67: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("savedLh"), vv("savedDs"), vv("savedPan"))
				l0 := mkLoc(vv("calleeH"), emptyDS, pNone, vv("vc"), mkCons(frTy(), fr, vv("fs")))
				g0 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
				c2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("savedLh'"), vv("savedDs"), vv("savedPan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")))
				return tLamPrems(premsTy(vv("p"), vv("tid"), tApp(tC("CoreGo.Stmt.returnRun"), vv("res")), l0, g0), func(h []proof.Term) proof.Term {
					return tFalseRec(crGoal(vv("p"), vv("tid"), vv("dsts"), tApp(tC("CoreGo.Stmt.returnRun"), vv("res")), l0, g0, c2), tApps(h[1], vv("res"), tRefl(stmtTy(), tApp(tC("CoreGo.Stmt.returnRun"), vv("res")))))
				})
			},
			68: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("savedLh"), vv("savedDs"), vv("savedPan"))
				l0 := mkLoc(vv("calleeH"), emptyDS, pNone, vv("vc"), mkCons(frTy(), fr, vv("fs")))
				return tLamPrems(premsTy(vv("p"), vv("tid"), tApp(tC("CoreGo.Stmt.returnRun"), vv("res")), l0, vv("g")), func(h []proof.Term) proof.Term {
					return tFalseRec(crGoal(vv("p"), vv("tid"), vv("dsts"), tApp(tC("CoreGo.Stmt.returnRun"), vv("res")), l0, vv("g"), tC("CoreGo.Config.ub")), tApps(h[1], vv("res"), tRefl(stmtTy(), tApp(tC("CoreGo.Stmt.returnRun"), vv("res")))))
				})
			},
			69: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("savedLh"), vv("savedDs"), vv("savedPan"))
				l0 := mkLoc(vv("calleeH"), emptyDS, pNone, vv("vc"), mkCons(frTy(), fr, vv("fs")))
				c2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("savedLh"), vv("savedDs"), vv("savedPan"), vv("vc"), vv("fs")), vv("g"))
				return tLamPrems(premsTy(vv("p"), vv("tid"), tApp(tC("CoreGo.Stmt.returnRun"), mkNil(exprTy())), l0, vv("g")), func(h []proof.Term) proof.Term {
					return tFalseRec(crGoal(vv("p"), vv("tid"), vv("dsts"), tApp(tC("CoreGo.Stmt.returnRun"), mkNil(exprTy())), l0, vv("g"), c2), tApps(h[1], mkNil(exprTy()), tRefl(stmtTy(), tApp(tC("CoreGo.Stmt.returnRun"), mkNil(exprTy())))))
				})
			},
			70: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("savedLh"), vv("savedDs"), vv("savedPan"))
				l0 := mkLoc(vv("calleeH"), emptyDS, pNone, vv("vc"), mkCons(frTy(), fr, vv("fs")))
				c2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("savedLh"), vv("savedDs"), vv("savedPan"), vv("vc"), vv("fs")), vv("g"))
				return tLamPrems(premsTy(vv("p"), vv("tid"), tC("CoreGo.Stmt.skip"), l0, vv("g")), func(h []proof.Term) proof.Term {
					return tFalseRec(crGoal(vv("p"), vv("tid"), vv("dsts"), tC("CoreGo.Stmt.skip"), l0, vv("g"), c2), tApp(h[0], tRefl(stmtTy(), tC("CoreGo.Stmt.skip"))))
				})
			},
			71: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				df := tApps(tC("CoreGo.DeferFrame.mk"), vv("funcId"), vv("argVs"))
				l0 := mkLoc(vv("calleeH"), mkCons(defTy(), df, vv("rest")), pNone, vv("vc"), vv("fs"))
				c2 := mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), vv("fn"))), mkLoc(vv("calleeH'"), vv("rest"), pNone, vv("vc"), vv("fs")), vv("g"))
				return tLamPrems(premsTy(vv("p"), vv("tid"), tC("CoreGo.Stmt.skip"), l0, vv("g")), func(h []proof.Term) proof.Term {
					return tFalseRec(crGoal(vv("p"), vv("tid"), vv("dsts"), tC("CoreGo.Stmt.skip"), l0, vv("g"), c2), tApp(h[0], tRefl(stmtTy(), tC("CoreGo.Stmt.skip"))))
				})
			},
			72: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				pr := tApp(tC("CoreGo.Stmt.panicRun"), vv("ve"))
				fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("savedLh"), vv("savedDs"), vv("savedPan"))
				l0 := mkLoc(vv("calleeH"), emptyDS, tApp(tC("CoreGo.PanicState.panicking"), vv("pv")), vv("vc"), mkCons(frTy(), fr, vv("fs")))
				c2 := mkRunCfg(pr, mkLoc(vv("savedLh"), vv("savedDs"), tApp(tC("CoreGo.PanicState.panicking"), vv("pv")), vv("vc"), vv("fs")), vv("g"))
				return tLamPrems(premsTy(vv("p"), vv("tid"), pr, l0, vv("g")), func(h []proof.Term) proof.Term {
					return tFalseRec(crGoal(vv("p"), vv("tid"), vv("dsts"), pr, l0, vv("g"), c2), tApps(h[2], vv("ve"), tRefl(stmtTy(), pr)))
				})
			},
		}
		I.invCallRun = e.def("RB.inv_callRun",
			tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"b", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), v("b"))
				ps := append(premsTy(v("p"), v("tid"), v("b"), v("l"), v("g")), mkStep(v("p"), v("tid"), mkRunCfg(st, v("l"), v("g")), v("c2")))
				return tArrs(append(ps, crGoal(v("p"), v("tid"), v("dsts"), v("b"), v("l"), v("g"), v("c2")))...)
			}),
			tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"b", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), v("b"))
				ps := append(premsTy(v("p"), v("tid"), v("b"), v("l"), v("g")), mkStep(v("p"), v("tid"), mkRunCfg(st, v("l"), v("g")), v("c2")))
				return tLamPrems(ps, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(mot, hs, v("p"), v("tid"), mkRunCfg(st, v("l"), v("g")), v("c2"), h[5]), h[0], h[1], h[2], h[3], h[4])
				})
			}))
	}

	// 26. RB.inv_callRun_ret (for callRun dsts (returnRun res) -> skip, Steps 67, 68)
	{
		mot := defMot("RB.mot_callRun_ret", 27, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
				9: func(ra []proof.Term) proof.Term {
					return rbLocUnpack(ll, func(calH, ds, pan, vc, fs proof.Term) proof.Term {
						return tApps(tC("List.rec", tL1), frTy(), tLam("_", listTy(frTy()), func(proof.Term) proof.Term { return tProp }), tTrue(),
							tLam("fr", frTy(), func(fr proof.Term) proof.Term {
								return tLam("frest", listTy(frTy()), func(frest proof.Term) proof.Term {
									return tLam("_", tProp, func(proof.Term) proof.Term {
										return tApps(tC("CoreGo.CallFrame.rec", tL1), tLam("_", frTy(), func(proof.Term) proof.Term { return tProp }),
											tLams([]tBnd{{"fd", listTy(natTy())}, {"slh", heapTy()}, {"sds", listTy(defTy())}, {"sp", panTy()}}, func(w func(string) proof.Term) proof.Term {
												return rbGUnpack(gg, func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
													return tPi("vals", listTy(valTy()), func(vals proof.Term) proof.Term {
														return tArrs(noGlobL(ra[0]),
															tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), calH, gh, ra[0]), mkSome(listTy(valTy()), vals)),
															tEq(listTy(defTy()), ds, emptyDS),
															tEq(panTy(), pan, pNone),
															tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"),
																mkLoc(tApps(tC("CoreGo.bindParams"), w("slh"), sa[0], vals), w("sds"), w("sp"), L.vcTick(vc, tt), frest), gg)))
													})
												})
											}), fr)
									})
								})
							}), fs)
					})
				},
			}, sa[1])
		})
		_ = mot
		// Simpler flat version using direct parameters for savedLh, fs, calH, res, vals (always non-empty res in ringbuf!).
		// Helper: returnRun res with empty defers and no globals cannot step to Config.running or Config.ub (for ANY fs, pan, vc, g).
		isCfgRun := func(c proof.Term) proof.Term {
			return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return tProp }),
				tLam("_", stmtTy(), func(proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tTrue() }) }) }),
				tFalse(),
				tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }),
				tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }),
				c)
		}
		isCfgRet := func(c proof.Term) proof.Term {
			return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return tProp }),
				tLam("_", stmtTy(), func(proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }) }),
				tFalse(),
				tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tTrue() }) }),
				tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }),
				c)
		}
		rrMot := defMot("RB.mot_rr_ret", 9, func(_, _ proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return rbLocUnpack(ll, func(_, ds, _, _, _ proof.Term) proof.Term {
				return tArrs(tEq(listTy(defTy()), ds, emptyDS), noGlobL(sa[0]), isCfgRet(cc2))
			})
		})
		rrHs := map[int]tStepMinorHandler{
			44: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				return tLam("hds", tEq(listTy(defTy()), mkCons(defTy(), tApps(tC("CoreGo.DeferFrame.mk"), vv("funcId"), vv("argVs")), vv("rest")), emptyDS), func(hds proof.Term) proof.Term {
					return tLam("_", noGlobL(vv("res")), func(proof.Term) proof.Term {
						isNil := func(xs proof.Term) proof.Term {
							return tApps(tC("List.rec", tL1), defTy(), tLam("_", listTy(defTy()), func(proof.Term) proof.Term { return tProp }), tTrue(), tLam("_", defTy(), func(proof.Term) proof.Term { return tLam("_", listTy(defTy()), func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tFalse() }) }) }), xs)
						}
						return tFalseRec(tFalse(), tEqSubst(listTy(defTy()), emptyDS, mkCons(defTy(), tApps(tC("CoreGo.DeferFrame.mk"), vv("funcId"), vv("argVs")), vv("rest")), isNil, tTrueIntro(), tEqSymm(listTy(defTy()), mkCons(defTy(), tApps(tC("CoreGo.DeferFrame.mk"), vv("funcId"), vv("argVs")), vv("rest")), emptyDS, hds)))
					})
				})
			},
			45: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				return tLam("_", tEq(listTy(defTy()), emptyDS, emptyDS), func(proof.Term) proof.Term {
					return tLam("_", noGlobL(mkCons(exprTy(), vv("re"), vv("rest"))), func(proof.Term) proof.Term { return tTrueIntro() })
				})
			},
			46: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				res := mkCons(exprTy(), vv("re"), vv("rest"))
				return tLam("_", tEq(listTy(defTy()), emptyDS, emptyDS), func(proof.Term) proof.Term {
					return tLam("hng", noGlobL(res), func(hng proof.Term) proof.Term {
						return noHasListRace(tApp(tC("CoreGo.GlobalState.pending"), vv("g")), vv("vc'"), vv("tid"), res, ps[1], hng)
					})
				})
			},
			47: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				return tLam("_", tEq(listTy(defTy()), emptyDS, emptyDS), func(proof.Term) proof.Term {
					return tLam("_", noGlobL(mkNil(exprTy())), func(proof.Term) proof.Term { return tTrueIntro() })
				})
			},
		}
		rrRet := e.def("RB.rr_step_is_ret",
			tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"res", listTy(exprTy())}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				return tArrs(
					tEq(listTy(defTy()), tApp(tC("CoreGo.LocalState.defers"), v("l")), emptyDS),
					noGlobL(v("res")),
					mkStep(v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), v("res")), v("l"), v("g")), v("c2")),
					isCfgRet(v("c2")))
			}),
			tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"res", listTy(exprTy())}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				return tLamPrems([]proof.Term{
					tEq(listTy(defTy()), tApp(tC("CoreGo.LocalState.defers"), v("l")), emptyDS),
					noGlobL(v("res")),
					mkStep(v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), v("res")), v("l"), v("g")), v("c2")),
				}, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(rrMot, rrHs, v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), v("res")), v("l"), v("g")), v("c2"), h[2]), h[0], h[1])
				})
			}))
		_ = isCfgRun
		isStmtRR := func(s proof.Term) proof.Term {
			return tStmtMatchProp(tFalse(), map[int]func([]proof.Term) proof.Term{9: func([]proof.Term) proof.Term { return tTrue() }}, s)
		}
		crBnds := []tBnd{{"slh2", heapTy()}, {"fr2", listTy(frTy())}, {"vs2", listTy(valTy())}}
		crPost := e.def("RB.cr_post", tArrs(natTy(), listTy(natTy()), listTy(exprTy()), locTy(), gTy(), cfgTy(), tProp),
			tLams([]tBnd{{"tt", natTy()}, {"dsts", listTy(natTy())}, {"res0", listTy(exprTy())}, {"ll", locTy()}, {"gg", gTy()}, {"cc2", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
				return rbLocUnpack(w("ll"), func(calH, ds, pan, vc, fs proof.Term) proof.Term {
					return rbGUnpack(w("gg"), func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
						return tPis(crBnds, func(u func(string) proof.Term) proof.Term {
							fr := tApps(tC("CoreGo.CallFrame.mk"), w("dsts"), u("slh2"), emptyDS, pNone)
							return tArrs(
								tEq(listTy(defTy()), ds, emptyDS),
								tEq(listTy(frTy()), fs, mkCons(frTy(), fr, u("fr2"))),
								tNot(tEq(listTy(exprTy()), w("res0"), mkNil(exprTy()))),
								noGlobL(w("res0")),
								tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), calH, gh, w("res0")), mkSome(listTy(valTy()), u("vs2"))),
								tEq(cfgTy(), w("cc2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
									mkLoc(tApps(tC("CoreGo.bindParams"), u("slh2"), w("dsts"), u("vs2")), emptyDS, pNone, L.vcTick(vc, w("tt")), u("fr2")), w("gg"))))
						})
					})
				})
			}))
		mot2 := defMot("RB.mot_callRun_ret2", 27, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return tPi("res0", listTy(exprTy()), func(res0 proof.Term) proof.Term {
				return tArr(tEq(stmtTy(), sa[1], tApp(tC("CoreGo.Stmt.returnRun"), res0)),
					tApps(crPost, tt, sa[0], res0, ll, gg, cc2))
			})
		})
		rrInj := e.def("RB.rr_inj",
			tPis([]tBnd{{"r1", listTy(exprTy())}, {"r2", listTy(exprTy())}}, func(v func(string) proof.Term) proof.Term {
				return tArr(tEq(stmtTy(), tApp(tC("CoreGo.Stmt.returnRun"), v("r1")), tApp(tC("CoreGo.Stmt.returnRun"), v("r2"))),
					tEq(listTy(exprTy()), v("r1"), v("r2")))
			}),
			tLams([]tBnd{{"r1", listTy(exprTy())}, {"r2", listTy(exprTy())}}, func(v func(string) proof.Term) proof.Term {
				getRR := func(s proof.Term) proof.Term {
					return tStmtMatch(listTy(exprTy()), v("r1"),
						map[int]func([]proof.Term) proof.Term{9: func(xs []proof.Term) proof.Term { return xs[0] }}, s)
				}
				return tLam("h", tEq(stmtTy(), tApp(tC("CoreGo.Stmt.returnRun"), v("r1")), tApp(tC("CoreGo.Stmt.returnRun"), v("r2"))), func(h proof.Term) proof.Term {
					return tCong(stmtTy(), listTy(exprTy()), tLam("s", stmtTy(), getRR), tApp(tC("CoreGo.Stmt.returnRun"), v("r1")), tApp(tC("CoreGo.Stmt.returnRun"), v("r2")), h)
				})
			}))
		frInj := e.def("RB.fr_cons_inj",
			tPis([]tBnd{{"a", frTy()}, {"b", frTy()}, {"as", listTy(frTy())}, {"bs", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
				return tArr(tEq(listTy(frTy()), mkCons(frTy(), v("a"), v("as")), mkCons(frTy(), v("b"), v("bs"))),
					tAnd(tEq(frTy(), v("a"), v("b")), tEq(listTy(frTy()), v("as"), v("bs"))))
			}),
			tLams([]tBnd{{"a", frTy()}, {"b", frTy()}, {"as", listTy(frTy())}, {"bs", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
				return tLam("h", tEq(listTy(frTy()), mkCons(frTy(), v("a"), v("as")), mkCons(frTy(), v("b"), v("bs"))), func(h proof.Term) proof.Term {
					hd := tLam("xs", listTy(frTy()), func(xs proof.Term) proof.Term {
						return tApps(tC("List.rec", tL1), frTy(), tLam("_", listTy(frTy()), func(proof.Term) proof.Term { return frTy() }), v("a"),
							tLam("x", frTy(), func(x proof.Term) proof.Term { return tLam("_", listTy(frTy()), func(proof.Term) proof.Term { return tLam("_", frTy(), func(proof.Term) proof.Term { return x }) }) }), xs)
					})
					tl := tLam("xs", listTy(frTy()), func(xs proof.Term) proof.Term {
						return tApps(tC("List.rec", tL1), frTy(), tLam("_", listTy(frTy()), func(proof.Term) proof.Term { return listTy(frTy()) }), v("as"),
							tLam("_", frTy(), func(proof.Term) proof.Term { return tLam("rest", listTy(frTy()), func(rest proof.Term) proof.Term { return tLam("_", listTy(frTy()), func(proof.Term) proof.Term { return rest }) }) }), xs)
					})
					return tAndI(tEq(frTy(), v("a"), v("b")), tEq(listTy(frTy()), v("as"), v("bs")),
						tCong(listTy(frTy()), frTy(), hd, mkCons(frTy(), v("a"), v("as")), mkCons(frTy(), v("b"), v("bs")), h),
						tCong(listTy(frTy()), listTy(frTy()), tl, mkCons(frTy(), v("a"), v("as")), mkCons(frTy(), v("b"), v("bs")), h))
				})
			}))
		frMkInj := e.def("RB.fr_mk_inj",
			tPis([]tBnd{
				{"d1", listTy(natTy())}, {"l1", heapTy()}, {"ds1", listTy(defTy())}, {"p1", panTy()},
				{"d2", listTy(natTy())}, {"l2", heapTy()}, {"ds2", listTy(defTy())}, {"p2", panTy()},
			}, func(v func(string) proof.Term) proof.Term {
				f1 := tApps(tC("CoreGo.CallFrame.mk"), v("d1"), v("l1"), v("ds1"), v("p1"))
				f2 := tApps(tC("CoreGo.CallFrame.mk"), v("d2"), v("l2"), v("ds2"), v("p2"))
				return tArr(tEq(frTy(), f1, f2),
					tAnd(tEq(heapTy(), v("l1"), v("l2")), tAnd(tEq(listTy(defTy()), v("ds1"), v("ds2")), tEq(panTy(), v("p1"), v("p2")))))
			}),
			tLams([]tBnd{
				{"d1", listTy(natTy())}, {"l1", heapTy()}, {"ds1", listTy(defTy())}, {"p1", panTy()},
				{"d2", listTy(natTy())}, {"l2", heapTy()}, {"ds2", listTy(defTy())}, {"p2", panTy()},
			}, func(v func(string) proof.Term) proof.Term {
				f1 := tApps(tC("CoreGo.CallFrame.mk"), v("d1"), v("l1"), v("ds1"), v("p1"))
				f2 := tApps(tC("CoreGo.CallFrame.mk"), v("d2"), v("l2"), v("ds2"), v("p2"))
				proj := func(resTy proof.Term, pick func(func(string) proof.Term) proof.Term) proof.Term {
					return tLam("f", frTy(), func(f proof.Term) proof.Term {
						return tApps(tC("CoreGo.CallFrame.rec", tL1), tLam("_", frTy(), func(proof.Term) proof.Term { return resTy }),
							tLams([]tBnd{{"d", listTy(natTy())}, {"l", heapTy()}, {"ds", listTy(defTy())}, {"p", panTy()}}, pick), f)
					})
				}
				return tLam("h", tEq(frTy(), f1, f2), func(h proof.Term) proof.Term {
					el := tCong(frTy(), heapTy(), proj(heapTy(), func(w func(string) proof.Term) proof.Term { return w("l") }), f1, f2, h)
					ed := tCong(frTy(), listTy(defTy()), proj(listTy(defTy()), func(w func(string) proof.Term) proof.Term { return w("ds") }), f1, f2, h)
					ep := tCong(frTy(), panTy(), proj(panTy(), func(w func(string) proof.Term) proof.Term { return w("p") }), f1, f2, h)
					return tAndI(tEq(heapTy(), v("l1"), v("l2")), tAnd(tEq(listTy(defTy()), v("ds1"), v("ds2")), tEq(panTy(), v("p1"), v("p2"))),
						el, tAndI(tEq(listTy(defTy()), v("ds1"), v("ds2")), tEq(panTy(), v("p1"), v("p2")), ed, ep))
				})
			}))
		crNonRR := e.def("RB.cr_non_rr",
			tPis([]tBnd{{"tid", natTy()}, {"dsts", listTy(natTy())}, {"b", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"cc2", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArrs(tNot(isStmtRR(w("b"))),
					tPi("res0", listTy(exprTy()), func(res0 proof.Term) proof.Term {
						return tArr(tEq(stmtTy(), w("b"), tApp(tC("CoreGo.Stmt.returnRun"), res0)),
							tApps(crPost, w("tid"), w("dsts"), res0, w("l"), w("g"), w("cc2")))
					}))
			}),
			tLams([]tBnd{{"tid", natTy()}, {"dsts", listTy(natTy())}, {"b", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"cc2", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
				return tLam("hNot", tNot(isStmtRR(w("b"))), func(hNot proof.Term) proof.Term {
					return tLam("res0", listTy(exprTy()), func(res0 proof.Term) proof.Term {
						return tLam("hrr", tEq(stmtTy(), w("b"), tApp(tC("CoreGo.Stmt.returnRun"), res0)), func(hrr proof.Term) proof.Term {
							return tLams(crBnds, func(u func(string) proof.Term) proof.Term {
								fr := tApps(tC("CoreGo.CallFrame.mk"), w("dsts"), u("slh2"), emptyDS, pNone)
								goal := tEq(cfgTy(), w("cc2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
									mkLoc(tApps(tC("CoreGo.bindParams"), u("slh2"), w("dsts"), u("vs2")), emptyDS, pNone, L.vcTick(tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid")), u("fr2")), w("g")))
								return tLamPrems([]proof.Term{
									tEq(listTy(defTy()), tApp(tC("CoreGo.LocalState.defers"), w("l")), emptyDS),
									tEq(listTy(frTy()), tApp(tC("CoreGo.LocalState.frames"), w("l")), mkCons(frTy(), fr, u("fr2"))),
									tNot(tEq(listTy(exprTy()), res0, mkNil(exprTy()))),
									noGlobL(res0),
									tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), tApp(tC("CoreGo.LocalState.locals"), w("l")), tApp(tC("CoreGo.GlobalState.heap"), w("g")), res0), mkSome(listTy(valTy()), u("vs2"))),
								}, func([]proof.Term) proof.Term {
									return tFalseRec(goal, tApp(hNot, tEqSubst(stmtTy(), tApp(tC("CoreGo.Stmt.returnRun"), res0), w("b"), isStmtRR, tTrueIntro(), tEqSymm(stmtTy(), w("b"), tApp(tC("CoreGo.Stmt.returnRun"), res0), hrr))))
								})
							})
						})
					})
				})
			}))
		crNoStep := e.def("RB.cr_no_step",
			tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"b", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"cc2", cfgTy()}, {"bc2", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArrs(
					mkStep(w("p"), w("tid"), mkRunCfg(w("b"), w("l"), w("g")), w("bc2")),
					tNot(isCfgRet(w("bc2"))),
					tPi("res0", listTy(exprTy()), func(res0 proof.Term) proof.Term {
						return tArr(tEq(stmtTy(), w("b"), tApp(tC("CoreGo.Stmt.returnRun"), res0)),
							tApps(crPost, w("tid"), w("dsts"), res0, w("l"), w("g"), w("cc2")))
					}))
			}),
			tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"b", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"cc2", cfgTy()}, {"bc2", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
				return tLamPrems([]proof.Term{
					mkStep(w("p"), w("tid"), mkRunCfg(w("b"), w("l"), w("g")), w("bc2")),
					tNot(isCfgRet(w("bc2"))),
				}, func(hp []proof.Term) proof.Term {
					return tLam("res0", listTy(exprTy()), func(res0 proof.Term) proof.Term {
						return tLam("hrr", tEq(stmtTy(), w("b"), tApp(tC("CoreGo.Stmt.returnRun"), res0)), func(hrr proof.Term) proof.Term {
							return tLams(crBnds, func(u func(string) proof.Term) proof.Term {
								fr := tApps(tC("CoreGo.CallFrame.mk"), w("dsts"), u("slh2"), emptyDS, pNone)
								goal := tEq(cfgTy(), w("cc2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
									mkLoc(tApps(tC("CoreGo.bindParams"), u("slh2"), w("dsts"), u("vs2")), emptyDS, pNone, L.vcTick(tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid")), u("fr2")), w("g")))
								return tLamPrems([]proof.Term{
									tEq(listTy(defTy()), tApp(tC("CoreGo.LocalState.defers"), w("l")), emptyDS),
									tEq(listTy(frTy()), tApp(tC("CoreGo.LocalState.frames"), w("l")), mkCons(frTy(), fr, u("fr2"))),
									tNot(tEq(listTy(exprTy()), res0, mkNil(exprTy()))),
									noGlobL(res0),
									tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), tApp(tC("CoreGo.LocalState.locals"), w("l")), tApp(tC("CoreGo.GlobalState.heap"), w("g")), res0), mkSome(listTy(valTy()), u("vs2"))),
								}, func(h []proof.Term) proof.Term {
									hStRR := tEqSubst(stmtTy(), w("b"), tApp(tC("CoreGo.Stmt.returnRun"), res0), func(s proof.Term) proof.Term {
										return mkStep(w("p"), w("tid"), mkRunCfg(s, w("l"), w("g")), w("bc2"))
									}, hp[0], hrr)
									return tFalseRec(goal, tApp(hp[1], tApps(rrRet, w("p"), w("tid"), res0, w("l"), w("g"), w("bc2"), h[0], h[3], hStRR)))
								})
							})
						})
					})
				})
			}))
		c67Bnds := []tBnd{{"tid", natTy()}, {"dsts", listTy(natTy())}, {"res", listTy(exprTy())}, {"vals", listTy(valTy())},
			{"calleeH", heapTy()}, {"savedLh", heapTy()}, {"savedLh'", heapTy()}, {"savedDs", listTy(defTy())}, {"savedPan", panTy()},
			{"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()},
			{"ps", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}
		c67Prems := func(w func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApps(tC("CoreGo.VCTickEq"), w("vc"), w("tid"), w("vc'")),
				tApps(tC("CoreGo.NoExprListGlobalRace"), w("ps"), w("vc'"), w("tid"), w("res"), w("ps'")),
				mkEvalLW(w("calleeH"), w("gh"), w("res"), mkSome(listTy(valTy()), w("vals"))),
				tApps(tC("CoreGo.BindParamsEq"), w("savedLh"), w("dsts"), w("vals"), w("savedLh'")),
			}
		}
		cr67 := e.def("RB.cr_case67",
			tPis(c67Bnds, func(w func(string) proof.Term) proof.Term {
				fr1 := tApps(tC("CoreGo.CallFrame.mk"), w("dsts"), w("savedLh"), w("savedDs"), w("savedPan"))
				l0 := mkLoc(w("calleeH"), emptyDS, pNone, w("vc"), mkCons(frTy(), fr1, w("fs")))
				l1 := mkLoc(w("savedLh'"), w("savedDs"), w("savedPan"), w("vc'"), w("fs"))
				g1 := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs"))
				g0 := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs"))
				return tArrs(append(c67Prems(w),
					tPi("res0", listTy(exprTy()), func(res0 proof.Term) proof.Term {
						return tArr(tEq(stmtTy(), tApp(tC("CoreGo.Stmt.returnRun"), w("res")), tApp(tC("CoreGo.Stmt.returnRun"), res0)),
							tApps(crPost, w("tid"), w("dsts"), res0, l0, g0, mkRunCfg(tC("CoreGo.Stmt.skip"), l1, g1)))
					}))...)
			}),
			tLams(c67Bnds, func(w func(string) proof.Term) proof.Term {
				return tLamPrems(c67Prems(w), func(ps []proof.Term) proof.Term {
					return tLam("res0", listTy(exprTy()), func(res0 proof.Term) proof.Term {
						return tLam("hrr", tEq(stmtTy(), tApp(tC("CoreGo.Stmt.returnRun"), w("res")), tApp(tC("CoreGo.Stmt.returnRun"), res0)), func(hrr proof.Term) proof.Term {
							eqRes := tApps(rrInj, w("res"), res0, hrr)
							return tLams(crBnds, func(u func(string) proof.Term) proof.Term {
								fr1 := tApps(tC("CoreGo.CallFrame.mk"), w("dsts"), w("savedLh"), w("savedDs"), w("savedPan"))
								fr2 := tApps(tC("CoreGo.CallFrame.mk"), w("dsts"), u("slh2"), emptyDS, pNone)
								return tLamPrems([]proof.Term{
									tEq(listTy(defTy()), emptyDS, emptyDS),
									tEq(listTy(frTy()), mkCons(frTy(), fr1, w("fs")), mkCons(frTy(), fr2, u("fr2"))),
									tNot(tEq(listTy(exprTy()), res0, mkNil(exprTy()))),
									noGlobL(res0),
									tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), w("calleeH"), w("gh"), res0), mkSome(listTy(valTy()), u("vs2"))),
								}, func(h []proof.Term) proof.Term {
									hng := tEqSubst(listTy(exprTy()), res0, w("res"), noGlobL, h[3], tEqSymm(listTy(exprTy()), w("res"), res0, eqRes))
									hEvR := tEqSubst(listTy(exprTy()), res0, w("res"), func(xs proof.Term) proof.Term {
										return tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), w("calleeH"), w("gh"), xs), mkSome(listTy(valTy()), u("vs2")))
									}, h[4], tEqSymm(listTy(exprTy()), w("res"), res0, eqRes))
									hcons := tApps(frInj, fr1, fr2, w("fs"), u("fr2"), h[1])
									hf := tAndL(tEq(frTy(), fr1, fr2), tEq(listTy(frTy()), w("fs"), u("fr2")), hcons)
									efs := tAndR(tEq(frTy(), fr1, fr2), tEq(listTy(frTy()), w("fs"), u("fr2")), hcons)
									hm := tApps(frMkInj, w("dsts"), w("savedLh"), w("savedDs"), w("savedPan"), w("dsts"), u("slh2"), emptyDS, pNone, hf)
									eslh := tAndL(tEq(heapTy(), w("savedLh"), u("slh2")), tAnd(tEq(listTy(defTy()), w("savedDs"), emptyDS), tEq(panTy(), w("savedPan"), pNone)), hm)
									hm2 := tAndR(tEq(heapTy(), w("savedLh"), u("slh2")), tAnd(tEq(listTy(defTy()), w("savedDs"), emptyDS), tEq(panTy(), w("savedPan"), pNone)), hm)
									esds := tAndL(tEq(listTy(defTy()), w("savedDs"), emptyDS), tEq(panTy(), w("savedPan"), pNone), hm2)
									espan := tAndR(tEq(listTy(defTy()), w("savedDs"), emptyDS), tEq(panTy(), w("savedPan"), pNone), hm2)
									vc2 := L.vcTick(w("vc"), w("tid"))
									hvt := tEqSymm(vcTy(), vc2, w("vc'"), tApps(I.vcTickToFn, w("vc"), w("tid"), w("vc'"), ps[0]))
									hpse := noListRaceId(w("ps"), w("vc'"), w("tid"), w("res"), w("ps'"), ps[1], hng)
									evL := tApps(I.evalListToFn, w("calleeH"), w("gh"), w("res"), mkSome(listTy(valTy()), w("vals")), ps[2])
									eqVs := tApps(L.optValsSomeInj, w("vals"), u("vs2"), tEqTrans(optTy(listTy(valTy())), mkSome(listTy(valTy()), w("vals")), tApps(tC("CoreGo.evalExprList"), w("calleeH"), w("gh"), w("res")), mkSome(listTy(valTy()), u("vs2")), tEqSymm(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), w("calleeH"), w("gh"), w("res")), mkSome(listTy(valTy()), w("vals")), evL), hEvR))
									bp := tApps(I.bindParamsFn, w("savedLh"), w("dsts"), w("vals"), w("savedLh'"), ps[3])
									eqLH := tEqTrans(heapTy(), w("savedLh'"), tApps(tC("CoreGo.bindParams"), w("savedLh"), w("dsts"), w("vals")), tApps(tC("CoreGo.bindParams"), u("slh2"), w("dsts"), u("vs2")),
										tEqSymm(heapTy(), tApps(tC("CoreGo.bindParams"), w("savedLh"), w("dsts"), w("vals")), w("savedLh'"), bp),
										tEqTrans(heapTy(), tApps(tC("CoreGo.bindParams"), w("savedLh"), w("dsts"), w("vals")), tApps(tC("CoreGo.bindParams"), u("slh2"), w("dsts"), w("vals")), tApps(tC("CoreGo.bindParams"), u("slh2"), w("dsts"), u("vs2")),
											tCong(heapTy(), heapTy(), tLam("h0", heapTy(), func(h0 proof.Term) proof.Term { return tApps(tC("CoreGo.bindParams"), h0, w("dsts"), w("vals")) }), w("savedLh"), u("slh2"), eslh),
											tCong(listTy(valTy()), heapTy(), tApp(tApps(tC("CoreGo.bindParams"), u("slh2")), w("dsts")), w("vals"), u("vs2"), eqVs)))
									lh2 := tApps(tC("CoreGo.bindParams"), u("slh2"), w("dsts"), u("vs2"))
									l1 := mkLoc(w("savedLh'"), w("savedDs"), w("savedPan"), w("vc'"), w("fs"))
									l2 := mkLoc(lh2, emptyDS, pNone, vc2, u("fr2"))
									eqL := tEqTrans(locTy(), l1, mkLoc(lh2, w("savedDs"), w("savedPan"), w("vc'"), w("fs")), l2,
										tCong(heapTy(), locTy(), tLam("h0", heapTy(), func(h0 proof.Term) proof.Term { return mkLoc(h0, w("savedDs"), w("savedPan"), w("vc'"), w("fs")) }), w("savedLh'"), lh2, eqLH),
										tEqTrans(locTy(), mkLoc(lh2, w("savedDs"), w("savedPan"), w("vc'"), w("fs")), mkLoc(lh2, emptyDS, w("savedPan"), w("vc'"), w("fs")), l2,
											tCong(listTy(defTy()), locTy(), tLam("d0", listTy(defTy()), func(d0 proof.Term) proof.Term { return mkLoc(lh2, d0, w("savedPan"), w("vc'"), w("fs")) }), w("savedDs"), emptyDS, esds),
											tEqTrans(locTy(), mkLoc(lh2, emptyDS, w("savedPan"), w("vc'"), w("fs")), mkLoc(lh2, emptyDS, pNone, w("vc'"), w("fs")), l2,
												tCong(panTy(), locTy(), tLam("p0", panTy(), func(p0 proof.Term) proof.Term { return mkLoc(lh2, emptyDS, p0, w("vc'"), w("fs")) }), w("savedPan"), pNone, espan),
												tEqTrans(locTy(), mkLoc(lh2, emptyDS, pNone, w("vc'"), w("fs")), mkLoc(lh2, emptyDS, pNone, vc2, w("fs")), l2,
													tCong(vcTy(), locTy(), tLam("v0", vcTy(), func(v0 proof.Term) proof.Term { return mkLoc(lh2, emptyDS, pNone, v0, w("fs")) }), w("vc'"), vc2, hvt),
													tCong(listTy(frTy()), locTy(), tLam("f0", listTy(frTy()), func(f0 proof.Term) proof.Term { return mkLoc(lh2, emptyDS, pNone, vc2, f0) }), w("fs"), u("fr2"), efs)))))
									g1 := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs"))
									g2 := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs"))
									return tEqTrans(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), l1, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g2),
										tCong(locTy(), cfgTy(), tLam("l0", locTy(), func(l0 proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), l0, g1) }), l1, l2, eqL),
										tCong(listTy(accTy()), cfgTy(), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), l2, mkG(w("gh"), w("ms"), w("cs"), w("av"), p0, w("na"), w("obs"))) }), w("ps'"), w("ps"), hpse))
								})
							})
						})
					})
				})
			}))
		c68Bnds := []tBnd{{"tid", natTy()}, {"dsts", listTy(natTy())}, {"res", listTy(exprTy())}, {"calleeH", heapTy()}, {"savedLh", heapTy()}, {"savedDs", listTy(defTy())}, {"savedPan", panTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"g", gTy()}}
		cr68 := e.def("RB.cr_case68",
			tPis(c68Bnds, func(w func(string) proof.Term) proof.Term {
				fr1 := tApps(tC("CoreGo.CallFrame.mk"), w("dsts"), w("savedLh"), w("savedDs"), w("savedPan"))
				l0 := mkLoc(w("calleeH"), emptyDS, pNone, w("vc"), mkCons(frTy(), fr1, w("fs")))
				return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), w("vc"), w("tid"), w("res")),
					tPi("res0", listTy(exprTy()), func(res0 proof.Term) proof.Term {
						return tArr(tEq(stmtTy(), tApp(tC("CoreGo.Stmt.returnRun"), w("res")), tApp(tC("CoreGo.Stmt.returnRun"), res0)),
							tApps(crPost, w("tid"), w("dsts"), res0, l0, w("g"), tC("CoreGo.Config.ub")))
					}))
			}),
			tLams(c68Bnds, func(w func(string) proof.Term) proof.Term {
				return tLam("hr", tApps(tC("CoreGo.HasExprListGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), w("vc"), w("tid"), w("res")), func(hr proof.Term) proof.Term {
					return tLam("res0", listTy(exprTy()), func(res0 proof.Term) proof.Term {
						return tLam("hrr", tEq(stmtTy(), tApp(tC("CoreGo.Stmt.returnRun"), w("res")), tApp(tC("CoreGo.Stmt.returnRun"), res0)), func(hrr proof.Term) proof.Term {
							eqRes := tApps(rrInj, w("res"), res0, hrr)
							return tLams(crBnds, func(u func(string) proof.Term) proof.Term {
								fr2 := tApps(tC("CoreGo.CallFrame.mk"), w("dsts"), u("slh2"), emptyDS, pNone)
								fr1 := tApps(tC("CoreGo.CallFrame.mk"), w("dsts"), w("savedLh"), w("savedDs"), w("savedPan"))
								goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.bindParams"), u("slh2"), w("dsts"), u("vs2")), emptyDS, pNone, L.vcTick(w("vc"), w("tid")), u("fr2")), w("g")))
								return tLamPrems([]proof.Term{
									tEq(listTy(defTy()), emptyDS, emptyDS),
									tEq(listTy(frTy()), mkCons(frTy(), fr1, w("fs")), mkCons(frTy(), fr2, u("fr2"))),
									tNot(tEq(listTy(exprTy()), res0, mkNil(exprTy()))),
									noGlobL(res0),
									tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), w("calleeH"), tApp(tC("CoreGo.GlobalState.heap"), w("g")), res0), mkSome(listTy(valTy()), u("vs2"))),
								}, func(h []proof.Term) proof.Term {
									hng := tEqSubst(listTy(exprTy()), res0, w("res"), noGlobL, h[3], tEqSymm(listTy(exprTy()), w("res"), res0, eqRes))
									return tFalseRec(goal, noHasListRace(tApp(tC("CoreGo.GlobalState.pending"), w("g")), w("vc"), w("tid"), w("res"), hr, hng))
								})
							})
						})
					})
				})
			}))
		c69Bnds := []tBnd{{"tid", natTy()}, {"dsts", listTy(natTy())}, {"calleeH", heapTy()}, {"savedLh", heapTy()}, {"savedDs", listTy(defTy())}, {"savedPan", panTy()}, {"fs", listTy(frTy())}, {"vc", vcTy()}, {"g", gTy()}}
		cr69 := e.def("RB.cr_case69",
			tPis(c69Bnds, func(w func(string) proof.Term) proof.Term {
				fr1 := tApps(tC("CoreGo.CallFrame.mk"), w("dsts"), w("savedLh"), w("savedDs"), w("savedPan"))
				l0 := mkLoc(w("calleeH"), emptyDS, pNone, w("vc"), mkCons(frTy(), fr1, w("fs")))
				l1 := mkLoc(w("savedLh"), w("savedDs"), w("savedPan"), w("vc"), w("fs"))
				return tPi("res0", listTy(exprTy()), func(res0 proof.Term) proof.Term {
					return tArr(tEq(stmtTy(), tApp(tC("CoreGo.Stmt.returnRun"), mkNil(exprTy())), tApp(tC("CoreGo.Stmt.returnRun"), res0)),
						tApps(crPost, w("tid"), w("dsts"), res0, l0, w("g"), mkRunCfg(tC("CoreGo.Stmt.skip"), l1, w("g"))))
				})
			}),
			tLams(c69Bnds, func(w func(string) proof.Term) proof.Term {
				return tLam("res0", listTy(exprTy()), func(res0 proof.Term) proof.Term {
					return tLam("hrr", tEq(stmtTy(), tApp(tC("CoreGo.Stmt.returnRun"), mkNil(exprTy())), tApp(tC("CoreGo.Stmt.returnRun"), res0)), func(hrr proof.Term) proof.Term {
						eqRes := tApps(rrInj, mkNil(exprTy()), res0, hrr)
						return tLams(crBnds, func(u func(string) proof.Term) proof.Term {
							fr2 := tApps(tC("CoreGo.CallFrame.mk"), w("dsts"), u("slh2"), emptyDS, pNone)
							fr1 := tApps(tC("CoreGo.CallFrame.mk"), w("dsts"), w("savedLh"), w("savedDs"), w("savedPan"))
							goal := tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("savedLh"), w("savedDs"), w("savedPan"), w("vc"), w("fs")), w("g")),
								mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.bindParams"), u("slh2"), w("dsts"), u("vs2")), emptyDS, pNone, L.vcTick(w("vc"), w("tid")), u("fr2")), w("g")))
							return tLamPrems([]proof.Term{
								tEq(listTy(defTy()), emptyDS, emptyDS),
								tEq(listTy(frTy()), mkCons(frTy(), fr1, w("fs")), mkCons(frTy(), fr2, u("fr2"))),
								tNot(tEq(listTy(exprTy()), res0, mkNil(exprTy()))),
								noGlobL(res0),
								tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), w("calleeH"), tApp(tC("CoreGo.GlobalState.heap"), w("g")), res0), mkSome(listTy(valTy()), u("vs2"))),
							}, func(h []proof.Term) proof.Term {
								return tFalseRec(goal, tApp(h[2], tEqSymm(listTy(exprTy()), mkNil(exprTy()), res0, eqRes)))
							})
						})
					})
				})
			}))
		hs := map[int]tStepMinorHandler{
			65: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				cc2 := mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), vv("b'")), vv("l'"), vv("g'"))
				bc2 := mkRunCfg(vv("b'"), vv("l'"), vv("g'"))
				return tApps(crNoStep, vv("p"), vv("tid"), vv("dsts"), vv("b"), vv("l"), vv("g"), cc2, bc2, ps[0], tLam("x", tFalse(), func(x proof.Term) proof.Term { return x }))
			},
			66: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tApps(crNoStep, vv("p"), vv("tid"), vv("dsts"), vv("b"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), tC("CoreGo.Config.ub"), ps[0], tLam("x", tFalse(), func(x proof.Term) proof.Term { return x }))
			},
			67: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tApps(cr67, vv("tid"), vv("dsts"), vv("res"), vv("vals"),
					vv("calleeH"), vv("savedLh"), vv("savedLh'"), vv("savedDs"), vv("savedPan"),
					vv("vc"), vv("vc'"), vv("fs"), vv("gh"), vv("ms"), vv("cs"), vv("av"),
					vv("ps"), vv("ps'"), vv("na"), vv("obs"), ps[0], ps[1], ps[2], ps[3])
			},
			68: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tApps(cr68, vv("tid"), vv("dsts"), vv("res"), vv("calleeH"), vv("savedLh"), vv("savedDs"), vv("savedPan"), vv("vc"), vv("fs"), vv("g"), ps[0])
			},
			69: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				return tApps(cr69, vv("tid"), vv("dsts"), vv("calleeH"), vv("savedLh"), vv("savedDs"), vv("savedPan"), vv("fs"), vv("vc"), vv("g"))
			},
			70: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				frame := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("savedLh"), vv("savedDs"), vv("savedPan"))
				l0 := mkLoc(vv("calleeH"), emptyDS, pNone, vv("vc"), mkCons(frTy(), frame, vv("fs")))
				cc2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("savedLh"), vv("savedDs"), vv("savedPan"), vv("vc"), vv("fs")), vv("g"))
				return tApps(crNonRR, vv("tid"), vv("dsts"), tC("CoreGo.Stmt.skip"), l0, vv("g"), cc2, tLam("x", tFalse(), func(x proof.Term) proof.Term { return x }))
			},
			71: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				l0 := mkLoc(vv("calleeH"), mkCons(defTy(), tApps(tC("CoreGo.DeferFrame.mk"), vv("funcId"), vv("argVs")), vv("rest")), pNone, vv("vc"), vv("fs"))
				cc2 := mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), vv("fn"))), mkLoc(vv("calleeH'"), vv("rest"), pNone, vv("vc"), vv("fs")), vv("g"))
				return tApps(crNonRR, vv("tid"), vv("dsts"), tC("CoreGo.Stmt.skip"), l0, vv("g"), cc2, tLam("x", tFalse(), func(x proof.Term) proof.Term { return x }))
			},
			72: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				frame := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("savedLh"), vv("savedDs"), vv("savedPan"))
				panSt := tApp(tC("CoreGo.PanicState.panicking"), vv("pv"))
				l0 := mkLoc(vv("calleeH"), emptyDS, panSt, vv("vc"), mkCons(frTy(), frame, vv("fs")))
				cc2 := mkRunCfg(tApp(tC("CoreGo.Stmt.panicRun"), vv("ve")), mkLoc(vv("savedLh"), vv("savedDs"), panSt, vv("vc"), vv("fs")), vv("g"))
				return tApps(crNonRR, vv("tid"), vv("dsts"), tApp(tC("CoreGo.Stmt.panicRun"), vv("ve")), l0, vv("g"), cc2, tLam("x", tFalse(), func(x proof.Term) proof.Term { return x }))
			},
		}
		I.invCallRunRet = e.def("RB.inv_callRun_ret",
			tPis(stdGBnds(tBnd{"dsts", listTy(natTy())}, tBnd{"res", listTy(exprTy())}, tBnd{"slh", heapTy()}, tBnd{"frest", listTy(frTy())}, tBnd{"vals", listTy(valTy())}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), tApp(tC("CoreGo.Stmt.returnRun"), v("res")))
				fr := tApps(tC("CoreGo.CallFrame.mk"), v("dsts"), v("slh"), emptyDS, pNone)
				return tArrs(
					tEq(listTy(frTy()), v("fs"), mkCons(frTy(), fr, v("frest"))),
					tNot(tEq(listTy(exprTy()), v("res"), mkNil(exprTy()))),
					noGlobL(v("res")),
					tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), v("lh"), v("gh"), v("res")), mkSome(listTy(valTy()), v("vals"))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
					tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
						I.mkLocFree(tApps(tC("CoreGo.bindParams"), v("slh"), v("dsts"), v("vals")), L.vcTick(v("vc"), v("tid")), v("frest")), mkStdG(v))))
			}),
			tLams(stdGBnds(tBnd{"dsts", listTy(natTy())}, tBnd{"res", listTy(exprTy())}, tBnd{"slh", heapTy()}, tBnd{"frest", listTy(frTy())}, tBnd{"vals", listTy(valTy())}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), tApp(tC("CoreGo.Stmt.returnRun"), v("res")))
				fr := tApps(tC("CoreGo.CallFrame.mk"), v("dsts"), v("slh"), emptyDS, pNone)
				return tLamPrems([]proof.Term{
					tEq(listTy(frTy()), v("fs"), mkCons(frTy(), fr, v("frest"))),
					tNot(tEq(listTy(exprTy()), v("res"), mkNil(exprTy()))),
					noGlobL(v("res")),
					tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), v("lh"), v("gh"), v("res")), mkSome(listTy(valTy()), v("vals"))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
				}, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(mot2, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h[4]),
						v("res"), tRefl(stmtTy(), tApp(tC("CoreGo.Stmt.returnRun"), v("res"))),
						v("slh"), v("frest"), v("vals"), tRefl(listTy(defTy()), emptyDS), h[0], h[1], h[2], h[3])
				})
			}))
	}
}
