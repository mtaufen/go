//go:build verify

package ringbuf

import (
	"fmt"

	"github.com/mtaufen/go-verify/proof"
)

// preState represents one straight-line pre-spawn MainPre configuration.
// At every MainPre state:
//   - ths = [ThreadState 0 st (LocalState lh [] none vc fs)]
//   - g   = GlobalState gh ms cs [] ps na []
//   - AllPreAccOK vc ps
//   - lh satisfies `facts`
//   - fs = nil (in f10) or [CallFrame [28] slh [] none] (in f7)
type preState struct {
	name   string
	stmt   proof.Term
	facts  []symFact
	inF7   bool
	gh     proof.Term
	ms     proof.Term
	cs     proof.Term
	na     proof.Term
	isGo   bool
	pred   proof.Term // (sys : SysConfig) -> Prop
	stepFn func(next proof.Term) proof.Term
}

// buildMainPre builds the finite straight-line chain of MainPre states from
// InitSysConfig p 10 through f7(4) and makeChan bool 2 up to `go 8 [28, 29]`.
// Returns:
//   - prePred : (sys : SysConfig) -> Prop  (disjunction of all MainPre states)
//   - initPf  : prePred (InitSysConfig p entryID)
//   - preLast : preState at `go 8 [28, 29]` (for SysStep.spawn -> Post)
//   - prePres : ∀ sys sys', prePred sys -> SysStep p sys sys' -> prePred sys' ∨ postPred sys'
type mpSpawnCtx struct {
	v       func(string) proof.Term
	prems   []proof.Term
	hs      []proof.Term
	stmt    proof.Term
	lh, vc  proof.Term
	fs, psL proof.Term
	gh, ms  proof.Term
	cs, na  proof.Term
	hAcc    proof.Term
	hLH     proof.Term
	hFS     proof.Term
	sysP    proof.Term
}

func (c *rbCtx) buildMainPre(entryID int, postPred proof.Term, mkPostFromSpawn func(sc mpSpawnCtx) proof.Term) (
	prePred proof.Term,
	initPf proof.Term,
	preLastStmt proof.Term,
	buildPrePres func(goal proof.Term, sys, sysP, hPre, hSys proof.Term) proof.Term,
	preIsRunning proof.Term,
) {
	e, L, I, G := c.e, c.L, c.I, c.G
	f10 := c.rw(c.fnBodyRaw[10])
	f7 := c.rw(c.fnBodyRaw[7])

	// Build concrete intermediate global heaps matching heapWrite append order (0,2,3,4,5,6,7,8,9,1).
	kv := func(k, v proof.Term) proof.Term { return mkPair(natTy(), valTy(), k, v) }
	pairNV := prodTy(natTy(), valTy())
	gh0 := c.emptyH
	gh1 := e.def("RB.pre_gh1", heapTy(), mkList(pairNV, kv(L.nat0, c.vMu0)))
	gh2 := e.def("RB.pre_gh2", heapTy(), mkList(pairNV, kv(L.nat0, c.vMu0), kv(L.nat2, c.mkIntV(L.bv0))))
	gh3 := e.def("RB.pre_gh3", heapTy(), mkList(pairNV, kv(L.nat0, c.vMu0), kv(L.nat2, c.mkIntV(L.bv0)), kv(L.nat3, c.mkIntV(L.bv0))))
	gh4 := e.def("RB.pre_gh4", heapTy(), mkList(pairNV, kv(L.nat0, c.vMu0), kv(L.nat2, c.mkIntV(L.bv0)), kv(L.nat3, c.mkIntV(L.bv0)), kv(L.nat4, c.mkIntV(L.bv0))))
	gh5 := e.def("RB.pre_gh5", heapTy(), mkList(pairNV,
		kv(L.nat0, c.vMu0), kv(L.nat2, c.mkIntV(L.bv0)), kv(L.nat3, c.mkIntV(L.bv0)), kv(L.nat4, c.mkIntV(L.bv0)),
		kv(L.nat5, L.vi4), kv(L.nat6, L.vi0), kv(L.nat7, L.vi0), kv(L.nat8, L.vi0), kv(L.nat9, L.vi0)))
	gh6 := tApps(L.mkGH, L.bv0, L.bv0, L.bv0, L.vi0, L.vi0, L.vi0, L.vi0)
	ms0 := c.emptyMS
	ms1 := tApps(G.muEntry, mkNone(natTy()), L.emptyVC)
	cs0 := c.emptyCS
	cs1 := tApp(G.chEntry, mkNil(chEntryTy()))

	// Define a single pre-state predicate:
	// RB.MP_k sys := ∃ lh vc fs ps,
	//   sys = running [mkTh 0 st (mkLocF lh vc fs)] (mkG gh ms cs [] ps na []) ∧
	//   AllPreAccOK vc ps ∧ lhFacts lh ∧ fsEq fs
	mkMPPred := func(idx int, st proof.Term, facts []symFact, inF7 bool, gh, ms, cs, na proof.Term) proof.Term {
		fsP := func(fs proof.Term) proof.Term {
			if !inF7 {
				return tEq(listTy(frTy()), fs, c.emptyFS)
			}
			return tEx(heapTy(), tLam("slh", heapTy(), func(slh proof.Term) proof.Term {
				return tEq(listTy(frTy()), fs, mkList(frTy(), tApps(tC("CoreGo.CallFrame.mk"), mkList(natTy(), c.nat(28)), slh, c.emptyDS, c.pNone)))
			}))
		}
		return e.def(fmt.Sprintf("RB.MP_%d", idx), tArr(sysCfgTy(), tProp),
			tLam("sys", sysCfgTy(), func(sys proof.Term) proof.Term {
				return tEx(heapTy(), tLam("lh", heapTy(), func(lh proof.Term) proof.Term {
					return tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tEx(listTy(frTy()), tLam("fs", listTy(frTy()), func(fs proof.Term) proof.Term {
							return tEx(listTy(accTy()), tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
								th := mkTh(L.nat0, st, c.mkLocF(lh, vc, fs))
								g := mkG(gh, ms, cs, c.emptyAV, ps, na, c.emptyObs)
								return tAnd(tEq(sysCfgTy(), sys, mkSysRun(mkList(thTy(), th), g)),
									tAnd(tApps(G.allPreAcc, vc, ps),
										tAnd(c.symFactsOf(lh, facts), fsP(fs))))
							}))
						}))
					}))
				}))
			}))
	}
	packMP := func(sys, st proof.Term, facts []symFact, inF7 bool, gh, ms, cs, na, lh, vc, fs, ps, hEq, hAcc, hLH, hFS proof.Term) proof.Term {
		fsP := func(fx proof.Term) proof.Term {
			if !inF7 {
				return tEq(listTy(frTy()), fx, c.emptyFS)
			}
			return tEx(heapTy(), tLam("slh", heapTy(), func(slh proof.Term) proof.Term {
				return tEq(listTy(frTy()), fx, mkList(frTy(), tApps(tC("CoreGo.CallFrame.mk"), mkList(natTy(), c.nat(28)), slh, c.emptyDS, c.pNone)))
			}))
		}
		mkB := func(lx, vx, fx, px proof.Term) proof.Term {
			th := mkTh(L.nat0, st, c.mkLocF(lx, vx, fx))
			g := mkG(gh, ms, cs, c.emptyAV, px, na, c.emptyObs)
			return tAnd(tEq(sysCfgTy(), sys, mkSysRun(mkList(thTy(), th), g)),
				tAnd(tApps(G.allPreAcc, vx, px),
					tAnd(c.symFactsOf(lx, facts), fsP(fx))))
		}
		th := mkTh(L.nat0, st, c.mkLocF(lh, vc, fs))
		g := mkG(gh, ms, cs, c.emptyAV, ps, na, c.emptyObs)
		p0 := tEq(sysCfgTy(), sys, mkSysRun(mkList(thTy(), th), g))
		p1 := tApps(G.allPreAcc, vc, ps)
		p2 := c.symFactsOf(lh, facts)
		p3 := fsP(fs)
		hAnd := tAndI(p0, tAnd(p1, tAnd(p2, p3)), hEq, tAndI(p1, tAnd(p2, p3), hAcc, tAndI(p2, p3, hLH, hFS)))
		return tExI(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
			return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
					return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) }))
				}))
			}))
		}), lh,
			tExI(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
					return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lh, vx, fx, px) }))
				}))
			}), vc,
				tExI(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
					return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lh, vc, fx, px) }))
				}), fs,
					tExI(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lh, vc, fs, px) }), ps, hAnd))))
	}
	unpackMP := func(sys, st proof.Term, facts []symFact, inF7 bool, gh, ms, cs, na, goal, h proof.Term,
		body func(lh, vc, fs, ps, hEq, hAcc, hLH, hFS proof.Term) proof.Term,
	) proof.Term {
		fsP := func(fx proof.Term) proof.Term {
			if !inF7 {
				return tEq(listTy(frTy()), fx, c.emptyFS)
			}
			return tEx(heapTy(), tLam("slh", heapTy(), func(slh proof.Term) proof.Term {
				return tEq(listTy(frTy()), fx, mkList(frTy(), tApps(tC("CoreGo.CallFrame.mk"), mkList(natTy(), c.nat(28)), slh, c.emptyDS, c.pNone)))
			}))
		}
		mkB := func(lx, vx, fx, px proof.Term) proof.Term {
			th := mkTh(L.nat0, st, c.mkLocF(lx, vx, fx))
			g := mkG(gh, ms, cs, c.emptyAV, px, na, c.emptyObs)
			return tAnd(tEq(sysCfgTy(), sys, mkSysRun(mkList(thTy(), th), g)),
				tAnd(tApps(G.allPreAcc, vx, px),
					tAnd(c.symFactsOf(lx, facts), fsP(fx))))
		}
		return tExE(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
			return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
					return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) }))
				}))
			}))
		}), goal, h, tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
			return tLam("e1", tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
					return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) }))
				}))
			})), func(e1 proof.Term) proof.Term {
				return tExE(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
					return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
						return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) }))
					}))
				}), goal, e1, tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
					return tLam("e2", tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
						return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) }))
					})), func(e2 proof.Term) proof.Term {
						return tExE(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
							return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) }))
						}), goal, e2, tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
							return tLam("e3", tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) })), func(e3 proof.Term) proof.Term {
								return tExE(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) }), goal, e3,
									tLam("px", listTy(accTy()), func(px proof.Term) proof.Term {
										return tLam("hc", mkB(lx, vx, fx, px), func(hc proof.Term) proof.Term {
											th := mkTh(L.nat0, st, c.mkLocF(lx, vx, fx))
											g := mkG(gh, ms, cs, c.emptyAV, px, na, c.emptyObs)
											p0 := tEq(sysCfgTy(), sys, mkSysRun(mkList(thTy(), th), g))
											p1 := tApps(G.allPreAcc, vx, px)
											p2 := c.symFactsOf(lx, facts)
											p3 := fsP(fx)
											h0 := tAndL(p0, tAnd(p1, tAnd(p2, p3)), hc)
											r1 := tAndR(p0, tAnd(p1, tAnd(p2, p3)), hc)
											h1 := tAndL(p1, tAnd(p2, p3), r1)
											r2 := tAndR(p1, tAnd(p2, p3), r1)
											return body(lx, vx, fx, px, h0, h1, tAndL(p2, p3, r2), tAndR(p2, p3, r2))
										})
									}))
							})
						}))
					})
				}))
			})
		}))
	}

	// Extract RB.pre_no_race_tid0 once (tid=0 never races with itself in MainPre).
	preNoRaceTid0 := e.def("RB.pre_no_race_tid0",
		tPis([]tBnd{{"vc0", vcTy()}, {"ps0", listTy(accTy())}, {"vcx", vcTy()}, {"addr", natTy()}, {"k", tC("CoreGo.AccessKind")}, {"tm", natTy()}, {"res", boolTy()}}, func(u func(string) proof.Term) proof.Term {
			return tArrs(tApps(G.allPreAcc, u("vc0"), u("ps0")),
				tApps(tC("CoreGo.HasRaceEq"), u("ps0"), u("vcx"), mkAcc(L.nat0, u("addr"), u("k"), u("tm")), u("res")),
				tEq(boolTy(), u("res"), mkBool(false)))
		}),
		tLams([]tBnd{{"vc0", vcTy()}, {"ps0", listTy(accTy())}, {"vcx", vcTy()}, {"addr", natTy()}, {"k", tC("CoreGo.AccessKind")}, {"tm", natTy()}, {"res", boolTy()}}, func(u func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(G.allPreAcc, u("vc0"), u("ps0")),
				tApps(tC("CoreGo.HasRaceEq"), u("ps0"), u("vcx"), mkAcc(L.nat0, u("addr"), u("k"), u("tm")), u("res")),
			}, func(hu []proof.Term) proof.Term {
				mot := tLam("xs", listTy(accTy()), func(xs proof.Term) proof.Term {
					return tArr(tApps(G.allPreAcc, u("vc0"), xs), tApp(tC("T.AllTid0"), xs))
				})
				base := tLam("_", tTrue(), func(proof.Term) proof.Term { return tTrueIntro() })
				st := tLam("hd", accTy(), func(hd proof.Term) proof.Term {
					return tLam("rest", listTy(accTy()), func(rest proof.Term) proof.Term {
						return tLam("ih", tArr(tApps(G.allPreAcc, u("vc0"), rest), tApp(tC("T.AllTid0"), rest)), func(ih proof.Term) proof.Term {
							return tLam("ha", tAnd(tApps(G.preAccOK, u("vc0"), hd), tApps(G.allPreAcc, u("vc0"), rest)), func(ha proof.Term) proof.Term {
								hh := tAndL(tApps(G.preAccOK, u("vc0"), hd), tApps(G.allPreAcc, u("vc0"), rest), ha)
								hr := tAndR(tApps(G.preAccOK, u("vc0"), hd), tApps(G.allPreAcc, u("vc0"), rest), ha)
								hTid0 := tApps(tC("CoreGo.Access.rec", tL0),
									tLam("ax", accTy(), func(ax proof.Term) proof.Term {
										return tArr(tApps(G.preAccOK, u("vc0"), ax), tEq(natTy(), tApp(tC("CoreGo.Access.tid"), ax), L.nat0))
									}),
									tLams([]tBnd{{"t1", natTy()}, {"a1", natTy()}, {"k1", tC("CoreGo.AccessKind")}, {"tm1", natTy()}}, func(z func(string) proof.Term) proof.Term {
										azOr := tOr(tEq(natTy(), z("a1"), L.nat1), tOr(tEq(natTy(), z("a1"), L.nat2), tOr(tEq(natTy(), z("a1"), L.nat3), tEq(natTy(), z("a1"), L.nat4))))
										pre := tAnd(tEq(natTy(), z("t1"), L.nat0), L.natLe(z("tm1"), L.vcGet(u("vc0"), L.nat0)))
										return tLam("hp", tAnd(pre, azOr), func(hp proof.Term) proof.Term {
											return tAndL(tEq(natTy(), z("t1"), L.nat0), L.natLe(z("tm1"), L.vcGet(u("vc0"), L.nat0)), tAndL(pre, azOr, hp))
										})
									}), hd, hh)
								return tAndI(tEq(natTy(), tApp(tC("CoreGo.Access.tid"), hd), L.nat0), tApp(tC("T.AllTid0"), rest), hTid0, tApp(ih, hr))
							})
						})
					})
				})
				hAll := tApps(tC("List.rec", tL0), accTy(), mot, base, st, u("ps0"), hu[0])
				return tApps(tC("T.hasRace_allTid0_false"), u("ps0"), u("vcx"), u("addr"), u("k"), u("tm"), u("res"), hAll, hu[1])
			})
		}))

	// Build the straight-line trace by executing `f10` step-by-step in Go until `leaf = Stmt.go`!
	var states []preState
	type stepInfo struct {
		from int
		to   int
		fn   func(lh, vc, fs, ps, sysP, hAcc, hLH, hFS, hStep, goal proof.Term, mkTo func(lh2, vc2, fs2, ps2, hEq, hAcc2, hLH2, hFS2 proof.Term) proof.Term) proof.Term
	}
	var steps []stepInfo

	curStmt := f10
	curFacts := []symFact{}
	curInF7 := false
	curGH, curMS, curCS, curNA := gh0, ms0, cs0, L.nat0

	addState := func(st proof.Term, facts []symFact, inF7 bool, gh, ms, cs, na proof.Term, isGo bool) int {
		idx := len(states)
		pr := mkMPPred(idx, st, facts, inF7, gh, ms, cs, na)
		states = append(states, preState{name: fmt.Sprintf("RB.MP_%d", idx), stmt: st, facts: facts, inF7: inF7, gh: gh, ms: ms, cs: cs, na: na, isGo: isGo, pred: pr})
		return idx
	}

	prevIdx := addState(curStmt, curFacts, curInF7, curGH, curMS, curCS, curNA, false)

	for {
		fr, leaf := c.seqSpine(curStmt)
		lhd, la := tUnfold(leaf)
		if lhd.Name == "CoreGo.Stmt.go" {
			states[prevIdx].isGo = true
			break
		}
		var nextStmt proof.Term
		nextFacts := curFacts
		nextInF7 := curInF7
		nextGH, nextMS, nextCS, nextNA := curGH, curMS, curCS, curNA

		var sIdx = prevIdx
		sFacts := curFacts
		sGH, sMS, sCS, sNA := curGH, curMS, curCS, curNA
		sFr, sLeaf := fr, leaf

		switch lhd.Name {
		case "CoreGo.Stmt.skip":
			if len(sFr) == 0 || !sFr[len(sFr)-1].isSeq {
				panic("unexpected top-level skip in MainPre")
			}
			nextStmt = c.wrapFrames(sFr[:len(sFr)-1], sFr[len(sFr)-1].arg)
		case "CoreGo.Stmt.decl":
			id, _ := tDecodeNat(la[0])
			nextStmt = c.wrapFrames(sFr, c.skipS)
			nextFacts = make([]symFact, 0, len(sFacts))
			for _, f := range sFacts {
				if f.id != id {
					nextFacts = append(nextFacts, f)
				}
			}
		case "CoreGo.Stmt.call":
			fid, _ := tDecodeNat(la[1])
			if fid != 7 {
				panic(fmt.Sprintf("unexpected call in MainPre: fid=%d", fid))
			}
			nextStmt = c.wrapFrames(sFr, c.callRunS(c.rw(la[0]), f7))
			nextFacts = []symFact{{id: 27, kind: "exact", val: L.vi4}}
			nextInF7 = true
		case "CoreGo.Stmt.if":
			nextStmt = c.wrapFrames(sFr, c.rw(la[2]))
		case "CoreGo.Stmt.allocStruct":
			dstID, _ := tDecodeNat(la[0])
			nextStmt = c.wrapFrames(sFr, c.skipS)
			nextFacts = symFactSet(sFacts, symFact{id: dstID, kind: "exact", val: c.vPtr0})
			nextNA = c.nat(5)
		case "CoreGo.Stmt.initMutex":
			nextStmt = c.wrapFrames(sFr, c.skipS)
			nextGH = gh1
			nextMS = ms1
		case "CoreGo.Stmt.makeSlice":
			dstID, _ := tDecodeNat(la[0])
			nextStmt = c.wrapFrames(sFr, c.skipS)
			nextFacts = symFactSet(sFacts, symFact{id: dstID, kind: "exact", val: c.vPtr6})
			nextGH = gh5
			nextNA = c.nat(10)
		case "CoreGo.Stmt.assign":
			lhs, rhs := c.rw(la[0]), c.rw(la[1])
			lhd2, la2 := tUnfold(lhs)
			rhd2, _ := tUnfold(rhs)
			if lhd2.Name == "CoreGo.Expr.selector" {
				field, _ := tDecodeNat(la2[1])
				switch field {
				case 2:
					nextGH = gh2
				case 3:
					nextGH = gh3
				case 4:
					nextGH = gh4
				case 1:
					nextGH = gh6
				default:
					panic(fmt.Sprintf("unexpected write field %d in MainPre", field))
				}
				nextStmt = c.wrapFrames(sFr, c.skipS)
			} else if rhd2.Name == "CoreGo.Expr.makeChan" {
				dstID, _ := tDecodeNat(la2[0])
				nextStmt = c.wrapFrames(sFr, c.skipS)
				nextFacts = symFactSet(sFacts, symFact{id: dstID, kind: "exact", val: c.vCh10})
				nextCS = cs1
				nextNA = c.nat(11)
			} else {
				panic("unexpected assign rhs in MainPre: " + rhd2.Name)
			}
		case "CoreGo.Stmt.return":
			nextStmt = c.wrapFrames(sFr, c.retRunS(c.rw(la[0])))
		case "CoreGo.Stmt.returnRun":
			if len(sFr) == 0 {
				panic("unexpected top-level returnRun in MainPre")
			}
			inner := sFr[len(sFr)-1]
			if inner.isSeq {
				nextStmt = c.wrapFrames(sFr[:len(sFr)-1], leaf)
			} else {
				nextStmt = c.wrapFrames(sFr[:len(sFr)-1], c.skipS)
				nextFacts = []symFact{{id: 28, kind: "exact", val: c.vPtr0}}
				nextInF7 = false
			}
		default:
			panic("unexpected MainPre leaf: " + lhd.Name)
		}

		// Clean helper: given (lh, vc, fs, ps, c2, hStep, hAcc, hLH, hFS) prove
		// `mkRunExists c2 (fun s' l' g' => ∃ lh' vc' fs' ps', s' = nextStmt ∧ l' = mkLocF lh' vc' fs' ∧ g' = mkG nextGH nextMS nextCS [] ps' nextNA [] ∧ AllPreAccOK vc' ps' ∧ nextFacts lh' ∧ fsP_next fs')`!
		nStmt, nFacts, nInF7 := nextStmt, nextFacts, nextInF7
		nGH, nMS, nCS, nNA := nextGH, nextMS, nextCS, nextNA
		_ = sIdx; _ = sLeaf; _ = sGH; _ = sMS; _ = sCS; _ = sNA; _ = preNoRaceTid0

		nextIdx := addState(nStmt, nFacts, nInF7, nGH, nMS, nCS, nNA, false)
		steps = append(steps, stepInfo{from: sIdx, to: nextIdx})
		curStmt, curFacts, curInF7 = nStmt, nFacts, nInF7
		curGH, curMS, curCS, curNA = nGH, nMS, nCS, nNA
		prevIdx = nextIdx
	}

	// Build each MainPre step lemma cleanly as a DeclDef!
	// Wait: `mpStepLemmas[i]` has type:
	//   ∀ lh vc fs ps c2,
	//     AllPreAccOK vc ps → sFacts lh → sFsP fs →
	//     Step p 0 (running sStmt (mkLocF lh vc fs) (mkG sGH sMS sCS [] ps sNA [])) c2 →
	//     ∃ lh' vc' fs' ps', c2 = running nStmt (mkLocF lh' vc' fs') (mkG nGH nMS nCS [] ps' nNA []) ∧
	//       AllPreAccOK vc' ps' ∧ nFacts lh' ∧ nFsP fs'
	mpStepPost := func(st proof.Term, facts []symFact, inF7 bool, gh, ms, cs, na, c2 proof.Term) proof.Term {
		fsP := func(fx proof.Term) proof.Term {
			if !inF7 {
				return tEq(listTy(frTy()), fx, c.emptyFS)
			}
			return tEx(heapTy(), tLam("slh", heapTy(), func(slh proof.Term) proof.Term {
				return tEq(listTy(frTy()), fx, mkList(frTy(), tApps(tC("CoreGo.CallFrame.mk"), mkList(natTy(), c.nat(28)), slh, c.emptyDS, c.pNone)))
			}))
		}
		return tEx(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
			return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
					return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term {
						return tAnd(tEq(cfgTy(), c2, mkRunCfg(st, c.mkLocF(lx, vx, fx), mkG(gh, ms, cs, c.emptyAV, px, na, c.emptyObs))),
							tAnd(tApps(G.allPreAcc, vx, px), tAnd(c.symFactsOf(lx, facts), fsP(fx))))
					}))
				}))
			}))
		}))
	}
	packMPPost := func(st proof.Term, facts []symFact, inF7 bool, gh, ms, cs, na, c2, lx, vx, fx, px, hEq, hAcc, hLH, hFS proof.Term) proof.Term {
		fsP := func(fy proof.Term) proof.Term {
			if !inF7 {
				return tEq(listTy(frTy()), fy, c.emptyFS)
			}
			return tEx(heapTy(), tLam("slh", heapTy(), func(slh proof.Term) proof.Term {
				return tEq(listTy(frTy()), fy, mkList(frTy(), tApps(tC("CoreGo.CallFrame.mk"), mkList(natTy(), c.nat(28)), slh, c.emptyDS, c.pNone)))
			}))
		}
		mkB := func(l0, v0, f0, p0 proof.Term) proof.Term {
			return tAnd(tEq(cfgTy(), c2, mkRunCfg(st, c.mkLocF(l0, v0, f0), mkG(gh, ms, cs, c.emptyAV, p0, na, c.emptyObs))),
				tAnd(tApps(G.allPreAcc, v0, p0), tAnd(c.symFactsOf(l0, facts), fsP(f0))))
		}
		p0 := tEq(cfgTy(), c2, mkRunCfg(st, c.mkLocF(lx, vx, fx), mkG(gh, ms, cs, c.emptyAV, px, na, c.emptyObs)))
		p1 := tApps(G.allPreAcc, vx, px)
		p2 := c.symFactsOf(lx, facts)
		p3 := fsP(fx)
		hAnd := tAndI(p0, tAnd(p1, tAnd(p2, p3)), hEq, tAndI(p1, tAnd(p2, p3), hAcc, tAndI(p2, p3, hLH, hFS)))
		return tExI(heapTy(), tLam("l0", heapTy(), func(l0 proof.Term) proof.Term {
			return tEx(vcTy(), tLam("v0", vcTy(), func(v0 proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("f0", listTy(frTy()), func(f0 proof.Term) proof.Term {
					return tEx(listTy(accTy()), tLam("p0", listTy(accTy()), func(p0x proof.Term) proof.Term { return mkB(l0, v0, f0, p0x) }))
				}))
			}))
		}), lx,
			tExI(vcTy(), tLam("v0", vcTy(), func(v0 proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("f0", listTy(frTy()), func(f0 proof.Term) proof.Term {
					return tEx(listTy(accTy()), tLam("p0", listTy(accTy()), func(p0x proof.Term) proof.Term { return mkB(lx, v0, f0, p0x) }))
				}))
			}), vx,
				tExI(listTy(frTy()), tLam("f0", listTy(frTy()), func(f0 proof.Term) proof.Term {
					return tEx(listTy(accTy()), tLam("p0", listTy(accTy()), func(p0x proof.Term) proof.Term { return mkB(lx, vx, f0, p0x) }))
				}), fx,
					tExI(listTy(accTy()), tLam("p0", listTy(accTy()), func(p0x proof.Term) proof.Term { return mkB(lx, vx, fx, p0x) }), px, hAnd))))
	}
	_ = tExE


	stepLemmas := make([]proof.Term, len(steps))
	for i, sp := range steps {
		s, d := states[sp.from], states[sp.to]
		sFsP := func(fx proof.Term) proof.Term {
			if !s.inF7 {
				return tEq(listTy(frTy()), fx, c.emptyFS)
			}
			return tEx(heapTy(), tLam("slh", heapTy(), func(slh proof.Term) proof.Term {
				return tEq(listTy(frTy()), fx, mkList(frTy(), tApps(tC("CoreGo.CallFrame.mk"), mkList(natTy(), c.nat(28)), slh, c.emptyDS, c.pNone)))
			}))
		}
		sFr, sLeaf := c.seqSpine(s.stmt)
		lhd, la := tUnfold(sLeaf)
		stepLemmas[i] = e.def(fmt.Sprintf("RB.mp_step_%d", i),
			tPis([]tBnd{{"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"ps", listTy(accTy())}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				g := mkG(s.gh, s.ms, s.cs, c.emptyAV, v("ps"), s.na, c.emptyObs)
				return tArrs(
					tApps(G.allPreAcc, v("vc"), v("ps")),
					c.symFactsOf(v("lh"), s.facts),
					sFsP(v("fs")),
					mkStep(c.p, L.nat0, mkRunCfg(s.stmt, c.mkLocF(v("lh"), v("vc"), v("fs")), g), v("c2")),
					mpStepPost(d.stmt, d.facts, d.inF7, d.gh, d.ms, d.cs, d.na, v("c2")))
			}),
			tLams([]tBnd{{"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"ps", listTy(accTy())}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				lh, vc, fs, ps, c2 := v("lh"), v("vc"), v("fs"), v("ps"), v("c2")
				l := c.mkLocF(lh, vc, fs)
				g := mkG(s.gh, s.ms, s.cs, c.emptyAV, ps, s.na, c.emptyObs)
				return tLamPrems([]proof.Term{
					tApps(G.allPreAcc, vc, ps),
					c.symFactsOf(lh, s.facts),
					sFsP(fs),
					mkStep(c.p, L.nat0, mkRunCfg(s.stmt, l, g), c2),
				}, func(h []proof.Term) proof.Term {
					hAcc, hLH, hFS, hSt := h[0], h[1], h[2], h[3]
					goal := mpStepPost(d.stmt, d.facts, d.inF7, d.gh, d.ms, d.cs, d.na, c2)
					pack := func(lx, vx, fx, px, hEq, hAcc2, hLH2, hFS2 proof.Term) proof.Term {
						return packMPPost(d.stmt, d.facts, d.inF7, d.gh, d.ms, d.cs, d.na, c2, lx, vx, fx, px, hEq, hAcc2, hLH2, hFS2)
					}
					switch lhd.Name {
					case "CoreGo.Stmt.skip":
						he := c.stepSkipOne(sFr, L.nat0, l, g, c2, hSt)
						return pack(lh, vc, fs, ps, he, hAcc, hLH, hFS)
					case "CoreGo.Stmt.decl":
						id, _ := tDecodeNat(la[0])
						idT, ty := c.nat(id), c.rw(la[1])
						zv := tApp(tC("CoreGo.zeroVal"), ty)
						lh2 := c.wrH(lh, idT, zv)
						he := c.liftSimpleEq(sFr, L.nat0, sLeaf, l, g, c2, hSt, c.skipS, c.mkLocF(lh2, vc, fs), g,
							func(c1, h1 proof.Term) proof.Term {
								return tApps(I.invDeclNone, c.p, L.nat0, lh, vc, fs, s.gh, s.ms, s.cs, c.emptyAV, ps, s.na, c.emptyObs, idT, ty, c1, h1)
							})
						hLH2 := c.carryFacts(lh, idT, id, zv, s.facts, hLH, d.facts, proof.Term{})
						return pack(lh2, vc, fs, ps, he, hAcc, hLH2, hFS)
					case "CoreGo.Stmt.call":
						argEs := c.rw(la[2])
						calH := mkList(pairNV, kv(c.nat(27), L.vi4))
						vc2 := L.vcTick(vc, L.nat0)
						frE := tApps(tC("CoreGo.CallFrame.mk"), c.rw(la[0]), lh, c.emptyDS, c.pNone)
						fs2 := mkCons(frTy(), frE, fs)
						hEvL := tApps(c.evalListCons, lh, s.gh, func() proof.Term { xs, _ := tDecodeList(argEs); return xs[0] }(), mkNil(exprTy()), L.vi4, mkNil(valTy()),
							tRefl(optTy(valTy()), mkSome(valTy(), L.vi4)), tApps(c.evalListNil, lh, s.gh))
						he := c.liftSimpleEq(sFr, L.nat0, sLeaf, l, g, c2, hSt,
							c.callRunS(c.rw(la[0]), f7), c.mkLocF(calH, vc2, fs2), g,
							func(c1, h1 proof.Term) proof.Term {
								return tApps(I.invCall, c.p, L.nat0, lh, vc, fs, s.gh, s.ms, s.cs, c.emptyAV, ps, s.na, c.emptyObs,
									c.rw(la[0]), c.nat(7), argEs, c.fnDef[7], mkList(valTy(), L.vi4), calH, c1,
									c.mkNoGlobList(argEs), c.fnLkDef[7], hEvL, tRefl(heapTy(), calH), h1)
							})
						hFS2 := tEqSubst(listTy(frTy()), c.emptyFS, fs, func(fx proof.Term) proof.Term {
							return tEx(heapTy(), tLam("slh", heapTy(), func(slh proof.Term) proof.Term {
								return tEq(listTy(frTy()), mkCons(frTy(), frE, fx), mkList(frTy(), tApps(tC("CoreGo.CallFrame.mk"), c.rw(la[0]), slh, c.emptyDS, c.pNone)))
							}))
						}, tExI(heapTy(), tLam("slh", heapTy(), func(slh proof.Term) proof.Term {
							return tEq(listTy(frTy()), mkList(frTy(), frE), mkList(frTy(), tApps(tC("CoreGo.CallFrame.mk"), c.rw(la[0]), slh, c.emptyDS, c.pNone)))
						}), lh, tRefl(listTy(frTy()), mkList(frTy(), frE))), tEqSymm(listTy(frTy()), fs, c.emptyFS, hFS))
						hLH2 := tRefl(optTy(valTy()), mkSome(valTy(), L.vi4))
						return pack(calH, vc2, fs2, ps, he, tApps(G.preAccTick, vc, ps, hAcc), hLH2, hFS2)
					case "CoreGo.Stmt.if":
						cond, tBr, eBr := c.rw(la[0]), c.rw(la[1]), c.rw(la[2])
						_, ea := tUnfold(cond)
						h27 := c.symUnpack(lh, s.facts, hLH)[0]
						hEvCond := tApps(c.evalBinLeInt, lh, s.gh, ea[1], ea[2], L.bv4, L.bv0, h27, tRefl(optTy(valTy()), mkSome(valTy(), L.vi0)))
						hEvF := tEqTrans(optTy(valTy()), c.evE(lh, s.gh, cond), tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.le"), L.vi4, L.vi0),
							mkSome(valTy(), c.mkBoolV(false)), hEvCond, tRefl(optTy(valTy()), mkSome(valTy(), c.mkBoolV(false))))
						vc2 := L.vcTick(vc, L.nat0)
						he := c.liftSimpleEq(sFr, L.nat0, sLeaf, l, g, c2, hSt, eBr, c.mkLocF(lh, vc2, fs), g,
							func(c1, h1 proof.Term) proof.Term {
								return tApps(I.invIf, c.p, L.nat0, lh, vc, fs, s.gh, s.ms, s.cs, c.emptyAV, ps, s.na, c.emptyObs,
									cond, tBr, eBr, mkBool(false), c1, c.mkNoGlobExprFixed(cond), hEvF, h1)
							})
						return pack(lh, vc2, fs, ps, he, tApps(G.preAccTick, vc, ps, hAcc), hLH, hFS)
					case "CoreGo.Stmt.allocStruct":
						dstID, _ := tDecodeNat(la[0])
						dstT, stride := c.nat(dstID), c.rw(la[1])
						lh2, vc2 := c.wrH(lh, dstT, c.vPtr0), L.vcTick(vc, L.nat0)
						g2 := mkG(s.gh, s.ms, s.cs, c.emptyAV, ps, d.na, c.emptyObs)
						he := c.liftSimpleEq(sFr, L.nat0, sLeaf, l, g, c2, hSt, c.skipS, c.mkLocF(lh2, vc2, fs), g2,
							func(c1, h1 proof.Term) proof.Term {
								return tApps(I.invAllocStruct, c.p, L.nat0, lh, vc, fs, s.gh, s.ms, s.cs, c.emptyAV, ps, s.na, c.emptyObs, dstT, stride, c1, h1)
							})
						hNew := tApps(c.hlHWEq, lh, dstT, c.vPtr0)
						return pack(lh2, vc2, fs, ps, he, tApps(G.preAccTick, vc, ps, hAcc), c.carryFacts(lh, dstT, dstID, c.vPtr0, s.facts, hLH, d.facts, hNew), hFS)
					case "CoreGo.Stmt.initMutex":
						base, field := c.rw(la[0]), c.rw(la[1])
						_, i13 := symFactFind(s.facts, 13)
						h13 := c.symUnpack(lh, s.facts, hLH)[i13]
						vc2 := L.vcTick(vc, L.nat0)
						g2 := mkG(d.gh, d.ms, s.cs, c.emptyAV, ps, s.na, c.emptyObs)
						he := c.liftSimpleEq(sFr, L.nat0, sLeaf, l, g, c2, hSt, c.skipS, c.mkLocF(lh, vc2, fs), g2,
							func(c1, h1 proof.Term) proof.Term {
								return tApps(I.invInitMutex, c.p, L.nat0, lh, vc, fs, s.gh, s.ms, s.cs, c.emptyAV, ps, s.na, c.emptyObs,
									base, field, L.nat0, c1, c.mkNoGlobExprFixed(base), h13, h1)
							})
						return pack(lh, vc2, fs, ps, he, tApps(G.preAccTick, vc, ps, hAcc), hLH, hFS)
					case "CoreGo.Stmt.makeSlice":
						dstID, _ := tDecodeNat(la[0])
						dstT, lenE := c.nat(dstID), c.rw(la[1])
						_, i27 := symFactFind(s.facts, 27)
						h27 := c.symUnpack(lh, s.facts, hLH)[i27]
						lh2, vc2 := c.wrH(lh, dstT, c.vPtr6), L.vcTick(vc, L.nat0)
						g2 := mkG(d.gh, s.ms, s.cs, c.emptyAV, ps, d.na, c.emptyObs)
						he := c.liftSimpleEq(sFr, L.nat0, sLeaf, l, g, c2, hSt, c.skipS, c.mkLocF(lh2, vc2, fs), g2,
							func(c1, h1 proof.Term) proof.Term {
								return tApps(I.invMakeSlice, c.p, L.nat0, lh, vc, fs, s.gh, s.ms, s.cs, c.emptyAV, ps, s.na, c.emptyObs,
									dstT, lenE, c1, c.mkNoGlobExprFixed(lenE), h27, h1)
							})
						hNew := tApps(c.hlHWEq, lh, dstT, c.vPtr6)
						return pack(lh2, vc2, fs, ps, he, tApps(G.preAccTick, vc, ps, hAcc), c.carryFacts(lh, dstT, dstID, c.vPtr6, s.facts, hLH, d.facts, hNew), hFS)
					case "CoreGo.Stmt.assign":
						lhs, rhs := c.rw(la[0]), c.rw(la[1])
						lhd2, la2 := tUnfold(lhs)
						_, ra2 := tUnfold(rhs)
						if lhd2.Name == "CoreGo.Expr.selector" {
							base := c.rw(la2[0])
							field, _ := tDecodeNat(la2[1])
							fieldT := c.nat(field)
							_, i13 := symFactFind(s.facts, 13)
							h13 := c.symUnpack(lh, s.facts, hLH)[i13]
							var rhsVal, hEvR proof.Term
							if field == 1 {
								rhsVal = c.vPtr6
								_, i14 := symFactFind(s.facts, 14)
								hEvR = c.symUnpack(lh, s.facts, hLH)[i14]
							} else {
								rhsVal = L.vi0
								hEvR = tRefl(optTy(valTy()), mkSome(valTy(), rhsVal))
							}
							hNoRace := tLams([]tBnd{{"vcx", vcTy()}, {"tm", natTy()}, {"res", boolTy()}}, func(w func(string) proof.Term) proof.Term {
								return tLamPrems([]proof.Term{
									L.vcLess(vc, w("vcx")),
									tApps(tC("CoreGo.HasRaceEq"), ps, w("vcx"), mkAcc(L.nat0, fieldT, c.akW, w("tm")), w("res")),
								}, func(hw []proof.Term) proof.Term {
									return tApps(preNoRaceTid0, vc, ps, w("vcx"), fieldT, c.akW, w("tm"), w("res"), hAcc, hw[1])
								})
							})
							vc2 := L.vcTick(vc, L.nat0)
							newAcc := mkAcc(L.nat0, fieldT, c.akW, L.vcGet(vc2, L.nat0))
							ps2 := mkCons(accTy(), newAcc, ps)
							g2 := mkG(d.gh, s.ms, s.cs, c.emptyAV, ps2, s.na, c.emptyObs)
							he := c.liftSimpleEq(sFr, L.nat0, sLeaf, l, g, c2, hSt, c.skipS, c.mkLocF(lh, vc2, fs), g2,
								func(c1, h1 proof.Term) proof.Term {
									return tApps(I.invWriteField, c.p, L.nat0, lh, vc, fs, s.gh, s.ms, s.cs, c.emptyAV, ps, s.na, c.emptyObs,
										base, fieldT, rhs, L.nat0, rhsVal, c1, c.mkNoGlobExprFixed(base), c.mkNoGlobExprFixed(rhs), h13, hEvR, hNoRace, h1)
								})
							hPre := tAndI(tAnd(tEq(natTy(), L.nat0, L.nat0), L.natLe(L.vcGet(vc2, L.nat0), L.vcGet(vc2, L.nat0))),
								tOr(tEq(natTy(), fieldT, L.nat1), tOr(tEq(natTy(), fieldT, L.nat2), tOr(tEq(natTy(), fieldT, L.nat3), tEq(natTy(), fieldT, L.nat4)))),
								tAndI(tEq(natTy(), L.nat0, L.nat0), L.natLe(L.vcGet(vc2, L.nat0), L.vcGet(vc2, L.nat0)), tRefl(natTy(), L.nat0), L.natLeRefl(L.vcGet(vc2, L.nat0))),
								c.isPreAddrProof(field))
							hAcc2 := tAndI(tApps(G.preAccOK, vc2, newAcc), tApps(G.allPreAcc, vc2, ps), hPre, tApps(G.preAccTick, vc, ps, hAcc))
							return pack(lh, vc2, fs, ps2, he, hAcc2, hLH, hFS)
						}
						// makeChan bool 2
						dstID, _ := tDecodeNat(la2[0])
						dstT, ty, elemTy, capT := c.nat(dstID), c.rw(la2[1]), c.rw(ra2[0]), c.rw(ra2[1])
						lh2, vc2 := c.wrH(lh, dstT, c.vCh10), L.vcTick(vc, L.nat0)
						g2 := mkG(s.gh, s.ms, d.cs, c.emptyAV, ps, d.na, c.emptyObs)
						he := c.liftSimpleEq(sFr, L.nat0, sLeaf, l, g, c2, hSt, c.skipS, c.mkLocF(lh2, vc2, fs), g2,
							func(c1, h1 proof.Term) proof.Term {
								return tApps(I.invMakeChan, c.p, L.nat0, lh, vc, fs, s.gh, s.ms, s.cs, c.emptyAV, ps, s.na, c.emptyObs,
									dstT, ty, elemTy, capT, c1, h1)
							})
						hNew := tApps(c.hlHWEq, lh, dstT, c.vCh10)
						return pack(lh2, vc2, fs, ps, he, tApps(G.preAccTick, vc, ps, hAcc), c.carryFacts(lh, dstT, dstID, c.vCh10, s.facts, hLH, d.facts, hNew), hFS)
					case "CoreGo.Stmt.return":
						es := c.rw(la[0])
						he := c.liftSimpleEq(sFr, L.nat0, sLeaf, l, g, c2, hSt, c.retRunS(es), l, g,
							func(c1, h1 proof.Term) proof.Term {
								return tApps(I.invReturn, c.p, L.nat0, es, l, g, c1, h1)
							})
						return pack(lh, vc, fs, ps, he, hAcc, hLH, hFS)
					case "CoreGo.Stmt.returnRun":
						res := c.rw(la[0])
						inner := sFr[len(sFr)-1]
						if inner.isSeq {
							hNoUB := c.invReturnRunNoUB(L.nat0, res, lh, vc, fs, s.gh, s.ms, s.cs, c.emptyAV, ps, s.na, c.emptyObs, c.mkNoGlobList(res))
							he := c.stepRetAbortOneGuarded(sFr, L.nat0, res, l, g, c2, hSt, hNoUB)
							return pack(lh, vc, fs, ps, he, hAcc, hLH, hFS)
						}
						// callRun [28] (returnRun [13]) exiting f7!
						dsts := inner.arg
						outer := sFr[:len(sFr)-1]
						_, i13 := symFactFind(s.facts, 13)
						h13 := c.symUnpack(lh, s.facts, hLH)[i13]
						hEvL := tApps(c.evalListCons, lh, s.gh, func() proof.Term { xs, _ := tDecodeList(res); return xs[0] }(), mkNil(exprTy()), c.vPtr0, mkNil(valTy()), h13, tApps(c.evalListNil, lh, s.gh))
						hNeNil := tLam("he", tEq(listTy(exprTy()), res, mkNil(exprTy())), func(he proof.Term) proof.Term {
							isNil := tLam("xs", listTy(exprTy()), func(xs proof.Term) proof.Term {
								return tApps(tC("List.rec", tL1), exprTy(), tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
									tTrue(), tLam("_", exprTy(), func(proof.Term) proof.Term { return tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tFalse() }) }) }), xs)
							})
							return tEqSubst(listTy(exprTy()), mkNil(exprTy()), res, func(xs proof.Term) proof.Term { return tApp(isNil, xs) }, tTrueIntro(), tEqSymm(listTy(exprTy()), res, mkNil(exprTy()), he))
						})
						return tExE(heapTy(), tLam("slh", heapTy(), func(slh proof.Term) proof.Term {
							return tEq(listTy(frTy()), fs, mkList(frTy(), tApps(tC("CoreGo.CallFrame.mk"), dsts, slh, c.emptyDS, c.pNone)))
						}), goal, hFS, tLam("slh", heapTy(), func(slh proof.Term) proof.Term {
							return tLam("hfs", tEq(listTy(frTy()), fs, mkList(frTy(), tApps(tC("CoreGo.CallFrame.mk"), dsts, slh, c.emptyDS, c.pNone))), func(hfs proof.Term) proof.Term {
								lh2 := c.wrH(slh, c.nat(28), c.vPtr0)
								vc2 := L.vcTick(vc, L.nat0)
								he := c.liftSimpleEq(outer, L.nat0, c.callRunS(dsts, sLeaf), l, g, c2, hSt, c.skipS, c.mkLocF(lh2, vc2, c.emptyFS), g,
									func(c1, h1 proof.Term) proof.Term {
										return tApps(I.invCallRunRet, c.p, L.nat0, lh, vc, fs, s.gh, s.ms, s.cs, c.emptyAV, ps, s.na, c.emptyObs,
											dsts, res, slh, c.emptyFS, mkList(valTy(), c.vPtr0), c1, hfs, hNeNil, c.mkNoGlobList(res), hEvL, h1)
									})
								return pack(lh2, vc2, c.emptyFS, ps, he, tApps(G.preAccTick, vc, ps, hAcc), tApps(c.hlHWEq, slh, c.nat(28), c.vPtr0), tRefl(listTy(frTy()), c.emptyFS))
							})
						}))
					}
					panic("unreachable MainPre step: " + lhd.Name)
				})
			}))
	}

	prePreds := make([]proof.Term, len(states))
	for i, st := range states {
		prePreds[i] = st.pred
	}
	prePred = e.def("RB.MainPre", tArr(sysCfgTy(), tProp),
		tLam("sys", sysCfgTy(), func(sys proof.Term) proof.Term {
			ps := make([]proof.Term, len(prePreds))
			for i, pr := range prePreds {
				ps[i] = tApp(pr, sys)
			}
			return c.orChain(ps)
		}))

	// InitSysConfig p entryID satisfies RB.MP_0 -> RB.MainPre!
	initCfg := tApps(tC("CoreGo.InitSysConfig"), c.p, c.nat(entryID))
	hInit0 := packMP(initCfg, f10, nil, false, gh0, ms0, cs0, L.nat0, c.emptyH, L.emptyVC, c.emptyFS, c.emptyPS,
		tRefl(sysCfgTy(), initCfg), tTrueIntro(), tTrueIntro(), tRefl(listTy(frTy()), c.emptyFS))
	initPs := make([]proof.Term, len(prePreds))
	for i, pr := range prePreds {
		initPs[i] = tApp(pr, initCfg)
	}
	initPf = c.orIntro(initPs, 0, hInit0)

	// Factor a single RB.MP_nongo_pres DeclDef covering all non-go MainPre states
	// so RB.Inv_pres doesn't inline 25 copies of the 9-branch SysStep.rec!
	mpNongoPres := e.def("RB.MP_nongo_pres",
		tPis([]tBnd{
			{"sSt", stmtTy()}, {"sLhP", tArr(heapTy(), tProp)}, {"sFsP", tArr(listTy(frTy()), tProp)},
			{"sGh", heapTy()}, {"sMs", muMapTy()}, {"sCs", chMapTy()}, {"sNa", natTy()},
			{"dSt", stmtTy()}, {"dLhP", tArr(heapTy(), tProp)}, {"dFsP", tArr(listTy(frTy()), tProp)},
			{"dGh", heapTy()}, {"dMs", muMapTy()}, {"dCs", chMapTy()}, {"dNa", natTy()},
			{"sys", sysCfgTy()}, {"sysP", sysCfgTy()},
		}, func(u func(string) proof.Term) proof.Term {
			sPred := tEx(heapTy(), tLam("lh", heapTy(), func(lh proof.Term) proof.Term {
				return tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
					return tEx(listTy(frTy()), tLam("fs", listTy(frTy()), func(fs proof.Term) proof.Term {
						return tEx(listTy(accTy()), tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
							th := mkTh(L.nat0, u("sSt"), c.mkLocF(lh, vc, fs))
							g := mkG(u("sGh"), u("sMs"), u("sCs"), c.emptyAV, ps, u("sNa"), c.emptyObs)
							return tAnd(tEq(sysCfgTy(), u("sys"), mkSysRun(mkList(thTy(), th), g)),
								tAnd(tApps(G.allPreAcc, vc, ps),
									tAnd(tApp(u("sLhP"), lh), tApp(u("sFsP"), fs))))
						}))
					}))
				}))
			}))
			dPost := func(c2 proof.Term) proof.Term {
				return tEx(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
					return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
						return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
							return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term {
								g := mkG(u("dGh"), u("dMs"), u("dCs"), c.emptyAV, px, u("dNa"), c.emptyObs)
								return tAnd(tEq(cfgTy(), c2, mkRunCfg(u("dSt"), c.mkLocF(lx, vx, fx), g)),
									tAnd(tApps(G.allPreAcc, vx, px),
										tAnd(tApp(u("dLhP"), lx), tApp(u("dFsP"), fx))))
							}))
						}))
					}))
				}))
			}
			dPred := tEx(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
				return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
					return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
						return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term {
							th := mkTh(L.nat0, u("dSt"), c.mkLocF(lx, vx, fx))
							g := mkG(u("dGh"), u("dMs"), u("dCs"), c.emptyAV, px, u("dNa"), c.emptyObs)
							return tAnd(tEq(sysCfgTy(), u("sysP"), mkSysRun(mkList(thTy(), th), g)),
								tAnd(tApps(G.allPreAcc, vx, px),
									tAnd(tApp(u("dLhP"), lx), tApp(u("dFsP"), fx))))
						}))
					}))
				}))
			}))
			hNoGoTy := tPis([]tBnd{{"fid", natTy()}, {"es", listTy(exprTy())}, {"sp", stmtTy()}}, func(z func(string) proof.Term) proof.Term {
				return tNot(tApps(tC("CoreGo.GoMatch"), u("sSt"), z("fid"), z("es"), z("sp")))
			})
			hStepTy := tPis([]tBnd{{"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"ps", listTy(accTy())}, {"c2", cfgTy()}}, func(z func(string) proof.Term) proof.Term {
				return tArrs(tApps(G.allPreAcc, z("vc"), z("ps")), tApp(u("sLhP"), z("lh")), tApp(u("sFsP"), z("fs")),
					mkStep(c.p, L.nat0, mkRunCfg(u("sSt"), c.mkLocF(z("lh"), z("vc"), z("fs")), mkG(u("sGh"), u("sMs"), u("sCs"), c.emptyAV, z("ps"), u("sNa"), c.emptyObs)), z("c2")),
					dPost(z("c2")))
			})
			return tArrs(hNoGoTy, tNot(tEq(stmtTy(), u("sSt"), c.skipS)), hStepTy, sPred, tApps(tC("CoreGo.SysStep"), c.p, u("sys"), u("sysP")), dPred)
		}),
		tLams([]tBnd{
			{"sSt", stmtTy()}, {"sLhP", tArr(heapTy(), tProp)}, {"sFsP", tArr(listTy(frTy()), tProp)},
			{"sGh", heapTy()}, {"sMs", muMapTy()}, {"sCs", chMapTy()}, {"sNa", natTy()},
			{"dSt", stmtTy()}, {"dLhP", tArr(heapTy(), tProp)}, {"dFsP", tArr(listTy(frTy()), tProp)},
			{"dGh", heapTy()}, {"dMs", muMapTy()}, {"dCs", chMapTy()}, {"dNa", natTy()},
			{"sys", sysCfgTy()}, {"sysP", sysCfgTy()},
		}, func(u func(string) proof.Term) proof.Term {
			sSt, sLhP, sFsP, sGh, sMs, sCs, sNa := u("sSt"), u("sLhP"), u("sFsP"), u("sGh"), u("sMs"), u("sCs"), u("sNa")
			dSt, dLhP, dFsP, dGh, dMs, dCs, dNa := u("dSt"), u("dLhP"), u("dFsP"), u("dGh"), u("dMs"), u("dCs"), u("dNa")
			sys, sysP := u("sys"), u("sysP")
			sPred := tEx(heapTy(), tLam("lh", heapTy(), func(lh proof.Term) proof.Term {
				return tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
					return tEx(listTy(frTy()), tLam("fs", listTy(frTy()), func(fs proof.Term) proof.Term {
						return tEx(listTy(accTy()), tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
							th := mkTh(L.nat0, sSt, c.mkLocF(lh, vc, fs))
							g := mkG(sGh, sMs, sCs, c.emptyAV, ps, sNa, c.emptyObs)
							return tAnd(tEq(sysCfgTy(), sys, mkSysRun(mkList(thTy(), th), g)),
								tAnd(tApps(G.allPreAcc, vc, ps), tAnd(tApp(sLhP, lh), tApp(sFsP, fs))))
						}))
					}))
				}))
			}))
			dPost := func(c2 proof.Term) proof.Term {
				return tEx(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
					return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
						return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
							return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term {
								g := mkG(dGh, dMs, dCs, c.emptyAV, px, dNa, c.emptyObs)
								return tAnd(tEq(cfgTy(), c2, mkRunCfg(dSt, c.mkLocF(lx, vx, fx), g)),
									tAnd(tApps(G.allPreAcc, vx, px), tAnd(tApp(dLhP, lx), tApp(dFsP, fx))))
							}))
						}))
					}))
				}))
			}
			goal := tEx(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
				return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
					return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
						return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term {
							th := mkTh(L.nat0, dSt, c.mkLocF(lx, vx, fx))
							g := mkG(dGh, dMs, dCs, c.emptyAV, px, dNa, c.emptyObs)
							return tAnd(tEq(sysCfgTy(), sysP, mkSysRun(mkList(thTy(), th), g)),
								tAnd(tApps(G.allPreAcc, vx, px), tAnd(tApp(dLhP, lx), tApp(dFsP, fx))))
						}))
					}))
				}))
			}))
			unpackS := func(h proof.Term, body func(lh, vc, fs, ps, hEq, hAcc, hLH, hFS proof.Term) proof.Term) proof.Term {
				mkB := func(lx, vx, fx, px proof.Term) proof.Term {
					th := mkTh(L.nat0, sSt, c.mkLocF(lx, vx, fx))
					g := mkG(sGh, sMs, sCs, c.emptyAV, px, sNa, c.emptyObs)
					return tAnd(tEq(sysCfgTy(), sys, mkSysRun(mkList(thTy(), th), g)),
						tAnd(tApps(G.allPreAcc, vx, px), tAnd(tApp(sLhP, lx), tApp(sFsP, fx))))
				}
				return tExE(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
					return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
						return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
							return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) }))
						}))
					}))
				}), goal, h, tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
					return tLam("e1", tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
						return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
							return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) }))
						}))
					})), func(e1 proof.Term) proof.Term {
						return tExE(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
							return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
								return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) }))
							}))
						}), goal, e1, tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
							return tLam("e2", tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
								return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) }))
							})), func(e2 proof.Term) proof.Term {
								return tExE(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
									return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) }))
								}), goal, e2, tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
									return tLam("e3", tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) })), func(e3 proof.Term) proof.Term {
										return tExE(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) }), goal, e3,
											tLam("px", listTy(accTy()), func(px proof.Term) proof.Term {
												return tLam("hc", mkB(lx, vx, fx, px), func(hc proof.Term) proof.Term {
													th := mkTh(L.nat0, sSt, c.mkLocF(lx, vx, fx))
													g := mkG(sGh, sMs, sCs, c.emptyAV, px, sNa, c.emptyObs)
													p0 := tEq(sysCfgTy(), sys, mkSysRun(mkList(thTy(), th), g))
													p1 := tApps(G.allPreAcc, vx, px)
													p2 := tApp(sLhP, lx)
													p3 := tApp(sFsP, fx)
													r1 := tAndR(p0, tAnd(p1, tAnd(p2, p3)), hc)
													r2 := tAndR(p1, tAnd(p2, p3), r1)
													return body(lx, vx, fx, px, tAndL(p0, tAnd(p1, tAnd(p2, p3)), hc), tAndL(p1, tAnd(p2, p3), r1), tAndL(p2, p3, r2), tAndR(p2, p3, r2))
												})
											}))
									})
								}))
							})
						}))
					})
				}))
			}
			unpackD := func(c2, h proof.Term, body func(lx, vx, fx, px, hEq, hAcc, hLH, hFS proof.Term) proof.Term) proof.Term {
				mkB := func(lx, vx, fx, px proof.Term) proof.Term {
					g := mkG(dGh, dMs, dCs, c.emptyAV, px, dNa, c.emptyObs)
					return tAnd(tEq(cfgTy(), c2, mkRunCfg(dSt, c.mkLocF(lx, vx, fx), g)),
						tAnd(tApps(G.allPreAcc, vx, px), tAnd(tApp(dLhP, lx), tApp(dFsP, fx))))
				}
				return tExE(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
					return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
						return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
							return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) }))
						}))
					}))
				}), goal, h, tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
					return tLam("e1", tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
						return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
							return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) }))
						}))
					})), func(e1 proof.Term) proof.Term {
						return tExE(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
							return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
								return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) }))
							}))
						}), goal, e1, tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
							return tLam("e2", tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
								return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) }))
							})), func(e2 proof.Term) proof.Term {
								return tExE(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
									return tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) }))
								}), goal, e2, tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
									return tLam("e3", tEx(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) })), func(e3 proof.Term) proof.Term {
										return tExE(listTy(accTy()), tLam("px", listTy(accTy()), func(px proof.Term) proof.Term { return mkB(lx, vx, fx, px) }), goal, e3,
											tLam("px", listTy(accTy()), func(px proof.Term) proof.Term {
												return tLam("hc", mkB(lx, vx, fx, px), func(hc proof.Term) proof.Term {
													g := mkG(dGh, dMs, dCs, c.emptyAV, px, dNa, c.emptyObs)
													p0 := tEq(cfgTy(), c2, mkRunCfg(dSt, c.mkLocF(lx, vx, fx), g))
													p1 := tApps(G.allPreAcc, vx, px)
													p2 := tApp(dLhP, lx)
													p3 := tApp(dFsP, fx)
													r1 := tAndR(p0, tAnd(p1, tAnd(p2, p3)), hc)
													r2 := tAndR(p1, tAnd(p2, p3), r1)
													return body(lx, vx, fx, px, tAndL(p0, tAnd(p1, tAnd(p2, p3)), hc), tAndL(p1, tAnd(p2, p3), r1), tAndL(p2, p3, r2), tAndR(p2, p3, r2))
												})
											}))
									})
								}))
							})
						}))
					})
				}))
			}
			packD := func(lx, vx, fx, px, hEq, hAcc, hLH, hFS proof.Term) proof.Term {
				mkB := func(l0, v0, f0, p0 proof.Term) proof.Term {
					th := mkTh(L.nat0, dSt, c.mkLocF(l0, v0, f0))
					g := mkG(dGh, dMs, dCs, c.emptyAV, p0, dNa, c.emptyObs)
					return tAnd(tEq(sysCfgTy(), sysP, mkSysRun(mkList(thTy(), th), g)),
						tAnd(tApps(G.allPreAcc, v0, p0), tAnd(tApp(dLhP, l0), tApp(dFsP, f0))))
				}
				th := mkTh(L.nat0, dSt, c.mkLocF(lx, vx, fx))
				g := mkG(dGh, dMs, dCs, c.emptyAV, px, dNa, c.emptyObs)
				p0 := tEq(sysCfgTy(), sysP, mkSysRun(mkList(thTy(), th), g))
				p1 := tApps(G.allPreAcc, vx, px)
				p2 := tApp(dLhP, lx)
				p3 := tApp(dFsP, fx)
				hAnd := tAndI(p0, tAnd(p1, tAnd(p2, p3)), hEq, tAndI(p1, tAnd(p2, p3), hAcc, tAndI(p2, p3, hLH, hFS)))
				return tExI(heapTy(), tLam("l0", heapTy(), func(l0 proof.Term) proof.Term {
					return tEx(vcTy(), tLam("v0", vcTy(), func(v0 proof.Term) proof.Term {
						return tEx(listTy(frTy()), tLam("f0", listTy(frTy()), func(f0 proof.Term) proof.Term {
							return tEx(listTy(accTy()), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return mkB(l0, v0, f0, p0) }))
						}))
					}))
				}), lx,
					tExI(vcTy(), tLam("v0", vcTy(), func(v0 proof.Term) proof.Term {
						return tEx(listTy(frTy()), tLam("f0", listTy(frTy()), func(f0 proof.Term) proof.Term {
							return tEx(listTy(accTy()), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return mkB(lx, v0, f0, p0) }))
						}))
					}), vx,
						tExI(listTy(frTy()), tLam("f0", listTy(frTy()), func(f0 proof.Term) proof.Term {
							return tEx(listTy(accTy()), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return mkB(lx, vx, f0, p0) }))
						}), fx,
							tExI(listTy(accTy()), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return mkB(lx, vx, fx, p0) }), px, hAnd))))
			}
			hNoGoTy := tPis([]tBnd{{"fid", natTy()}, {"es", listTy(exprTy())}, {"sp", stmtTy()}}, func(z func(string) proof.Term) proof.Term {
				return tNot(tApps(tC("CoreGo.GoMatch"), sSt, z("fid"), z("es"), z("sp")))
			})
			hStepTy := tPis([]tBnd{{"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"ps", listTy(accTy())}, {"c2", cfgTy()}}, func(z func(string) proof.Term) proof.Term {
				return tArrs(tApps(G.allPreAcc, z("vc"), z("ps")), tApp(sLhP, z("lh")), tApp(sFsP, z("fs")),
					mkStep(c.p, L.nat0, mkRunCfg(sSt, c.mkLocF(z("lh"), z("vc"), z("fs")), mkG(sGh, sMs, sCs, c.emptyAV, z("ps"), sNa, c.emptyObs)), z("c2")),
					dPost(z("c2")))
			})
			return tLamPrems([]proof.Term{hNoGoTy, tNot(tEq(stmtTy(), sSt, c.skipS)), hStepTy, sPred, tApps(tC("CoreGo.SysStep"), c.p, sys, sysP)}, func(hp []proof.Term) proof.Term {
				hNoGo, hNeSkip, hStep, hPre, hSys := hp[0], hp[1], hp[2], hp[3], hp[4]
				return unpackS(hPre, func(lh, vc, fs, psL, hEqSys, hAcc, hLH, hFS proof.Term) proof.Term {
					th0 := mkTh(L.nat0, sSt, c.mkLocF(lh, vc, fs))
					g0 := mkG(sGh, sMs, sCs, c.emptyAV, psL, sNa, c.emptyObs)
					hSys0 := tEqSubst(sysCfgTy(), sys, mkSysRun(mkList(thTy(), th0), g0),
						func(sx proof.Term) proof.Term { return tApps(tC("CoreGo.SysStep"), c.p, sx, sysP) }, hSys, hEqSys)
					mot := tLams([]tBnd{{"pp", progTy()}, {"c1", sysCfgTy()}, {"c2", sysCfgTy()}}, func(w func(string) proof.Term) proof.Term {
						return tLam("_", tApps(tC("CoreGo.SysStep"), w("pp"), w("c1"), w("c2")), func(proof.Term) proof.Term {
							return tArr(tEq(progTy(), w("pp"), c.p),
								tArr(tEq(sysCfgTy(), w("c1"), mkSysRun(mkList(thTy(), th0), g0)),
									tArr(tEq(sysCfgTy(), w("c2"), sysP), goal)))
						})
					})
					rwStep := func(v func(string) proof.Term, hP, hT, hG, hStepPrem, tgt proof.Term) proof.Term {
						return tEqSubst(natTy(), v("tid"), L.nat0, func(tx proof.Term) proof.Term { return mkStep(c.p, tx, mkRunCfg(sSt, c.mkLocF(lh, vc, fs), g0), tgt) },
							tEqSubst(gTy(), v("g"), g0, func(gx proof.Term) proof.Term { return mkStep(c.p, v("tid"), mkRunCfg(sSt, c.mkLocF(lh, vc, fs), gx), tgt) },
								tEqSubst(locTy(), v("l"), c.mkLocF(lh, vc, fs), func(lx proof.Term) proof.Term { return mkStep(c.p, v("tid"), mkRunCfg(sSt, lx, v("g")), tgt) },
									tEqSubst(stmtTy(), v("s"), sSt, func(sx proof.Term) proof.Term { return mkStep(c.p, v("tid"), mkRunCfg(sx, v("l"), v("g")), tgt) },
										tEqSubst(progTy(), v("p"), c.p, func(px proof.Term) proof.Term { return mkStep(px, v("tid"), mkRunCfg(v("s"), v("l"), v("g")), tgt) },
											hStepPrem, hP),
										c.thStmtEq(mkTh(v("tid"), v("s"), v("l")), th0, hT)),
									c.thLocEq(mkTh(v("tid"), v("s"), v("l")), th0, hT)),
								hG),
							c.thTidEq(mkTh(v("tid"), v("s"), v("l")), th0, hT))
					}
					handlers := map[int]func(v func(string) proof.Term, prems []proof.Term) proof.Term{
						0: func(v func(string) proof.Term, prems []proof.Term) proof.Term {
							thC := mkTh(v("tid"), v("s"), v("l"))
							ths1 := c.lApp(v("before"), mkCons(thTy(), thC, v("after")))
							tgt := mkRunCfg(v("sp"), v("lp"), v("gp"))
							return tLamPrems([]proof.Term{
								tEq(progTy(), v("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, v("g")), mkSysRun(mkList(thTy(), th0), g0)),
								tEq(sysCfgTy(), mkSysRun(c.lApp(v("before"), mkCons(thTy(), mkTh(v("tid"), v("sp"), v("lp")), v("after"))), v("gp")), sysP),
							}, func(hs []proof.Term) proof.Term {
								sp := tApps(c.splitSingleton, v("before"), thC, v("after"), th0, c.sysRunThsEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1]))
								hB := tAndL(tEq(c.thsTy, v("before"), mkNil(thTy())), tAnd(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy()))), sp)
								hT := tAndL(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy())), tAndR(tEq(c.thsTy, v("before"), mkNil(thTy())), tAnd(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy()))), sp))
								hA := tAndR(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy())), tAndR(tEq(c.thsTy, v("before"), mkNil(thTy())), tAnd(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy()))), sp))
								hG := c.sysRunGEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1])
								hTid := c.thTidEq(thC, th0, hT)
								hStep0 := rwStep(v, hs[0], hT, hG, prems[0], tgt)
								hPost := tApps(hStep, lh, vc, fs, psL, tgt, hAcc, hLH, hFS, hStep0)
								return unpackD(tgt, hPost, func(lx, vx, fx, px, hEqC, hAcc2, hLH2, hFS2 proof.Term) proof.Term {
									hSysEq := tEqTrans(sysCfgTy(), sysP,
										mkSysRun(c.lApp(v("before"), mkCons(thTy(), mkTh(v("tid"), v("sp"), v("lp")), v("after"))), v("gp")),
										mkSysRun(mkList(thTy(), mkTh(L.nat0, dSt, c.mkLocF(lx, vx, fx))), mkG(dGh, dMs, dCs, c.emptyAV, px, dNa, c.emptyObs)),
										tEqSymm(sysCfgTy(), mkSysRun(c.lApp(v("before"), mkCons(thTy(), mkTh(v("tid"), v("sp"), v("lp")), v("after"))), v("gp")), sysP, hs[2]),
										tEqTrans(sysCfgTy(),
											mkSysRun(c.lApp(v("before"), mkCons(thTy(), mkTh(v("tid"), v("sp"), v("lp")), v("after"))), v("gp")),
											mkSysRun(mkList(thTy(), mkTh(L.nat0, v("sp"), v("lp"))), v("gp")),
											mkSysRun(mkList(thTy(), mkTh(L.nat0, dSt, c.mkLocF(lx, vx, fx))), mkG(dGh, dMs, dCs, c.emptyAV, px, dNa, c.emptyObs)),
											tCong(c.thsTy, sysCfgTy(), tLam("tx", c.thsTy, func(tx proof.Term) proof.Term { return mkSysRun(tx, v("gp")) }),
												c.lApp(v("before"), mkCons(thTy(), mkTh(v("tid"), v("sp"), v("lp")), v("after"))),
												mkList(thTy(), mkTh(L.nat0, v("sp"), v("lp"))),
												tEqTrans(c.thsTy, c.lApp(v("before"), mkCons(thTy(), mkTh(v("tid"), v("sp"), v("lp")), v("after"))),
													mkCons(thTy(), mkTh(v("tid"), v("sp"), v("lp")), v("after")),
													mkList(thTy(), mkTh(L.nat0, v("sp"), v("lp"))),
													tCong(c.thsTy, c.thsTy, tLam("bx", c.thsTy, func(bx proof.Term) proof.Term { return c.lApp(bx, mkCons(thTy(), mkTh(v("tid"), v("sp"), v("lp")), v("after"))) }), v("before"), mkNil(thTy()), hB),
													tEqTrans(c.thsTy, mkCons(thTy(), mkTh(v("tid"), v("sp"), v("lp")), v("after")),
														mkCons(thTy(), mkTh(L.nat0, v("sp"), v("lp")), v("after")),
														mkList(thTy(), mkTh(L.nat0, v("sp"), v("lp"))),
														tCong(natTy(), c.thsTy, tLam("tx", natTy(), func(tx proof.Term) proof.Term { return mkCons(thTy(), mkTh(tx, v("sp"), v("lp")), v("after")) }), v("tid"), L.nat0, hTid),
														tCong(c.thsTy, c.thsTy, tLam("ax", c.thsTy, func(ax proof.Term) proof.Term { return mkCons(thTy(), mkTh(L.nat0, v("sp"), v("lp")), ax) }), v("after"), mkNil(thTy()), hA)))),
											tCong(cfgTy(), sysCfgTy(), tLam("cx", cfgTy(), func(cx proof.Term) proof.Term {
												return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return sysCfgTy() }),
													tLams([]tBnd{{"sx", stmtTy()}, {"lx", locTy()}, {"gx", gTy()}}, func(z func(string) proof.Term) proof.Term { return mkSysRun(mkList(thTy(), mkTh(L.nat0, z("sx"), z("lx"))), z("gx")) }),
													sysP,
													tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return sysP }),
													tLams([]tBnd{{"_", valTy()}, {"_", gTy()}}, func(func(string) proof.Term) proof.Term { return sysP }),
													cx)
											}), tgt, mkRunCfg(dSt, c.mkLocF(lx, vx, fx), mkG(dGh, dMs, dCs, c.emptyAV, px, dNa, c.emptyObs)), hEqC)))
									return packD(lx, vx, fx, px, hSysEq, hAcc2, hLH2, hFS2)
								})
							})
						},
						1: func(v func(string) proof.Term, prems []proof.Term) proof.Term {
							thC := mkTh(v("tid"), v("s"), v("l"))
							ths1 := c.lApp(v("before"), mkCons(thTy(), thC, v("after")))
							return tLamPrems([]proof.Term{
								tEq(progTy(), v("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, v("g")), mkSysRun(mkList(thTy(), th0), g0)),
								tEq(sysCfgTy(), tC("CoreGo.SysConfig.ub"), sysP),
							}, func(hs []proof.Term) proof.Term {
								sp := tApps(c.splitSingleton, v("before"), thC, v("after"), th0, c.sysRunThsEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1]))
								hT := tAndL(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy())), tAndR(tEq(c.thsTy, v("before"), mkNil(thTy())), tAnd(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy()))), sp))
								hG := c.sysRunGEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1])
								hStep0 := rwStep(v, hs[0], hT, hG, prems[0], tC("CoreGo.Config.ub"))
								hPost := tApps(hStep, lh, vc, fs, psL, tC("CoreGo.Config.ub"), hAcc, hLH, hFS, hStep0)
								return unpackD(tC("CoreGo.Config.ub"), hPost, func(lx, vx, fx, px, hEqC, _, _, _ proof.Term) proof.Term {
									return tFalseRec(goal, tApps(c.eqRunNeUB, dSt, c.mkLocF(lx, vx, fx), mkG(dGh, dMs, dCs, c.emptyAV, px, dNa, c.emptyObs), tEqSymm(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(dSt, c.mkLocF(lx, vx, fx), mkG(dGh, dMs, dCs, c.emptyAV, px, dNa, c.emptyObs)), hEqC)))
								})
							})
						},
						2: func(v func(string) proof.Term, _ []proof.Term) proof.Term {
							th1 := mkTh(v("t1"), v("s1"), mkLoc(v("lh1"), v("ds1"), v("pan1"), v("vc1"), v("fs1")))
							th2 := mkTh(v("t2"), v("s2"), mkLoc(v("lh2"), v("ds2"), v("pan2"), v("vc2"), v("fs2")))
							ths1 := mkCons(thTy(), th1, mkCons(thTy(), th2, v("rest")))
							ths2 := mkCons(thTy(), mkTh(v("t1"), v("s1p"), mkLoc(v("lh1"), v("ds1"), v("pan1"), v("syncVC"), v("fs1"))), mkCons(thTy(), mkTh(v("t2"), v("s2p"), mkLoc(v("lh2p"), v("ds2"), v("pan2"), v("syncVC"), v("fs2"))), v("rest")))
							return tLamPrems([]proof.Term{
								tEq(progTy(), v("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, v("g")), mkSysRun(mkList(thTy(), th0), g0)),
								tEq(sysCfgTy(), mkSysRun(ths2, v("g")), sysP),
							}, func(hs []proof.Term) proof.Term {
								return tFalseRec(goal, c.listLen1Ne2(th1, th2, v("rest"), th0, c.sysRunThsEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1])))
							})
						},
						3: func(v func(string) proof.Term, prems []proof.Term) proof.Term {
							parent := mkTh(v("tid"), v("s"), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")))
							child := mkTh(v("newTid"), tApp(tC("CoreGo.Func.body"), v("fn")), mkLoc(v("newH"), c.emptyDS, c.pNone, v("childVC"), c.emptyFS))
							parentP := mkTh(v("tid"), v("sp"), mkLoc(v("lh"), v("ds"), v("pan"), v("vcp"), v("fs")))
							g1 := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
							gP := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("psp"), v("na"), v("obs"))
							ths1 := c.lApp(v("before"), mkCons(thTy(), parent, v("after")))
							return tLamPrems([]proof.Term{
								tEq(progTy(), v("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, g1), mkSysRun(mkList(thTy(), th0), g0)),
								tEq(sysCfgTy(), mkSysRun(c.lApp(v("before"), mkCons(thTy(), parentP, mkCons(thTy(), child, v("after")))), gP), sysP),
							}, func(hs []proof.Term) proof.Term {
								sp := tApps(c.splitSingleton, v("before"), parent, v("after"), th0, c.sysRunThsEq(ths1, mkList(thTy(), th0), g1, g0, hs[1]))
								hT := tAndL(tEq(thTy(), parent, th0), tEq(c.thsTy, v("after"), mkNil(thTy())), tAndR(tEq(c.thsTy, v("before"), mkNil(thTy())), tAnd(tEq(thTy(), parent, th0), tEq(c.thsTy, v("after"), mkNil(thTy()))), sp))
								hGM := tEqSubst(stmtTy(), v("s"), sSt, func(sx proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), sx, v("funcId"), v("argEs"), v("sp")) }, prems[0], c.thStmtEq(parent, th0, hT))
								return tFalseRec(goal, tApps(hNoGo, v("funcId"), v("argEs"), v("sp"), hGM))
							})
						},
						4: func(v func(string) proof.Term, prems []proof.Term) proof.Term {
							thC := mkTh(v("tid"), v("s"), v("l"))
							ths1 := c.lApp(v("before"), mkCons(thTy(), thC, v("after")))
							return tLamPrems([]proof.Term{
								tEq(progTy(), v("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, v("g")), mkSysRun(mkList(thTy(), th0), g0)),
								tEq(sysCfgTy(), tC("CoreGo.SysConfig.ub"), sysP),
							}, func(hs []proof.Term) proof.Term {
								sp := tApps(c.splitSingleton, v("before"), thC, v("after"), th0, c.sysRunThsEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1]))
								hT := tAndL(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy())), tAndR(tEq(c.thsTy, v("before"), mkNil(thTy())), tAnd(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy()))), sp))
								hGM := tEqSubst(stmtTy(), v("s"), sSt, func(sx proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), sx, v("funcId"), v("argEs"), v("sp")) }, prems[0], c.thStmtEq(thC, th0, hT))
								return tFalseRec(goal, tApps(hNoGo, v("funcId"), v("argEs"), v("sp"), hGM))
							})
						},
						5: func(v func(string) proof.Term, _ []proof.Term) proof.Term {
							thC := mkTh(v("tid"), c.skipS, c.mkLocF(v("lh"), v("vc"), c.emptyFS))
							ths1 := c.lApp(v("before"), mkCons(thTy(), thC, v("after")))
							return tLamPrems([]proof.Term{
								tEq(progTy(), v("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, v("g")), mkSysRun(mkList(thTy(), th0), g0)),
								tEq(sysCfgTy(), mkSysRun(c.lApp(v("before"), v("after")), v("g")), sysP),
							}, func(hs []proof.Term) proof.Term {
								sp := tApps(c.splitSingleton, v("before"), thC, v("after"), th0, c.sysRunThsEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1]))
								hT := tAndL(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy())), tAndR(tEq(c.thsTy, v("before"), mkNil(thTy())), tAnd(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy()))), sp))
								return tFalseRec(goal, tApp(hNeSkip, tEqSymm(stmtTy(), c.skipS, sSt, c.thStmtEq(thC, th0, hT))))
							})
						},
						6: func(v func(string) proof.Term, prems []proof.Term) proof.Term {
							thC := mkTh(v("tid"), v("s"), v("l"))
							ths1 := c.lApp(v("before"), mkCons(thTy(), thC, v("after")))
							tgt := tApps(tC("CoreGo.Config.returned"), v("rv"), v("gp"))
							return tLamPrems([]proof.Term{
								tEq(progTy(), v("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, v("g")), mkSysRun(mkList(thTy(), th0), g0)),
								tEq(sysCfgTy(), mkSysRun(c.lApp(v("before"), v("after")), v("gp")), sysP),
							}, func(hs []proof.Term) proof.Term {
								sp := tApps(c.splitSingleton, v("before"), thC, v("after"), th0, c.sysRunThsEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1]))
								hT := tAndL(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy())), tAndR(tEq(c.thsTy, v("before"), mkNil(thTy())), tAnd(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy()))), sp))
								hG := c.sysRunGEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1])
								hStep0 := rwStep(v, hs[0], hT, hG, prems[0], tgt)
								hPost := tApps(hStep, lh, vc, fs, psL, tgt, hAcc, hLH, hFS, hStep0)
								return unpackD(tgt, hPost, func(lx, vx, fx, px, hEqC, _, _, _ proof.Term) proof.Term {
									return tFalseRec(goal, tApps(c.eqRunNeRet, dSt, c.mkLocF(lx, vx, fx), mkG(dGh, dMs, dCs, c.emptyAV, px, dNa, c.emptyObs), v("rv"), v("gp"), tEqSymm(cfgTy(), tgt, mkRunCfg(dSt, c.mkLocF(lx, vx, fx), mkG(dGh, dMs, dCs, c.emptyAV, px, dNa, c.emptyObs)), hEqC)))
								})
							})
						},
						7: func(v func(string) proof.Term, prems []proof.Term) proof.Term {
							thC := mkTh(v("tid"), v("s"), v("l"))
							ths1 := c.lApp(v("before"), mkCons(thTy(), thC, v("after")))
							tgt := tApps(tC("CoreGo.Config.panicked"), v("pv"), v("gp"))
							return tLamPrems([]proof.Term{
								tEq(progTy(), v("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, v("g")), mkSysRun(mkList(thTy(), th0), g0)),
								tEq(sysCfgTy(), tApps(tC("CoreGo.SysConfig.panicked"), v("pv"), v("gp")), sysP),
							}, func(hs []proof.Term) proof.Term {
								sp := tApps(c.splitSingleton, v("before"), thC, v("after"), th0, c.sysRunThsEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1]))
								hT := tAndL(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy())), tAndR(tEq(c.thsTy, v("before"), mkNil(thTy())), tAnd(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy()))), sp))
								hG := c.sysRunGEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1])
								hStep0 := rwStep(v, hs[0], hT, hG, prems[0], tgt)
								hPost := tApps(hStep, lh, vc, fs, psL, tgt, hAcc, hLH, hFS, hStep0)
								return unpackD(tgt, hPost, func(lx, vx, fx, px, hEqC, _, _, _ proof.Term) proof.Term {
									return tFalseRec(goal, tApps(c.eqRunNePan, dSt, c.mkLocF(lx, vx, fx), mkG(dGh, dMs, dCs, c.emptyAV, px, dNa, c.emptyObs), v("pv"), v("gp"), tEqSymm(cfgTy(), tgt, mkRunCfg(dSt, c.mkLocF(lx, vx, fx), mkG(dGh, dMs, dCs, c.emptyAV, px, dNa, c.emptyObs)), hEqC)))
								})
							})
						},
						8: func(v func(string) proof.Term, _ []proof.Term) proof.Term {
							return tLamPrems([]proof.Term{
								tEq(progTy(), v("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(mkNil(thTy()), v("g")), mkSysRun(mkList(thTy(), th0), g0)),
								tEq(sysCfgTy(), tApp(tC("CoreGo.SysConfig.terminated"), v("g")), sysP),
							}, func(hs []proof.Term) proof.Term {
								return tFalseRec(goal, c.listNilNeCons(th0, mkNil(thTy()), c.sysRunThsEq(mkNil(thTy()), mkList(thTy(), th0), v("g"), g0, hs[1])))
							})
						},
					}
					return tApps(tBuildSysStepRec(mot, handlers, c.p, mkSysRun(mkList(thTy(), th0), g0), sysP, hSys0), tRefl(progTy(), c.p), tRefl(sysCfgTy(), mkSysRun(mkList(thTy(), th0), g0)), tRefl(sysCfgTy(), sysP))
				})
			})
		}))

	// buildPrePres dispatches SysStep.rec on MainPre, factoring each state into RB.Pre_pres_i!
	prePresDefs := make([]proof.Term, len(prePreds))
	mkFsP := func(inF7 bool) proof.Term {
		if !inF7 {
			return tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return tEq(listTy(frTy()), fx, c.emptyFS) })
		}
		return tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
			return tEx(heapTy(), tLam("slh", heapTy(), func(slh proof.Term) proof.Term {
				return tEq(listTy(frTy()), fx, mkList(frTy(), tApps(tC("CoreGo.CallFrame.mk"), mkList(natTy(), c.nat(28)), slh, c.emptyDS, c.pNone)))
			}))
		})
	}
	fsFalse := mkFsP(false)
	fsTrue := mkFsP(true)
	getFsP := func(inF7 bool) proof.Term {
		if inF7 {
			return fsTrue
		}
		return fsFalse
	}
	for i := range prePreds {
		idx := i
		s := states[idx]
		var spawnH3Def, spawnH4Def proof.Term
		if s.isGo {
			sFr, sLeaf := c.seqSpine(s.stmt)
			_, la := tUnfold(sLeaf)
			spawnH3Def = e.def(fmt.Sprintf("RB.Pre_pres_%d_h3", idx),
				tPis([]tBnd{
					{"sysP", sysCfgTy()}, {"lh0", heapTy()}, {"vc0", vcTy()}, {"fs0", listTy(frTy())}, {"psL", listTy(accTy())},
					{"before", c.thsTy}, {"after", c.thsTy},
					{"tid", natTy()}, {"newTid", natTy()}, {"funcId", natTy()}, {"argEs", listTy(exprTy())}, {"argVs", listTy(valTy())},
					{"fn", funcTy()}, {"newH", heapTy()},
					{"s", stmtTy()}, {"sp", stmtTy()},
					{"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vcp", vcTy()}, {"childVC", vcTy()}, {"fs", listTy(frTy())},
					{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psp", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())},
				}, func(v func(string) proof.Term) proof.Term {
					th0 := mkTh(L.nat0, s.stmt, c.mkLocF(v("lh0"), v("vc0"), v("fs0")))
					g0 := mkG(s.gh, s.ms, s.cs, c.emptyAV, v("psL"), s.na, c.emptyObs)
					parent := mkTh(v("tid"), v("s"), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")))
					child := mkTh(v("newTid"), tApp(tC("CoreGo.Func.body"), v("fn")), mkLoc(v("newH"), c.emptyDS, c.pNone, v("childVC"), c.emptyFS))
					parentP := mkTh(v("tid"), v("sp"), mkLoc(v("lh"), v("ds"), v("pan"), v("vcp"), v("fs")))
					g1 := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
					gP := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("psp"), v("na"), v("obs"))
					ths1 := c.lApp(v("before"), mkCons(thTy(), parent, v("after")))
					return tArrs(
						tApps(G.allPreAcc, v("vc0"), v("psL")),
						tApp(c.symFactsProp(s.facts), v("lh0")),
						tApp(getFsP(s.inF7), v("fs0")),
						tApps(tC("CoreGo.GoMatch"), v("s"), v("funcId"), v("argEs"), v("sp")),
						tApps(tC("CoreGo.FuncLookupEq"), c.p, v("funcId"), mkSome(funcTy(), v("fn"))),
						mkEvalLW(v("lh"), v("gh"), v("argEs"), mkSome(listTy(valTy()), v("argVs"))),
						tApps(tC("CoreGo.TidInEq"), v("newTid"), ths1, mkBool(false)),
						tApps(tC("CoreGo.BindParamsEq"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), v("fn")), v("argVs"), v("newH")),
						tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vcp")),
						tApps(tC("CoreGo.NoExprListGlobalRace"), v("ps"), v("vcp"), v("tid"), v("argEs"), v("psp")),
						tApps(tC("CoreGo.VCTickEq"), v("vcp"), v("newTid"), v("childVC")),
						tEq(sysCfgTy(), mkSysRun(ths1, g1), mkSysRun(mkList(thTy(), th0), g0)),
						tEq(sysCfgTy(), mkSysRun(c.lApp(v("before"), mkCons(thTy(), parentP, mkCons(thTy(), child, v("after")))), gP), v("sysP")),
						tApp(postPred, v("sysP")))
				}),
				tLams([]tBnd{
					{"sysP", sysCfgTy()}, {"lh0", heapTy()}, {"vc0", vcTy()}, {"fs0", listTy(frTy())}, {"psL", listTy(accTy())},
					{"before", c.thsTy}, {"after", c.thsTy},
					{"tid", natTy()}, {"newTid", natTy()}, {"funcId", natTy()}, {"argEs", listTy(exprTy())}, {"argVs", listTy(valTy())},
					{"fn", funcTy()}, {"newH", heapTy()},
					{"s", stmtTy()}, {"sp", stmtTy()},
					{"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vcp", vcTy()}, {"childVC", vcTy()}, {"fs", listTy(frTy())},
					{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psp", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())},
				}, func(v func(string) proof.Term) proof.Term {
					th0 := mkTh(L.nat0, s.stmt, c.mkLocF(v("lh0"), v("vc0"), v("fs0")))
					g0 := mkG(s.gh, s.ms, s.cs, c.emptyAV, v("psL"), s.na, c.emptyObs)
					parent := mkTh(v("tid"), v("s"), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")))
					child := mkTh(v("newTid"), tApp(tC("CoreGo.Func.body"), v("fn")), mkLoc(v("newH"), c.emptyDS, c.pNone, v("childVC"), c.emptyFS))
					parentP := mkTh(v("tid"), v("sp"), mkLoc(v("lh"), v("ds"), v("pan"), v("vcp"), v("fs")))
					g1 := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
					gP := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("psp"), v("na"), v("obs"))
					ths1 := c.lApp(v("before"), mkCons(thTy(), parent, v("after")))
					return tLamPrems([]proof.Term{
						tApps(G.allPreAcc, v("vc0"), v("psL")),
						tApp(c.symFactsProp(s.facts), v("lh0")),
						tApp(getFsP(s.inF7), v("fs0")),
						tApps(tC("CoreGo.GoMatch"), v("s"), v("funcId"), v("argEs"), v("sp")),
						tApps(tC("CoreGo.FuncLookupEq"), c.p, v("funcId"), mkSome(funcTy(), v("fn"))),
						mkEvalLW(v("lh"), v("gh"), v("argEs"), mkSome(listTy(valTy()), v("argVs"))),
						tApps(tC("CoreGo.TidInEq"), v("newTid"), ths1, mkBool(false)),
						tApps(tC("CoreGo.BindParamsEq"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), v("fn")), v("argVs"), v("newH")),
						tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vcp")),
						tApps(tC("CoreGo.NoExprListGlobalRace"), v("ps"), v("vcp"), v("tid"), v("argEs"), v("psp")),
						tApps(tC("CoreGo.VCTickEq"), v("vcp"), v("newTid"), v("childVC")),
						tEq(sysCfgTy(), mkSysRun(ths1, g1), mkSysRun(mkList(thTy(), th0), g0)),
						tEq(sysCfgTy(), mkSysRun(c.lApp(v("before"), mkCons(thTy(), parentP, mkCons(thTy(), child, v("after")))), gP), v("sysP")),
					}, func(hp []proof.Term) proof.Term {
						hAcc, hLH, hFS := hp[0], hp[1], hp[2]
						prems := hp[3:11]
						hs := []proof.Term{tRefl(progTy(), c.p), hp[11], hp[12]}
						return mkPostFromSpawn(mpSpawnCtx{
							v: v, prems: prems, hs: hs, stmt: s.stmt,
							lh: v("lh0"), vc: v("vc0"), fs: v("fs0"), psL: v("psL"),
							gh: s.gh, ms: s.ms, cs: s.cs, na: s.na,
							hAcc: hAcc, hLH: hLH, hFS: hFS, sysP: v("sysP"),
						})
					})
				}))
			spawnH4Def = e.def(fmt.Sprintf("RB.Pre_pres_%d_h4", idx),
				tPis([]tBnd{
					{"lh0", heapTy()}, {"vc0", vcTy()}, {"fs0", listTy(frTy())}, {"psL", listTy(accTy())},
					{"before", c.thsTy}, {"after", c.thsTy}, {"tid", natTy()}, {"funcId", natTy()}, {"argEs", listTy(exprTy())},
					{"s", stmtTy()}, {"sp", stmtTy()}, {"l", locTy()}, {"g", gTy()},
				}, func(v func(string) proof.Term) proof.Term {
					th0 := mkTh(L.nat0, s.stmt, c.mkLocF(v("lh0"), v("vc0"), v("fs0")))
					g0 := mkG(s.gh, s.ms, s.cs, c.emptyAV, v("psL"), s.na, c.emptyObs)
					thC := mkTh(v("tid"), v("s"), v("l"))
					ths1 := c.lApp(v("before"), mkCons(thTy(), thC, v("after")))
					return tArrs(
						tApps(tC("CoreGo.GoMatch"), v("s"), v("funcId"), v("argEs"), v("sp")),
						tApps(tC("CoreGo.HasExprListGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("argEs")),
						tEq(sysCfgTy(), mkSysRun(ths1, v("g")), mkSysRun(mkList(thTy(), th0), g0)),
						tFalse())
				}),
				tLams([]tBnd{
					{"lh0", heapTy()}, {"vc0", vcTy()}, {"fs0", listTy(frTy())}, {"psL", listTy(accTy())},
					{"before", c.thsTy}, {"after", c.thsTy}, {"tid", natTy()}, {"funcId", natTy()}, {"argEs", listTy(exprTy())},
					{"s", stmtTy()}, {"sp", stmtTy()}, {"l", locTy()}, {"g", gTy()},
				}, func(v func(string) proof.Term) proof.Term {
					th0 := mkTh(L.nat0, s.stmt, c.mkLocF(v("lh0"), v("vc0"), v("fs0")))
					g0 := mkG(s.gh, s.ms, s.cs, c.emptyAV, v("psL"), s.na, c.emptyObs)
					thC := mkTh(v("tid"), v("s"), v("l"))
					ths1 := c.lApp(v("before"), mkCons(thTy(), thC, v("after")))
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.GoMatch"), v("s"), v("funcId"), v("argEs"), v("sp")),
						tApps(tC("CoreGo.HasExprListGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("argEs")),
						tEq(sysCfgTy(), mkSysRun(ths1, v("g")), mkSysRun(mkList(thTy(), th0), g0)),
					}, func(hp []proof.Term) proof.Term {
						sp := tApps(c.splitSingleton, v("before"), thC, v("after"), th0, c.sysRunThsEq(ths1, mkList(thTy(), th0), v("g"), g0, hp[2]))
						hT := tAndL(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy())), tAndR(tEq(c.thsTy, v("before"), mkNil(thTy())), tAnd(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy()))), sp))
						expSp := c.wrapFrames(sFr, c.skipS)
						hNG := c.mkNoGlobList(c.rw(la[1]))
						hGM := tEqSubst(stmtTy(), v("s"), s.stmt, func(sx proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), sx, v("funcId"), v("argEs"), v("sp")) }, hp[0], c.thStmtEq(thC, th0, hT))
						hInv := c.goMatchSeqInvert(s.stmt, c.rw(la[0]), c.rw(la[1]), expSp, v("funcId"), v("argEs"), v("sp"), hGM)
						hArgsEq := tAndL(tEq(listTy(exprTy()), v("argEs"), c.rw(la[1])), tEq(stmtTy(), v("sp"), expSp),
							tAndR(tEq(natTy(), v("funcId"), c.rw(la[0])), tAnd(tEq(listTy(exprTy()), v("argEs"), c.rw(la[1])), tEq(stmtTy(), v("sp"), expSp)), hInv))
						hRace := tEqSubst(listTy(exprTy()), v("argEs"), c.rw(la[1]),
							func(es proof.Term) proof.Term { return tApps(tC("CoreGo.HasExprListGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), es) },
							hp[1], hArgsEq)
						return tApps(tC("T.noHasListRace_noglob"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), c.rw(la[1]), hRace, hNG)
					})
				}))
		}
		prePresDefs[idx] = e.def(fmt.Sprintf("RB.Pre_pres_%d", idx),
			tPis([]tBnd{{"sys", sysCfgTy()}, {"sysP", sysCfgTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArrs(tApp(prePreds[idx], w("sys")), tApps(tC("CoreGo.SysStep"), c.p, w("sys"), w("sysP")), tOr(tApp(prePred, w("sysP")), tApp(postPred, w("sysP"))))
			}),
			tLams([]tBnd{{"sys", sysCfgTy()}, {"sysP", sysCfgTy()}}, func(w func(string) proof.Term) proof.Term {
				sys, sysP := w("sys"), w("sysP")
				goal := tOr(tApp(prePred, sysP), tApp(postPred, sysP))
				return tLamPrems([]proof.Term{tApp(prePreds[idx], sys), tApps(tC("CoreGo.SysStep"), c.p, sys, sysP)}, func(hpp []proof.Term) proof.Term {
					hp, hSys := hpp[0], hpp[1]
					if !s.isGo {
						d := states[steps[idx].to]
						hNoGo := tLams([]tBnd{{"fid", natTy()}, {"es", listTy(exprTy())}, {"sp", stmtTy()}}, func(z func(string) proof.Term) proof.Term {
							return tLam("hgm", tApps(tC("CoreGo.GoMatch"), s.stmt, z("fid"), z("es"), z("sp")), func(hgm proof.Term) proof.Term {
								return tApps(c.noGoMatch, s.stmt, z("fid"), z("es"), z("sp"), hgm, c.mkNoGoStmt(s.stmt))
							})
						})
						hD := tApps(mpNongoPres,
							s.stmt, c.symFactsProp(s.facts), getFsP(s.inF7), s.gh, s.ms, s.cs, s.na,
							d.stmt, c.symFactsProp(d.facts), getFsP(d.inF7), d.gh, d.ms, d.cs, d.na,
							sys, sysP, hNoGo, c.stmtNeSkip(s.stmt), stepLemmas[idx], hp, hSys)
						psP := make([]proof.Term, len(prePreds))
						for k, pr := range prePreds {
							psP[k] = tApp(pr, sysP)
						}
						return tOrInl(tApp(prePred, sysP), tApp(postPred, sysP), c.orIntro(psP, steps[idx].to, hD))
					}
					return unpackMP(sys, s.stmt, s.facts, s.inF7, s.gh, s.ms, s.cs, s.na, goal, hp,
						func(lh, vc, fs, psL, hEqSys, hAcc, hLH, hFS proof.Term) proof.Term {
					th0 := mkTh(L.nat0, s.stmt, c.mkLocF(lh, vc, fs))
					g0 := mkG(s.gh, s.ms, s.cs, c.emptyAV, psL, s.na, c.emptyObs)
					hSys0 := tEqSubst(sysCfgTy(), sys, mkSysRun(mkList(thTy(), th0), g0),
						func(sx proof.Term) proof.Term { return tApps(tC("CoreGo.SysStep"), c.p, sx, sysP) }, hSys, hEqSys)
					mot := tLams([]tBnd{{"pp", progTy()}, {"c1", sysCfgTy()}, {"c2", sysCfgTy()}}, func(w func(string) proof.Term) proof.Term {
						return tLam("_", tApps(tC("CoreGo.SysStep"), w("pp"), w("c1"), w("c2")), func(proof.Term) proof.Term {
							return tArr(tEq(progTy(), w("pp"), c.p),
								tArr(tEq(sysCfgTy(), w("c1"), mkSysRun(mkList(thTy(), th0), g0)),
									tArr(tEq(sysCfgTy(), w("c2"), sysP), goal)))
						})
					})
					sFr, sLeaf := c.seqSpine(s.stmt)
					_, la := tUnfold(sLeaf)
					rwStep := func(v func(string) proof.Term, hP, hT, hG, hStepPrem, tgt proof.Term) proof.Term {
						return tEqSubst(natTy(), v("tid"), L.nat0, func(tx proof.Term) proof.Term { return mkStep(c.p, tx, mkRunCfg(s.stmt, c.mkLocF(lh, vc, fs), g0), tgt) },
							tEqSubst(gTy(), v("g"), g0, func(gx proof.Term) proof.Term { return mkStep(c.p, v("tid"), mkRunCfg(s.stmt, c.mkLocF(lh, vc, fs), gx), tgt) },
								tEqSubst(locTy(), v("l"), c.mkLocF(lh, vc, fs), func(lx proof.Term) proof.Term { return mkStep(c.p, v("tid"), mkRunCfg(s.stmt, lx, v("g")), tgt) },
									tEqSubst(stmtTy(), v("s"), s.stmt, func(sx proof.Term) proof.Term { return mkStep(c.p, v("tid"), mkRunCfg(sx, v("l"), v("g")), tgt) },
										tEqSubst(progTy(), v("p"), c.p, func(px proof.Term) proof.Term { return mkStep(px, v("tid"), mkRunCfg(v("s"), v("l"), v("g")), tgt) },
											hStepPrem, hP),
										c.thStmtEq(mkTh(v("tid"), v("s"), v("l")), th0, hT)),
									c.thLocEq(mkTh(v("tid"), v("s"), v("l")), th0, hT)),
								hG),
							c.thTidEq(mkTh(v("tid"), v("s"), v("l")), th0, hT))
					}
					handlers := map[int]func(v func(string) proof.Term, prems []proof.Term) proof.Term{
						0: func(v func(string) proof.Term, prems []proof.Term) proof.Term {
							thC := mkTh(v("tid"), v("s"), v("l"))
							ths1 := c.lApp(v("before"), mkCons(thTy(), thC, v("after")))
							tgt := mkRunCfg(v("sp"), v("lp"), v("gp"))
							return tLamPrems([]proof.Term{
								tEq(progTy(), v("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, v("g")), mkSysRun(mkList(thTy(), th0), g0)),
								tEq(sysCfgTy(), mkSysRun(c.lApp(v("before"), mkCons(thTy(), mkTh(v("tid"), v("sp"), v("lp")), v("after"))), v("gp")), sysP),
							}, func(hs []proof.Term) proof.Term {
								sp := tApps(c.splitSingleton, v("before"), thC, v("after"), th0, c.sysRunThsEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1]))
								hT := tAndL(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy())), tAndR(tEq(c.thsTy, v("before"), mkNil(thTy())), tAnd(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy()))), sp))
								hG := c.sysRunGEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1])
								hStep0 := rwStep(v, hs[0], hT, hG, prems[0], tgt)
								return tFalseRec(goal, c.liftThroughFramesFalse(sFr, L.nat0, sLeaf, c.mkLocF(lh, vc, fs), g0, tgt, hStep0,
									func(c1, h1 proof.Term) proof.Term { return tApps(I.invGo, c.p, L.nat0, c.rw(la[0]), c.rw(la[1]), c.mkLocF(lh, vc, fs), g0, c1, h1) }))
							})
						},
						1: func(v func(string) proof.Term, prems []proof.Term) proof.Term {
							thC := mkTh(v("tid"), v("s"), v("l"))
							ths1 := c.lApp(v("before"), mkCons(thTy(), thC, v("after")))
							return tLamPrems([]proof.Term{
								tEq(progTy(), v("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, v("g")), mkSysRun(mkList(thTy(), th0), g0)),
								tEq(sysCfgTy(), tC("CoreGo.SysConfig.ub"), sysP),
							}, func(hs []proof.Term) proof.Term {
								sp := tApps(c.splitSingleton, v("before"), thC, v("after"), th0, c.sysRunThsEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1]))
								hT := tAndL(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy())), tAndR(tEq(c.thsTy, v("before"), mkNil(thTy())), tAnd(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy()))), sp))
								hG := c.sysRunGEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1])
								hStep0 := rwStep(v, hs[0], hT, hG, prems[0], tC("CoreGo.Config.ub"))
								return tFalseRec(goal, c.liftThroughFramesFalse(sFr, L.nat0, sLeaf, c.mkLocF(lh, vc, fs), g0, tC("CoreGo.Config.ub"), hStep0,
									func(c1, h1 proof.Term) proof.Term { return tApps(I.invGo, c.p, L.nat0, c.rw(la[0]), c.rw(la[1]), c.mkLocF(lh, vc, fs), g0, c1, h1) }))
							})
						},
						2: func(v func(string) proof.Term, _ []proof.Term) proof.Term {
							th1 := mkTh(v("t1"), v("s1"), mkLoc(v("lh1"), v("ds1"), v("pan1"), v("vc1"), v("fs1")))
							th2 := mkTh(v("t2"), v("s2"), mkLoc(v("lh2"), v("ds2"), v("pan2"), v("vc2"), v("fs2")))
							ths1 := mkCons(thTy(), th1, mkCons(thTy(), th2, v("rest")))
							ths2 := mkCons(thTy(), mkTh(v("t1"), v("s1p"), mkLoc(v("lh1"), v("ds1"), v("pan1"), v("syncVC"), v("fs1"))), mkCons(thTy(), mkTh(v("t2"), v("s2p"), mkLoc(v("lh2p"), v("ds2"), v("pan2"), v("syncVC"), v("fs2"))), v("rest")))
							return tLamPrems([]proof.Term{
								tEq(progTy(), v("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, v("g")), mkSysRun(mkList(thTy(), th0), g0)),
								tEq(sysCfgTy(), mkSysRun(ths2, v("g")), sysP),
							}, func(hs []proof.Term) proof.Term {
								return tFalseRec(goal, c.listLen1Ne2(th1, th2, v("rest"), th0, c.sysRunThsEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1])))
							})
						},
						3: func(v func(string) proof.Term, prems []proof.Term) proof.Term {
							parent := mkTh(v("tid"), v("s"), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")))
							child := mkTh(v("newTid"), tApp(tC("CoreGo.Func.body"), v("fn")), mkLoc(v("newH"), c.emptyDS, c.pNone, v("childVC"), c.emptyFS))
							parentP := mkTh(v("tid"), v("sp"), mkLoc(v("lh"), v("ds"), v("pan"), v("vcp"), v("fs")))
							g1 := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
							gP := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("psp"), v("na"), v("obs"))
							ths1 := c.lApp(v("before"), mkCons(thTy(), parent, v("after")))
							return tLamPrems([]proof.Term{
								tEq(progTy(), v("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, g1), mkSysRun(mkList(thTy(), th0), g0)),
								tEq(sysCfgTy(), mkSysRun(c.lApp(v("before"), mkCons(thTy(), parentP, mkCons(thTy(), child, v("after")))), gP), sysP),
							}, func(hs []proof.Term) proof.Term {
								hFnLkP := tEqSubst(progTy(), v("p"), c.p, func(px proof.Term) proof.Term { return tApps(tC("CoreGo.FuncLookupEq"), px, v("funcId"), mkSome(funcTy(), v("fn"))) }, prems[1], hs[0])
								return tOrInr(tApp(prePred, sysP), tApp(postPred, sysP), tApps(spawnH3Def,
									sysP, lh, vc, fs, psL, v("before"), v("after"),
									v("tid"), v("newTid"), v("funcId"), v("argEs"), v("argVs"), v("fn"), v("newH"),
									v("s"), v("sp"),
									v("lh"), v("ds"), v("pan"), v("vc"), v("vcp"), v("childVC"), v("fs"),
									v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("psp"), v("na"), v("obs"),
									hAcc, hLH, hFS,
									prems[0], hFnLkP, prems[2], prems[3], prems[4], prems[5], prems[6], prems[7],
									hs[1], hs[2]))
							})
						},
						4: func(v func(string) proof.Term, prems []proof.Term) proof.Term {
							thC := mkTh(v("tid"), v("s"), v("l"))
							ths1 := c.lApp(v("before"), mkCons(thTy(), thC, v("after")))
							return tLamPrems([]proof.Term{
								tEq(progTy(), v("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, v("g")), mkSysRun(mkList(thTy(), th0), g0)),
								tEq(sysCfgTy(), tC("CoreGo.SysConfig.ub"), sysP),
							}, func(hs []proof.Term) proof.Term {
								return tFalseRec(goal, tApps(spawnH4Def, lh, vc, fs, psL, v("before"), v("after"), v("tid"), v("funcId"), v("argEs"), v("s"), v("sp"), v("l"), v("g"), prems[0], prems[1], hs[1]))
							})
						},
						5: func(v func(string) proof.Term, _ []proof.Term) proof.Term {
							thC := mkTh(v("tid"), c.skipS, c.mkLocF(v("lh"), v("vc"), c.emptyFS))
							ths1 := c.lApp(v("before"), mkCons(thTy(), thC, v("after")))
							return tLamPrems([]proof.Term{
								tEq(progTy(), v("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, v("g")), mkSysRun(mkList(thTy(), th0), g0)),
								tEq(sysCfgTy(), mkSysRun(c.lApp(v("before"), v("after")), v("g")), sysP),
							}, func(hs []proof.Term) proof.Term {
								sp := tApps(c.splitSingleton, v("before"), thC, v("after"), th0, c.sysRunThsEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1]))
								hT := tAndL(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy())), tAndR(tEq(c.thsTy, v("before"), mkNil(thTy())), tAnd(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy()))), sp))
								return tFalseRec(goal, tApp(c.stmtNeSkip(s.stmt), tEqSymm(stmtTy(), c.skipS, s.stmt, c.thStmtEq(thC, th0, hT))))
							})
						},
						6: func(v func(string) proof.Term, prems []proof.Term) proof.Term {
							thC := mkTh(v("tid"), v("s"), v("l"))
							ths1 := c.lApp(v("before"), mkCons(thTy(), thC, v("after")))
							tgt := tApps(tC("CoreGo.Config.returned"), v("rv"), v("gp"))
							return tLamPrems([]proof.Term{
								tEq(progTy(), v("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, v("g")), mkSysRun(mkList(thTy(), th0), g0)),
								tEq(sysCfgTy(), mkSysRun(c.lApp(v("before"), v("after")), v("gp")), sysP),
							}, func(hs []proof.Term) proof.Term {
								sp := tApps(c.splitSingleton, v("before"), thC, v("after"), th0, c.sysRunThsEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1]))
								hT := tAndL(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy())), tAndR(tEq(c.thsTy, v("before"), mkNil(thTy())), tAnd(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy()))), sp))
								hG := c.sysRunGEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1])
								hStep0 := rwStep(v, hs[0], hT, hG, prems[0], tgt)
								return tFalseRec(goal, c.liftThroughFramesFalse(sFr, L.nat0, sLeaf, c.mkLocF(lh, vc, fs), g0, tgt, hStep0,
									func(c1, h1 proof.Term) proof.Term { return tApps(I.invGo, c.p, L.nat0, c.rw(la[0]), c.rw(la[1]), c.mkLocF(lh, vc, fs), g0, c1, h1) }))
							})
						},
						7: func(v func(string) proof.Term, prems []proof.Term) proof.Term {
							thC := mkTh(v("tid"), v("s"), v("l"))
							ths1 := c.lApp(v("before"), mkCons(thTy(), thC, v("after")))
							tgt := tApps(tC("CoreGo.Config.panicked"), v("pv"), v("gp"))
							return tLamPrems([]proof.Term{
								tEq(progTy(), v("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(ths1, v("g")), mkSysRun(mkList(thTy(), th0), g0)),
								tEq(sysCfgTy(), tApps(tC("CoreGo.SysConfig.panicked"), v("pv"), v("gp")), sysP),
							}, func(hs []proof.Term) proof.Term {
								sp := tApps(c.splitSingleton, v("before"), thC, v("after"), th0, c.sysRunThsEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1]))
								hT := tAndL(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy())), tAndR(tEq(c.thsTy, v("before"), mkNil(thTy())), tAnd(tEq(thTy(), thC, th0), tEq(c.thsTy, v("after"), mkNil(thTy()))), sp))
								hG := c.sysRunGEq(ths1, mkList(thTy(), th0), v("g"), g0, hs[1])
								hStep0 := rwStep(v, hs[0], hT, hG, prems[0], tgt)
								return tFalseRec(goal, c.liftThroughFramesFalse(sFr, L.nat0, sLeaf, c.mkLocF(lh, vc, fs), g0, tgt, hStep0,
									func(c1, h1 proof.Term) proof.Term { return tApps(I.invGo, c.p, L.nat0, c.rw(la[0]), c.rw(la[1]), c.mkLocF(lh, vc, fs), g0, c1, h1) }))
							})
						},
						8: func(v func(string) proof.Term, _ []proof.Term) proof.Term {
							return tLamPrems([]proof.Term{
								tEq(progTy(), v("p"), c.p),
								tEq(sysCfgTy(), mkSysRun(mkNil(thTy()), v("g")), mkSysRun(mkList(thTy(), th0), g0)),
								tEq(sysCfgTy(), tApp(tC("CoreGo.SysConfig.terminated"), v("g")), sysP),
							}, func(hs []proof.Term) proof.Term {
								return tFalseRec(goal, c.listNilNeCons(th0, mkNil(thTy()), c.sysRunThsEq(mkNil(thTy()), mkList(thTy(), th0), v("g"), g0, hs[1])))
							})
						},
					}
					return tApps(tBuildSysStepRec(mot, handlers, c.p, mkSysRun(mkList(thTy(), th0), g0), sysP, hSys0), tRefl(progTy(), c.p), tRefl(sysCfgTy(), mkSysRun(mkList(thTy(), th0), g0)), tRefl(sysCfgTy(), sysP))
				})
			})
		}))
	}
	buildPrePres = func(goal, sys, sysP, hPre, hSys proof.Term) proof.Term {
		ps := make([]proof.Term, len(prePreds))
		for i, pr := range prePreds {
			ps[i] = tApp(pr, sys)
		}
		return c.orElim(ps, goal, hPre, func(i int, hp proof.Term) proof.Term {
			return tApps(prePresDefs[i], sys, sysP, hp, hSys)
		})
	}
	isRunTy := func(sys proof.Term) proof.Term {
		return tEx(c.thsTy, tLam("ths", c.thsTy, func(ths proof.Term) proof.Term {
			return tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term {
				return tEq(sysCfgTy(), sys, mkSysRun(ths, g))
			}))
		}))
	}
	preIsRunning = e.def("RB.Pre_is_running",
		tPi("sys", sysCfgTy(), func(sys proof.Term) proof.Term { return tArr(tApp(prePred, sys), isRunTy(sys)) }),
		tLam("sys", sysCfgTy(), func(sys proof.Term) proof.Term {
			goal := isRunTy(sys)
			ps := make([]proof.Term, len(prePreds))
			for i, pr := range prePreds {
				ps[i] = tApp(pr, sys)
			}
			return tLam("hPre", tApp(prePred, sys), func(hPre proof.Term) proof.Term {
				return c.orElim(ps, goal, hPre, func(i int, hp proof.Term) proof.Term {
					s := states[i]
					return unpackMP(sys, s.stmt, s.facts, s.inF7, s.gh, s.ms, s.cs, s.na, goal, hp,
						func(lh, vc, fs, psL, hEq, _, _, _ proof.Term) proof.Term {
							ths := mkList(thTy(), mkTh(L.nat0, s.stmt, c.mkLocF(lh, vc, fs)))
							g := mkG(s.gh, s.ms, s.cs, c.emptyAV, psL, s.na, c.emptyObs)
							return tExI(c.thsTy, tLam("tx", c.thsTy, func(tx proof.Term) proof.Term {
								return tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return tEq(sysCfgTy(), sys, mkSysRun(tx, gx)) }))
							}), ths,
								tExI(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return tEq(sysCfgTy(), sys, mkSysRun(ths, gx)) }), g, hEq))
						})
				})
			})
		}))
	return prePred, initPf, curStmt, buildPrePres, preIsRunning
}
