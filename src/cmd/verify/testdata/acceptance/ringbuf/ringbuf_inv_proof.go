//go:build verify

package ringbuf

import "github.com/mtaufen/go-verify/proof"

// rbInvLib provides shallow-depth (motive-extracted) CoreGo.Step inversion lemmas
// for every statement form executed by ringbuf, keeping all certificate term depths
// well below maxCertDepth=256 and using zero DeclAxiom.
func rbLocUnpack(l proof.Term, fn func(lh, ds, pan, vc, fs proof.Term) proof.Term) proof.Term {
	return fn(
		tApp(tC("CoreGo.LocalState.locals"), l),
		tApp(tC("CoreGo.LocalState.defers"), l),
		tApp(tC("CoreGo.LocalState.panic"), l),
		tApp(tC("CoreGo.LocalState.vc"), l),
		tApp(tC("CoreGo.LocalState.frames"), l),
	)
}
func rbGUnpack(g proof.Term, fn func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term) proof.Term {
	return fn(
		tApp(tC("CoreGo.GlobalState.heap"), g),
		tApp(tC("CoreGo.GlobalState.mutexes"), g),
		tApp(tC("CoreGo.GlobalState.chans"), g),
		tApp(tC("CoreGo.GlobalState.atomicVC"), g),
		tApp(tC("CoreGo.GlobalState.pending"), g),
		tApp(tC("CoreGo.GlobalState.nextAddr"), g),
		tApp(tC("CoreGo.GlobalState.obs"), g),
	)
}

type rbInvLib struct {
	mkLocFree func(lh, vc, fs proof.Term) proof.Term
	eqToFn    map[string]proof.Term // cached Eq-witness -> equality extractors

	invSkip        proof.Term
	invDeclNone    proof.Term
	invAssignLocal proof.Term
	invMakeChan    proof.Term
	invAllocStruct proof.Term
	invInitMutex   proof.Term
	invMakeSlice   proof.Term
	invLen         proof.Term
	invLock        proof.Term
	invUnlock      proof.Term
	invReadField   proof.Term
	invWriteField  proof.Term
	invReadIndex   proof.Term
	invWriteIndex  proof.Term
	invSend        proof.Term
	invRecv        proof.Term
	invIf          proof.Term
	invAssertTrue  proof.Term
	invCall        proof.Term
	invReturn      proof.Term
	invReturnRun   proof.Term
	invGo          proof.Term
	invSeq         proof.Term
	invSeqUB       proof.Term
	invCallRun     proof.Term
	invCallRunUB   proof.Term
	invCallRunRet  proof.Term
	invCallRunRetU proof.Term

	evalToFn      proof.Term
	evalListToFn  proof.Term
	hwToFn        proof.Term
	hlToFn        proof.Term
	mwToFn        proof.Term
	mlToFn        proof.Term
	cwToFn        proof.Term
	clToFn        proof.Term
	vcTickToFn    proof.Term
	vcJoinToFn    proof.Term
	vcGetToFn     proof.Term
	natAddToFn    proof.Term
	bvToNatToFn   proof.Term
	initSliceToFn proof.Term
	lenLtbToFn    proof.Term
	notTidToFn    proof.Term
	funcLkToFn    proof.Term
	bindParamsFn  proof.Term
	zeroValToFn   proof.Term
}

func (e *tEnv) buildRingBufInvLib(L *rbVCLib) *rbInvLib {
	I := &rbInvLib{eqToFn: map[string]proof.Term{}}
	emptyDS := mkNil(defTy())
	pNone := tC("CoreGo.PanicState.none")
	I.mkLocFree = func(lh, vc, fs proof.Term) proof.Term { return mkLoc(lh, emptyDS, pNone, vc, fs) }
	emptyH := mkNil(prodTy(natTy(), valTy()))
	_ = emptyH

	// Helper: extract underlying equality from any addEqWitness inductive.
	mkEqExt := func(name, indName string, argTys []proof.Term, resTy proof.Term, fn func(a []proof.Term) proof.Term) proof.Term {
		bnds := make([]tBnd, len(argTys)+1)
		for i, ty := range argTys {
			bnds[i] = tBnd{string(rune('a' + i)), ty}
		}
		bnds[len(argTys)] = tBnd{"r", resTy}
		return e.def(name,
			tPis(bnds, func(v func(string) proof.Term) proof.Term {
				as := make([]proof.Term, len(argTys))
				for i := range argTys {
					as[i] = v(bnds[i].n)
				}
				return tArr(tApps(tC(indName), append(as, v("r"))...), tEq(resTy, fn(as), v("r")))
			}),
			tLams(bnds, func(v func(string) proof.Term) proof.Term {
				as := make([]proof.Term, len(argTys))
				for i := range argTys {
					as[i] = v(bnds[i].n)
				}
				return tLam("h", tApps(tC(indName), append(as, v("r"))...), func(h proof.Term) proof.Term {
					mot := tLams(bnds, func(w func(string) proof.Term) proof.Term {
						ws := make([]proof.Term, len(argTys))
						for i := range argTys {
							ws[i] = w(bnds[i].n)
						}
						return tLam("_", tApps(tC(indName), append(ws, w("r"))...), func(proof.Term) proof.Term {
							return tEq(resTy, fn(ws), w("r"))
						})
					})
					argBnds := bnds[:len(argTys)]
					br := tLams(argBnds, func(w func(string) proof.Term) proof.Term {
						ws := make([]proof.Term, len(argTys))
						for i := range argTys {
							ws[i] = w(argBnds[i].n)
						}
						return tRefl(resTy, fn(ws))
					})
					recArgs := append([]proof.Term{mot, br}, as...)
					recArgs = append(recArgs, v("r"), h)
					return tApps(tC(indName+".rec", tL0), recArgs...)
				})
			}))
	}

	I.vcTickToFn = mkEqExt("RB.vcTick_eq", "CoreGo.VCTickEq", []proof.Term{vcTy(), natTy()}, vcTy(), func(a []proof.Term) proof.Term { return L.vcTick(a[0], a[1]) })
	I.vcJoinToFn = mkEqExt("RB.vcJoin_eq", "CoreGo.VCJoinEq", []proof.Term{vcTy(), vcTy()}, vcTy(), func(a []proof.Term) proof.Term { return L.vcJoin(a[0], a[1]) })
	I.vcGetToFn = mkEqExt("RB.vcGet_eq", "CoreGo.VCGetEq", []proof.Term{vcTy(), natTy()}, natTy(), func(a []proof.Term) proof.Term { return L.vcGet(a[0], a[1]) })
	I.hwToFn = mkEqExt("RB.hw_eq", "CoreGo.HeapWriteEq", []proof.Term{heapTy(), natTy(), valTy()}, heapTy(), func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), a[0], a[1], a[2]) })
	I.hlToFn = mkEqExt("RB.hl_eq", "CoreGo.HeapLookupEq", []proof.Term{heapTy(), natTy()}, optTy(valTy()), func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.heapLookup"), a[0], a[1]) })
	I.mwToFn = mkEqExt("RB.mw_eq", "CoreGo.MutexWriteEq", []proof.Term{muMapTy(), natTy(), muTy()}, muMapTy(), func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.mutexWrite"), a[0], a[1], a[2]) })
	I.mlToFn = mkEqExt("RB.ml_eq", "CoreGo.MutexLookupEq", []proof.Term{muMapTy(), natTy()}, optTy(muTy()), func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.mutexLookup"), a[0], a[1]) })
	I.cwToFn = mkEqExt("RB.cw_eq", "CoreGo.ChanWriteEq", []proof.Term{chMapTy(), natTy(), chTy()}, chMapTy(), func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.chanWrite"), a[0], a[1], a[2]) })
	I.clToFn = mkEqExt("RB.cl_eq", "CoreGo.ChanLookupEq", []proof.Term{chMapTy(), natTy()}, optTy(chTy()), func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.chanLookup"), a[0], a[1]) })
	I.natAddToFn = mkEqExt("RB.natAdd_eq", "CoreGo.NatAddEq", []proof.Term{natTy(), natTy()}, natTy(), func(a []proof.Term) proof.Term { return tApps(tC("Nat.add"), a[0], a[1]) })
	I.bvToNatToFn = mkEqExt("RB.bvToNat_eq", "CoreGo.BVToNatEq", []proof.Term{bvTy()}, natTy(), func(a []proof.Term) proof.Term { return tApp(tC("CoreGo.bvToNat"), a[0]) })
	I.initSliceToFn = mkEqExt("RB.initSlice_eq", "CoreGo.InitSliceHeapEq", []proof.Term{heapTy(), natTy(), natTy(), valTy()}, heapTy(), func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.initSliceHeap"), a[0], a[1], a[2], a[3]) })
	I.funcLkToFn = mkEqExt("RB.funcLk_eq", "CoreGo.FuncLookupEq", []proof.Term{progTy(), natTy()}, optTy(funcTy()), func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.lookupFunc"), a[0], a[1]) })
	I.zeroValToFn = e.def("RB.zeroVal_eq",
		tPis([]tBnd{{"t", tyTy()}, {"v", valTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(tC("CoreGo.ZeroValEq"), v("t"), v("v")), tEq(valTy(), tApp(tC("CoreGo.zeroVal"), v("t")), v("v")))
		}),
		tLams([]tBnd{{"t", tyTy()}, {"v", valTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", tApps(tC("CoreGo.ZeroValEq"), v("t"), v("v")), func(h proof.Term) proof.Term {
				mot := tLams([]tBnd{{"t", tyTy()}, {"r", valTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLam("_", tApps(tC("CoreGo.ZeroValEq"), w("t"), w("r")), func(proof.Term) proof.Term {
						return tEq(valTy(), tApp(tC("CoreGo.zeroVal"), w("t")), w("r"))
					})
				})
				br := tLams([]tBnd{{"t", tyTy()}, {"r", valTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLam("he", tEq(valTy(), tApp(tC("CoreGo.zeroVal"), w("t")), w("r")), func(he proof.Term) proof.Term { return he })
				})
				return tApps(tC("CoreGo.ZeroValEq.rec", tL0), mot, br, v("t"), v("v"), h)
			})
		}))
	I.notTidToFn = mkEqExt("RB.notTid_eq", "CoreGo.NotTidEq", []proof.Term{natTy(), natTy()}, boolTy(), func(a []proof.Term) proof.Term { return L.boolNot(L.natBeq(a[0], a[1])) })
	I.lenLtbToFn = mkEqExt("RB.lenLtb_eq", "CoreGo.LenLtbEq", []proof.Term{listTy(chEntryTy()), natTy()}, boolTy(), func(a []proof.Term) proof.Term { return L.natLtb(tApps(tC("List.length"), chEntryTy(), a[0]), a[1]) })
	I.evalToFn = tC("T.evalEq_sound")
	I.evalListToFn = tC("T.evalListEq_sound")
	I.bindParamsFn = e.def("RB.bindParams_eq",
		tPis([]tBnd{{"base", heapTy()}, {"ps", listTy(natTy())}, {"vs", listTy(valTy())}, {"out", heapTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(tC("CoreGo.BindParamsEq"), v("base"), v("ps"), v("vs"), v("out")),
				tEq(heapTy(), tApps(tC("CoreGo.bindParams"), v("base"), v("ps"), v("vs")), v("out")))
		}),
		tLams([]tBnd{{"base", heapTy()}, {"ps", listTy(natTy())}, {"vs", listTy(valTy())}, {"out", heapTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", tApps(tC("CoreGo.BindParamsEq"), v("base"), v("ps"), v("vs"), v("out")), func(h proof.Term) proof.Term {
				mot := tLams([]tBnd{{"b", heapTy()}, {"ps", listTy(natTy())}, {"vs", listTy(valTy())}, {"o", heapTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLam("_", tApps(tC("CoreGo.BindParamsEq"), w("b"), w("ps"), w("vs"), w("o")), func(proof.Term) proof.Term {
						return tEq(heapTy(), tApps(tC("CoreGo.bindParams"), w("b"), w("ps"), w("vs")), w("o"))
					})
				})
				mNilL := tLams([]tBnd{{"b", heapTy()}, {"vs", listTy(valTy())}}, func(w func(string) proof.Term) proof.Term {
					return tRefl(heapTy(), w("b"))
				})
				mNilR := tLams([]tBnd{{"b", heapTy()}, {"p", natTy()}, {"ps", listTy(natTy())}}, func(w func(string) proof.Term) proof.Term {
					return tRefl(heapTy(), w("b"))
				})
				mCons := tLams([]tBnd{{"b", heapTy()}, {"hh", heapTy()}, {"hp", heapTy()}, {"p", natTy()}, {"ps", listTy(natTy())}, {"val", valTy()}, {"vs", listTy(valTy())}}, func(w func(string) proof.Term) proof.Term {
					return tLam("_", tApps(tC("CoreGo.BindParamsEq"), w("b"), w("ps"), w("vs"), w("hh")), func(proof.Term) proof.Term {
						return tLam("hw", tApps(tC("CoreGo.HeapWriteEq"), w("hh"), w("p"), w("val"), w("hp")), func(hw proof.Term) proof.Term {
							return tLam("ih", tEq(heapTy(), tApps(tC("CoreGo.bindParams"), w("b"), w("ps"), w("vs")), w("hh")), func(ih proof.Term) proof.Term {
								eqHp := tApps(I.hwToFn, w("hh"), w("p"), w("val"), w("hp"), hw)
								return tEqTrans(heapTy(),
									tApps(tC("CoreGo.heapWrite"), tApps(tC("CoreGo.bindParams"), w("b"), w("ps"), w("vs")), w("p"), w("val")),
									tApps(tC("CoreGo.heapWrite"), w("hh"), w("p"), w("val")),
									w("hp"),
									tCong(heapTy(), heapTy(), tLam("x", heapTy(), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), x, w("p"), w("val")) }), tApps(tC("CoreGo.bindParams"), w("b"), w("ps"), w("vs")), w("hh"), ih),
									eqHp)
							})
						})
					})
				})
				return tApps(tC("CoreGo.BindParamsEq.rec"), mot, mNilL, mNilR, mCons, v("base"), v("ps"), v("vs"), v("out"), h)
			})
		}))

	// Tiny helpers
	isOptNone := func(elemTy, o proof.Term) proof.Term {
		return tApps(tC("Option.rec", tL1), elemTy, tLam("_", optTy(elemTy), func(proof.Term) proof.Term { return tProp }), tTrue(), tLam("_", elemTy, func(proof.Term) proof.Term { return tFalse() }), o)
	}
	noGlob := func(ex proof.Term) proof.Term { return tApp(tC("T.NoGlobExpr"), ex) }
	noHasRace := func(ps, vc, tid, ex, hr, hng proof.Term) proof.Term { return tApps(tC("T.noHasExprRace_noglob"), ps, vc, tid, ex, hr, hng) }
	noRaceId := func(ps, vc, tid, ex, ps2, hn, hng proof.Term) proof.Term { return tApps(tC("T.noExprRace_id_noglob"), ps, vc, tid, ex, ps2, hn, hng) }

	// Common local/global unpacking helper for motives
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
	// Shared global-state unpacker for step inversions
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

	// 1. RB.inv_skip : Step p tid (running skip l g) c2 -> False
	{
		mot := defMot("RB.mot_skip", 0, func(_, _ proof.Term, _ []proof.Term, _, _, _ proof.Term) proof.Term { return tFalse() })
		I.invSkip = e.def("RB.inv_skip",
			tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				return tArr(mkStep(v("p"), v("tid"), mkRunCfg(tC("CoreGo.Stmt.skip"), v("l"), v("g")), v("c2")), tFalse())
			}),
			tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				return tLam("h", mkStep(v("p"), v("tid"), mkRunCfg(tC("CoreGo.Stmt.skip"), v("l"), v("g")), v("c2")), func(h proof.Term) proof.Term {
					return tStepRecRaw(mot, map[int]tStepMinorHandler{}, v("p"), v("tid"), mkRunCfg(tC("CoreGo.Stmt.skip"), v("l"), v("g")), v("c2"), h)
				})
			}))
	}

	// 2. RB.inv_go : Step p tid (running (go fid args) l g) c2 -> False
	{
		mot := defMot("RB.mot_go", 12, func(_, _ proof.Term, _ []proof.Term, _, _, _ proof.Term) proof.Term { return tFalse() })
		I.invGo = e.def("RB.inv_go",
			tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				return tArr(mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.go"), v("fid"), v("args")), v("l"), v("g")), v("c2")), tFalse())
			}),
			tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				return tLam("h", mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.go"), v("fid"), v("args")), v("l"), v("g")), v("c2")), func(h proof.Term) proof.Term {
					return tStepRecRaw(mot, map[int]tStepMinorHandler{}, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.go"), v("fid"), v("args")), v("l"), v("g")), v("c2"), h)
				})
			}))
	}

	// 3. RB.inv_decl_none (tag 1, Step 55)
	{
		mot := defMot("RB.mot_decl_none", 1, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return tApps(tC("Option.rec", tL1), exprTy(), tLam("_", optTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
				rbLocUnpack(ll, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
					return tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), lh, sa[0], tApp(tC("CoreGo.zeroVal"), sa[1])), ds, pan, vc, fs), gg))
				}),
				tLam("_", exprTy(), func(proof.Term) proof.Term { return tTrue() }), sa[2])
		})
		hs := map[int]tStepMinorHandler{
			55: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				zv := tApp(tC("CoreGo.zeroVal"), vv("ty"))
				hzv := tEqSymm(valTy(), zv, vv("zv"), tApps(I.zeroValToFn, vv("ty"), vv("zv"), ps[0]))
				hhw := tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), vv("zv")), vv("lh'"), tApps(I.hwToFn, vv("lh"), vv("id"), vv("zv"), vv("lh'"), ps[1]))
				g0 := vv("g")
				lh1 := tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), vv("zv"))
				lh2 := tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), zv)
				return tEqTrans(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc"), vv("fs")), g0),
					mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh1, vv("ds"), vv("pan"), vv("vc"), vv("fs")), g0),
					mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vv("vc"), vv("fs")), g0),
					tCong(heapTy(), cfgTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(hh, vv("ds"), vv("pan"), vv("vc"), vv("fs")), g0) }), vv("lh'"), lh1, hhw),
					tCong(valTy(), cfgTy(), tLam("zz", valTy(), func(zz proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), zz), vv("ds"), vv("pan"), vv("vc"), vv("fs")), g0) }), vv("zv"), zv, hzv))
			},
		}
		I.invDeclNone = e.def("RB.inv_decl_none",
			tPis(stdGBnds(tBnd{"id", natTy()}, tBnd{"ty", tyTy()}), func(v func(string) proof.Term) proof.Term {
				return tArr(mkStep(v("p"), v("tid"), mkStdCfg(v, tApps(tC("CoreGo.Stmt.decl"), v("id"), v("ty"), mkNone(exprTy()))), v("c2")),
					tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), I.mkLocFree(tApps(tC("CoreGo.heapWrite"), v("lh"), v("id"), tApp(tC("CoreGo.zeroVal"), v("ty"))), v("vc"), v("fs")), mkStdG(v))))
			}),
			tLams(stdGBnds(tBnd{"id", natTy()}, tBnd{"ty", tyTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.decl"), v("id"), v("ty"), mkNone(exprTy()))
				return tLam("h", mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")), func(h proof.Term) proof.Term {
					return tStepRecRaw(mot, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h)
				})
			}))
	}

	// 4. RB.inv_assign_local (general ps & gh, rhs has T.NoGlobExpr; handles Steps 5, 6, 96, 34, 35)
	{
		alBody := e.def("RB.al_post", tArrs(natTy(), natTy(), exprTy(), locTy(), gTy(), cfgTy(), tProp),
			tLams([]tBnd{{"tt", natTy()}, {"id", natTy()}, {"rhs", exprTy()}, {"ll", locTy()}, {"gg", gTy()}, {"cc2", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
				return rbLocUnpack(w("ll"), func(lh, ds, pan, vc, fs proof.Term) proof.Term {
					return rbGUnpack(w("gg"), func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
						return tArr(noGlob(w("rhs")),
							tPi("vx", valTy(), func(vx proof.Term) proof.Term {
								return tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, w("rhs")), mkSome(valTy(), vx)),
									tEq(cfgTy(), w("cc2"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), lh, w("id"), vx), ds, pan, L.vcTick(vc, w("tt")), fs), w("gg"))))
							}))
					})
				})
			}))
		mot := defMot("RB.mot_assign_local", 2, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
				1: func(la, _ []proof.Term) proof.Term { return tApps(alBody, tt, la[0], sa[1], ll, gg, cc2) },
			}, sa[0])
		})
		hs := map[int]tStepMinorHandler{
			5: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLam("hng", noGlob(vv("rhs")), func(hng proof.Term) proof.Term {
					return tLam("vx", valTy(), func(vx proof.Term) proof.Term {
						return tLam("hev", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("rhs")), mkSome(valTy(), vx)), func(hev proof.Term) proof.Term {
							hvt := tEqSymm(vcTy(), L.vcTick(vv("vc"), vv("tid")), vv("vc'"), tApps(I.vcTickToFn, vv("vc"), vv("tid"), vv("vc'"), ps[0]))
							hpse := noRaceId(vv("ps"), vv("vc'"), vv("tid"), vv("rhs"), vv("ps'"), ps[1], hng)
							evV := tApps(I.evalToFn, vv("lh"), vv("gh"), vv("rhs"), mkSome(valTy(), vv("v")), ps[2])
							eqV := tApps(L.optValSomeInj, vv("v"), vx, tEqTrans(optTy(valTy()), mkSome(valTy(), vv("v")), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("rhs")), mkSome(valTy(), vx), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("rhs")), mkSome(valTy(), vv("v")), evV), hev))
							hhw := tEqTrans(heapTy(), vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), vv("v")), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), vx),
								tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), vv("v")), vv("lh'"), tApps(I.hwToFn, vv("lh"), vv("id"), vv("v"), vv("lh'"), ps[3])),
								tCong(valTy(), heapTy(), tLam("zz", valTy(), func(zz proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), zz) }), vv("v"), vx, eqV))
							g0 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
							g1 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))
							lh2 := tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), vx)
							vc2 := L.vcTick(vv("vc"), vv("tid"))
							return tEqTrans(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), g1),
								mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vv("vc'"), vv("fs")), g1),
								mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), g0),
								tCong(heapTy(), cfgTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(hh, vv("ds"), vv("pan"), vv("vc'"), vv("fs")), g1) }), vv("lh'"), lh2, hhw),
								tEqTrans(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vv("vc'"), vv("fs")), g1),
									mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), g1),
									mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), g0),
									tCong(vcTy(), cfgTy(), tLam("vx2", vcTy(), func(vx2 proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vx2, vv("fs")), g1) }), vv("vc'"), vc2, hvt),
									tCong(listTy(accTy()), cfgTy(), tLam("pp", listTy(accTy()), func(pp proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), pp, vv("na"), vv("obs"))) }), vv("ps'"), vv("ps"), hpse)))
						})
					})
				})
			},
			6: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLam("hng", noGlob(vv("rhs")), func(hng proof.Term) proof.Term {
					return tLam("vx", valTy(), func(vx proof.Term) proof.Term {
						return tLam("_", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("rhs")), mkSome(valTy(), vx)), func(proof.Term) proof.Term {
							l2 := mkLoc(tApps(tC("CoreGo.heapWrite"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), vv("id"), vx), tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")), L.vcTick(tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid")), tApp(tC("CoreGo.LocalState.frames"), vv("l")))
							return tFalseRec(tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, vv("g"))),
								noHasRace(tApp(tC("CoreGo.GlobalState.pending"), vv("g")), tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid"), vv("rhs"), ps[0], hng))
						})
					})
				})
			},
			10: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				glob := tApps(tC("CoreGo.Expr.global"), vv("addr"), vv("srcTy"))
				return tLam("hng", noGlob(glob), func(hng proof.Term) proof.Term {
					return tLam("vx", valTy(), func(vx proof.Term) proof.Term {
						return tLam("_", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), glob), mkSome(valTy(), vx)), func(proof.Term) proof.Term {
							l2 := mkLoc(tApps(tC("CoreGo.heapWrite"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), vv("dst"), vx), tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")), L.vcTick(tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid")), tApp(tC("CoreGo.LocalState.frames"), vv("l")))
							return tFalseRec(tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, vv("g"))), hng)
						})
					})
				})
			},
			11: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				glob := tApps(tC("CoreGo.Expr.global"), vv("addr"), vv("srcTy"))
				acc := mkAcc(vv("tid"), vv("addr"), tC("CoreGo.AccessKind.read"), vv("tm"))
				return tLam("hng", noGlob(glob), func(hng proof.Term) proof.Term {
					return tLam("vx", valTy(), func(vx proof.Term) proof.Term {
						return tLam("_", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), glob), mkSome(valTy(), vx)), func(proof.Term) proof.Term {
							l1 := mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs"))
							g1 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), mkCons(accTy(), acc, vv("ps")), vv("na"), vv("obs"))
							l2 := mkLoc(tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vx), vv("ds"), vv("pan"), L.vcTick(vv("vc"), vv("tid")), vv("fs"))
							g0 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
							return tFalseRec(tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), l1, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g0)), hng)
						})
					})
				})
			},
		}
		mkNoneKill := func(rhsFn func(func(string) proof.Term) proof.Term, g1Fn func(func(string) proof.Term) proof.Term) tStepMinorHandler {
			return func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				return tLam("_", noGlob(rhsFn(vv)), func(proof.Term) proof.Term {
					return tLam("vx", valTy(), func(vx proof.Term) proof.Term {
						return tLam("hev", tEq(optTy(valTy()), mkNone(valTy()), mkSome(valTy(), vx)), func(hev proof.Term) proof.Term {
							g0 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
							l2 := mkLoc(tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vx), vv("ds"), vv("pan"), L.vcTick(vv("vc"), vv("tid")), vv("fs"))
							return tFalseRec(tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), g1Fn(vv)), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g0)),
								tEqSubst(optTy(valTy()), mkNone(valTy()), mkSome(valTy(), vx), func(o proof.Term) proof.Term { return isOptNone(valTy(), o) }, tTrueIntro(), hev))
						})
					})
				})
			}
		}
		hs[96] = mkNoneKill(func(vv func(string) proof.Term) proof.Term { return tApps(tC("CoreGo.Expr.makeChan"), vv("elemTy"), vv("cap")) },
			func(vv func(string) proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), tApp(tC("Nat.succ"), vv("na")), vv("obs")) })
		hs[34] = mkNoneKill(func(vv func(string) proof.Term) proof.Term { return tApp(tC("CoreGo.Expr.recv"), vv("chE")) },
			func(vv func(string) proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs")) })
		hs[35] = mkNoneKill(func(vv func(string) proof.Term) proof.Term { return tApp(tC("CoreGo.Expr.recv"), vv("chE")) },
			func(vv func(string) proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")) })
		hs[52] = func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
			recE := tC("CoreGo.Expr.recover")
			return tLam("_", noGlob(recE), func(proof.Term) proof.Term {
				return tLam("vx", valTy(), func(vx proof.Term) proof.Term {
					return tLam("hev", tEq(optTy(valTy()), mkNone(valTy()), mkSome(valTy(), vx)), func(hev proof.Term) proof.Term {
						l1 := mkLoc(vv("lh'"), vv("ds"), pNone, vv("vc"), vv("fs"))
						l2 := mkLoc(tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vx), vv("ds"), tApp(tC("CoreGo.PanicState.panicking"), vv("pv")), L.vcTick(vv("vc"), vv("tid")), vv("fs"))
						goal := tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), l1, vv("g")), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, vv("g")))
						return tFalseRec(goal, tEqSubst(optTy(valTy()), mkNone(valTy()), mkSome(valTy(), vx), func(o proof.Term) proof.Term { return isOptNone(valTy(), o) }, tTrueIntro(), hev))
					})
				})
			})
		}
		mkNGKillRun := func(rhsFn func(func(string) proof.Term) proof.Term, ps2Fn func(func(string) proof.Term) proof.Term) tStepMinorHandler {
			return func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				rhs := rhsFn(vv)
				return tLam("hng", noGlob(rhs), func(hng proof.Term) proof.Term {
					return tLam("vx", valTy(), func(vx proof.Term) proof.Term {
						return tLam("_", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), rhs), mkSome(valTy(), vx)), func(proof.Term) proof.Term {
							l1 := mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs"))
							g1 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), ps2Fn(vv), vv("na"), vv("obs"))
							l2 := mkLoc(tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vx), vv("ds"), vv("pan"), L.vcTick(vv("vc"), vv("tid")), vv("fs"))
							g0 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
							return tFalseRec(tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), l1, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g0)), hng)
						})
					})
				})
			}
		}
		mkNGKillUB := func(rhsFn func(func(string) proof.Term) proof.Term) tStepMinorHandler {
			return func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				rhs := rhsFn(vv)
				return tLam("hng", noGlob(rhs), func(hng proof.Term) proof.Term {
					return tLam("vx", valTy(), func(vx proof.Term) proof.Term {
						return tLam("_", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), rhs), mkSome(valTy(), vx)), func(proof.Term) proof.Term {
							l2 := mkLoc(tApps(tC("CoreGo.heapWrite"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), vv("dst"), vx), tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")), L.vcTick(tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid")), tApp(tC("CoreGo.LocalState.frames"), vv("l")))
							return tFalseRec(tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, vv("g"))), hng)
						})
					})
				})
			}
		}
		selE := func(vv func(string) proof.Term) proof.Term { return tApps(tC("CoreGo.Expr.selector"), vv("base"), vv("field")) }
		idxE := func(vv func(string) proof.Term) proof.Term { return tApps(tC("CoreGo.Expr.index"), vv("base"), vv("idxE")) }
		hs[73] = mkNGKillRun(selE, func(vv func(string) proof.Term) proof.Term {
			return mkCons(accTy(), mkAcc(vv("tid"), vv("addr"), tC("CoreGo.AccessKind.read"), vv("tm")), vv("psB"))
		})
		hs[74] = mkNGKillUB(selE)
		hs[75] = mkNGKillUB(selE)
		hs[80] = mkNGKillRun(idxE, func(vv func(string) proof.Term) proof.Term {
			return mkCons(accTy(), mkAcc(vv("tid"), vv("addr"), tC("CoreGo.AccessKind.read"), vv("tm")), vv("psI"))
		})
		hs[81] = mkNGKillUB(idxE)
		hs[82] = mkNGKillUB(idxE)
		hs[83] = mkNGKillUB(idxE)
		I.invAssignLocal = e.def("RB.inv_assign_local",
			tPis(stdGBnds(tBnd{"id", natTy()}, tBnd{"ty", tyTy()}, tBnd{"rhs", exprTy()}, tBnd{"val", valTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("id"), v("ty")), v("rhs"))
				return tArrs(noGlob(v("rhs")), tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("rhs")), mkSome(valTy(), v("val"))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
					tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), I.mkLocFree(tApps(tC("CoreGo.heapWrite"), v("lh"), v("id"), v("val")), L.vcTick(v("vc"), v("tid")), v("fs")), mkStdG(v))))
			}),
			tLams(stdGBnds(tBnd{"id", natTy()}, tBnd{"ty", tyTy()}, tBnd{"rhs", exprTy()}, tBnd{"val", valTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("id"), v("ty")), v("rhs"))
				return tLamPrems([]proof.Term{
					noGlob(v("rhs")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("rhs")), mkSome(valTy(), v("val"))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
				}, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(mot, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h[2]), h[0], v("val"), h[1])
				})
			}))
	}

	// 5. RB.inv_makeChan (general ps & gh)
	{
		mot := defMot("RB.mot_makeChan", 2, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
				1: func(la, _ []proof.Term) proof.Term {
					return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
						11: func(ra, _ []proof.Term) proof.Term {
							return rbLocUnpack(ll, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
								return rbGUnpack(gg, func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
									newCh := tApps(tC("CoreGo.ChanState.mk"), ra[1], mkBool(false), mkNil(chEntryTy()), L.emptyVC)
									return tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"),
										mkLoc(tApps(tC("CoreGo.heapWrite"), lh, la[0], tApp(tC("CoreGo.Val.chan"), na)), ds, pan, L.vcTick(vc, tt), fs),
										mkG(gh, ms, tApps(tC("CoreGo.chanWrite"), cs, na, newCh), av, ps, tApp(tC("Nat.succ"), na), obs)))
								})
							})
						},
					}, sa[1])
				},
			}, sa[0])
		})
		mc5 := e.def("RB.mc_case5",
			tPis([]tBnd{{"tid", natTy()}, {"id", natTy()}, {"rhs", exprTy()}, {"v", valTy()},
				{"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()},
				{"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())},
				{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()},
				{"ps", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}},
				func(w func(string) proof.Term) proof.Term {
					return tArr(mkEvalW(w("lh"), w("gh"), w("rhs"), mkSome(valTy(), w("v"))),
						tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
							11: func(ra, _ []proof.Term) proof.Term {
								newCh := tApps(tC("CoreGo.ChanState.mk"), ra[1], mkBool(false), mkNil(chEntryTy()), L.emptyVC)
								return tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs"))),
									mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), w("lh"), w("id"), tApp(tC("CoreGo.Val.chan"), w("na"))), w("ds"), w("pan"), L.vcTick(w("vc"), w("tid")), w("fs")), mkG(w("gh"), w("ms"), tApps(tC("CoreGo.chanWrite"), w("cs"), w("na"), newCh), w("av"), w("ps"), tApp(tC("Nat.succ"), w("na")), w("obs"))))
							},
						}, w("rhs")))
				}),
			tLams([]tBnd{{"tid", natTy()}, {"id", natTy()}, {"rhs", exprTy()}, {"v", valTy()},
				{"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()},
				{"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())},
				{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()},
				{"ps", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}},
				func(w func(string) proof.Term) proof.Term {
					return tLam("hEv", mkEvalW(w("lh"), w("gh"), w("rhs"), mkSome(valTy(), w("v"))), func(hEv proof.Term) proof.Term {
						return tApp(tExprCases(w("rhs"), func(rx proof.Term) proof.Term {
							return tArr(mkEvalW(w("lh"), w("gh"), rx, mkSome(valTy(), w("v"))),
								tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
									11: func(ra, _ []proof.Term) proof.Term {
										newCh := tApps(tC("CoreGo.ChanState.mk"), ra[1], mkBool(false), mkNil(chEntryTy()), L.emptyVC)
										return tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs"))),
											mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), w("lh"), w("id"), tApp(tC("CoreGo.Val.chan"), w("na"))), w("ds"), w("pan"), L.vcTick(w("vc"), w("tid")), w("fs")), mkG(w("gh"), w("ms"), tApps(tC("CoreGo.chanWrite"), w("cs"), w("na"), newCh), w("av"), w("ps"), tApp(tC("Nat.succ"), w("na")), w("obs"))))
									},
								}, rx))
						}, func(idx int, rx proof.Term, ra []proof.Term) proof.Term {
							return tLam("hev", mkEvalW(w("lh"), w("gh"), rx, mkSome(valTy(), w("v"))), func(hev proof.Term) proof.Term {
								if idx != 11 {
									return tTrueIntro()
								}
								newCh := tApps(tC("CoreGo.ChanState.mk"), ra[1], mkBool(false), mkNil(chEntryTy()), L.emptyVC)
								goal := tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs"))),
									mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), w("lh"), w("id"), tApp(tC("CoreGo.Val.chan"), w("na"))), w("ds"), w("pan"), L.vcTick(w("vc"), w("tid")), w("fs")), mkG(w("gh"), w("ms"), tApps(tC("CoreGo.chanWrite"), w("cs"), w("na"), newCh), w("av"), w("ps"), tApp(tC("Nat.succ"), w("na")), w("obs"))))
								return tFalseRec(goal, tEqSubst(optTy(valTy()), mkNone(valTy()), mkSome(valTy(), w("v")), func(o proof.Term) proof.Term { return isOptNone(valTy(), o) }, tTrueIntro(), tApps(I.evalToFn, w("lh"), w("gh"), rx, mkSome(valTy(), w("v")), hev)))
							})
						}), hEv)
					})
				}))
		mc6 := e.def("RB.mc_case6",
			tPis([]tBnd{{"tid", natTy()}, {"id", natTy()}, {"rhs", exprTy()}, {"l", locTy()}, {"g", gTy()}},
				func(w func(string) proof.Term) proof.Term {
					return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), w("rhs")),
						tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
							11: func(ra, _ []proof.Term) proof.Term {
								return rbLocUnpack(w("l"), func(lh, ds, pan, vc, fs proof.Term) proof.Term {
									return rbGUnpack(w("g"), func(gh, ms, cs, av, ps2, na, obs proof.Term) proof.Term {
										newCh := tApps(tC("CoreGo.ChanState.mk"), ra[1], mkBool(false), mkNil(chEntryTy()), L.emptyVC)
										return tEq(cfgTy(), tC("CoreGo.Config.ub"),
											mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), lh, w("id"), tApp(tC("CoreGo.Val.chan"), na)), ds, pan, L.vcTick(vc, w("tid")), fs), mkG(gh, ms, tApps(tC("CoreGo.chanWrite"), cs, na, newCh), av, ps2, tApp(tC("Nat.succ"), na), obs)))
									})
								})
							},
						}, w("rhs")))
				}),
			tLams([]tBnd{{"tid", natTy()}, {"id", natTy()}, {"rhs", exprTy()}, {"l", locTy()}, {"g", gTy()}},
				func(w func(string) proof.Term) proof.Term {
					return tLam("hR", tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), w("rhs")), func(hR proof.Term) proof.Term {
						return tApp(tExprCases(w("rhs"), func(rx proof.Term) proof.Term {
							return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), rx),
								tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
									11: func(ra, _ []proof.Term) proof.Term {
										return rbLocUnpack(w("l"), func(lh, ds, pan, vc, fs proof.Term) proof.Term {
											return rbGUnpack(w("g"), func(gh, ms, cs, av, ps2, na, obs proof.Term) proof.Term {
												newCh := tApps(tC("CoreGo.ChanState.mk"), ra[1], mkBool(false), mkNil(chEntryTy()), L.emptyVC)
												return tEq(cfgTy(), tC("CoreGo.Config.ub"),
													mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), lh, w("id"), tApp(tC("CoreGo.Val.chan"), na)), ds, pan, L.vcTick(vc, w("tid")), fs), mkG(gh, ms, tApps(tC("CoreGo.chanWrite"), cs, na, newCh), av, ps2, tApp(tC("Nat.succ"), na), obs)))
											})
										})
									},
								}, rx))
						}, func(idx int, rx proof.Term, ra []proof.Term) proof.Term {
							return tLam("hr", tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), rx), func(hr proof.Term) proof.Term {
								if idx != 11 {
									return tTrueIntro()
								}
								newCh := tApps(tC("CoreGo.ChanState.mk"), ra[1], mkBool(false), mkNil(chEntryTy()), L.emptyVC)
								goal := tEq(cfgTy(), tC("CoreGo.Config.ub"),
									mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), tApp(tC("CoreGo.LocalState.locals"), w("l")), w("id"), tApp(tC("CoreGo.Val.chan"), tApp(tC("CoreGo.GlobalState.nextAddr"), w("g")))), tApp(tC("CoreGo.LocalState.defers"), w("l")), tApp(tC("CoreGo.LocalState.panic"), w("l")), L.vcTick(tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid")), tApp(tC("CoreGo.LocalState.frames"), w("l"))), mkG(tApp(tC("CoreGo.GlobalState.heap"), w("g")), tApp(tC("CoreGo.GlobalState.mutexes"), w("g")), tApps(tC("CoreGo.chanWrite"), tApp(tC("CoreGo.GlobalState.chans"), w("g")), tApp(tC("CoreGo.GlobalState.nextAddr"), w("g")), newCh), tApp(tC("CoreGo.GlobalState.atomicVC"), w("g")), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("Nat.succ"), tApp(tC("CoreGo.GlobalState.nextAddr"), w("g"))), tApp(tC("CoreGo.GlobalState.obs"), w("g")))))
								return tFalseRec(goal, noHasRace(tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), rx, hr, tTrueIntro()))
							})
						}), hR)
					})
				}))
		hs := map[int]tStepMinorHandler{
			5: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tApps(mc5, vv("tid"), vv("id"), vv("rhs"), vv("v"), vv("lh"), vv("lh'"), vv("ds"), vv("pan"), vv("vc"), vv("vc'"), vv("fs"), vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("ps'"), vv("na"), vv("obs"), ps[2])
			},
			6: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tApps(mc6, vv("tid"), vv("id"), vv("rhs"), vv("l"), vv("g"), ps[0])
			},
			96: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				newCh := tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), mkNil(chEntryTy()), L.emptyVC)
				hvt := tEqSymm(vcTy(), L.vcTick(vv("vc"), vv("tid")), vv("vc'"), tApps(I.vcTickToFn, vv("vc"), vv("tid"), vv("vc'"), ps[0]))
				hcw := tEqSymm(chMapTy(), tApps(tC("CoreGo.chanWrite"), vv("cs"), vv("na"), newCh), vv("cs'"), tApps(I.cwToFn, vv("cs"), vv("na"), newCh, vv("cs'"), ps[1]))
				hhw := tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), tApp(tC("CoreGo.Val.chan"), vv("na"))), vv("lh'"), tApps(I.hwToFn, vv("lh"), vv("dst"), tApp(tC("CoreGo.Val.chan"), vv("na")), vv("lh'"), ps[2]))
				lh2 := tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), tApp(tC("CoreGo.Val.chan"), vv("na")))
				vc2 := L.vcTick(vv("vc"), vv("tid"))
				cs2 := tApps(tC("CoreGo.chanWrite"), vv("cs"), vv("na"), newCh)
				g1 := mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), tApp(tC("Nat.succ"), vv("na")), vv("obs"))
				return tEqTrans(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), g1),
					mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vv("vc'"), vv("fs")), g1),
					mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), cs2, vv("av"), vv("ps"), tApp(tC("Nat.succ"), vv("na")), vv("obs"))),
					tCong(heapTy(), cfgTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(hh, vv("ds"), vv("pan"), vv("vc'"), vv("fs")), g1) }), vv("lh'"), lh2, hhw),
					tEqTrans(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vv("vc'"), vv("fs")), g1),
						mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), g1),
						mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), cs2, vv("av"), vv("ps"), tApp(tC("Nat.succ"), vv("na")), vv("obs"))),
						tCong(vcTy(), cfgTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vx, vv("fs")), g1) }), vv("vc'"), vc2, hvt),
						tCong(chMapTy(), cfgTy(), tLam("cx", chMapTy(), func(cx proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), cx, vv("av"), vv("ps"), tApp(tC("Nat.succ"), vv("na")), vv("obs"))) }), vv("cs'"), cs2, hcw)))
			},
		}
		I.invMakeChan = e.def("RB.inv_makeChan",
			tPis(stdGBnds(tBnd{"id", natTy()}, tBnd{"ty", tyTy()}, tBnd{"elemTy", tyTy()}, tBnd{"cap", natTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("id"), v("ty")), tApps(tC("CoreGo.Expr.makeChan"), v("elemTy"), v("cap")))
				newCh := tApps(tC("CoreGo.ChanState.mk"), v("cap"), mkBool(false), mkNil(chEntryTy()), L.emptyVC)
				return tArr(mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
					tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
						I.mkLocFree(tApps(tC("CoreGo.heapWrite"), v("lh"), v("id"), tApp(tC("CoreGo.Val.chan"), v("na"))), L.vcTick(v("vc"), v("tid")), v("fs")),
						mkG(v("gh"), v("ms"), tApps(tC("CoreGo.chanWrite"), v("cs"), v("na"), newCh), v("av"), v("ps"), tApp(tC("Nat.succ"), v("na")), v("obs")))))
			}),
			tLams(stdGBnds(tBnd{"id", natTy()}, tBnd{"ty", tyTy()}, tBnd{"elemTy", tyTy()}, tBnd{"cap", natTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("id"), v("ty")), tApps(tC("CoreGo.Expr.makeChan"), v("elemTy"), v("cap")))
				return tLam("h", mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")), func(h proof.Term) proof.Term {
					return tStepRecRaw(mot, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h)
				})
			}))
	}

	// 6. RB.inv_allocStruct (tag 30, Step 99)
	{
		mot := defMot("RB.mot_allocStruct", 30, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return rbLocUnpack(ll, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
				return rbGUnpack(gg, func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
					return tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"),
						mkLoc(tApps(tC("CoreGo.heapWrite"), lh, sa[0], tApp(tC("CoreGo.Val.ptr"), na)), ds, pan, L.vcTick(vc, tt), fs),
						mkG(gh, ms, cs, av, ps, tApps(tC("Nat.add"), na, sa[1]), obs)))
				})
			})
		})
		hs := map[int]tStepMinorHandler{
			99: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				hvt := tEqSymm(vcTy(), L.vcTick(vv("vc"), vv("tid")), vv("vc'"), tApps(I.vcTickToFn, vv("vc"), vv("tid"), vv("vc'"), ps[0]))
				hna := tEqSymm(natTy(), tApps(tC("Nat.add"), vv("na"), vv("stride")), vv("na'"), tApps(I.natAddToFn, vv("na"), vv("stride"), vv("na'"), ps[1]))
				hhw := tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), tApp(tC("CoreGo.Val.ptr"), vv("na"))), vv("lh'"), tApps(I.hwToFn, vv("lh"), vv("dst"), tApp(tC("CoreGo.Val.ptr"), vv("na")), vv("lh'"), ps[2]))
				lh2 := tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), tApp(tC("CoreGo.Val.ptr"), vv("na")))
				vc2 := L.vcTick(vv("vc"), vv("tid"))
				na2 := tApps(tC("Nat.add"), vv("na"), vv("stride"))
				g1 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na'"), vv("obs"))
				return tEqTrans(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), g1),
					mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vv("vc'"), vv("fs")), g1),
					mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), na2, vv("obs"))),
					tCong(heapTy(), cfgTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(hh, vv("ds"), vv("pan"), vv("vc'"), vv("fs")), g1) }), vv("lh'"), lh2, hhw),
					tEqTrans(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vv("vc'"), vv("fs")), g1),
						mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), g1),
						mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), na2, vv("obs"))),
						tCong(vcTy(), cfgTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vx, vv("fs")), g1) }), vv("vc'"), vc2, hvt),
						tCong(natTy(), cfgTy(), tLam("nx", natTy(), func(nx proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), nx, vv("obs"))) }), vv("na'"), na2, hna)))
			},
		}
		I.invAllocStruct = e.def("RB.inv_allocStruct",
			tPis(stdGBnds(tBnd{"dst", natTy()}, tBnd{"stride", natTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.allocStruct"), v("dst"), v("stride"))
				return tArr(mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
					tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
						I.mkLocFree(tApps(tC("CoreGo.heapWrite"), v("lh"), v("dst"), tApp(tC("CoreGo.Val.ptr"), v("na"))), L.vcTick(v("vc"), v("tid")), v("fs")),
						mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), tApps(tC("Nat.add"), v("na"), v("stride")), v("obs")))))
			}),
			tLams(stdGBnds(tBnd{"dst", natTy()}, tBnd{"stride", natTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.allocStruct"), v("dst"), v("stride"))
				return tLam("h", mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")), func(h proof.Term) proof.Term {
					return tStepRecRaw(mot, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h)
				})
			}))
	}

	// 7. RB.inv_initMutex (tag 31, Steps 100, 112)
	{
		mot := defMot("RB.mot_initMutex", 31, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return rbLocUnpack(ll, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
				return rbGUnpack(gg, func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
					return tArr(noGlob(sa[0]),
						tPi("ba", natTy(), func(ba proof.Term) proof.Term {
							return tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, sa[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), ba))),
								tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh, ds, pan, L.vcTick(vc, tt), fs),
									mkG(tApps(tC("CoreGo.heapWrite"), gh, tApps(tC("Nat.add"), ba, sa[1]), tApp(tC("CoreGo.Val.mutex"), tApps(tC("Nat.add"), ba, sa[1]))),
										tApps(tC("CoreGo.mutexWrite"), ms, tApps(tC("Nat.add"), ba, sa[1]), tApp(tC("CoreGo.MutexState.unlocked"), L.emptyVC)),
										cs, av, ps, na, obs))))
						}))
				})
			})
		})
		hs := map[int]tStepMinorHandler{
			100: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLam("hng", noGlob(vv("base")), func(hng proof.Term) proof.Term {
					return tLam("ba", natTy(), func(ba proof.Term) proof.Term {
						return tLam("hev", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), ba))), func(hev proof.Term) proof.Term {
							hvt := tEqSymm(vcTy(), L.vcTick(vv("vc"), vv("tid")), vv("vc'"), tApps(I.vcTickToFn, vv("vc"), vv("tid"), vv("vc'"), ps[0]))
							hpse := noRaceId(vv("ps"), vv("vc'"), vv("tid"), vv("base"), vv("psB"), ps[1], hng)
							evB := tApps(I.evalToFn, vv("lh"), vv("gh"), vv("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), vv("bAddr"))), ps[2])
							eqBA := tApp(tApp(L.valPtrInj, vv("bAddr")), ba)
							eqBA = tApp(eqBA, tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.ptr"), vv("bAddr")), tApp(tC("CoreGo.Val.ptr"), ba),
								tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), vv("bAddr"))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), ba)), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), vv("bAddr"))), evB), hev)))
							eqAd := tEqTrans(natTy(), vv("addr"), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), tApps(tC("Nat.add"), ba, vv("field")),
								tEqSymm(natTy(), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), vv("addr"), tApps(I.natAddToFn, vv("bAddr"), vv("field"), vv("addr"), ps[3])),
								tCong(natTy(), natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tApps(tC("Nat.add"), x, vv("field")) }), vv("bAddr"), ba, eqBA))
							ad2 := tApps(tC("Nat.add"), ba, vv("field"))
							gh2 := tApps(tC("CoreGo.heapWrite"), vv("gh"), ad2, tApp(tC("CoreGo.Val.mutex"), ad2))
							ms2 := tApps(tC("CoreGo.mutexWrite"), vv("ms"), ad2, tApp(tC("CoreGo.MutexState.unlocked"), L.emptyVC))
							hgh := tEqTrans(heapTy(), vv("gh'"), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("addr"), tApp(tC("CoreGo.Val.mutex"), vv("addr"))), gh2,
								tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("addr"), tApp(tC("CoreGo.Val.mutex"), vv("addr"))), vv("gh'"), tApps(I.hwToFn, vv("gh"), vv("addr"), tApp(tC("CoreGo.Val.mutex"), vv("addr")), vv("gh'"), ps[4])),
								tCong(natTy(), heapTy(), tLam("ax", natTy(), func(ax proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("gh"), ax, tApp(tC("CoreGo.Val.mutex"), ax)) }), vv("addr"), ad2, eqAd))
							hms := tEqTrans(muMapTy(), vv("ms'"), tApps(tC("CoreGo.mutexWrite"), vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.unlocked"), L.emptyVC)), ms2,
								tEqSymm(muMapTy(), tApps(tC("CoreGo.mutexWrite"), vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.unlocked"), L.emptyVC)), vv("ms'"), tApps(I.mwToFn, vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.unlocked"), L.emptyVC), vv("ms'"), ps[5])),
								tCong(natTy(), muMapTy(), tLam("ax", natTy(), func(ax proof.Term) proof.Term { return tApps(tC("CoreGo.mutexWrite"), vv("ms"), ax, tApp(tC("CoreGo.MutexState.unlocked"), L.emptyVC)) }), vv("addr"), ad2, eqAd))
							vc2 := L.vcTick(vv("vc"), vv("tid"))
							s1 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh'"), vv("ms'"), vv("cs"), vv("av"), vv("psB"), vv("na"), vv("obs")))
							s2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh'"), vv("ms'"), vv("cs"), vv("av"), vv("psB"), vv("na"), vv("obs")))
							s3 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(gh2, vv("ms'"), vv("cs"), vv("av"), vv("psB"), vv("na"), vv("obs")))
							s4 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(gh2, ms2, vv("cs"), vv("av"), vv("psB"), vv("na"), vv("obs")))
							s5 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(gh2, ms2, vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")))
							return tEqTrans(cfgTy(), s1, s2, s5,
								tCong(vcTy(), cfgTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), x, vv("fs")), mkG(vv("gh'"), vv("ms'"), vv("cs"), vv("av"), vv("psB"), vv("na"), vv("obs"))) }), vv("vc'"), vc2, hvt),
								tEqTrans(cfgTy(), s2, s3, s5,
									tCong(heapTy(), cfgTy(), tLam("x", heapTy(), func(x proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(x, vv("ms'"), vv("cs"), vv("av"), vv("psB"), vv("na"), vv("obs"))) }), vv("gh'"), gh2, hgh),
									tEqTrans(cfgTy(), s3, s4, s5,
										tCong(muMapTy(), cfgTy(), tLam("x", muMapTy(), func(x proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(gh2, x, vv("cs"), vv("av"), vv("psB"), vv("na"), vv("obs"))) }), vv("ms'"), ms2, hms),
										tCong(listTy(accTy()), cfgTy(), tLam("x", listTy(accTy()), func(x proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(gh2, ms2, vv("cs"), vv("av"), x, vv("na"), vv("obs"))) }), vv("psB"), vv("ps"), hpse))))
						})
					})
				})
			},
			112: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLam("hng", noGlob(vv("base")), func(hng proof.Term) proof.Term {
					return tLam("ba", natTy(), func(ba proof.Term) proof.Term {
						return tLam("_", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), ba))), func(proof.Term) proof.Term {
							ad2 := tApps(tC("Nat.add"), ba, vv("field"))
							goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")), L.vcTick(tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid")), tApp(tC("CoreGo.LocalState.frames"), vv("l"))),
								mkG(tApps(tC("CoreGo.heapWrite"), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), ad2, tApp(tC("CoreGo.Val.mutex"), ad2)), tApps(tC("CoreGo.mutexWrite"), tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), ad2, tApp(tC("CoreGo.MutexState.unlocked"), L.emptyVC)), tApp(tC("CoreGo.GlobalState.chans"), vv("g")), tApp(tC("CoreGo.GlobalState.atomicVC"), vv("g")), tApp(tC("CoreGo.GlobalState.pending"), vv("g")), tApp(tC("CoreGo.GlobalState.nextAddr"), vv("g")), tApp(tC("CoreGo.GlobalState.obs"), vv("g")))))
							return tFalseRec(goal, noHasRace(tApp(tC("CoreGo.GlobalState.pending"), vv("g")), tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid"), vv("base"), ps[0], hng))
						})
					})
				})
			},
		}
		I.invInitMutex = e.def("RB.inv_initMutex",
			tPis(stdGBnds(tBnd{"base", exprTy()}, tBnd{"field", natTy()}, tBnd{"ba", natTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.initMutex"), v("base"), v("field"))
				ad2 := tApps(tC("Nat.add"), v("ba"), v("field"))
				return tArrs(noGlob(v("base")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("ba")))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
					tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), I.mkLocFree(v("lh"), L.vcTick(v("vc"), v("tid")), v("fs")),
						mkG(tApps(tC("CoreGo.heapWrite"), v("gh"), ad2, tApp(tC("CoreGo.Val.mutex"), ad2)),
							tApps(tC("CoreGo.mutexWrite"), v("ms"), ad2, tApp(tC("CoreGo.MutexState.unlocked"), L.emptyVC)),
							v("cs"), v("av"), v("ps"), v("na"), v("obs")))))
			}),
			tLams(stdGBnds(tBnd{"base", exprTy()}, tBnd{"field", natTy()}, tBnd{"ba", natTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.initMutex"), v("base"), v("field"))
				return tLamPrems([]proof.Term{
					noGlob(v("base")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("ba")))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
				}, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(mot, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h[2]), h[0], v("ba"), h[1])
				})
			}))
	}

	// 8. RB.inv_makeSlice (specialized for len = 4, elemTy = int64, zv = vi0; Steps 101, 113, 114)
	{
		intTy := tApps(tC("CoreGo.Type.int"), tC("CoreGo.BitWidth.w64"), mkBool(true))
		mot := defMot("RB.mot_makeSlice4", 32, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return rbLocUnpack(ll, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
				return rbGUnpack(gg, func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
					base := tApp(tC("Nat.succ"), na)
					gh1 := tApps(tC("CoreGo.heapWrite"), gh, na, L.vi4)
					gh2 := tApps(tC("CoreGo.initSliceHeap"), gh1, base, L.nat4, L.vi0)
					return tArrs(
						noGlob(sa[1]),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, sa[1]), mkSome(valTy(), L.vi4)),
						tEq(tyTy(), sa[2], intTy),
						tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"),
							mkLoc(tApps(tC("CoreGo.heapWrite"), lh, sa[0], tApp(tC("CoreGo.Val.ptr"), base)), ds, pan, L.vcTick(vc, tt), fs),
							mkG(gh2, ms, cs, av, ps, tApps(tC("Nat.add"), base, L.nat4), obs))))
				})
			})
		})
		hs := map[int]tStepMinorHandler{
			101: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLamPrems([]proof.Term{
					noGlob(vv("lenE")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("lenE")), mkSome(valTy(), L.vi4)),
					tEq(tyTy(), vv("elemTy"), intTy),
				}, func(h []proof.Term) proof.Term {
					hng, hev, hty := h[0], h[1], h[2]
					hvt := tEqSymm(vcTy(), L.vcTick(vv("vc"), vv("tid")), vv("vc'"), tApps(I.vcTickToFn, vv("vc"), vv("tid"), vv("vc'"), ps[0]))
					hpse := noRaceId(vv("ps"), vv("vc'"), vv("tid"), vv("lenE"), vv("psL"), ps[1], hng)
					ev := tApps(I.evalToFn, vv("lh"), vv("gh"), vv("lenE"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), vv("bv"), vv("s"))), ps[2])
					eqV := tApps(L.optValSomeInj, tApps(tC("CoreGo.Val.int"), vv("bv"), vv("s")), L.vi4,
						tEqTrans(optTy(valTy()), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), vv("bv"), vv("s"))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("lenE")), mkSome(valTy(), L.vi4), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("lenE")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), vv("bv"), vv("s"))), ev), hev))
					eqBV := tApps(L.valIntInjBV, vv("bv"), vv("s"), L.bv4, mkBool(true), eqV)
					eqLen := tEqTrans(natTy(), vv("len"), tApp(tC("CoreGo.bvToNat"), vv("bv")), L.nat4,
						tEqSymm(natTy(), tApp(tC("CoreGo.bvToNat"), vv("bv")), vv("len"), tApps(I.bvToNatToFn, vv("bv"), vv("len"), ps[4])),
						tEqTrans(natTy(), tApp(tC("CoreGo.bvToNat"), vv("bv")), tApp(tC("CoreGo.bvToNat"), L.bv4), L.nat4, tCong(bvTy(), natTy(), tC("CoreGo.bvToNat"), vv("bv"), L.bv4, eqBV), L.bv4ToNat))
					eqLBV := tEqTrans(bvTy(), vv("lenBV"), tApps(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64"), vv("len")), L.bv4,
						tEqSymm(bvTy(), tApps(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64"), vv("len")), vv("lenBV"), ps[5]),
						tEqTrans(bvTy(), tApps(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64"), vv("len")), tApps(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64"), L.nat4), L.bv4,
							tCong(natTy(), bvTy(), tApp(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64")), vv("len"), L.nat4, eqLen), L.nat4ToBV))
					eqZV := tEqTrans(valTy(), vv("zv"), tApp(tC("CoreGo.zeroVal"), vv("elemTy")), L.vi0,
						tEqSymm(valTy(), tApp(tC("CoreGo.zeroVal"), vv("elemTy")), vv("zv"), tApps(I.zeroValToFn, vv("elemTy"), vv("zv"), ps[6])),
						tCong(tyTy(), valTy(), tC("CoreGo.zeroVal"), vv("elemTy"), intTy, hty))
					base := tApp(tC("Nat.succ"), vv("na"))
					gh1T := tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("na"), L.vi4)
					gh2T := tApps(tC("CoreGo.initSliceHeap"), gh1T, base, L.nat4, L.vi0)
					hgh1 := tEqTrans(heapTy(), vv("gh1"), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("na"), tApps(tC("CoreGo.Val.int"), vv("lenBV"), mkBool(true))), gh1T,
						tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("na"), tApps(tC("CoreGo.Val.int"), vv("lenBV"), mkBool(true))), vv("gh1"), tApps(I.hwToFn, vv("gh"), vv("na"), tApps(tC("CoreGo.Val.int"), vv("lenBV"), mkBool(true)), vv("gh1"), ps[7])),
						tCong(bvTy(), heapTy(), tLam("b", bvTy(), func(b proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("na"), tApps(tC("CoreGo.Val.int"), b, mkBool(true))) }), vv("lenBV"), L.bv4, eqLBV))
					hgh2 := tEqTrans(heapTy(), vv("gh'"), tApps(tC("CoreGo.initSliceHeap"), vv("gh1"), base, vv("len"), vv("zv")), gh2T,
						tEqSymm(heapTy(), tApps(tC("CoreGo.initSliceHeap"), vv("gh1"), base, vv("len"), vv("zv")), vv("gh'"), tApps(I.initSliceToFn, vv("gh1"), base, vv("len"), vv("zv"), vv("gh'"), ps[8])),
						tEqTrans(heapTy(), tApps(tC("CoreGo.initSliceHeap"), vv("gh1"), base, vv("len"), vv("zv")), tApps(tC("CoreGo.initSliceHeap"), gh1T, base, vv("len"), vv("zv")), gh2T,
							tCong(heapTy(), heapTy(), tLam("h", heapTy(), func(h proof.Term) proof.Term { return tApps(tC("CoreGo.initSliceHeap"), h, base, vv("len"), vv("zv")) }), vv("gh1"), gh1T, hgh1),
							tEqTrans(heapTy(), tApps(tC("CoreGo.initSliceHeap"), gh1T, base, vv("len"), vv("zv")), tApps(tC("CoreGo.initSliceHeap"), gh1T, base, L.nat4, vv("zv")), gh2T,
								tCong(natTy(), heapTy(), tLam("l", natTy(), func(l proof.Term) proof.Term { return tApps(tC("CoreGo.initSliceHeap"), gh1T, base, l, vv("zv")) }), vv("len"), L.nat4, eqLen),
								tCong(valTy(), heapTy(), tLam("z", valTy(), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.initSliceHeap"), gh1T, base, L.nat4, z) }), vv("zv"), L.vi0, eqZV))))
					hna := tEqTrans(natTy(), vv("na'"), tApps(tC("Nat.add"), base, vv("len")), tApps(tC("Nat.add"), base, L.nat4),
						tEqSymm(natTy(), tApps(tC("Nat.add"), base, vv("len")), vv("na'"), tApps(I.natAddToFn, base, vv("len"), vv("na'"), ps[9])),
						tCong(natTy(), natTy(), tApp(tC("Nat.add"), base), vv("len"), L.nat4, eqLen))
					hhw := tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), tApp(tC("CoreGo.Val.ptr"), base)), vv("lh'"), tApps(I.hwToFn, vv("lh"), vv("dst"), tApp(tC("CoreGo.Val.ptr"), base), vv("lh'"), ps[10]))
					lh2 := tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), tApp(tC("CoreGo.Val.ptr"), base))
					vc2 := L.vcTick(vv("vc"), vv("tid"))
					na2 := tApps(tC("Nat.add"), base, L.nat4)
					cA := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh'"), vv("ms"), vv("cs"), vv("av"), vv("psL"), vv("na'"), vv("obs")))
					cB := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh'"), vv("ms"), vv("cs"), vv("av"), vv("psL"), vv("na'"), vv("obs")))
					cC := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(gh2T, vv("ms"), vv("cs"), vv("av"), vv("ps"), na2, vv("obs")))
					eqL := tEqTrans(locTy(), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(lh2, vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")),
						tCong(heapTy(), locTy(), tLam("h", heapTy(), func(h proof.Term) proof.Term { return mkLoc(h, vv("ds"), vv("pan"), vv("vc'"), vv("fs")) }), vv("lh'"), lh2, hhw),
						tCong(vcTy(), locTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return mkLoc(lh2, vv("ds"), vv("pan"), x, vv("fs")) }), vv("vc'"), vc2, hvt))
					eqG := tEqTrans(gTy(), mkG(vv("gh'"), vv("ms"), vv("cs"), vv("av"), vv("psL"), vv("na'"), vv("obs")), mkG(gh2T, vv("ms"), vv("cs"), vv("av"), vv("psL"), vv("na'"), vv("obs")), mkG(gh2T, vv("ms"), vv("cs"), vv("av"), vv("ps"), na2, vv("obs")),
						tCong(heapTy(), gTy(), tLam("h", heapTy(), func(h proof.Term) proof.Term { return mkG(h, vv("ms"), vv("cs"), vv("av"), vv("psL"), vv("na'"), vv("obs")) }), vv("gh'"), gh2T, hgh2),
						tEqTrans(gTy(), mkG(gh2T, vv("ms"), vv("cs"), vv("av"), vv("psL"), vv("na'"), vv("obs")), mkG(gh2T, vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na'"), vv("obs")), mkG(gh2T, vv("ms"), vv("cs"), vv("av"), vv("ps"), na2, vv("obs")),
							tCong(listTy(accTy()), gTy(), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return mkG(gh2T, vv("ms"), vv("cs"), vv("av"), p0, vv("na'"), vv("obs")) }), vv("psL"), vv("ps"), hpse),
							tCong(natTy(), gTy(), tLam("n0", natTy(), func(n0 proof.Term) proof.Term { return mkG(gh2T, vv("ms"), vv("cs"), vv("av"), vv("ps"), n0, vv("obs")) }), vv("na'"), na2, hna)))
					return tEqTrans(cfgTy(), cA, cB, cC,
						tCong(locTy(), cfgTy(), tLam("l0", locTy(), func(l0 proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), l0, mkG(vv("gh'"), vv("ms"), vv("cs"), vv("av"), vv("psL"), vv("na'"), vv("obs"))) }), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), eqL),
						tCong(gTy(), cfgTy(), tLam("g0", gTy(), func(g0 proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), g0) }), mkG(vv("gh'"), vv("ms"), vv("cs"), vv("av"), vv("psL"), vv("na'"), vv("obs")), mkG(gh2T, vv("ms"), vv("cs"), vv("av"), vv("ps"), na2, vv("obs")), eqG))
				})
			},
			113: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLamPrems([]proof.Term{
					noGlob(vv("lenE")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("lenE")), mkSome(valTy(), L.vi4)),
					tEq(tyTy(), vv("elemTy"), intTy),
				}, func(h []proof.Term) proof.Term {
					base := tApp(tC("Nat.succ"), vv("na"))
					gh1 := tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("na"), L.vi4)
					gh2 := tApps(tC("CoreGo.initSliceHeap"), gh1, base, L.nat4, L.vi0)
					goal := tEq(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.panic"), tApp(tC("CoreGo.Expr.lit"), tApp(tC("CoreGo.Lit.string"), L.nat0))), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psL"), vv("na"), vv("obs"))),
						mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), tApp(tC("CoreGo.Val.ptr"), base)), vv("ds"), vv("pan"), L.vcTick(vv("vc"), vv("tid")), vv("fs")), mkG(gh2, vv("ms"), vv("cs"), vv("av"), vv("ps"), tApps(tC("Nat.add"), base, L.nat4), vv("obs"))))
					ev := tApps(I.evalToFn, vv("lh"), vv("gh"), vv("lenE"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), vv("bv"), mkBool(true))), ps[2])
					eqV := tApps(L.optValSomeInj, tApps(tC("CoreGo.Val.int"), vv("bv"), mkBool(true)), L.vi4,
						tEqTrans(optTy(valTy()), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), vv("bv"), mkBool(true))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("lenE")), mkSome(valTy(), L.vi4), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("lenE")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), vv("bv"), mkBool(true))), ev), h[1]))
					eqBV := tApps(L.valIntInjBV, vv("bv"), mkBool(true), L.bv4, mkBool(true), eqV)
					hF := tEqTrans(boolTy(), mkBool(false), tApp(tC("CoreGo.bitsSign"), tApp(tC("CoreGo.BitVec.bits"), vv("bv"))), mkBool(true),
						tEqSymm(boolTy(), tApp(tC("CoreGo.bitsSign"), tApp(tC("CoreGo.BitVec.bits"), vv("bv"))), mkBool(false),
							tEqTrans(boolTy(), tApp(tC("CoreGo.bitsSign"), tApp(tC("CoreGo.BitVec.bits"), vv("bv"))), tApp(tC("CoreGo.bitsSign"), tApp(tC("CoreGo.BitVec.bits"), L.bv4)), mkBool(false),
								tCong(bvTy(), boolTy(), tLam("b", bvTy(), func(b proof.Term) proof.Term { return tApp(tC("CoreGo.bitsSign"), tApp(tC("CoreGo.BitVec.bits"), b)) }), vv("bv"), L.bv4, eqBV), L.bv4SignF)),
						ps[3])
					return tFalseRec(goal, tApp(L.eqBoolFNeT, hF))
				})
			},
			114: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLamPrems([]proof.Term{
					noGlob(vv("lenE")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("lenE")), mkSome(valTy(), L.vi4)),
					tEq(tyTy(), vv("elemTy"), intTy),
				}, func(h []proof.Term) proof.Term {
					base := tApp(tC("Nat.succ"), tApp(tC("CoreGo.GlobalState.nextAddr"), vv("g")))
					gh1 := tApps(tC("CoreGo.heapWrite"), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), tApp(tC("CoreGo.GlobalState.nextAddr"), vv("g")), L.vi4)
					gh2 := tApps(tC("CoreGo.initSliceHeap"), gh1, base, L.nat4, L.vi0)
					goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), vv("dst"), tApp(tC("CoreGo.Val.ptr"), base)), tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")), L.vcTick(tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid")), tApp(tC("CoreGo.LocalState.frames"), vv("l"))), mkG(gh2, tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), tApp(tC("CoreGo.GlobalState.chans"), vv("g")), tApp(tC("CoreGo.GlobalState.atomicVC"), vv("g")), tApp(tC("CoreGo.GlobalState.pending"), vv("g")), tApps(tC("Nat.add"), base, L.nat4), tApp(tC("CoreGo.GlobalState.obs"), vv("g")))))
					return tFalseRec(goal, noHasRace(tApp(tC("CoreGo.GlobalState.pending"), vv("g")), tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid"), vv("lenE"), ps[0], h[0]))
				})
			},
		}
		I.invMakeSlice = e.def("RB.inv_makeSlice4",
			tPis(stdGBnds(tBnd{"dst", natTy()}, tBnd{"lenE", exprTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.makeSlice"), v("dst"), v("lenE"), intTy)
				base := tApp(tC("Nat.succ"), v("na"))
				gh1 := tApps(tC("CoreGo.heapWrite"), v("gh"), v("na"), L.vi4)
				gh2 := tApps(tC("CoreGo.initSliceHeap"), gh1, base, L.nat4, L.vi0)
				return tArrs(noGlob(v("lenE")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("lenE")), mkSome(valTy(), L.vi4)),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
					tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
						I.mkLocFree(tApps(tC("CoreGo.heapWrite"), v("lh"), v("dst"), tApp(tC("CoreGo.Val.ptr"), base)), L.vcTick(v("vc"), v("tid")), v("fs")),
						mkG(gh2, v("ms"), v("cs"), v("av"), v("ps"), tApps(tC("Nat.add"), base, L.nat4), v("obs")))))
			}),
			tLams(stdGBnds(tBnd{"dst", natTy()}, tBnd{"lenE", exprTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.makeSlice"), v("dst"), v("lenE"), intTy)
				return tLamPrems([]proof.Term{
					noGlob(v("lenE")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("lenE")), mkSome(valTy(), L.vi4)),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
				}, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(mot, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h[2]), h[0], h[1], tRefl(tyTy(), intTy))
				})
			}))
	}

	// 9. RB.inv_len (Steps 102, 103, 115; for non-nil slice at ptr (succ prev) with gh[prev] = val)
	{
		mot := defMot("RB.mot_len", 33, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return rbLocUnpack(ll, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
				return rbGUnpack(gg, func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
					return tPis([]tBnd{{"bp", natTy()}, {"val", valTy()}}, func(w func(string) proof.Term) proof.Term {
						return tArrs(noGlob(sa[1]),
							tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, sa[1]), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), w("bp"))))),
							tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), gh, w("bp")), mkSome(valTy(), w("val"))),
							tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), lh, sa[0], w("val")), ds, pan, L.vcTick(vc, tt), fs), gg)))
					})
				})
			})
		})
		hs := map[int]tStepMinorHandler{
			102: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLams([]tBnd{{"bp", natTy()}, {"val2", valTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						noGlob(vv("sliceE")),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("sliceE")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), w("bp"))))),
						tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), vv("gh"), w("bp")), mkSome(valTy(), w("val2"))),
					}, func(h []proof.Term) proof.Term {
						hvt := tEqSymm(vcTy(), L.vcTick(vv("vc"), vv("tid")), vv("vc'"), tApps(I.vcTickToFn, vv("vc"), vv("tid"), vv("vc'"), ps[0]))
						hpse := noRaceId(vv("ps"), vv("vc'"), vv("tid"), vv("sliceE"), vv("psS"), ps[1], h[0])
						ev := tApps(I.evalToFn, vv("lh"), vv("gh"), vv("sliceE"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), vv("basePrev")))), ps[2])
						eqPtr := tApps(L.valPtrInj, tApp(tC("Nat.succ"), vv("basePrev")), tApp(tC("Nat.succ"), w("bp")),
							tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), vv("basePrev"))), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), w("bp"))),
								tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), vv("basePrev")))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("sliceE")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), w("bp")))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("sliceE")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), vv("basePrev")))), ev), h[1])))
						eqBP := tApps(L.natSuccInj, vv("basePrev"), w("bp"), eqPtr)
						hl := tApps(I.hlToFn, vv("gh"), vv("basePrev"), mkSome(valTy(), vv("val")), ps[3])
						eqVal := tApps(L.optValSomeInj, vv("val"), w("val2"),
							tEqTrans(optTy(valTy()), mkSome(valTy(), vv("val")), tApps(tC("CoreGo.heapLookup"), vv("gh"), w("bp")), mkSome(valTy(), w("val2")),
								tEqSymm(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), vv("gh"), w("bp")), mkSome(valTy(), vv("val")),
									tEqSubst(natTy(), vv("basePrev"), w("bp"), func(b proof.Term) proof.Term { return tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), vv("gh"), b), mkSome(valTy(), vv("val"))) }, hl, eqBP)), h[2]))
						lh2 := tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), w("val2"))
						hhw := tEqTrans(heapTy(), vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vv("val")), lh2,
							tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vv("val")), vv("lh'"), tApps(I.hwToFn, vv("lh"), vv("dst"), vv("val"), vv("lh'"), ps[4])),
							tCong(valTy(), heapTy(), tLam("v0", valTy(), func(v0 proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), v0) }), vv("val"), w("val2"), eqVal))
						vc2 := L.vcTick(vv("vc"), vv("tid"))
						g0 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
						g1 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psS"), vv("na"), vv("obs"))
						return tEqTrans(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), g1),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), g1),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), g0),
							tCong(locTy(), cfgTy(), tLam("l0", locTy(), func(l0 proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), l0, g1) }),
								mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")),
								tEqTrans(locTy(), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(lh2, vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")),
									tCong(heapTy(), locTy(), tLam("h0", heapTy(), func(h0 proof.Term) proof.Term { return mkLoc(h0, vv("ds"), vv("pan"), vv("vc'"), vv("fs")) }), vv("lh'"), lh2, hhw),
									tCong(vcTy(), locTy(), tLam("v0", vcTy(), func(v0 proof.Term) proof.Term { return mkLoc(lh2, vv("ds"), vv("pan"), v0, vv("fs")) }), vv("vc'"), vc2, hvt))),
							tCong(listTy(accTy()), cfgTy(), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), p0, vv("na"), vv("obs"))) }), vv("psS"), vv("ps"), hpse))
					})
				})
			},
			103: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLams([]tBnd{{"bp", natTy()}, {"val2", valTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						noGlob(vv("sliceE")),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("sliceE")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), w("bp"))))),
						tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), vv("gh"), w("bp")), mkSome(valTy(), w("val2"))),
					}, func(h []proof.Term) proof.Term {
						ev := tApps(I.evalToFn, vv("lh"), vv("gh"), vv("sliceE"), mkSome(valTy(), tC("CoreGo.Val.nil")), ps[2])
						eqPN := tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), w("bp"))), tC("CoreGo.Val.nil"),
							tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), w("bp")))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("sliceE")), mkSome(valTy(), tC("CoreGo.Val.nil")), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("sliceE")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), w("bp")))), h[1]), ev))
						goal := tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psS"), vv("na"), vv("obs"))),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), w("val2")), vv("ds"), vv("pan"), L.vcTick(vv("vc"), vv("tid")), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))))
						return tFalseRec(goal, tApps(L.valPtrNeNil, tApp(tC("Nat.succ"), w("bp")), eqPN))
					})
				})
			},
			115: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLams([]tBnd{{"bp", natTy()}, {"val2", valTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						noGlob(vv("sliceE")),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("sliceE")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), w("bp"))))),
						tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), w("bp")), mkSome(valTy(), w("val2"))),
					}, func(h []proof.Term) proof.Term {
						goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), vv("dst"), w("val2")), tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")), L.vcTick(tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid")), tApp(tC("CoreGo.LocalState.frames"), vv("l"))), vv("g")))
						return tFalseRec(goal, noHasRace(tApp(tC("CoreGo.GlobalState.pending"), vv("g")), tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid"), vv("sliceE"), ps[0], h[0]))
					})
				})
			},
		}
		I.invLen = e.def("RB.inv_len",
			tPis(stdGBnds(tBnd{"dst", natTy()}, tBnd{"sliceE", exprTy()}, tBnd{"bp", natTy()}, tBnd{"val", valTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.len"), v("dst"), v("sliceE"))
				return tArrs(noGlob(v("sliceE")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("sliceE")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), v("bp"))))),
					tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), v("gh"), v("bp")), mkSome(valTy(), v("val"))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
					tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), I.mkLocFree(tApps(tC("CoreGo.heapWrite"), v("lh"), v("dst"), v("val")), L.vcTick(v("vc"), v("tid")), v("fs")), mkStdG(v))))
			}),
			tLams(stdGBnds(tBnd{"dst", natTy()}, tBnd{"sliceE", exprTy()}, tBnd{"bp", natTy()}, tBnd{"val", valTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.len"), v("dst"), v("sliceE"))
				return tLamPrems([]proof.Term{
					noGlob(v("sliceE")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("sliceE")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), v("bp"))))),
					tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), v("gh"), v("bp")), mkSome(valTy(), v("val"))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
				}, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(mot, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h[3]), v("bp"), v("val"), h[0], h[1], h[2])
				})
			}))
	}

	// 10. RB.inv_lock (tag 16, Step 28)
	{
		mot := defMot("RB.mot_lock", 16, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return rbLocUnpack(ll, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
				return rbGUnpack(gg, func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
					return tPis([]tBnd{{"addr", natTy()}, {"relVC", vcTy()}}, func(w func(string) proof.Term) proof.Term {
						return tArrs(
							tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, sa[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), w("addr")))),
							tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), ms, w("addr")), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), w("relVC")))),
							tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh, ds, pan, L.vcTick(L.vcJoin(vc, w("relVC")), tt), fs),
								mkG(gh, tApps(tC("CoreGo.mutexWrite"), ms, w("addr"), tApp(tC("CoreGo.MutexState.locked"), tt)), cs, av, ps, na, obs))))
					})
				})
			})
		})
		hs := map[int]tStepMinorHandler{
			28: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLams([]tBnd{{"ad2", natTy()}, {"rv2", vcTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("muE")), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), w("ad2")))),
						tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), vv("ms"), w("ad2")), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), w("rv2")))),
					}, func(h []proof.Term) proof.Term {
						ev := tApps(I.evalToFn, vv("lh"), vv("gh"), vv("muE"), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), vv("addr"))), ps[0])
						eqA := tApps(L.valMuInj, vv("addr"), w("ad2"), tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.mutex"), vv("addr")), tApp(tC("CoreGo.Val.mutex"), w("ad2")),
							tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), vv("addr"))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("muE")), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), w("ad2"))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("muE")), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), vv("addr"))), ev), h[0])))
						ml := tApps(I.mlToFn, vv("ms"), vv("addr"), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC"))), ps[1])
						eqRV := tApps(L.muUnlkInj, vv("relVC"), w("rv2"), tApps(L.eqOptMuSomeInj, tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC")), tApp(tC("CoreGo.MutexState.unlocked"), w("rv2")),
							tEqTrans(optTy(muTy()), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC"))), tApps(tC("CoreGo.mutexLookup"), vv("ms"), w("ad2")), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), w("rv2"))),
								tEqSymm(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), vv("ms"), w("ad2")), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC"))),
									tEqSubst(natTy(), vv("addr"), w("ad2"), func(a proof.Term) proof.Term { return tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), vv("ms"), a), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC")))) }, ml, eqA)), h[1])))
						eqJ := tEqTrans(vcTy(), vv("vcJ"), L.vcJoin(vv("vc"), vv("relVC")), L.vcJoin(vv("vc"), w("rv2")),
							tEqSymm(vcTy(), L.vcJoin(vv("vc"), vv("relVC")), vv("vcJ"), tApps(I.vcJoinToFn, vv("vc"), vv("relVC"), vv("vcJ"), ps[2])),
							tCong(vcTy(), vcTy(), tApp(tC("CoreGo.vcJoin"), vv("vc")), vv("relVC"), w("rv2"), eqRV))
						vc2 := L.vcTick(L.vcJoin(vv("vc"), w("rv2")), vv("tid"))
						hvt := tEqTrans(vcTy(), vv("vc'"), L.vcTick(vv("vcJ"), vv("tid")), vc2,
							tEqSymm(vcTy(), L.vcTick(vv("vcJ"), vv("tid")), vv("vc'"), tApps(I.vcTickToFn, vv("vcJ"), vv("tid"), vv("vc'"), ps[3])),
							tCong(vcTy(), vcTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return L.vcTick(x, vv("tid")) }), vv("vcJ"), L.vcJoin(vv("vc"), w("rv2")), eqJ))
						ms2 := tApps(tC("CoreGo.mutexWrite"), vv("ms"), w("ad2"), tApp(tC("CoreGo.MutexState.locked"), vv("tid")))
						hms := tEqTrans(muMapTy(), vv("ms'"), tApps(tC("CoreGo.mutexWrite"), vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.locked"), vv("tid"))), ms2,
							tEqSymm(muMapTy(), tApps(tC("CoreGo.mutexWrite"), vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.locked"), vv("tid"))), vv("ms'"), tApps(I.mwToFn, vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.locked"), vv("tid")), vv("ms'"), ps[4])),
							tCong(natTy(), muMapTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return tApps(tC("CoreGo.mutexWrite"), vv("ms"), a, tApp(tC("CoreGo.MutexState.locked"), vv("tid"))) }), vv("addr"), w("ad2"), eqA))
						return tEqTrans(cfgTy(),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms'"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms'"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), ms2, vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))),
							tCong(vcTy(), cfgTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), x, vv("fs")), mkG(vv("gh"), vv("ms'"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))) }), vv("vc'"), vc2, hvt),
							tCong(muMapTy(), cfgTy(), tLam("m", muMapTy(), func(m proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), m, vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))) }), vv("ms'"), ms2, hms))
					})
				})
			},
		}
		I.invLock = e.def("RB.inv_lock",
			tPis(stdGBnds(tBnd{"muE", exprTy()}, tBnd{"addr", natTy()}, tBnd{"relVC", vcTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApp(tC("CoreGo.Stmt.lock"), v("muE"))
				return tArrs(
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("muE")), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), v("addr")))),
					tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), v("ms"), v("addr")), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), v("relVC")))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
					tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), I.mkLocFree(v("lh"), L.vcTick(L.vcJoin(v("vc"), v("relVC")), v("tid")), v("fs")),
						mkG(v("gh"), tApps(tC("CoreGo.mutexWrite"), v("ms"), v("addr"), tApp(tC("CoreGo.MutexState.locked"), v("tid"))), v("cs"), v("av"), v("ps"), v("na"), v("obs")))))
			}),
			tLams(stdGBnds(tBnd{"muE", exprTy()}, tBnd{"addr", natTy()}, tBnd{"relVC", vcTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApp(tC("CoreGo.Stmt.lock"), v("muE"))
				return tLamPrems([]proof.Term{
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("muE")), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), v("addr")))),
					tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), v("ms"), v("addr")), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), v("relVC")))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
				}, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(mot, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h[2]), v("addr"), v("relVC"), h[0], h[1])
				})
			}))
	}

	// 11. RB.inv_unlock (tag 17, Steps 29, 30, 31)
	{
		mot := defMot("RB.mot_unlock", 17, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return rbLocUnpack(ll, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
				return rbGUnpack(gg, func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
					return tPi("addr", natTy(), func(ad proof.Term) proof.Term {
						return tArrs(
							tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, sa[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), ad))),
							tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), ms, ad), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), tt))),
							tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh, ds, pan, L.vcTick(vc, tt), fs),
								mkG(gh, tApps(tC("CoreGo.mutexWrite"), ms, ad, tApp(tC("CoreGo.MutexState.unlocked"), L.vcTick(vc, tt))), cs, av, ps, na, obs))))
					})
				})
			})
		})
		hs := map[int]tStepMinorHandler{
			29: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLam("ad2", natTy(), func(ad2 proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("muE")), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), ad2))),
						tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), vv("ms"), ad2), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), vv("tid")))),
					}, func(h []proof.Term) proof.Term {
						ev := tApps(I.evalToFn, vv("lh"), vv("gh"), vv("muE"), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), vv("addr"))), ps[0])
						eqA := tApps(L.valMuInj, vv("addr"), ad2, tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.mutex"), vv("addr")), tApp(tC("CoreGo.Val.mutex"), ad2),
							tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), vv("addr"))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("muE")), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), ad2)), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("muE")), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), vv("addr"))), ev), h[0])))
						vc2 := L.vcTick(vv("vc"), vv("tid"))
						hvt := tEqSymm(vcTy(), vc2, vv("vc'"), tApps(I.vcTickToFn, vv("vc"), vv("tid"), vv("vc'"), ps[2]))
						ms2 := tApps(tC("CoreGo.mutexWrite"), vv("ms"), ad2, tApp(tC("CoreGo.MutexState.unlocked"), vc2))
						hms := tEqTrans(muMapTy(), vv("ms'"), tApps(tC("CoreGo.mutexWrite"), vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.unlocked"), vv("vc'"))), ms2,
							tEqSymm(muMapTy(), tApps(tC("CoreGo.mutexWrite"), vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.unlocked"), vv("vc'"))), vv("ms'"), tApps(I.mwToFn, vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.unlocked"), vv("vc'")), vv("ms'"), ps[3])),
							tEqTrans(muMapTy(), tApps(tC("CoreGo.mutexWrite"), vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.unlocked"), vv("vc'"))), tApps(tC("CoreGo.mutexWrite"), vv("ms"), ad2, tApp(tC("CoreGo.MutexState.unlocked"), vv("vc'"))), ms2,
								tCong(natTy(), muMapTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return tApps(tC("CoreGo.mutexWrite"), vv("ms"), a, tApp(tC("CoreGo.MutexState.unlocked"), vv("vc'"))) }), vv("addr"), ad2, eqA),
								tCong(vcTy(), muMapTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.mutexWrite"), vv("ms"), ad2, tApp(tC("CoreGo.MutexState.unlocked"), x)) }), vv("vc'"), vc2, hvt)))
						return tEqTrans(cfgTy(),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms'"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms'"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), ms2, vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))),
							tCong(vcTy(), cfgTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), x, vv("fs")), mkG(vv("gh"), vv("ms'"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))) }), vv("vc'"), vc2, hvt),
							tCong(muMapTy(), cfgTy(), tLam("m", muMapTy(), func(m proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), m, vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))) }), vv("ms'"), ms2, hms))
					})
				})
			},
			30: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLam("ad2", natTy(), func(ad2 proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("muE")), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), ad2))),
						tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), ad2), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), vv("tid")))),
					}, func(h []proof.Term) proof.Term {
						ev := tApps(I.evalToFn, tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("muE"), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), vv("addr"))), ps[0])
						eqA := tApps(L.valMuInj, vv("addr"), ad2, tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.mutex"), vv("addr")), tApp(tC("CoreGo.Val.mutex"), ad2),
							tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), vv("addr"))), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("muE")), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), ad2)), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("muE")), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), vv("addr"))), ev), h[0])))
						ml := tApps(I.mlToFn, tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), vv("addr"), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC"))), ps[1])
						eqMu := tApps(L.eqOptMuSomeInj, tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC")), tApp(tC("CoreGo.MutexState.locked"), vv("tid")),
							tEqTrans(optTy(muTy()), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC"))), tApps(tC("CoreGo.mutexLookup"), tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), ad2), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), vv("tid"))),
								tEqSymm(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), ad2), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC"))),
									tEqSubst(natTy(), vv("addr"), ad2, func(a proof.Term) proof.Term { return tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), a), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC")))) }, ml, eqA)), h[1]))
						vc2 := L.vcTick(tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid"))
						goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")), vc2, tApp(tC("CoreGo.LocalState.frames"), vv("l"))),
							mkG(tApp(tC("CoreGo.GlobalState.heap"), vv("g")), tApps(tC("CoreGo.mutexWrite"), tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), ad2, tApp(tC("CoreGo.MutexState.unlocked"), vc2)), tApp(tC("CoreGo.GlobalState.chans"), vv("g")), tApp(tC("CoreGo.GlobalState.atomicVC"), vv("g")), tApp(tC("CoreGo.GlobalState.pending"), vv("g")), tApp(tC("CoreGo.GlobalState.nextAddr"), vv("g")), tApp(tC("CoreGo.GlobalState.obs"), vv("g")))))
						return tFalseRec(goal, tApps(L.muUnlkNeLck, vv("relVC"), vv("tid"), eqMu))
					})
				})
			},
			31: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLam("ad2", natTy(), func(ad2 proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("muE")), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), ad2))),
						tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), ad2), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), vv("tid")))),
					}, func(h []proof.Term) proof.Term {
						ev := tApps(I.evalToFn, tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("muE"), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), vv("addr"))), ps[0])
						eqA := tApps(L.valMuInj, vv("addr"), ad2, tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.mutex"), vv("addr")), tApp(tC("CoreGo.Val.mutex"), ad2),
							tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), vv("addr"))), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("muE")), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), ad2)), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("muE")), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), vv("addr"))), ev), h[0])))
						ml := tApps(I.mlToFn, tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), vv("addr"), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), vv("other"))), ps[1])
						eqOT := tApps(L.muLckInj, vv("other"), vv("tid"), tApps(L.eqOptMuSomeInj, tApp(tC("CoreGo.MutexState.locked"), vv("other")), tApp(tC("CoreGo.MutexState.locked"), vv("tid")),
							tEqTrans(optTy(muTy()), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), vv("other"))), tApps(tC("CoreGo.mutexLookup"), tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), ad2), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), vv("tid"))),
								tEqSymm(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), ad2), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), vv("other"))),
									tEqSubst(natTy(), vv("addr"), ad2, func(a proof.Term) proof.Term { return tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), a), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), vv("other")))) }, ml, eqA)), h[1])))
						hnt := tApps(I.notTidToFn, vv("tid"), vv("other"), mkBool(true), ps[2])
						hF := tEqTrans(boolTy(), mkBool(false), L.boolNot(L.natBeq(vv("tid"), vv("other"))), mkBool(true),
							tEqSymm(boolTy(), L.boolNot(L.natBeq(vv("tid"), vv("other"))), mkBool(false),
								tEqTrans(boolTy(), L.boolNot(L.natBeq(vv("tid"), vv("other"))), L.boolNot(L.natBeq(vv("tid"), vv("tid"))), mkBool(false),
									tCong(natTy(), boolTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return L.boolNot(L.natBeq(vv("tid"), x)) }), vv("other"), vv("tid"), eqOT),
									tCong(boolTy(), boolTy(), tC("Bool.not"), L.natBeq(vv("tid"), vv("tid")), mkBool(true), tApp(L.natBeqSelf, vv("tid"))))), hnt)
						vc2 := L.vcTick(tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid"))
						goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")), vc2, tApp(tC("CoreGo.LocalState.frames"), vv("l"))),
							mkG(tApp(tC("CoreGo.GlobalState.heap"), vv("g")), tApps(tC("CoreGo.mutexWrite"), tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), ad2, tApp(tC("CoreGo.MutexState.unlocked"), vc2)), tApp(tC("CoreGo.GlobalState.chans"), vv("g")), tApp(tC("CoreGo.GlobalState.atomicVC"), vv("g")), tApp(tC("CoreGo.GlobalState.pending"), vv("g")), tApp(tC("CoreGo.GlobalState.nextAddr"), vv("g")), tApp(tC("CoreGo.GlobalState.obs"), vv("g")))))
						return tFalseRec(goal, tApp(L.eqBoolFNeT, hF))
					})
				})
			},
		}
		I.invUnlock = e.def("RB.inv_unlock",
			tPis(stdGBnds(tBnd{"muE", exprTy()}, tBnd{"addr", natTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApp(tC("CoreGo.Stmt.unlock"), v("muE"))
				vc2 := L.vcTick(v("vc"), v("tid"))
				return tArrs(
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("muE")), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), v("addr")))),
					tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), v("ms"), v("addr")), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), v("tid")))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
					tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), I.mkLocFree(v("lh"), vc2, v("fs")),
						mkG(v("gh"), tApps(tC("CoreGo.mutexWrite"), v("ms"), v("addr"), tApp(tC("CoreGo.MutexState.unlocked"), vc2)), v("cs"), v("av"), v("ps"), v("na"), v("obs")))))
			}),
			tLams(stdGBnds(tBnd{"muE", exprTy()}, tBnd{"addr", natTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApp(tC("CoreGo.Stmt.unlock"), v("muE"))
				return tLamPrems([]proof.Term{
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("muE")), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), v("addr")))),
					tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), v("ms"), v("addr")), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), v("tid")))),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
				}, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(mot, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h[2]), v("addr"), h[0], h[1])
				})
			}))
	}

	// RB.no_race_sir : ∀ ps vc tid e, HasExprGlobalRace ps vc tid e → isSIR e → False
	{
		isSIR := func(ex proof.Term) proof.Term {
			return tExprMatchProp(tFalse(), map[int]func([]proof.Term, []proof.Term) proof.Term{
				8:  func(_, _ []proof.Term) proof.Term { return tTrue() },
				9:  func(_, _ []proof.Term) proof.Term { return tTrue() },
				13: func(_, _ []proof.Term) proof.Term { return tTrue() },
			}, ex)
		}
		e.def("RB.no_race_sir",
			tPis([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tid", natTy()}, {"ex", exprTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArrs(tApps(tC("CoreGo.HasExprGlobalRace"), w("ps"), w("vc"), w("tid"), w("ex")), isSIR(w("ex")), tFalse())
			}),
			tLams([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tid", natTy()}, {"ex", exprTy()}}, func(w func(string) proof.Term) proof.Term {
				return tLam("hr", tApps(tC("CoreGo.HasExprGlobalRace"), w("ps"), w("vc"), w("tid"), w("ex")), func(hr proof.Term) proof.Term {
					mot := tLams([]tBnd{{"px", listTy(accTy())}, {"vx", vcTy()}, {"tx", natTy()}, {"ex", exprTy()}}, func(u func(string) proof.Term) proof.Term {
						return tLam("_", tApps(tC("CoreGo.HasExprGlobalRace"), u("px"), u("vx"), u("tx"), u("ex")), func(proof.Term) proof.Term {
							return tArr(isSIR(u("ex")), tFalse())
						})
					})
					bGlob := tLams([]tBnd{{"px", listTy(accTy())}, {"vx", vcTy()}, {"tx", natTy()}, {"ad", natTy()}, {"ty", tyTy()}, {"tm", natTy()}}, func(u func(string) proof.Term) proof.Term {
						return tLam("_", tApps(tC("CoreGo.VCGetEq"), u("vx"), u("tx"), u("tm")), func(proof.Term) proof.Term {
							return tLam("_", tApps(tC("CoreGo.HasRaceEq"), u("px"), u("vx"), mkAcc(u("tx"), u("ad"), tC("CoreGo.AccessKind.read"), u("tm")), mkBool(true)), func(proof.Term) proof.Term {
								return tLam("hb", tFalse(), func(hb proof.Term) proof.Term { return hb })
							})
						})
					})
					bConv := tLams([]tBnd{{"px", listTy(accTy())}, {"vx", vcTy()}, {"tx", natTy()}, {"ty", tyTy()}, {"x", exprTy()}}, func(u func(string) proof.Term) proof.Term {
						return tLam("_", tApps(tC("CoreGo.HasExprGlobalRace"), u("px"), u("vx"), u("tx"), u("x")), func(proof.Term) proof.Term {
							return tLam("_", tArr(isSIR(u("x")), tFalse()), func(proof.Term) proof.Term {
								return tLam("hb", tFalse(), func(hb proof.Term) proof.Term { return hb })
							})
						})
					})
					bBin := tLams([]tBnd{{"px", listTy(accTy())}, {"vx", vcTy()}, {"tx", natTy()}, {"op", tC("CoreGo.BinOp")}, {"l", exprTy()}, {"r", exprTy()}}, func(u func(string) proof.Term) proof.Term {
						return tLam("_", tApps(tC("CoreGo.HasExprGlobalRace"), u("px"), u("vx"), u("tx"), u("l")), func(proof.Term) proof.Term {
							return tLam("_", tArr(isSIR(u("l")), tFalse()), func(proof.Term) proof.Term {
								return tLam("hb", tFalse(), func(hb proof.Term) proof.Term { return hb })
							})
						})
					})
					bBinR := tLams([]tBnd{{"px", listTy(accTy())}, {"vx", vcTy()}, {"tx", natTy()}, {"op", tC("CoreGo.BinOp")}, {"l", exprTy()}, {"r", exprTy()}}, func(u func(string) proof.Term) proof.Term {
						return tLam("_", tApps(tC("CoreGo.HasExprGlobalRace"), u("px"), u("vx"), u("tx"), u("r")), func(proof.Term) proof.Term {
							return tLam("_", tArr(isSIR(u("r")), tFalse()), func(proof.Term) proof.Term {
								return tLam("hb", tFalse(), func(hb proof.Term) proof.Term { return hb })
							})
						})
					})
					bUn := tLams([]tBnd{{"px", listTy(accTy())}, {"vx", vcTy()}, {"tx", natTy()}, {"op", tC("CoreGo.UnOp")}, {"x", exprTy()}}, func(u func(string) proof.Term) proof.Term {
						return tLam("_", tApps(tC("CoreGo.HasExprGlobalRace"), u("px"), u("vx"), u("tx"), u("x")), func(proof.Term) proof.Term {
							return tLam("_", tArr(isSIR(u("x")), tFalse()), func(proof.Term) proof.Term {
								return tLam("hb", tFalse(), func(hb proof.Term) proof.Term { return hb })
							})
						})
					})
					return tApps(tC("CoreGo.HasExprGlobalRace.rec"), mot, bGlob, bConv, bBin, bBinR, bUn, w("ps"), w("vc"), w("tid"), w("ex"), hr)
				})
			}))
	}

	// 12. RB.inv_readField (Steps 73, 74, 75; base has NoGlobExpr, caller supplies noRaceEq!)
	{
		rfPost := e.def("RB.rf_post", tArrs(natTy(), natTy(), exprTy(), natTy(), locTy(), gTy(), cfgTy(), tProp),
			tLams([]tBnd{{"tt", natTy()}, {"dst", natTy()}, {"base", exprTy()}, {"field", natTy()}, {"ll", locTy()}, {"gg", gTy()}, {"cc2", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
				return rbLocUnpack(w("ll"), func(lh, ds, pan, vc, fs proof.Term) proof.Term {
					return rbGUnpack(w("gg"), func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
						return tPis([]tBnd{{"ba", natTy()}, {"val", valTy()}}, func(u func(string) proof.Term) proof.Term {
							addr := tApps(tC("Nat.add"), u("ba"), w("field"))
							vc2 := L.vcTick(vc, w("tt"))
							return tArrs(noGlob(w("base")),
								tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, w("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba")))),
								tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), gh, addr), mkSome(valTy(), u("val"))),
								noRaceEq(ps, vc, w("tt"), addr, tC("CoreGo.AccessKind.read")),
								tEq(cfgTy(), w("cc2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
									mkLoc(tApps(tC("CoreGo.heapWrite"), lh, w("dst"), u("val")), ds, pan, vc2, fs),
									mkG(gh, ms, cs, av, mkCons(accTy(), mkAcc(w("tt"), addr, tC("CoreGo.AccessKind.read"), L.vcGet(vc2, w("tt"))), ps), na, obs))))
						})
					})
				})
			}))
		mot := defMot("RB.mot_readField", 2, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
			return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
				1: func(la, _ []proof.Term) proof.Term {
					return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
						8: func(ra, _ []proof.Term) proof.Term { return tApps(rfPost, tt, la[0], ra[0], ra[1], ll, gg, cc2) },
					}, sa[1])
				},
			}, sa[0])
		})
		c5Bnds := []tBnd{{"tid", natTy()}, {"id", natTy()}, {"rhs", exprTy()}, {"v", valTy()},
			{"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()},
			{"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()},
			{"ps", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}
		c6Bnds := []tBnd{{"tid", natTy()}, {"id", natTy()}, {"rhs", exprTy()}, {"l", locTy()}, {"g", gTy()}}
		rf5 := e.def("RB.rf_case5",
			tPis(c5Bnds, func(w func(string) proof.Term) proof.Term {
				return tArr(mkEvalW(w("lh"), w("gh"), w("rhs"), mkSome(valTy(), w("v"))),
					tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
						8: func(ra, _ []proof.Term) proof.Term {
							return tApps(rfPost, w("tid"), w("id"), ra[0], ra[1], mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs")),
								mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs"))))
						},
					}, w("rhs")))
			}),
			tLams(c5Bnds, func(w func(string) proof.Term) proof.Term {
				return tLam("hEv", mkEvalW(w("lh"), w("gh"), w("rhs"), mkSome(valTy(), w("v"))), func(hEv proof.Term) proof.Term {
					return tApp(tExprCases(w("rhs"), func(rx proof.Term) proof.Term {
						return tArr(mkEvalW(w("lh"), w("gh"), rx, mkSome(valTy(), w("v"))),
							tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
								8: func(ra, _ []proof.Term) proof.Term {
									return tApps(rfPost, w("tid"), w("id"), ra[0], ra[1], mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs")),
										mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs"))))
								},
							}, rx))
					}, func(idx int, rx proof.Term, ra []proof.Term) proof.Term {
						return tLam("hev", mkEvalW(w("lh"), w("gh"), rx, mkSome(valTy(), w("v"))), func(hev proof.Term) proof.Term {
							if idx != 8 {
								return tTrueIntro()
							}
							return tLams([]tBnd{{"ba", natTy()}, {"val2", valTy()}}, func(u func(string) proof.Term) proof.Term {
								addr := tApps(tC("Nat.add"), u("ba"), ra[1])
								vc2 := L.vcTick(w("vc"), w("tid"))
								goal := tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs"))),
									mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), w("lh"), w("id"), u("val2")), w("ds"), w("pan"), vc2, w("fs")), mkG(w("gh"), w("ms"), w("cs"), w("av"), mkCons(accTy(), mkAcc(w("tid"), addr, tC("CoreGo.AccessKind.read"), L.vcGet(vc2, w("tid"))), w("ps")), w("na"), w("obs"))))
								return tLamPrems([]proof.Term{
									noGlob(ra[0]),
									tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), w("lh"), w("gh"), ra[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba")))),
									tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), w("gh"), addr), mkSome(valTy(), u("val2"))),
									noRaceEq(w("ps"), w("vc"), w("tid"), addr, tC("CoreGo.AccessKind.read")),
								}, func([]proof.Term) proof.Term {
									return tFalseRec(goal, tEqSubst(optTy(valTy()), mkNone(valTy()), mkSome(valTy(), w("v")), func(o proof.Term) proof.Term { return isOptNone(valTy(), o) }, tTrueIntro(), tApps(I.evalToFn, w("lh"), w("gh"), rx, mkSome(valTy(), w("v")), hev)))
								})
							})
						})
					}), hEv)
				})
			}))
		rf6 := e.def("RB.rf_case6",
			tPis(c6Bnds, func(w func(string) proof.Term) proof.Term {
				return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), w("rhs")),
					tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
						8: func(ra, _ []proof.Term) proof.Term { return tApps(rfPost, w("tid"), w("id"), ra[0], ra[1], w("l"), w("g"), tC("CoreGo.Config.ub")) },
					}, w("rhs")))
			}),
			tLams(c6Bnds, func(w func(string) proof.Term) proof.Term {
				return tLam("hR", tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), w("rhs")), func(hR proof.Term) proof.Term {
					return tApp(tExprCases(w("rhs"), func(rx proof.Term) proof.Term {
						return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), rx),
							tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
								8: func(ra, _ []proof.Term) proof.Term { return tApps(rfPost, w("tid"), w("id"), ra[0], ra[1], w("l"), w("g"), tC("CoreGo.Config.ub")) },
							}, rx))
					}, func(idx int, rx proof.Term, ra []proof.Term) proof.Term {
						return tLam("hr", tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), rx), func(hr proof.Term) proof.Term {
							if idx != 8 {
								return tTrueIntro()
							}
							return rbLocUnpack(w("l"), func(lh, ds, pan, vc, fs proof.Term) proof.Term {
								return rbGUnpack(w("g"), func(gh, ms, cs, av, ps2, na, obs proof.Term) proof.Term {
									return tLams([]tBnd{{"ba", natTy()}, {"val2", valTy()}}, func(u func(string) proof.Term) proof.Term {
										addr := tApps(tC("Nat.add"), u("ba"), ra[1])
										vc2 := L.vcTick(vc, w("tid"))
										goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), lh, w("id"), u("val2")), ds, pan, vc2, fs), mkG(gh, ms, cs, av, mkCons(accTy(), mkAcc(w("tid"), addr, tC("CoreGo.AccessKind.read"), L.vcGet(vc2, w("tid"))), ps2), na, obs)))
										return tLamPrems([]proof.Term{
											noGlob(ra[0]),
											tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, ra[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba")))),
											tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), gh, addr), mkSome(valTy(), u("val2"))),
											noRaceEq(ps2, vc, w("tid"), addr, tC("CoreGo.AccessKind.read")),
										}, func([]proof.Term) proof.Term {
											return tFalseRec(goal, tApps(tC("RB.no_race_sir"), ps2, vc, w("tid"), rx, hr, tTrueIntro()))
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
				return tApps(rf5, vv("tid"), vv("id"), vv("rhs"), vv("v"), vv("lh"), vv("lh'"), vv("ds"), vv("pan"), vv("vc"), vv("vc'"), vv("fs"), vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("ps'"), vv("na"), vv("obs"), ps[2])
			},
			6: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tApps(rf6, vv("tid"), vv("id"), vv("rhs"), vv("l"), vv("g"), ps[0])
			},
			73: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLams([]tBnd{{"ba", natTy()}, {"val2", valTy()}}, func(u func(string) proof.Term) proof.Term {
					addr := tApps(tC("Nat.add"), u("ba"), vv("field"))
					vc2 := L.vcTick(vv("vc"), vv("tid"))
					return tLamPrems([]proof.Term{
						noGlob(vv("base")),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba")))),
						tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), vv("gh"), addr), mkSome(valTy(), u("val2"))),
						noRaceEq(vv("ps"), vv("vc"), vv("tid"), addr, tC("CoreGo.AccessKind.read")),
					}, func(h []proof.Term) proof.Term {
						hvt := tEqSymm(vcTy(), vc2, vv("vc'"), tApps(I.vcTickToFn, vv("vc"), vv("tid"), vv("vc'"), ps[0]))
						htm := tEqTrans(natTy(), vv("tm"), L.vcGet(vv("vc'"), vv("tid")), L.vcGet(vc2, vv("tid")),
							tEqSymm(natTy(), L.vcGet(vv("vc'"), vv("tid")), vv("tm"), tApps(I.vcGetToFn, vv("vc'"), vv("tid"), vv("tm"), ps[1])),
							tCong(vcTy(), natTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return L.vcGet(x, vv("tid")) }), vv("vc'"), vc2, hvt))
						hpse := noRaceId(vv("ps"), vv("vc'"), vv("tid"), vv("base"), vv("psB"), ps[2], h[0])
						ev := tApps(I.evalToFn, vv("lh"), vv("gh"), vv("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), vv("bAddr"))), ps[3])
						eqBA := tApps(L.valPtrInj, vv("bAddr"), u("ba"), tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.ptr"), vv("bAddr")), tApp(tC("CoreGo.Val.ptr"), u("ba")),
							tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), vv("bAddr"))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba"))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), vv("bAddr"))), ev), h[1])))
						eqAd := tEqTrans(natTy(), vv("addr"), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), addr,
							tEqSymm(natTy(), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), vv("addr"), tApps(I.natAddToFn, vv("bAddr"), vv("field"), vv("addr"), ps[4])),
							tCong(natTy(), natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tApps(tC("Nat.add"), x, vv("field")) }), vv("bAddr"), u("ba"), eqBA))
						hl := tApps(I.hlToFn, vv("gh"), vv("addr"), mkSome(valTy(), vv("val")), ps[6])
						eqVal := tApps(L.optValSomeInj, vv("val"), u("val2"),
							tEqTrans(optTy(valTy()), mkSome(valTy(), vv("val")), tApps(tC("CoreGo.heapLookup"), vv("gh"), addr), mkSome(valTy(), u("val2")),
								tEqSymm(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), vv("gh"), addr), mkSome(valTy(), vv("val")),
									tEqSubst(natTy(), vv("addr"), addr, func(a proof.Term) proof.Term { return tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), vv("gh"), a), mkSome(valTy(), vv("val"))) }, hl, eqAd)), h[2]))
						lh2 := tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), u("val2"))
						hhw := tEqTrans(heapTy(), vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vv("val")), lh2,
							tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vv("val")), vv("lh'"), tApps(I.hwToFn, vv("lh"), vv("dst"), vv("val"), vv("lh'"), ps[7])),
							tCong(valTy(), heapTy(), tLam("v0", valTy(), func(v0 proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), v0) }), vv("val"), u("val2"), eqVal))
						acc1 := mkAcc(vv("tid"), vv("addr"), tC("CoreGo.AccessKind.read"), vv("tm"))
						acc2 := mkAcc(vv("tid"), addr, tC("CoreGo.AccessKind.read"), L.vcGet(vc2, vv("tid")))
						eqAcc := tEqTrans(accTy(), acc1, mkAcc(vv("tid"), addr, tC("CoreGo.AccessKind.read"), vv("tm")), acc2,
							tCong(natTy(), accTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return mkAcc(vv("tid"), a, tC("CoreGo.AccessKind.read"), vv("tm")) }), vv("addr"), addr, eqAd),
							tCong(natTy(), accTy(), tLam("t", natTy(), func(t proof.Term) proof.Term { return mkAcc(vv("tid"), addr, tC("CoreGo.AccessKind.read"), t) }), vv("tm"), L.vcGet(vc2, vv("tid")), htm))
						eqPS := tEqTrans(listTy(accTy()), mkCons(accTy(), acc1, vv("psB")), mkCons(accTy(), acc2, vv("psB")), mkCons(accTy(), acc2, vv("ps")),
							tCong(accTy(), listTy(accTy()), tLam("a", accTy(), func(a proof.Term) proof.Term { return mkCons(accTy(), a, vv("psB")) }), acc1, acc2, eqAcc),
							tCong(listTy(accTy()), listTy(accTy()), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return mkCons(accTy(), acc2, p0) }), vv("psB"), vv("ps"), hpse))
						return tEqTrans(cfgTy(),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), mkCons(accTy(), acc1, vv("psB")), vv("na"), vv("obs"))),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), mkCons(accTy(), acc1, vv("psB")), vv("na"), vv("obs"))),
							mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), mkCons(accTy(), acc2, vv("ps")), vv("na"), vv("obs"))),
							tCong(locTy(), cfgTy(), tLam("l0", locTy(), func(l0 proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), l0, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), mkCons(accTy(), acc1, vv("psB")), vv("na"), vv("obs"))) }),
								mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")),
								tEqTrans(locTy(), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(lh2, vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")),
									tCong(heapTy(), locTy(), tLam("h0", heapTy(), func(h0 proof.Term) proof.Term { return mkLoc(h0, vv("ds"), vv("pan"), vv("vc'"), vv("fs")) }), vv("lh'"), lh2, hhw),
									tCong(vcTy(), locTy(), tLam("v0", vcTy(), func(v0 proof.Term) proof.Term { return mkLoc(lh2, vv("ds"), vv("pan"), v0, vv("fs")) }), vv("vc'"), vc2, hvt))),
							tCong(listTy(accTy()), cfgTy(), tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), p0, vv("na"), vv("obs"))) }), mkCons(accTy(), acc1, vv("psB")), mkCons(accTy(), acc2, vv("ps")), eqPS))
					})
				})
			},
			74: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLams([]tBnd{{"ba", natTy()}, {"val2", valTy()}}, func(u func(string) proof.Term) proof.Term {
					vc := tApp(tC("CoreGo.LocalState.vc"), vv("l"))
					psG := tApp(tC("CoreGo.GlobalState.pending"), vv("g"))
					addr := tApps(tC("Nat.add"), u("ba"), vv("field"))
					vc2 := L.vcTick(vc, vv("tid"))
					goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"),
						mkLoc(tApps(tC("CoreGo.heapWrite"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), vv("dst"), u("val2")), tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")), vc2, tApp(tC("CoreGo.LocalState.frames"), vv("l"))),
						mkG(tApp(tC("CoreGo.GlobalState.heap"), vv("g")), tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), tApp(tC("CoreGo.GlobalState.chans"), vv("g")), tApp(tC("CoreGo.GlobalState.atomicVC"), vv("g")), mkCons(accTy(), mkAcc(vv("tid"), addr, tC("CoreGo.AccessKind.read"), L.vcGet(vc2, vv("tid"))), psG), tApp(tC("CoreGo.GlobalState.nextAddr"), vv("g")), tApp(tC("CoreGo.GlobalState.obs"), vv("g")))))
					return tLamPrems([]proof.Term{
						noGlob(vv("base")),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba")))),
						tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), addr), mkSome(valTy(), u("val2"))),
						noRaceEq(psG, vc, vv("tid"), addr, tC("CoreGo.AccessKind.read")),
					}, func(h []proof.Term) proof.Term {
						ev := tApps(I.evalToFn, tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), vv("bAddr"))), ps[0])
						eqBA := tApps(L.valPtrInj, vv("bAddr"), u("ba"), tApps(L.optValSomeInj, tApp(tC("CoreGo.Val.ptr"), vv("bAddr")), tApp(tC("CoreGo.Val.ptr"), u("ba")),
							tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), vv("bAddr"))), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba"))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), vv("bAddr"))), ev), h[1])))
						eqAd := tEqTrans(natTy(), vv("addr"), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), addr,
							tEqSymm(natTy(), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), vv("addr"), tApps(I.natAddToFn, vv("bAddr"), vv("field"), vv("addr"), ps[1])),
							tCong(natTy(), natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tApps(tC("Nat.add"), x, vv("field")) }), vv("bAddr"), u("ba"), eqBA))
						hr := tEqSubst(natTy(), vv("addr"), addr, func(a proof.Term) proof.Term { return tApps(tC("CoreGo.HasRaceEq"), psG, vc, mkAcc(vv("tid"), a, tC("CoreGo.AccessKind.read"), vv("tm")), mkBool(true)) }, ps[3], eqAd)
						return tFalseRec(goal, tApp(L.eqBoolTNeF, tApps(h[3], vc, vv("tm"), mkBool(true), tApp(L.vcLessRefl, vc), hr)))
					})
				})
			},
			75: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return tLams([]tBnd{{"ba", natTy()}, {"val2", valTy()}}, func(u func(string) proof.Term) proof.Term {
					vc := tApp(tC("CoreGo.LocalState.vc"), vv("l"))
					psG := tApp(tC("CoreGo.GlobalState.pending"), vv("g"))
					addr := tApps(tC("Nat.add"), u("ba"), vv("field"))
					vc2 := L.vcTick(vc, vv("tid"))
					goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"),
						mkLoc(tApps(tC("CoreGo.heapWrite"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), vv("dst"), u("val2")), tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")), vc2, tApp(tC("CoreGo.LocalState.frames"), vv("l"))),
						mkG(tApp(tC("CoreGo.GlobalState.heap"), vv("g")), tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), tApp(tC("CoreGo.GlobalState.chans"), vv("g")), tApp(tC("CoreGo.GlobalState.atomicVC"), vv("g")), mkCons(accTy(), mkAcc(vv("tid"), addr, tC("CoreGo.AccessKind.read"), L.vcGet(vc2, vv("tid"))), psG), tApp(tC("CoreGo.GlobalState.nextAddr"), vv("g")), tApp(tC("CoreGo.GlobalState.obs"), vv("g")))))
					return tLamPrems([]proof.Term{
						noGlob(vv("base")),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), u("ba")))),
						tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), addr), mkSome(valTy(), u("val2"))),
						noRaceEq(psG, vc, vv("tid"), addr, tC("CoreGo.AccessKind.read")),
					}, func(h []proof.Term) proof.Term {
						return tFalseRec(goal, noHasRace(psG, vc, vv("tid"), vv("base"), ps[0], h[0]))
					})
				})
			},
		}
		I.invReadField = e.def("RB.inv_readField",
			tPis(stdGBnds(tBnd{"dst", natTy()}, tBnd{"dstTy", tyTy()}, tBnd{"base", exprTy()}, tBnd{"field", natTy()}, tBnd{"ba", natTy()}, tBnd{"val", valTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApps(tC("CoreGo.Expr.selector"), v("base"), v("field")))
				addr := tApps(tC("Nat.add"), v("ba"), v("field"))
				vc2 := L.vcTick(v("vc"), v("tid"))
				return tArrs(noGlob(v("base")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("ba")))),
					tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), v("gh"), addr), mkSome(valTy(), v("val"))),
					noRaceEq(v("ps"), v("vc"), v("tid"), addr, tC("CoreGo.AccessKind.read")),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
					tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
						I.mkLocFree(tApps(tC("CoreGo.heapWrite"), v("lh"), v("dst"), v("val")), vc2, v("fs")),
						mkG(v("gh"), v("ms"), v("cs"), v("av"), mkCons(accTy(), mkAcc(v("tid"), addr, tC("CoreGo.AccessKind.read"), L.vcGet(vc2, v("tid"))), v("ps")), v("na"), v("obs")))))
			}),
			tLams(stdGBnds(tBnd{"dst", natTy()}, tBnd{"dstTy", tyTy()}, tBnd{"base", exprTy()}, tBnd{"field", natTy()}, tBnd{"ba", natTy()}, tBnd{"val", valTy()}), func(v func(string) proof.Term) proof.Term {
				st := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApps(tC("CoreGo.Expr.selector"), v("base"), v("field")))
				addr := tApps(tC("Nat.add"), v("ba"), v("field"))
				return tLamPrems([]proof.Term{
					noGlob(v("base")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), v("gh"), v("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("ba")))),
					tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), v("gh"), addr), mkSome(valTy(), v("val"))),
					noRaceEq(v("ps"), v("vc"), v("tid"), addr, tC("CoreGo.AccessKind.read")),
					mkStep(v("p"), v("tid"), mkStdCfg(v, st), v("c2")),
				}, func(h []proof.Term) proof.Term {
					return tApps(tStepRecRaw(mot, hs, v("p"), v("tid"), mkStdCfg(v, st), v("c2"), h[4]), v("ba"), v("val"), h[0], h[1], h[2], h[3])
				})
			}))
	}

	return I
}
