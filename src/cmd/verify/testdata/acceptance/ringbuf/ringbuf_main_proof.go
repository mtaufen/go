//go:build verify

package ringbuf

import (
	"fmt"

	"github.com/mtaufen/go-verify/proof"
)

type fsSpec struct {
	dsts  []int
	facts []symFact
}

type pcState struct {
	idx    int
	tag    string
	holds  bool
	cMode  string // "", "eq4", "pos", "not4" (only when holds == true)
	stmt   proof.Term
	facts  []symFact
	fs     *fsSpec
	isGo   bool
	isSkip bool
	pred   proof.Term // (tS : Nat) (muVC : VClock) (owner : Option Nat) (gh : Heap) (th : ThreadState) -> Prop
}

type pcEdge struct {
	from   int
	to     int
	branch string // "", "true", "false"
}

type rbEvLib struct {
	add1Idx  proof.Term
	mod4Idx  proof.Term
	sub1Pos  proof.Term
	add1Not4 proof.Term
	eq0Cnt   proof.Term
	eq4Cnt   proof.Term
	le0Cnt   proof.Term
	le4Cnt   proof.Term
}

func (c *rbCtx) buildAll(entryID int, prop proof.Term) error {
	e, L, _, _ := c.e, c.L, c.I, c.G

	// ---- 1. Tiny BV64 evalBinOp helper lemmas (all rfl per concrete case 0..4!) ----
	bvs03 := []proof.Term{L.bv0, L.bv1, L.bv2, L.bv3}
	bvs04 := []proof.Term{L.bv0, L.bv1, L.bv2, L.bv3, L.bv4}
	bvs14 := []proof.Term{L.bv1, L.bv2, L.bv3, L.bv4}
	mkSplitEval := func(name, predName string, vals []proof.Term, lhsFn, rhsFn func(x proof.Term) proof.Term) proof.Term {
		pred := tC(predName)
		return e.def(name,
			tPi("x", bvTy(), func(x proof.Term) proof.Term {
				return tArr(tApp(pred, x), tEq(optTy(valTy()), lhsFn(x), rhsFn(x)))
			}),
			tLam("x", bvTy(), func(x proof.Term) proof.Term {
				goal := tEq(optTy(valTy()), lhsFn(x), rhsFn(x))
				return tLam("hx", tApp(pred, x), func(hx proof.Term) proof.Term {
					var rec func(i int, p proof.Term) proof.Term
					rec = func(i int, p proof.Term) proof.Term {
						if i == len(vals)-1 {
							return tEqSubst(bvTy(), vals[i], x, func(y proof.Term) proof.Term {
								return tEq(optTy(valTy()), lhsFn(y), rhsFn(y))
							}, tRefl(optTy(valTy()), rhsFn(vals[i])), tEqSymm(bvTy(), x, vals[i], p))
						}
						l := tEq(bvTy(), x, vals[i])
						var r proof.Term = tEq(bvTy(), x, vals[len(vals)-1])
						for j := len(vals) - 2; j > i; j-- {
							r = tOr(tEq(bvTy(), x, vals[j]), r)
						}
						return tOrRec(l, r, goal,
							tLam("hl", l, func(hl proof.Term) proof.Term {
								return tEqSubst(bvTy(), vals[i], x, func(y proof.Term) proof.Term {
									return tEq(optTy(valTy()), lhsFn(y), rhsFn(y))
								}, tRefl(optTy(valTy()), rhsFn(vals[i])), tEqSymm(bvTy(), x, vals[i], hl))
							}),
							tLam("hr", r, func(hr proof.Term) proof.Term { return rec(i+1, hr) }), p)
					}
					return rec(0, hx)
				})
			}))
	}
	evBin := func(op string, v1, v2 proof.Term) proof.Term {
		return tApps(tC("CoreGo.evalBinOp"), tC(op), v1, v2)
	}
	evAdd1Idx := mkSplitEval("RB.ev_add1_idx", "RB.isIdx", bvs03,
		func(x proof.Term) proof.Term { return evBin("CoreGo.BinOp.add", c.mkIntV(x), L.vi1) },
		func(x proof.Term) proof.Term { return mkSome(valTy(), c.mkIntV(tApps(tC("CoreGo.bvAdd"), x, L.bv1))) })
	evMod4Idx := mkSplitEval("RB.ev_mod4_idx", "RB.isIdx", bvs03,
		func(x proof.Term) proof.Term { return evBin("CoreGo.BinOp.mod", c.mkIntV(tApps(tC("CoreGo.bvAdd"), x, L.bv1)), L.vi4) },
		func(x proof.Term) proof.Term { return mkSome(valTy(), c.mkIntV(tApps(tC("CoreGo.bvRem"), mkBool(true), tApps(tC("CoreGo.bvAdd"), x, L.bv1), L.bv4))) })
	evSub1Pos := mkSplitEval("RB.ev_sub1_pos", "RB.isCntPos", bvs14,
		func(x proof.Term) proof.Term { return evBin("CoreGo.BinOp.sub", c.mkIntV(x), L.vi1) },
		func(x proof.Term) proof.Term { return mkSome(valTy(), c.mkIntV(tApps(tC("CoreGo.bvSub"), x, L.bv1))) })
	evAdd1Not4 := mkSplitEval("RB.ev_add1_not4", "RB.isCntNot4", bvs03,
		func(x proof.Term) proof.Term { return evBin("CoreGo.BinOp.add", c.mkIntV(x), L.vi1) },
		func(x proof.Term) proof.Term { return mkSome(valTy(), c.mkIntV(tApps(tC("CoreGo.bvAdd"), x, L.bv1))) })
	evEq0Cnt := mkSplitEval("RB.ev_eq0_cnt", "RB.isCnt", bvs04,
		func(x proof.Term) proof.Term { return evBin("CoreGo.BinOp.eq", c.mkIntV(x), L.vi0) },
		func(x proof.Term) proof.Term { return mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), tApps(tC("CoreGo.bvEqb"), x, L.bv0))) })
	evEq4Cnt := mkSplitEval("RB.ev_eq4_cnt", "RB.isCnt", bvs04,
		func(x proof.Term) proof.Term { return evBin("CoreGo.BinOp.eq", c.mkIntV(x), L.vi4) },
		func(x proof.Term) proof.Term { return mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), tApps(tC("CoreGo.bvEqb"), x, L.bv4))) })
	evLe0Cnt := mkSplitEval("RB.ev_le0_cnt", "RB.isCnt", bvs04,
		func(x proof.Term) proof.Term { return evBin("CoreGo.BinOp.le", L.vi0, c.mkIntV(x)) },
		func(x proof.Term) proof.Term { return mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), tApps(tC("CoreGo.bvLe"), mkBool(true), L.bv0, x))) })
	evLe4Cnt := mkSplitEval("RB.ev_le4_cnt", "RB.isCnt", bvs04,
		func(x proof.Term) proof.Term { return evBin("CoreGo.BinOp.le", c.mkIntV(x), L.vi4) },
		func(x proof.Term) proof.Term { return mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), tApps(tC("CoreGo.bvLe"), mkBool(true), x, L.bv4))) })
	_ = evAdd1Idx; _ = evMod4Idx; _ = evSub1Pos; _ = evAdd1Not4; _ = evEq0Cnt; _ = evEq4Cnt; _ = evLe0Cnt; _ = evLe4Cnt

	// ---- 2. ThWrappers & Post-spawn PC state machine ----
	W := c.buildThWrappers()

	// Call-frame predicate builder (cached as named DeclDefs).
	fsPropCache := map[string]proof.Term{}
	mkFsPropKey := func(f *fsSpec) string {
		if f == nil {
			return "nil"
		}
		s := fmt.Sprintf("d%v", f.dsts)
		for _, fa := range f.facts {
			s += fmt.Sprintf(":%d%s", fa.id, fa.kind)
		}
		return s
	}
	mkFsSpecProp := func(f *fsSpec) proof.Term {
		key := mkFsPropKey(f)
		if def, ok := fsPropCache[key]; ok {
			return def
		}
		var body proof.Term
		if f == nil {
			body = tLam("fs", listTy(frTy()), func(fs proof.Term) proof.Term {
				return tEq(listTy(frTy()), fs, c.emptyFS)
			})
		} else {
			dstList := make([]proof.Term, len(f.dsts))
			for i, d := range f.dsts {
				dstList[i] = c.nat(d)
			}
			dstsT := mkList(natTy(), dstList...)
			body = tLam("fs", listTy(frTy()), func(fs proof.Term) proof.Term {
				return tEx(heapTy(), tLam("slh", heapTy(), func(slh proof.Term) proof.Term {
					fr := tApps(tC("CoreGo.CallFrame.mk"), dstsT, slh, c.emptyDS, c.pNone)
					return tAnd(tEq(listTy(frTy()), fs, mkList(frTy(), fr)), c.symFactsOf(slh, f.facts))
				}))
			})
		}
		def := e.def(fmt.Sprintf("RB.FS_%d", len(fsPropCache)), tArr(listTy(frTy()), tProp), body)
		fsPropCache[key] = def
		return def
	}

	// Optional gh-count predicate for HeldTh inside Pop/Push (cached as named DeclDefs).
	cmPredCache := map[string]proof.Term{}
	mkCModePred := func(mode string) proof.Term {
		if def, ok := cmPredCache[mode]; ok {
			return def
		}
		def := e.def("RB.CM_"+mode, tArrs(heapTy(), heapTy(), tProp),
			tLams([]tBnd{{"lh", heapTy()}, {"gh", heapTy()}}, func(v func(string) proof.Term) proof.Term {
				lh, gh := v("lh"), v("gh")
				switch mode {
				case "eq4":
					return tEx(bvTy(), tLam("cv", bvTy(), func(cv proof.Term) proof.Term {
						return tAnd(tApp(L.isCnt, cv),
							tAnd(tEq(optTy(valTy()), c.lkH(lh, c.nat(14)), mkSome(valTy(), c.mkIntV(cv))),
								tEq(optTy(valTy()), c.lkH(gh, c.nat(4)), mkSome(valTy(), c.mkIntV(cv)))))
					}))
				case "pos":
					return tEx(bvTy(), tLam("cv", bvTy(), func(cv proof.Term) proof.Term {
						return tAnd(tApp(L.isCntPos, cv), tEq(optTy(valTy()), c.lkH(gh, c.nat(4)), mkSome(valTy(), c.mkIntV(cv))))
					}))
				case "not4":
					return tEx(bvTy(), tLam("cv", bvTy(), func(cv proof.Term) proof.Term {
						return tAnd(tApp(L.isCntNot4, cv), tEq(optTy(valTy()), c.lkH(gh, c.nat(4)), mkSome(valTy(), c.mkIntV(cv))))
					}))
				default:
					panic("unknown cMode: " + mode)
				}
			}))
		cmPredCache[mode] = def
		return def
	}
	mkCModeProp := func(mode string, lh, gh proof.Term) proof.Term {
		if mode == "" {
			return tTrue()
		}
		return tApps(mkCModePred(mode), lh, gh)
	}

	var pcs []pcState
	var edges []pcEdge
	pcMap := map[string]int{}

	pcKey := func(holds bool, cMode string, st proof.Term, facts []symFact, fs *fsSpec) string {
		var sb []byte
		tStructKey(st, &sb)
		fk := ""
		for _, f := range facts {
			var vb []byte
			if f.val.Kind != "" {
				tStructKey(f.val, &vb)
			}
			fk += fmt.Sprintf("|%d:%s:%s", f.id, f.kind, string(vb))
		}
		return fmt.Sprintf("%v|%s|%s|%s|%s", holds, cMode, string(sb), fk, mkFsPropKey(fs))
	}

	mkPCPred := func(idx int, holds bool, cMode string, st proof.Term, facts []symFact, fs *fsSpec) proof.Term {
		lhP := c.symFactsProp(facts)
		fsP := mkFsSpecProp(fs)
		return e.def(fmt.Sprintf("RB.PC_%d", idx),
			tArrs(natTy(), vcTy(), optTy(natTy()), heapTy(), thTy(), tProp),
			tLams([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"gh", heapTy()}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
				if !holds {
					return tApps(W.freeTh, v("tS"), v("owner"), st, lhP, fsP, v("th"))
				}
				if cMode == "" {
					return tApps(W.heldTh, v("tS"), v("muVC"), v("owner"), st, lhP, fsP, v("th"))
				}
				return tApps(W.heldCM, v("tS"), v("muVC"), v("owner"), st, lhP, fsP, mkCModePred(cMode), v("gh"), v("th"))
			}))
	}

	var queue []int
	getOrAddPC := func(tag string, holds bool, cMode string, st proof.Term, facts []symFact, fs *fsSpec) int {
		if !holds {
			cMode = ""
		}
		k := pcKey(holds, cMode, st, facts, fs)
		if id, ok := pcMap[k]; ok {
			return id
		}
		id := len(pcs)
		fr, leaf := c.seqSpine(st)
		lhd, _ := tUnfold(leaf)
		isGo := lhd.Name == "CoreGo.Stmt.go"
		isSkip := lhd.Name == "CoreGo.Stmt.skip" && len(fr) == 0
		pr := mkPCPred(id, holds, cMode, st, facts, fs)
		pcs = append(pcs, pcState{
			idx: id, tag: tag, holds: holds, cMode: cMode, stmt: st,
			facts: facts, fs: fs, isGo: isGo, isSkip: isSkip, pred: pr,
		})
		pcMap[k] = id
		queue = append(queue, id)
		return id
	}

	// Build initial post-spawn states:
	//   MainPost_0 = tail after `go 8 [28, 29]` in f10
	//   Prod_0     = f8 body
	//   Cons_0     = f9 body
	f10 := c.rw(c.fnBodyRaw[10])
	f8 := c.rw(c.fnBodyRaw[8])
	f9 := c.rw(c.fnBodyRaw[9])
	// Find `go 8 [28, 29]` in f10 to get exact MainPost_0 stmt!
	mainPreSt := f10
	for {
		fr, leaf := c.seqSpine(mainPreSt)
		lhd, la := tUnfold(leaf)
		if lhd.Name == "CoreGo.Stmt.go" {
			break
		}
		switch lhd.Name {
		case "CoreGo.Stmt.skip":
			mainPreSt = c.wrapFrames(fr[:len(fr)-1], fr[len(fr)-1].arg)
		case "CoreGo.Stmt.call":
			mainPreSt = c.wrapFrames(fr, c.callRunS(c.rw(la[0]), c.rw(c.fnBodyRaw[7])))
		case "CoreGo.Stmt.if":
			mainPreSt = c.wrapFrames(fr, c.rw(la[2]))
		case "CoreGo.Stmt.return":
			mainPreSt = c.wrapFrames(fr, c.retRunS(c.rw(la[0])))
		case "CoreGo.Stmt.returnRun":
			mainPreSt = c.wrapFrames(fr[:len(fr)-1], func() proof.Term {
				if fr[len(fr)-1].isSeq {
					return leaf
				}
				return c.skipS
			}())
		default:
			mainPreSt = c.wrapFrames(fr, c.skipS)
		}
	}
	go8Fr, _ := c.seqSpine(mainPreSt)
	mainPost0Stmt := c.wrapFrames(go8Fr, c.skipS)
	go9Fr, _ := c.seqSpine(c.wrapFrames(go8Fr[:len(go8Fr)-1], go8Fr[len(go8Fr)-1].arg))
	mainAfterGo9Stmt := c.wrapFrames(go9Fr, c.skipS)
	_ = mainAfterGo9Stmt

	mainFacts0 := []symFact{{id: 28, kind: "exact", val: c.vPtr0}, {id: 29, kind: "exact", val: c.vCh10}}
	mainPost0ID := getOrAddPC("main", false, "", mainPost0Stmt, mainFacts0, nil)
	prod0ID := getOrAddPC("prod", false, "", f8, mainFacts0, nil)
	cons0ID := getOrAddPC("cons", false, "", f9, mainFacts0, nil)

	// ---- BFS to discover EVERY reachable post-spawn PC ----
	for qi := 0; qi < len(queue); qi++ {
		id := queue[qi]
		s := pcs[id]
		if s.isSkip {
			continue
		}
		fr, leaf := c.seqSpine(s.stmt)
		lhd, la := tUnfold(leaf)
		if lhd.Name == "CoreGo.Stmt.go" {
			// Only main's `go 9 [28, 29]`! Transitions to skip (still holds=false, same facts).
			nextSt := c.wrapFrames(fr, c.skipS)
			nextID := getOrAddPC(s.tag, false, "", nextSt, s.facts, s.fs)
			edges = append(edges, pcEdge{from: id, to: nextID})
			continue
		}
		switch lhd.Name {
		case "CoreGo.Stmt.skip":
			rhs := fr[len(fr)-1].arg
			nextSt := c.wrapFrames(fr[:len(fr)-1], rhs)
			nextID := getOrAddPC(s.tag, s.holds, s.cMode, nextSt, s.facts, s.fs)
			edges = append(edges, pcEdge{from: id, to: nextID})
		case "CoreGo.Stmt.decl":
			vid, _ := tDecodeNat(la[0])
			nf := make([]symFact, 0, len(s.facts))
			for _, f := range s.facts {
				if f.id != vid {
					nf = append(nf, f)
				}
			}
			nextID := getOrAddPC(s.tag, s.holds, s.cMode, c.wrapFrames(fr, c.skipS), nf, s.fs)
			edges = append(edges, pcEdge{from: id, to: nextID})
		case "CoreGo.Stmt.lock":
			nextID := getOrAddPC(s.tag, true, "", c.wrapFrames(fr, c.skipS), s.facts, s.fs)
			edges = append(edges, pcEdge{from: id, to: nextID})
		case "CoreGo.Stmt.unlock":
			nextID := getOrAddPC(s.tag, false, "", c.wrapFrames(fr, c.skipS), s.facts, s.fs)
			edges = append(edges, pcEdge{from: id, to: nextID})
		case "CoreGo.Stmt.send":
			nextID := getOrAddPC(s.tag, s.holds, s.cMode, c.wrapFrames(fr, c.skipS), s.facts, s.fs)
			edges = append(edges, pcEdge{from: id, to: nextID})
		case "CoreGo.Stmt.len":
			dstID, _ := tDecodeNat(la[0])
			nf := symFactSet(s.facts, symFact{id: dstID, kind: "exact", val: L.vi4})
			nextID := getOrAddPC(s.tag, s.holds, s.cMode, c.wrapFrames(fr, c.skipS), nf, s.fs)
			edges = append(edges, pcEdge{from: id, to: nextID})
		case "CoreGo.Stmt.assert":
			nextID := getOrAddPC(s.tag, s.holds, s.cMode, c.wrapFrames(fr, c.skipS), s.facts, s.fs)
			edges = append(edges, pcEdge{from: id, to: nextID})
		case "CoreGo.Stmt.call":
			dstsT, _ := tDecodeList(la[0])
			dsts := make([]int, len(dstsT))
			for i, d := range dstsT {
				dsts[i], _ = tDecodeNat(d)
			}
			fid, _ := tDecodeNat(la[1])
			calleeBody := c.rw(c.fnBodyRaw[fid])
			// Keep only caller facts needed after return!
			var savedFacts []symFact
			keepIDs := map[int]bool{28: true, 29: true, 15: true}
			for _, f := range s.facts {
				if keepIDs[f.id] {
					savedFacts = append(savedFacts, f)
				}
			}
			var calFacts []symFact
			switch fid {
			case 3, 4, 5:
				calFacts = []symFact{{id: 11, kind: "exact", val: c.vPtr0}}
			case 6:
				calFacts = []symFact{{id: 11, kind: "exact", val: c.vPtr0}, {id: 16, kind: "anyInt"}}
			default:
				panic(fmt.Sprintf("unexpected post-spawn call fid=%d", fid))
			}
			nextID := getOrAddPC(fmt.Sprintf("%s_f%d", s.tag, fid), s.holds, s.cMode,
				c.wrapFrames(fr, c.callRunS(c.rw(la[0]), calleeBody)), calFacts, &fsSpec{dsts: dsts, facts: savedFacts})
			edges = append(edges, pcEdge{from: id, to: nextID})
		case "CoreGo.Stmt.return":
			nextID := getOrAddPC(s.tag, s.holds, s.cMode, c.wrapFrames(fr, c.retRunS(c.rw(la[0]))), s.facts, s.fs)
			edges = append(edges, pcEdge{from: id, to: nextID})
		case "CoreGo.Stmt.returnRun":
			inner := fr[len(fr)-1]
			if inner.isSeq {
				nextID := getOrAddPC(s.tag, s.holds, s.cMode, c.wrapFrames(fr[:len(fr)-1], leaf), s.facts, s.fs)
				edges = append(edges, pcEdge{from: id, to: nextID})
			} else {
				// Exiting callee! Restore caller facts from s.fs, updating dsts with returned facts!
				var nf []symFact
				for _, f := range s.fs.facts {
					skip := false
					for _, d := range s.fs.dsts {
						if f.id == d {
							skip = true
						}
					}
					if !skip {
						nf = append(nf, f)
					}
				}
				// Specific return facts: Len -> 15:cnt, Cap -> 17:exact vi4!
				if len(s.fs.dsts) == 1 && s.fs.dsts[0] == 15 {
					nf = symFactSet(nf, symFact{id: 15, kind: "cnt"})
				} else if len(s.fs.dsts) == 1 && s.fs.dsts[0] == 17 {
					nf = symFactSet(nf, symFact{id: 17, kind: "exact", val: L.vi4})
				}
				nextID := getOrAddPC(s.tag, s.holds, "", c.wrapFrames(fr[:len(fr)-1], c.skipS), nf, nil)
				edges = append(edges, pcEdge{from: id, to: nextID})
			}
		case "CoreGo.Stmt.if":
			cond, tBr, eBr := c.rw(la[0]), c.rw(la[1]), c.rw(la[2])
			chd, ca := tUnfold(cond)
			_ = chd
			opHD, _ := tUnfold(ca[0])
			if opHD.Name == "CoreGo.BinOp.le" {
				// Only `if (0 <= 15)` in Main! Always true because `15` is `cnt`!
				nextID := getOrAddPC(s.tag, s.holds, s.cMode, c.wrapFrames(fr, tBr), s.facts, s.fs)
				edges = append(edges, pcEdge{from: id, to: nextID, branch: "true"})
			} else if opHD.Name == "CoreGo.BinOp.eq" {
				// Pop `if (14 == 0)` -> true (cMode="") / false (cMode="pos")
				// Push `if (14 == 18)` -> true (cMode="") / false (cMode="not4")
				rhsID, _, isIdent := c.decodeIdentID(ca[2])
				falseMode := "pos"
				if isIdent && rhsID == 18 {
					falseMode = "not4"
				}
				tID := getOrAddPC(s.tag, s.holds, "", c.wrapFrames(fr, tBr), s.facts, s.fs)
				fID := getOrAddPC(s.tag, s.holds, falseMode, c.wrapFrames(fr, eBr), s.facts, s.fs)
				edges = append(edges, pcEdge{from: id, to: tID, branch: "true"})
				edges = append(edges, pcEdge{from: id, to: fID, branch: "false"})
			} else {
				panic("unexpected if op in post: " + opHD.Name)
			}
		case "CoreGo.Stmt.assign":
			lhs, rhs := c.rw(la[0]), c.rw(la[1])
			lhd2, la2 := tUnfold(lhs)
			rhd2, ra2 := tUnfold(rhs)
			if lhd2.Name == "CoreGo.Expr.selector" {
				field, _ := tDecodeNat(la2[1])
				nMode := s.cMode
				if field == 4 {
					nMode = ""
				}
				nextID := getOrAddPC(s.tag, s.holds, nMode, c.wrapFrames(fr, c.skipS), s.facts, s.fs)
				edges = append(edges, pcEdge{from: id, to: nextID})
			} else if lhd2.Name == "CoreGo.Expr.index" {
				nextID := getOrAddPC(s.tag, s.holds, s.cMode, c.wrapFrames(fr, c.skipS), s.facts, s.fs)
				edges = append(edges, pcEdge{from: id, to: nextID})
			} else {
				dstID, _ := tDecodeNat(la2[0])
				nf := s.facts
				nMode := s.cMode
				switch rhd2.Name {
				case "CoreGo.Expr.selector":
					field, _ := tDecodeNat(ra2[1])
					switch field {
					case 0:
						nf = symFactSet(nf, symFact{id: dstID, kind: "exact", val: c.vMu0})
					case 1:
						nf = symFactSet(nf, symFact{id: dstID, kind: "exact", val: c.vPtr6})
					case 2, 3:
						nf = symFactSet(nf, symFact{id: dstID, kind: "idx"})
					case 4:
						if dstID == 14 {
							nf = symFactSet(nf, symFact{id: dstID, kind: "cnt"})
							nMode = "eq4"
						} else if s.cMode == "pos" {
							nf = symFactSet(nf, symFact{id: dstID, kind: "cntPos"})
						} else if s.cMode == "not4" {
							nf = symFactSet(nf, symFact{id: dstID, kind: "cntNot4"})
						} else {
							nf = symFactSet(nf, symFact{id: dstID, kind: "cnt"})
						}
					default:
						panic(fmt.Sprintf("unexpected read field %d", field))
					}
				case "CoreGo.Expr.index":
					nf = symFactSet(nf, symFact{id: dstID, kind: "anyVal"})
				case "CoreGo.Expr.recv":
					nf = symFactSet(nf, symFact{id: dstID, kind: "anyVal"})
				case "CoreGo.Expr.binary":
					// Only `18 = 15 <= 17` in Main -> exact bool true!
					nf = symFactSet(nf, symFact{id: dstID, kind: "exact", val: c.mkBoolV(true)})
				default:
					panic("unexpected assign rhs in post: " + rhd2.Name)
				}
				nextID := getOrAddPC(s.tag, s.holds, nMode, c.wrapFrames(fr, c.skipS), nf, s.fs)
				edges = append(edges, pcEdge{from: id, to: nextID})
			}
		default:
			panic("unexpected post-spawn leaf: " + lhd.Name)
		}
	}

	ev := rbEvLib{
		add1Idx: evAdd1Idx, mod4Idx: evMod4Idx, sub1Pos: evSub1Pos, add1Not4: evAdd1Not4,
		eq0Cnt: evEq0Cnt, eq4Cnt: evEq4Cnt, le0Cnt: evLe0Cnt, le4Cnt: evLe4Cnt,
	}
	return c.buildEmitAll(entryID, prop, W, ev, pcs, edges, mainPost0ID, prod0ID, cons0ID, mkFsSpecProp, mkCModeProp)
}
