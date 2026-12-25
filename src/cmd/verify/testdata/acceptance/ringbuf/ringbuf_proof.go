//go:build verify

package ringbuf

import (
	"fmt"

	"github.com/mtaufen/go-verify/proof"
)

// ProofVerifyRingBufSafety constructs a genuine, zero-DeclAxiom,
// kernel-checked DTT proof term for VerifyRingBufSafety across ALL concurrent
// interleavings of main, producer (Push(1); Push(2); done <- true), and
// consumer (Pop(); done <- true).
func ProofVerifyRingBufSafety(b *proof.Builder) error {
	pTerm, err := b.TargetProgram()
	if err != nil {
		return err
	}
	entryID, err := b.EntryFuncID("VerifyRingBufSafety")
	if err != nil {
		return err
	}
	prop, err := b.ObligationProp("VerifyRingBufSafety")
	if err != nil {
		return err
	}
	e := &tEnv{b: b}
	return e.runRingBuf(pTerm, entryID, prop)
}

func (e *tEnv) runRingBuf(pTerm proof.Term, entryID int, prop proof.Term) error {
	// 1. Intern BV64 and Nat literals into T.bv_* / T.n_* DeclDefs.
	bvCache := map[uint64]proof.Term{}
	bvCnt := 0
	natCache := map[int]proof.Term{}
	natCnt := 0
	var rewriteBVs func(t proof.Term) proof.Term
	tBVHook = func(v uint64) proof.Term {
		if c, ok := bvCache[v]; ok {
			return c
		}
		bvCnt++
		bits := make([]proof.Term, 64)
		for i := 0; i < 64; i++ {
			bits[i] = mkBool(((v >> uint(i)) & 1) != 0)
		}
		c := e.def(fmt.Sprintf("T.bv_%d", bvCnt), bvTy(),
			tApps(tC("CoreGo.BitVec.mk"), tC("CoreGo.BitWidth.w64"), mkList(boolTy(), bits...)))
		bvCache[v] = c
		tBVAliasVal[c.Name] = v
		return c
	}
	tNatHook = func(n int) proof.Term {
		if n < 3 {
			return mkNat(n)
		}
		if c, ok := natCache[n]; ok {
			return c
		}
		prev := tNatHook(n - 1)
		natCnt++
		c := e.def(fmt.Sprintf("T.n_%d", natCnt), natTy(), tApp(tC("Nat.succ"), prev))
		natCache[n] = c
		tNatAliasVal[c.Name] = n
		return c
	}
	rewriteBVs = func(t proof.Term) proof.Term {
		if t.Kind == "const" {
			return t
		}
		if v, ok := tDecodeBV64(t); ok {
			return tBVHook(v)
		}
		if n, ok := tDecodeNat(t); ok && n >= 3 {
			return tNatHook(n)
		}
		if t.Kind == "app" && t.Fn != nil && t.Arg != nil {
			return tApp(rewriteBVs(*t.Fn), rewriteBVs(*t.Arg))
		}
		if t.Kind == "lam" && t.Type != nil && t.Body != nil {
			nt, nb := rewriteBVs(*t.Type), rewriteBVs(*t.Body)
			return proof.Term{Kind: "lam", Name: t.Name, Type: &nt, Body: &nb}
		}
		if t.Kind == "pi" && t.Type != nil && t.Body != nil {
			nt, nb := rewriteBVs(*t.Type), rewriteBVs(*t.Body)
			return proof.Term{Kind: "pi", Name: t.Name, Type: &nt, Body: &nb}
		}
		return t
	}
	defer func() {
		tBVHook = nil
		tNatHook = nil
		tAliasEnv = nil
		tUseTinyLogic = false
	}()
	tAliasEnv = e

	initTinyLogic(e)
	p := e.def("T.P", progTy(), rewriteBVs(pTerm))
	e.buildBaseLib()
	e.buildStepInv()
	L := e.buildRingBufVCLib(rewriteBVs)
	I := e.buildRingBufInvLib(L)
	e.buildRingBufInvLibPart2(L, I)

	nat := func(n int) proof.Term { return rewriteBVs(mkNat(n)) }
	emptyDS := mkNil(defTy())
	emptyFS := mkNil(frTy())
	pNone := tC("CoreGo.PanicState.none")
	emptyH := mkNil(prodTy(natTy(), valTy()))
	emptyMS := mkNil(prodTy(natTy(), muTy()))
	emptyCS := mkNil(prodTy(natTy(), chTy()))
	emptyAV := mkNil(prodTy(natTy(), vcTy()))
	emptyPS := mkNil(accTy())
	emptyObs := mkNil(valTy())
	ths := listTy(thTy())
	lApp := func(a, b proof.Term) proof.Term { return tApps(tC("List.append"), thTy(), a, b) }
	_, _, _, _, _, _, _, _, _, _, _ = emptyDS, emptyFS, emptyH, emptyMS, emptyCS, emptyAV, emptyPS, emptyObs, ths, lApp, pNone

	// Extract concrete functions f3..f10 from pTerm.
	_, progArgs := tUnfold(pTerm)
	if len(progArgs) < 3 {
		return fmt.Errorf("unexpected Program.mk arity %d", len(progArgs))
	}
	funcList, _ := tDecodeList(progArgs[2])
	fnDef := map[int]proof.Term{}
	fnBodyRaw := map[int]proof.Term{}
	fnBodyDef := map[int]proof.Term{}
	fnParamsDef := map[int]proof.Term{}
	fnLkDef := map[int]proof.Term{}
	for _, fnT := range funcList {
		_, fa := tUnfold(fnT)
		if len(fa) < 5 {
			continue
		}
		fid, ok := tDecodeNat(fa[0])
		if !ok {
			continue
		}
		fnDef[fid] = e.def(fmt.Sprintf("RB.f%d", fid), funcTy(), rewriteBVs(fnT))
		fnBodyRaw[fid] = fa[4]
		fnBodyDef[fid] = e.def(fmt.Sprintf("RB.f%d_body", fid), stmtTy(), rewriteBVs(fa[4]))
		fnParamsDef[fid] = e.def(fmt.Sprintf("RB.f%d_params", fid), listTy(natTy()), rewriteBVs(fa[1]))
		fnLkDef[fid] = e.def(fmt.Sprintf("RB.f%d_lk", fid),
			tEq(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), p, nat(fid)), mkSome(funcTy(), fnDef[fid])),
			tRefl(optTy(funcTy()), mkSome(funcTy(), fnDef[fid])))
	}
	for _, id := range []int{3, 4, 5, 6, 7, 8, 9, 10} {
		if _, ok := fnDef[id]; !ok {
			return fmt.Errorf("missing expected func id %d in ringbuf program", id)
		}
	}

	// ---- Assoc-list lookup/write lemmas for Heap, MutexMap, ChanMap ----
	mkAssocHWEq := func(name, lkName, wrName string, vTy proof.Term) proof.Term {
		pairTy := prodTy(natTy(), vTy)
		mapTy := listTy(pairTy)
		lk := func(m, k proof.Term) proof.Term { return tApps(tC(lkName), m, k) }
		wr := func(m, k, v proof.Term) proof.Term { return tApps(tC(wrName), m, k, v) }
		return e.def(name,
			tPis([]tBnd{{"m", mapTy}, {"k", natTy()}, {"v", vTy}}, func(u func(string) proof.Term) proof.Term {
				return tEq(optTy(vTy), lk(wr(u("m"), u("k"), u("v")), u("k")), mkSome(vTy, u("v")))
			}),
			tLams([]tBnd{{"m", mapTy}, {"k", natTy()}, {"v", vTy}}, func(u func(string) proof.Term) proof.Term {
				mot := tLam("xs", mapTy, func(xs proof.Term) proof.Term {
					return tEq(optTy(vTy), lk(wr(xs, u("k"), u("v")), u("k")), mkSome(vTy, u("v")))
				})
				base := tCong(boolTy(), optTy(vTy), tLam("b", boolTy(), func(b proof.Term) proof.Term {
					return tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return optTy(vTy) }), mkNone(vTy), mkSome(vTy, u("v")), b)
				}), L.natBeq(u("k"), u("k")), mkBool(true), tApp(L.natBeqSelf, u("k")))
				step := tLam("pr", pairTy, func(pr proof.Term) proof.Term {
					return tLam("rest", mapTy, func(rest proof.Term) proof.Term {
						return tLam("ih", tEq(optTy(vTy), lk(wr(rest, u("k"), u("v")), u("k")), mkSome(vTy, u("v"))), func(ih proof.Term) proof.Term {
							pk := tApps(tC("Prod.fst"), natTy(), vTy, pr)
							pv := tApps(tC("Prod.snd"), natTy(), vTy, pr)
							lhs := func(c proof.Term) proof.Term {
								return lk(tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return mapTy }),
									mkCons(pairTy, pr, wr(rest, u("k"), u("v"))),
									mkCons(pairTy, mkPair(natTy(), vTy, u("k"), u("v")), rest), c), u("k"))
							}
							return tApps(tC("Bool.rec", tL0),
								tLam("c", boolTy(), func(c proof.Term) proof.Term { return tArr(tEq(boolTy(), L.natBeq(pk, u("k")), c), tEq(optTy(vTy), lhs(c), mkSome(vTy, u("v")))) }),
								tLam("hf", tEq(boolTy(), L.natBeq(pk, u("k")), mkBool(false)), func(hf proof.Term) proof.Term {
									return tEqTrans(optTy(vTy),
										tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return optTy(vTy) }), lk(wr(rest, u("k"), u("v")), u("k")), mkSome(vTy, pv), L.natBeq(pk, u("k"))),
										lk(wr(rest, u("k"), u("v")), u("k")), mkSome(vTy, u("v")),
										tCong(boolTy(), optTy(vTy), tLam("b", boolTy(), func(b proof.Term) proof.Term {
											return tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return optTy(vTy) }), lk(wr(rest, u("k"), u("v")), u("k")), mkSome(vTy, pv), b)
										}), L.natBeq(pk, u("k")), mkBool(false), hf), ih)
								}),
								tLam("_", tEq(boolTy(), L.natBeq(pk, u("k")), mkBool(true)), func(proof.Term) proof.Term {
									return tCong(boolTy(), optTy(vTy), tLam("b", boolTy(), func(b proof.Term) proof.Term {
										return tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return optTy(vTy) }), lk(rest, u("k")), mkSome(vTy, u("v")), b)
									}), L.natBeq(u("k"), u("k")), mkBool(true), tApp(L.natBeqSelf, u("k")))
								}),
								L.natBeq(pk, u("k")), tRefl(boolTy(), L.natBeq(pk, u("k"))))
						})
					})
				})
				return tApps(tC("List.rec", tL0), pairTy, mot, base, step, u("m"))
			}))
	}
	mkAssocHWNe := func(name, lkName, wrName string, vTy proof.Term) proof.Term {
		pairTy := prodTy(natTy(), vTy)
		mapTy := listTy(pairTy)
		lk := func(m, k proof.Term) proof.Term { return tApps(tC(lkName), m, k) }
		wr := func(m, k, v proof.Term) proof.Term { return tApps(tC(wrName), m, k, v) }
		return e.def(name,
			tPis([]tBnd{{"m", mapTy}, {"k1", natTy()}, {"k2", natTy()}, {"v", vTy}}, func(u func(string) proof.Term) proof.Term {
				return tArr(tEq(boolTy(), L.natBeq(u("k1"), u("k2")), mkBool(false)),
					tEq(optTy(vTy), lk(wr(u("m"), u("k1"), u("v")), u("k2")), lk(u("m"), u("k2"))))
			}),
			tLams([]tBnd{{"m", mapTy}, {"k1", natTy()}, {"k2", natTy()}, {"v", vTy}}, func(u func(string) proof.Term) proof.Term {
				return tLam("hne", tEq(boolTy(), L.natBeq(u("k1"), u("k2")), mkBool(false)), func(hne proof.Term) proof.Term {
					mot := tLam("xs", mapTy, func(xs proof.Term) proof.Term {
						return tEq(optTy(vTy), lk(wr(xs, u("k1"), u("v")), u("k2")), lk(xs, u("k2")))
					})
					base := tCong(boolTy(), optTy(vTy), tLam("b", boolTy(), func(b proof.Term) proof.Term {
						return tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return optTy(vTy) }), mkNone(vTy), mkSome(vTy, u("v")), b)
					}), L.natBeq(u("k1"), u("k2")), mkBool(false), hne)
					step := tLam("pr", pairTy, func(pr proof.Term) proof.Term {
						return tLam("rest", mapTy, func(rest proof.Term) proof.Term {
							return tLam("ih", tEq(optTy(vTy), lk(wr(rest, u("k1"), u("v")), u("k2")), lk(rest, u("k2"))), func(ih proof.Term) proof.Term {
								pk := tApps(tC("Prod.fst"), natTy(), vTy, pr)
								pv := tApps(tC("Prod.snd"), natTy(), vTy, pr)
								lhs := func(c proof.Term) proof.Term {
									return lk(tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return mapTy }),
										mkCons(pairTy, pr, wr(rest, u("k1"), u("v"))),
										mkCons(pairTy, mkPair(natTy(), vTy, u("k1"), u("v")), rest), c), u("k2"))
								}
								rhs := lk(mkCons(pairTy, pr, rest), u("k2"))
								return tApps(tC("Bool.rec", tL0),
									tLam("c", boolTy(), func(c proof.Term) proof.Term { return tArr(tEq(boolTy(), L.natBeq(pk, u("k1")), c), tEq(optTy(vTy), lhs(c), rhs)) }),
									tLam("_", tEq(boolTy(), L.natBeq(pk, u("k1")), mkBool(false)), func(proof.Term) proof.Term {
										return tCong(optTy(vTy), optTy(vTy), tLam("o", optTy(vTy), func(o proof.Term) proof.Term {
											return tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return optTy(vTy) }), o, mkSome(vTy, pv), L.natBeq(pk, u("k2")))
										}), lk(wr(rest, u("k1"), u("v")), u("k2")), lk(rest, u("k2")), ih)
									}),
									tLam("ht", tEq(boolTy(), L.natBeq(pk, u("k1")), mkBool(true)), func(ht proof.Term) proof.Term {
										eqPK := tApps(L.natBeqSound, pk, u("k1"), ht)
										hpkk2 := tEqTrans(boolTy(), L.natBeq(pk, u("k2")), L.natBeq(u("k1"), u("k2")), mkBool(false),
											tCong(natTy(), boolTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return L.natBeq(x, u("k2")) }), pk, u("k1"), eqPK), hne)
										h1 := tCong(boolTy(), optTy(vTy), tLam("b", boolTy(), func(b proof.Term) proof.Term {
											return tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return optTy(vTy) }), lk(rest, u("k2")), mkSome(vTy, u("v")), b)
										}), L.natBeq(u("k1"), u("k2")), mkBool(false), hne)
										h2 := tEqSymm(optTy(vTy), rhs, lk(rest, u("k2")),
											tCong(boolTy(), optTy(vTy), tLam("b", boolTy(), func(b proof.Term) proof.Term {
												return tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return optTy(vTy) }), lk(rest, u("k2")), mkSome(vTy, pv), b)
											}), L.natBeq(pk, u("k2")), mkBool(false), hpkk2))
										return tEqTrans(optTy(vTy), lhs(mkBool(true)), lk(rest, u("k2")), rhs, h1, h2)
									}),
									L.natBeq(pk, u("k1")), tRefl(boolTy(), L.natBeq(pk, u("k1"))))
							})
						})
					})
					return tApps(tC("List.rec", tL0), pairTy, mot, base, step, u("m"))
				})
			}))
	}
	hlHWEq := mkAssocHWEq("RB.hl_hw_eq", "CoreGo.heapLookup", "CoreGo.heapWrite", valTy())
	hlHWNe := mkAssocHWNe("RB.hl_hw_ne", "CoreGo.heapLookup", "CoreGo.heapWrite", valTy())
	_ = hlHWEq; _ = hlHWNe

	// Global heap read/write lemmas for mkGH.
	ghApp := func(u func(string) proof.Term) proof.Term {
		return tApps(L.mkGH, u("h"), u("t"), u("c"), u("b0"), u("b1"), u("b2"), u("b3"))
	}
	ghBnds := []tBnd{{"h", bvTy()}, {"t", bvTy()}, {"c", bvTy()}, {"b0", valTy()}, {"b1", valTy()}, {"b2", valTy()}, {"b3", valTy()}}
	ghRead := func(name string, addr int, res func(func(string) proof.Term) proof.Term) proof.Term {
		return e.def(name,
			tPis(ghBnds, func(u func(string) proof.Term) proof.Term {
				return tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), ghApp(u), nat(addr)), mkSome(valTy(), res(u)))
			}),
			tLams(ghBnds, func(u func(string) proof.Term) proof.Term { return tRefl(optTy(valTy()), mkSome(valTy(), res(u))) }))
	}
	ghRead0 := ghRead("RB.gh_r0", 0, func(func(string) proof.Term) proof.Term { return tApp(tC("CoreGo.Val.mutex"), L.nat0) })
	ghRead1 := ghRead("RB.gh_r1", 1, func(func(string) proof.Term) proof.Term { return tApp(tC("CoreGo.Val.ptr"), L.nat6) })
	ghRead2 := ghRead("RB.gh_r2", 2, func(u func(string) proof.Term) proof.Term { return tApps(tC("CoreGo.Val.int"), u("h"), mkBool(true)) })
	ghRead3 := ghRead("RB.gh_r3", 3, func(u func(string) proof.Term) proof.Term { return tApps(tC("CoreGo.Val.int"), u("t"), mkBool(true)) })
	ghRead4 := ghRead("RB.gh_r4", 4, func(u func(string) proof.Term) proof.Term { return tApps(tC("CoreGo.Val.int"), u("c"), mkBool(true)) })
	ghRead5 := ghRead("RB.gh_r5", 5, func(func(string) proof.Term) proof.Term { return L.vi4 })
	_ = ghRead0; _ = ghRead1; _ = ghRead2; _ = ghRead3; _ = ghRead4; _ = ghRead5

	ghWrite := func(name string, addr int, rhs func(func(string) proof.Term) proof.Term) proof.Term {
		return e.def(name,
			tPis(append(append([]tBnd{}, ghBnds...), tBnd{"nv", bvTy()}), func(u func(string) proof.Term) proof.Term {
				return tEq(heapTy(), tApps(tC("CoreGo.heapWrite"), ghApp(u), nat(addr), tApps(tC("CoreGo.Val.int"), u("nv"), mkBool(true))), rhs(u))
			}),
			tLams(append(append([]tBnd{}, ghBnds...), tBnd{"nv", bvTy()}), func(u func(string) proof.Term) proof.Term { return tRefl(heapTy(), rhs(u)) }))
	}
	ghWrite2 := ghWrite("RB.gh_w2", 2, func(u func(string) proof.Term) proof.Term { return tApps(L.mkGH, u("nv"), u("t"), u("c"), u("b0"), u("b1"), u("b2"), u("b3")) })
	ghWrite3 := ghWrite("RB.gh_w3", 3, func(u func(string) proof.Term) proof.Term { return tApps(L.mkGH, u("h"), u("nv"), u("c"), u("b0"), u("b1"), u("b2"), u("b3")) })
	ghWrite4 := ghWrite("RB.gh_w4", 4, func(u func(string) proof.Term) proof.Term { return tApps(L.mkGH, u("h"), u("t"), u("nv"), u("b0"), u("b1"), u("b2"), u("b3")) })
	_ = ghWrite2; _ = ghWrite3; _ = ghWrite4

	// Helper: split isIdx(bv) -> 4 concrete Nat cases for 6 + bvToNat(bv).
	orChain := func(ps ...proof.Term) proof.Term {
		cur := ps[len(ps)-1]
		for i := len(ps) - 2; i >= 0; i-- {
			cur = tOr(ps[i], cur)
		}
		return cur
	}
	splitOrList := func(ps []proof.Term, goal, h proof.Term, fn func(i int, hp proof.Term) proof.Term) proof.Term {
		var rec func(i int, p proof.Term) proof.Term
		rec = func(i int, p proof.Term) proof.Term {
			if i == len(ps)-1 {
				return fn(i, p)
			}
			rest := orChain(ps[i+1:]...)
			return tOrRec(ps[i], rest, goal,
				tLam("hl", ps[i], func(hl proof.Term) proof.Term { return fn(i, hl) }),
				tLam("hr", rest, func(hr proof.Term) proof.Term { return rec(i+1, hr) }), p)
		}
		return rec(0, h)
	}
	bvs03 := []proof.Term{L.bv0, L.bv1, L.bv2, L.bv3}
	nats69 := []proof.Term{L.nat6, L.nat7, L.nat8, L.nat9}
	ghReadIdx := e.def("RB.gh_read_idx",
		tPis(append(append([]tBnd{}, ghBnds...), tBnd{"idx", bvTy()}), func(u func(string) proof.Term) proof.Term {
			return tArr(tApp(L.isIdx, u("idx")),
				tAnd(tApp(L.isDataAddr, tApps(tC("Nat.add"), L.nat6, tApp(tC("CoreGo.bvToNat"), u("idx")))),
					tEx(valTy(), tLam("v", valTy(), func(vl proof.Term) proof.Term {
						return tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), ghApp(u), tApps(tC("Nat.add"), L.nat6, tApp(tC("CoreGo.bvToNat"), u("idx")))), mkSome(valTy(), vl))
					}))))
		}),
		tLams(append(append([]tBnd{}, ghBnds...), tBnd{"idx", bvTy()}), func(u func(string) proof.Term) proof.Term {
			return tLam("hi", tApp(L.isIdx, u("idx")), func(hi proof.Term) proof.Term {
				bs := []proof.Term{u("b0"), u("b1"), u("b2"), u("b3")}
				ad := tApps(tC("Nat.add"), L.nat6, tApp(tC("CoreGo.bvToNat"), u("idx")))
				goal := tAnd(tApp(L.isDataAddr, ad), tEx(valTy(), tLam("v", valTy(), func(vl proof.Term) proof.Term { return tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), ghApp(u), ad), mkSome(valTy(), vl)) })))
				eqs := []proof.Term{tEq(bvTy(), u("idx"), L.bv0), tEq(bvTy(), u("idx"), L.bv1), tEq(bvTy(), u("idx"), L.bv2), tEq(bvTy(), u("idx"), L.bv3)}
				return splitOrList(eqs, goal, hi, func(k int, heq proof.Term) proof.Term {
					// isDataAddr (nats69[k])
					dataEqs := []proof.Term{L.nat2, L.nat3, L.nat4, L.nat6, L.nat7, L.nat8, L.nat9}
					introData := func(j int) proof.Term {
						var b func(i int) proof.Term
						b = func(i int) proof.Term {
							if i == len(dataEqs)-1 {
								return tRefl(natTy(), dataEqs[j])
							}
							rest := orChain(func() []proof.Term {
								r := make([]proof.Term, len(dataEqs)-i-1)
								for m := range r {
									r[m] = tEq(natTy(), dataEqs[j], dataEqs[i+1+m])
								}
								return r
							}()...)
							if i == j {
								return tOrInl(tEq(natTy(), dataEqs[j], dataEqs[i]), rest, tRefl(natTy(), dataEqs[j]))
							}
							return tOrInr(tEq(natTy(), dataEqs[j], dataEqs[i]), rest, b(i+1))
						}
						return b(0)
					}
					adVal := tApps(tC("Nat.add"), L.nat6, tApp(tC("CoreGo.bvToNat"), bvs03[k]))
					hpair := tAndI(tApp(L.isDataAddr, adVal),
						tEx(valTy(), tLam("v", valTy(), func(vl proof.Term) proof.Term { return tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), ghApp(u), adVal), mkSome(valTy(), vl)) })),
						introData(3+k),
						tExI(valTy(), tLam("v", valTy(), func(vl proof.Term) proof.Term { return tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), ghApp(u), adVal), mkSome(valTy(), vl)) }), bs[k], tRefl(optTy(valTy()), mkSome(valTy(), bs[k]))))
					return tEqSubst(bvTy(), bvs03[k], u("idx"), func(x proof.Term) proof.Term {
						ax := tApps(tC("Nat.add"), L.nat6, tApp(tC("CoreGo.bvToNat"), x))
						return tAnd(tApp(L.isDataAddr, ax), tEx(valTy(), tLam("v", valTy(), func(vl proof.Term) proof.Term { return tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), ghApp(u), ax), mkSome(valTy(), vl)) })))
					}, hpair, tEqSymm(bvTy(), u("idx"), bvs03[k], heq))
				})
			})
		}))
	ghWriteIdx := e.def("RB.gh_write_idx",
		tPis(append(append([]tBnd{}, ghBnds...), tBnd{"idx", bvTy()}, tBnd{"nv", valTy()}), func(u func(string) proof.Term) proof.Term {
			ad := tApps(tC("Nat.add"), L.nat6, tApp(tC("CoreGo.bvToNat"), u("idx")))
			return tArr(tApp(L.isIdx, u("idx")),
				tAnd(tApp(L.isDataAddr, ad),
					tEx(valTy(), tLam("nb0", valTy(), func(nb0 proof.Term) proof.Term {
						return tEx(valTy(), tLam("nb1", valTy(), func(nb1 proof.Term) proof.Term {
							return tEx(valTy(), tLam("nb2", valTy(), func(nb2 proof.Term) proof.Term {
								return tEx(valTy(), tLam("nb3", valTy(), func(nb3 proof.Term) proof.Term {
									return tEq(heapTy(), tApps(tC("CoreGo.heapWrite"), ghApp(u), ad, u("nv")), tApps(L.mkGH, u("h"), u("t"), u("c"), nb0, nb1, nb2, nb3))
								}))
							}))
						}))
					}))))
		}),
		tLams(append(append([]tBnd{}, ghBnds...), tBnd{"idx", bvTy()}, tBnd{"nv", valTy()}), func(u func(string) proof.Term) proof.Term {
			return tLam("hi", tApp(L.isIdx, u("idx")), func(hi proof.Term) proof.Term {
				ad := tApps(tC("Nat.add"), L.nat6, tApp(tC("CoreGo.bvToNat"), u("idx")))
				mkEx := func(x proof.Term) proof.Term {
					return tEx(valTy(), tLam("nb0", valTy(), func(nb0 proof.Term) proof.Term {
						return tEx(valTy(), tLam("nb1", valTy(), func(nb1 proof.Term) proof.Term {
							return tEx(valTy(), tLam("nb2", valTy(), func(nb2 proof.Term) proof.Term {
								return tEx(valTy(), tLam("nb3", valTy(), func(nb3 proof.Term) proof.Term {
									return tEq(heapTy(), tApps(tC("CoreGo.heapWrite"), ghApp(u), x, u("nv")), tApps(L.mkGH, u("h"), u("t"), u("c"), nb0, nb1, nb2, nb3))
								}))
							}))
						}))
					}))
				}
				goal := tAnd(tApp(L.isDataAddr, ad), mkEx(ad))
				eqs := []proof.Term{tEq(bvTy(), u("idx"), L.bv0), tEq(bvTy(), u("idx"), L.bv1), tEq(bvTy(), u("idx"), L.bv2), tEq(bvTy(), u("idx"), L.bv3)}
				dataEqs := []proof.Term{L.nat2, L.nat3, L.nat4, L.nat6, L.nat7, L.nat8, L.nat9}
				introData := func(j int) proof.Term {
					var b func(i int) proof.Term
					b = func(i int) proof.Term {
						if i == len(dataEqs)-1 {
							return tRefl(natTy(), dataEqs[j])
						}
						r := make([]proof.Term, len(dataEqs)-i-1)
						for m := range r {
							r[m] = tEq(natTy(), dataEqs[j], dataEqs[i+1+m])
						}
						if i == j {
							return tOrInl(tEq(natTy(), dataEqs[j], dataEqs[i]), orChain(r...), tRefl(natTy(), dataEqs[j]))
						}
						return tOrInr(tEq(natTy(), dataEqs[j], dataEqs[i]), orChain(r...), b(i+1))
					}
					return b(0)
				}
				return splitOrList(eqs, goal, hi, func(k int, heq proof.Term) proof.Term {
					adVal := tApps(tC("Nat.add"), L.nat6, tApp(tC("CoreGo.bvToNat"), bvs03[k]))
					ws := []proof.Term{u("b0"), u("b1"), u("b2"), u("b3")}
					ws[k] = u("nv")
					hex := tExI(valTy(), tLam("nb0", valTy(), func(nb0 proof.Term) proof.Term {
						return tEx(valTy(), tLam("nb1", valTy(), func(nb1 proof.Term) proof.Term {
							return tEx(valTy(), tLam("nb2", valTy(), func(nb2 proof.Term) proof.Term {
								return tEx(valTy(), tLam("nb3", valTy(), func(nb3 proof.Term) proof.Term {
									return tEq(heapTy(), tApps(tC("CoreGo.heapWrite"), ghApp(u), adVal, u("nv")), tApps(L.mkGH, u("h"), u("t"), u("c"), nb0, nb1, nb2, nb3))
								}))
							}))
						}))
					}), ws[0], tExI(valTy(), tLam("nb1", valTy(), func(nb1 proof.Term) proof.Term {
						return tEx(valTy(), tLam("nb2", valTy(), func(nb2 proof.Term) proof.Term {
							return tEx(valTy(), tLam("nb3", valTy(), func(nb3 proof.Term) proof.Term {
								return tEq(heapTy(), tApps(tC("CoreGo.heapWrite"), ghApp(u), adVal, u("nv")), tApps(L.mkGH, u("h"), u("t"), u("c"), ws[0], nb1, nb2, nb3))
							}))
						}))
					}), ws[1], tExI(valTy(), tLam("nb2", valTy(), func(nb2 proof.Term) proof.Term {
						return tEx(valTy(), tLam("nb3", valTy(), func(nb3 proof.Term) proof.Term {
							return tEq(heapTy(), tApps(tC("CoreGo.heapWrite"), ghApp(u), adVal, u("nv")), tApps(L.mkGH, u("h"), u("t"), u("c"), ws[0], ws[1], nb2, nb3))
						}))
					}), ws[2], tExI(valTy(), tLam("nb3", valTy(), func(nb3 proof.Term) proof.Term {
						return tEq(heapTy(), tApps(tC("CoreGo.heapWrite"), ghApp(u), adVal, u("nv")), tApps(L.mkGH, u("h"), u("t"), u("c"), ws[0], ws[1], ws[2], nb3))
					}), ws[3], tRefl(heapTy(), tApps(L.mkGH, u("h"), u("t"), u("c"), ws[0], ws[1], ws[2], ws[3]))))))
					hp := tAndI(tApp(L.isDataAddr, adVal), mkEx(adVal), introData(3+k), hex)
					return tEqSubst(bvTy(), bvs03[k], u("idx"), func(x proof.Term) proof.Term {
						ax := tApps(tC("Nat.add"), L.nat6, tApp(tC("CoreGo.bvToNat"), x))
						return tAnd(tApp(L.isDataAddr, ax), mkEx(ax))
					}, hp, tEqSymm(bvTy(), u("idx"), bvs03[k], heq))
				})
			})
		}))
	_ = ghReadIdx; _ = ghWriteIdx; _ = nats69

	// ---- Concrete GlobalOK definition ----
	muEntry := func(owner, muVC proof.Term) proof.Term {
		st := tApps(tC("Option.rec", tL1), natTy(), tLam("_", optTy(natTy()), func(proof.Term) proof.Term { return muTy() }),
			tApp(tC("CoreGo.MutexState.unlocked"), muVC),
			tLam("o", natTy(), func(o proof.Term) proof.Term { return tApp(tC("CoreGo.MutexState.locked"), o) }),
			owner)
		return mkList(prodTy(natTy(), muTy()), mkPair(natTy(), muTy(), L.nat0, st))
	}
	chEntry := func(buf proof.Term) proof.Term {
		cs := tApps(tC("CoreGo.ChanState.mk"), L.nat2, mkBool(false), buf, L.emptyVC)
		return mkList(prodTy(natTy(), chTy()), mkPair(natTy(), chTy(), L.nat10, cs))
	}
	gOK := e.def("RB.GlobalOK", tArrs(natTy(), vcTy(), optTy(natTy()), gTy(), tProp),
		tLams([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tGUnpack(v("g"), func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
				return tEx(bvTy(), tLam("h", bvTy(), func(h proof.Term) proof.Term {
					return tEx(bvTy(), tLam("t", bvTy(), func(t proof.Term) proof.Term {
						return tEx(bvTy(), tLam("c", bvTy(), func(c proof.Term) proof.Term {
							return tEx(valTy(), tLam("b0", valTy(), func(b0 proof.Term) proof.Term {
								return tEx(valTy(), tLam("b1", valTy(), func(b1 proof.Term) proof.Term {
									return tEx(valTy(), tLam("b2", valTy(), func(b2 proof.Term) proof.Term {
										return tEx(valTy(), tLam("b3", valTy(), func(b3 proof.Term) proof.Term {
											return tEx(listTy(chEntryTy()), tLam("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
												return tAnd(tApp(L.isIdx, h),
													tAnd(tApp(L.isIdx, t),
														tAnd(tApp(L.isCnt, c),
															tAnd(tApps(L.allAccOK, v("tS"), v("muVC"), ps),
																tAnd(tEq(heapTy(), gh, tApps(L.mkGH, h, t, c, b0, b1, b2, b3)),
																	tAnd(tEq(muMapTy(), ms, muEntry(v("owner"), v("muVC"))),
																		tEq(chMapTy(), cs, chEntry(buf))))))))
											}))
										}))
									}))
								}))
							}))
						}))
					}))
				}))
			})
		}))

	G := e.buildRingBufGlobalLib(L, I, gOK)
	return e.buildRingBufProof(
		p, entryID, prop, L, I, G,
		fnDef, fnBodyRaw, fnBodyDef, fnParamsDef, fnLkDef,
		hlHWEq, hlHWNe,
		[6]proof.Term{ghRead0, ghRead1, ghRead2, ghRead3, ghRead4, ghRead5},
		[5]proof.Term{proof.Term{}, proof.Term{}, ghWrite2, ghWrite3, ghWrite4},
		ghReadIdx, ghWriteIdx,
		rewriteBVs,
	)
}
