//go:build verify

package ringbuf

import (
	"fmt"

	"github.com/mtaufen/go-verify/proof"
)

// symFact tracks one known local-heap variable fact inside a symbolic thread state.
type symFact struct {
	id   int
	kind string // "exact", "cnt", "idx", "anyInt", "anyVal"
	val  proof.Term
}

func (f symFact) toLH() lhFact { return lhFact{id: f.id, kind: f.kind, val: f.val} }

func symFactSet(facts []symFact, nf symFact) []symFact {
	out := make([]symFact, 0, len(facts)+1)
	replaced := false
	for _, f := range facts {
		if f.id == nf.id {
			out = append(out, nf)
			replaced = true
		} else {
			out = append(out, f)
		}
	}
	if !replaced {
		out = append(out, nf)
	}
	return out
}

func symFactFind(facts []symFact, id int) (symFact, int) {
	for i, f := range facts {
		if f.id == id {
			return f, i
		}
	}
	return symFact{}, -1
}

// symFactsProp converts `facts` into a proof.Term of type `Heap -> Prop`.
func (c *rbCtx) symFactsProp(facts []symFact) proof.Term {
	lhf := make([]lhFact, len(facts))
	for i, f := range facts {
		lhf[i] = f.toLH()
	}
	if len(lhf) >= 2 {
		return c.lhSliceDef(lhf)
	}
	return tLam("lh", heapTy(), func(lh proof.Term) proof.Term { return c.buildLHProp(lh, lhf) })
}

func (c *rbCtx) symFactsOf(lh proof.Term, facts []symFact) proof.Term {
	lhf := make([]lhFact, len(facts))
	for i, f := range facts {
		lhf[i] = f.toLH()
	}
	return c.buildLHProp(lh, lhf)
}

func (c *rbCtx) symUnpack(lh proof.Term, facts []symFact, h proof.Term) []proof.Term {
	lhf := make([]lhFact, len(facts))
	for i, f := range facts {
		lhf[i] = f.toLH()
	}
	return c.unpackLHProp(lh, lhf, h)
}

func (c *rbCtx) symPack(lh proof.Term, facts []symFact, hs []proof.Term) proof.Term {
	lhf := make([]lhFact, len(facts))
	for i, f := range facts {
		lhf[i] = f.toLH()
	}
	return c.packLHProp(lh, lhf, hs)
}

// carryFacts proves `newFacts` on `wrH(lh, wrID, wrVal)` given `hOld` for `oldFacts` on `lh`
// and `hNew` for the newly written fact (if `wrID` appears in `newFacts`).
func (c *rbCtx) carryFacts(lh, wrID proof.Term, wrIDInt int, wrVal proof.Term, oldFacts []symFact, hOld proof.Term, newFacts []symFact, hNew proof.Term) proof.Term {
	oldHs := c.symUnpack(lh, oldFacts, hOld)
	newHs := make([]proof.Term, len(newFacts))
	for i, nf := range newFacts {
		if nf.id == wrIDInt {
			newHs[i] = hNew
			continue
		}
		_, oi := symFactFind(oldFacts, nf.id)
		if oi < 0 {
			panic(fmt.Sprintf("carryFacts: missing old fact for id %d", nf.id))
		}
		newHs[i] = c.proveHLLookupAfterWrite(lh, wrID, wrIDInt, wrVal, nf.toLH(), oldHs[oi])
	}
	return c.symPack(c.wrH(lh, wrID, wrVal), newFacts, newHs)
}

// projectFacts proves a subset of `oldFacts` on the SAME `lh`.
func (c *rbCtx) projectFacts(lh proof.Term, oldFacts []symFact, hOld proof.Term, newFacts []symFact) proof.Term {
	oldHs := c.symUnpack(lh, oldFacts, hOld)
	newHs := make([]proof.Term, len(newFacts))
	for i, nf := range newFacts {
		_, oi := symFactFind(oldFacts, nf.id)
		if oi < 0 {
			panic(fmt.Sprintf("projectFacts: missing old fact for id %d", nf.id))
		}
		newHs[i] = oldHs[oi]
	}
	return c.symPack(lh, newFacts, newHs)
}

// bindParamsFacts proves `newFacts` on `bindParams slh dsts vals` (for length 0, 1, or 2).
func (c *rbCtx) bindParamsFacts(slh proof.Term, dsts []int, vals []proof.Term, oldFacts []symFact, hOld proof.Term, newFacts []symFact, newValHs []proof.Term) proof.Term {
	curH := slh
	curFacts := oldFacts
	curProof := hOld
	for i, d := range dsts {
		dT := c.nat(d)
		vT := vals[i]
		var nf symFact
		var hNF proof.Term
		if i < len(newValHs) && newValHs[i].Kind != "" {
			nf = symFact{id: d, kind: "anyVal", val: vT}
			hNF = newValHs[i]
		}
		_ = nf; _ = hNF
		// Keep oldFacts whose id != d
		nextFacts := make([]symFact, 0, len(curFacts))
		for _, f := range curFacts {
			if f.id != d {
				nextFacts = append(nextFacts, f)
			}
		}
		curProof = c.carryFacts(curH, dT, d, vT, curFacts, curProof, nextFacts, proof.Term{})
		curH = c.wrH(curH, dT, vT)
		curFacts = nextFacts
	}
	return c.projectFacts(curH, curFacts, curProof, newFacts)
}

// rbDecodeLitBV extracts a BV64 literal from `Expr.lit (Lit.int bv true)`.
func (c *rbCtx) decodeIntExpr(ex proof.Term) (proof.Term, bool) {
	hd, ea := tUnfold(ex)
	if hd.Name == "CoreGo.Expr.lit" && len(ea) == 1 {
		lhd, la := tUnfold(ea[0])
		if lhd.Name == "CoreGo.Lit.int" && len(la) == 2 {
			return c.rw(la[0]), true
		}
	}
	return proof.Term{}, false
}

func (c *rbCtx) decodeIdentID(ex proof.Term) (int, proof.Term, bool) {
	hd, ea := tUnfold(ex)
	if hd.Name == "CoreGo.Expr.ident" && len(ea) == 2 {
		if id, ok := tDecodeNat(ea[0]); ok {
			return id, c.rw(ea[1]), true
		}
	}
	return 0, proof.Term{}, false
}

// postThSpec represents one concrete post-spawn thread PC definition.
type postThSpec struct {
	name    string
	holds   bool
	stmt    proof.Term // concrete Stmt (interned via c.rw)
	facts   []symFact
	fsMode  string // "nil", "len", "cap", "push1", "push2", "pop"
	isGo    bool
	isSkip  bool
	pred    proof.Term // (tS : Nat) -> (muVC : VClock) -> (owner : Option Nat) -> (th : ThreadState) -> Prop
	stepGen func(targetPCs []postThSpec, idx int) proof.Term
}

// Helper: define `RB.FreeTh` and `RB.HeldTh` once inside `rbCtx`.
type thWrappers struct {
	freeTh proof.Term // (tS : Nat) -> (owner : Option Nat) -> (st : Stmt) -> (lhP : Heap -> Prop) -> (fsP : List CallFrame -> Prop) -> ThreadState -> Prop
	heldTh proof.Term // (tS : Nat) -> (muVC : VClock) -> (owner : Option Nat) -> (st : Stmt) -> (lhP : Heap -> Prop) -> (fsP : List CallFrame -> Prop) -> ThreadState -> Prop
	heldCM proof.Term // (tS : Nat) -> (muVC : VClock) -> (owner : Option Nat) -> (st : Stmt) -> (lhP : Heap -> Prop) -> (fsP : List CallFrame -> Prop) -> (cmP : Heap -> Heap -> Prop) -> (gh : Heap) -> ThreadState -> Prop
	freeI  proof.Term
	heldI  proof.Term
}

func (c *rbCtx) buildThWrappers() thWrappers {
	e := c.e
	w := thWrappers{}
	lhPTy := tArr(heapTy(), tProp)
	fsPTy := tArr(listTy(frTy()), tProp)
	cmPTy := tArrs(heapTy(), heapTy(), tProp)
	w.freeTh = e.def("RB.FreeTh",
		tArrs(natTy(), optTy(natTy()), stmtTy(), lhPTy, fsPTy, thTy(), tProp),
		tLams([]tBnd{{"tS", natTy()}, {"owner", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
			return tEx(natTy(), tLam("tid", natTy(), func(tid proof.Term) proof.Term {
				return tEx(heapTy(), tLam("lh", heapTy(), func(lh proof.Term) proof.Term {
					return tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tEx(listTy(frTy()), tLam("fs", listTy(frTy()), func(fs proof.Term) proof.Term {
							return tAnd(tEq(thTy(), v("th"), mkTh(tid, v("st"), c.mkLocF(lh, vc, fs))),
								tAnd(c.L.natLe(v("tS"), c.L.vcGet(vc, c.L.nat0)),
									tAnd(tNot(tEq(optTy(natTy()), v("owner"), mkSome(natTy(), tid))),
										tAnd(tApp(v("lhP"), lh), tApp(v("fsP"), fs)))))
						}))
					}))
				}))
			}))
		}))
	w.heldTh = e.def("RB.HeldTh",
		tArrs(natTy(), vcTy(), optTy(natTy()), stmtTy(), lhPTy, fsPTy, thTy(), tProp),
		tLams([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
			return tEx(natTy(), tLam("tid", natTy(), func(tid proof.Term) proof.Term {
				return tEx(heapTy(), tLam("lh", heapTy(), func(lh proof.Term) proof.Term {
					return tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tEx(listTy(frTy()), tLam("fs", listTy(frTy()), func(fs proof.Term) proof.Term {
							return tAnd(tEq(thTy(), v("th"), mkTh(tid, v("st"), c.mkLocF(lh, vc, fs))),
								tAnd(c.L.natLe(v("tS"), c.L.vcGet(vc, c.L.nat0)),
									tAnd(tEq(optTy(natTy()), v("owner"), mkSome(natTy(), tid)),
										tAnd(tEq(vcTy(), vc, v("muVC")),
											tAnd(tApp(v("lhP"), lh), tApp(v("fsP"), fs))))))
						}))
					}))
				}))
			}))
		}))
	w.heldCM = e.def("RB.HeldCM",
		tArrs(natTy(), vcTy(), optTy(natTy()), stmtTy(), lhPTy, fsPTy, cmPTy, heapTy(), thTy(), tProp),
		tLams([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"cmP", cmPTy}, {"gh", heapTy()}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
			return tEx(natTy(), tLam("tid", natTy(), func(tid proof.Term) proof.Term {
				return tEx(heapTy(), tLam("lh", heapTy(), func(lh proof.Term) proof.Term {
					return tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tEx(listTy(frTy()), tLam("fs", listTy(frTy()), func(fs proof.Term) proof.Term {
							return tAnd(tEq(thTy(), v("th"), mkTh(tid, v("st"), c.mkLocF(lh, vc, fs))),
								tAnd(c.L.natLe(v("tS"), c.L.vcGet(vc, c.L.nat0)),
									tAnd(tEq(optTy(natTy()), v("owner"), mkSome(natTy(), tid)),
										tAnd(tEq(vcTy(), vc, v("muVC")),
											tAnd(tApp(v("lhP"), lh), tAnd(tApp(v("fsP"), fs), tApps(v("cmP"), lh, v("gh"))))))))
						}))
					}))
				}))
			}))
		}))
	return w
}

func (c *rbCtx) packFreeThRaw(w thWrappers, tS, owner, st, lhP, fsP, th, tid, lh, vc, fs, hTh, hTS, hNoOwn, hLH, hFS proof.Term) proof.Term {
	_ = w
	mkB := func(tx, lx, vx, fx proof.Term) proof.Term {
		return tAnd(tEq(thTy(), th, mkTh(tx, st, c.mkLocF(lx, vx, fx))),
			tAnd(c.L.natLe(tS, c.L.vcGet(vx, c.L.nat0)),
				tAnd(tNot(tEq(optTy(natTy()), owner, mkSome(natTy(), tx))),
					tAnd(tApp(lhP, lx), tApp(fsP, fx)))))
	}
	p0 := tEq(thTy(), th, mkTh(tid, st, c.mkLocF(lh, vc, fs)))
	p1 := c.L.natLe(tS, c.L.vcGet(vc, c.L.nat0))
	p2 := tNot(tEq(optTy(natTy()), owner, mkSome(natTy(), tid)))
	p3 := tApp(lhP, lh)
	p4 := tApp(fsP, fs)
	hAnd := tAndI(p0, tAnd(p1, tAnd(p2, tAnd(p3, p4))), hTh,
		tAndI(p1, tAnd(p2, tAnd(p3, p4)), hTS,
			tAndI(p2, tAnd(p3, p4), hNoOwn,
				tAndI(p3, p4, hLH, hFS))))
	return tExI(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term {
		return tEx(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
			return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }))
			}))
		}))
	}), tid,
		tExI(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
			return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tid, lx, vx, fx) }))
			}))
		}), lh,
			tExI(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tid, lh, vx, fx) }))
			}), vc,
				tExI(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tid, lh, vc, fx) }), fs, hAnd))))
}

func (c *rbCtx) packHeldThRaw(w thWrappers, tS, muVC, owner, st, lhP, fsP, th, tid, lh, vc, fs, hTh, hTS, hOwn, hVC, hLH, hFS proof.Term) proof.Term {
	_ = w
	mkB := func(tx, lx, vx, fx proof.Term) proof.Term {
		return tAnd(tEq(thTy(), th, mkTh(tx, st, c.mkLocF(lx, vx, fx))),
			tAnd(c.L.natLe(tS, c.L.vcGet(vx, c.L.nat0)),
				tAnd(tEq(optTy(natTy()), owner, mkSome(natTy(), tx)),
					tAnd(tEq(vcTy(), vx, muVC),
						tAnd(tApp(lhP, lx), tApp(fsP, fx))))))
	}
	p0 := tEq(thTy(), th, mkTh(tid, st, c.mkLocF(lh, vc, fs)))
	p1 := c.L.natLe(tS, c.L.vcGet(vc, c.L.nat0))
	p2 := tEq(optTy(natTy()), owner, mkSome(natTy(), tid))
	p3 := tEq(vcTy(), vc, muVC)
	p4 := tApp(lhP, lh)
	p5 := tApp(fsP, fs)
	hAnd := tAndI(p0, tAnd(p1, tAnd(p2, tAnd(p3, tAnd(p4, p5)))), hTh,
		tAndI(p1, tAnd(p2, tAnd(p3, tAnd(p4, p5))), hTS,
			tAndI(p2, tAnd(p3, tAnd(p4, p5)), hOwn,
				tAndI(p3, tAnd(p4, p5), hVC,
					tAndI(p4, p5, hLH, hFS)))))
	return tExI(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term {
		return tEx(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
			return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }))
			}))
		}))
	}), tid,
		tExI(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
			return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tid, lx, vx, fx) }))
			}))
		}), lh,
			tExI(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tid, lh, vx, fx) }))
			}), vc,
				tExI(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tid, lh, vc, fx) }), fs, hAnd))))
}

func (c *rbCtx) unpackFreeThRaw(tS, owner, st, lhP, fsP, th, goal, h proof.Term,
	body func(tid, lh, vc, fs, hTh, hTS, hNoOwn, hLH, hFS proof.Term) proof.Term,
) proof.Term {
	mkB := func(tx, lx, vx, fx proof.Term) proof.Term {
		return tAnd(tEq(thTy(), th, mkTh(tx, st, c.mkLocF(lx, vx, fx))),
			tAnd(c.L.natLe(tS, c.L.vcGet(vx, c.L.nat0)),
				tAnd(tNot(tEq(optTy(natTy()), owner, mkSome(natTy(), tx))),
					tAnd(tApp(lhP, lx), tApp(fsP, fx)))))
	}
	return tExE(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term {
		return tEx(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
			return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }))
			}))
		}))
	}), goal, h, tLam("tx", natTy(), func(tx proof.Term) proof.Term {
		return tLam("e1", tEx(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
			return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }))
			}))
		})), func(e1 proof.Term) proof.Term {
			return tExE(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
				return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
					return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }))
				}))
			}), goal, e1, tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
				return tLam("e2", tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
					return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }))
				})), func(e2 proof.Term) proof.Term {
					return tExE(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
						return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }))
					}), goal, e2, tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
						return tLam("e3", tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) })), func(e3 proof.Term) proof.Term {
							return tExE(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }), goal, e3,
								tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
									return tLam("hc", mkB(tx, lx, vx, fx), func(hc proof.Term) proof.Term {
										p0 := tEq(thTy(), th, mkTh(tx, st, c.mkLocF(lx, vx, fx)))
										p1 := c.L.natLe(tS, c.L.vcGet(vx, c.L.nat0))
										p2 := tNot(tEq(optTy(natTy()), owner, mkSome(natTy(), tx)))
										p3 := tApp(lhP, lx)
										p4 := tApp(fsP, fx)
										r2 := tAnd(p2, tAnd(p3, p4))
										r1 := tAnd(p1, r2)
										h0 := tAndL(p0, r1, hc)
										c1 := tAndR(p0, r1, hc)
										h1 := tAndL(p1, r2, c1)
										c2 := tAndR(p1, r2, c1)
										h2 := tAndL(p2, tAnd(p3, p4), c2)
										c3 := tAndR(p2, tAnd(p3, p4), c2)
										return body(tx, lx, vx, fx, h0, h1, h2, tAndL(p3, p4, c3), tAndR(p3, p4, c3))
									})
								}))
						})
					}))
				})
			}))
		})
	}))
}

func (c *rbCtx) unpackHeldThRaw(tS, muVC, owner, st, lhP, fsP, th, goal, h proof.Term,
	body func(tid, lh, vc, fs, hTh, hTS, hOwn, hVC, hLH, hFS proof.Term) proof.Term,
) proof.Term {
	mkB := func(tx, lx, vx, fx proof.Term) proof.Term {
		return tAnd(tEq(thTy(), th, mkTh(tx, st, c.mkLocF(lx, vx, fx))),
			tAnd(c.L.natLe(tS, c.L.vcGet(vx, c.L.nat0)),
				tAnd(tEq(optTy(natTy()), owner, mkSome(natTy(), tx)),
					tAnd(tEq(vcTy(), vx, muVC),
						tAnd(tApp(lhP, lx), tApp(fsP, fx))))))
	}
	return tExE(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term {
		return tEx(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
			return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }))
			}))
		}))
	}), goal, h, tLam("tx", natTy(), func(tx proof.Term) proof.Term {
		return tLam("e1", tEx(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
			return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }))
			}))
		})), func(e1 proof.Term) proof.Term {
			return tExE(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
				return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
					return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }))
				}))
			}), goal, e1, tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
				return tLam("e2", tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
					return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }))
				})), func(e2 proof.Term) proof.Term {
					return tExE(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
						return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }))
					}), goal, e2, tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
						return tLam("e3", tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) })), func(e3 proof.Term) proof.Term {
							return tExE(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }), goal, e3,
								tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
									return tLam("hc", mkB(tx, lx, vx, fx), func(hc proof.Term) proof.Term {
										p0 := tEq(thTy(), th, mkTh(tx, st, c.mkLocF(lx, vx, fx)))
										p1 := c.L.natLe(tS, c.L.vcGet(vx, c.L.nat0))
										p2 := tEq(optTy(natTy()), owner, mkSome(natTy(), tx))
										p3 := tEq(vcTy(), vx, muVC)
										p4 := tApp(lhP, lx)
										p5 := tApp(fsP, fx)
										r3 := tAnd(p3, tAnd(p4, p5))
										r2 := tAnd(p2, r3)
										r1 := tAnd(p1, r2)
										h0 := tAndL(p0, r1, hc)
										c1 := tAndR(p0, r1, hc)
										h1 := tAndL(p1, r2, c1)
										c2 := tAndR(p1, r2, c1)
										h2 := tAndL(p2, r3, c2)
										c3 := tAndR(p2, r3, c2)
										h3 := tAndL(p3, tAnd(p4, p5), c3)
										c4 := tAndR(p3, tAnd(p4, p5), c3)
										return body(tx, lx, vx, fx, h0, h1, h2, h3, tAndL(p4, p5, c4), tAndR(p4, p5, c4))
									})
								}))
						})
					}))
				})
			}))
		})
	}))
}

type rbThCache struct {
	freeIntro   proof.Term
	freeElim    proof.Term
	heldIntro   proof.Term
	heldElim    proof.Term
	heldCMIntro proof.Term
	heldCMElim  proof.Term
}

var rbThCaches = map[*proof.Builder]*rbThCache{}

func (c *rbCtx) thCache(w thWrappers) *rbThCache {
	if tc, ok := rbThCaches[c.e.b]; ok {
		return tc
	}
	tc := &rbThCache{}
	rbThCaches[c.e.b] = tc
	e := c.e
	lhPTy := tArr(heapTy(), tProp)
	fsPTy := tArr(listTy(frTy()), tProp)
	tc.freeIntro = e.def("RB.FreeTh_intro",
		tPis([]tBnd{
			{"tS", natTy()}, {"owner", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"th", thTy()},
			{"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())},
		}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tEq(thTy(), v("th"), mkTh(v("tid"), v("st"), c.mkLocF(v("lh"), v("vc"), v("fs")))),
				c.L.natLe(v("tS"), c.L.vcGet(v("vc"), c.L.nat0)),
				tNot(tEq(optTy(natTy()), v("owner"), mkSome(natTy(), v("tid")))),
				tApp(v("lhP"), v("lh")),
				tApp(v("fsP"), v("fs")),
				tApps(w.freeTh, v("tS"), v("owner"), v("st"), v("lhP"), v("fsP"), v("th")))
		}),
		tLams([]tBnd{
			{"tS", natTy()}, {"owner", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"th", thTy()},
			{"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())},
		}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tEq(thTy(), v("th"), mkTh(v("tid"), v("st"), c.mkLocF(v("lh"), v("vc"), v("fs")))),
				c.L.natLe(v("tS"), c.L.vcGet(v("vc"), c.L.nat0)),
				tNot(tEq(optTy(natTy()), v("owner"), mkSome(natTy(), v("tid")))),
				tApp(v("lhP"), v("lh")),
				tApp(v("fsP"), v("fs")),
			}, func(hp []proof.Term) proof.Term {
				return c.packFreeThRaw(w, v("tS"), v("owner"), v("st"), v("lhP"), v("fsP"), v("th"),
					v("tid"), v("lh"), v("vc"), v("fs"), hp[0], hp[1], hp[2], hp[3], hp[4])
			})
		}))
	tc.heldIntro = e.def("RB.HeldTh_intro",
		tPis([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"th", thTy()},
			{"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())},
		}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tEq(thTy(), v("th"), mkTh(v("tid"), v("st"), c.mkLocF(v("lh"), v("vc"), v("fs")))),
				c.L.natLe(v("tS"), c.L.vcGet(v("vc"), c.L.nat0)),
				tEq(optTy(natTy()), v("owner"), mkSome(natTy(), v("tid"))),
				tEq(vcTy(), v("vc"), v("muVC")),
				tApp(v("lhP"), v("lh")),
				tApp(v("fsP"), v("fs")),
				tApps(w.heldTh, v("tS"), v("muVC"), v("owner"), v("st"), v("lhP"), v("fsP"), v("th")))
		}),
		tLams([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"th", thTy()},
			{"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())},
		}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tEq(thTy(), v("th"), mkTh(v("tid"), v("st"), c.mkLocF(v("lh"), v("vc"), v("fs")))),
				c.L.natLe(v("tS"), c.L.vcGet(v("vc"), c.L.nat0)),
				tEq(optTy(natTy()), v("owner"), mkSome(natTy(), v("tid"))),
				tEq(vcTy(), v("vc"), v("muVC")),
				tApp(v("lhP"), v("lh")),
				tApp(v("fsP"), v("fs")),
			}, func(hp []proof.Term) proof.Term {
				return c.packHeldThRaw(w, v("tS"), v("muVC"), v("owner"), v("st"), v("lhP"), v("fsP"), v("th"),
					v("tid"), v("lh"), v("vc"), v("fs"), hp[0], hp[1], hp[2], hp[3], hp[4], hp[5])
			})
		}))
	tc.freeElim = e.def("RB.FreeTh_elim",
		tPis([]tBnd{
			{"tS", natTy()}, {"owner", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"th", thTy()}, {"goal", tProp},
		}, func(v func(string) proof.Term) proof.Term {
			kTy := tPis([]tBnd{{"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}}, func(z func(string) proof.Term) proof.Term {
				return tArrs(
					tEq(thTy(), v("th"), mkTh(z("tid"), v("st"), c.mkLocF(z("lh"), z("vc"), z("fs")))),
					c.L.natLe(v("tS"), c.L.vcGet(z("vc"), c.L.nat0)),
					tNot(tEq(optTy(natTy()), v("owner"), mkSome(natTy(), z("tid")))),
					tApp(v("lhP"), z("lh")),
					tApp(v("fsP"), z("fs")),
					v("goal"))
			})
			return tArrs(tApps(w.freeTh, v("tS"), v("owner"), v("st"), v("lhP"), v("fsP"), v("th")), kTy, v("goal"))
		}),
		tLams([]tBnd{
			{"tS", natTy()}, {"owner", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"th", thTy()}, {"goal", tProp},
		}, func(v func(string) proof.Term) proof.Term {
			kTy := tPis([]tBnd{{"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}}, func(z func(string) proof.Term) proof.Term {
				return tArrs(
					tEq(thTy(), v("th"), mkTh(z("tid"), v("st"), c.mkLocF(z("lh"), z("vc"), z("fs")))),
					c.L.natLe(v("tS"), c.L.vcGet(z("vc"), c.L.nat0)),
					tNot(tEq(optTy(natTy()), v("owner"), mkSome(natTy(), z("tid")))),
					tApp(v("lhP"), z("lh")),
					tApp(v("fsP"), z("fs")),
					v("goal"))
			})
			return tLamPrems([]proof.Term{tApps(w.freeTh, v("tS"), v("owner"), v("st"), v("lhP"), v("fsP"), v("th")), kTy}, func(hp []proof.Term) proof.Term {
				return c.unpackFreeThRaw(v("tS"), v("owner"), v("st"), v("lhP"), v("fsP"), v("th"), v("goal"), hp[0],
					func(tid, lh, vc, fs, hTh, hTS, hNoOwn, hLH, hFS proof.Term) proof.Term {
						return tApps(hp[1], tid, lh, vc, fs, hTh, hTS, hNoOwn, hLH, hFS)
					})
			})
		}))
	tc.heldElim = e.def("RB.HeldTh_elim",
		tPis([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"th", thTy()}, {"goal", tProp},
		}, func(v func(string) proof.Term) proof.Term {
			kTy := tPis([]tBnd{{"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}}, func(z func(string) proof.Term) proof.Term {
				return tArrs(
					tEq(thTy(), v("th"), mkTh(z("tid"), v("st"), c.mkLocF(z("lh"), z("vc"), z("fs")))),
					c.L.natLe(v("tS"), c.L.vcGet(z("vc"), c.L.nat0)),
					tEq(optTy(natTy()), v("owner"), mkSome(natTy(), z("tid"))),
					tEq(vcTy(), z("vc"), v("muVC")),
					tApp(v("lhP"), z("lh")),
					tApp(v("fsP"), z("fs")),
					v("goal"))
			})
			return tArrs(tApps(w.heldTh, v("tS"), v("muVC"), v("owner"), v("st"), v("lhP"), v("fsP"), v("th")), kTy, v("goal"))
		}),
		tLams([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"th", thTy()}, {"goal", tProp},
		}, func(v func(string) proof.Term) proof.Term {
			kTy := tPis([]tBnd{{"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}}, func(z func(string) proof.Term) proof.Term {
				return tArrs(
					tEq(thTy(), v("th"), mkTh(z("tid"), v("st"), c.mkLocF(z("lh"), z("vc"), z("fs")))),
					c.L.natLe(v("tS"), c.L.vcGet(z("vc"), c.L.nat0)),
					tEq(optTy(natTy()), v("owner"), mkSome(natTy(), z("tid"))),
					tEq(vcTy(), z("vc"), v("muVC")),
					tApp(v("lhP"), z("lh")),
					tApp(v("fsP"), z("fs")),
					v("goal"))
			})
			return tLamPrems([]proof.Term{tApps(w.heldTh, v("tS"), v("muVC"), v("owner"), v("st"), v("lhP"), v("fsP"), v("th")), kTy}, func(hp []proof.Term) proof.Term {
				return c.unpackHeldThRaw(v("tS"), v("muVC"), v("owner"), v("st"), v("lhP"), v("fsP"), v("th"), v("goal"), hp[0],
					func(tid, lh, vc, fs, hTh, hTS, hOwn, hVC, hLH, hFS proof.Term) proof.Term {
						return tApps(hp[1], tid, lh, vc, fs, hTh, hTS, hOwn, hVC, hLH, hFS)
					})
			})
		}))
	cmPTy := tArrs(heapTy(), heapTy(), tProp)
	tc.heldCMIntro = e.def("RB.HeldCM_intro",
		tPis([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"cmP", cmPTy}, {"gh", heapTy()}, {"th", thTy()},
			{"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())},
		}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tEq(thTy(), v("th"), mkTh(v("tid"), v("st"), c.mkLocF(v("lh"), v("vc"), v("fs")))),
				c.L.natLe(v("tS"), c.L.vcGet(v("vc"), c.L.nat0)),
				tEq(optTy(natTy()), v("owner"), mkSome(natTy(), v("tid"))),
				tEq(vcTy(), v("vc"), v("muVC")),
				tApp(v("lhP"), v("lh")),
				tApp(v("fsP"), v("fs")),
				tApps(v("cmP"), v("lh"), v("gh")),
				tApps(w.heldCM, v("tS"), v("muVC"), v("owner"), v("st"), v("lhP"), v("fsP"), v("cmP"), v("gh"), v("th")))
		}),
		tLams([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"cmP", cmPTy}, {"gh", heapTy()}, {"th", thTy()},
			{"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())},
		}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tEq(thTy(), v("th"), mkTh(v("tid"), v("st"), c.mkLocF(v("lh"), v("vc"), v("fs")))),
				c.L.natLe(v("tS"), c.L.vcGet(v("vc"), c.L.nat0)),
				tEq(optTy(natTy()), v("owner"), mkSome(natTy(), v("tid"))),
				tEq(vcTy(), v("vc"), v("muVC")),
				tApp(v("lhP"), v("lh")),
				tApp(v("fsP"), v("fs")),
				tApps(v("cmP"), v("lh"), v("gh")),
			}, func(hp []proof.Term) proof.Term {
				return c.packHeldCMRaw(v("tS"), v("muVC"), v("owner"), v("st"), v("lhP"), v("fsP"), v("cmP"), v("gh"), v("th"),
					v("tid"), v("lh"), v("vc"), v("fs"), hp[0], hp[1], hp[2], hp[3], hp[4], hp[5], hp[6])
			})
		}))
	tc.heldCMElim = e.def("RB.HeldCM_elim",
		tPis([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"cmP", cmPTy}, {"gh", heapTy()}, {"th", thTy()}, {"goal", tProp},
		}, func(v func(string) proof.Term) proof.Term {
			kTy := tPis([]tBnd{{"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}}, func(z func(string) proof.Term) proof.Term {
				return tArrs(
					tEq(thTy(), v("th"), mkTh(z("tid"), v("st"), c.mkLocF(z("lh"), z("vc"), z("fs")))),
					c.L.natLe(v("tS"), c.L.vcGet(z("vc"), c.L.nat0)),
					tEq(optTy(natTy()), v("owner"), mkSome(natTy(), z("tid"))),
					tEq(vcTy(), z("vc"), v("muVC")),
					tApp(v("lhP"), z("lh")),
					tApp(v("fsP"), z("fs")),
					tApps(v("cmP"), z("lh"), v("gh")),
					v("goal"))
			})
			return tArrs(tApps(w.heldCM, v("tS"), v("muVC"), v("owner"), v("st"), v("lhP"), v("fsP"), v("cmP"), v("gh"), v("th")), kTy, v("goal"))
		}),
		tLams([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())}, {"st", stmtTy()}, {"lhP", lhPTy}, {"fsP", fsPTy}, {"cmP", cmPTy}, {"gh", heapTy()}, {"th", thTy()}, {"goal", tProp},
		}, func(v func(string) proof.Term) proof.Term {
			kTy := tPis([]tBnd{{"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}}, func(z func(string) proof.Term) proof.Term {
				return tArrs(
					tEq(thTy(), v("th"), mkTh(z("tid"), v("st"), c.mkLocF(z("lh"), z("vc"), z("fs")))),
					c.L.natLe(v("tS"), c.L.vcGet(z("vc"), c.L.nat0)),
					tEq(optTy(natTy()), v("owner"), mkSome(natTy(), z("tid"))),
					tEq(vcTy(), z("vc"), v("muVC")),
					tApp(v("lhP"), z("lh")),
					tApp(v("fsP"), z("fs")),
					tApps(v("cmP"), z("lh"), v("gh")),
					v("goal"))
			})
			return tLamPrems([]proof.Term{tApps(w.heldCM, v("tS"), v("muVC"), v("owner"), v("st"), v("lhP"), v("fsP"), v("cmP"), v("gh"), v("th")), kTy}, func(hp []proof.Term) proof.Term {
				return c.unpackHeldCMRaw(v("tS"), v("muVC"), v("owner"), v("st"), v("lhP"), v("fsP"), v("cmP"), v("gh"), v("th"), v("goal"), hp[0],
					func(tid, lh, vc, fs, hTh, hTS, hOwn, hVC, hLH, hFS, hCM proof.Term) proof.Term {
						return tApps(hp[1], tid, lh, vc, fs, hTh, hTS, hOwn, hVC, hLH, hFS, hCM)
					})
			})
		}))
	return tc
}

func (c *rbCtx) packHeldCMRaw(tS, muVC, owner, st, lhP, fsP, cmP, gh, th, tid, lh, vc, fs, hTh, hTS, hOwn, hVC, hLH, hFS, hCM proof.Term) proof.Term {
	mkB := func(tx, lx, vx, fx proof.Term) proof.Term {
		return tAnd(tEq(thTy(), th, mkTh(tx, st, c.mkLocF(lx, vx, fx))),
			tAnd(c.L.natLe(tS, c.L.vcGet(vx, c.L.nat0)),
				tAnd(tEq(optTy(natTy()), owner, mkSome(natTy(), tx)),
					tAnd(tEq(vcTy(), vx, muVC),
						tAnd(tApp(lhP, lx), tAnd(tApp(fsP, fx), tApps(cmP, lx, gh)))))))
	}
	p0 := tEq(thTy(), th, mkTh(tid, st, c.mkLocF(lh, vc, fs)))
	p1 := c.L.natLe(tS, c.L.vcGet(vc, c.L.nat0))
	p2 := tEq(optTy(natTy()), owner, mkSome(natTy(), tid))
	p3 := tEq(vcTy(), vc, muVC)
	p4 := tApp(lhP, lh)
	p5 := tApp(fsP, fs)
	p6 := tApps(cmP, lh, gh)
	hAnd := tAndI(p0, tAnd(p1, tAnd(p2, tAnd(p3, tAnd(p4, tAnd(p5, p6))))), hTh,
		tAndI(p1, tAnd(p2, tAnd(p3, tAnd(p4, tAnd(p5, p6)))), hTS,
			tAndI(p2, tAnd(p3, tAnd(p4, tAnd(p5, p6))), hOwn,
				tAndI(p3, tAnd(p4, tAnd(p5, p6)), hVC,
					tAndI(p4, tAnd(p5, p6), hLH,
						tAndI(p5, p6, hFS, hCM))))))
	return tExI(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term {
		return tEx(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
			return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }))
			}))
		}))
	}), tid,
		tExI(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
			return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tid, lx, vx, fx) }))
			}))
		}), lh,
			tExI(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tid, lh, vx, fx) }))
			}), vc,
				tExI(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tid, lh, vc, fx) }), fs, hAnd))))
}

func (c *rbCtx) unpackHeldCMRaw(tS, muVC, owner, st, lhP, fsP, cmP, gh, th, goal, h proof.Term,
	body func(tid, lh, vc, fs, hTh, hTS, hOwn, hVC, hLH, hFS, hCM proof.Term) proof.Term,
) proof.Term {
	mkB := func(tx, lx, vx, fx proof.Term) proof.Term {
		return tAnd(tEq(thTy(), th, mkTh(tx, st, c.mkLocF(lx, vx, fx))),
			tAnd(c.L.natLe(tS, c.L.vcGet(vx, c.L.nat0)),
				tAnd(tEq(optTy(natTy()), owner, mkSome(natTy(), tx)),
					tAnd(tEq(vcTy(), vx, muVC),
						tAnd(tApp(lhP, lx), tAnd(tApp(fsP, fx), tApps(cmP, lx, gh)))))))
	}
	return tExE(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term {
		return tEx(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
			return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }))
			}))
		}))
	}), goal, h, tLam("tx", natTy(), func(tx proof.Term) proof.Term {
		return tLam("e1", tEx(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
			return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
				return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }))
			}))
		})), func(e1 proof.Term) proof.Term {
			return tExE(heapTy(), tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
				return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
					return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }))
				}))
			}), goal, e1, tLam("lx", heapTy(), func(lx proof.Term) proof.Term {
				return tLam("e2", tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
					return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }))
				})), func(e2 proof.Term) proof.Term {
					return tExE(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
						return tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }))
					}), goal, e2, tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
						return tLam("e3", tEx(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) })), func(e3 proof.Term) proof.Term {
							return tExE(listTy(frTy()), tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term { return mkB(tx, lx, vx, fx) }), goal, e3,
								tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
									return tLam("hc", mkB(tx, lx, vx, fx), func(hc proof.Term) proof.Term {
										p0 := tEq(thTy(), th, mkTh(tx, st, c.mkLocF(lx, vx, fx)))
										p1 := c.L.natLe(tS, c.L.vcGet(vx, c.L.nat0))
										p2 := tEq(optTy(natTy()), owner, mkSome(natTy(), tx))
										p3 := tEq(vcTy(), vx, muVC)
										p4 := tApp(lhP, lx)
										p5 := tApp(fsP, fx)
										p6 := tApps(cmP, lx, gh)
										r4 := tAnd(p4, tAnd(p5, p6))
										r3 := tAnd(p3, r4)
										r2 := tAnd(p2, r3)
										r1 := tAnd(p1, r2)
										h0 := tAndL(p0, r1, hc)
										c1 := tAndR(p0, r1, hc)
										h1 := tAndL(p1, r2, c1)
										c2 := tAndR(p1, r2, c1)
										h2 := tAndL(p2, r3, c2)
										c3 := tAndR(p2, r3, c2)
										h3 := tAndL(p3, r4, c3)
										c4 := tAndR(p3, r4, c3)
										h4 := tAndL(p4, tAnd(p5, p6), c4)
										c5 := tAndR(p4, tAnd(p5, p6), c4)
										return body(tx, lx, vx, fx, h0, h1, h2, h3, h4, tAndL(p5, p6, c5), tAndR(p5, p6, c5))
									})
								}))
						})
					}))
				})
			}))
		})
	}))
}

func (c *rbCtx) packFreeTh(w thWrappers, tS, owner, st, lhP, fsP, th, tid, lh, vc, fs, hTh, hTS, hNoOwn, hLH, hFS proof.Term) proof.Term {
	tc := c.thCache(w)
	return tApps(tc.freeIntro, tS, owner, st, lhP, fsP, th, tid, lh, vc, fs, hTh, hTS, hNoOwn, hLH, hFS)
}

func (c *rbCtx) packHeldTh(w thWrappers, tS, muVC, owner, st, lhP, fsP, th, tid, lh, vc, fs, hTh, hTS, hOwn, hVC, hLH, hFS proof.Term) proof.Term {
	tc := c.thCache(w)
	return tApps(tc.heldIntro, tS, muVC, owner, st, lhP, fsP, th, tid, lh, vc, fs, hTh, hTS, hOwn, hVC, hLH, hFS)
}

func (c *rbCtx) packHeldCM(w thWrappers, tS, muVC, owner, st, lhP, fsP, cmP, gh, th, tid, lh, vc, fs, hTh, hTS, hOwn, hVC, hLH, hFS, hCM proof.Term) proof.Term {
	tc := c.thCache(w)
	return tApps(tc.heldCMIntro, tS, muVC, owner, st, lhP, fsP, cmP, gh, th, tid, lh, vc, fs, hTh, hTS, hOwn, hVC, hLH, hFS, hCM)
}

func (c *rbCtx) unpackFreeTh(tS, owner, st, lhP, fsP, th, goal, h proof.Term,
	body func(tid, lh, vc, fs, hTh, hTS, hNoOwn, hLH, hFS proof.Term) proof.Term,
) proof.Term {
	tc := c.thCache(thWrappers{freeTh: tC("RB.FreeTh"), heldTh: tC("RB.HeldTh"), heldCM: tC("RB.HeldCM")})
	k := tLams([]tBnd{{"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}}, func(z func(string) proof.Term) proof.Term {
		return tLamPrems([]proof.Term{
			tEq(thTy(), th, mkTh(z("tid"), st, c.mkLocF(z("lh"), z("vc"), z("fs")))),
			c.L.natLe(tS, c.L.vcGet(z("vc"), c.L.nat0)),
			tNot(tEq(optTy(natTy()), owner, mkSome(natTy(), z("tid")))),
			tApp(lhP, z("lh")),
			tApp(fsP, z("fs")),
		}, func(hp []proof.Term) proof.Term {
			return body(z("tid"), z("lh"), z("vc"), z("fs"), hp[0], hp[1], hp[2], hp[3], hp[4])
		})
	})
	return tApps(tc.freeElim, tS, owner, st, lhP, fsP, th, goal, h, k)
}

func (c *rbCtx) unpackHeldTh(tS, muVC, owner, st, lhP, fsP, th, goal, h proof.Term,
	body func(tid, lh, vc, fs, hTh, hTS, hOwn, hVC, hLH, hFS proof.Term) proof.Term,
) proof.Term {
	tc := c.thCache(thWrappers{freeTh: tC("RB.FreeTh"), heldTh: tC("RB.HeldTh"), heldCM: tC("RB.HeldCM")})
	k := tLams([]tBnd{{"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}}, func(z func(string) proof.Term) proof.Term {
		return tLamPrems([]proof.Term{
			tEq(thTy(), th, mkTh(z("tid"), st, c.mkLocF(z("lh"), z("vc"), z("fs")))),
			c.L.natLe(tS, c.L.vcGet(z("vc"), c.L.nat0)),
			tEq(optTy(natTy()), owner, mkSome(natTy(), z("tid"))),
			tEq(vcTy(), z("vc"), muVC),
			tApp(lhP, z("lh")),
			tApp(fsP, z("fs")),
		}, func(hp []proof.Term) proof.Term {
			return body(z("tid"), z("lh"), z("vc"), z("fs"), hp[0], hp[1], hp[2], hp[3], hp[4], hp[5])
		})
	})
	return tApps(tc.heldElim, tS, muVC, owner, st, lhP, fsP, th, goal, h, k)
}

func (c *rbCtx) unpackHeldCM(tS, muVC, owner, st, lhP, fsP, cmP, gh, th, goal, h proof.Term,
	body func(tid, lh, vc, fs, hTh, hTS, hOwn, hVC, hLH, hFS, hCM proof.Term) proof.Term,
) proof.Term {
	tc := c.thCache(thWrappers{freeTh: tC("RB.FreeTh"), heldTh: tC("RB.HeldTh"), heldCM: tC("RB.HeldCM")})
	k := tLams([]tBnd{{"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}}, func(z func(string) proof.Term) proof.Term {
		return tLamPrems([]proof.Term{
			tEq(thTy(), th, mkTh(z("tid"), st, c.mkLocF(z("lh"), z("vc"), z("fs")))),
			c.L.natLe(tS, c.L.vcGet(z("vc"), c.L.nat0)),
			tEq(optTy(natTy()), owner, mkSome(natTy(), z("tid"))),
			tEq(vcTy(), z("vc"), muVC),
			tApp(lhP, z("lh")),
			tApp(fsP, z("fs")),
			tApps(cmP, z("lh"), gh),
		}, func(hp []proof.Term) proof.Term {
			return body(z("tid"), z("lh"), z("vc"), z("fs"), hp[0], hp[1], hp[2], hp[3], hp[4], hp[5], hp[6])
		})
	})
	return tApps(tc.heldCMElim, tS, muVC, owner, st, lhP, fsP, cmP, gh, th, goal, h, k)
}
