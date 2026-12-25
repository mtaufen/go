//go:build verify

package ringbuf

import (
	"fmt"

	"github.com/mtaufen/go-verify/proof"
)

// rbVCLib bundles the proven Nat, VClock, Access/DRF, and concrete BV64(0..4)
// helper definitions used by ringbuf_proof.go. Zero DeclAxiom.
type rbVCLib struct {
	nat0, nat1, nat2, nat3, nat4, nat5, nat6, nat7, nat8, nat9, nat10 proof.Term
	bv0, bv1, bv2, bv3, bv4                                           proof.Term
	vi0, vi1, vi2, vi3, vi4                                           proof.Term
	emptyVC                                                           proof.Term

	boolCasesEq func(cond proof.Term, mot func(proof.Term) proof.Term, ht, hf proof.Term) proof.Term
	iteNat      func(c, th, el proof.Term) proof.Term
	natLe       func(a, b proof.Term) proof.Term
	natLeRefl   func(n proof.Term) proof.Term
	natLeStep   func(n, m, h proof.Term) proof.Term
	vcGet       func(vc, t proof.Term) proof.Term
	vcSet       func(vc, k, v proof.Term) proof.Term
	vcTick      func(vc, t proof.Term) proof.Term
	vcJoin      func(a, b proof.Term) proof.Term
	vcLess      func(a, b proof.Term) proof.Term
	natBeq      func(a, b proof.Term) proof.Term
	natLeb      func(a, b proof.Term) proof.Term
	natLtb      func(a, b proof.Term) proof.Term
	natSub      func(a, b proof.Term) proof.Term
	natMax      func(a, b proof.Term) proof.Term
	natIsZero   func(n proof.Term) proof.Term
	natPred     func(n proof.Term) proof.Term
	boolAnd     func(a, b proof.Term) proof.Term
	boolOr      func(a, b proof.Term) proof.Term
	boolNot     func(a proof.Term) proof.Term

	// Core Nat lemmas
	natBeqSound     proof.Term
	natBeqSelf      proof.Term
	natBeqSymm      proof.Term
	natBeqFalseNe   proof.Term
	natSubZeroL     proof.Term
	natSubSuccSucc  proof.Term
	natSubSelf      proof.Term
	natSubSuccOfLe  proof.Term
	natLeTrans      proof.Term
	natLeOfLeb      proof.Term
	natLebOfLe      proof.Term
	natLeOfLebFalse proof.Term
	natLtbFalseOfLe proof.Term
	natLeMaxL       proof.Term
	natLeMaxR       proof.Term
	natLeZero       proof.Term
	natLeSuccBoth   proof.Term
	natLeConcrete   func(a, b int) proof.Term

	// VClock lemmas
	vcGetVCSet   proof.Term
	vcGetTickGe  proof.Term
	vcGetTickEq  proof.Term
	vcGetTickNe  proof.Term
	vcGetJoinL   proof.Term
	vcGetJoinR   proof.Term
	vcLessRefl   proof.Term
	vcLessTrans  proof.Term
	vcLessTickR  proof.Term
	vcLessJoinL  proof.Term
	vcLessJoinR  proof.Term
	vcGetGeSpawn proof.Term

	// Access / DRF lemmas
	isImmAddr     proof.Term
	isDataAddr    proof.Term
	accOK         proof.Term
	allAccOK      proof.Term
	accOKMono     proof.Term
	allAccOKMono  proof.Term
	conflictFalse proof.Term
	hasRaceFalse  proof.Term
	boolAndFalseL proof.Term
	boolAndFalseR proof.Term
	boolOrFalse   proof.Term

	// Injectivity / distinctness lemmas
	eqOptMuSomeInj proof.Term
	muUnlkNeLck    proof.Term
	muLckNeUnlk    proof.Term
	muUnlkInj      proof.Term
	muLckInj       proof.Term
	optChSomeInj   proof.Term
	chStateClosedI proof.Term
	chStateCapInj  proof.Term
	eqBoolTNeF     proof.Term
	eqBoolFNeT     proof.Term
	optValSomeInj  proof.Term
	optValNeNone   proof.Term
	optValsSomeInj proof.Term
	optFnSomeInj   proof.Term
	valPtrInj      proof.Term
	valPtrNeNil    proof.Term
	valPtrNeInt    proof.Term
	valIntNePtr    proof.Term
	valMuInj       proof.Term
	valChInj       proof.Term
	valBoolInj     proof.Term
	valIntInjBV    proof.Term
	valIntInjS     proof.Term
	natSuccInj     proof.Term
	natZeroNeSucc  proof.Term
	natSuccNeZero  proof.Term
	accKindRNeW    proof.Term
	accKindWNeR    proof.Term
	immNeData      proof.Term // ∀ a, isImmAddr a → isDataAddr a → False

	// Concrete ringbuf data predicates & BV64(0..4) arithmetic
	isIdx     proof.Term
	isCnt     proof.Term
	isCntPos  proof.Term
	isCntNot4 proof.Term
	mkGH      proof.Term
	bvEq0     proof.Term
	bvEq4     proof.Term
	bvCntSub1 proof.Term
	bvCntAdd1 proof.Term
	bvCntLe04 proof.Term
	bvIdxMod4 proof.Term
	bvIdxNat  proof.Term // ∀ i, isIdx i → (i=bv0∧bvToNat i=0) ∨ ... ∨ (i=bv3∧bvToNat i=3)
	bv4ToNat  proof.Term
	nat4ToBV  proof.Term
	bv4NonNeg proof.Term
	bv4SignF  proof.Term
}

func (e *tEnv) buildRingBufVCLib(rewriteBVs func(proof.Term) proof.Term) *rbVCLib {
	L := &rbVCLib{}
	nat := func(n int) proof.Term { return rewriteBVs(mkNat(n)) }
	L.nat0, L.nat1, L.nat2, L.nat3, L.nat4 = nat(0), nat(1), nat(2), nat(3), nat(4)
	L.nat5, L.nat6, L.nat7, L.nat8, L.nat9, L.nat10 = nat(5), nat(6), nat(7), nat(8), nat(9), nat(10)
	L.emptyVC = mkNil(prodTy(natTy(), natTy()))

	bv := func(v uint64) proof.Term { return rewriteBVs(mkBV64(v)) }
	L.bv0, L.bv1, L.bv2, L.bv3, L.bv4 = bv(0), bv(1), bv(2), bv(3), bv(4)
	mkVI := func(b proof.Term) proof.Term { return tApps(tC("CoreGo.Val.int"), b, mkBool(true)) }
	L.vi0, L.vi1, L.vi2, L.vi3, L.vi4 = mkVI(L.bv0), mkVI(L.bv1), mkVI(L.bv2), mkVI(L.bv3), mkVI(L.bv4)

	L.boolCasesEq = func(cond proof.Term, mot func(proof.Term) proof.Term, ht, hf proof.Term) proof.Term {
		// Proves mot(cond) by abstracting c = cond with proof cond = c.
		return tApps(tC("Bool.rec", tL0),
			tLam("c", boolTy(), func(c proof.Term) proof.Term { return tArr(tEq(boolTy(), cond, c), mot(c)) }),
			tLam("hf", tEq(boolTy(), cond, mkBool(false)), func(proof.Term) proof.Term { return hf }),
			tLam("ht", tEq(boolTy(), cond, mkBool(true)), func(proof.Term) proof.Term { return ht }),
			cond, tRefl(boolTy(), cond))
	}
	boolCasesEqDep := func(cond proof.Term, mot func(proof.Term) proof.Term, ht, hf func(proof.Term) proof.Term) proof.Term {
		return tApps(tC("Bool.rec", tL0),
			tLam("c", boolTy(), func(c proof.Term) proof.Term { return tArr(tEq(boolTy(), cond, c), mot(c)) }),
			tLam("hf", tEq(boolTy(), cond, mkBool(false)), hf),
			tLam("ht", tEq(boolTy(), cond, mkBool(true)), ht),
			cond, tRefl(boolTy(), cond))
	}
	L.iteNat = func(c, th, el proof.Term) proof.Term {
		return tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return natTy() }), el, th, c)
	}
	L.natLe = func(a, b proof.Term) proof.Term { return tApps(tC("Nat.le"), a, b) }
	L.natLeRefl = func(n proof.Term) proof.Term { return tApp(tC("Nat.le.refl"), n) }
	L.natLeStep = func(n, m, h proof.Term) proof.Term { return tApps(tC("Nat.le.step"), n, m, h) }
	L.natLeZero = tC("Nat.le.zero")
	L.natLeSuccBoth = tC("Nat.le.succBoth")
	L.natBeq = func(a, b proof.Term) proof.Term { return tApps(tC("Nat.beq"), a, b) }
	L.natLeb = func(a, b proof.Term) proof.Term { return tApps(tC("Nat.leb"), a, b) }
	L.natLtb = func(a, b proof.Term) proof.Term { return tApps(tC("Nat.ltb"), a, b) }
	L.natSub = func(a, b proof.Term) proof.Term { return tApps(tC("Nat.sub"), a, b) }
	L.natMax = func(a, b proof.Term) proof.Term { return tApps(tC("Nat.max"), a, b) }
	L.natIsZero = func(n proof.Term) proof.Term { return tApp(tC("Nat.isZero"), n) }
	L.natPred = func(n proof.Term) proof.Term { return tApp(tC("Nat.pred"), n) }
	L.boolAnd = func(a, b proof.Term) proof.Term { return tApps(tC("Bool.and"), a, b) }
	L.boolOr = func(a, b proof.Term) proof.Term { return tApps(tC("Bool.or"), a, b) }
	L.boolNot = func(a proof.Term) proof.Term { return tApp(tC("Bool.not"), a) }
	L.vcGet = func(vc, t proof.Term) proof.Term { return tApps(tC("CoreGo.vcGet"), vc, t) }
	L.vcSet = func(vc, k, v proof.Term) proof.Term { return tApps(tC("CoreGo.vcSet"), vc, k, v) }
	L.vcTick = func(vc, t proof.Term) proof.Term { return tApps(tC("CoreGo.vcTick"), vc, t) }
	L.vcJoin = func(a, b proof.Term) proof.Term { return tApps(tC("CoreGo.vcJoin"), a, b) }
	L.vcLess = func(a, b proof.Term) proof.Term {
		return tPi("t", natTy(), func(t proof.Term) proof.Term { return L.natLe(L.vcGet(a, t), L.vcGet(b, t)) })
	}

	L.eqBoolTNeF = tC("T.true_ne_false")
	L.eqBoolFNeT = tC("T.false_ne_true")
	L.natBeqSelf = tC("T.nat_beq_self")
	L.boolAndFalseL = tC("T.bool_and_false_l")
	L.boolAndFalseR = tC("T.bool_and_false_r")
	L.eqOptMuSomeInj = tC("T.opt_mu_some_inj")
	L.muUnlkNeLck = tC("T.mu_unlocked_ne_locked")
	L.muUnlkInj = tC("T.mu_unlocked_inj")
	L.muLckInj = tC("T.mu_locked_inj")
	L.optValSomeInj = tC("T.opt_val_some_inj")
	L.optValNeNone = tC("T.opt_val_some_ne_none")
	L.optValsSomeInj = tC("T.opt_vals_some_inj")
	L.optFnSomeInj = tC("T.opt_fn_some_inj")
	L.valPtrInj = tC("T.val_ptr_inj")
	L.valPtrNeNil = tC("T.val_ptr_ne_nil")
	L.valPtrNeInt = tC("T.val_ptr_ne_int")
	L.valBoolInj = tC("T.val_bool_inj")
	L.valIntInjBV = tC("T.val_int_inj_bv")
	L.valIntInjS = tC("T.val_int_inj_s")
	L.natSuccInj = tC("T.nat_succ_inj")
	L.natZeroNeSucc = tC("T.nat_zero_ne_succ")

	L.boolOrFalse = e.def("RB.bool_or_false",
		tPis([]tBnd{{"a", boolTy()}, {"b", boolTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(boolTy(), v("a"), mkBool(false)), tArr(tEq(boolTy(), v("b"), mkBool(false)), tEq(boolTy(), L.boolOr(v("a"), v("b")), mkBool(false))))
		}),
		tLams([]tBnd{{"a", boolTy()}, {"b", boolTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("ha", tEq(boolTy(), v("a"), mkBool(false)), func(ha proof.Term) proof.Term {
				return tLam("hb", tEq(boolTy(), v("b"), mkBool(false)), func(hb proof.Term) proof.Term {
					return tEqTrans(boolTy(), L.boolOr(v("a"), v("b")), L.boolOr(mkBool(false), v("b")), mkBool(false),
						tCong(boolTy(), boolTy(), tLam("x", boolTy(), func(x proof.Term) proof.Term { return L.boolOr(x, v("b")) }), v("a"), mkBool(false), ha), hb)
				})
			})
		}))
	L.muLckNeUnlk = e.def("RB.mu_lck_ne_unlk",
		tPis([]tBnd{{"o", natTy()}, {"vc", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return tNot(tEq(muTy(), tApp(tC("CoreGo.MutexState.locked"), v("o")), tApp(tC("CoreGo.MutexState.unlocked"), v("vc"))))
		}),
		tLams([]tBnd{{"o", natTy()}, {"vc", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", tEq(muTy(), tApp(tC("CoreGo.MutexState.locked"), v("o")), tApp(tC("CoreGo.MutexState.unlocked"), v("vc"))), func(h proof.Term) proof.Term {
				return tApps(L.muUnlkNeLck, v("vc"), v("o"), tEqSymm(muTy(), tApp(tC("CoreGo.MutexState.locked"), v("o")), tApp(tC("CoreGo.MutexState.unlocked"), v("vc")), h))
			})
		}))
	L.valIntNePtr = e.def("RB.val_int_ne_ptr",
		tPis([]tBnd{{"bv", bvTy()}, {"s", boolTy()}, {"a", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tNot(tEq(valTy(), tApps(tC("CoreGo.Val.int"), v("bv"), v("s")), tApp(tC("CoreGo.Val.ptr"), v("a"))))
		}),
		tLams([]tBnd{{"bv", bvTy()}, {"s", boolTy()}, {"a", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", tEq(valTy(), tApps(tC("CoreGo.Val.int"), v("bv"), v("s")), tApp(tC("CoreGo.Val.ptr"), v("a"))), func(h proof.Term) proof.Term {
				return tApps(L.valPtrNeInt, v("a"), v("bv"), v("s"), tEqSymm(valTy(), tApps(tC("CoreGo.Val.int"), v("bv"), v("s")), tApp(tC("CoreGo.Val.ptr"), v("a")), h))
			})
		}))
	L.natSuccNeZero = e.def("RB.nat_succ_ne_zero",
		tPi("n", natTy(), func(n proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(tC("Nat.succ"), n), L.nat0)) }),
		tLam("n", natTy(), func(n proof.Term) proof.Term {
			return tLam("h", tEq(natTy(), tApp(tC("Nat.succ"), n), L.nat0), func(h proof.Term) proof.Term {
				return tApp(tApp(L.natZeroNeSucc, n), tEqSymm(natTy(), tApp(tC("Nat.succ"), n), L.nat0, h))
			})
		}))
	akTy := tC("CoreGo.AccessKind")
	akIsR := func(k proof.Term) proof.Term {
		return tApps(tC("CoreGo.AccessKind.rec", tL1), tLam("_", akTy, func(proof.Term) proof.Term { return tProp }),
			tTrue(), tFalse(), tFalse(), tFalse(), k)
	}
	akIsW := func(k proof.Term) proof.Term {
		return tApps(tC("CoreGo.AccessKind.rec", tL1), tLam("_", akTy, func(proof.Term) proof.Term { return tProp }),
			tFalse(), tTrue(), tFalse(), tFalse(), k)
	}
	L.accKindRNeW = e.def("RB.ak_r_ne_w",
		tNot(tEq(akTy, tC("CoreGo.AccessKind.read"), tC("CoreGo.AccessKind.write"))),
		tLam("h", tEq(akTy, tC("CoreGo.AccessKind.read"), tC("CoreGo.AccessKind.write")), func(h proof.Term) proof.Term {
			return tEqSubst(akTy, tC("CoreGo.AccessKind.read"), tC("CoreGo.AccessKind.write"), akIsR, tTrueIntro(), h)
		}))
	L.accKindWNeR = e.def("RB.ak_w_ne_r",
		tNot(tEq(akTy, tC("CoreGo.AccessKind.write"), tC("CoreGo.AccessKind.read"))),
		tLam("h", tEq(akTy, tC("CoreGo.AccessKind.write"), tC("CoreGo.AccessKind.read")), func(h proof.Term) proof.Term {
			return tEqSubst(akTy, tC("CoreGo.AccessKind.write"), tC("CoreGo.AccessKind.read"), akIsW, tTrueIntro(), h)
		}))
	L.optChSomeInj = e.def("RB.opt_ch_some_inj",
		tPis([]tBnd{{"a", chTy()}, {"b", chTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(optTy(chTy()), mkSome(chTy(), v("a")), mkSome(chTy(), v("b"))), tEq(chTy(), v("a"), v("b")))
		}),
		tLams([]tBnd{{"a", chTy()}, {"b", chTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", tEq(optTy(chTy()), mkSome(chTy(), v("a")), mkSome(chTy(), v("b"))), func(h proof.Term) proof.Term {
				proj := tLam("o", optTy(chTy()), func(o proof.Term) proof.Term {
					return tApps(tC("Option.rec", tL1), chTy(), tLam("_", optTy(chTy()), func(proof.Term) proof.Term { return chTy() }), v("a"), tLam("x", chTy(), func(x proof.Term) proof.Term { return x }), o)
				})
				return tCong(optTy(chTy()), chTy(), proj, mkSome(chTy(), v("a")), mkSome(chTy(), v("b")), h)
			})
		}))
	mkChProjInj := func(name string, resTy proof.Term, pick func(func(string) proof.Term) proof.Term, lhs, rhs func(func(string) proof.Term) proof.Term) proof.Term {
		return e.def(name,
			tPis([]tBnd{
				{"c1", natTy()}, {"cl1", boolTy()}, {"b1", listTy(chEntryTy())}, {"cv1", vcTy()},
				{"c2", natTy()}, {"cl2", boolTy()}, {"b2", listTy(chEntryTy())}, {"cv2", vcTy()},
			}, func(v func(string) proof.Term) proof.Term {
				s1 := tApps(tC("CoreGo.ChanState.mk"), v("c1"), v("cl1"), v("b1"), v("cv1"))
				s2 := tApps(tC("CoreGo.ChanState.mk"), v("c2"), v("cl2"), v("b2"), v("cv2"))
				return tArr(tEq(chTy(), s1, s2), tEq(resTy, lhs(v), rhs(v)))
			}),
			tLams([]tBnd{
				{"c1", natTy()}, {"cl1", boolTy()}, {"b1", listTy(chEntryTy())}, {"cv1", vcTy()},
				{"c2", natTy()}, {"cl2", boolTy()}, {"b2", listTy(chEntryTy())}, {"cv2", vcTy()},
			}, func(v func(string) proof.Term) proof.Term {
				s1 := tApps(tC("CoreGo.ChanState.mk"), v("c1"), v("cl1"), v("b1"), v("cv1"))
				s2 := tApps(tC("CoreGo.ChanState.mk"), v("c2"), v("cl2"), v("b2"), v("cv2"))
				proj := tLam("s", chTy(), func(s proof.Term) proof.Term {
					return tApps(tC("CoreGo.ChanState.rec", tL1), tLam("_", chTy(), func(proof.Term) proof.Term { return resTy }),
						tLams([]tBnd{{"c", natTy()}, {"cl", boolTy()}, {"b", listTy(chEntryTy())}, {"cv", vcTy()}}, pick), s)
				})
				return tLam("h", tEq(chTy(), s1, s2), func(h proof.Term) proof.Term {
					return tCong(chTy(), resTy, proj, s1, s2, h)
				})
			}))
	}
	L.chStateClosedI = mkChProjInj("RB.ch_closed_inj", boolTy(), func(w func(string) proof.Term) proof.Term { return w("cl") },
		func(v func(string) proof.Term) proof.Term { return v("cl1") }, func(v func(string) proof.Term) proof.Term { return v("cl2") })
	L.chStateCapInj = mkChProjInj("RB.ch_cap_inj", natTy(), func(w func(string) proof.Term) proof.Term { return w("c") },
		func(v func(string) proof.Term) proof.Term { return v("c1") }, func(v func(string) proof.Term) proof.Term { return v("c2") })
	mkValInj := func(name string, ctor string, ctorArg func(proof.Term) proof.Term, ty proof.Term) proof.Term {
		return e.def(name,
			tPis([]tBnd{{"a", ty}, {"b", ty}}, func(v func(string) proof.Term) proof.Term {
				return tArr(tEq(valTy(), ctorArg(v("a")), ctorArg(v("b"))), tEq(ty, v("a"), v("b")))
			}),
			tLams([]tBnd{{"a", ty}, {"b", ty}}, func(v func(string) proof.Term) proof.Term {
				return tLam("h", tEq(valTy(), ctorArg(v("a")), ctorArg(v("b"))), func(h proof.Term) proof.Term {
					proj := tLam("x", valTy(), func(x proof.Term) proof.Term {
						a := v("a")
						muBr := tLam("_", natTy(), func(proof.Term) proof.Term { return a })
						chBr := tLam("_", natTy(), func(proof.Term) proof.Term { return a })
						if ctor == "CoreGo.Val.mutex" {
							muBr = tLam("n", natTy(), func(n proof.Term) proof.Term { return n })
						} else if ctor == "CoreGo.Val.chan" {
							chBr = tLam("n", natTy(), func(n proof.Term) proof.Term { return n })
						}
						return tApps(tC("CoreGo.Val.rec", tL1),
							tLam("_", valTy(), func(proof.Term) proof.Term { return ty }),
							a,
							tLam("_", boolTy(), func(proof.Term) proof.Term { return a }),
							tLam("_", bvTy(), func(proof.Term) proof.Term { return tLam("_", boolTy(), func(proof.Term) proof.Term { return a }) }),
							tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
							tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
							a,
							chBr,
							muBr,
							tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
							x)
					})
					return tCong(valTy(), ty, proj, ctorArg(v("a")), ctorArg(v("b")), h)
				})
			}))
	}
	L.valMuInj = mkValInj("RB.val_mu_inj", "CoreGo.Val.mutex", func(a proof.Term) proof.Term { return tApp(tC("CoreGo.Val.mutex"), a) }, natTy())
	L.valChInj = mkValInj("RB.val_ch_inj", "CoreGo.Val.chan", func(a proof.Term) proof.Term { return tApp(tC("CoreGo.Val.chan"), a) }, natTy())

	L.natLeConcrete = func(a, b int) proof.Term {
		h := L.natLeRefl(nat(a))
		for k := a; k < b; k++ {
			h = L.natLeStep(nat(a), nat(k), h)
		}
		return h
	}

	// ---- Nat lemmas ----
	L.natBeqSound = e.def("RB.nat_beq_sound",
		tPi("a", natTy(), func(a proof.Term) proof.Term {
			return tPi("b", natTy(), func(b proof.Term) proof.Term {
				return tArr(tEq(boolTy(), L.natBeq(a, b), mkBool(true)), tEq(natTy(), a, b))
			})
		}),
		tLam("a", natTy(), func(a proof.Term) proof.Term {
			motA := tLam("x", natTy(), func(x proof.Term) proof.Term {
				return tPi("b", natTy(), func(b proof.Term) proof.Term {
					return tArr(tEq(boolTy(), L.natBeq(x, b), mkBool(true)), tEq(natTy(), x, b))
				})
			})
			baseA := tLam("b", natTy(), func(b proof.Term) proof.Term {
				motB := tLam("y", natTy(), func(y proof.Term) proof.Term {
					return tArr(tEq(boolTy(), L.natBeq(L.nat0, y), mkBool(true)), tEq(natTy(), L.nat0, y))
				})
				baseB := tLam("_", tEq(boolTy(), L.natBeq(L.nat0, L.nat0), mkBool(true)), func(proof.Term) proof.Term { return tRefl(natTy(), L.nat0) })
				stepB := tLam("b'", natTy(), func(bP proof.Term) proof.Term {
					return tLam("_", tArr(tEq(boolTy(), L.natBeq(L.nat0, bP), mkBool(true)), tEq(natTy(), L.nat0, bP)), func(proof.Term) proof.Term {
						return tLam("h", tEq(boolTy(), mkBool(false), mkBool(true)), func(h proof.Term) proof.Term {
							return tFalseRec(tEq(natTy(), L.nat0, tApp(tC("Nat.succ"), bP)), tApp(L.eqBoolFNeT, h))
						})
					})
				})
				return tApps(tC("Nat.rec", tL0), motB, baseB, stepB, b)
			})
			stepA := tLam("a'", natTy(), func(aP proof.Term) proof.Term {
				return tLam("iha", tPi("b", natTy(), func(b proof.Term) proof.Term {
					return tArr(tEq(boolTy(), L.natBeq(aP, b), mkBool(true)), tEq(natTy(), aP, b))
				}), func(iha proof.Term) proof.Term {
					return tLam("b", natTy(), func(b proof.Term) proof.Term {
						motB := tLam("y", natTy(), func(y proof.Term) proof.Term {
							return tArr(tEq(boolTy(), L.natBeq(tApp(tC("Nat.succ"), aP), y), mkBool(true)), tEq(natTy(), tApp(tC("Nat.succ"), aP), y))
						})
						baseB := tLam("h", tEq(boolTy(), mkBool(false), mkBool(true)), func(h proof.Term) proof.Term {
							return tFalseRec(tEq(natTy(), tApp(tC("Nat.succ"), aP), L.nat0), tApp(L.eqBoolFNeT, h))
						})
						stepB := tLam("b'", natTy(), func(bP proof.Term) proof.Term {
							return tLam("_", tArr(tEq(boolTy(), L.natBeq(tApp(tC("Nat.succ"), aP), bP), mkBool(true)), tEq(natTy(), tApp(tC("Nat.succ"), aP), bP)), func(proof.Term) proof.Term {
								return tLam("h", tEq(boolTy(), L.natBeq(aP, bP), mkBool(true)), func(h proof.Term) proof.Term {
									return tCong(natTy(), natTy(), tC("Nat.succ"), aP, bP, tApps(iha, bP, h))
								})
							})
						})
						return tApps(tC("Nat.rec", tL0), motB, baseB, stepB, b)
					})
				})
			})
			return tApps(tC("Nat.rec", tL0), motA, baseA, stepA, a)
		}))
	L.natBeqSymm = e.def("RB.nat_beq_symm",
		tPis([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(boolTy(), L.natBeq(v("a"), v("b")), mkBool(true)), tEq(boolTy(), L.natBeq(v("b"), v("a")), mkBool(true)))
		}),
		tLams([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", tEq(boolTy(), L.natBeq(v("a"), v("b")), mkBool(true)), func(h proof.Term) proof.Term {
				hab := tApps(L.natBeqSound, v("a"), v("b"), h)
				return tEqSubst(natTy(), v("a"), v("b"), func(x proof.Term) proof.Term { return tEq(boolTy(), L.natBeq(x, v("a")), mkBool(true)) },
					tApp(L.natBeqSelf, v("a")), hab)
			})
		}))
	L.natBeqFalseNe = e.def("RB.nat_beq_false_ne",
		tPis([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(boolTy(), L.natBeq(v("a"), v("b")), mkBool(false)), tNot(tEq(natTy(), v("a"), v("b"))))
		}),
		tLams([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hf", tEq(boolTy(), L.natBeq(v("a"), v("b")), mkBool(false)), func(hf proof.Term) proof.Term {
				return tLam("heq", tEq(natTy(), v("a"), v("b")), func(heq proof.Term) proof.Term {
					ht := tEqSubst(natTy(), v("a"), v("b"), func(x proof.Term) proof.Term { return tEq(boolTy(), L.natBeq(v("a"), x), mkBool(true)) }, tApp(L.natBeqSelf, v("a")), heq)
					return tApp(L.eqBoolTNeF, tEqTrans(boolTy(), mkBool(true), L.natBeq(v("a"), v("b")), mkBool(false), tEqSymm(boolTy(), L.natBeq(v("a"), v("b")), mkBool(true), ht), hf))
				})
			})
		}))
	L.natSubZeroL = e.def("RB.nat_sub_zero_l",
		tPi("m", natTy(), func(m proof.Term) proof.Term { return tEq(natTy(), L.natSub(L.nat0, m), L.nat0) }),
		tLam("m", natTy(), func(m proof.Term) proof.Term {
			return tApps(tC("Nat.rec", tL0),
				tLam("x", natTy(), func(x proof.Term) proof.Term { return tEq(natTy(), L.natSub(L.nat0, x), L.nat0) }),
				tRefl(natTy(), L.nat0),
				tLam("x", natTy(), func(x proof.Term) proof.Term {
					return tLam("ih", tEq(natTy(), L.natSub(L.nat0, x), L.nat0), func(ih proof.Term) proof.Term {
						return tCong(natTy(), natTy(), tC("Nat.pred"), L.natSub(L.nat0, x), L.nat0, ih)
					})
				}), m)
		}))
	L.natSubSuccSucc = e.def("RB.nat_sub_succ_succ",
		tPis([]tBnd{{"n", natTy()}, {"m", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tEq(natTy(), L.natSub(tApp(tC("Nat.succ"), v("n")), tApp(tC("Nat.succ"), v("m"))), L.natSub(v("n"), v("m")))
		}),
		tLams([]tBnd{{"n", natTy()}, {"m", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tApps(tC("Nat.rec", tL0),
				tLam("x", natTy(), func(x proof.Term) proof.Term {
					return tEq(natTy(), L.natSub(tApp(tC("Nat.succ"), v("n")), tApp(tC("Nat.succ"), x)), L.natSub(v("n"), x))
				}),
				tRefl(natTy(), v("n")),
				tLam("x", natTy(), func(x proof.Term) proof.Term {
					return tLam("ih", tEq(natTy(), L.natSub(tApp(tC("Nat.succ"), v("n")), tApp(tC("Nat.succ"), x)), L.natSub(v("n"), x)), func(ih proof.Term) proof.Term {
						return tCong(natTy(), natTy(), tC("Nat.pred"), L.natSub(tApp(tC("Nat.succ"), v("n")), tApp(tC("Nat.succ"), x)), L.natSub(v("n"), x), ih)
					})
				}), v("m"))
		}))
	L.natSubSelf = e.def("RB.nat_sub_self",
		tPi("n", natTy(), func(n proof.Term) proof.Term { return tEq(natTy(), L.natSub(n, n), L.nat0) }),
		tLam("n", natTy(), func(n proof.Term) proof.Term {
			return tApps(tC("Nat.rec", tL0),
				tLam("x", natTy(), func(x proof.Term) proof.Term { return tEq(natTy(), L.natSub(x, x), L.nat0) }),
				tRefl(natTy(), L.nat0),
				tLam("x", natTy(), func(x proof.Term) proof.Term {
					return tLam("ih", tEq(natTy(), L.natSub(x, x), L.nat0), func(ih proof.Term) proof.Term {
						return tEqTrans(natTy(), L.natSub(tApp(tC("Nat.succ"), x), tApp(tC("Nat.succ"), x)), L.natSub(x, x), L.nat0, tApps(L.natSubSuccSucc, x, x), ih)
					})
				}), n)
		}))
	L.natLeTrans = e.def("RB.nat_le_trans",
		tPis([]tBnd{{"a", natTy()}, {"b", natTy()}, {"c", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(L.natLe(v("a"), v("b")), tArr(L.natLe(v("b"), v("c")), L.natLe(v("a"), v("c"))))
		}),
		tLams([]tBnd{{"a", natTy()}, {"b", natTy()}, {"c", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hab", L.natLe(v("a"), v("b")), func(hab proof.Term) proof.Term {
				return tLam("hbc", L.natLe(v("b"), v("c")), func(hbc proof.Term) proof.Term {
					return tApps(tC("Nat.le.rec"), v("b"),
						tLam("x", natTy(), func(x proof.Term) proof.Term { return tLam("_", L.natLe(v("b"), x), func(proof.Term) proof.Term { return L.natLe(v("a"), x) }) }),
						hab,
						tLam("x", natTy(), func(x proof.Term) proof.Term {
							return tLam("_", L.natLe(v("b"), x), func(proof.Term) proof.Term {
								return tLam("ih", L.natLe(v("a"), x), func(ih proof.Term) proof.Term { return L.natLeStep(v("a"), x, ih) })
							})
						}), v("c"), hbc)
				})
			})
		}))
	L.natLeOfLeb = e.def("RB.nat_le_of_leb",
		tPi("b", natTy(), func(b proof.Term) proof.Term {
			return tPi("a", natTy(), func(a proof.Term) proof.Term {
				return tArr(tEq(boolTy(), L.natLeb(a, b), mkBool(true)), L.natLe(a, b))
			})
		}),
		tLam("b", natTy(), func(b proof.Term) proof.Term {
			motB := tLam("y", natTy(), func(y proof.Term) proof.Term {
				return tPi("a", natTy(), func(a proof.Term) proof.Term {
					return tArr(tEq(boolTy(), L.natLeb(a, y), mkBool(true)), L.natLe(a, y))
				})
			})
			baseB := tLam("a", natTy(), func(a proof.Term) proof.Term {
				motA := tLam("x", natTy(), func(x proof.Term) proof.Term {
					return tArr(tEq(boolTy(), L.natIsZero(x), mkBool(true)), L.natLe(x, L.nat0))
				})
				return tApps(tC("Nat.rec", tL0), motA,
					tLam("_", tEq(boolTy(), mkBool(true), mkBool(true)), func(proof.Term) proof.Term { return L.natLeRefl(L.nat0) }),
					tLam("a'", natTy(), func(aP proof.Term) proof.Term {
						return tLam("_", tArr(tEq(boolTy(), L.natIsZero(aP), mkBool(true)), L.natLe(aP, L.nat0)), func(proof.Term) proof.Term {
							return tLam("h", tEq(boolTy(), mkBool(false), mkBool(true)), func(h proof.Term) proof.Term {
								return tFalseRec(L.natLe(tApp(tC("Nat.succ"), aP), L.nat0), tApp(L.eqBoolFNeT, h))
							})
						})
					}), a)
			})
			stepB := tLam("b'", natTy(), func(bP proof.Term) proof.Term {
				return tLam("ihb", tPi("a", natTy(), func(a proof.Term) proof.Term {
					return tArr(tEq(boolTy(), L.natLeb(a, bP), mkBool(true)), L.natLe(a, bP))
				}), func(ihb proof.Term) proof.Term {
					return tLam("a", natTy(), func(a proof.Term) proof.Term {
						motA := tLam("x", natTy(), func(x proof.Term) proof.Term {
							return tArr(tEq(boolTy(), L.natLeb(x, tApp(tC("Nat.succ"), bP)), mkBool(true)), L.natLe(x, tApp(tC("Nat.succ"), bP)))
						})
						return tApps(tC("Nat.rec", tL0), motA,
							tLam("_", tEq(boolTy(), L.natLeb(L.nat0, tApp(tC("Nat.succ"), bP)), mkBool(true)), func(proof.Term) proof.Term {
								return tApp(L.natLeZero, tApp(tC("Nat.succ"), bP))
							}),
							tLam("a'", natTy(), func(aP proof.Term) proof.Term {
								return tLam("_", tArr(tEq(boolTy(), L.natLeb(aP, tApp(tC("Nat.succ"), bP)), mkBool(true)), L.natLe(aP, tApp(tC("Nat.succ"), bP))), func(proof.Term) proof.Term {
									return tLam("h", tEq(boolTy(), L.natLeb(tApp(tC("Nat.succ"), aP), tApp(tC("Nat.succ"), bP)), mkBool(true)), func(h proof.Term) proof.Term {
										hsub := tCong(natTy(), boolTy(), tC("Nat.isZero"), L.natSub(tApp(tC("Nat.succ"), aP), tApp(tC("Nat.succ"), bP)), L.natSub(aP, bP), tApps(L.natSubSuccSucc, aP, bP))
										hP := tEqTrans(boolTy(), L.natLeb(aP, bP), L.natLeb(tApp(tC("Nat.succ"), aP), tApp(tC("Nat.succ"), bP)), mkBool(true), tEqSymm(boolTy(), L.natLeb(tApp(tC("Nat.succ"), aP), tApp(tC("Nat.succ"), bP)), L.natLeb(aP, bP), hsub), h)
										return tApps(L.natLeSuccBoth, aP, bP, tApps(ihb, aP, hP))
									})
								})
							}), a)
					})
				})
			})
			return tApps(tC("Nat.rec", tL0), motB, baseB, stepB, b)
		}))
	L.natLeOfLebFalse = e.def("RB.nat_le_of_leb_false",
		tPi("b", natTy(), func(b proof.Term) proof.Term {
			return tPi("a", natTy(), func(a proof.Term) proof.Term {
				return tArr(tEq(boolTy(), L.natLeb(a, b), mkBool(false)), L.natLe(b, a))
			})
		}),
		tLam("b", natTy(), func(b proof.Term) proof.Term {
			motB := tLam("y", natTy(), func(y proof.Term) proof.Term {
				return tPi("a", natTy(), func(a proof.Term) proof.Term {
					return tArr(tEq(boolTy(), L.natLeb(a, y), mkBool(false)), L.natLe(y, a))
				})
			})
			baseB := tLam("a", natTy(), func(a proof.Term) proof.Term {
				return tLam("_", tEq(boolTy(), L.natLeb(a, L.nat0), mkBool(false)), func(proof.Term) proof.Term { return tApp(L.natLeZero, a) })
			})
			stepB := tLam("b'", natTy(), func(bP proof.Term) proof.Term {
				return tLam("ihb", tPi("a", natTy(), func(a proof.Term) proof.Term {
					return tArr(tEq(boolTy(), L.natLeb(a, bP), mkBool(false)), L.natLe(bP, a))
				}), func(ihb proof.Term) proof.Term {
					return tLam("a", natTy(), func(a proof.Term) proof.Term {
						motA := tLam("x", natTy(), func(x proof.Term) proof.Term {
							return tArr(tEq(boolTy(), L.natLeb(x, tApp(tC("Nat.succ"), bP)), mkBool(false)), L.natLe(tApp(tC("Nat.succ"), bP), x))
						})
						return tApps(tC("Nat.rec", tL0), motA,
							tLam("h", tEq(boolTy(), L.natLeb(L.nat0, tApp(tC("Nat.succ"), bP)), mkBool(false)), func(h proof.Term) proof.Term {
								h0 := tEqTrans(boolTy(), mkBool(true), L.natLeb(L.nat0, tApp(tC("Nat.succ"), bP)), mkBool(false),
									tEqSymm(boolTy(), L.natLeb(L.nat0, tApp(tC("Nat.succ"), bP)), mkBool(true), tCong(natTy(), boolTy(), tC("Nat.isZero"), L.natSub(L.nat0, tApp(tC("Nat.succ"), bP)), L.nat0, tApp(L.natSubZeroL, tApp(tC("Nat.succ"), bP)))), h)
								return tFalseRec(L.natLe(tApp(tC("Nat.succ"), bP), L.nat0), tApp(L.eqBoolTNeF, h0))
							}),
							tLam("a'", natTy(), func(aP proof.Term) proof.Term {
								return tLam("_", tArr(tEq(boolTy(), L.natLeb(aP, tApp(tC("Nat.succ"), bP)), mkBool(false)), L.natLe(tApp(tC("Nat.succ"), bP), aP)), func(proof.Term) proof.Term {
									return tLam("h", tEq(boolTy(), L.natLeb(tApp(tC("Nat.succ"), aP), tApp(tC("Nat.succ"), bP)), mkBool(false)), func(h proof.Term) proof.Term {
										hsub := tCong(natTy(), boolTy(), tC("Nat.isZero"), L.natSub(tApp(tC("Nat.succ"), aP), tApp(tC("Nat.succ"), bP)), L.natSub(aP, bP), tApps(L.natSubSuccSucc, aP, bP))
										hP := tEqTrans(boolTy(), L.natLeb(aP, bP), L.natLeb(tApp(tC("Nat.succ"), aP), tApp(tC("Nat.succ"), bP)), mkBool(false), tEqSymm(boolTy(), L.natLeb(tApp(tC("Nat.succ"), aP), tApp(tC("Nat.succ"), bP)), L.natLeb(aP, bP), hsub), h)
										return tApps(L.natLeSuccBoth, bP, aP, tApps(ihb, aP, hP))
									})
								})
							}), a)
					})
				})
			})
			return tApps(tC("Nat.rec", tL0), motB, baseB, stepB, b)
		}))
	isZeroPred := e.def("RB.isZero_pred_of_isZero",
		tPi("n", natTy(), func(n proof.Term) proof.Term {
			return tArr(tEq(boolTy(), L.natIsZero(n), mkBool(true)), tEq(boolTy(), L.natIsZero(L.natPred(n)), mkBool(true)))
		}),
		tLam("n", natTy(), func(n proof.Term) proof.Term {
			mot := tLam("x", natTy(), func(x proof.Term) proof.Term {
				return tArr(tEq(boolTy(), L.natIsZero(x), mkBool(true)), tEq(boolTy(), L.natIsZero(L.natPred(x)), mkBool(true)))
			})
			return tApps(tC("Nat.rec", tL0), mot,
				tLam("_", tEq(boolTy(), mkBool(true), mkBool(true)), func(proof.Term) proof.Term { return tRefl(boolTy(), mkBool(true)) }),
				tLam("k", natTy(), func(k proof.Term) proof.Term {
					return tLam("_", tArr(tEq(boolTy(), L.natIsZero(k), mkBool(true)), tEq(boolTy(), L.natIsZero(L.natPred(k)), mkBool(true))), func(proof.Term) proof.Term {
						return tLam("h", tEq(boolTy(), mkBool(false), mkBool(true)), func(h proof.Term) proof.Term {
							return tFalseRec(tEq(boolTy(), L.natIsZero(k), mkBool(true)), tApp(L.eqBoolFNeT, h))
						})
					})
				}), n)
		}))
	L.natLebOfLe = e.def("RB.nat_leb_of_le",
		tPis([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(L.natLe(v("a"), v("b")), tEq(boolTy(), L.natLeb(v("a"), v("b")), mkBool(true)))
		}),
		tLams([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", L.natLe(v("a"), v("b")), func(h proof.Term) proof.Term {
				return tApps(tC("Nat.le.rec"), v("a"),
					tLam("x", natTy(), func(x proof.Term) proof.Term {
						return tLam("_", L.natLe(v("a"), x), func(proof.Term) proof.Term { return tEq(boolTy(), L.natLeb(v("a"), x), mkBool(true)) })
					}),
					tCong(natTy(), boolTy(), tC("Nat.isZero"), L.natSub(v("a"), v("a")), L.nat0, tApp(L.natSubSelf, v("a"))),
					tLam("x", natTy(), func(x proof.Term) proof.Term {
						return tLam("_", L.natLe(v("a"), x), func(proof.Term) proof.Term {
							return tLam("ih", tEq(boolTy(), L.natLeb(v("a"), x), mkBool(true)), func(ih proof.Term) proof.Term {
								return tApp(tApp(isZeroPred, L.natSub(v("a"), x)), ih)
							})
						})
					}), v("b"), h)
			})
		}))
	L.natSubSuccOfLe = e.def("RB.nat_sub_succ_of_le",
		tPi("b", natTy(), func(b proof.Term) proof.Term {
			return tPi("a", natTy(), func(a proof.Term) proof.Term {
				return tArr(L.natLe(b, a), tEq(natTy(), L.natSub(tApp(tC("Nat.succ"), a), b), tApp(tC("Nat.succ"), L.natSub(a, b))))
			})
		}),
		tLam("b", natTy(), func(b proof.Term) proof.Term {
			motB := tLam("y", natTy(), func(y proof.Term) proof.Term {
				return tPi("a", natTy(), func(a proof.Term) proof.Term {
					return tArr(L.natLe(y, a), tEq(natTy(), L.natSub(tApp(tC("Nat.succ"), a), y), tApp(tC("Nat.succ"), L.natSub(a, y))))
				})
			})
			baseB := tLam("a", natTy(), func(a proof.Term) proof.Term {
				return tLam("_", L.natLe(L.nat0, a), func(proof.Term) proof.Term { return tRefl(natTy(), tApp(tC("Nat.succ"), a)) })
			})
			stepB := tLam("b'", natTy(), func(bP proof.Term) proof.Term {
				return tLam("ihb", tPi("a", natTy(), func(a proof.Term) proof.Term {
					return tArr(L.natLe(bP, a), tEq(natTy(), L.natSub(tApp(tC("Nat.succ"), a), bP), tApp(tC("Nat.succ"), L.natSub(a, bP))))
				}), func(ihb proof.Term) proof.Term {
					return tLam("a", natTy(), func(a proof.Term) proof.Term {
						motA := tLam("x", natTy(), func(x proof.Term) proof.Term {
							return tArr(L.natLe(tApp(tC("Nat.succ"), bP), x), tEq(natTy(), L.natSub(tApp(tC("Nat.succ"), x), tApp(tC("Nat.succ"), bP)), tApp(tC("Nat.succ"), L.natSub(x, tApp(tC("Nat.succ"), bP)))))
						})
						succLeZeroFalse := func(h proof.Term) proof.Term {
							m := tLam("z", natTy(), func(z proof.Term) proof.Term {
								return tLam("_", L.natLe(tApp(tC("Nat.succ"), bP), z), func(proof.Term) proof.Term { return tNot(tEq(natTy(), z, L.nat0)) })
							})
							hnt := tApps(tC("Nat.le.rec"), tApp(tC("Nat.succ"), bP), m,
								tApp(L.natSuccNeZero, bP),
								tLam("z", natTy(), func(z proof.Term) proof.Term {
									return tLam("_", L.natLe(tApp(tC("Nat.succ"), bP), z), func(proof.Term) proof.Term {
										return tLam("_", tNot(tEq(natTy(), z, L.nat0)), func(proof.Term) proof.Term { return tApp(L.natSuccNeZero, z) })
									})
								}), L.nat0, h)
							return tApp(hnt, tRefl(natTy(), L.nat0))
						}
						predLeOfSucc := func(aP, h proof.Term) proof.Term {
							m := tLam("z", natTy(), func(z proof.Term) proof.Term {
								return tLam("_", L.natLe(tApp(tC("Nat.succ"), bP), z), func(proof.Term) proof.Term { return L.natLe(bP, L.natPred(z)) })
							})
							return tApps(tC("Nat.le.rec"), tApp(tC("Nat.succ"), bP), m,
								L.natLeRefl(bP),
								tLam("z", natTy(), func(z proof.Term) proof.Term {
									return tLam("_", L.natLe(tApp(tC("Nat.succ"), bP), z), func(proof.Term) proof.Term {
										return tLam("ihz", L.natLe(bP, L.natPred(z)), func(ihz proof.Term) proof.Term {
											predLeSelf := tApps(tC("Nat.rec", tL0),
												tLam("w", natTy(), func(w proof.Term) proof.Term { return L.natLe(L.natPred(w), w) }),
												L.natLeRefl(L.nat0),
												tLam("w", natTy(), func(w proof.Term) proof.Term {
													return tLam("_", L.natLe(L.natPred(w), w), func(proof.Term) proof.Term { return L.natLeStep(w, w, L.natLeRefl(w)) })
												}), z)
											return tApps(L.natLeTrans, bP, L.natPred(z), z, ihz, predLeSelf)
										})
									})
								}), tApp(tC("Nat.succ"), aP), h)
						}
						return tApps(tC("Nat.rec", tL0), motA,
							tLam("h", L.natLe(tApp(tC("Nat.succ"), bP), L.nat0), func(h proof.Term) proof.Term {
								return tFalseRec(tEq(natTy(), L.natSub(L.nat1, tApp(tC("Nat.succ"), bP)), tApp(tC("Nat.succ"), L.natSub(L.nat0, tApp(tC("Nat.succ"), bP)))), succLeZeroFalse(h))
							}),
							tLam("a'", natTy(), func(aP proof.Term) proof.Term {
								return tLam("_", tArr(L.natLe(tApp(tC("Nat.succ"), bP), aP), tEq(natTy(), L.natSub(tApp(tC("Nat.succ"), aP), tApp(tC("Nat.succ"), bP)), tApp(tC("Nat.succ"), L.natSub(aP, tApp(tC("Nat.succ"), bP))))), func(proof.Term) proof.Term {
									return tLam("h", L.natLe(tApp(tC("Nat.succ"), bP), tApp(tC("Nat.succ"), aP)), func(h proof.Term) proof.Term {
										h1 := tApps(L.natSubSuccSucc, tApp(tC("Nat.succ"), aP), bP)
										h2 := tApps(ihb, aP, predLeOfSucc(aP, h))
										h3 := tCong(natTy(), natTy(), tC("Nat.succ"), L.natSub(aP, bP), L.natSub(tApp(tC("Nat.succ"), aP), tApp(tC("Nat.succ"), bP)), tEqSymm(natTy(), L.natSub(tApp(tC("Nat.succ"), aP), tApp(tC("Nat.succ"), bP)), L.natSub(aP, bP), tApps(L.natSubSuccSucc, aP, bP)))
										return tEqTrans(natTy(), L.natSub(tApp(tC("Nat.succ"), tApp(tC("Nat.succ"), aP)), tApp(tC("Nat.succ"), bP)), L.natSub(tApp(tC("Nat.succ"), aP), bP), tApp(tC("Nat.succ"), L.natSub(tApp(tC("Nat.succ"), aP), tApp(tC("Nat.succ"), bP))),
											h1, tEqTrans(natTy(), L.natSub(tApp(tC("Nat.succ"), aP), bP), tApp(tC("Nat.succ"), L.natSub(aP, bP)), tApp(tC("Nat.succ"), L.natSub(tApp(tC("Nat.succ"), aP), tApp(tC("Nat.succ"), bP))), h2, h3))
									})
								})
							}), a)
					})
				})
			})
			return tApps(tC("Nat.rec", tL0), motB, baseB, stepB, b)
		}))
	L.natLtbFalseOfLe = e.def("RB.nat_ltb_false_of_le",
		tPis([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(L.natLe(v("b"), v("a")), tEq(boolTy(), L.natLtb(v("a"), v("b")), mkBool(false)))
		}),
		tLams([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", L.natLe(v("b"), v("a")), func(h proof.Term) proof.Term {
				return tCong(natTy(), boolTy(), tC("Nat.isZero"), L.natSub(tApp(tC("Nat.succ"), v("a")), v("b")), tApp(tC("Nat.succ"), L.natSub(v("a"), v("b"))), tApps(L.natSubSuccOfLe, v("b"), v("a"), h))
			})
		}))
	L.natLeMaxL = e.def("RB.nat_le_max_l",
		tPis([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return L.natLe(v("a"), L.natMax(v("a"), v("b")))
		}),
		tLams([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			cond := L.natLeb(v("a"), v("b"))
			return boolCasesEqDep(cond,
				func(c proof.Term) proof.Term { return L.natLe(v("a"), L.iteNat(c, v("b"), v("a"))) },
				func(ht proof.Term) proof.Term { return tApps(L.natLeOfLeb, v("b"), v("a"), ht) },
				func(proof.Term) proof.Term { return L.natLeRefl(v("a")) })
		}))
	L.natLeMaxR = e.def("RB.nat_le_max_r",
		tPis([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return L.natLe(v("b"), L.natMax(v("a"), v("b")))
		}),
		tLams([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			cond := L.natLeb(v("a"), v("b"))
			return boolCasesEqDep(cond,
				func(c proof.Term) proof.Term { return L.natLe(v("b"), L.iteNat(c, v("b"), v("a"))) },
				func(proof.Term) proof.Term { return L.natLeRefl(v("b")) },
				func(hf proof.Term) proof.Term { return tApps(L.natLeOfLebFalse, v("b"), v("a"), hf) })
		}))

	// ---- VClock lemmas ----
	vcPair := prodTy(natTy(), natTy())
	vcPairUnpack := func(p proof.Term, body func(fst, snd proof.Term) proof.Term) proof.Term {
		return tApps(tC("Prod.rec", tL1), natTy(), natTy(), tLam("_", vcPair, func(proof.Term) proof.Term { return tProp }),
			tLam("x", natTy(), func(x proof.Term) proof.Term { return tLam("y", natTy(), func(y proof.Term) proof.Term { return body(x, y) }) }), p)
	}
	_ = vcPairUnpack
	L.vcGetVCSet = e.def("RB.vcGet_vcSet",
		tPi("vc", vcTy(), func(vc proof.Term) proof.Term {
			return tPis([]tBnd{{"k", natTy()}, {"v", natTy()}, {"t", natTy()}}, func(w func(string) proof.Term) proof.Term {
				return tEq(natTy(), L.vcGet(L.vcSet(vc, w("k"), w("v")), w("t")), L.iteNat(L.natBeq(w("k"), w("t")), w("v"), L.vcGet(vc, w("t"))))
			})
		}),
		tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
			mot := tLam("xs", vcTy(), func(xs proof.Term) proof.Term {
				return tPis([]tBnd{{"k", natTy()}, {"v", natTy()}, {"t", natTy()}}, func(w func(string) proof.Term) proof.Term {
					return tEq(natTy(), L.vcGet(L.vcSet(xs, w("k"), w("v")), w("t")), L.iteNat(L.natBeq(w("k"), w("t")), w("v"), L.vcGet(xs, w("t"))))
				})
			})
			base := tLams([]tBnd{{"k", natTy()}, {"v", natTy()}, {"t", natTy()}}, func(w func(string) proof.Term) proof.Term {
				return boolCasesEqDep(L.natBeq(w("k"), w("t")),
					func(ct proof.Term) proof.Term {
						lhs := tApps(tC("Option.rec", tL1), natTy(), tLam("_", optTy(natTy()), func(proof.Term) proof.Term { return natTy() }),
							L.nat0, tLam("x", natTy(), func(x proof.Term) proof.Term { return x }),
							tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return optTy(natTy()) }),
								mkNone(natTy()), mkSome(natTy(), w("v")), ct))
						return tEq(natTy(), lhs, L.iteNat(ct, w("v"), L.nat0))
					},
					func(proof.Term) proof.Term { return tRefl(natTy(), w("v")) },
					func(proof.Term) proof.Term { return tRefl(natTy(), L.nat0) })
			})
			step := tLam("p", vcPair, func(p proof.Term) proof.Term {
				return tLam("rest", vcTy(), func(rest proof.Term) proof.Term {
					return tLam("ih", tPis([]tBnd{{"k", natTy()}, {"v", natTy()}, {"t", natTy()}}, func(w func(string) proof.Term) proof.Term {
						return tEq(natTy(), L.vcGet(L.vcSet(rest, w("k"), w("v")), w("t")), L.iteNat(L.natBeq(w("k"), w("t")), w("v"), L.vcGet(rest, w("t"))))
					}), func(ih proof.Term) proof.Term {
						return tLams([]tBnd{{"k", natTy()}, {"v", natTy()}, {"t", natTy()}}, func(w func(string) proof.Term) proof.Term {
							pk := tApps(tC("Prod.fst"), natTy(), natTy(), p)
							pv := tApps(tC("Prod.snd"), natTy(), natTy(), p)
							vcGetConsAt := func(ck, cv, xs, ct proof.Term) proof.Term {
								_ = ck
								return tApps(tC("Option.rec", tL1), natTy(), tLam("_", optTy(natTy()), func(proof.Term) proof.Term { return natTy() }),
									L.nat0, tLam("x", natTy(), func(x proof.Term) proof.Term { return x }),
									tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return optTy(natTy()) }),
										tApps(tC("CoreGo.vcLookup"), xs, w("t")), mkSome(natTy(), cv), ct))
							}
							lhs := func(c proof.Term) proof.Term {
								return L.vcGet(tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return vcTy() }),
									mkCons(vcPair, p, L.vcSet(rest, w("k"), w("v"))),
									mkCons(vcPair, mkPair(natTy(), natTy(), w("k"), w("v")), rest),
									c), w("t"))
							}
							rhs := L.iteNat(L.natBeq(w("k"), w("t")), w("v"), L.vcGet(mkCons(vcPair, p, rest), w("t")))
							return boolCasesEqDep(L.natBeq(pk, w("k")),
								func(c proof.Term) proof.Term { return tEq(natTy(), lhs(c), rhs) },
								func(hpk proof.Term) proof.Term {
									// pk = k, so natBeq pk t = natBeq k t
									eqPK := tApps(L.natBeqSound, pk, w("k"), hpk)
									eqBeq := tCong(natTy(), boolTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return L.natBeq(x, w("t")) }), pk, w("k"), eqPK)
									return boolCasesEqDep(L.natBeq(w("k"), w("t")),
										func(ct proof.Term) proof.Term {
											return tEq(natTy(),
												vcGetConsAt(w("k"), w("v"), rest, ct),
												L.iteNat(ct, w("v"), vcGetConsAt(pk, pv, rest, L.natBeq(pk, w("t")))))
										},
										func(proof.Term) proof.Term { return tRefl(natTy(), w("v")) },
										func(hktF proof.Term) proof.Term {
											hpktF := tEqTrans(boolTy(), L.natBeq(pk, w("t")), L.natBeq(w("k"), w("t")), mkBool(false), eqBeq, hktF)
											return tEqSymm(natTy(), vcGetConsAt(pk, pv, rest, L.natBeq(pk, w("t"))), L.vcGet(rest, w("t")),
												tCong(boolTy(), natTy(), tLam("b", boolTy(), func(b proof.Term) proof.Term { return vcGetConsAt(pk, pv, rest, b) }), L.natBeq(pk, w("t")), mkBool(false), hpktF))
										})
								},
								func(hpkF proof.Term) proof.Term {
									// pk != k. Case-split on pk == t.
									return boolCasesEqDep(L.natBeq(pk, w("t")),
										func(ct proof.Term) proof.Term {
											return tEq(natTy(),
												vcGetConsAt(pk, pv, L.vcSet(rest, w("k"), w("v")), ct),
												L.iteNat(L.natBeq(w("k"), w("t")), w("v"), vcGetConsAt(pk, pv, rest, ct)))
										},
										func(hpktT proof.Term) proof.Term {
											// pk = t and pk != k => k != t
											hktF := boolCasesEqDep(L.natBeq(w("k"), w("t")),
												func(c proof.Term) proof.Term { return tEq(boolTy(), c, mkBool(false)) },
												func(hktT proof.Term) proof.Term {
													eqKT := tApps(L.natBeqSound, w("k"), w("t"), hktT)
													eqPT := tApps(L.natBeqSound, pk, w("t"), hpktT)
													eqPK := tEqTrans(natTy(), pk, w("t"), w("k"), eqPT, tEqSymm(natTy(), w("k"), w("t"), eqKT))
													return tFalseRec(tEq(boolTy(), mkBool(true), mkBool(false)), tApp(tApps(L.natBeqFalseNe, pk, w("k"), hpkF), eqPK))
												},
												func(proof.Term) proof.Term { return tRefl(boolTy(), mkBool(false)) })
											return tEqSymm(natTy(), L.iteNat(L.natBeq(w("k"), w("t")), w("v"), pv), pv,
												tCong(boolTy(), natTy(), tLam("b", boolTy(), func(b proof.Term) proof.Term { return L.iteNat(b, w("v"), pv) }), L.natBeq(w("k"), w("t")), mkBool(false), hktF))
										},
										func(proof.Term) proof.Term {
											// pk != t: just ih!
											return tApps(ih, w("k"), w("v"), w("t"))
										})
								})
						})
					})
				})
			})
			return tApps(tC("List.rec", tL0), vcPair, mot, base, step, vc)
		}))
	L.vcGetTickEq = e.def("RB.vcGet_tick_eq",
		tPis([]tBnd{{"vc", vcTy()}, {"tid", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tEq(natTy(), L.vcGet(L.vcTick(v("vc"), v("tid")), v("tid")), tApp(tC("Nat.succ"), L.vcGet(v("vc"), v("tid"))))
		}),
		tLams([]tBnd{{"vc", vcTy()}, {"tid", natTy()}}, func(v func(string) proof.Term) proof.Term {
			nv := tApp(tC("Nat.succ"), L.vcGet(v("vc"), v("tid")))
			h1 := tApps(L.vcGetVCSet, v("vc"), v("tid"), nv, v("tid"))
			h2 := tCong(boolTy(), natTy(), tLam("b", boolTy(), func(b proof.Term) proof.Term { return L.iteNat(b, nv, L.vcGet(v("vc"), v("tid"))) }),
				L.natBeq(v("tid"), v("tid")), mkBool(true), tApp(L.natBeqSelf, v("tid")))
			return tEqTrans(natTy(), L.vcGet(L.vcTick(v("vc"), v("tid")), v("tid")), L.iteNat(L.natBeq(v("tid"), v("tid")), nv, L.vcGet(v("vc"), v("tid"))), nv, h1, h2)
		}))
	L.vcGetTickNe = e.def("RB.vcGet_tick_ne",
		tPis([]tBnd{{"vc", vcTy()}, {"tid", natTy()}, {"t", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(boolTy(), L.natBeq(v("tid"), v("t")), mkBool(false)), tEq(natTy(), L.vcGet(L.vcTick(v("vc"), v("tid")), v("t")), L.vcGet(v("vc"), v("t"))))
		}),
		tLams([]tBnd{{"vc", vcTy()}, {"tid", natTy()}, {"t", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hne", tEq(boolTy(), L.natBeq(v("tid"), v("t")), mkBool(false)), func(hne proof.Term) proof.Term {
				nv := tApp(tC("Nat.succ"), L.vcGet(v("vc"), v("tid")))
				h1 := tApps(L.vcGetVCSet, v("vc"), v("tid"), nv, v("t"))
				h2 := tCong(boolTy(), natTy(), tLam("b", boolTy(), func(b proof.Term) proof.Term { return L.iteNat(b, nv, L.vcGet(v("vc"), v("t"))) }),
					L.natBeq(v("tid"), v("t")), mkBool(false), hne)
				return tEqTrans(natTy(), L.vcGet(L.vcTick(v("vc"), v("tid")), v("t")), L.iteNat(L.natBeq(v("tid"), v("t")), nv, L.vcGet(v("vc"), v("t"))), L.vcGet(v("vc"), v("t")), h1, h2)
			})
		}))
	L.vcGetTickGe = e.def("RB.vcGet_tick_ge",
		tPis([]tBnd{{"vc", vcTy()}, {"tid", natTy()}, {"t", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return L.natLe(L.vcGet(v("vc"), v("t")), L.vcGet(L.vcTick(v("vc"), v("tid")), v("t")))
		}),
		tLams([]tBnd{{"vc", vcTy()}, {"tid", natTy()}, {"t", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return boolCasesEqDep(L.natBeq(v("tid"), v("t")),
				func(proof.Term) proof.Term { return L.natLe(L.vcGet(v("vc"), v("t")), L.vcGet(L.vcTick(v("vc"), v("tid")), v("t"))) },
				func(heq proof.Term) proof.Term {
					h := tApps(L.natBeqSound, v("tid"), v("t"), heq)
					return tEqSubst(natTy(), v("tid"), v("t"), func(x proof.Term) proof.Term { return L.natLe(L.vcGet(v("vc"), x), L.vcGet(L.vcTick(v("vc"), v("tid")), x)) },
						tEqSubst(natTy(), tApp(tC("Nat.succ"), L.vcGet(v("vc"), v("tid"))), L.vcGet(L.vcTick(v("vc"), v("tid")), v("tid")),
							func(y proof.Term) proof.Term { return L.natLe(L.vcGet(v("vc"), v("tid")), y) },
							L.natLeStep(L.vcGet(v("vc"), v("tid")), L.vcGet(v("vc"), v("tid")), L.natLeRefl(L.vcGet(v("vc"), v("tid")))),
							tEqSymm(natTy(), L.vcGet(L.vcTick(v("vc"), v("tid")), v("tid")), tApp(tC("Nat.succ"), L.vcGet(v("vc"), v("tid"))), tApps(L.vcGetTickEq, v("vc"), v("tid")))),
						h)
				},
				func(hne proof.Term) proof.Term {
					he := tApps(L.vcGetTickNe, v("vc"), v("tid"), v("t"), hne)
					return tEqSubst(natTy(), L.vcGet(v("vc"), v("t")), L.vcGet(L.vcTick(v("vc"), v("tid")), v("t")),
						func(y proof.Term) proof.Term { return L.natLe(L.vcGet(v("vc"), v("t")), y) },
						L.natLeRefl(L.vcGet(v("vc"), v("t"))), tEqSymm(natTy(), L.vcGet(L.vcTick(v("vc"), v("tid")), v("t")), L.vcGet(v("vc"), v("t")), he))
				})
		}))
	L.vcGetJoinL = e.def("RB.vcGet_join_l",
		tPis([]tBnd{{"a", vcTy()}, {"b", vcTy()}, {"t", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return L.natLe(L.vcGet(v("a"), v("t")), L.vcGet(L.vcJoin(v("a"), v("b")), v("t")))
		}),
		tLams([]tBnd{{"a", vcTy()}, {"b", vcTy()}, {"t", natTy()}}, func(v func(string) proof.Term) proof.Term {
			mot := tLam("xs", vcTy(), func(xs proof.Term) proof.Term { return L.natLe(L.vcGet(v("a"), v("t")), L.vcGet(L.vcJoin(v("a"), xs), v("t"))) })
			base := L.natLeRefl(L.vcGet(v("a"), v("t")))
			step := tLam("p", vcPair, func(p proof.Term) proof.Term {
				return tLam("rest", vcTy(), func(rest proof.Term) proof.Term {
					return tLam("ih", L.natLe(L.vcGet(v("a"), v("t")), L.vcGet(L.vcJoin(v("a"), rest), v("t"))), func(ih proof.Term) proof.Term {
						ihVC := L.vcJoin(v("a"), rest)
						pk := tApps(tC("Prod.fst"), natTy(), natTy(), p)
						pv := tApps(tC("Prod.snd"), natTy(), natTy(), p)
						mv := L.natMax(L.vcGet(ihVC, pk), pv)
						eqNext := tApps(L.vcGetVCSet, ihVC, pk, mv, v("t"))
						hStep := boolCasesEqDep(L.natBeq(pk, v("t")),
							func(c proof.Term) proof.Term { return L.natLe(L.vcGet(ihVC, v("t")), L.iteNat(c, mv, L.vcGet(ihVC, v("t")))) },
							func(heq proof.Term) proof.Term {
								h := tApps(L.natBeqSound, pk, v("t"), heq)
								return tEqSubst(natTy(), pk, v("t"), func(x proof.Term) proof.Term { return L.natLe(L.vcGet(ihVC, x), mv) },
									tApps(L.natLeMaxL, L.vcGet(ihVC, pk), pv), h)
							},
							func(proof.Term) proof.Term { return L.natLeRefl(L.vcGet(ihVC, v("t"))) })
						hStepP := tEqSubst(natTy(), L.iteNat(L.natBeq(pk, v("t")), mv, L.vcGet(ihVC, v("t"))), L.vcGet(L.vcSet(ihVC, pk, mv), v("t")),
							func(y proof.Term) proof.Term { return L.natLe(L.vcGet(ihVC, v("t")), y) }, hStep, tEqSymm(natTy(), L.vcGet(L.vcSet(ihVC, pk, mv), v("t")), L.iteNat(L.natBeq(pk, v("t")), mv, L.vcGet(ihVC, v("t"))), eqNext))
						return tApps(L.natLeTrans, L.vcGet(v("a"), v("t")), L.vcGet(ihVC, v("t")), L.vcGet(L.vcSet(ihVC, pk, mv), v("t")), ih, hStepP)
					})
				})
			})
			return tApps(tC("List.rec", tL0), vcPair, mot, base, step, v("b"))
		}))
	L.vcGetJoinR = e.def("RB.vcGet_join_r",
		tPis([]tBnd{{"a", vcTy()}, {"b", vcTy()}, {"t", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return L.natLe(L.vcGet(v("b"), v("t")), L.vcGet(L.vcJoin(v("a"), v("b")), v("t")))
		}),
		tLams([]tBnd{{"a", vcTy()}, {"b", vcTy()}, {"t", natTy()}}, func(v func(string) proof.Term) proof.Term {
			mot := tLam("xs", vcTy(), func(xs proof.Term) proof.Term { return L.natLe(L.vcGet(xs, v("t")), L.vcGet(L.vcJoin(v("a"), xs), v("t"))) })
			base := tApp(L.natLeZero, L.vcGet(v("a"), v("t")))
			step := tLam("p", vcPair, func(p proof.Term) proof.Term {
				return tLam("rest", vcTy(), func(rest proof.Term) proof.Term {
					return tLam("ih", L.natLe(L.vcGet(rest, v("t")), L.vcGet(L.vcJoin(v("a"), rest), v("t"))), func(ih proof.Term) proof.Term {
						ihVC := L.vcJoin(v("a"), rest)
						pk := tApps(tC("Prod.fst"), natTy(), natTy(), p)
						pv := tApps(tC("Prod.snd"), natTy(), natTy(), p)
						mv := L.natMax(L.vcGet(ihVC, pk), pv)
						eqNext := tApps(L.vcGetVCSet, ihVC, pk, mv, v("t"))
						vcGetConsAt := func(cv, xs, ct proof.Term) proof.Term {
							return tApps(tC("Option.rec", tL1), natTy(), tLam("_", optTy(natTy()), func(proof.Term) proof.Term { return natTy() }),
								L.nat0, tLam("x", natTy(), func(x proof.Term) proof.Term { return x }),
								tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return optTy(natTy()) }),
									tApps(tC("CoreGo.vcLookup"), xs, v("t")), mkSome(natTy(), cv), ct))
						}
						hStep := boolCasesEqDep(L.natBeq(pk, v("t")),
							func(c proof.Term) proof.Term { return L.natLe(vcGetConsAt(pv, rest, c), L.iteNat(c, mv, L.vcGet(ihVC, v("t")))) },
							func(proof.Term) proof.Term { return tApps(L.natLeMaxR, L.vcGet(ihVC, pk), pv) },
							func(proof.Term) proof.Term { return ih })
						return tEqSubst(natTy(), L.iteNat(L.natBeq(pk, v("t")), mv, L.vcGet(ihVC, v("t"))), L.vcGet(L.vcSet(ihVC, pk, mv), v("t")),
							func(y proof.Term) proof.Term { return L.natLe(L.vcGet(mkCons(vcPair, p, rest), v("t")), y) },
							hStep, tEqSymm(natTy(), L.vcGet(L.vcSet(ihVC, pk, mv), v("t")), L.iteNat(L.natBeq(pk, v("t")), mv, L.vcGet(ihVC, v("t"))), eqNext))
					})
				})
			})
			return tApps(tC("List.rec", tL0), vcPair, mot, base, step, v("b"))
		}))
	L.vcLessRefl = e.def("RB.vcLess_refl",
		tPi("a", vcTy(), func(a proof.Term) proof.Term { return L.vcLess(a, a) }),
		tLam("a", vcTy(), func(a proof.Term) proof.Term { return tLam("t", natTy(), func(t proof.Term) proof.Term { return L.natLeRefl(L.vcGet(a, t)) }) }))
	L.vcLessTrans = e.def("RB.vcLess_trans",
		tPis([]tBnd{{"a", vcTy()}, {"b", vcTy()}, {"c", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(L.vcLess(v("a"), v("b")), tArr(L.vcLess(v("b"), v("c")), L.vcLess(v("a"), v("c"))))
		}),
		tLams([]tBnd{{"a", vcTy()}, {"b", vcTy()}, {"c", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hab", L.vcLess(v("a"), v("b")), func(hab proof.Term) proof.Term {
				return tLam("hbc", L.vcLess(v("b"), v("c")), func(hbc proof.Term) proof.Term {
					return tLam("t", natTy(), func(t proof.Term) proof.Term {
						return tApps(L.natLeTrans, L.vcGet(v("a"), t), L.vcGet(v("b"), t), L.vcGet(v("c"), t), tApp(hab, t), tApp(hbc, t))
					})
				})
			})
		}))
	L.vcLessTickR = e.def("RB.vcLess_tick_r",
		tPis([]tBnd{{"vc", vcTy()}, {"tid", natTy()}}, func(v func(string) proof.Term) proof.Term { return L.vcLess(v("vc"), L.vcTick(v("vc"), v("tid"))) }),
		tLams([]tBnd{{"vc", vcTy()}, {"tid", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("t", natTy(), func(t proof.Term) proof.Term { return tApps(L.vcGetTickGe, v("vc"), v("tid"), t) })
		}))
	L.vcLessJoinL = e.def("RB.vcLess_join_l",
		tPis([]tBnd{{"a", vcTy()}, {"b", vcTy()}}, func(v func(string) proof.Term) proof.Term { return L.vcLess(v("a"), L.vcJoin(v("a"), v("b"))) }),
		tLams([]tBnd{{"a", vcTy()}, {"b", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("t", natTy(), func(t proof.Term) proof.Term { return tApps(L.vcGetJoinL, v("a"), v("b"), t) })
		}))
	L.vcLessJoinR = e.def("RB.vcLess_join_r",
		tPis([]tBnd{{"a", vcTy()}, {"b", vcTy()}}, func(v func(string) proof.Term) proof.Term { return L.vcLess(v("b"), L.vcJoin(v("a"), v("b"))) }),
		tLams([]tBnd{{"a", vcTy()}, {"b", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("t", natTy(), func(t proof.Term) proof.Term { return tApps(L.vcGetJoinR, v("a"), v("b"), t) })
		}))
	L.vcGetGeSpawn = e.def("RB.vcGet_ge_spawn",
		tPis([]tBnd{{"a", vcTy()}, {"b", vcTy()}, {"tS", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(L.natLe(v("tS"), L.vcGet(v("a"), L.nat0)), tArr(L.vcLess(v("a"), v("b")), L.natLe(v("tS"), L.vcGet(v("b"), L.nat0))))
		}),
		tLams([]tBnd{{"a", vcTy()}, {"b", vcTy()}, {"tS", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h1", L.natLe(v("tS"), L.vcGet(v("a"), L.nat0)), func(h1 proof.Term) proof.Term {
				return tLam("h2", L.vcLess(v("a"), v("b")), func(h2 proof.Term) proof.Term {
					return tApps(L.natLeTrans, v("tS"), L.vcGet(v("a"), L.nat0), L.vcGet(v("b"), L.nat0), h1, tApp(h2, L.nat0))
				})
			})
		}))

	// ---- Access / DRF invariant ----
	orChain := func(ps ...proof.Term) proof.Term {
		cur := ps[len(ps)-1]
		for i := len(ps) - 2; i >= 0; i-- {
			cur = tOr(ps[i], cur)
		}
		return cur
	}
	L.isImmAddr = e.def("RB.isImmAddr", tArr(natTy(), tProp),
		tLam("a", natTy(), func(a proof.Term) proof.Term {
			return orChain(tEq(natTy(), a, L.nat0), tEq(natTy(), a, L.nat1), tEq(natTy(), a, L.nat5))
		}))
	dataAddrs := []proof.Term{L.nat2, L.nat3, L.nat4, L.nat6, L.nat7, L.nat8, L.nat9}
	L.isDataAddr = e.def("RB.isDataAddr", tArr(natTy(), tProp),
		tLam("a", natTy(), func(a proof.Term) proof.Term {
			eqs := make([]proof.Term, len(dataAddrs))
			for i, da := range dataAddrs {
				eqs[i] = tEq(natTy(), a, da)
			}
			return orChain(eqs...)
		}))
	natNe := func(a, b proof.Term) proof.Term { return tNot(tEq(natTy(), a, b)) }
	L.immNeData = e.def("RB.imm_ne_data",
		tPi("a", natTy(), func(a proof.Term) proof.Term {
			return tArr(tApp(L.isImmAddr, a), tArr(tApp(L.isDataAddr, a), tFalse()))
		}),
		tLam("a", natTy(), func(a proof.Term) proof.Term {
			// Helper: concrete a = m and a = n with m != n => False via Nat.beq
			contra := func(m, n proof.Term, hm, hn proof.Term) proof.Term {
				heq := tEqTrans(natTy(), m, a, n, tEqSymm(natTy(), a, m, hm), hn)
				return tApp(tApps(L.natBeqFalseNe, m, n, tRefl(boolTy(), mkBool(false))), heq)
			}
			killData := func(m proof.Term, hm, hd proof.Term) proof.Term {
				// Unfold 7-way Or on dataAddrs
				var rec func(i int, p proof.Term) proof.Term
				rec = func(i int, p proof.Term) proof.Term {
					if i == len(dataAddrs)-1 {
						return contra(m, dataAddrs[i], hm, p)
					}
					l := tEq(natTy(), a, dataAddrs[i])
					var rest proof.Term = tEq(natTy(), a, dataAddrs[len(dataAddrs)-1])
					for j := len(dataAddrs) - 2; j > i; j-- {
						rest = tOr(tEq(natTy(), a, dataAddrs[j]), rest)
					}
					return tOrRec(l, rest, tFalse(),
						tLam("hl", l, func(hl proof.Term) proof.Term { return contra(m, dataAddrs[i], hm, hl) }),
						tLam("hr", rest, func(hr proof.Term) proof.Term { return rec(i+1, hr) }), p)
				}
				return rec(0, hd)
			}
			return tLam("hi", tApp(L.isImmAddr, a), func(hi proof.Term) proof.Term {
				return tLam("hd", tApp(L.isDataAddr, a), func(hd proof.Term) proof.Term {
					r1 := tOr(tEq(natTy(), a, L.nat1), tEq(natTy(), a, L.nat5))
					return tOrRec(tEq(natTy(), a, L.nat0), r1, tFalse(),
						tLam("h0", tEq(natTy(), a, L.nat0), func(h0 proof.Term) proof.Term { return killData(L.nat0, h0, hd) }),
						tLam("h15", r1, func(h15 proof.Term) proof.Term {
							return tOrRec(tEq(natTy(), a, L.nat1), tEq(natTy(), a, L.nat5), tFalse(),
								tLam("h1", tEq(natTy(), a, L.nat1), func(h1 proof.Term) proof.Term { return killData(L.nat1, h1, hd) }),
								tLam("h5", tEq(natTy(), a, L.nat5), func(h5 proof.Term) proof.Term { return killData(L.nat5, h5, hd) }), h15)
						}), hi)
				})
			})
		}))
	_ = natNe
	L.accOK = e.def("RB.AccOK", tArrs(natTy(), vcTy(), accTy(), tProp),
		tLams([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"a", accTy()}}, func(v func(string) proof.Term) proof.Term {
			return tApps(tC("CoreGo.Access.rec", tL1), tLam("_", accTy(), func(proof.Term) proof.Term { return tProp }),
				tLams([]tBnd{{"tid", natTy()}, {"addr", natTy()}, {"k", akTy}, {"tm", natTy()}}, func(w func(string) proof.Term) proof.Term {
					isR := tEq(akTy, w("k"), tC("CoreGo.AccessKind.read"))
					pre := tAnd(tEq(natTy(), w("tid"), L.nat0), L.natLe(w("tm"), v("tS")))
					p0 := tAnd(tEq(natTy(), w("addr"), L.nat0), isR)
					p1 := tAnd(tEq(natTy(), w("addr"), L.nat1), tOr(isR, pre))
					p5 := tAnd(tEq(natTy(), w("addr"), L.nat5), isR)
					pd := tAnd(tApp(L.isDataAddr, w("addr")), tOr(pre, L.natLe(w("tm"), L.vcGet(v("muVC"), w("tid")))))
					return orChain(p0, p1, p5, pd)
				}), v("a"))
		}))
	L.allAccOK = e.def("RB.AllAccOK", tArrs(natTy(), vcTy(), listTy(accTy()), tProp),
		tLams([]tBnd{{"tS", natTy()}, {"muVC", vcTy()}, {"ps", listTy(accTy())}}, func(v func(string) proof.Term) proof.Term {
			return tApps(tC("List.rec", tL1), accTy(), tLam("_", listTy(accTy()), func(proof.Term) proof.Term { return tProp }),
				tTrue(),
				tLam("h", accTy(), func(h proof.Term) proof.Term {
					return tLam("_", listTy(accTy()), func(proof.Term) proof.Term {
						return tLam("ih", tProp, func(ih proof.Term) proof.Term { return tAnd(tApps(L.accOK, v("tS"), v("muVC"), h), ih) })
					})
				}), v("ps"))
		}))
	L.accOKMono = e.def("RB.accOK_mono",
		tPis([]tBnd{{"tS", natTy()}, {"m1", vcTy()}, {"m2", vcTy()}, {"a", accTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(L.vcLess(v("m1"), v("m2")), tArr(tApps(L.accOK, v("tS"), v("m1"), v("a")), tApps(L.accOK, v("tS"), v("m2"), v("a"))))
		}),
		tLams([]tBnd{{"tS", natTy()}, {"m1", vcTy()}, {"m2", vcTy()}, {"a", accTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hm", L.vcLess(v("m1"), v("m2")), func(hm proof.Term) proof.Term {
				return tApps(tC("CoreGo.Access.rec", tL0),
					tLam("x", accTy(), func(x proof.Term) proof.Term {
						return tArr(tApps(L.accOK, v("tS"), v("m1"), x), tApps(L.accOK, v("tS"), v("m2"), x))
					}),
					tLams([]tBnd{{"tid", natTy()}, {"addr", natTy()}, {"k", akTy}, {"tm", natTy()}}, func(w func(string) proof.Term) proof.Term {
						isR := tEq(akTy, w("k"), tC("CoreGo.AccessKind.read"))
						pre := tAnd(tEq(natTy(), w("tid"), L.nat0), L.natLe(w("tm"), v("tS")))
						p0 := tAnd(tEq(natTy(), w("addr"), L.nat0), isR)
						p1 := tAnd(tEq(natTy(), w("addr"), L.nat1), tOr(isR, pre))
						p5 := tAnd(tEq(natTy(), w("addr"), L.nat5), isR)
						pd1 := tAnd(tApp(L.isDataAddr, w("addr")), tOr(pre, L.natLe(w("tm"), L.vcGet(v("m1"), w("tid")))))
						pd2 := tAnd(tApp(L.isDataAddr, w("addr")), tOr(pre, L.natLe(w("tm"), L.vcGet(v("m2"), w("tid")))))
						r5d1 := tOr(p5, pd1)
						r15d1 := tOr(p1, r5d1)
						r5d2 := tOr(p5, pd2)
						r15d2 := tOr(p1, r5d2)
						return tLam("ha", orChain(p0, p1, p5, pd1), func(ha proof.Term) proof.Term {
							return tOrRec(p0, r15d1, orChain(p0, p1, p5, pd2),
								tLam("h0", p0, func(h0 proof.Term) proof.Term { return tOrInl(p0, r15d2, h0) }),
								tLam("h15d", r15d1, func(h15d proof.Term) proof.Term {
									return tOrInr(p0, r15d2, tOrRec(p1, r5d1, r15d2,
										tLam("h1", p1, func(h1 proof.Term) proof.Term { return tOrInl(p1, r5d2, h1) }),
										tLam("h5d", r5d1, func(h5d proof.Term) proof.Term {
											return tOrInr(p1, r5d2, tOrRec(p5, pd1, r5d2,
												tLam("h5", p5, func(h5 proof.Term) proof.Term { return tOrInl(p5, pd2, h5) }),
												tLam("hd", pd1, func(hd proof.Term) proof.Term {
													hda := tAndL(tApp(L.isDataAddr, w("addr")), tOr(pre, L.natLe(w("tm"), L.vcGet(v("m1"), w("tid")))), hd)
													hor := tAndR(tApp(L.isDataAddr, w("addr")), tOr(pre, L.natLe(w("tm"), L.vcGet(v("m1"), w("tid")))), hd)
													hor2 := tOrRec(pre, L.natLe(w("tm"), L.vcGet(v("m1"), w("tid"))), tOr(pre, L.natLe(w("tm"), L.vcGet(v("m2"), w("tid")))),
														tLam("hp", pre, func(hp proof.Term) proof.Term { return tOrInl(pre, L.natLe(w("tm"), L.vcGet(v("m2"), w("tid"))), hp) }),
														tLam("hl", L.natLe(w("tm"), L.vcGet(v("m1"), w("tid"))), func(hl proof.Term) proof.Term {
															return tOrInr(pre, L.natLe(w("tm"), L.vcGet(v("m2"), w("tid"))),
																tApps(L.natLeTrans, w("tm"), L.vcGet(v("m1"), w("tid")), L.vcGet(v("m2"), w("tid")), hl, tApp(hm, w("tid"))))
														}), hor)
													return tOrInr(p5, pd2, tAndI(tApp(L.isDataAddr, w("addr")), tOr(pre, L.natLe(w("tm"), L.vcGet(v("m2"), w("tid")))), hda, hor2))
												}), h5d))
										}), h15d))
								}), ha)
						})
					}), v("a"))
			})
		}))
	L.allAccOKMono = e.def("RB.allAccOK_mono",
		tPis([]tBnd{{"tS", natTy()}, {"m1", vcTy()}, {"m2", vcTy()}, {"ps", listTy(accTy())}}, func(v func(string) proof.Term) proof.Term {
			return tArr(L.vcLess(v("m1"), v("m2")), tArr(tApps(L.allAccOK, v("tS"), v("m1"), v("ps")), tApps(L.allAccOK, v("tS"), v("m2"), v("ps"))))
		}),
		tLams([]tBnd{{"tS", natTy()}, {"m1", vcTy()}, {"m2", vcTy()}, {"ps", listTy(accTy())}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hm", L.vcLess(v("m1"), v("m2")), func(hm proof.Term) proof.Term {
				mot := tLam("xs", listTy(accTy()), func(xs proof.Term) proof.Term {
					return tArr(tApps(L.allAccOK, v("tS"), v("m1"), xs), tApps(L.allAccOK, v("tS"), v("m2"), xs))
				})
				base := tLam("_", tTrue(), func(proof.Term) proof.Term { return tTrueIntro() })
				step := tLam("h", accTy(), func(h proof.Term) proof.Term {
					return tLam("rest", listTy(accTy()), func(rest proof.Term) proof.Term {
						return tLam("ih", tArr(tApps(L.allAccOK, v("tS"), v("m1"), rest), tApps(L.allAccOK, v("tS"), v("m2"), rest)), func(ih proof.Term) proof.Term {
							return tLam("ha", tAnd(tApps(L.accOK, v("tS"), v("m1"), h), tApps(L.allAccOK, v("tS"), v("m1"), rest)), func(ha proof.Term) proof.Term {
								return tAndI(tApps(L.accOK, v("tS"), v("m2"), h), tApps(L.allAccOK, v("tS"), v("m2"), rest),
									tApps(L.accOKMono, v("tS"), v("m1"), v("m2"), h, hm, tAndL(tApps(L.accOK, v("tS"), v("m1"), h), tApps(L.allAccOK, v("tS"), v("m1"), rest), ha)),
									tApp(ih, tAndR(tApps(L.accOK, v("tS"), v("m1"), h), tApps(L.allAccOK, v("tS"), v("m1"), rest), ha)))
							})
						})
					})
				})
				return tApps(tC("List.rec", tL0), accTy(), mot, base, step, v("ps"))
			})
		}))

	// Core conflict-freedom lemma:
	// Given AccOK tS muVC p, tS ≤ vcGet vc 0, and either:
	//   (isImmAddr a2 ∧ k2 = read)  OR  (isDataAddr a2 ∧ VCLess muVC vc),
	// then ConflictEq vc p (Access.mk t2 a2 k2 tm2) res → res = false.
	L.conflictFalse = e.def("RB.conflict_false_of_ok",
		tPis([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"vc", vcTy()},
			{"p", accTy()}, {"t2", natTy()}, {"a2", natTy()}, {"k2", akTy}, {"tm2", natTy()}, {"res", boolTy()},
		}, func(v func(string) proof.Term) proof.Term {
			acc := mkAcc(v("t2"), v("a2"), v("k2"), v("tm2"))
			curOK := tOr(tAnd(tApp(L.isImmAddr, v("a2")), tEq(akTy, v("k2"), tC("CoreGo.AccessKind.read"))),
				tAnd(tApp(L.isDataAddr, v("a2")), L.vcLess(v("muVC"), v("vc"))))
			return tArr(tApps(L.accOK, v("tS"), v("muVC"), v("p")),
				tArr(L.natLe(v("tS"), L.vcGet(v("vc"), L.nat0)),
					tArr(curOK,
						tArr(tApps(tC("CoreGo.ConflictEq"), v("vc"), v("p"), acc, v("res")),
							tEq(boolTy(), v("res"), mkBool(false))))))
		}),
		tLams([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"vc", vcTy()},
			{"p", accTy()}, {"t2", natTy()}, {"a2", natTy()}, {"k2", akTy}, {"tm2", natTy()}, {"res", boolTy()},
		}, func(v func(string) proof.Term) proof.Term {
			acc := mkAcc(v("t2"), v("a2"), v("k2"), v("tm2"))
			curImm := tAnd(tApp(L.isImmAddr, v("a2")), tEq(akTy, v("k2"), tC("CoreGo.AccessKind.read")))
			curData := tAnd(tApp(L.isDataAddr, v("a2")), L.vcLess(v("muVC"), v("vc")))
			curOK := tOr(curImm, curData)
			return tLam("hp", tApps(L.accOK, v("tS"), v("muVC"), v("p")), func(hp proof.Term) proof.Term {
				return tLam("hsp", L.natLe(v("tS"), L.vcGet(v("vc"), L.nat0)), func(hsp proof.Term) proof.Term {
					return tLam("hc", curOK, func(hc proof.Term) proof.Term {
						return tLam("hcf", tApps(tC("CoreGo.ConflictEq"), v("vc"), v("p"), acc, v("res")), func(hcf proof.Term) proof.Term {
							mot := tLam("vcx", vcTy(), func(vcx proof.Term) proof.Term {
								return tLam("px", accTy(), func(px proof.Term) proof.Term {
									return tLam("qx", accTy(), func(qx proof.Term) proof.Term {
										return tLam("rx", boolTy(), func(rx proof.Term) proof.Term {
											return tLam("_", tApps(tC("CoreGo.ConflictEq"), vcx, px, qx, rx), func(proof.Term) proof.Term {
												return tArr(tApps(L.accOK, v("tS"), v("muVC"), px),
													tArr(L.natLe(v("tS"), L.vcGet(vcx, L.nat0)),
														tArr(tApps(tC("CoreGo.Access.rec", tL1), tLam("_", accTy(), func(proof.Term) proof.Term { return tProp }),
															tLams([]tBnd{{"tt", natTy()}, {"aa", natTy()}, {"kk", akTy}, {"mm", natTy()}}, func(u func(string) proof.Term) proof.Term {
																return tOr(tAnd(tApp(L.isImmAddr, u("aa")), tEq(akTy, u("kk"), tC("CoreGo.AccessKind.read"))),
																	tAnd(tApp(L.isDataAddr, u("aa")), L.vcLess(v("muVC"), vcx)))
															}), qx),
															tEq(boolTy(), rx, mkBool(false)))))
											})
										})
									})
								})
							})
							branch2 := tLams([]tBnd{
								{"vcx", vcTy()}, {"t1", natTy()}, {"a1", natTy()}, {"k1", akTy}, {"tm1", natTy()},
								{"tx2", natTy()}, {"ax2", natTy()}, {"kx2", akTy}, {"tmx2", natTy()},
								{"sameA", boolTy()}, {"sameT", boolTy()}, {"seen", natTy()}, {"lt", boolTy()},
							}, func(u func(string) proof.Term) proof.Term {
								eSA := tApps(tC("CoreGo.NatBeqEq"), u("a1"), u("ax2"), u("sameA"))
								eST := tApps(tC("CoreGo.NatBeqEq"), u("t1"), u("tx2"), u("sameT"))
								eSn := tApps(tC("CoreGo.VCGetEq"), u("vcx"), u("t1"), u("seen"))
								eLt := tApps(tC("CoreGo.NatLtbEq"), u("seen"), u("tm1"), u("lt"))
								p1 := mkAcc(u("t1"), u("a1"), u("k1"), u("tm1"))
								ci := tAnd(tApp(L.isImmAddr, u("ax2")), tEq(akTy, u("kx2"), tC("CoreGo.AccessKind.read")))
								cd := tAnd(tApp(L.isDataAddr, u("ax2")), L.vcLess(v("muVC"), u("vcx")))
								nAt := L.boolNot(L.boolAnd(tApp(tC("CoreGo.AccessKind.isAtomic"), u("k1")), tApp(tC("CoreGo.AccessKind.isAtomic"), u("kx2"))))
								wOr := L.boolOr(tApp(tC("CoreGo.AccessKind.isWrite"), u("k1")), tApp(tC("CoreGo.AccessKind.isWrite"), u("kx2")))
								resT := L.boolAnd(u("sameA"), L.boolAnd(L.boolNot(u("sameT")), L.boolAnd(nAt, L.boolAnd(wOr, u("lt")))))
								return tLam("hSA", eSA, func(hSA proof.Term) proof.Term {
									return tLam("_hST", eST, func(proof.Term) proof.Term {
										return tLam("hSn", eSn, func(hSn proof.Term) proof.Term {
											return tLam("hLt", eLt, func(hLt proof.Term) proof.Term {
												return tLam("hp1", tApps(L.accOK, v("tS"), v("muVC"), p1), func(hp1 proof.Term) proof.Term {
													return tLam("hsp1", L.natLe(v("tS"), L.vcGet(u("vcx"), L.nat0)), func(hsp1 proof.Term) proof.Term {
														return tLam("hc1", tOr(ci, cd), func(hc1 proof.Term) proof.Term {
															eqSA := tApps(tC("CoreGo.NatBeqEq.rec", tL0),
																tLam("x", natTy(), func(x proof.Term) proof.Term {
																	return tLam("y", natTy(), func(y proof.Term) proof.Term {
																		return tLam("r", boolTy(), func(r proof.Term) proof.Term {
																			return tLam("_", tApps(tC("CoreGo.NatBeqEq"), x, y, r), func(proof.Term) proof.Term { return tEq(boolTy(), L.natBeq(x, y), r) })
																		})
																	})
																}),
																tLams([]tBnd{{"x", natTy()}, {"y", natTy()}}, func(z func(string) proof.Term) proof.Term {
																	return tRefl(boolTy(), L.natBeq(z("x"), z("y")))
																}), u("a1"), u("ax2"), u("sameA"), hSA)
															eqSn := tApps(tC("CoreGo.VCGetEq.rec", tL0),
																tLam("vc0", vcTy(), func(vc0 proof.Term) proof.Term {
																	return tLam("t0", natTy(), func(t0 proof.Term) proof.Term {
																		return tLam("r", natTy(), func(r proof.Term) proof.Term {
																			return tLam("_", tApps(tC("CoreGo.VCGetEq"), vc0, t0, r), func(proof.Term) proof.Term { return tEq(natTy(), L.vcGet(vc0, t0), r) })
																		})
																	})
																}),
																tLams([]tBnd{{"vc0", vcTy()}, {"t0", natTy()}}, func(z func(string) proof.Term) proof.Term {
																	return tRefl(natTy(), L.vcGet(z("vc0"), z("t0")))
																}), u("vcx"), u("t1"), u("seen"), hSn)
															eqLt := tApps(tC("CoreGo.NatLtbEq.rec", tL0),
																tLam("x", natTy(), func(x proof.Term) proof.Term {
																	return tLam("y", natTy(), func(y proof.Term) proof.Term {
																		return tLam("r", boolTy(), func(r proof.Term) proof.Term {
																			return tLam("_", tApps(tC("CoreGo.NatLtbEq"), x, y, r), func(proof.Term) proof.Term { return tEq(boolTy(), L.natLtb(x, y), r) })
																		})
																	})
																}),
																tLams([]tBnd{{"x", natTy()}, {"y", natTy()}}, func(z func(string) proof.Term) proof.Term {
																	return tRefl(boolTy(), L.natLtb(z("x"), z("y")))
																}), u("seen"), u("tm1"), u("lt"), hLt)
															killBySA := func(hSAF proof.Term) proof.Term {
																return tEqSubst(boolTy(), mkBool(false), u("sameA"),
																	func(b proof.Term) proof.Term { return tEq(boolTy(), L.boolAnd(b, L.boolAnd(L.boolNot(u("sameT")), L.boolAnd(nAt, L.boolAnd(wOr, u("lt"))))), mkBool(false)) },
																	tRefl(boolTy(), mkBool(false)), tEqSymm(boolTy(), u("sameA"), mkBool(false), hSAF))
															}
															andFalseL := func(a, b, ha proof.Term) proof.Term {
																return tEqTrans(boolTy(), L.boolAnd(a, b), L.boolAnd(mkBool(false), b), mkBool(false),
																	tCong(boolTy(), boolTy(), tLam("x", boolTy(), func(x proof.Term) proof.Term { return L.boolAnd(x, b) }), a, mkBool(false), ha),
																	tApp(L.boolAndFalseL, b))
															}
															andFalseR := func(a, b, hb proof.Term) proof.Term {
																return tEqTrans(boolTy(), L.boolAnd(a, b), L.boolAnd(a, mkBool(false)), mkBool(false),
																	tCong(boolTy(), boolTy(), tLam("x", boolTy(), func(x proof.Term) proof.Term { return L.boolAnd(a, x) }), b, mkBool(false), hb),
																	tApp(L.boolAndFalseR, a))
															}
															killByW := func(hWF proof.Term) proof.Term {
																t1 := andFalseL(wOr, u("lt"), hWF)
																t2 := andFalseR(nAt, L.boolAnd(wOr, u("lt")), t1)
																t3 := andFalseR(L.boolNot(u("sameT")), L.boolAnd(nAt, L.boolAnd(wOr, u("lt"))), t2)
																return andFalseR(u("sameA"), L.boolAnd(L.boolNot(u("sameT")), L.boolAnd(nAt, L.boolAnd(wOr, u("lt")))), t3)
															}
															killByLe := func(hLe proof.Term) proof.Term {
																hLeS := tEqSubst(natTy(), L.vcGet(u("vcx"), u("t1")), u("seen"), func(s proof.Term) proof.Term { return L.natLe(u("tm1"), s) }, hLe, eqSn)
																hLtF := tEqTrans(boolTy(), u("lt"), L.natLtb(u("seen"), u("tm1")), mkBool(false), tEqSymm(boolTy(), L.natLtb(u("seen"), u("tm1")), u("lt"), eqLt), tApps(L.natLtbFalseOfLe, u("seen"), u("tm1"), hLeS))
																return andFalseR(u("sameA"), L.boolAnd(L.boolNot(u("sameT")), L.boolAnd(nAt, L.boolAnd(wOr, u("lt")))),
																	andFalseR(L.boolNot(u("sameT")), L.boolAnd(nAt, L.boolAnd(wOr, u("lt"))),
																		andFalseR(nAt, L.boolAnd(wOr, u("lt")),
																			andFalseR(wOr, u("lt"), hLtF))))
															}
															return boolCasesEqDep(u("sameA"),
																func(proof.Term) proof.Term { return tEq(boolTy(), resT, mkBool(false)) },
																func(hSAT proof.Term) proof.Term {
																	eqA := tApps(L.natBeqSound, u("a1"), u("ax2"), tEqTrans(boolTy(), L.natBeq(u("a1"), u("ax2")), u("sameA"), mkBool(true), eqSA, hSAT))
																	isR := tEq(akTy, u("k1"), tC("CoreGo.AccessKind.read"))
																	pre := tAnd(tEq(natTy(), u("t1"), L.nat0), L.natLe(u("tm1"), v("tS")))
																	p0 := tAnd(tEq(natTy(), u("a1"), L.nat0), isR)
																	p1 := tAnd(tEq(natTy(), u("a1"), L.nat1), tOr(isR, pre))
																	p5 := tAnd(tEq(natTy(), u("a1"), L.nat5), isR)
																	pd := tAnd(tApp(L.isDataAddr, u("a1")), tOr(pre, L.natLe(u("tm1"), L.vcGet(v("muVC"), u("t1")))))
																	r5d := tOr(p5, pd)
																	r15d := tOr(p1, r5d)
																	killPre := func(hpr proof.Term) proof.Term {
																		ht0 := tAndL(tEq(natTy(), u("t1"), L.nat0), L.natLe(u("tm1"), v("tS")), hpr)
																		htm := tAndR(tEq(natTy(), u("t1"), L.nat0), L.natLe(u("tm1"), v("tS")), hpr)
																		return killByLe(tApps(L.natLeTrans, u("tm1"), v("tS"), L.vcGet(u("vcx"), u("t1")), htm,
																			tEqSubst(natTy(), L.nat0, u("t1"), func(x proof.Term) proof.Term { return L.natLe(v("tS"), L.vcGet(u("vcx"), x)) }, hsp1, tEqSymm(natTy(), u("t1"), L.nat0, ht0))))
																	}
																	return tOrRec(ci, cd, tEq(boolTy(), resT, mkBool(false)),
																		tLam("hi", ci, func(hi proof.Term) proof.Term {
																			hiA := tAndL(tApp(L.isImmAddr, u("ax2")), tEq(akTy, u("kx2"), tC("CoreGo.AccessKind.read")), hi)
																			hk2 := tAndR(tApp(L.isImmAddr, u("ax2")), tEq(akTy, u("kx2"), tC("CoreGo.AccessKind.read")), hi)
																			hw2 := tCong(akTy, boolTy(), tC("CoreGo.AccessKind.isWrite"), u("kx2"), tC("CoreGo.AccessKind.read"), hk2)
																			bothRead := func(hk1 proof.Term) proof.Term {
																				hw1 := tCong(akTy, boolTy(), tC("CoreGo.AccessKind.isWrite"), u("k1"), tC("CoreGo.AccessKind.read"), hk1)
																				return killByW(tApps(L.boolOrFalse, tApp(tC("CoreGo.AccessKind.isWrite"), u("k1")), tApp(tC("CoreGo.AccessKind.isWrite"), u("kx2")), hw1, hw2))
																			}
																			return tOrRec(p0, r15d, tEq(boolTy(), resT, mkBool(false)),
																				tLam("h0", p0, func(h0 proof.Term) proof.Term { return bothRead(tAndR(tEq(natTy(), u("a1"), L.nat0), isR, h0)) }),
																				tLam("h15d", r15d, func(h15d proof.Term) proof.Term {
																					return tOrRec(p1, r5d, tEq(boolTy(), resT, mkBool(false)),
																						tLam("h1", p1, func(h1 proof.Term) proof.Term {
																							return tOrRec(isR, pre, tEq(boolTy(), resT, mkBool(false)),
																								tLam("hr", isR, bothRead), tLam("hpr", pre, killPre),
																								tAndR(tEq(natTy(), u("a1"), L.nat1), tOr(isR, pre), h1))
																						}),
																						tLam("h5d", r5d, func(h5d proof.Term) proof.Term {
																							return tOrRec(p5, pd, tEq(boolTy(), resT, mkBool(false)),
																								tLam("h5", p5, func(h5 proof.Term) proof.Term { return bothRead(tAndR(tEq(natTy(), u("a1"), L.nat5), isR, h5)) }),
																								tLam("hd", pd, func(hd proof.Term) proof.Term {
																									hdA := tEqSubst(natTy(), u("a1"), u("ax2"), func(x proof.Term) proof.Term { return tApp(L.isDataAddr, x) }, tAndL(tApp(L.isDataAddr, u("a1")), tOr(pre, L.natLe(u("tm1"), L.vcGet(v("muVC"), u("t1")))), hd), eqA)
																									return tFalseRec(tEq(boolTy(), resT, mkBool(false)), tApps(L.immNeData, u("ax2"), hiA, hdA))
																								}), h5d)
																						}), h15d)
																				}), hp1)
																		}),
																		tLam("hd", cd, func(hd proof.Term) proof.Term {
																			hdA2 := tAndL(tApp(L.isDataAddr, u("ax2")), L.vcLess(v("muVC"), u("vcx")), hd)
																			hmu := tAndR(tApp(L.isDataAddr, u("ax2")), L.vcLess(v("muVC"), u("vcx")), hd)
																			killImm := func(hiA1 proof.Term) proof.Term {
																				hiA2 := tEqSubst(natTy(), u("a1"), u("ax2"), func(x proof.Term) proof.Term { return tApp(L.isImmAddr, x) }, hiA1, eqA)
																				return tFalseRec(tEq(boolTy(), resT, mkBool(false)), tApps(L.immNeData, u("ax2"), hiA2, hdA2))
																			}
																			imm0 := func(x proof.Term) proof.Term { return tOrInl(tEq(natTy(), u("a1"), L.nat0), tOr(tEq(natTy(), u("a1"), L.nat1), tEq(natTy(), u("a1"), L.nat5)), x) }
																			imm1 := func(x proof.Term) proof.Term { return tOrInr(tEq(natTy(), u("a1"), L.nat0), tOr(tEq(natTy(), u("a1"), L.nat1), tEq(natTy(), u("a1"), L.nat5)), tOrInl(tEq(natTy(), u("a1"), L.nat1), tEq(natTy(), u("a1"), L.nat5), x)) }
																			imm5 := func(x proof.Term) proof.Term { return tOrInr(tEq(natTy(), u("a1"), L.nat0), tOr(tEq(natTy(), u("a1"), L.nat1), tEq(natTy(), u("a1"), L.nat5)), tOrInr(tEq(natTy(), u("a1"), L.nat1), tEq(natTy(), u("a1"), L.nat5), x)) }
																			return tOrRec(p0, r15d, tEq(boolTy(), resT, mkBool(false)),
																				tLam("h0", p0, func(h0 proof.Term) proof.Term { return killImm(imm0(tAndL(tEq(natTy(), u("a1"), L.nat0), isR, h0))) }),
																				tLam("h15d", r15d, func(h15d proof.Term) proof.Term {
																					return tOrRec(p1, r5d, tEq(boolTy(), resT, mkBool(false)),
																						tLam("h1", p1, func(h1 proof.Term) proof.Term { return killImm(imm1(tAndL(tEq(natTy(), u("a1"), L.nat1), tOr(isR, pre), h1))) }),
																						tLam("h5d", r5d, func(h5d proof.Term) proof.Term {
																							return tOrRec(p5, pd, tEq(boolTy(), resT, mkBool(false)),
																								tLam("h5", p5, func(h5 proof.Term) proof.Term { return killImm(imm5(tAndL(tEq(natTy(), u("a1"), L.nat5), isR, h5))) }),
																								tLam("hd2", pd, func(hd2 proof.Term) proof.Term {
																									return tOrRec(pre, L.natLe(u("tm1"), L.vcGet(v("muVC"), u("t1"))), tEq(boolTy(), resT, mkBool(false)),
																										tLam("hpr", pre, killPre),
																										tLam("hml", L.natLe(u("tm1"), L.vcGet(v("muVC"), u("t1"))), func(hml proof.Term) proof.Term {
																											return killByLe(tApps(L.natLeTrans, u("tm1"), L.vcGet(v("muVC"), u("t1")), L.vcGet(u("vcx"), u("t1")), hml, tApp(hmu, u("t1"))))
																										}), tAndR(tApp(L.isDataAddr, u("a1")), tOr(pre, L.natLe(u("tm1"), L.vcGet(v("muVC"), u("t1")))), hd2))
																								}), h5d)
																						}), h15d)
																				}), hp1)
																		}), hc1)
																},
																killBySA)
														})
													})
												})
											})
										})
									})
								})
							})
							return tApps(tC("CoreGo.ConflictEq.rec"), mot, branch2, v("vc"), v("p"), acc, v("res"), hcf, hp, hsp, hc)
						})
					})
				})
			})
		}))

	L.hasRaceFalse = e.def("RB.hasRace_false_of_ok",
		tPis([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"ps", listTy(accTy())}, {"vc", vcTy()},
			{"t2", natTy()}, {"a2", natTy()}, {"k2", akTy}, {"tm2", natTy()}, {"res", boolTy()},
		}, func(v func(string) proof.Term) proof.Term {
			acc := mkAcc(v("t2"), v("a2"), v("k2"), v("tm2"))
			curOK := tOr(tAnd(tApp(L.isImmAddr, v("a2")), tEq(akTy, v("k2"), tC("CoreGo.AccessKind.read"))),
				tAnd(tApp(L.isDataAddr, v("a2")), L.vcLess(v("muVC"), v("vc"))))
			return tArr(tApps(L.allAccOK, v("tS"), v("muVC"), v("ps")),
				tArr(L.natLe(v("tS"), L.vcGet(v("vc"), L.nat0)),
					tArr(curOK,
						tArr(tApps(tC("CoreGo.HasRaceEq"), v("ps"), v("vc"), acc, v("res")),
							tEq(boolTy(), v("res"), mkBool(false))))))
		}),
		tLams([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"ps", listTy(accTy())}, {"vc", vcTy()},
			{"t2", natTy()}, {"a2", natTy()}, {"k2", akTy}, {"tm2", natTy()}, {"res", boolTy()},
		}, func(v func(string) proof.Term) proof.Term {
			acc := mkAcc(v("t2"), v("a2"), v("k2"), v("tm2"))
			return tLam("hps", tApps(L.allAccOK, v("tS"), v("muVC"), v("ps")), func(hps proof.Term) proof.Term {
				return tLam("hsp", L.natLe(v("tS"), L.vcGet(v("vc"), L.nat0)), func(hsp proof.Term) proof.Term {
					curImm := tAnd(tApp(L.isImmAddr, v("a2")), tEq(akTy, v("k2"), tC("CoreGo.AccessKind.read")))
					curData := tAnd(tApp(L.isDataAddr, v("a2")), L.vcLess(v("muVC"), v("vc")))
					return tLam("hc", tOr(curImm, curData), func(hc proof.Term) proof.Term {
						return tLam("hr", tApps(tC("CoreGo.HasRaceEq"), v("ps"), v("vc"), acc, v("res")), func(hr proof.Term) proof.Term {
							mot := tLam("psx", listTy(accTy()), func(psx proof.Term) proof.Term {
								return tLam("vcx", vcTy(), func(vcx proof.Term) proof.Term {
									return tLam("qx", accTy(), func(qx proof.Term) proof.Term {
										return tLam("rx", boolTy(), func(rx proof.Term) proof.Term {
											return tLam("_", tApps(tC("CoreGo.HasRaceEq"), psx, vcx, qx, rx), func(proof.Term) proof.Term {
												return tArr(tApps(L.allAccOK, v("tS"), v("muVC"), psx),
													tArr(L.natLe(v("tS"), L.vcGet(vcx, L.nat0)),
														tArr(tApps(tC("CoreGo.Access.rec", tL1), tLam("_", accTy(), func(proof.Term) proof.Term { return tProp }),
															tLams([]tBnd{{"tt", natTy()}, {"aa", natTy()}, {"kk", akTy}, {"mm", natTy()}}, func(u func(string) proof.Term) proof.Term {
																return tOr(tAnd(tApp(L.isImmAddr, u("aa")), tEq(akTy, u("kk"), tC("CoreGo.AccessKind.read"))),
																	tAnd(tApp(L.isDataAddr, u("aa")), L.vcLess(v("muVC"), vcx)))
															}), qx),
															tEq(boolTy(), rx, mkBool(false)))))
											})
										})
									})
								})
							})
							bNil := tLams([]tBnd{{"vcx", vcTy()}, {"qx", accTy()}}, func(u func(string) proof.Term) proof.Term {
								return tLam("_", tTrue(), func(proof.Term) proof.Term {
									return tLam("_", L.natLe(v("tS"), L.vcGet(u("vcx"), L.nat0)), func(proof.Term) proof.Term {
										return tLam("_", tApps(tC("CoreGo.Access.rec", tL1), tLam("_", accTy(), func(proof.Term) proof.Term { return tProp }),
											tLams([]tBnd{{"tt", natTy()}, {"aa", natTy()}, {"kk", akTy}, {"mm", natTy()}}, func(w func(string) proof.Term) proof.Term {
												return tOr(tAnd(tApp(L.isImmAddr, w("aa")), tEq(akTy, w("kk"), tC("CoreGo.AccessKind.read"))),
													tAnd(tApp(L.isDataAddr, w("aa")), L.vcLess(v("muVC"), u("vcx"))))
											}), u("qx")), func(proof.Term) proof.Term { return tRefl(boolTy(), mkBool(false)) })
									})
								})
							})
							bCons := tLams([]tBnd{{"px", accTy()}, {"rest", listTy(accTy())}, {"vcx", vcTy()}, {"qx", accTy()}, {"c1", boolTy()}, {"c2", boolTy()}}, func(u func(string) proof.Term) proof.Term {
								qOK := tApps(tC("CoreGo.Access.rec", tL1), tLam("_", accTy(), func(proof.Term) proof.Term { return tProp }),
									tLams([]tBnd{{"tt", natTy()}, {"aa", natTy()}, {"kk", akTy}, {"mm", natTy()}}, func(w func(string) proof.Term) proof.Term {
										return tOr(tAnd(tApp(L.isImmAddr, w("aa")), tEq(akTy, w("kk"), tC("CoreGo.AccessKind.read"))),
											tAnd(tApp(L.isDataAddr, w("aa")), L.vcLess(v("muVC"), u("vcx"))))
									}), u("qx"))
								return tLam("hcf", tApps(tC("CoreGo.ConflictEq"), u("vcx"), u("px"), u("qx"), u("c1")), func(hcf proof.Term) proof.Term {
									return tLam("_hr", tApps(tC("CoreGo.HasRaceEq"), u("rest"), u("vcx"), u("qx"), u("c2")), func(proof.Term) proof.Term {
										return tLam("ih", tArr(tApps(L.allAccOK, v("tS"), v("muVC"), u("rest")), tArr(L.natLe(v("tS"), L.vcGet(u("vcx"), L.nat0)), tArr(qOK, tEq(boolTy(), u("c2"), mkBool(false))))), func(ih proof.Term) proof.Term {
											return tLam("hal", tAnd(tApps(L.accOK, v("tS"), v("muVC"), u("px")), tApps(L.allAccOK, v("tS"), v("muVC"), u("rest"))), func(hal proof.Term) proof.Term {
												return tLam("hs", L.natLe(v("tS"), L.vcGet(u("vcx"), L.nat0)), func(hs proof.Term) proof.Term {
													return tLam("hq", qOK, func(hq proof.Term) proof.Term {
														hp := tAndL(tApps(L.accOK, v("tS"), v("muVC"), u("px")), tApps(L.allAccOK, v("tS"), v("muVC"), u("rest")), hal)
														hrest := tAndR(tApps(L.accOK, v("tS"), v("muVC"), u("px")), tApps(L.allAccOK, v("tS"), v("muVC"), u("rest")), hal)
														hc2 := tApps(ih, hrest, hs, hq)
														hc1 := tApps(tC("CoreGo.Access.rec", tL0),
															tLam("qq", accTy(), func(qq proof.Term) proof.Term {
																return tArr(tApps(tC("CoreGo.ConflictEq"), u("vcx"), u("px"), qq, u("c1")),
																	tArr(tApps(tC("CoreGo.Access.rec", tL1), tLam("_", accTy(), func(proof.Term) proof.Term { return tProp }),
																		tLams([]tBnd{{"tt", natTy()}, {"aa", natTy()}, {"kk", akTy}, {"mm", natTy()}}, func(w func(string) proof.Term) proof.Term {
																			return tOr(tAnd(tApp(L.isImmAddr, w("aa")), tEq(akTy, w("kk"), tC("CoreGo.AccessKind.read"))),
																				tAnd(tApp(L.isDataAddr, w("aa")), L.vcLess(v("muVC"), u("vcx"))))
																		}), qq),
																		tEq(boolTy(), u("c1"), mkBool(false))))
															}),
															tLams([]tBnd{{"tt", natTy()}, {"aa", natTy()}, {"kk", akTy}, {"mm", natTy()}}, func(w func(string) proof.Term) proof.Term {
																return tLam("hcf2", tApps(tC("CoreGo.ConflictEq"), u("vcx"), u("px"), mkAcc(w("tt"), w("aa"), w("kk"), w("mm")), u("c1")), func(hcf2 proof.Term) proof.Term {
																	return tLam("hq2", tOr(tAnd(tApp(L.isImmAddr, w("aa")), tEq(akTy, w("kk"), tC("CoreGo.AccessKind.read"))),
																		tAnd(tApp(L.isDataAddr, w("aa")), L.vcLess(v("muVC"), u("vcx")))), func(hq2 proof.Term) proof.Term {
																		return tApps(L.conflictFalse, v("tS"), v("muVC"), u("vcx"), u("px"), w("tt"), w("aa"), w("kk"), w("mm"), u("c1"), hp, hs, hq2, hcf2)
																	})
																})
															}), u("qx"), hcf, hq)
														return tApps(L.boolOrFalse, u("c1"), u("c2"), hc1, hc2)
													})
												})
											})
										})
									})
								})
							})
							return tApps(tC("CoreGo.HasRaceEq.rec"), mot, bNil, bCons, v("ps"), v("vc"), acc, v("res"), hr, hps, hsp, hc)
						})
					})
				})
			})
		}))

	// ---- Concrete ringbuf data predicates & BV64(0..4) arithmetic ----
	L.isIdx = e.def("RB.isIdx", tArr(bvTy(), tProp),
		tLam("x", bvTy(), func(x proof.Term) proof.Term {
			return orChain(tEq(bvTy(), x, L.bv0), tEq(bvTy(), x, L.bv1), tEq(bvTy(), x, L.bv2), tEq(bvTy(), x, L.bv3))
		}))
	L.isCnt = e.def("RB.isCnt", tArr(bvTy(), tProp),
		tLam("x", bvTy(), func(x proof.Term) proof.Term {
			return orChain(tEq(bvTy(), x, L.bv0), tEq(bvTy(), x, L.bv1), tEq(bvTy(), x, L.bv2), tEq(bvTy(), x, L.bv3), tEq(bvTy(), x, L.bv4))
		}))
	L.isCntPos = e.def("RB.isCntPos", tArr(bvTy(), tProp),
		tLam("x", bvTy(), func(x proof.Term) proof.Term {
			return orChain(tEq(bvTy(), x, L.bv1), tEq(bvTy(), x, L.bv2), tEq(bvTy(), x, L.bv3), tEq(bvTy(), x, L.bv4))
		}))
	L.isCntNot4 = e.def("RB.isCntNot4", tArr(bvTy(), tProp),
		tLam("x", bvTy(), func(x proof.Term) proof.Term {
			return orChain(tEq(bvTy(), x, L.bv0), tEq(bvTy(), x, L.bv1), tEq(bvTy(), x, L.bv2), tEq(bvTy(), x, L.bv3))
		}))
	pairNV := prodTy(natTy(), valTy())
	L.mkGH = e.def("RB.mkGH", tArrs(bvTy(), bvTy(), bvTy(), valTy(), valTy(), valTy(), valTy(), heapTy()),
		tLams([]tBnd{{"h", bvTy()}, {"t", bvTy()}, {"c", bvTy()}, {"b0", valTy()}, {"b1", valTy()}, {"b2", valTy()}, {"b3", valTy()}}, func(v func(string) proof.Term) proof.Term {
			kv := func(k, val proof.Term) proof.Term { return mkPair(natTy(), valTy(), k, val) }
			return mkList(pairNV,
				kv(L.nat0, tApp(tC("CoreGo.Val.mutex"), L.nat0)),
				kv(L.nat2, mkVI(v("h"))),
				kv(L.nat3, mkVI(v("t"))),
				kv(L.nat4, mkVI(v("c"))),
				kv(L.nat5, L.vi4),
				kv(L.nat6, v("b0")),
				kv(L.nat7, v("b1")),
				kv(L.nat8, v("b2")),
				kv(L.nat9, v("b3")),
				kv(L.nat1, tApp(tC("CoreGo.Val.ptr"), L.nat6)),
			)
		}))

	// Helper to case-split a finite disjunction of equalities.
	splitOrEq := func(x proof.Term, vals []proof.Term, goal proof.Term, hOr proof.Term, fn func(i int, val, heq proof.Term) proof.Term) proof.Term {
		var rec func(i int, p proof.Term) proof.Term
		rec = func(i int, p proof.Term) proof.Term {
			if i == len(vals)-1 {
				return fn(i, vals[i], p)
			}
			l := tEq(bvTy(), x, vals[i])
			var rest proof.Term = tEq(bvTy(), x, vals[len(vals)-1])
			for j := len(vals) - 2; j > i; j-- {
				rest = tOr(tEq(bvTy(), x, vals[j]), rest)
			}
			return tOrRec(l, rest, goal,
				tLam("hl", l, func(hl proof.Term) proof.Term { return fn(i, vals[i], hl) }),
				tLam("hr", rest, func(hr proof.Term) proof.Term { return rec(i+1, hr) }), p)
		}
		return rec(0, hOr)
	}
	introOrBV := func(x proof.Term, vals []proof.Term, idx int, hEq proof.Term) proof.Term {
		var build func(i int) proof.Term
		build = func(i int) proof.Term {
			if i == len(vals)-1 {
				return hEq
			}
			var rest proof.Term = tEq(bvTy(), x, vals[len(vals)-1])
			for j := len(vals) - 2; j > i; j-- {
				rest = tOr(tEq(bvTy(), x, vals[j]), rest)
			}
			if i == idx {
				return tOrInl(tEq(bvTy(), x, vals[i]), rest, hEq)
			}
			return tOrInr(tEq(bvTy(), x, vals[i]), rest, build(i+1))
		}
		return build(0)
	}
	bvs03 := []proof.Term{L.bv0, L.bv1, L.bv2, L.bv3}
	bvs04 := []proof.Term{L.bv0, L.bv1, L.bv2, L.bv3, L.bv4}
	bvs14 := []proof.Term{L.bv1, L.bv2, L.bv3, L.bv4}

	L.bvEq0 = e.def("RB.bv_eq0",
		tPi("c", bvTy(), func(c proof.Term) proof.Term {
			return tArr(tApp(L.isCnt, c),
				tAnd(
					tArr(tEq(boolTy(), tApps(tC("CoreGo.bvEqb"), c, L.bv0), mkBool(true)), tEq(bvTy(), c, L.bv0)),
					tArr(tEq(boolTy(), tApps(tC("CoreGo.bvEqb"), c, L.bv0), mkBool(false)), tApp(L.isCntPos, c))))
		}),
		tLam("c", bvTy(), func(c proof.Term) proof.Term {
			pA := tArr(tEq(boolTy(), tApps(tC("CoreGo.bvEqb"), c, L.bv0), mkBool(true)), tEq(bvTy(), c, L.bv0))
			pB := tArr(tEq(boolTy(), tApps(tC("CoreGo.bvEqb"), c, L.bv0), mkBool(false)), tApp(L.isCntPos, c))
			return tLam("hc", tApp(L.isCnt, c), func(hc proof.Term) proof.Term {
				return splitOrEq(c, bvs04, tAnd(pA, pB), hc, func(i int, val, heq proof.Term) proof.Term {
					return tEqSubst(bvTy(), val, c, func(x proof.Term) proof.Term {
						return tAnd(
							tArr(tEq(boolTy(), tApps(tC("CoreGo.bvEqb"), x, L.bv0), mkBool(true)), tEq(bvTy(), x, L.bv0)),
							tArr(tEq(boolTy(), tApps(tC("CoreGo.bvEqb"), x, L.bv0), mkBool(false)), tApp(L.isCntPos, x)))
					}, func() proof.Term {
						pAv := tArr(tEq(boolTy(), tApps(tC("CoreGo.bvEqb"), val, L.bv0), mkBool(true)), tEq(bvTy(), val, L.bv0))
						pBv := tArr(tEq(boolTy(), tApps(tC("CoreGo.bvEqb"), val, L.bv0), mkBool(false)), tApp(L.isCntPos, val))
						if i == 0 {
							return tAndI(pAv, pBv,
								tLam("_", tEq(boolTy(), mkBool(true), mkBool(true)), func(proof.Term) proof.Term { return tRefl(bvTy(), L.bv0) }),
								tLam("hf", tEq(boolTy(), mkBool(true), mkBool(false)), func(hf proof.Term) proof.Term { return tFalseRec(tApp(L.isCntPos, L.bv0), tApp(L.eqBoolTNeF, hf)) }))
						}
						return tAndI(pAv, pBv,
							tLam("ht", tEq(boolTy(), mkBool(false), mkBool(true)), func(ht proof.Term) proof.Term { return tFalseRec(tEq(bvTy(), val, L.bv0), tApp(L.eqBoolFNeT, ht)) }),
							tLam("_", tEq(boolTy(), mkBool(false), mkBool(false)), func(proof.Term) proof.Term { return introOrBV(val, bvs14, i-1, tRefl(bvTy(), val)) }))
					}(), tEqSymm(bvTy(), c, val, heq))
				})
			})
		}))
	L.bvEq4 = e.def("RB.bv_eq4",
		tPi("c", bvTy(), func(c proof.Term) proof.Term {
			return tArr(tApp(L.isCnt, c),
				tAnd(
					tArr(tEq(boolTy(), tApps(tC("CoreGo.bvEqb"), c, L.bv4), mkBool(true)), tEq(bvTy(), c, L.bv4)),
					tArr(tEq(boolTy(), tApps(tC("CoreGo.bvEqb"), c, L.bv4), mkBool(false)), tApp(L.isCntNot4, c))))
		}),
		tLam("c", bvTy(), func(c proof.Term) proof.Term {
			pA := tArr(tEq(boolTy(), tApps(tC("CoreGo.bvEqb"), c, L.bv4), mkBool(true)), tEq(bvTy(), c, L.bv4))
			pB := tArr(tEq(boolTy(), tApps(tC("CoreGo.bvEqb"), c, L.bv4), mkBool(false)), tApp(L.isCntNot4, c))
			return tLam("hc", tApp(L.isCnt, c), func(hc proof.Term) proof.Term {
				return splitOrEq(c, bvs04, tAnd(pA, pB), hc, func(i int, val, heq proof.Term) proof.Term {
					return tEqSubst(bvTy(), val, c, func(x proof.Term) proof.Term {
						return tAnd(
							tArr(tEq(boolTy(), tApps(tC("CoreGo.bvEqb"), x, L.bv4), mkBool(true)), tEq(bvTy(), x, L.bv4)),
							tArr(tEq(boolTy(), tApps(tC("CoreGo.bvEqb"), x, L.bv4), mkBool(false)), tApp(L.isCntNot4, x)))
					}, func() proof.Term {
						pAv := tArr(tEq(boolTy(), tApps(tC("CoreGo.bvEqb"), val, L.bv4), mkBool(true)), tEq(bvTy(), val, L.bv4))
						pBv := tArr(tEq(boolTy(), tApps(tC("CoreGo.bvEqb"), val, L.bv4), mkBool(false)), tApp(L.isCntNot4, val))
						if i == 4 {
							return tAndI(pAv, pBv,
								tLam("_", tEq(boolTy(), mkBool(true), mkBool(true)), func(proof.Term) proof.Term { return tRefl(bvTy(), L.bv4) }),
								tLam("hf", tEq(boolTy(), mkBool(true), mkBool(false)), func(hf proof.Term) proof.Term { return tFalseRec(tApp(L.isCntNot4, L.bv4), tApp(L.eqBoolTNeF, hf)) }))
						}
						return tAndI(pAv, pBv,
							tLam("ht", tEq(boolTy(), mkBool(false), mkBool(true)), func(ht proof.Term) proof.Term { return tFalseRec(tEq(bvTy(), val, L.bv4), tApp(L.eqBoolFNeT, ht)) }),
							tLam("_", tEq(boolTy(), mkBool(false), mkBool(false)), func(proof.Term) proof.Term { return introOrBV(val, bvs03, i, tRefl(bvTy(), val)) }))
					}(), tEqSymm(bvTy(), c, val, heq))
				})
			})
		}))
	// ---- Modular inductive BV64(0..4) arithmetic (avoids 64-bit reduction blowup) ----
	blTy := listTy(boolTy())
	repB := e.def("RB.rep_b", tArrs(boolTy(), natTy(), blTy),
		tLam("b", boolTy(), func(b proof.Term) proof.Term {
			return tLam("n", natTy(), func(n proof.Term) proof.Term {
				return tApps(tC("Nat.rec", tL1), tLam("_", natTy(), func(proof.Term) proof.Term { return blTy }),
					mkNil(boolTy()), tLam("_", natTy(), func(proof.Term) proof.Term {
						return tLam("ih", blTy, func(ih proof.Term) proof.Term { return mkCons(boolTy(), b, ih) })
					}), n)
			})
		}))
	mkRep := func(b bool, n proof.Term) proof.Term { return tApps(repB, mkBool(b), n) }
	nat61 := nat(61)
	nSucc := func(x proof.Term) proof.Term { return tApp(tC("Nat.succ"), x) }
	bNot := func(x proof.Term) proof.Term { return tApp(tC("CoreGo.bitsNot"), x) }
	bAddC := func(x, c, y proof.Term) proof.Term { return tApps(tC("CoreGo.bitsAddCarry"), x, c, y) }
	bUltA := func(x, y, c proof.Term) proof.Term { return tApps(tC("CoreGo.bitsUltAux"), x, y, c) }
	bEqb := func(x, y proof.Term) proof.Term { return tApps(tC("CoreGo.bitsEqb"), x, y) }
	bSign := func(x proof.Term) proof.Term { return tApp(tC("CoreGo.bitsSign"), x) }
	bToNat := func(x proof.Term) proof.Term { return tApp(tC("CoreGo.bitsToNat"), x) }
	nToBits := func(l, n proof.Term) proof.Term { return tApps(tC("CoreGo.natToBits"), l, n) }
	bvBits := func(x proof.Term) proof.Term { return tApp(tC("CoreGo.BitVec.bits"), x) }
	natInd := func(mot func(proof.Term) proof.Term, base proof.Term, step func(k, ih proof.Term) proof.Term, n proof.Term) proof.Term {
		return tApps(tC("Nat.rec", tL0),
			tLam("k", natTy(), mot),
			base,
			tLam("k", natTy(), func(k proof.Term) proof.Term {
				return tLam("ih", mot(k), func(ih proof.Term) proof.Term { return step(k, ih) })
			}), n)
	}
	// RB.bits_not_rep : ∀ b n, bitsNot (rep_b b n) = rep_b (Bool.not b) n
	bitsNotRep := e.def("RB.bits_not_rep",
		tPi("b", boolTy(), func(b proof.Term) proof.Term {
			return tPi("n", natTy(), func(n proof.Term) proof.Term {
				return tEq(blTy, bNot(tApps(repB, b, n)), tApps(repB, L.boolNot(b), n))
			})
		}),
		tLam("b", boolTy(), func(b proof.Term) proof.Term {
			return tLam("n", natTy(), func(n proof.Term) proof.Term {
				return natInd(
					func(k proof.Term) proof.Term { return tEq(blTy, bNot(tApps(repB, b, k)), tApps(repB, L.boolNot(b), k)) },
					tRefl(blTy, mkNil(boolTy())),
					func(k, ih proof.Term) proof.Term {
						return tCong(blTy, blTy, tLam("t", blTy, func(t proof.Term) proof.Term { return mkCons(boolTy(), L.boolNot(b), t) }),
							bNot(tApps(repB, b, k)), tApps(repB, L.boolNot(b), k), ih)
					}, n)
			})
		}))
	// RB.bits_add_tt_nil : ∀ n, bitsAddCarry (rep_b T n) T [] = rep_b F n
	// RB.bits_add_tf_nil : ∀ n, bitsAddCarry (rep_b T n) F [] = rep_b T n
	bitsAddTFNil := e.def("RB.bits_add_tf_nil",
		tPi("n", natTy(), func(n proof.Term) proof.Term {
			return tEq(blTy, bAddC(mkRep(true, n), mkBool(false), mkNil(boolTy())), mkRep(true, n))
		}),
		tLam("n", natTy(), func(n proof.Term) proof.Term {
			return natInd(
				func(k proof.Term) proof.Term {
					return tEq(blTy, bAddC(mkRep(true, k), mkBool(false), mkNil(boolTy())), mkRep(true, k))
				},
				tRefl(blTy, mkNil(boolTy())),
				func(k, ih proof.Term) proof.Term {
					return tCong(blTy, blTy, tLam("t", blTy, func(t proof.Term) proof.Term { return mkCons(boolTy(), mkBool(true), t) }),
						bAddC(mkRep(true, k), mkBool(false), mkNil(boolTy())), mkRep(true, k), ih)
				}, n)
		}))
	// RB.bits_add_ft_t : ∀ n, bitsAddCarry (rep_b F n) T (rep_b T n) = rep_b F n
	bitsAddFTT := e.def("RB.bits_add_ft_t",
		tPi("n", natTy(), func(n proof.Term) proof.Term {
			return tEq(blTy, bAddC(mkRep(false, n), mkBool(true), mkRep(true, n)), mkRep(false, n))
		}),
		tLam("n", natTy(), func(n proof.Term) proof.Term {
			return natInd(
				func(k proof.Term) proof.Term {
					return tEq(blTy, bAddC(mkRep(false, k), mkBool(true), mkRep(true, k)), mkRep(false, k))
				},
				tRefl(blTy, mkNil(boolTy())),
				func(k, ih proof.Term) proof.Term {
					return tCong(blTy, blTy, tLam("t", blTy, func(t proof.Term) proof.Term { return mkCons(boolTy(), mkBool(false), t) }),
						bAddC(mkRep(false, k), mkBool(true), mkRep(true, k)), mkRep(false, k), ih)
				}, n)
		}))
	// RB.bits_add_ff_f : ∀ n, bitsAddCarry (rep_b F n) F (rep_b F n) = rep_b F n
	bitsAddFFF := e.def("RB.bits_add_ff_f",
		tPi("n", natTy(), func(n proof.Term) proof.Term {
			return tEq(blTy, bAddC(mkRep(false, n), mkBool(false), mkRep(false, n)), mkRep(false, n))
		}),
		tLam("n", natTy(), func(n proof.Term) proof.Term {
			return natInd(
				func(k proof.Term) proof.Term {
					return tEq(blTy, bAddC(mkRep(false, k), mkBool(false), mkRep(false, k)), mkRep(false, k))
				},
				tRefl(blTy, mkNil(boolTy())),
				func(k, ih proof.Term) proof.Term {
					return tCong(blTy, blTy, tLam("t", blTy, func(t proof.Term) proof.Term { return mkCons(boolTy(), mkBool(false), t) }),
						bAddC(mkRep(false, k), mkBool(false), mkRep(false, k)), mkRep(false, k), ih)
				}, n)
		}))
	// RB.bits_ult_rep_f : ∀ n acc, bitsUltAux (rep_b F n) (rep_b F n) acc = acc
	bitsUltRepF := e.def("RB.bits_ult_rep_f",
		tPi("n", natTy(), func(n proof.Term) proof.Term {
			return tPi("a", boolTy(), func(a proof.Term) proof.Term {
				return tEq(boolTy(), bUltA(mkRep(false, n), mkRep(false, n), a), a)
			})
		}),
		tLam("n", natTy(), func(n proof.Term) proof.Term {
			return natInd(
				func(k proof.Term) proof.Term {
					return tPi("a", boolTy(), func(a proof.Term) proof.Term {
						return tEq(boolTy(), bUltA(mkRep(false, k), mkRep(false, k), a), a)
					})
				},
				tLam("a", boolTy(), func(a proof.Term) proof.Term { return tRefl(boolTy(), a) }),
				func(k, ih proof.Term) proof.Term {
					return tLam("a", boolTy(), func(a proof.Term) proof.Term { return tApp(ih, a) })
				}, n)
		}))
	// RB.bits_eqb_rep_f : ∀ n, bitsEqb (rep_b F n) (rep_b F n) = true
	bitsEqbRepF := e.def("RB.bits_eqb_rep_f",
		tPi("n", natTy(), func(n proof.Term) proof.Term {
			return tEq(boolTy(), bEqb(mkRep(false, n), mkRep(false, n)), mkBool(true))
		}),
		tLam("n", natTy(), func(n proof.Term) proof.Term {
			return natInd(
				func(k proof.Term) proof.Term {
					return tEq(boolTy(), bEqb(mkRep(false, k), mkRep(false, k)), mkBool(true))
				},
				tRefl(boolTy(), mkBool(true)),
				func(k, ih proof.Term) proof.Term { return ih }, n)
		}))
	// RB.bits_sign_rep_f : ∀ n, bitsSign (rep_b F (succ n)) = false
	bitsSignRepF := e.def("RB.bits_sign_rep_f",
		tPi("n", natTy(), func(n proof.Term) proof.Term {
			return tEq(boolTy(), bSign(mkRep(false, nSucc(n))), mkBool(false))
		}),
		tLam("n", natTy(), func(n proof.Term) proof.Term {
			return natInd(
				func(k proof.Term) proof.Term { return tEq(boolTy(), bSign(mkRep(false, nSucc(k))), mkBool(false)) },
				tRefl(boolTy(), mkBool(false)),
				func(k, ih proof.Term) proof.Term { return ih }, n)
		}))
	// RB.bits_to_nat_rep_f : ∀ n, bitsToNat (rep_b F n) = 0
	bitsToNatRepF := e.def("RB.bits_to_nat_rep_f",
		tPi("n", natTy(), func(n proof.Term) proof.Term {
			return tEq(natTy(), bToNat(mkRep(false, n)), L.nat0)
		}),
		tLam("n", natTy(), func(n proof.Term) proof.Term {
			return natInd(
				func(k proof.Term) proof.Term { return tEq(natTy(), bToNat(mkRep(false, k)), L.nat0) },
				tRefl(natTy(), L.nat0),
				func(k, ih proof.Term) proof.Term {
					return tCong(natTy(), natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tApps(tC("Nat.add"), x, x) }),
						bToNat(mkRep(false, k)), L.nat0, ih)
				}, n)
		}))
	// RB.nat_to_bits_0 : ∀ n, natToBits n 0 = rep_b F n
	natToBits0 := e.def("RB.nat_to_bits_0",
		tPi("n", natTy(), func(n proof.Term) proof.Term {
			return tEq(blTy, nToBits(n, L.nat0), mkRep(false, n))
		}),
		tLam("n", natTy(), func(n proof.Term) proof.Term {
			return natInd(
				func(k proof.Term) proof.Term { return tEq(blTy, nToBits(k, L.nat0), mkRep(false, k)) },
				tRefl(blTy, mkNil(boolTy())),
				func(k, ih proof.Term) proof.Term {
					return tCong(blTy, blTy, tLam("t", blTy, func(t proof.Term) proof.Term { return mkCons(boolTy(), mkBool(false), t) }),
						nToBits(k, L.nat0), mkRep(false, k), ih)
				}, n)
		}))

	// 3-bit prefix helper: mk3(b0, b1, b2, tail)
	mk3 := func(b0, b1, b2 bool, tail proof.Term) proof.Term {
		return mkCons(boolTy(), mkBool(b0), mkCons(boolTy(), mkBool(b1), mkCons(boolTy(), mkBool(b2), tail)))
	}
	pat := [5][3]bool{
		{false, false, false},
		{true, false, false},
		{false, true, false},
		{true, true, false},
		{false, false, true},
	}
	bvDefs := [5]proof.Term{L.bv0, L.bv1, L.bv2, L.bv3, L.bv4}
	bvBitsEq := [5]proof.Term{}
	bvSignEq := [5]proof.Term{}
	bvToNatEq := [5]proof.Term{}
	natToBVEq := [5]proof.Term{}
	sign61 := tApp(bitsSignRepF, nat(60))
	for k := 0; k < 5; k++ {
		p := pat[k]
		rep := mk3(p[0], p[1], p[2], mkRep(false, nat61))
		bvBitsEq[k] = e.def(fmt.Sprintf("RB.bv_bits_%d", k),
			tEq(blTy, bvBits(bvDefs[k]), rep),
			tRefl(blTy, rep))
		// bitsSign (mk3 p rep61) = bitsSign rep61 = false
		bvSignEq[k] = e.def(fmt.Sprintf("RB.bv_sign_%d", k),
			tEq(boolTy(), bSign(bvBits(bvDefs[k])), mkBool(false)),
			tEqTrans(boolTy(), bSign(bvBits(bvDefs[k])), bSign(rep), mkBool(false),
				tCong(blTy, boolTy(), tC("CoreGo.bitsSign"), bvBits(bvDefs[k]), rep, bvBitsEq[k]),
				sign61))
		// bvToNat bv_k = k
		fold3 := func(z proof.Term) proof.Term {
			x := z
			for j := 2; j >= 0; j-- {
				dbl := tApps(tC("Nat.add"), x, x)
				if p[j] {
					x = nSucc(dbl)
				} else {
					x = dbl
				}
			}
			return x
		}
		bvToNatEq[k] = e.def(fmt.Sprintf("RB.bv_to_nat_%d", k),
			tEq(natTy(), tApp(tC("CoreGo.bvToNat"), bvDefs[k]), nat(k)),
			tEqTrans(natTy(), bToNat(bvBits(bvDefs[k])), bToNat(rep), nat(k),
				tCong(blTy, natTy(), tC("CoreGo.bitsToNat"), bvBits(bvDefs[k]), rep, bvBitsEq[k]),
				tCong(natTy(), natTy(), tLam("z", natTy(), fold3), bToNat(mkRep(false, nat61)), L.nat0, tApp(bitsToNatRepF, nat61))))
		// natToBV w64 k = bv_k
		// natToBits 64 k reduces 3 steps to mk3(p[0],p[1],p[2], natToBits 61 0)
		nb64 := nToBits(nat(64), nat(k))
		hNB := tEqTrans(blTy, nb64, rep, bvBits(bvDefs[k]),
			tCong(blTy, blTy, tLam("t", blTy, func(t proof.Term) proof.Term { return mk3(p[0], p[1], p[2], t) }),
				nToBits(nat61, L.nat0), mkRep(false, nat61), tApp(natToBits0, nat61)),
			tEqSymm(blTy, bvBits(bvDefs[k]), rep, bvBitsEq[k]))
		natToBVEq[k] = e.def(fmt.Sprintf("RB.nat_to_bv_%d", k),
			tEq(bvTy(), tApps(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64"), nat(k)), bvDefs[k]),
			tCong(blTy, bvTy(), tApp(tC("CoreGo.BitVec.mk"), tC("CoreGo.BitWidth.w64")), nb64, bvBits(bvDefs[k]), hNB))
	}

	// RB.bits_neg_1 : bitsNeg (bits bv1) = cons T (cons T (cons T (rep_b T 61)))
	neg1Rep := mk3(true, true, true, mkRep(true, nat61))
	bitsNeg1 := e.def("RB.bits_neg_1",
		tEq(blTy, tApp(tC("CoreGo.bitsNeg"), bvBits(L.bv1)), neg1Rep),
		func() proof.Term {
			b1Rep := mk3(true, false, false, mkRep(false, nat61))
			notB1Rep := mk3(false, true, true, mkRep(true, nat61))
			hNot := tEqTrans(blTy, bNot(bvBits(L.bv1)), bNot(b1Rep), notB1Rep,
				tCong(blTy, blTy, tC("CoreGo.bitsNot"), bvBits(L.bv1), b1Rep, bvBitsEq[1]),
				tCong(blTy, blTy, tLam("t", blTy, func(t proof.Term) proof.Term { return mk3(false, true, true, t) }),
					bNot(mkRep(false, nat61)), mkRep(true, nat61), tApps(bitsNotRep, mkBool(false), nat61)))
			return tEqTrans(blTy,
				bAddC(bNot(bvBits(L.bv1)), mkBool(true), mkNil(boolTy())),
				bAddC(notB1Rep, mkBool(true), mkNil(boolTy())),
				neg1Rep,
				tCong(blTy, blTy, tLam("x", blTy, func(x proof.Term) proof.Term { return bAddC(x, mkBool(true), mkNil(boolTy())) }),
					bNot(bvBits(L.bv1)), notB1Rep, hNot),
				tCong(blTy, blTy, tLam("t", blTy, func(t proof.Term) proof.Term { return mk3(true, true, true, t) }),
					bAddC(mkRep(true, nat61), mkBool(false), mkNil(boolTy())), mkRep(true, nat61), tApp(bitsAddTFNil, nat61)))
		}())

	// RB.bv_sub1_1..4 : bvSub bv_k bv1 = bv_{k-1}
	bvSub1 := [5]proof.Term{}
	for k := 1; k <= 4; k++ {
		pk := pat[k]
		pm := pat[k-1]
		lhsRep := mk3(pk[0], pk[1], pk[2], mkRep(false, nat61))
		rhsRep := mk3(pm[0], pm[1], pm[2], mkRep(false, nat61))
		bvSub1[k] = e.def(fmt.Sprintf("RB.bv_sub1_%d", k),
			tEq(bvTy(), tApps(tC("CoreGo.bvSub"), bvDefs[k], L.bv1), bvDefs[k-1]),
			func() proof.Term {
				hL := tCong(blTy, blTy, tLam("x", blTy, func(x proof.Term) proof.Term {
					return bAddC(x, mkBool(false), tApp(tC("CoreGo.bitsNeg"), bvBits(L.bv1)))
				}), bvBits(bvDefs[k]), lhsRep, bvBitsEq[k])
				hR := tCong(blTy, blTy, tLam("y", blTy, func(y proof.Term) proof.Term {
					return bAddC(lhsRep, mkBool(false), y)
				}), tApp(tC("CoreGo.bitsNeg"), bvBits(L.bv1)), neg1Rep, bitsNeg1)
				hTail := tCong(blTy, blTy, tLam("t", blTy, func(t proof.Term) proof.Term {
					return mk3(pm[0], pm[1], pm[2], t)
				}), bAddC(mkRep(false, nat61), mkBool(true), mkRep(true, nat61)), mkRep(false, nat61), tApp(bitsAddFTT, nat61))
				hBits := tEqTrans(blTy,
					tApp(tC("CoreGo.BitVec.bits"), tApps(tC("CoreGo.bvSub"), bvDefs[k], L.bv1)),
					rhsRep, bvBits(bvDefs[k-1]),
					tEqTrans(blTy,
						bAddC(bvBits(bvDefs[k]), mkBool(false), tApp(tC("CoreGo.bitsNeg"), bvBits(L.bv1))),
						bAddC(lhsRep, mkBool(false), neg1Rep), rhsRep,
						tEqTrans(blTy,
							bAddC(bvBits(bvDefs[k]), mkBool(false), tApp(tC("CoreGo.bitsNeg"), bvBits(L.bv1))),
							bAddC(lhsRep, mkBool(false), tApp(tC("CoreGo.bitsNeg"), bvBits(L.bv1))),
							bAddC(lhsRep, mkBool(false), neg1Rep), hL, hR),
						hTail),
					tEqSymm(blTy, bvBits(bvDefs[k-1]), rhsRep, bvBitsEq[k-1]))
				return tCong(blTy, bvTy(), tApp(tC("CoreGo.BitVec.mk"), tC("CoreGo.BitWidth.w64")),
					tApp(tC("CoreGo.BitVec.bits"), tApps(tC("CoreGo.bvSub"), bvDefs[k], L.bv1)), bvBits(bvDefs[k-1]), hBits)
			}())
	}

	// RB.bv_add1_0..3 : bvAdd bv_k bv1 = bv_{k+1}
	bvAdd1 := [4]proof.Term{}
	for k := 0; k <= 3; k++ {
		pk := pat[k]
		pp := pat[k+1]
		lhsRep := mk3(pk[0], pk[1], pk[2], mkRep(false, nat61))
		b1Rep := mk3(true, false, false, mkRep(false, nat61))
		rhsRep := mk3(pp[0], pp[1], pp[2], mkRep(false, nat61))
		bvAdd1[k] = e.def(fmt.Sprintf("RB.bv_add1_%d", k),
			tEq(bvTy(), tApps(tC("CoreGo.bvAdd"), bvDefs[k], L.bv1), bvDefs[k+1]),
			func() proof.Term {
				hL := tCong(blTy, blTy, tLam("x", blTy, func(x proof.Term) proof.Term { return bAddC(x, mkBool(false), bvBits(L.bv1)) }),
					bvBits(bvDefs[k]), lhsRep, bvBitsEq[k])
				hR := tCong(blTy, blTy, tLam("y", blTy, func(y proof.Term) proof.Term { return bAddC(lhsRep, mkBool(false), y) }),
					bvBits(L.bv1), b1Rep, bvBitsEq[1])
				hTail := tCong(blTy, blTy, tLam("t", blTy, func(t proof.Term) proof.Term { return mk3(pp[0], pp[1], pp[2], t) }),
					bAddC(mkRep(false, nat61), mkBool(false), mkRep(false, nat61)), mkRep(false, nat61), tApp(bitsAddFFF, nat61))
				hBits := tEqTrans(blTy,
					bAddC(bvBits(bvDefs[k]), mkBool(false), bvBits(L.bv1)),
					rhsRep, bvBits(bvDefs[k+1]),
					tEqTrans(blTy,
						bAddC(bvBits(bvDefs[k]), mkBool(false), bvBits(L.bv1)),
						bAddC(lhsRep, mkBool(false), b1Rep), rhsRep,
						tEqTrans(blTy,
							bAddC(bvBits(bvDefs[k]), mkBool(false), bvBits(L.bv1)),
							bAddC(lhsRep, mkBool(false), bvBits(L.bv1)),
							bAddC(lhsRep, mkBool(false), b1Rep), hL, hR),
						hTail),
					tEqSymm(blTy, bvBits(bvDefs[k+1]), rhsRep, bvBitsEq[k+1]))
				return tCong(blTy, bvTy(), tApp(tC("CoreGo.BitVec.mk"), tC("CoreGo.BitWidth.w64")),
					bAddC(bvBits(bvDefs[k]), mkBool(false), bvBits(L.bv1)), bvBits(bvDefs[k+1]), hBits)
			}())
	}

	// Prove bvLe true bv_a bv_b = true for 0 <= a <= b <= 4
	mkBVLeTrue := func(a, b int) proof.Term {
		pa, pb := pat[a], pat[b]
		ra := mk3(pa[0], pa[1], pa[2], mkRep(false, nat61))
		rb := mk3(pb[0], pb[1], pb[2], mkRep(false, nat61))
		bvLeExpr := tApps(tC("CoreGo.bvLe"), mkBool(true), bvDefs[a], bvDefs[b])
		if a == b {
			hEqBits := tEqTrans(boolTy(), bEqb(bvBits(bvDefs[a]), bvBits(bvDefs[a])), bEqb(ra, ra), mkBool(true),
				tEqTrans(boolTy(), bEqb(bvBits(bvDefs[a]), bvBits(bvDefs[a])), bEqb(ra, bvBits(bvDefs[a])), bEqb(ra, ra),
					tCong(blTy, boolTy(), tLam("x", blTy, func(x proof.Term) proof.Term { return bEqb(x, bvBits(bvDefs[a])) }), bvBits(bvDefs[a]), ra, bvBitsEq[a]),
					tCong(blTy, boolTy(), tLam("y", blTy, func(y proof.Term) proof.Term { return bEqb(ra, y) }), bvBits(bvDefs[a]), ra, bvBitsEq[a])),
				tApp(bitsEqbRepF, nat61))
			// boolOr (bvLt true a a) (bvEqb a a) = boolOr (bvLt true a a) true = true
			hEqb := tCong(boolTy(), boolTy(), tLam("z", boolTy(), func(z proof.Term) proof.Term {
				return L.boolOr(tApps(tC("CoreGo.bvLt"), mkBool(true), bvDefs[a], bvDefs[a]), z)
			}), bEqb(bvBits(bvDefs[a]), bvBits(bvDefs[a])), mkBool(true), hEqBits)
			// Wait: use boolOrTrueR via boolCasesEqDep
			return tEqTrans(boolTy(), bvLeExpr,
				L.boolOr(tApps(tC("CoreGo.bvLt"), mkBool(true), bvDefs[a], bvDefs[a]), mkBool(true)), mkBool(true),
				hEqb,
				boolCasesEqDep(tApps(tC("CoreGo.bvLt"), mkBool(true), bvDefs[a], bvDefs[a]),
					func(c proof.Term) proof.Term { return tEq(boolTy(), L.boolOr(c, mkBool(true)), mkBool(true)) },
					func(proof.Term) proof.Term { return tRefl(boolTy(), mkBool(true)) },
					func(proof.Term) proof.Term { return tRefl(boolTy(), mkBool(true)) }))
		}
		// a < b: bitsSign a = false, bitsSign b = false, so bvLt true a b = bitsUltAux a b false = true!
		hS := tEqTrans(boolTy(),
			tApps(tC("CoreGo.bvLt"), mkBool(true), bvDefs[a], bvDefs[b]),
			bUltA(ra, rb, mkBool(false)), mkBool(true),
			func() proof.Term {
				// Rewrite bitsSign a and bitsSign b to false
				tSlt := func(sa, sb proof.Term) proof.Term {
					return tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return boolTy() }),
						sa, bUltA(bvBits(bvDefs[a]), bvBits(bvDefs[b]), mkBool(false)), tApps(tC("Bool.eqb"), sa, sb))
				}
				h1 := tCong(boolTy(), boolTy(), tLam("sa", boolTy(), func(sa proof.Term) proof.Term { return tSlt(sa, bSign(bvBits(bvDefs[b]))) }),
					bSign(bvBits(bvDefs[a])), mkBool(false), bvSignEq[a])
				h2 := tCong(boolTy(), boolTy(), tLam("sb", boolTy(), func(sb proof.Term) proof.Term { return tSlt(mkBool(false), sb) }),
					bSign(bvBits(bvDefs[b])), mkBool(false), bvSignEq[b])
				h3 := tCong(blTy, boolTy(), tLam("x", blTy, func(x proof.Term) proof.Term { return bUltA(x, bvBits(bvDefs[b]), mkBool(false)) }),
					bvBits(bvDefs[a]), ra, bvBitsEq[a])
				h4 := tCong(blTy, boolTy(), tLam("y", blTy, func(y proof.Term) proof.Term { return bUltA(ra, y, mkBool(false)) }),
					bvBits(bvDefs[b]), rb, bvBitsEq[b])
				return tEqTrans(boolTy(),
					tApps(tC("CoreGo.bvLt"), mkBool(true), bvDefs[a], bvDefs[b]),
					bUltA(bvBits(bvDefs[a]), bvBits(bvDefs[b]), mkBool(false)),
					bUltA(ra, rb, mkBool(false)),
					tEqTrans(boolTy(), tSlt(bSign(bvBits(bvDefs[a])), bSign(bvBits(bvDefs[b]))), tSlt(mkBool(false), bSign(bvBits(bvDefs[b]))), tSlt(mkBool(false), mkBool(false)), h1, h2),
					tEqTrans(boolTy(), bUltA(bvBits(bvDefs[a]), bvBits(bvDefs[b]), mkBool(false)), bUltA(ra, bvBits(bvDefs[b]), mkBool(false)), bUltA(ra, rb, mkBool(false)), h3, h4))
			}(),
			tApps(bitsUltRepF, nat61, mkBool(true)))
		return tCong(boolTy(), boolTy(), tLam("z", boolTy(), func(z proof.Term) proof.Term {
			return L.boolOr(z, tApps(tC("CoreGo.bvEqb"), bvDefs[a], bvDefs[b]))
		}), tApps(tC("CoreGo.bvLt"), mkBool(true), bvDefs[a], bvDefs[b]), mkBool(true), hS)
	}
	bvLe0 := [5]proof.Term{}
	bvLe4 := [5]proof.Term{}
	for k := 0; k < 5; k++ {
		bvLe0[k] = e.def(fmt.Sprintf("RB.bv_le0_%d", k),
			tEq(boolTy(), tApps(tC("CoreGo.bvLe"), mkBool(true), L.bv0, bvDefs[k]), mkBool(true)),
			mkBVLeTrue(0, k))
		bvLe4[k] = e.def(fmt.Sprintf("RB.bv_le4_%d", k),
			tEq(boolTy(), tApps(tC("CoreGo.bvLe"), mkBool(true), bvDefs[k], L.bv4), mkBool(true)),
			mkBVLeTrue(k, 4))
	}

	// RB.bv_rem4_0..3 : bvRem true (bvAdd bv_i bv1) bv4 = bv_{(i+1)%4}
	bvRem4 := [4]proof.Term{}
	for i := 0; i < 4; i++ {
		j := i + 1
		m := j % 4
		lhs := tApps(tC("CoreGo.bvRem"), mkBool(true), tApps(tC("CoreGo.bvAdd"), bvDefs[i], L.bv1), L.bv4)
		bvRem4[i] = e.def(fmt.Sprintf("RB.bv_rem4_%d", i),
			tEq(bvTy(), lhs, bvDefs[m]),
			func() proof.Term {
				h1 := tCong(bvTy(), bvTy(), tLam("a", bvTy(), func(a proof.Term) proof.Term {
					return tApps(tC("CoreGo.bvRem"), mkBool(true), a, L.bv4)
				}), tApps(tC("CoreGo.bvAdd"), bvDefs[i], L.bv1), bvDefs[j], bvAdd1[i])
				h2a := tCong(boolTy(), bvTy(), tLam("sa", boolTy(), func(sa proof.Term) proof.Term {
					innerB := tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return bvTy() }), L.bv4, tApp(tC("CoreGo.bvNeg"), L.bv4), bSign(bvBits(L.bv4)))
					return tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return bvTy() }),
						tApps(tC("CoreGo.bvMod"), bvDefs[j], innerB),
						tApp(tC("CoreGo.bvNeg"), tApps(tC("CoreGo.bvMod"), tApp(tC("CoreGo.bvNeg"), bvDefs[j]), innerB)),
						sa)
				}), bSign(bvBits(bvDefs[j])), mkBool(false), bvSignEq[j])
				h2b := tCong(boolTy(), bvTy(), tLam("sb", boolTy(), func(sb proof.Term) proof.Term {
					return tApps(tC("CoreGo.bvMod"), bvDefs[j], tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return bvTy() }),
						L.bv4, tApp(tC("CoreGo.bvNeg"), L.bv4), sb))
				}), bSign(bvBits(L.bv4)), mkBool(false), bvSignEq[4])
				// bvMod bv_j bv4 = natToBV w64 (natMod (bvToNat bv_j) (bvToNat bv4)) = natToBV w64 m = bv_m
				h3a := tCong(natTy(), bvTy(), tLam("nj", natTy(), func(nj proof.Term) proof.Term {
					return tApps(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64"), tApps(tC("CoreGo.natMod"), nj, tApp(tC("CoreGo.bvToNat"), L.bv4)))
				}), tApp(tC("CoreGo.bvToNat"), bvDefs[j]), nat(j), bvToNatEq[j])
				h3b := tCong(natTy(), bvTy(), tLam("n4", natTy(), func(n4 proof.Term) proof.Term {
					return tApps(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64"), tApps(tC("CoreGo.natMod"), nat(j), n4))
				}), tApp(tC("CoreGo.bvToNat"), L.bv4), nat(4), bvToNatEq[4])
				h3 := tEqTrans(bvTy(), tApps(tC("CoreGo.bvMod"), bvDefs[j], L.bv4), tApps(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64"), nat(m)), bvDefs[m],
					tEqTrans(bvTy(), tApps(tC("CoreGo.bvMod"), bvDefs[j], L.bv4),
						tApps(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64"), tApps(tC("CoreGo.natMod"), nat(j), tApp(tC("CoreGo.bvToNat"), L.bv4))),
						tApps(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64"), tApps(tC("CoreGo.natMod"), nat(j), nat(4))), h3a, h3b),
					natToBVEq[m])
				return tEqTrans(bvTy(), lhs, tApps(tC("CoreGo.bvRem"), mkBool(true), bvDefs[j], L.bv4), bvDefs[m], h1,
					tEqTrans(bvTy(), tApps(tC("CoreGo.bvRem"), mkBool(true), bvDefs[j], L.bv4), tApps(tC("CoreGo.bvMod"), bvDefs[j], L.bv4), bvDefs[m],
						tEqTrans(bvTy(), tApps(tC("CoreGo.bvRem"), mkBool(true), bvDefs[j], L.bv4),
							tApps(tC("CoreGo.bvMod"), bvDefs[j], tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return bvTy() }), L.bv4, tApp(tC("CoreGo.bvNeg"), L.bv4), bSign(bvBits(L.bv4)))),
							tApps(tC("CoreGo.bvMod"), bvDefs[j], L.bv4), h2a, h2b),
						h3))
			}())
	}

	L.bvCntSub1 = e.def("RB.bv_cnt_sub1",
		tPi("c", bvTy(), func(c proof.Term) proof.Term {
			return tArr(tApp(L.isCntPos, c), tApp(L.isCnt, tApps(tC("CoreGo.bvSub"), c, L.bv1)))
		}),
		tLam("c", bvTy(), func(c proof.Term) proof.Term {
			return tLam("hc", tApp(L.isCntPos, c), func(hc proof.Term) proof.Term {
				return splitOrEq(c, bvs14, tApp(L.isCnt, tApps(tC("CoreGo.bvSub"), c, L.bv1)), hc, func(i int, val, heq proof.Term) proof.Term {
					subVal := tApps(tC("CoreGo.bvSub"), val, L.bv1)
					h := introOrBV(subVal, bvs04, i, bvSub1[i+1])
					return tEqSubst(bvTy(), val, c, func(x proof.Term) proof.Term { return tApp(L.isCnt, tApps(tC("CoreGo.bvSub"), x, L.bv1)) }, h, tEqSymm(bvTy(), c, val, heq))
				})
			})
		}))
	L.bvCntAdd1 = e.def("RB.bv_cnt_add1",
		tPi("c", bvTy(), func(c proof.Term) proof.Term {
			return tArr(tApp(L.isCntNot4, c), tApp(L.isCnt, tApps(tC("CoreGo.bvAdd"), c, L.bv1)))
		}),
		tLam("c", bvTy(), func(c proof.Term) proof.Term {
			return tLam("hc", tApp(L.isCntNot4, c), func(hc proof.Term) proof.Term {
				return splitOrEq(c, bvs03, tApp(L.isCnt, tApps(tC("CoreGo.bvAdd"), c, L.bv1)), hc, func(i int, val, heq proof.Term) proof.Term {
					addVal := tApps(tC("CoreGo.bvAdd"), val, L.bv1)
					h := introOrBV(addVal, bvs04, i+1, bvAdd1[i])
					return tEqSubst(bvTy(), val, c, func(x proof.Term) proof.Term { return tApp(L.isCnt, tApps(tC("CoreGo.bvAdd"), x, L.bv1)) }, h, tEqSymm(bvTy(), c, val, heq))
				})
			})
		}))
	L.bvCntLe04 = e.def("RB.bv_cnt_le_04",
		tPi("c", bvTy(), func(c proof.Term) proof.Term {
			return tArr(tApp(L.isCnt, c),
				tAnd(tEq(boolTy(), tApps(tC("CoreGo.bvLe"), mkBool(true), L.bv0, c), mkBool(true)),
					tEq(boolTy(), tApps(tC("CoreGo.bvLe"), mkBool(true), c, L.bv4), mkBool(true))))
		}),
		tLam("c", bvTy(), func(c proof.Term) proof.Term {
			goal := tAnd(tEq(boolTy(), tApps(tC("CoreGo.bvLe"), mkBool(true), L.bv0, c), mkBool(true)),
				tEq(boolTy(), tApps(tC("CoreGo.bvLe"), mkBool(true), c, L.bv4), mkBool(true)))
			return tLam("hc", tApp(L.isCnt, c), func(hc proof.Term) proof.Term {
				return splitOrEq(c, bvs04, goal, hc, func(k int, val, heq proof.Term) proof.Term {
					h := tAndI(tEq(boolTy(), tApps(tC("CoreGo.bvLe"), mkBool(true), L.bv0, val), mkBool(true)),
						tEq(boolTy(), tApps(tC("CoreGo.bvLe"), mkBool(true), val, L.bv4), mkBool(true)),
						bvLe0[k], bvLe4[k])
					return tEqSubst(bvTy(), val, c, func(x proof.Term) proof.Term {
						return tAnd(tEq(boolTy(), tApps(tC("CoreGo.bvLe"), mkBool(true), L.bv0, x), mkBool(true)),
							tEq(boolTy(), tApps(tC("CoreGo.bvLe"), mkBool(true), x, L.bv4), mkBool(true)))
					}, h, tEqSymm(bvTy(), c, val, heq))
				})
			})
		}))
	L.bvIdxMod4 = e.def("RB.bv_idx_mod4",
		tPi("i", bvTy(), func(i proof.Term) proof.Term {
			return tArr(tApp(L.isIdx, i), tApp(L.isIdx, tApps(tC("CoreGo.bvRem"), mkBool(true), tApps(tC("CoreGo.bvAdd"), i, L.bv1), L.bv4)))
		}),
		tLam("i", bvTy(), func(i proof.Term) proof.Term {
			return tLam("hi", tApp(L.isIdx, i), func(hi proof.Term) proof.Term {
				return splitOrEq(i, bvs03, tApp(L.isIdx, tApps(tC("CoreGo.bvRem"), mkBool(true), tApps(tC("CoreGo.bvAdd"), i, L.bv1), L.bv4)), hi, func(idx int, val, heq proof.Term) proof.Term {
					nextIdx := (idx + 1) % 4
					remVal := tApps(tC("CoreGo.bvRem"), mkBool(true), tApps(tC("CoreGo.bvAdd"), val, L.bv1), L.bv4)
					h := introOrBV(remVal, bvs03, nextIdx, bvRem4[idx])
					return tEqSubst(bvTy(), val, i, func(x proof.Term) proof.Term { return tApp(L.isIdx, tApps(tC("CoreGo.bvRem"), mkBool(true), tApps(tC("CoreGo.bvAdd"), x, L.bv1), L.bv4)) }, h, tEqSymm(bvTy(), i, val, heq))
				})
			})
		}))
	L.bvIdxNat = e.def("RB.bv_idx_to_nat",
		tPi("i", bvTy(), func(i proof.Term) proof.Term {
			return tArr(tApp(L.isIdx, i), orChain(
				tAnd(tEq(bvTy(), i, L.bv0), tEq(natTy(), tApp(tC("CoreGo.bvToNat"), i), L.nat0)),
				tAnd(tEq(bvTy(), i, L.bv1), tEq(natTy(), tApp(tC("CoreGo.bvToNat"), i), L.nat1)),
				tAnd(tEq(bvTy(), i, L.bv2), tEq(natTy(), tApp(tC("CoreGo.bvToNat"), i), L.nat2)),
				tAnd(tEq(bvTy(), i, L.bv3), tEq(natTy(), tApp(tC("CoreGo.bvToNat"), i), L.nat3))))
		}),
		tLam("i", bvTy(), func(i proof.Term) proof.Term {
			mkP := func(x proof.Term, k int) proof.Term {
				return tAnd(tEq(bvTy(), x, bvs03[k]), tEq(natTy(), tApp(tC("CoreGo.bvToNat"), x), nat(k)))
			}
			goal := orChain(mkP(i, 0), mkP(i, 1), mkP(i, 2), mkP(i, 3))
			return tLam("hi", tApp(L.isIdx, i), func(hi proof.Term) proof.Term {
				return splitOrEq(i, bvs03, goal, hi, func(k int, val, heq proof.Term) proof.Term {
					hPair := tAndI(tEq(bvTy(), val, val), tEq(natTy(), tApp(tC("CoreGo.bvToNat"), val), nat(k)), tRefl(bvTy(), val), bvToNatEq[k])
					var hDisj proof.Term
					switch k {
					case 0:
						hDisj = tOrInl(mkP(val, 0), orChain(mkP(val, 1), mkP(val, 2), mkP(val, 3)), hPair)
					case 1:
						hDisj = tOrInr(mkP(val, 0), orChain(mkP(val, 1), mkP(val, 2), mkP(val, 3)), tOrInl(mkP(val, 1), orChain(mkP(val, 2), mkP(val, 3)), hPair))
					case 2:
						hDisj = tOrInr(mkP(val, 0), orChain(mkP(val, 1), mkP(val, 2), mkP(val, 3)), tOrInr(mkP(val, 1), orChain(mkP(val, 2), mkP(val, 3)), tOrInl(mkP(val, 2), mkP(val, 3), hPair)))
					case 3:
						hDisj = tOrInr(mkP(val, 0), orChain(mkP(val, 1), mkP(val, 2), mkP(val, 3)), tOrInr(mkP(val, 1), orChain(mkP(val, 2), mkP(val, 3)), tOrInr(mkP(val, 2), mkP(val, 3), hPair)))
					}
					return tEqSubst(bvTy(), val, i, func(x proof.Term) proof.Term { return orChain(mkP(x, 0), mkP(x, 1), mkP(x, 2), mkP(x, 3)) }, hDisj, tEqSymm(bvTy(), i, val, heq))
				})
			})
		}))
	L.bv4ToNat = e.def("RB.bv4_to_nat", tEq(natTy(), tApp(tC("CoreGo.bvToNat"), L.bv4), L.nat4), bvToNatEq[4])
	L.nat4ToBV = e.def("RB.nat4_to_bv", tEq(bvTy(), tApps(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64"), L.nat4), L.bv4), natToBVEq[4])
	L.bv4SignF = e.def("RB.bv4_sign_f", tEq(boolTy(), bSign(bvBits(L.bv4)), mkBool(false)), bvSignEq[4])
	L.bv4NonNeg = e.def("RB.bv4_nonneg", tEq(boolTy(), L.boolOr(L.boolNot(mkBool(true)), L.boolNot(bSign(bvBits(L.bv4)))), mkBool(true)),
		tCong(boolTy(), boolTy(), tLam("s", boolTy(), func(s proof.Term) proof.Term { return L.boolNot(s) }), bSign(bvBits(L.bv4)), mkBool(false), bvSignEq[4]))

	return L
}
