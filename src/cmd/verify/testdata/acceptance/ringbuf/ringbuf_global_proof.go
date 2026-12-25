//go:build verify

package ringbuf

import "github.com/mtaufen/go-verify/proof"

// rbGlobalLib holds RB.GlobalOK, its single-step transition lemmas, and
// the RB.UniqueTid / RB.OwnerLive / RB.AllThOK thread-list combinators.
type rbGlobalLib struct {
	muEntry proof.Term // (owner : Option Nat) -> (muVC : VClock) -> MutexMap
	chEntry proof.Term // (buf : List (Prod Val VClock)) -> ChanMap
	gOK     proof.Term // RB.GlobalOK tS muVC owner g

	// Thread-list helpers
	tidInToFn  proof.Term
	uniqueTid  proof.Term // List ThreadState -> Prop
	ownerLive  proof.Term // Option Nat -> List ThreadState -> Prop
	allThOK    proof.Term // (P : ThreadState -> Prop) -> List ThreadState -> Prop
	splitThOK  proof.Term // AllThOK P (b ++ t :: a) -> AllThOK P b ∧ P t ∧ AllThOK P a
	joinThOK   proof.Term // AllThOK P b -> P t -> AllThOK P a -> AllThOK P (b ++ t :: a)
	joinThDrop proof.Term // AllThOK P b -> AllThOK P a -> AllThOK P (b ++ a)
	mapThOK    proof.Term // (∀ x, P x → Q x) -> AllThOK P xs -> AllThOK Q xs
	uniqNotIn  proof.Term // UniqueTid (b ++ t :: a) -> tidIn t.tid b = false ∧ tidIn t.tid a = false
	uniqRepl   proof.Term // UniqueTid (b ++ t :: a) -> t'.tid = t.tid -> UniqueTid (b ++ t' :: a)
	uniqDrop   proof.Term // UniqueTid (b ++ t :: a) -> UniqueTid (b ++ a)
	uniqSpawn  proof.Term // UniqueTid (b ++ t :: a) -> tidIn newTid (b ++ t :: a) = false -> t'.tid = t.tid -> c.tid = newTid -> UniqueTid (b ++ t' :: c :: a)
	uniqNeB    proof.Term // UniqueTid (b ++ t :: a) -> ∀ u, tidIn u (b ++ t :: a) ... (actually: AllThOK (fun u => u.tid ≠ t.tid) b ∧ AllThOK (fun u => u.tid ≠ t.tid) a)
	liveNotEq  proof.Term // tidIn newTid xs = false -> ownerLive (some o) xs -> o ≠ newTid
	liveRepl   proof.Term // ownerLive om (b ++ t :: a) -> t'.tid = t.tid -> ownerLive om (b ++ t' :: a)
	liveDrop   proof.Term // ownerLive (some o) (b ++ t :: a) -> t.tid ≠ o -> ownerLive (some o) (b ++ a)
	liveInsert proof.Term // ownerLive om (b ++ t :: a) -> t'.tid = t.tid -> ownerLive om (b ++ t' :: c :: a)

	// Pre-spawn access invariant for MainPre
	preAccOK   proof.Term // PreAccOK vc a
	allPreAcc  proof.Term // AllPreAccOK vc ps
	preAccTick proof.Term // AllPreAccOK vc ps -> AllPreAccOK (vcTick vc 0) ps
	preToPost  proof.Term // AllPreAccOK vc ps -> AllAccOK (vcGet vc 0) [] ps

	// GlobalOK transition lemmas
	gokAllAcc  proof.Term // GlobalOK tS muVC owner g -> AllAccOK tS muVC g.pending
	gokMono    proof.Term // GlobalOK tS m1 owner g -> VCLess m1 m2 -> (owner = none -> ...)
	gokReadImm proof.Term // add (tid, addr, read, tm) with addr ∈ {0,1,5}
	gokLock    proof.Term // owner = none -> some tid, muVC' = vcTick (vcJoin vc muVC) tid
	gokUnlock  proof.Term // owner = some tid -> none, muVC' = vcTick muVC tid
	gokChSend  proof.Term // append entry to chan 10 buf
	gokChRecv  proof.Term // pop head from chan 10 buf
	noRaceImm  proof.Term // ∀ ps vc tS muVC tid addr tm res, AllAccOK tS muVC ps → tS ≤ vcGet vc 0 → isImmAddr addr → HasRaceEq ps vc (tid, addr, read, tm) res → res = false
	noRaceData proof.Term // ∀ ps vc tS muVC tid addr k tm res, AllAccOK tS muVC ps → tS ≤ vcGet vc 0 → VCLess muVC vc → isDataAddr addr → HasRaceEq ps vc (tid, addr, k, tm) res → res = false

	// Generic 1-element list-split/injectivity helpers
	tidInApp proof.Term // tidIn t (a ++ b) = tidIn t a || tidIn t b
	tidInNe  proof.Term // tidIn t xs = false -> AllThOK (fun u => u.tid ≠ t) xs
	thGetTid proof.Term // ThreadState -> Nat
	thEqTid  proof.Term
}

func (e *tEnv) buildRingBufGlobalLib(L *rbVCLib, I *rbInvLib, gOK proof.Term) *rbGlobalLib {
	G := &rbGlobalLib{gOK: gOK}
	akTy := tC("CoreGo.AccessKind")
	thGetTid := e.def("RB.th_tid", tArr(thTy(), natTy()),
		tLam("th", thTy(), func(th proof.Term) proof.Term {
			return tApps(tC("CoreGo.ThreadState.rec", tL1), tLam("_", thTy(), func(proof.Term) proof.Term { return natTy() }),
				tLams([]tBnd{{"tid", natTy()}, {"s", stmtTy()}, {"l", locTy()}}, func(w func(string) proof.Term) proof.Term { return w("tid") }), th)
		}))
	G.thGetTid = thGetTid
	G.muEntry = e.def("RB.muEntry", tArrs(optTy(natTy()), vcTy(), muMapTy()),
		tLams([]tBnd{{"owner", optTy(natTy())}, {"muVC", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			st := tApps(tC("Option.rec", tL1), natTy(), tLam("_", optTy(natTy()), func(proof.Term) proof.Term { return muTy() }),
				tApp(tC("CoreGo.MutexState.unlocked"), v("muVC")),
				tLam("o", natTy(), func(o proof.Term) proof.Term { return tApp(tC("CoreGo.MutexState.locked"), o) }),
				v("owner"))
			return mkList(prodTy(natTy(), muTy()), mkPair(natTy(), muTy(), L.nat0, st))
		}))
	G.chEntry = e.def("RB.chEntry", tArr(listTy(chEntryTy()), chMapTy()),
		tLam("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
			cs := tApps(tC("CoreGo.ChanState.mk"), L.nat2, mkBool(false), buf, L.emptyVC)
			return mkList(prodTy(natTy(), chTy()), mkPair(natTy(), chTy(), L.nat10, cs))
		}))
	tidIn := func(t, xs proof.Term) proof.Term { return tApps(tC("CoreGo.tidInThreads"), t, xs) }
	lApp := func(a, b proof.Term) proof.Term { return tApps(tC("List.append"), thTy(), a, b) }
	ths := listTy(thTy())

	G.tidInToFn = e.def("RB.tidIn_eq",
		tPis([]tBnd{{"t", natTy()}, {"xs", ths}, {"r", boolTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(tC("CoreGo.TidInEq"), v("t"), v("xs"), v("r")), tEq(boolTy(), tidIn(v("t"), v("xs")), v("r")))
		}),
		tLams([]tBnd{{"t", natTy()}, {"xs", ths}, {"r", boolTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", tApps(tC("CoreGo.TidInEq"), v("t"), v("xs"), v("r")), func(h proof.Term) proof.Term {
				mot := tLams([]tBnd{{"t", natTy()}, {"xs", ths}, {"r", boolTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLam("_", tApps(tC("CoreGo.TidInEq"), w("t"), w("xs"), w("r")), func(proof.Term) proof.Term { return tEq(boolTy(), tidIn(w("t"), w("xs")), w("r")) })
				})
				br := tLams([]tBnd{{"t", natTy()}, {"xs", ths}}, func(w func(string) proof.Term) proof.Term {
					return tRefl(boolTy(), tidIn(w("t"), w("xs")))
				})
				return tApps(tC("CoreGo.TidInEq.rec", tL0), mot, br, v("t"), v("xs"), v("r"), h)
			})
		}))

	// Bool.or / Bool.and helpers
	boolOrCases := e.def("RB.bool_or_false_inv",
		tPis([]tBnd{{"a", boolTy()}, {"b", boolTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(boolTy(), L.boolOr(v("a"), v("b")), mkBool(false)),
				tAnd(tEq(boolTy(), v("a"), mkBool(false)), tEq(boolTy(), v("b"), mkBool(false))))
		}),
		tLams([]tBnd{{"a", boolTy()}, {"b", boolTy()}}, func(v func(string) proof.Term) proof.Term {
			return tApps(tC("Bool.rec", tL0),
				tLam("x", boolTy(), func(x proof.Term) proof.Term {
					return tArr(tEq(boolTy(), L.boolOr(x, v("b")), mkBool(false)), tAnd(tEq(boolTy(), x, mkBool(false)), tEq(boolTy(), v("b"), mkBool(false))))
				}),
				tLam("hb", tEq(boolTy(), v("b"), mkBool(false)), func(hb proof.Term) proof.Term {
					return tAndI(tEq(boolTy(), mkBool(false), mkBool(false)), tEq(boolTy(), v("b"), mkBool(false)), tRefl(boolTy(), mkBool(false)), hb)
				}),
				tLam("ht", tEq(boolTy(), mkBool(true), mkBool(false)), func(ht proof.Term) proof.Term {
					return tFalseRec(tAnd(tEq(boolTy(), mkBool(true), mkBool(false)), tEq(boolTy(), v("b"), mkBool(false))), tApp(L.eqBoolTNeF, ht))
				}), v("a"))
		}))
	G.tidInApp = e.def("RB.tidIn_app",
		tPis([]tBnd{{"t", natTy()}, {"a", ths}, {"b", ths}}, func(v func(string) proof.Term) proof.Term {
			return tEq(boolTy(), tidIn(v("t"), lApp(v("a"), v("b"))), L.boolOr(tidIn(v("t"), v("a")), tidIn(v("t"), v("b"))))
		}),
		tLams([]tBnd{{"t", natTy()}, {"a", ths}, {"b", ths}}, func(v func(string) proof.Term) proof.Term {
			mot := tLam("xs", ths, func(xs proof.Term) proof.Term {
				return tEq(boolTy(), tidIn(v("t"), lApp(xs, v("b"))), L.boolOr(tidIn(v("t"), xs), tidIn(v("t"), v("b"))))
			})
			base := tRefl(boolTy(), tidIn(v("t"), v("b")))
			step := tLam("h", thTy(), func(h proof.Term) proof.Term {
				return tLam("rest", ths, func(rest proof.Term) proof.Term {
					return tLam("ih", tEq(boolTy(), tidIn(v("t"), lApp(rest, v("b"))), L.boolOr(tidIn(v("t"), rest), tidIn(v("t"), v("b")))), func(ih proof.Term) proof.Term {
						eqT := L.natBeq(tApp(thGetTid, h), v("t"))
						return tApps(tC("Bool.rec", tL0),
							tLam("c", boolTy(), func(c proof.Term) proof.Term {
								return tEq(boolTy(), L.boolOr(c, tidIn(v("t"), lApp(rest, v("b")))), L.boolOr(L.boolOr(c, tidIn(v("t"), rest)), tidIn(v("t"), v("b"))))
							}), ih, tRefl(boolTy(), mkBool(true)), eqT)
					})
				})
			})
			return tApps(tC("List.rec", tL0), thTy(), mot, base, step, v("a"))
		}))

	// RB.AllThOK P xs
	G.allThOK = e.def("RB.AllThOK", tArrs(tArr(thTy(), tProp), ths, tProp),
		tLams([]tBnd{{"P", tArr(thTy(), tProp)}, {"xs", ths}}, func(v func(string) proof.Term) proof.Term {
			return tApps(tC("List.rec", tL1), thTy(), tLam("_", ths, func(proof.Term) proof.Term { return tProp }),
				tTrue(),
				tLam("h", thTy(), func(h proof.Term) proof.Term {
					return tLam("_", ths, func(proof.Term) proof.Term {
						return tLam("ih", tProp, func(ih proof.Term) proof.Term { return tAnd(tApp(v("P"), h), ih) })
					})
				}), v("xs"))
		}))
	G.splitThOK = e.def("RB.allThOK_split",
		tPis([]tBnd{{"P", tArr(thTy(), tProp)}, {"b", ths}, {"t", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(G.allThOK, v("P"), lApp(v("b"), mkCons(thTy(), v("t"), v("a")))),
				tAnd(tApps(G.allThOK, v("P"), v("b")), tAnd(tApp(v("P"), v("t")), tApps(G.allThOK, v("P"), v("a")))))
		}),
		tLams([]tBnd{{"P", tArr(thTy(), tProp)}, {"b", ths}, {"t", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			mot := tLam("xs", ths, func(xs proof.Term) proof.Term {
				return tArr(tApps(G.allThOK, v("P"), lApp(xs, mkCons(thTy(), v("t"), v("a")))),
					tAnd(tApps(G.allThOK, v("P"), xs), tAnd(tApp(v("P"), v("t")), tApps(G.allThOK, v("P"), v("a")))))
			})
			base := tLam("h", tAnd(tApp(v("P"), v("t")), tApps(G.allThOK, v("P"), v("a"))), func(h proof.Term) proof.Term {
				return tAndI(tTrue(), tAnd(tApp(v("P"), v("t")), tApps(G.allThOK, v("P"), v("a"))), tTrueIntro(), h)
			})
			step := tLam("hd", thTy(), func(hd proof.Term) proof.Term {
				return tLam("rest", ths, func(rest proof.Term) proof.Term {
					return tLam("ih", tArr(tApps(G.allThOK, v("P"), lApp(rest, mkCons(thTy(), v("t"), v("a")))),
						tAnd(tApps(G.allThOK, v("P"), rest), tAnd(tApp(v("P"), v("t")), tApps(G.allThOK, v("P"), v("a"))))), func(ih proof.Term) proof.Term {
						return tLam("h", tAnd(tApp(v("P"), hd), tApps(G.allThOK, v("P"), lApp(rest, mkCons(thTy(), v("t"), v("a"))))), func(h proof.Term) proof.Term {
							hh := tAndL(tApp(v("P"), hd), tApps(G.allThOK, v("P"), lApp(rest, mkCons(thTy(), v("t"), v("a")))), h)
							hr := tApp(ih, tAndR(tApp(v("P"), hd), tApps(G.allThOK, v("P"), lApp(rest, mkCons(thTy(), v("t"), v("a")))), h))
							hb := tAndL(tApps(G.allThOK, v("P"), rest), tAnd(tApp(v("P"), v("t")), tApps(G.allThOK, v("P"), v("a"))), hr)
							hta := tAndR(tApps(G.allThOK, v("P"), rest), tAnd(tApp(v("P"), v("t")), tApps(G.allThOK, v("P"), v("a"))), hr)
							return tAndI(tAnd(tApp(v("P"), hd), tApps(G.allThOK, v("P"), rest)), tAnd(tApp(v("P"), v("t")), tApps(G.allThOK, v("P"), v("a"))),
								tAndI(tApp(v("P"), hd), tApps(G.allThOK, v("P"), rest), hh, hb), hta)
						})
					})
				})
			})
			return tApps(tC("List.rec", tL0), thTy(), mot, base, step, v("b"))
		}))
	G.joinThOK = e.def("RB.allThOK_join",
		tPis([]tBnd{{"P", tArr(thTy(), tProp)}, {"b", ths}, {"t", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(tApps(G.allThOK, v("P"), v("b")), tApp(v("P"), v("t")), tApps(G.allThOK, v("P"), v("a")),
				tApps(G.allThOK, v("P"), lApp(v("b"), mkCons(thTy(), v("t"), v("a")))))
		}),
		tLams([]tBnd{{"P", tArr(thTy(), tProp)}, {"b", ths}, {"t", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			mot := tLam("xs", ths, func(xs proof.Term) proof.Term {
				return tArrs(tApps(G.allThOK, v("P"), xs), tApp(v("P"), v("t")), tApps(G.allThOK, v("P"), v("a")),
					tApps(G.allThOK, v("P"), lApp(xs, mkCons(thTy(), v("t"), v("a")))))
			})
			base := tLamPrems([]proof.Term{tTrue(), tApp(v("P"), v("t")), tApps(G.allThOK, v("P"), v("a"))}, func(h []proof.Term) proof.Term {
				return tAndI(tApp(v("P"), v("t")), tApps(G.allThOK, v("P"), v("a")), h[1], h[2])
			})
			step := tLam("hd", thTy(), func(hd proof.Term) proof.Term {
				return tLam("rest", ths, func(rest proof.Term) proof.Term {
					return tLam("ih", tArrs(tApps(G.allThOK, v("P"), rest), tApp(v("P"), v("t")), tApps(G.allThOK, v("P"), v("a")), tApps(G.allThOK, v("P"), lApp(rest, mkCons(thTy(), v("t"), v("a"))))), func(ih proof.Term) proof.Term {
						return tLamPrems([]proof.Term{tAnd(tApp(v("P"), hd), tApps(G.allThOK, v("P"), rest)), tApp(v("P"), v("t")), tApps(G.allThOK, v("P"), v("a"))}, func(h []proof.Term) proof.Term {
							return tAndI(tApp(v("P"), hd), tApps(G.allThOK, v("P"), lApp(rest, mkCons(thTy(), v("t"), v("a")))),
								tAndL(tApp(v("P"), hd), tApps(G.allThOK, v("P"), rest), h[0]),
								tApps(ih, tAndR(tApp(v("P"), hd), tApps(G.allThOK, v("P"), rest), h[0]), h[1], h[2]))
						})
					})
				})
			})
			return tApps(tC("List.rec", tL0), thTy(), mot, base, step, v("b"))
		}))
	G.joinThDrop = e.def("RB.allThOK_join_drop",
		tPis([]tBnd{{"P", tArr(thTy(), tProp)}, {"b", ths}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(tApps(G.allThOK, v("P"), v("b")), tApps(G.allThOK, v("P"), v("a")), tApps(G.allThOK, v("P"), lApp(v("b"), v("a"))))
		}),
		tLams([]tBnd{{"P", tArr(thTy(), tProp)}, {"b", ths}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			mot := tLam("xs", ths, func(xs proof.Term) proof.Term {
				return tArrs(tApps(G.allThOK, v("P"), xs), tApps(G.allThOK, v("P"), v("a")), tApps(G.allThOK, v("P"), lApp(xs, v("a"))))
			})
			base := tLamPrems([]proof.Term{tTrue(), tApps(G.allThOK, v("P"), v("a"))}, func(h []proof.Term) proof.Term { return h[1] })
			step := tLam("hd", thTy(), func(hd proof.Term) proof.Term {
				return tLam("rest", ths, func(rest proof.Term) proof.Term {
					return tLam("ih", tArrs(tApps(G.allThOK, v("P"), rest), tApps(G.allThOK, v("P"), v("a")), tApps(G.allThOK, v("P"), lApp(rest, v("a")))), func(ih proof.Term) proof.Term {
						return tLamPrems([]proof.Term{tAnd(tApp(v("P"), hd), tApps(G.allThOK, v("P"), rest)), tApps(G.allThOK, v("P"), v("a"))}, func(h []proof.Term) proof.Term {
							return tAndI(tApp(v("P"), hd), tApps(G.allThOK, v("P"), lApp(rest, v("a"))),
								tAndL(tApp(v("P"), hd), tApps(G.allThOK, v("P"), rest), h[0]),
								tApps(ih, tAndR(tApp(v("P"), hd), tApps(G.allThOK, v("P"), rest), h[0]), h[1]))
						})
					})
				})
			})
			return tApps(tC("List.rec", tL0), thTy(), mot, base, step, v("b"))
		}))
	G.mapThOK = e.def("RB.allThOK_map",
		tPis([]tBnd{{"P", tArr(thTy(), tProp)}, {"Q", tArr(thTy(), tProp)}, {"xs", ths}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(tPi("x", thTy(), func(x proof.Term) proof.Term { return tArr(tApp(v("P"), x), tApp(v("Q"), x)) }),
				tApps(G.allThOK, v("P"), v("xs")), tApps(G.allThOK, v("Q"), v("xs")))
		}),
		tLams([]tBnd{{"P", tArr(thTy(), tProp)}, {"Q", tArr(thTy(), tProp)}, {"xs", ths}}, func(v func(string) proof.Term) proof.Term {
			return tLam("f", tPi("x", thTy(), func(x proof.Term) proof.Term { return tArr(tApp(v("P"), x), tApp(v("Q"), x)) }), func(f proof.Term) proof.Term {
				mot := tLam("ys", ths, func(ys proof.Term) proof.Term { return tArr(tApps(G.allThOK, v("P"), ys), tApps(G.allThOK, v("Q"), ys)) })
				base := tLam("_", tTrue(), func(proof.Term) proof.Term { return tTrueIntro() })
				step := tLam("h", thTy(), func(h proof.Term) proof.Term {
					return tLam("rest", ths, func(rest proof.Term) proof.Term {
						return tLam("ih", tArr(tApps(G.allThOK, v("P"), rest), tApps(G.allThOK, v("Q"), rest)), func(ih proof.Term) proof.Term {
							return tLam("hp", tAnd(tApp(v("P"), h), tApps(G.allThOK, v("P"), rest)), func(hp proof.Term) proof.Term {
								return tAndI(tApp(v("Q"), h), tApps(G.allThOK, v("Q"), rest),
									tApps(f, h, tAndL(tApp(v("P"), h), tApps(G.allThOK, v("P"), rest), hp)),
									tApp(ih, tAndR(tApp(v("P"), h), tApps(G.allThOK, v("P"), rest), hp)))
							})
						})
					})
				})
				return tApps(tC("List.rec", tL0), thTy(), mot, base, step, v("xs"))
			})
		}))

	// RB.UniqueTid xs
	G.uniqueTid = e.def("RB.UniqueTid", tArr(ths, tProp),
		tLam("xs", ths, func(xs proof.Term) proof.Term {
			return tApps(tC("List.rec", tL1), thTy(), tLam("_", ths, func(proof.Term) proof.Term { return tProp }),
				tTrue(),
				tLam("h", thTy(), func(h proof.Term) proof.Term {
					return tLam("rest", ths, func(rest proof.Term) proof.Term {
						return tLam("ih", tProp, func(ih proof.Term) proof.Term { return tAnd(tEq(boolTy(), tidIn(tApp(thGetTid, h), rest), mkBool(false)), ih) })
					})
				}), xs)
		}))
	G.tidInNe = e.def("RB.tidIn_false_all_ne",
		tPis([]tBnd{{"t", natTy()}, {"xs", ths}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(boolTy(), tidIn(v("t"), v("xs")), mkBool(false)),
				tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), v("t"))) }), v("xs")))
		}),
		tLams([]tBnd{{"t", natTy()}, {"xs", ths}}, func(v func(string) proof.Term) proof.Term {
			mot := tLam("ys", ths, func(ys proof.Term) proof.Term {
				return tArr(tEq(boolTy(), tidIn(v("t"), ys), mkBool(false)),
					tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), v("t"))) }), ys))
			})
			base := tLam("_", tEq(boolTy(), mkBool(false), mkBool(false)), func(proof.Term) proof.Term { return tTrueIntro() })
			step := tLam("h", thTy(), func(h proof.Term) proof.Term {
				return tLam("rest", ths, func(rest proof.Term) proof.Term {
					return tLam("ih", tArr(tEq(boolTy(), tidIn(v("t"), rest), mkBool(false)), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), v("t"))) }), rest)), func(ih proof.Term) proof.Term {
						return tLam("hf", tEq(boolTy(), L.boolOr(L.natBeq(tApp(thGetTid, h), v("t")), tidIn(v("t"), rest)), mkBool(false)), func(hf proof.Term) proof.Term {
							sp := tApps(boolOrCases, L.natBeq(tApp(thGetTid, h), v("t")), tidIn(v("t"), rest), hf)
							h1 := tAndL(tEq(boolTy(), L.natBeq(tApp(thGetTid, h), v("t")), mkBool(false)), tEq(boolTy(), tidIn(v("t"), rest), mkBool(false)), sp)
							h2 := tAndR(tEq(boolTy(), L.natBeq(tApp(thGetTid, h), v("t")), mkBool(false)), tEq(boolTy(), tidIn(v("t"), rest), mkBool(false)), sp)
							return tAndI(tNot(tEq(natTy(), tApp(thGetTid, h), v("t"))), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), v("t"))) }), rest),
								tApps(L.natBeqFalseNe, tApp(thGetTid, h), v("t"), h1), tApp(ih, h2))
						})
					})
				})
			})
			return tApps(tC("List.rec", tL0), thTy(), mot, base, step, v("xs"))
		}))
	tidInNotEq := e.def("RB.tidIn_false_of_all_ne",
		tPis([]tBnd{{"t", natTy()}, {"xs", ths}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), v("t"))) }), v("xs")),
				tEq(boolTy(), tidIn(v("t"), v("xs")), mkBool(false)))
		}),
		tLams([]tBnd{{"t", natTy()}, {"xs", ths}}, func(v func(string) proof.Term) proof.Term {
			mot := tLam("ys", ths, func(ys proof.Term) proof.Term {
				return tArr(tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), v("t"))) }), ys),
					tEq(boolTy(), tidIn(v("t"), ys), mkBool(false)))
			})
			base := tLam("_", tTrue(), func(proof.Term) proof.Term { return tRefl(boolTy(), mkBool(false)) })
			step := tLam("h", thTy(), func(h proof.Term) proof.Term {
				return tLam("rest", ths, func(rest proof.Term) proof.Term {
					return tLam("ih", tArr(tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), v("t"))) }), rest), tEq(boolTy(), tidIn(v("t"), rest), mkBool(false))), func(ih proof.Term) proof.Term {
						return tLam("ha", tAnd(tNot(tEq(natTy(), tApp(thGetTid, h), v("t"))), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), v("t"))) }), rest)), func(ha proof.Term) proof.Term {
							hne := tAndL(tNot(tEq(natTy(), tApp(thGetTid, h), v("t"))), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), v("t"))) }), rest), ha)
							hbF := tApps(tC("Bool.rec", tL0),
								tLam("c", boolTy(), func(c proof.Term) proof.Term { return tArr(tEq(boolTy(), L.natBeq(tApp(thGetTid, h), v("t")), c), tEq(boolTy(), c, mkBool(false))) }),
								tLam("_", tEq(boolTy(), L.natBeq(tApp(thGetTid, h), v("t")), mkBool(false)), func(proof.Term) proof.Term { return tRefl(boolTy(), mkBool(false)) }),
								tLam("ht", tEq(boolTy(), L.natBeq(tApp(thGetTid, h), v("t")), mkBool(true)), func(ht proof.Term) proof.Term {
									return tFalseRec(tEq(boolTy(), mkBool(true), mkBool(false)), tApp(hne, tApps(L.natBeqSound, tApp(thGetTid, h), v("t"), ht)))
								}), L.natBeq(tApp(thGetTid, h), v("t")), tRefl(boolTy(), L.natBeq(tApp(thGetTid, h), v("t"))))
							return tApps(L.boolOrFalse, L.natBeq(tApp(thGetTid, h), v("t")), tidIn(v("t"), rest), hbF, tApp(ih, tAndR(tNot(tEq(natTy(), tApp(thGetTid, h), v("t"))), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), v("t"))) }), rest), ha)))
						})
					})
				})
			})
			return tApps(tC("List.rec", tL0), thTy(), mot, base, step, v("xs"))
		}))
	tidInNeSub := e.def("RB.tidIn_false_of_eq",
		tPis([]tBnd{{"t", natTy()}, {"b", ths}, {"u", thTy()}, {"up", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(tEq(natTy(), tApp(thGetTid, v("up")), tApp(thGetTid, v("u"))),
				tEq(boolTy(), tidIn(v("t"), lApp(v("b"), mkCons(thTy(), v("u"), v("a")))), mkBool(false)),
				tEq(boolTy(), tidIn(v("t"), lApp(v("b"), mkCons(thTy(), v("up"), v("a")))), mkBool(false)))
		}),
		tLams([]tBnd{{"t", natTy()}, {"b", ths}, {"u", thTy()}, {"up", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tEq(natTy(), tApp(thGetTid, v("up")), tApp(thGetTid, v("u"))),
				tEq(boolTy(), tidIn(v("t"), lApp(v("b"), mkCons(thTy(), v("u"), v("a")))), mkBool(false)),
			}, func(h []proof.Term) proof.Term {
				hEq := tEqTrans(boolTy(), tidIn(v("t"), lApp(v("b"), mkCons(thTy(), v("up"), v("a")))),
					L.boolOr(tidIn(v("t"), v("b")), L.boolOr(L.natBeq(tApp(thGetTid, v("up")), v("t")), tidIn(v("t"), v("a")))),
					tidIn(v("t"), lApp(v("b"), mkCons(thTy(), v("u"), v("a")))),
					tApps(G.tidInApp, v("t"), v("b"), mkCons(thTy(), v("up"), v("a"))),
					tEqTrans(boolTy(),
						L.boolOr(tidIn(v("t"), v("b")), L.boolOr(L.natBeq(tApp(thGetTid, v("up")), v("t")), tidIn(v("t"), v("a")))),
						L.boolOr(tidIn(v("t"), v("b")), L.boolOr(L.natBeq(tApp(thGetTid, v("u")), v("t")), tidIn(v("t"), v("a")))),
						tidIn(v("t"), lApp(v("b"), mkCons(thTy(), v("u"), v("a")))),
						tCong(natTy(), boolTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return L.boolOr(tidIn(v("t"), v("b")), L.boolOr(L.natBeq(x, v("t")), tidIn(v("t"), v("a")))) }), tApp(thGetTid, v("up")), tApp(thGetTid, v("u")), h[0]),
						tEqSymm(boolTy(), tidIn(v("t"), lApp(v("b"), mkCons(thTy(), v("u"), v("a")))), L.boolOr(tidIn(v("t"), v("b")), L.boolOr(L.natBeq(tApp(thGetTid, v("u")), v("t")), tidIn(v("t"), v("a")))), tApps(G.tidInApp, v("t"), v("b"), mkCons(thTy(), v("u"), v("a"))))))
				return tEqTrans(boolTy(), tidIn(v("t"), lApp(v("b"), mkCons(thTy(), v("up"), v("a")))), tidIn(v("t"), lApp(v("b"), mkCons(thTy(), v("u"), v("a")))), mkBool(false), hEq, h[1])
			})
		}))
	G.uniqNotIn = e.def("RB.uniq_not_in",
		tPis([]tBnd{{"b", ths}, {"t", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApp(G.uniqueTid, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))),
				tAnd(tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("b")), mkBool(false)),
					tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("a")), mkBool(false))))
		}),
		tLams([]tBnd{{"b", ths}, {"t", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			mot := tLam("xs", ths, func(xs proof.Term) proof.Term {
				return tArr(tApp(G.uniqueTid, lApp(xs, mkCons(thTy(), v("t"), v("a")))),
					tAnd(tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), xs), mkBool(false)),
						tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("a")), mkBool(false))))
			})
			base := tLam("hu", tAnd(tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("a")), mkBool(false)), tApp(G.uniqueTid, v("a"))), func(hu proof.Term) proof.Term {
				return tAndI(tEq(boolTy(), mkBool(false), mkBool(false)), tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("a")), mkBool(false)),
					tRefl(boolTy(), mkBool(false)), tAndL(tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("a")), mkBool(false)), tApp(G.uniqueTid, v("a")), hu))
			})
			step := tLam("h", thTy(), func(h proof.Term) proof.Term {
				return tLam("rest", ths, func(rest proof.Term) proof.Term {
					return tLam("ih", tArr(tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a")))),
						tAnd(tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), rest), mkBool(false)), tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("a")), mkBool(false)))), func(ih proof.Term) proof.Term {
						return tLam("hu", tAnd(tEq(boolTy(), tidIn(tApp(thGetTid, h), lApp(rest, mkCons(thTy(), v("t"), v("a")))), mkBool(false)), tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a"))))), func(hu proof.Term) proof.Term {
							hnin := tAndL(tEq(boolTy(), tidIn(tApp(thGetTid, h), lApp(rest, mkCons(thTy(), v("t"), v("a")))), mkBool(false)), tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a")))), hu)
							hr := tApp(ih, tAndR(tEq(boolTy(), tidIn(tApp(thGetTid, h), lApp(rest, mkCons(thTy(), v("t"), v("a")))), mkBool(false)), tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a")))), hu))
							hrest := tAndL(tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), rest), mkBool(false)), tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("a")), mkBool(false)), hr)
							ha := tAndR(tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), rest), mkBool(false)), tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("a")), mkBool(false)), hr)
							hOr := tEqTrans(boolTy(), L.boolOr(tidIn(tApp(thGetTid, h), rest), L.boolOr(L.natBeq(tApp(thGetTid, v("t")), tApp(thGetTid, h)), tidIn(tApp(thGetTid, h), v("a")))), tidIn(tApp(thGetTid, h), lApp(rest, mkCons(thTy(), v("t"), v("a")))), mkBool(false),
								tEqSymm(boolTy(), tidIn(tApp(thGetTid, h), lApp(rest, mkCons(thTy(), v("t"), v("a")))), L.boolOr(tidIn(tApp(thGetTid, h), rest), L.boolOr(L.natBeq(tApp(thGetTid, v("t")), tApp(thGetTid, h)), tidIn(tApp(thGetTid, h), v("a")))), tApps(G.tidInApp, tApp(thGetTid, h), rest, mkCons(thTy(), v("t"), v("a")))), hnin)
							h2 := tAndR(tEq(boolTy(), tidIn(tApp(thGetTid, h), rest), mkBool(false)), tEq(boolTy(), L.boolOr(L.natBeq(tApp(thGetTid, v("t")), tApp(thGetTid, h)), tidIn(tApp(thGetTid, h), v("a"))), mkBool(false)),
								tApps(boolOrCases, tidIn(tApp(thGetTid, h), rest), L.boolOr(L.natBeq(tApp(thGetTid, v("t")), tApp(thGetTid, h)), tidIn(tApp(thGetTid, h), v("a"))), hOr))
							hthF := tAndL(tEq(boolTy(), L.natBeq(tApp(thGetTid, v("t")), tApp(thGetTid, h)), mkBool(false)), tEq(boolTy(), tidIn(tApp(thGetTid, h), v("a")), mkBool(false)),
								tApps(boolOrCases, L.natBeq(tApp(thGetTid, v("t")), tApp(thGetTid, h)), tidIn(tApp(thGetTid, h), v("a")), h2))
							hhtF := tApps(tC("Bool.rec", tL0),
								tLam("c", boolTy(), func(c proof.Term) proof.Term { return tArr(tEq(boolTy(), L.natBeq(tApp(thGetTid, h), tApp(thGetTid, v("t"))), c), tEq(boolTy(), c, mkBool(false))) }),
								tLam("_", tEq(boolTy(), L.natBeq(tApp(thGetTid, h), tApp(thGetTid, v("t"))), mkBool(false)), func(proof.Term) proof.Term { return tRefl(boolTy(), mkBool(false)) }),
								tLam("ht", tEq(boolTy(), L.natBeq(tApp(thGetTid, h), tApp(thGetTid, v("t"))), mkBool(true)), func(ht proof.Term) proof.Term {
									return tFalseRec(tEq(boolTy(), mkBool(true), mkBool(false)), tApp(tApps(L.natBeqFalseNe, tApp(thGetTid, v("t")), tApp(thGetTid, h), hthF), tEqSymm(natTy(), tApp(thGetTid, h), tApp(thGetTid, v("t")), tApps(L.natBeqSound, tApp(thGetTid, h), tApp(thGetTid, v("t")), ht))))
								}), L.natBeq(tApp(thGetTid, h), tApp(thGetTid, v("t"))), tRefl(boolTy(), L.natBeq(tApp(thGetTid, h), tApp(thGetTid, v("t")))))
							return tAndI(tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), mkCons(thTy(), h, rest)), mkBool(false)), tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("a")), mkBool(false)),
								tApps(L.boolOrFalse, L.natBeq(tApp(thGetTid, h), tApp(thGetTid, v("t"))), tidIn(tApp(thGetTid, v("t")), rest), hhtF, hrest), ha)
						})
					})
				})
			})
			return tApps(tC("List.rec", tL0), thTy(), mot, base, step, v("b"))
		}))
	G.uniqRepl = e.def("RB.uniq_repl",
		tPis([]tBnd{{"b", ths}, {"t", thTy()}, {"tp", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(tEq(natTy(), tApp(thGetTid, v("tp")), tApp(thGetTid, v("t"))),
				tApp(G.uniqueTid, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))),
				tApp(G.uniqueTid, lApp(v("b"), mkCons(thTy(), v("tp"), v("a")))))
		}),
		tLams([]tBnd{{"b", ths}, {"t", thTy()}, {"tp", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tLam("heq", tEq(natTy(), tApp(thGetTid, v("tp")), tApp(thGetTid, v("t"))), func(heq proof.Term) proof.Term {
				mot := tLam("xs", ths, func(xs proof.Term) proof.Term {
					return tArr(tApp(G.uniqueTid, lApp(xs, mkCons(thTy(), v("t"), v("a")))), tApp(G.uniqueTid, lApp(xs, mkCons(thTy(), v("tp"), v("a")))))
				})
				base := tLam("hu", tAnd(tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("a")), mkBool(false)), tApp(G.uniqueTid, v("a"))), func(hu proof.Term) proof.Term {
					return tAndI(tEq(boolTy(), tidIn(tApp(thGetTid, v("tp")), v("a")), mkBool(false)), tApp(G.uniqueTid, v("a")),
						tEqSubst(natTy(), tApp(thGetTid, v("t")), tApp(thGetTid, v("tp")), func(x proof.Term) proof.Term { return tEq(boolTy(), tidIn(x, v("a")), mkBool(false)) }, tAndL(tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("a")), mkBool(false)), tApp(G.uniqueTid, v("a")), hu), tEqSymm(natTy(), tApp(thGetTid, v("tp")), tApp(thGetTid, v("t")), heq)),
						tAndR(tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("a")), mkBool(false)), tApp(G.uniqueTid, v("a")), hu))
				})
				step := tLam("h", thTy(), func(h proof.Term) proof.Term {
					return tLam("rest", ths, func(rest proof.Term) proof.Term {
						return tLam("ih", tArr(tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a")))), tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("tp"), v("a"))))), func(ih proof.Term) proof.Term {
							return tLam("hu", tAnd(tEq(boolTy(), tidIn(tApp(thGetTid, h), lApp(rest, mkCons(thTy(), v("t"), v("a")))), mkBool(false)), tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a"))))), func(hu proof.Term) proof.Term {
								return tAndI(tEq(boolTy(), tidIn(tApp(thGetTid, h), lApp(rest, mkCons(thTy(), v("tp"), v("a")))), mkBool(false)), tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("tp"), v("a")))),
									tApps(tidInNeSub, tApp(thGetTid, h), rest, v("t"), v("tp"), v("a"), heq, tAndL(tEq(boolTy(), tidIn(tApp(thGetTid, h), lApp(rest, mkCons(thTy(), v("t"), v("a")))), mkBool(false)), tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a")))), hu)),
									tApp(ih, tAndR(tEq(boolTy(), tidIn(tApp(thGetTid, h), lApp(rest, mkCons(thTy(), v("t"), v("a")))), mkBool(false)), tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a")))), hu)))
							})
						})
					})
				})
				return tApps(tC("List.rec", tL0), thTy(), mot, base, step, v("b"))
			})
		}))
	G.uniqDrop = e.def("RB.uniq_drop",
		tPis([]tBnd{{"b", ths}, {"t", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApp(G.uniqueTid, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))), tApp(G.uniqueTid, lApp(v("b"), v("a"))))
		}),
		tLams([]tBnd{{"b", ths}, {"t", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			mot := tLam("xs", ths, func(xs proof.Term) proof.Term {
				return tArr(tApp(G.uniqueTid, lApp(xs, mkCons(thTy(), v("t"), v("a")))), tApp(G.uniqueTid, lApp(xs, v("a"))))
			})
			base := tLam("hu", tAnd(tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("a")), mkBool(false)), tApp(G.uniqueTid, v("a"))), func(hu proof.Term) proof.Term {
				return tAndR(tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("a")), mkBool(false)), tApp(G.uniqueTid, v("a")), hu)
			})
			step := tLam("h", thTy(), func(h proof.Term) proof.Term {
				return tLam("rest", ths, func(rest proof.Term) proof.Term {
					return tLam("ih", tArr(tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a")))), tApp(G.uniqueTid, lApp(rest, v("a")))), func(ih proof.Term) proof.Term {
						return tLam("hu", tAnd(tEq(boolTy(), tidIn(tApp(thGetTid, h), lApp(rest, mkCons(thTy(), v("t"), v("a")))), mkBool(false)), tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a"))))), func(hu proof.Term) proof.Term {
							hn := tAndL(tEq(boolTy(), tidIn(tApp(thGetTid, h), lApp(rest, mkCons(thTy(), v("t"), v("a")))), mkBool(false)), tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a")))), hu)
							hr := tApps(G.tidInNe, tApp(thGetTid, h), lApp(rest, mkCons(thTy(), v("t"), v("a"))), hn)
							sp := tApps(G.splitThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, h))) }), rest, v("t"), v("a"), hr)
							hb := tAndL(tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, h))) }), rest),
								tAnd(tNot(tEq(natTy(), tApp(thGetTid, v("t")), tApp(thGetTid, h))), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, h))) }), v("a"))), sp)
							ha := tAndR(tNot(tEq(natTy(), tApp(thGetTid, v("t")), tApp(thGetTid, h))), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, h))) }), v("a")),
								tAndR(tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, h))) }), rest),
									tAnd(tNot(tEq(natTy(), tApp(thGetTid, v("t")), tApp(thGetTid, h))), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, h))) }), v("a"))), sp))
							hDrop := tApps(tidInNotEq, tApp(thGetTid, h), lApp(rest, v("a")), tApps(G.joinThDrop, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, h))) }), rest, v("a"), hb, ha))
							return tAndI(tEq(boolTy(), tidIn(tApp(thGetTid, h), lApp(rest, v("a"))), mkBool(false)), tApp(G.uniqueTid, lApp(rest, v("a"))),
								hDrop, tApp(ih, tAndR(tEq(boolTy(), tidIn(tApp(thGetTid, h), lApp(rest, mkCons(thTy(), v("t"), v("a")))), mkBool(false)), tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a")))), hu)))
						})
					})
				})
			})
			return tApps(tC("List.rec", tL0), thTy(), mot, base, step, v("b"))
		}))
	G.uniqNeB = e.def("RB.uniq_ne_b",
		tPis([]tBnd{{"b", ths}, {"t", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			neP := tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, v("t")))) })
			return tArr(tApp(G.uniqueTid, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))),
				tAnd(tApps(G.allThOK, neP, v("b")), tApps(G.allThOK, neP, v("a"))))
		}),
		tLams([]tBnd{{"b", ths}, {"t", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			neP := tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, v("t")))) })
			mot := tLam("xs", ths, func(xs proof.Term) proof.Term {
				return tArr(tApp(G.uniqueTid, lApp(xs, mkCons(thTy(), v("t"), v("a")))),
					tAnd(tApps(G.allThOK, neP, xs), tApps(G.allThOK, neP, v("a"))))
			})
			base := tLam("hu", tAnd(tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("a")), mkBool(false)), tApp(G.uniqueTid, v("a"))), func(hu proof.Term) proof.Term {
				hf := tAndL(tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("a")), mkBool(false)), tApp(G.uniqueTid, v("a")), hu)
				ha := tApps(G.tidInNe, tApp(thGetTid, v("t")), v("a"), hf)
				return tAndI(tTrue(), tApps(G.allThOK, neP, v("a")), tTrueIntro(), ha)
			})
			step := tLam("h", thTy(), func(h proof.Term) proof.Term {
				return tLam("rest", ths, func(rest proof.Term) proof.Term {
					return tLam("ih", tArr(tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a")))), tAnd(tApps(G.allThOK, neP, rest), tApps(G.allThOK, neP, v("a")))), func(ih proof.Term) proof.Term {
						return tLam("hu", tAnd(tEq(boolTy(), tidIn(tApp(thGetTid, h), lApp(rest, mkCons(thTy(), v("t"), v("a")))), mkBool(false)), tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a"))))), func(hu proof.Term) proof.Term {
							hn := tAndL(tEq(boolTy(), tidIn(tApp(thGetTid, h), lApp(rest, mkCons(thTy(), v("t"), v("a")))), mkBool(false)), tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a")))), hu)
							hr := tApps(G.tidInNe, tApp(thGetTid, h), lApp(rest, mkCons(thTy(), v("t"), v("a"))), hn)
							sp := tApps(G.splitThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, h))) }), rest, v("t"), v("a"), hr)
							hNeTH := tAndL(tNot(tEq(natTy(), tApp(thGetTid, v("t")), tApp(thGetTid, h))),
								tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, h))) }), v("a")),
								tAndR(tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, h))) }), rest),
									tAnd(tNot(tEq(natTy(), tApp(thGetTid, v("t")), tApp(thGetTid, h))),
										tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, h))) }), v("a"))), sp))
							hNeHT := tLam("he", tEq(natTy(), tApp(thGetTid, h), tApp(thGetTid, v("t"))), func(he proof.Term) proof.Term {
								return tApp(hNeTH, tEqSymm(natTy(), tApp(thGetTid, h), tApp(thGetTid, v("t")), he))
							})
							hIH := tApp(ih, tAndR(tEq(boolTy(), tidIn(tApp(thGetTid, h), lApp(rest, mkCons(thTy(), v("t"), v("a")))), mkBool(false)), tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a")))), hu))
							hRest := tAndL(tApps(G.allThOK, neP, rest), tApps(G.allThOK, neP, v("a")), hIH)
							hA := tAndR(tApps(G.allThOK, neP, rest), tApps(G.allThOK, neP, v("a")), hIH)
							return tAndI(tAnd(tNot(tEq(natTy(), tApp(thGetTid, h), tApp(thGetTid, v("t")))), tApps(G.allThOK, neP, rest)), tApps(G.allThOK, neP, v("a")),
								tAndI(tNot(tEq(natTy(), tApp(thGetTid, h), tApp(thGetTid, v("t")))), tApps(G.allThOK, neP, rest), hNeHT, hRest), hA)
						})
					})
				})
			})
			return tApps(tC("List.rec", tL0), thTy(), mot, base, step, v("b"))
		}))
	G.uniqSpawn = e.def("RB.uniq_spawn",
		tPis([]tBnd{{"b", ths}, {"t", thTy()}, {"tp", thTy()}, {"c", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tApp(G.uniqueTid, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))),
				tEq(boolTy(), tidIn(tApp(thGetTid, v("c")), lApp(v("b"), mkCons(thTy(), v("t"), v("a")))), mkBool(false)),
				tEq(natTy(), tApp(thGetTid, v("tp")), tApp(thGetTid, v("t"))),
				tApp(G.uniqueTid, lApp(v("b"), mkCons(thTy(), v("tp"), mkCons(thTy(), v("c"), v("a"))))))
		}),
		tLams([]tBnd{{"b", ths}, {"t", thTy()}, {"tp", thTy()}, {"c", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApp(G.uniqueTid, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))),
				tEq(boolTy(), tidIn(tApp(thGetTid, v("c")), lApp(v("b"), mkCons(thTy(), v("t"), v("a")))), mkBool(false)),
				tEq(natTy(), tApp(thGetTid, v("tp")), tApp(thGetTid, v("t"))),
			}, func(h []proof.Term) proof.Term {
				hu, hcf, heq := h[0], h[1], h[2]
				hAllNeC := tApps(G.tidInNe, tApp(thGetTid, v("c")), lApp(v("b"), mkCons(thTy(), v("t"), v("a"))), hcf)
				hSp := tApps(G.splitThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, v("c")))) }), v("b"), v("t"), v("a"), hAllNeC)
				hNeB := tAndL(tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, v("c")))) }), v("b")),
					tAnd(tNot(tEq(natTy(), tApp(thGetTid, v("t")), tApp(thGetTid, v("c")))), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, v("c")))) }), v("a"))), hSp)
				hNeTA := tAndR(tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, v("c")))) }), v("b")),
					tAnd(tNot(tEq(natTy(), tApp(thGetTid, v("t")), tApp(thGetTid, v("c")))), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, v("c")))) }), v("a"))), hSp)
				hNeT := tAndL(tNot(tEq(natTy(), tApp(thGetTid, v("t")), tApp(thGetTid, v("c")))), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, v("c")))) }), v("a")), hNeTA)
				hNeA := tAndR(tNot(tEq(natTy(), tApp(thGetTid, v("t")), tApp(thGetTid, v("c")))), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, v("c")))) }), v("a")), hNeTA)
				hCA := tApps(tidInNotEq, tApp(thGetTid, v("c")), v("a"), hNeA)
				_ = hNeB; _ = hNeT
				// Now insert c right after tp using List.rec on b!
				mot := tLam("xs", ths, func(xs proof.Term) proof.Term {
					return tArrs(
						tApp(G.uniqueTid, lApp(xs, mkCons(thTy(), v("t"), v("a")))),
						tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, v("c")))) }), xs),
						tApp(G.uniqueTid, lApp(xs, mkCons(thTy(), v("tp"), mkCons(thTy(), v("c"), v("a"))))))
				})
				base := tLamPrems([]proof.Term{
					tAnd(tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("a")), mkBool(false)), tApp(G.uniqueTid, v("a"))),
					tTrue(),
				}, func(hb []proof.Term) proof.Term {
					htA := tAndL(tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("a")), mkBool(false)), tApp(G.uniqueTid, v("a")), hb[0])
					huA := tAndR(tEq(boolTy(), tidIn(tApp(thGetTid, v("t")), v("a")), mkBool(false)), tApp(G.uniqueTid, v("a")), hb[0])
					htpA := tEqSubst(natTy(), tApp(thGetTid, v("t")), tApp(thGetTid, v("tp")), func(x proof.Term) proof.Term { return tEq(boolTy(), tidIn(x, v("a")), mkBool(false)) }, htA, tEqSymm(natTy(), tApp(thGetTid, v("tp")), tApp(thGetTid, v("t")), heq))
					hNeCTp := tApps(tC("Bool.rec", tL0),
						tLam("cx", boolTy(), func(cx proof.Term) proof.Term { return tArr(tEq(boolTy(), L.natBeq(tApp(thGetTid, v("c")), tApp(thGetTid, v("tp"))), cx), tEq(boolTy(), cx, mkBool(false))) }),
						tLam("_", tEq(boolTy(), L.natBeq(tApp(thGetTid, v("c")), tApp(thGetTid, v("tp"))), mkBool(false)), func(proof.Term) proof.Term { return tRefl(boolTy(), mkBool(false)) }),
						tLam("ht", tEq(boolTy(), L.natBeq(tApp(thGetTid, v("c")), tApp(thGetTid, v("tp"))), mkBool(true)), func(ht proof.Term) proof.Term {
							eqCT := tEqTrans(natTy(), tApp(thGetTid, v("c")), tApp(thGetTid, v("tp")), tApp(thGetTid, v("t")), tApps(L.natBeqSound, tApp(thGetTid, v("c")), tApp(thGetTid, v("tp")), ht), heq)
							return tFalseRec(tEq(boolTy(), mkBool(true), mkBool(false)), tApp(hNeT, tEqSymm(natTy(), tApp(thGetTid, v("c")), tApp(thGetTid, v("t")), eqCT)))
						}), L.natBeq(tApp(thGetTid, v("c")), tApp(thGetTid, v("tp"))), tRefl(boolTy(), L.natBeq(tApp(thGetTid, v("c")), tApp(thGetTid, v("tp")))))
					htpCA := tApps(L.boolOrFalse, L.natBeq(tApp(thGetTid, v("c")), tApp(thGetTid, v("tp"))), tidIn(tApp(thGetTid, v("tp")), v("a")), hNeCTp, htpA)
					return tAndI(tEq(boolTy(), tidIn(tApp(thGetTid, v("tp")), mkCons(thTy(), v("c"), v("a"))), mkBool(false)),
						tAnd(tEq(boolTy(), tidIn(tApp(thGetTid, v("c")), v("a")), mkBool(false)), tApp(G.uniqueTid, v("a"))),
						htpCA, tAndI(tEq(boolTy(), tidIn(tApp(thGetTid, v("c")), v("a")), mkBool(false)), tApp(G.uniqueTid, v("a")), hCA, huA))
				})
				step := tLam("hd", thTy(), func(hd proof.Term) proof.Term {
					return tLam("rest", ths, func(rest proof.Term) proof.Term {
						return tLam("ih", tArrs(tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a")))),
							tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, v("c")))) }), rest),
							tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("tp"), mkCons(thTy(), v("c"), v("a")))))), func(ih proof.Term) proof.Term {
							return tLamPrems([]proof.Term{
								tAnd(tEq(boolTy(), tidIn(tApp(thGetTid, hd), lApp(rest, mkCons(thTy(), v("t"), v("a")))), mkBool(false)), tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a"))))),
								tAnd(tNot(tEq(natTy(), tApp(thGetTid, hd), tApp(thGetTid, v("c")))), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, v("c")))) }), rest)),
							}, func(hs []proof.Term) proof.Term {
								hInOld := tAndL(tEq(boolTy(), tidIn(tApp(thGetTid, hd), lApp(rest, mkCons(thTy(), v("t"), v("a")))), mkBool(false)), tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a")))), hs[0])
								hURest := tAndR(tEq(boolTy(), tidIn(tApp(thGetTid, hd), lApp(rest, mkCons(thTy(), v("t"), v("a")))), mkBool(false)), tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("t"), v("a")))), hs[0])
								hHdNeC := tAndL(tNot(tEq(natTy(), tApp(thGetTid, hd), tApp(thGetTid, v("c")))), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, v("c")))) }), rest), hs[1])
								hAllNeRest := tAndR(tNot(tEq(natTy(), tApp(thGetTid, hd), tApp(thGetTid, v("c")))), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, v("c")))) }), rest), hs[1])
								hAll := tApps(G.tidInNe, tApp(thGetTid, hd), lApp(rest, mkCons(thTy(), v("t"), v("a"))), hInOld)
								sp := tApps(G.splitThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, hd))) }), rest, v("t"), v("a"), hAll)
								hRB := tAndL(tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, hd))) }), rest),
									tAnd(tNot(tEq(natTy(), tApp(thGetTid, v("t")), tApp(thGetTid, hd))), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, hd))) }), v("a"))), sp)
								hTA := tAndR(tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, hd))) }), rest),
									tAnd(tNot(tEq(natTy(), tApp(thGetTid, v("t")), tApp(thGetTid, hd))), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, hd))) }), v("a"))), sp)
								hTpNe := tEqSubst(natTy(), tApp(thGetTid, v("t")), tApp(thGetTid, v("tp")), func(x proof.Term) proof.Term { return tNot(tEq(natTy(), x, tApp(thGetTid, hd))) },
									tAndL(tNot(tEq(natTy(), tApp(thGetTid, v("t")), tApp(thGetTid, hd))), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, hd))) }), v("a")), hTA),
									tEqSymm(natTy(), tApp(thGetTid, v("tp")), tApp(thGetTid, v("t")), heq))
								hCNe := tLam("hq", tEq(natTy(), tApp(thGetTid, v("c")), tApp(thGetTid, hd)), func(hq proof.Term) proof.Term {
									return tApp(hHdNeC, tEqSymm(natTy(), tApp(thGetTid, v("c")), tApp(thGetTid, hd), hq))
								})
								hRA := tAndR(tNot(tEq(natTy(), tApp(thGetTid, v("t")), tApp(thGetTid, hd))), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, hd))) }), v("a")), hTA)
								hNew := tApps(G.joinThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, hd))) }), rest, v("tp"), mkCons(thTy(), v("c"), v("a")), hRB, hTpNe,
									tAndI(tNot(tEq(natTy(), tApp(thGetTid, v("c")), tApp(thGetTid, hd))), tApps(G.allThOK, tLam("u", thTy(), func(u proof.Term) proof.Term { return tNot(tEq(natTy(), tApp(thGetTid, u), tApp(thGetTid, hd))) }), v("a")), hCNe, hRA))
								return tAndI(tEq(boolTy(), tidIn(tApp(thGetTid, hd), lApp(rest, mkCons(thTy(), v("tp"), mkCons(thTy(), v("c"), v("a"))))), mkBool(false)),
									tApp(G.uniqueTid, lApp(rest, mkCons(thTy(), v("tp"), mkCons(thTy(), v("c"), v("a"))))),
									tApps(tidInNotEq, tApp(thGetTid, hd), lApp(rest, mkCons(thTy(), v("tp"), mkCons(thTy(), v("c"), v("a")))), hNew),
									tApps(ih, hURest, hAllNeRest))
							})
						})
					})
				})
				return tApps(tC("List.rec", tL0), thTy(), mot, base, step, v("b"), hu, hNeB)
			})
		}))

	// RB.OwnerLive owner xs
	G.ownerLive = e.def("RB.OwnerLive", tArrs(optTy(natTy()), ths, tProp),
		tLams([]tBnd{{"owner", optTy(natTy())}, {"xs", ths}}, func(v func(string) proof.Term) proof.Term {
			return tApps(tC("Option.rec", tL1), natTy(), tLam("_", optTy(natTy()), func(proof.Term) proof.Term { return tProp }),
				tTrue(), tLam("o", natTy(), func(o proof.Term) proof.Term { return tEq(boolTy(), tidIn(o, v("xs")), mkBool(true)) }), v("owner"))
		}))
	G.liveNotEq = e.def("RB.ownerLive_ne",
		tPis([]tBnd{{"o", natTy()}, {"nt", natTy()}, {"xs", ths}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(tEq(boolTy(), tidIn(v("nt"), v("xs")), mkBool(false)),
				tApps(G.ownerLive, mkSome(natTy(), v("o")), v("xs")),
				tNot(tEq(natTy(), v("o"), v("nt"))))
		}),
		tLams([]tBnd{{"o", natTy()}, {"nt", natTy()}, {"xs", ths}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tEq(boolTy(), tidIn(v("nt"), v("xs")), mkBool(false)),
				tEq(boolTy(), tidIn(v("o"), v("xs")), mkBool(true)),
			}, func(h []proof.Term) proof.Term {
				return tLam("hq", tEq(natTy(), v("o"), v("nt")), func(hq proof.Term) proof.Term {
					hT := tEqSubst(natTy(), v("o"), v("nt"), func(x proof.Term) proof.Term { return tEq(boolTy(), tidIn(x, v("xs")), mkBool(true)) }, h[1], hq)
					return tApp(L.eqBoolTNeF, tEqTrans(boolTy(), mkBool(true), tidIn(v("nt"), v("xs")), mkBool(false), tEqSymm(boolTy(), tidIn(v("nt"), v("xs")), mkBool(true), hT), h[0]))
				})
			})
		}))
	G.liveRepl = e.def("RB.ownerLive_repl",
		tPis([]tBnd{{"om", optTy(natTy())}, {"b", ths}, {"t", thTy()}, {"tp", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(tEq(natTy(), tApp(thGetTid, v("tp")), tApp(thGetTid, v("t"))),
				tApps(G.ownerLive, v("om"), lApp(v("b"), mkCons(thTy(), v("t"), v("a")))),
				tApps(G.ownerLive, v("om"), lApp(v("b"), mkCons(thTy(), v("tp"), v("a")))))
		}),
		tLams([]tBnd{{"om", optTy(natTy())}, {"b", ths}, {"t", thTy()}, {"tp", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tLam("heq", tEq(natTy(), tApp(thGetTid, v("tp")), tApp(thGetTid, v("t"))), func(heq proof.Term) proof.Term {
				return tApps(tC("Option.rec", tL0), natTy(),
					tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term {
						return tArr(tApps(G.ownerLive, ox, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))), tApps(G.ownerLive, ox, lApp(v("b"), mkCons(thTy(), v("tp"), v("a")))))
					}),
					tLam("_", tTrue(), func(proof.Term) proof.Term { return tTrueIntro() }),
					tLam("o", natTy(), func(o proof.Term) proof.Term {
						return tLam("hl", tEq(boolTy(), tidIn(o, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))), mkBool(true)), func(hl proof.Term) proof.Term {
							e1 := tApps(G.tidInApp, o, v("b"), mkCons(thTy(), v("tp"), v("a")))
							e2 := tCong(natTy(), boolTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return L.boolOr(tidIn(o, v("b")), L.boolOr(L.natBeq(x, o), tidIn(o, v("a")))) }), tApp(thGetTid, v("tp")), tApp(thGetTid, v("t")), heq)
							e3 := tEqSymm(boolTy(), tidIn(o, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))), L.boolOr(tidIn(o, v("b")), L.boolOr(L.natBeq(tApp(thGetTid, v("t")), o), tidIn(o, v("a")))), tApps(G.tidInApp, o, v("b"), mkCons(thTy(), v("t"), v("a"))))
							return tEqTrans(boolTy(), tidIn(o, lApp(v("b"), mkCons(thTy(), v("tp"), v("a")))), tidIn(o, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))), mkBool(true),
								tEqTrans(boolTy(), tidIn(o, lApp(v("b"), mkCons(thTy(), v("tp"), v("a")))), L.boolOr(tidIn(o, v("b")), L.boolOr(L.natBeq(tApp(thGetTid, v("t")), o), tidIn(o, v("a")))), tidIn(o, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))), tEqTrans(boolTy(), tidIn(o, lApp(v("b"), mkCons(thTy(), v("tp"), v("a")))), L.boolOr(tidIn(o, v("b")), L.boolOr(L.natBeq(tApp(thGetTid, v("tp")), o), tidIn(o, v("a")))), L.boolOr(tidIn(o, v("b")), L.boolOr(L.natBeq(tApp(thGetTid, v("t")), o), tidIn(o, v("a")))), e1, e2), e3), hl)
						})
					}), v("om"))
			})
		}))
	G.liveDrop = e.def("RB.ownerLive_drop",
		tPis([]tBnd{{"om", optTy(natTy())}, {"b", ths}, {"t", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(tNot(tEq(optTy(natTy()), v("om"), mkSome(natTy(), tApp(thGetTid, v("t"))))),
				tApps(G.ownerLive, v("om"), lApp(v("b"), mkCons(thTy(), v("t"), v("a")))),
				tApps(G.ownerLive, v("om"), lApp(v("b"), v("a"))))
		}),
		tLams([]tBnd{{"om", optTy(natTy())}, {"b", ths}, {"t", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tApps(tC("Option.rec", tL0), natTy(),
				tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term {
					return tArrs(tNot(tEq(optTy(natTy()), ox, mkSome(natTy(), tApp(thGetTid, v("t"))))),
						tApps(G.ownerLive, ox, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))), tApps(G.ownerLive, ox, lApp(v("b"), v("a"))))
				}),
				tLamPrems([]proof.Term{tNot(tEq(optTy(natTy()), mkNone(natTy()), mkSome(natTy(), tApp(thGetTid, v("t"))))), tTrue()}, func([]proof.Term) proof.Term { return tTrueIntro() }),
				tLam("o", natTy(), func(o proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tNot(tEq(optTy(natTy()), mkSome(natTy(), o), mkSome(natTy(), tApp(thGetTid, v("t"))))),
						tEq(boolTy(), tidIn(o, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))), mkBool(true)),
					}, func(h []proof.Term) proof.Term {
						hbeqF := tApps(tC("Bool.rec", tL0),
							tLam("c", boolTy(), func(c proof.Term) proof.Term { return tArr(tEq(boolTy(), L.natBeq(tApp(thGetTid, v("t")), o), c), tEq(boolTy(), c, mkBool(false))) }),
							tLam("_", tEq(boolTy(), L.natBeq(tApp(thGetTid, v("t")), o), mkBool(false)), func(proof.Term) proof.Term { return tRefl(boolTy(), mkBool(false)) }),
							tLam("ht", tEq(boolTy(), L.natBeq(tApp(thGetTid, v("t")), o), mkBool(true)), func(ht proof.Term) proof.Term {
								eqO := tEqSymm(natTy(), tApp(thGetTid, v("t")), o, tApps(L.natBeqSound, tApp(thGetTid, v("t")), o, ht))
								return tFalseRec(tEq(boolTy(), mkBool(true), mkBool(false)), tApp(h[0], tCong(natTy(), optTy(natTy()), tApp(tC("Option.some"), natTy()), o, tApp(thGetTid, v("t")), eqO)))
							}), L.natBeq(tApp(thGetTid, v("t")), o), tRefl(boolTy(), L.natBeq(tApp(thGetTid, v("t")), o)))
						e1 := tApps(G.tidInApp, o, v("b"), mkCons(thTy(), v("t"), v("a")))
						e2 := tCong(boolTy(), boolTy(), tLam("x", boolTy(), func(x proof.Term) proof.Term { return L.boolOr(tidIn(o, v("b")), L.boolOr(x, tidIn(o, v("a")))) }), L.natBeq(tApp(thGetTid, v("t")), o), mkBool(false), hbeqF)
						e3 := tEqSymm(boolTy(), tidIn(o, lApp(v("b"), v("a"))), L.boolOr(tidIn(o, v("b")), tidIn(o, v("a"))), tApps(G.tidInApp, o, v("b"), v("a")))
						return tEqTrans(boolTy(), tidIn(o, lApp(v("b"), v("a"))), tidIn(o, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))), mkBool(true),
							tEqSymm(boolTy(), tidIn(o, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))), tidIn(o, lApp(v("b"), v("a"))),
								tEqTrans(boolTy(), tidIn(o, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))), L.boolOr(tidIn(o, v("b")), tidIn(o, v("a"))), tidIn(o, lApp(v("b"), v("a"))),
									tEqTrans(boolTy(), tidIn(o, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))), L.boolOr(tidIn(o, v("b")), L.boolOr(L.natBeq(tApp(thGetTid, v("t")), o), tidIn(o, v("a")))), L.boolOr(tidIn(o, v("b")), tidIn(o, v("a"))), e1, e2), e3)), h[1])
					})
				}), v("om"))
		}))
	G.liveInsert = e.def("RB.ownerLive_insert",
		tPis([]tBnd{{"om", optTy(natTy())}, {"b", ths}, {"t", thTy()}, {"tp", thTy()}, {"c", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(tEq(natTy(), tApp(thGetTid, v("tp")), tApp(thGetTid, v("t"))),
				tApps(G.ownerLive, v("om"), lApp(v("b"), mkCons(thTy(), v("t"), v("a")))),
				tApps(G.ownerLive, v("om"), lApp(v("b"), mkCons(thTy(), v("tp"), mkCons(thTy(), v("c"), v("a"))))))
		}),
		tLams([]tBnd{{"om", optTy(natTy())}, {"b", ths}, {"t", thTy()}, {"tp", thTy()}, {"c", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tLam("heq", tEq(natTy(), tApp(thGetTid, v("tp")), tApp(thGetTid, v("t"))), func(heq proof.Term) proof.Term {
				return tApps(tC("Option.rec", tL0), natTy(),
					tLam("ox", optTy(natTy()), func(ox proof.Term) proof.Term {
						return tArr(tApps(G.ownerLive, ox, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))), tApps(G.ownerLive, ox, lApp(v("b"), mkCons(thTy(), v("tp"), mkCons(thTy(), v("c"), v("a"))))))
					}),
					tLam("_", tTrue(), func(proof.Term) proof.Term { return tTrueIntro() }),
					tLam("o", natTy(), func(o proof.Term) proof.Term {
						return tLam("hl", tEq(boolTy(), tidIn(o, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))), mkBool(true)), func(hl proof.Term) proof.Term {
							h1 := tEqTrans(boolTy(), L.boolOr(tidIn(o, v("b")), L.boolOr(L.natBeq(tApp(thGetTid, v("tp")), o), tidIn(o, v("a")))), tidIn(o, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))), mkBool(true),
								tEqTrans(boolTy(), L.boolOr(tidIn(o, v("b")), L.boolOr(L.natBeq(tApp(thGetTid, v("tp")), o), tidIn(o, v("a")))), L.boolOr(tidIn(o, v("b")), L.boolOr(L.natBeq(tApp(thGetTid, v("t")), o), tidIn(o, v("a")))), tidIn(o, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))),
									tCong(natTy(), boolTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return L.boolOr(tidIn(o, v("b")), L.boolOr(L.natBeq(x, o), tidIn(o, v("a")))) }), tApp(thGetTid, v("tp")), tApp(thGetTid, v("t")), heq),
									tEqSymm(boolTy(), tidIn(o, lApp(v("b"), mkCons(thTy(), v("t"), v("a")))), L.boolOr(tidIn(o, v("b")), L.boolOr(L.natBeq(tApp(thGetTid, v("t")), o), tidIn(o, v("a")))), tApps(G.tidInApp, o, v("b"), mkCons(thTy(), v("t"), v("a"))))), hl)
							orOr := func(x, y, z proof.Term) proof.Term { return L.boolOr(x, L.boolOr(y, z)) }
							bOrT := func(hb, ht, ha proof.Term) proof.Term {
								// x || y = true -> x || (z || y) = true
								return tApps(tC("Bool.rec", tL0),
									tLam("c1", boolTy(), func(c1 proof.Term) proof.Term {
										return tArr(tEq(boolTy(), L.boolOr(hb, L.boolOr(ht, ha)), mkBool(true)), tArr(tEq(boolTy(), hb, c1), tEq(boolTy(), orOr(hb, L.boolOr(ht, L.natBeq(tApp(thGetTid, v("c")), o)), ha), mkBool(true))))
									}),
									tLam("h", tEq(boolTy(), L.boolOr(hb, L.boolOr(ht, ha)), mkBool(true)), func(h proof.Term) proof.Term {
										return tLam("hbF", tEq(boolTy(), hb, mkBool(false)), func(hbF proof.Term) proof.Term {
											hTA := tEqTrans(boolTy(), L.boolOr(ht, ha), L.boolOr(hb, L.boolOr(ht, ha)), mkBool(true),
												tEqSymm(boolTy(), L.boolOr(hb, L.boolOr(ht, ha)), L.boolOr(ht, ha), tCong(boolTy(), boolTy(), tLam("u", boolTy(), func(u proof.Term) proof.Term { return L.boolOr(u, L.boolOr(ht, ha)) }), hb, mkBool(false), hbF)), h)
											hStep := tApps(tC("Bool.rec", tL0),
												tLam("c2", boolTy(), func(c2 proof.Term) proof.Term {
													return tArr(tEq(boolTy(), L.boolOr(ht, ha), mkBool(true)), tArr(tEq(boolTy(), ht, c2), tEq(boolTy(), L.boolOr(L.boolOr(ht, L.natBeq(tApp(thGetTid, v("c")), o)), ha), mkBool(true))))
												}),
												tLam("h2", tEq(boolTy(), L.boolOr(ht, ha), mkBool(true)), func(h2 proof.Term) proof.Term {
													return tLam("htF", tEq(boolTy(), ht, mkBool(false)), func(htF proof.Term) proof.Term {
														haT := tEqTrans(boolTy(), ha, L.boolOr(ht, ha), mkBool(true), tEqSymm(boolTy(), L.boolOr(ht, ha), ha, tCong(boolTy(), boolTy(), tLam("u", boolTy(), func(u proof.Term) proof.Term { return L.boolOr(u, ha) }), ht, mkBool(false), htF)), h2)
														return tApps(tC("Bool.rec", tL0),
															tLam("c3", boolTy(), func(c3 proof.Term) proof.Term { return tEq(boolTy(), L.boolOr(c3, ha), mkBool(true)) }),
															haT, tRefl(boolTy(), mkBool(true)), L.boolOr(ht, L.natBeq(tApp(thGetTid, v("c")), o)))
													})
												}),
												tLam("_", tEq(boolTy(), L.boolOr(ht, ha), mkBool(true)), func(proof.Term) proof.Term {
													return tLam("htT", tEq(boolTy(), ht, mkBool(true)), func(htT proof.Term) proof.Term {
														return tCong(boolTy(), boolTy(), tLam("u", boolTy(), func(u proof.Term) proof.Term { return L.boolOr(L.boolOr(u, L.natBeq(tApp(thGetTid, v("c")), o)), ha) }), ht, mkBool(true), htT)
													})
												}), ht, hTA, tRefl(boolTy(), ht))
											return tEqTrans(boolTy(), orOr(hb, L.boolOr(ht, L.natBeq(tApp(thGetTid, v("c")), o)), ha), L.boolOr(L.boolOr(ht, L.natBeq(tApp(thGetTid, v("c")), o)), ha), mkBool(true),
												tCong(boolTy(), boolTy(), tLam("u", boolTy(), func(u proof.Term) proof.Term { return L.boolOr(u, L.boolOr(L.boolOr(ht, L.natBeq(tApp(thGetTid, v("c")), o)), ha)) }), hb, mkBool(false), hbF), hStep)
										})
									}),
									tLam("_", tEq(boolTy(), L.boolOr(hb, L.boolOr(ht, ha)), mkBool(true)), func(proof.Term) proof.Term {
										return tLam("hbT", tEq(boolTy(), hb, mkBool(true)), func(hbT proof.Term) proof.Term {
											return tCong(boolTy(), boolTy(), tLam("u", boolTy(), func(u proof.Term) proof.Term { return L.boolOr(u, L.boolOr(L.boolOr(ht, L.natBeq(tApp(thGetTid, v("c")), o)), ha)) }), hb, mkBool(true), hbT)
										})
									}), hb, h1, tRefl(boolTy(), hb))
							}
							hMid := bOrT(tidIn(o, v("b")), L.natBeq(tApp(thGetTid, v("tp")), o), tidIn(o, v("a")))
							// Need tidIn o (b ++ tp :: c :: a) = hb || (ht || (hc || ha)), so use assoc on ht||(hc||ha) vs (ht||hc)||ha!
							orAssoc := tApps(tC("Bool.rec", tL0),
								tLam("x", boolTy(), func(x proof.Term) proof.Term {
									return tEq(boolTy(), L.boolOr(x, L.boolOr(L.natBeq(tApp(thGetTid, v("c")), o), tidIn(o, v("a")))), L.boolOr(L.boolOr(x, L.natBeq(tApp(thGetTid, v("c")), o)), tidIn(o, v("a"))))
								}),
								tRefl(boolTy(), L.boolOr(L.natBeq(tApp(thGetTid, v("c")), o), tidIn(o, v("a")))),
								tRefl(boolTy(), mkBool(true)), L.natBeq(tApp(thGetTid, v("tp")), o))
							return tEqTrans(boolTy(), tidIn(o, lApp(v("b"), mkCons(thTy(), v("tp"), mkCons(thTy(), v("c"), v("a"))))),
								L.boolOr(tidIn(o, v("b")), L.boolOr(L.boolOr(L.natBeq(tApp(thGetTid, v("tp")), o), L.natBeq(tApp(thGetTid, v("c")), o)), tidIn(o, v("a")))), mkBool(true),
								tEqTrans(boolTy(), tidIn(o, lApp(v("b"), mkCons(thTy(), v("tp"), mkCons(thTy(), v("c"), v("a"))))),
									L.boolOr(tidIn(o, v("b")), L.boolOr(L.natBeq(tApp(thGetTid, v("tp")), o), L.boolOr(L.natBeq(tApp(thGetTid, v("c")), o), tidIn(o, v("a"))))),
									L.boolOr(tidIn(o, v("b")), L.boolOr(L.boolOr(L.natBeq(tApp(thGetTid, v("tp")), o), L.natBeq(tApp(thGetTid, v("c")), o)), tidIn(o, v("a")))),
									tApps(G.tidInApp, o, v("b"), mkCons(thTy(), v("tp"), mkCons(thTy(), v("c"), v("a")))),
									tCong(boolTy(), boolTy(), tLam("u", boolTy(), func(u proof.Term) proof.Term { return L.boolOr(tidIn(o, v("b")), u) }),
										L.boolOr(L.natBeq(tApp(thGetTid, v("tp")), o), L.boolOr(L.natBeq(tApp(thGetTid, v("c")), o), tidIn(o, v("a")))),
										L.boolOr(L.boolOr(L.natBeq(tApp(thGetTid, v("tp")), o), L.natBeq(tApp(thGetTid, v("c")), o)), tidIn(o, v("a"))), orAssoc)),
								hMid)
						})
					}), v("om"))
			})
		}))

	// ---- Pre-spawn access invariant (for MainPre) ----
	or4 := func(a, b, c, d proof.Term) proof.Term { return tOr(a, tOr(b, tOr(c, d))) }
	G.preAccOK = e.def("RB.PreAccOK", tArrs(vcTy(), accTy(), tProp),
		tLams([]tBnd{{"vc", vcTy()}, {"a", accTy()}}, func(v func(string) proof.Term) proof.Term {
			return tApps(tC("CoreGo.Access.rec", tL1), tLam("_", accTy(), func(proof.Term) proof.Term { return tProp }),
				tLams([]tBnd{{"tid", natTy()}, {"addr", natTy()}, {"k", akTy}, {"tm", natTy()}}, func(w func(string) proof.Term) proof.Term {
					return tAnd(tAnd(tEq(natTy(), w("tid"), L.nat0), L.natLe(w("tm"), L.vcGet(v("vc"), L.nat0))),
						or4(tEq(natTy(), w("addr"), L.nat1), tEq(natTy(), w("addr"), L.nat2), tEq(natTy(), w("addr"), L.nat3), tEq(natTy(), w("addr"), L.nat4)))
				}), v("a"))
		}))
	G.allPreAcc = e.def("RB.AllPreAccOK", tArrs(vcTy(), listTy(accTy()), tProp),
		tLams([]tBnd{{"vc", vcTy()}, {"ps", listTy(accTy())}}, func(v func(string) proof.Term) proof.Term {
			return tApps(tC("List.rec", tL1), accTy(), tLam("_", listTy(accTy()), func(proof.Term) proof.Term { return tProp }),
				tTrue(),
				tLam("h", accTy(), func(h proof.Term) proof.Term {
					return tLam("_", listTy(accTy()), func(proof.Term) proof.Term {
						return tLam("ih", tProp, func(ih proof.Term) proof.Term { return tAnd(tApps(G.preAccOK, v("vc"), h), ih) })
					})
				}), v("ps"))
		}))
	G.preAccTick = e.def("RB.preAcc_tick",
		tPis([]tBnd{{"vc", vcTy()}, {"ps", listTy(accTy())}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(G.allPreAcc, v("vc"), v("ps")), tApps(G.allPreAcc, L.vcTick(v("vc"), L.nat0), v("ps")))
		}),
		tLams([]tBnd{{"vc", vcTy()}, {"ps", listTy(accTy())}}, func(v func(string) proof.Term) proof.Term {
			mot := tLam("xs", listTy(accTy()), func(xs proof.Term) proof.Term {
				return tArr(tApps(G.allPreAcc, v("vc"), xs), tApps(G.allPreAcc, L.vcTick(v("vc"), L.nat0), xs))
			})
			base := tLam("_", tTrue(), func(proof.Term) proof.Term { return tTrueIntro() })
			step := tLam("h", accTy(), func(h proof.Term) proof.Term {
				return tLam("rest", listTy(accTy()), func(rest proof.Term) proof.Term {
					return tLam("ih", tArr(tApps(G.allPreAcc, v("vc"), rest), tApps(G.allPreAcc, L.vcTick(v("vc"), L.nat0), rest)), func(ih proof.Term) proof.Term {
						return tLam("ha", tAnd(tApps(G.preAccOK, v("vc"), h), tApps(G.allPreAcc, v("vc"), rest)), func(ha proof.Term) proof.Term {
							hh := tApps(tC("CoreGo.Access.rec", tL0),
								tLam("x", accTy(), func(x proof.Term) proof.Term { return tArr(tApps(G.preAccOK, v("vc"), x), tApps(G.preAccOK, L.vcTick(v("vc"), L.nat0), x)) }),
								tLams([]tBnd{{"tid", natTy()}, {"addr", natTy()}, {"k", akTy}, {"tm", natTy()}}, func(w func(string) proof.Term) proof.Term {
									aOr := or4(tEq(natTy(), w("addr"), L.nat1), tEq(natTy(), w("addr"), L.nat2), tEq(natTy(), w("addr"), L.nat3), tEq(natTy(), w("addr"), L.nat4))
									return tLam("hp", tAnd(tAnd(tEq(natTy(), w("tid"), L.nat0), L.natLe(w("tm"), L.vcGet(v("vc"), L.nat0))), aOr), func(hp proof.Term) proof.Term {
										h1 := tAndL(tAnd(tEq(natTy(), w("tid"), L.nat0), L.natLe(w("tm"), L.vcGet(v("vc"), L.nat0))), aOr, hp)
										h2 := tAndR(tAnd(tEq(natTy(), w("tid"), L.nat0), L.natLe(w("tm"), L.vcGet(v("vc"), L.nat0))), aOr, hp)
										ht0 := tAndL(tEq(natTy(), w("tid"), L.nat0), L.natLe(w("tm"), L.vcGet(v("vc"), L.nat0)), h1)
										htm := tAndR(tEq(natTy(), w("tid"), L.nat0), L.natLe(w("tm"), L.vcGet(v("vc"), L.nat0)), h1)
										htm2 := tApps(L.natLeTrans, w("tm"), L.vcGet(v("vc"), L.nat0), L.vcGet(L.vcTick(v("vc"), L.nat0), L.nat0), htm, tApps(L.vcGetTickGe, v("vc"), L.nat0, L.nat0))
										return tAndI(tAnd(tEq(natTy(), w("tid"), L.nat0), L.natLe(w("tm"), L.vcGet(L.vcTick(v("vc"), L.nat0), L.nat0))), aOr,
											tAndI(tEq(natTy(), w("tid"), L.nat0), L.natLe(w("tm"), L.vcGet(L.vcTick(v("vc"), L.nat0), L.nat0)), ht0, htm2), h2)
									})
								}), h, tAndL(tApps(G.preAccOK, v("vc"), h), tApps(G.allPreAcc, v("vc"), rest), ha))
							return tAndI(tApps(G.preAccOK, L.vcTick(v("vc"), L.nat0), h), tApps(G.allPreAcc, L.vcTick(v("vc"), L.nat0), rest),
								hh, tApp(ih, tAndR(tApps(G.preAccOK, v("vc"), h), tApps(G.allPreAcc, v("vc"), rest), ha)))
						})
					})
				})
			})
			return tApps(tC("List.rec", tL0), accTy(), mot, base, step, v("ps"))
		}))
	G.preToPost = e.def("RB.preAcc_to_post",
		tPis([]tBnd{{"vc", vcTy()}, {"ps", listTy(accTy())}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(G.allPreAcc, v("vc"), v("ps")), tApps(L.allAccOK, L.vcGet(v("vc"), L.nat0), L.emptyVC, v("ps")))
		}),
		tLams([]tBnd{{"vc", vcTy()}, {"ps", listTy(accTy())}}, func(v func(string) proof.Term) proof.Term {
			tS := L.vcGet(v("vc"), L.nat0)
			mot := tLam("xs", listTy(accTy()), func(xs proof.Term) proof.Term {
				return tArr(tApps(G.allPreAcc, v("vc"), xs), tApps(L.allAccOK, tS, L.emptyVC, xs))
			})
			base := tLam("_", tTrue(), func(proof.Term) proof.Term { return tTrueIntro() })
			step := tLam("h", accTy(), func(h proof.Term) proof.Term {
				return tLam("rest", listTy(accTy()), func(rest proof.Term) proof.Term {
					return tLam("ih", tArr(tApps(G.allPreAcc, v("vc"), rest), tApps(L.allAccOK, tS, L.emptyVC, rest)), func(ih proof.Term) proof.Term {
						return tLam("ha", tAnd(tApps(G.preAccOK, v("vc"), h), tApps(G.allPreAcc, v("vc"), rest)), func(ha proof.Term) proof.Term {
							hh := tApps(tC("CoreGo.Access.rec", tL0),
								tLam("x", accTy(), func(x proof.Term) proof.Term { return tArr(tApps(G.preAccOK, v("vc"), x), tApps(L.accOK, tS, L.emptyVC, x)) }),
								tLams([]tBnd{{"tid", natTy()}, {"addr", natTy()}, {"k", akTy}, {"tm", natTy()}}, func(w func(string) proof.Term) proof.Term {
									isR := tEq(akTy, w("k"), tC("CoreGo.AccessKind.read"))
									pre := tAnd(tEq(natTy(), w("tid"), L.nat0), L.natLe(w("tm"), tS))
									p0 := tAnd(tEq(natTy(), w("addr"), L.nat0), isR)
									p1 := tAnd(tEq(natTy(), w("addr"), L.nat1), tOr(isR, pre))
									p5 := tAnd(tEq(natTy(), w("addr"), L.nat5), isR)
									pd := tAnd(tApp(L.isDataAddr, w("addr")), tOr(pre, L.natLe(w("tm"), L.vcGet(L.emptyVC, w("tid")))))
									r5d := tOr(p5, pd)
									r15d := tOr(p1, r5d)
									aOr := or4(tEq(natTy(), w("addr"), L.nat1), tEq(natTy(), w("addr"), L.nat2), tEq(natTy(), w("addr"), L.nat3), tEq(natTy(), w("addr"), L.nat4))
									return tLam("hp", tAnd(pre, aOr), func(hp proof.Term) proof.Term {
										hpr := tAndL(pre, aOr, hp)
										hao := tAndR(pre, aOr, hp)
										inData := func(j int, eq proof.Term) proof.Term {
											ds := []proof.Term{L.nat2, L.nat3, L.nat4, L.nat6, L.nat7, L.nat8, L.nat9}
											var b func(i int) proof.Term
											b = func(i int) proof.Term {
												if i == len(ds)-1 {
													return eq
												}
												r := ds[i+1:]
												ps := make([]proof.Term, len(r))
												for m := range r {
													ps[m] = tEq(natTy(), w("addr"), r[m])
												}
												rest := ps[len(ps)-1]
												for m := len(ps) - 2; m >= 0; m-- {
													rest = tOr(ps[m], rest)
												}
												if i == j {
													return tOrInl(tEq(natTy(), w("addr"), ds[i]), rest, eq)
												}
												return tOrInr(tEq(natTy(), w("addr"), ds[i]), rest, b(i+1))
											}
											return tOrInr(p0, r15d, tOrInr(p1, r5d, tOrInr(p5, pd,
												tAndI(tApp(L.isDataAddr, w("addr")), tOr(pre, L.natLe(w("tm"), L.vcGet(L.emptyVC, w("tid")))), b(0), tOrInl(pre, L.natLe(w("tm"), L.vcGet(L.emptyVC, w("tid"))), hpr)))))
										}
										r34 := tOr(tEq(natTy(), w("addr"), L.nat3), tEq(natTy(), w("addr"), L.nat4))
										r234 := tOr(tEq(natTy(), w("addr"), L.nat2), r34)
										return tOrRec(tEq(natTy(), w("addr"), L.nat1), r234, tOr(p0, r15d),
											tLam("h1", tEq(natTy(), w("addr"), L.nat1), func(h1 proof.Term) proof.Term {
												return tOrInr(p0, r15d, tOrInl(p1, r5d, tAndI(tEq(natTy(), w("addr"), L.nat1), tOr(isR, pre), h1, tOrInr(isR, pre, hpr))))
											}),
											tLam("h234", r234, func(h234 proof.Term) proof.Term {
												return tOrRec(tEq(natTy(), w("addr"), L.nat2), r34, tOr(p0, r15d),
													tLam("h2", tEq(natTy(), w("addr"), L.nat2), func(h2 proof.Term) proof.Term { return inData(0, h2) }),
													tLam("h34", r34, func(h34 proof.Term) proof.Term {
														return tOrRec(tEq(natTy(), w("addr"), L.nat3), tEq(natTy(), w("addr"), L.nat4), tOr(p0, r15d),
															tLam("h3", tEq(natTy(), w("addr"), L.nat3), func(h3 proof.Term) proof.Term { return inData(1, h3) }),
															tLam("h4", tEq(natTy(), w("addr"), L.nat4), func(h4 proof.Term) proof.Term { return inData(2, h4) }), h34)
													}), h234)
											}), hao)
									})
								}), h, tAndL(tApps(G.preAccOK, v("vc"), h), tApps(G.allPreAcc, v("vc"), rest), ha))
							return tAndI(tApps(L.accOK, tS, L.emptyVC, h), tApps(L.allAccOK, tS, L.emptyVC, rest),
								hh, tApp(ih, tAndR(tApps(G.preAccOK, v("vc"), h), tApps(G.allPreAcc, v("vc"), rest), ha)))
						})
					})
				})
			})
			return tApps(tC("List.rec", tL0), accTy(), mot, base, step, v("ps"))
		}))

	// ---- DRF corollaries ----
	G.noRaceImm = e.def("RB.no_race_imm",
		tPis([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tS", natTy()}, {"muVC", vcTy()}, {"tid", natTy()}, {"addr", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(tApps(L.allAccOK, v("tS"), v("muVC"), v("ps")), L.natLe(v("tS"), L.vcGet(v("vc"), L.nat0)), tApp(L.isImmAddr, v("addr")),
				tPis([]tBnd{{"vcx", vcTy()}, {"tm", natTy()}, {"res", boolTy()}}, func(w func(string) proof.Term) proof.Term {
					return tArr(L.vcLess(v("vc"), w("vcx")),
						tArr(tApps(tC("CoreGo.HasRaceEq"), v("ps"), w("vcx"), mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.read"), w("tm")), w("res")),
							tEq(boolTy(), w("res"), mkBool(false))))
				}))
		}),
		tLams([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tS", natTy()}, {"muVC", vcTy()}, {"tid", natTy()}, {"addr", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{tApps(L.allAccOK, v("tS"), v("muVC"), v("ps")), L.natLe(v("tS"), L.vcGet(v("vc"), L.nat0)), tApp(L.isImmAddr, v("addr"))}, func(h []proof.Term) proof.Term {
				return tLams([]tBnd{{"vcx", vcTy()}, {"tm", natTy()}, {"res", boolTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{L.vcLess(v("vc"), w("vcx")), tApps(tC("CoreGo.HasRaceEq"), v("ps"), w("vcx"), mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.read"), w("tm")), w("res"))}, func(hw []proof.Term) proof.Term {
						hsp := tApps(L.vcGetGeSpawn, v("vc"), w("vcx"), v("tS"), h[1], hw[0])
						curOK := tOrInl(tAnd(tApp(L.isImmAddr, v("addr")), tEq(akTy, tC("CoreGo.AccessKind.read"), tC("CoreGo.AccessKind.read"))),
							tAnd(tApp(L.isDataAddr, v("addr")), L.vcLess(v("muVC"), w("vcx"))),
							tAndI(tApp(L.isImmAddr, v("addr")), tEq(akTy, tC("CoreGo.AccessKind.read"), tC("CoreGo.AccessKind.read")), h[2], tRefl(akTy, tC("CoreGo.AccessKind.read"))))
						return tApps(L.hasRaceFalse, v("tS"), v("muVC"), v("ps"), w("vcx"), v("tid"), v("addr"), tC("CoreGo.AccessKind.read"), w("tm"), w("res"), h[0], hsp, curOK, hw[1])
					})
				})
			})
		}))
	G.noRaceData = e.def("RB.no_race_data",
		tPis([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tS", natTy()}, {"muVC", vcTy()}, {"tid", natTy()}, {"addr", natTy()}, {"k", akTy}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(tApps(L.allAccOK, v("tS"), v("muVC"), v("ps")), L.natLe(v("tS"), L.vcGet(v("vc"), L.nat0)), L.vcLess(v("muVC"), v("vc")), tApp(L.isDataAddr, v("addr")),
				tPis([]tBnd{{"vcx", vcTy()}, {"tm", natTy()}, {"res", boolTy()}}, func(w func(string) proof.Term) proof.Term {
					return tArr(L.vcLess(v("vc"), w("vcx")),
						tArr(tApps(tC("CoreGo.HasRaceEq"), v("ps"), w("vcx"), mkAcc(v("tid"), v("addr"), v("k"), w("tm")), w("res")),
							tEq(boolTy(), w("res"), mkBool(false))))
				}))
		}),
		tLams([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tS", natTy()}, {"muVC", vcTy()}, {"tid", natTy()}, {"addr", natTy()}, {"k", akTy}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{tApps(L.allAccOK, v("tS"), v("muVC"), v("ps")), L.natLe(v("tS"), L.vcGet(v("vc"), L.nat0)), L.vcLess(v("muVC"), v("vc")), tApp(L.isDataAddr, v("addr"))}, func(h []proof.Term) proof.Term {
				return tLams([]tBnd{{"vcx", vcTy()}, {"tm", natTy()}, {"res", boolTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{L.vcLess(v("vc"), w("vcx")), tApps(tC("CoreGo.HasRaceEq"), v("ps"), w("vcx"), mkAcc(v("tid"), v("addr"), v("k"), w("tm")), w("res"))}, func(hw []proof.Term) proof.Term {
						hsp := tApps(L.vcGetGeSpawn, v("vc"), w("vcx"), v("tS"), h[1], hw[0])
						hmu := tApps(L.vcLessTrans, v("muVC"), v("vc"), w("vcx"), h[2], hw[0])
						curOK := tOrInr(tAnd(tApp(L.isImmAddr, v("addr")), tEq(akTy, v("k"), tC("CoreGo.AccessKind.read"))),
							tAnd(tApp(L.isDataAddr, v("addr")), L.vcLess(v("muVC"), w("vcx"))),
							tAndI(tApp(L.isDataAddr, v("addr")), L.vcLess(v("muVC"), w("vcx")), h[3], hmu))
						return tApps(L.hasRaceFalse, v("tS"), v("muVC"), v("ps"), w("vcx"), v("tid"), v("addr"), v("k"), w("tm"), w("res"), h[0], hsp, curOK, hw[1])
					})
				})
			})
		}))

	// ---- Unused fields left nil safely (assigned in state proof if needed) ----
	_ = I
	return G
}
