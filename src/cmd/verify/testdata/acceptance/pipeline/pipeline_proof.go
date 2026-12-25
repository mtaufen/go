//go:build verify

package pipeline

import (
	"fmt"
	"strings"

	"github.com/mtaufen/go-verify/proof"
)

// ProofVerifyPipelineDelivers constructs a genuine, zero-DeclAxiom,
// kernel-checked DTT proof term for VerifyPipelineDelivers under WeakFair.
//
// Proof structure (zero DeclAxiom, only Lean's 3 standard foundations):
//  1. Concrete target program alias T.P := <__target_program>, entryId = 5.
//  2. Generic list-split, Nat order, Chan*/Eval*/GoMatch/HasExprRace lemmas,
//     and channel buffer invariant:
//       P.ChanOK s r cl buf := P.ChanBuf s r buf ∧ s ≤ 3 ∧ (cl = true → s = 3)
//     where P.ChanBuf asserts s - r ∈ {0, 1, 2} with exact list shapes
//     [], [e0], [e0, e1].
//  3. Modular, non-Cartesian-product state predicates generated directly from
//     the lowered AST of funcs 3 (consumer), 4 (producer), 5 (entry):
//       - P.Pre_i  (main before spawning producer; single thread tid=0)
//       - P.M_i    (main after spawning producer; parametrized by recvd r)
//       - P.P_i    (producer; arbitrary fresh tid, parametrized by sent s, cl)
//     with per-state StepInv preservation and progress witnesses.
//  4. Acyclic ranking measure rank strictly decreasing on every SysStep, plus
//     deadlock-freedom (main blocked at recvOk ⇒ buf=[]∧¬cl ⇒ prod can send
//     or close; prod blocked at send ⇒ len buf=2 ⇒ main can recvOk).
//  5. WeakFair induction P.wf_term (Live.EM + Nat.rec on rank) establishing
//     ∃ n g, tr n = SysConfig.terminated g.
func ProofVerifyPipelineDelivers(b *proof.Builder) error {
	pTerm, err := b.TargetProgram()
	if err != nil {
		return err
	}
	entryID, err := b.EntryFuncID("VerifyPipelineDelivers")
	if err != nil {
		return err
	}
	prop, err := b.ObligationProp("VerifyPipelineDelivers")
	if err != nil {
		return err
	}
	e := &tEnv{b: b}
	initTinyLogic(e)
	return e.runPipeline(pTerm, entryID, prop)
}

func (e *tEnv) runPipeline(pTerm proof.Term, entryID int, prop proof.Term) error {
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
	}()
	tAliasEnv = e

	p := e.def("T.P", progTy(), rewriteBVs(pTerm))
	e.buildBaseLib()
	e.buildStepInv()

	// =========================================================================
	// Generic helpers: Nat order, List.append splitting, Chan/VC/Eval witnesses
	// =========================================================================
	natAdd := func(a, b proof.Term) proof.Term { return tApps(tC("Nat.add"), a, b) }
	natLe := func(a, b proof.Term) proof.Term { return tApps(tC("Nat.le"), a, b) }
	natLt := func(a, b proof.Term) proof.Term { return natLe(tApp(tC("Nat.succ"), a), b) }
	nat0, nat1, nat2, nat3 := mkNat(0), mkNat(1), mkNat(2), mkNat(3)

	natLeRefl := func(n proof.Term) proof.Term { return tApp(tC("Nat.le.refl"), n) }
	natLeStep := func(n, m, h proof.Term) proof.Term { return tApps(tC("Nat.le.step"), n, m, h) }
	natAddLeL := e.def("P.nat_add_le_l",
		tPis([]tBnd{{"i", natTy()}, {"m", natTy()}}, func(v func(string) proof.Term) proof.Term { return natLe(v("i"), natAdd(v("m"), v("i"))) }),
		tLams([]tBnd{{"i", natTy()}, {"m", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tApps(tC("Nat.rec", tL0),
				tLam("x", natTy(), func(x proof.Term) proof.Term { return natLe(v("i"), natAdd(x, v("i"))) }),
				natLeRefl(v("i")),
				tLam("x", natTy(), func(x proof.Term) proof.Term {
					return tLam("ih", natLe(v("i"), natAdd(x, v("i"))), func(ih proof.Term) proof.Term { return natLeStep(v("i"), natAdd(x, v("i")), ih) })
				}), v("m"))
		}))
	natLeOfAdd := e.def("P.nat_le_of_add",
		tPis([]tBnd{{"a", natTy()}, {"d", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(natTy(), natAdd(v("d"), v("a")), v("b")), natLe(v("a"), v("b")))
		}),
		tLams([]tBnd{{"a", natTy()}, {"d", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", tEq(natTy(), natAdd(v("d"), v("a")), v("b")), func(h proof.Term) proof.Term {
				return tEqSubst(natTy(), natAdd(v("d"), v("a")), v("b"), func(x proof.Term) proof.Term { return natLe(v("a"), x) }, tApps(natAddLeL, v("a"), v("d")), h)
			})
		}))
	natLeConcrete := func(a, b int) proof.Term {
		if a == b {
			return natLeRefl(mkNat(a))
		}
		return tApps(natLeOfAdd, mkNat(a), mkNat(b-a), mkNat(b), tRefl(natTy(), mkNat(b)))
	}
	natLtConcrete := func(a, b int) proof.Term { return natLeConcrete(a+1, b) }

	natLeTrans := e.def("P.nat_le_trans",
		tPis([]tBnd{{"a", natTy()}, {"b", natTy()}, {"c", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(natLe(v("a"), v("b")), tArr(natLe(v("b"), v("c")), natLe(v("a"), v("c"))))
		}),
		tLams([]tBnd{{"a", natTy()}, {"b", natTy()}, {"c", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hab", natLe(v("a"), v("b")), func(hab proof.Term) proof.Term {
				return tLam("hbc", natLe(v("b"), v("c")), func(hbc proof.Term) proof.Term {
					mot := tLam("x", natTy(), func(x proof.Term) proof.Term {
						return tLam("_", natLe(v("b"), x), func(proof.Term) proof.Term { return natLe(v("a"), x) })
					})
					return tApps(tC("Nat.le.rec"), v("b"), mot, hab,
						tLam("x", natTy(), func(x proof.Term) proof.Term {
							return tLam("_", natLe(v("b"), x), func(proof.Term) proof.Term {
								return tLam("ih", natLe(v("a"), x), func(ih proof.Term) proof.Term { return natLeStep(v("a"), x, ih) })
							})
						}), v("c"), hbc)
				})
			})
		}))
	natPredLe := e.def("P.nat_pred_le",
		tPis([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(natLt(v("a"), v("b")), natLe(v("a"), v("b")))
		}),
		tLams([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", natLt(v("a"), v("b")), func(h proof.Term) proof.Term {
				return tApps(natLeTrans, v("a"), tApp(tC("Nat.succ"), v("a")), v("b"), natLeStep(v("a"), v("a"), natLeRefl(v("a"))), h)
			})
		}))
	natAddZeroR := e.def("P.nat_add_zero_r",
		tPi("n", natTy(), func(n proof.Term) proof.Term { return tEq(natTy(), natAdd(n, nat0), n) }),
		tLam("n", natTy(), func(n proof.Term) proof.Term {
			mot := tLam("x", natTy(), func(x proof.Term) proof.Term { return tEq(natTy(), natAdd(x, nat0), x) })
			return tApps(tC("Nat.rec", tL0), mot, tRefl(natTy(), nat0),
				tLam("x", natTy(), func(x proof.Term) proof.Term {
					return tLam("ih", tApp(mot, x), func(ih proof.Term) proof.Term {
						return tCong(natTy(), natTy(), tC("Nat.succ"), natAdd(x, nat0), x, ih)
					})
				}), n)
		}))
	natAddSuccR := e.def("P.nat_add_succ_r",
		tPis([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tEq(natTy(), natAdd(v("a"), tApp(tC("Nat.succ"), v("b"))), tApp(tC("Nat.succ"), natAdd(v("a"), v("b"))))
		}),
		tLams([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			mot := tLam("x", natTy(), func(x proof.Term) proof.Term {
				return tEq(natTy(), natAdd(x, tApp(tC("Nat.succ"), v("b"))), tApp(tC("Nat.succ"), natAdd(x, v("b"))))
			})
			return tApps(tC("Nat.rec", tL0), mot, tRefl(natTy(), tApp(tC("Nat.succ"), v("b"))),
				tLam("x", natTy(), func(x proof.Term) proof.Term {
					return tLam("ih", tApp(mot, x), func(ih proof.Term) proof.Term {
						return tCong(natTy(), natTy(), tC("Nat.succ"), natAdd(x, tApp(tC("Nat.succ"), v("b"))), tApp(tC("Nat.succ"), natAdd(x, v("b"))), ih)
					})
				}), v("a"))
		}))
	natAddComm := e.def("P.nat_add_comm",
		tPis([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tEq(natTy(), natAdd(v("a"), v("b")), natAdd(v("b"), v("a")))
		}),
		tLams([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			base := tEqSymm(natTy(), natAdd(v("b"), nat0), v("b"), tApp(natAddZeroR, v("b")))
			mot := tLam("x", natTy(), func(x proof.Term) proof.Term { return tEq(natTy(), natAdd(x, v("b")), natAdd(v("b"), x)) })
			step := tLam("x", natTy(), func(x proof.Term) proof.Term {
				return tLam("ih", tApp(mot, x), func(ih proof.Term) proof.Term {
					return tEqTrans(natTy(), tApp(tC("Nat.succ"), natAdd(x, v("b"))), tApp(tC("Nat.succ"), natAdd(v("b"), x)), natAdd(v("b"), tApp(tC("Nat.succ"), x)),
						tCong(natTy(), natTy(), tC("Nat.succ"), natAdd(x, v("b")), natAdd(v("b"), x), ih),
						tEqSymm(natTy(), natAdd(v("b"), tApp(tC("Nat.succ"), x)), tApp(tC("Nat.succ"), natAdd(v("b"), x)), tApps(natAddSuccR, v("b"), x)))
				})
			})
			return tApps(tC("Nat.rec", tL0), mot, base, step, v("a"))
		}))
	natAddLe := e.def("P.nat_le_add_r",
		tPis([]tBnd{{"a", natTy()}, {"b", natTy()}, {"c", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(natLe(v("a"), v("b")), natLe(natAdd(v("a"), v("c")), natAdd(v("b"), v("c"))))
		}),
		tLams([]tBnd{{"a", natTy()}, {"b", natTy()}, {"c", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", natLe(v("a"), v("b")), func(h proof.Term) proof.Term {
				mot := tLam("x", natTy(), func(x proof.Term) proof.Term { return natLe(natAdd(x, v("a")), natAdd(x, v("b"))) })
				step := tLam("x", natTy(), func(x proof.Term) proof.Term {
					return tLam("ih", tApp(mot, x), func(ih proof.Term) proof.Term {
						smot := tLam("w", natTy(), func(w proof.Term) proof.Term {
							return tLam("_", natLe(natAdd(x, v("a")), w), func(proof.Term) proof.Term {
								return natLe(tApp(tC("Nat.succ"), natAdd(x, v("a"))), tApp(tC("Nat.succ"), w))
							})
						})
						return tApps(tC("Nat.le.rec"), natAdd(x, v("a")), smot,
							natLeRefl(tApp(tC("Nat.succ"), natAdd(x, v("a")))),
							tLam("w", natTy(), func(w proof.Term) proof.Term {
								return tLam("hw", natLe(natAdd(x, v("a")), w), func(hw proof.Term) proof.Term {
									return tLam("sih", tApps(smot, w, hw), func(sih proof.Term) proof.Term {
										return natLeStep(tApp(tC("Nat.succ"), natAdd(x, v("a"))), tApp(tC("Nat.succ"), w), sih)
									})
								})
							}), natAdd(x, v("b")), ih)
					})
				})
				hl := tApps(tC("Nat.rec", tL0), mot, h, step, v("c"))
				h1 := tEqSubst(natTy(), natAdd(v("c"), v("a")), natAdd(v("a"), v("c")),
					func(x proof.Term) proof.Term { return natLe(x, natAdd(v("c"), v("b"))) }, hl, tApps(natAddComm, v("c"), v("a")))
				return tEqSubst(natTy(), natAdd(v("c"), v("b")), natAdd(v("b"), v("c")),
					func(x proof.Term) proof.Term { return natLe(natAdd(v("a"), v("c")), x) }, h1, tApps(natAddComm, v("c"), v("b")))
			})
		}))
	natNotSuccLe0 := e.def("P.not_succ_le_zero",
		tPi("n", natTy(), func(n proof.Term) proof.Term { return tNot(natLt(n, nat0)) }),
		tLam("n", natTy(), func(n proof.Term) proof.Term {
			return tLam("h", natLt(n, nat0), func(h proof.Term) proof.Term {
				isPos := func(x proof.Term) proof.Term {
					return tApps(tC("Nat.rec", tL1), tLam("_", natTy(), func(proof.Term) proof.Term { return tProp }),
						tFalse(),
						tLam("_", natTy(), func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tTrue() }) }), x)
				}
				return tApps(tC("Nat.le.rec"), tApp(tC("Nat.succ"), n),
					tLam("x", natTy(), func(x proof.Term) proof.Term {
						return tLam("_", natLe(tApp(tC("Nat.succ"), n), x), func(proof.Term) proof.Term { return isPos(x) })
					}), tTrueIntro(),
					tLam("x", natTy(), func(x proof.Term) proof.Term {
						return tLam("_", natLe(tApp(tC("Nat.succ"), n), x), func(proof.Term) proof.Term {
							return tLam("_", isPos(x), func(proof.Term) proof.Term { return tTrueIntro() })
						})
					}), nat0, h)
			})
		}))
	natSuccLePred := e.def("P.nat_le_of_succ_le_succ",
		tPis([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(natLe(tApp(tC("Nat.succ"), v("a")), tApp(tC("Nat.succ"), v("b"))), natLe(v("a"), v("b")))
		}),
		tLams([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			predN := func(x proof.Term) proof.Term {
				return tApps(tC("Nat.rec", tL1), tLam("_", natTy(), func(proof.Term) proof.Term { return natTy() }),
					nat0, tLam("k", natTy(), func(k proof.Term) proof.Term { return tLam("_", natTy(), func(proof.Term) proof.Term { return k }) }), x)
			}
			return tLam("h", natLe(tApp(tC("Nat.succ"), v("a")), tApp(tC("Nat.succ"), v("b"))), func(h proof.Term) proof.Term {
				mot := tLam("x", natTy(), func(x proof.Term) proof.Term {
					return tLam("_", natLe(tApp(tC("Nat.succ"), v("a")), x), func(proof.Term) proof.Term { return natLe(v("a"), predN(x)) })
				})
				step := tLam("x", natTy(), func(x proof.Term) proof.Term {
					return tLam("hx", natLe(tApp(tC("Nat.succ"), v("a")), x), func(hx proof.Term) proof.Term {
						return tLam("ih", natLe(v("a"), predN(x)), func(ih proof.Term) proof.Term {
							// Need a <= x (since predN (S x) = x). Use hx and natPredLe!
							return tApps(natPredLe, v("a"), x, hx)
						})
					})
				})
				return tApps(tC("Nat.le.rec"), tApp(tC("Nat.succ"), v("a")), mot, natLeRefl(v("a")), step, tApp(tC("Nat.succ"), v("b")), h)
			})
		}))
	natLtIrrefl := e.def("P.nat_lt_irrefl",
		tPi("n", natTy(), func(n proof.Term) proof.Term { return tNot(natLt(n, n)) }),
		tLam("n", natTy(), func(n proof.Term) proof.Term {
			mot := tLam("k", natTy(), func(k proof.Term) proof.Term { return tNot(natLt(k, k)) })
			base := tApp(natNotSuccLe0, nat0)
			step := tLam("k", natTy(), func(k proof.Term) proof.Term {
				return tLam("ih", tNot(natLt(k, k)), func(ih proof.Term) proof.Term {
					return tLam("h", natLt(tApp(tC("Nat.succ"), k), tApp(tC("Nat.succ"), k)), func(h proof.Term) proof.Term {
						return tApp(ih, tApps(natSuccLePred, tApp(tC("Nat.succ"), k), k, h))
					})
				})
			})
			return tApps(tC("Nat.rec", tL0), mot, base, step, n)
		}))
	natLtImpliesNe := func(ty, a, b, rankFn, hlt proof.Term) proof.Term {
		return tLam("heq", tEq(ty, a, b), func(heq proof.Term) proof.Term {
			h := tEqSubst(ty, a, b, func(x proof.Term) proof.Term { return natLt(tApp(rankFn, x), tApp(rankFn, a)) }, hlt, heq)
			return tApp(tApp(natLtIrrefl, tApp(rankFn, a)), h)
		})
	}
	natSuccAdd := e.def("P.nat_succ_add",
		tPis([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tEq(natTy(), natAdd(tApp(tC("Nat.succ"), v("a")), v("b")), tApp(tC("Nat.succ"), natAdd(v("a"), v("b"))))
		}),
		tLams([]tBnd{{"a", natTy()}, {"b", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tRefl(natTy(), tApp(tC("Nat.succ"), natAdd(v("a"), v("b"))))
		}))
	natAddLtR := func(a, b, c, h proof.Term) proof.Term {
		// a < b -> c + a < c + b
		h1 := tApps(natAddLe, tApp(tC("Nat.succ"), a), b, c, h)
		h2 := tEqSubst(natTy(), natAdd(tApp(tC("Nat.succ"), a), c), tApp(tC("Nat.succ"), natAdd(a, c)),
			func(x proof.Term) proof.Term { return natLe(x, natAdd(b, c)) }, h1, tApps(natSuccAdd, a, c))
		h3 := tEqSubst(natTy(), natAdd(a, c), natAdd(c, a),
			func(x proof.Term) proof.Term { return natLe(tApp(tC("Nat.succ"), x), natAdd(b, c)) }, h2, tApps(natAddComm, a, c))
		return tEqSubst(natTy(), natAdd(b, c), natAdd(c, b),
			func(x proof.Term) proof.Term { return natLe(tApp(tC("Nat.succ"), natAdd(c, a)), x) }, h3, tApps(natAddComm, b, c))
	}
	natAddLtL := func(a, b, c, h proof.Term) proof.Term {
		h1 := tApps(natAddLe, tApp(tC("Nat.succ"), a), b, c, h)
		return tEqSubst(natTy(), natAdd(tApp(tC("Nat.succ"), a), c), tApp(tC("Nat.succ"), natAdd(a, c)),
			func(x proof.Term) proof.Term { return natLe(x, natAdd(b, c)) }, h1, tApps(natSuccAdd, a, c))
	}
	_ = natAddLtR
	_ = natAddLtL
	_ = natLtImpliesNe

	// Witness -> Eq helpers
	eqToFn := func(name, witnessTy string, inTypes []proof.Term, outTy proof.Term, fnName string) proof.Term {
		var bs []tBnd
		for i, ty := range inTypes {
			bs = append(bs, tBnd{fmt.Sprintf("x%d", i), ty})
		}
		bs = append(bs, tBnd{"out", outTy})
		return e.def(name,
			tPis(bs, func(v func(string) proof.Term) proof.Term {
				var wArgs, fArgs []proof.Term
				for i := range inTypes {
					a := v(fmt.Sprintf("x%d", i))
					wArgs = append(wArgs, a)
					fArgs = append(fArgs, a)
				}
				wArgs = append(wArgs, v("out"))
				return tArr(tApps(tC(witnessTy), wArgs...), tEq(outTy, tApps(tC(fnName), fArgs...), v("out")))
			}),
			tLams(bs, func(v func(string) proof.Term) proof.Term {
				var wArgs, fArgs, mArgs []proof.Term
				for i := range inTypes {
					a := v(fmt.Sprintf("x%d", i))
					wArgs = append(wArgs, a)
					fArgs = append(fArgs, a)
					mArgs = append(mArgs, a)
				}
				wArgs = append(wArgs, v("out"))
				return tLam("h", tApps(tC(witnessTy), wArgs...), func(h proof.Term) proof.Term {
					var buildMot func(j int, margs []proof.Term) proof.Term
					buildMot = func(j int, margs []proof.Term) proof.Term {
						if j == len(inTypes) {
							return tLam("mo", outTy, func(mo proof.Term) proof.Term {
								return tLam("_", tApps(tC(witnessTy), append(margs, mo)...), func(proof.Term) proof.Term {
									return tEq(outTy, tApps(tC(fnName), margs...), mo)
								})
							})
						}
						return tLam(fmt.Sprintf("mx%d", j), inTypes[j], func(ma proof.Term) proof.Term {
							return buildMot(j+1, append(margs, ma))
						})
					}
					var buildMk func(j int, margs []proof.Term) proof.Term
					buildMk = func(j int, margs []proof.Term) proof.Term {
						if j == len(inTypes) {
							return tRefl(outTy, tApps(tC(fnName), margs...))
						}
						return tLam(fmt.Sprintf("kx%d", j), inTypes[j], func(ma proof.Term) proof.Term {
							return buildMk(j+1, append(margs, ma))
						})
					}
					recArgs := []proof.Term{buildMot(0, nil), buildMk(0, nil)}
					recArgs = append(recArgs, mArgs...)
					recArgs = append(recArgs, v("out"), h)
					return tApps(tC(witnessTy+".rec", tL0), recArgs...)
				})
			}))
	}
	chLookupToFn := eqToFn("P.chLookup_toFn", "CoreGo.ChanLookupEq", []proof.Term{chMapTy(), natTy()}, optTy(chTy()), "CoreGo.chanLookup")
	chWriteToFn := eqToFn("P.chWrite_toFn", "CoreGo.ChanWriteEq", []proof.Term{chMapTy(), natTy(), chTy()}, chMapTy(), "CoreGo.chanWrite")
	lenLtbDef := e.def("P.lenLtb", tArrows([]proof.Term{listTy(chEntryTy()), natTy()}, boolTy()),
		tLam("b", listTy(chEntryTy()), func(b proof.Term) proof.Term {
			return tLam("c", natTy(), func(c proof.Term) proof.Term {
				return tApps(tC("Nat.ltb"), tApps(tC("List.length"), chEntryTy(), b), c)
			})
		}))
	lenLtbToFn := eqToFn("P.lenLtb_toFn", "CoreGo.LenLtbEq", []proof.Term{listTy(chEntryTy()), natTy()}, boolTy(), "P.lenLtb")
	_ = lenLtbDef
	_ = func(h proof.Term) proof.Term { return tApp(tC("T.true_ne_false"), h) }
	boolFT := func(h proof.Term) proof.Term { return tApp(tC("T.false_ne_true"), h) }
	natNe := func(a, b int, h proof.Term) proof.Term {
		h1 := tEqSubst(natTy(), mkNat(a), mkNat(b),
			func(x proof.Term) proof.Term { return tEq(boolTy(), tApps(tC("Nat.beq"), mkNat(a), x), mkBool(true)) },
			tRefl(boolTy(), mkBool(true)), h)
		return boolFT(h1)
	}
	_ = natNe

	// List.append splitting for ThreadState lists of len 0, 1, 2
	ths := listTy(thTy())
	lApp := func(a, b proof.Term) proof.Term { return tApps(tC("List.append"), thTy(), a, b) }
	headOf := func(dflt, xs proof.Term) proof.Term {
		return tApps(tC("List.rec", tL1), thTy(), tLam("_", ths, func(proof.Term) proof.Term { return thTy() }),
			dflt, tLam("h", thTy(), func(h proof.Term) proof.Term {
				return tLam("_", ths, func(proof.Term) proof.Term { return tLam("_", thTy(), func(proof.Term) proof.Term { return h }) })
			}), xs)
	}
	tailOf := func(xs proof.Term) proof.Term {
		return tApps(tC("List.rec", tL1), thTy(), tLam("_", ths, func(proof.Term) proof.Term { return ths }),
			mkNil(thTy()), tLam("_", thTy(), func(proof.Term) proof.Term {
				return tLam("tl", ths, func(tl proof.Term) proof.Term { return tLam("_", ths, func(proof.Term) proof.Term { return tl }) })
			}), xs)
	}
	consInj := e.def("P.cons_inj",
		tPis([]tBnd{{"x", thTy()}, {"y", thTy()}, {"xs", ths}, {"ys", ths}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(ths, mkCons(thTy(), v("x"), v("xs")), mkCons(thTy(), v("y"), v("ys"))),
				tAnd(tEq(thTy(), v("x"), v("y")), tEq(ths, v("xs"), v("ys"))))
		}),
		tLams([]tBnd{{"x", thTy()}, {"y", thTy()}, {"xs", ths}, {"ys", ths}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", tEq(ths, mkCons(thTy(), v("x"), v("xs")), mkCons(thTy(), v("y"), v("ys"))), func(h proof.Term) proof.Term {
				hx := tEqSubst(ths, mkCons(thTy(), v("x"), v("xs")), mkCons(thTy(), v("y"), v("ys")),
					func(zs proof.Term) proof.Term { return tEq(thTy(), v("x"), headOf(v("x"), zs)) }, tRefl(thTy(), v("x")), h)
				hxs := tEqSubst(ths, mkCons(thTy(), v("x"), v("xs")), mkCons(thTy(), v("y"), v("ys")),
					func(zs proof.Term) proof.Term { return tEq(ths, v("xs"), tailOf(zs)) }, tRefl(ths, v("xs")), h)
				return tAndI(tEq(thTy(), v("x"), v("y")), tEq(ths, v("xs"), v("ys")), hx, hxs)
			})
		}))
	split0 := e.def("P.split0",
		tPis([]tBnd{{"b", ths}, {"t", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(ths, lApp(v("b"), mkCons(thTy(), v("t"), v("a"))), mkNil(thTy())), tFalse())
		}),
		tLams([]tBnd{{"b", ths}, {"t", thTy()}, {"a", ths}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", tEq(ths, lApp(v("b"), mkCons(thTy(), v("t"), v("a"))), mkNil(thTy())), func(h proof.Term) proof.Term {
				pred := tLam("xs", ths, func(xs proof.Term) proof.Term {
					return tApps(tC("List.rec", tL1), thTy(), tLam("_", ths, func(proof.Term) proof.Term { return tProp }),
						tFalse(), tLam("_", thTy(), func(proof.Term) proof.Term {
							return tLam("_", ths, func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tTrue() }) })
						}), xs)
				})
				nonEmpty := tApps(tC("List.rec", tL0), thTy(),
					tLam("xs", ths, func(xs proof.Term) proof.Term { return tApp(pred, lApp(xs, mkCons(thTy(), v("t"), v("a")))) }),
					tTrueIntro(), tLam("_", thTy(), func(proof.Term) proof.Term {
						return tLam("tl", ths, func(tl proof.Term) proof.Term {
							return tLam("_", tApp(pred, lApp(tl, mkCons(thTy(), v("t"), v("a")))), func(proof.Term) proof.Term { return tTrueIntro() })
						})
					}), v("b"))
				return tEqSubst(ths, lApp(v("b"), mkCons(thTy(), v("t"), v("a"))), mkNil(thTy()), func(xs proof.Term) proof.Term { return tApp(pred, xs) }, nonEmpty, h)
			})
		}))
	split1 := e.def("P.split1",
		tPis([]tBnd{{"b", ths}, {"t", thTy()}, {"a", ths}, {"x", thTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(ths, lApp(v("b"), mkCons(thTy(), v("t"), v("a"))), mkList(thTy(), v("x"))),
				tAnd(tEq(ths, v("b"), mkNil(thTy())), tAnd(tEq(thTy(), v("t"), v("x")), tEq(ths, v("a"), mkNil(thTy())))))
		}),
		tLams([]tBnd{{"b", ths}, {"t", thTy()}, {"a", ths}, {"x", thTy()}}, func(v func(string) proof.Term) proof.Term {
			mot := tLam("b", ths, func(b proof.Term) proof.Term {
				return tArr(tEq(ths, lApp(b, mkCons(thTy(), v("t"), v("a"))), mkList(thTy(), v("x"))),
					tAnd(tEq(ths, b, mkNil(thTy())), tAnd(tEq(thTy(), v("t"), v("x")), tEq(ths, v("a"), mkNil(thTy())))))
			})
			base := tLam("h", tEq(ths, mkCons(thTy(), v("t"), v("a")), mkList(thTy(), v("x"))), func(h proof.Term) proof.Term {
				ci := tApps(consInj, v("t"), v("x"), v("a"), mkNil(thTy()), h)
				return tAndI(tEq(ths, mkNil(thTy()), mkNil(thTy())), tAnd(tEq(thTy(), v("t"), v("x")), tEq(ths, v("a"), mkNil(thTy()))), tRefl(ths, mkNil(thTy())), ci)
			})
			step := tLam("hd", thTy(), func(hd proof.Term) proof.Term {
				return tLam("tl", ths, func(tl proof.Term) proof.Term {
					return tLam("_", tApp(mot, tl), func(proof.Term) proof.Term {
						return tLam("h", tEq(ths, mkCons(thTy(), hd, lApp(tl, mkCons(thTy(), v("t"), v("a")))), mkList(thTy(), v("x"))), func(h proof.Term) proof.Term {
							ci := tApps(consInj, hd, v("x"), lApp(tl, mkCons(thTy(), v("t"), v("a"))), mkNil(thTy()), h)
							htl := tAndR(tEq(thTy(), hd, v("x")), tEq(ths, lApp(tl, mkCons(thTy(), v("t"), v("a"))), mkNil(thTy())), ci)
							return tFalseRec(tAnd(tEq(ths, mkCons(thTy(), hd, tl), mkNil(thTy())), tAnd(tEq(thTy(), v("t"), v("x")), tEq(ths, v("a"), mkNil(thTy())))), tApps(split0, tl, v("t"), v("a"), htl))
						})
					})
				})
			})
			return tApps(tC("List.rec", tL0), thTy(), mot, base, step, v("b"))
		}))
	split2 := e.def("P.split2",
		tPis([]tBnd{{"b", ths}, {"t", thTy()}, {"a", ths}, {"x", thTy()}, {"y", thTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(ths, lApp(v("b"), mkCons(thTy(), v("t"), v("a"))), mkList(thTy(), v("x"), v("y"))),
				tOr(
					tAnd(tEq(ths, v("b"), mkNil(thTy())), tAnd(tEq(thTy(), v("t"), v("x")), tEq(ths, v("a"), mkList(thTy(), v("y"))))),
					tAnd(tEq(ths, v("b"), mkList(thTy(), v("x"))), tAnd(tEq(thTy(), v("t"), v("y")), tEq(ths, v("a"), mkNil(thTy()))))))
		}),
		tLams([]tBnd{{"b", ths}, {"t", thTy()}, {"a", ths}, {"x", thTy()}, {"y", thTy()}}, func(v func(string) proof.Term) proof.Term {
			mkGoal := func(b proof.Term) proof.Term {
				return tOr(
					tAnd(tEq(ths, b, mkNil(thTy())), tAnd(tEq(thTy(), v("t"), v("x")), tEq(ths, v("a"), mkList(thTy(), v("y"))))),
					tAnd(tEq(ths, b, mkList(thTy(), v("x"))), tAnd(tEq(thTy(), v("t"), v("y")), tEq(ths, v("a"), mkNil(thTy())))))
			}
			mot := tLam("b", ths, func(b proof.Term) proof.Term {
				return tArr(tEq(ths, lApp(b, mkCons(thTy(), v("t"), v("a"))), mkList(thTy(), v("x"), v("y"))), mkGoal(b))
			})
			base := tLam("h", tEq(ths, mkCons(thTy(), v("t"), v("a")), mkList(thTy(), v("x"), v("y"))), func(h proof.Term) proof.Term {
				ci := tApps(consInj, v("t"), v("x"), v("a"), mkList(thTy(), v("y")), h)
				l := tAndI(tEq(ths, mkNil(thTy()), mkNil(thTy())), tAnd(tEq(thTy(), v("t"), v("x")), tEq(ths, v("a"), mkList(thTy(), v("y")))), tRefl(ths, mkNil(thTy())), ci)
				return tOrInl(
					tAnd(tEq(ths, mkNil(thTy()), mkNil(thTy())), tAnd(tEq(thTy(), v("t"), v("x")), tEq(ths, v("a"), mkList(thTy(), v("y"))))),
					tAnd(tEq(ths, mkNil(thTy()), mkList(thTy(), v("x"))), tAnd(tEq(thTy(), v("t"), v("y")), tEq(ths, v("a"), mkNil(thTy())))), l)
			})
			step := tLam("hd", thTy(), func(hd proof.Term) proof.Term {
				return tLam("tl", ths, func(tl proof.Term) proof.Term {
					return tLam("_", tApp(mot, tl), func(proof.Term) proof.Term {
						return tLam("h", tEq(ths, mkCons(thTy(), hd, lApp(tl, mkCons(thTy(), v("t"), v("a")))), mkList(thTy(), v("x"), v("y"))), func(h proof.Term) proof.Term {
							ci := tApps(consInj, hd, v("x"), lApp(tl, mkCons(thTy(), v("t"), v("a"))), mkList(thTy(), v("y")), h)
							hhd := tAndL(tEq(thTy(), hd, v("x")), tEq(ths, lApp(tl, mkCons(thTy(), v("t"), v("a"))), mkList(thTy(), v("y"))), ci)
							htl := tAndR(tEq(thTy(), hd, v("x")), tEq(ths, lApp(tl, mkCons(thTy(), v("t"), v("a"))), mkList(thTy(), v("y"))), ci)
							sp := tApps(split1, tl, v("t"), v("a"), v("y"), htl)
							hb0 := tAndL(tEq(ths, tl, mkNil(thTy())), tAnd(tEq(thTy(), v("t"), v("y")), tEq(ths, v("a"), mkNil(thTy()))), sp)
							hta := tAndR(tEq(ths, tl, mkNil(thTy())), tAnd(tEq(thTy(), v("t"), v("y")), tEq(ths, v("a"), mkNil(thTy()))), sp)
							hb1 := tEqSubst(thTy(), hd, v("x"), func(z proof.Term) proof.Term { return tEq(ths, mkCons(thTy(), hd, tl), mkList(thTy(), z)) },
								tEqSubst(ths, tl, mkNil(thTy()), func(zs proof.Term) proof.Term { return tEq(ths, mkCons(thTy(), hd, tl), mkCons(thTy(), hd, zs)) },
									tRefl(ths, mkCons(thTy(), hd, tl)), hb0), hhd)
							r := tAndI(tEq(ths, mkCons(thTy(), hd, tl), mkList(thTy(), v("x"))), tAnd(tEq(thTy(), v("t"), v("y")), tEq(ths, v("a"), mkNil(thTy()))), hb1, hta)
							return tOrInr(
								tAnd(tEq(ths, mkCons(thTy(), hd, tl), mkNil(thTy())), tAnd(tEq(thTy(), v("t"), v("x")), tEq(ths, v("a"), mkList(thTy(), v("y"))))),
								tAnd(tEq(ths, mkCons(thTy(), hd, tl), mkList(thTy(), v("x"))), tAnd(tEq(thTy(), v("t"), v("y")), tEq(ths, v("a"), mkNil(thTy())))), r)
						})
					})
				})
			})
			return tApps(tC("List.rec", tL0), thTy(), mot, base, step, v("b"))
		}))

	// ChanState & SysConfig & Option injectivity
	chEqInj := e.def("P.chan_inj",
		tPis([]tBnd{
			{"c1", natTy()}, {"cl1", boolTy()}, {"b1", listTy(chEntryTy())}, {"v1", vcTy()},
			{"c2", natTy()}, {"cl2", boolTy()}, {"b2", listTy(chEntryTy())}, {"v2", vcTy()},
		}, func(v func(string) proof.Term) proof.Term {
			cs1 := tApps(tC("CoreGo.ChanState.mk"), v("c1"), v("cl1"), v("b1"), v("v1"))
			cs2 := tApps(tC("CoreGo.ChanState.mk"), v("c2"), v("cl2"), v("b2"), v("v2"))
			return tArr(tEq(chTy(), cs1, cs2),
				tAnd(tEq(natTy(), v("c1"), v("c2")), tAnd(tEq(boolTy(), v("cl1"), v("cl2")), tAnd(tEq(listTy(chEntryTy()), v("b1"), v("b2")), tEq(vcTy(), v("v1"), v("v2"))))))
		}),
		tLams([]tBnd{
			{"c1", natTy()}, {"cl1", boolTy()}, {"b1", listTy(chEntryTy())}, {"v1", vcTy()},
			{"c2", natTy()}, {"cl2", boolTy()}, {"b2", listTy(chEntryTy())}, {"v2", vcTy()},
		}, func(v func(string) proof.Term) proof.Term {
			cs1 := tApps(tC("CoreGo.ChanState.mk"), v("c1"), v("cl1"), v("b1"), v("v1"))
			cs2 := tApps(tC("CoreGo.ChanState.mk"), v("c2"), v("cl2"), v("b2"), v("v2"))
			capOf := func(c proof.Term) proof.Term {
				return tApps(tC("CoreGo.ChanState.rec", tL1), tLam("_", chTy(), func(proof.Term) proof.Term { return natTy() }),
					tLam("c", natTy(), func(c proof.Term) proof.Term {
						return tLam("_", boolTy(), func(proof.Term) proof.Term {
							return tLam("_", listTy(chEntryTy()), func(proof.Term) proof.Term { return tLam("_", vcTy(), func(proof.Term) proof.Term { return c }) })
						})
					}), c)
			}
			clOf := func(c proof.Term) proof.Term {
				return tApps(tC("CoreGo.ChanState.rec", tL1), tLam("_", chTy(), func(proof.Term) proof.Term { return boolTy() }),
					tLam("_", natTy(), func(proof.Term) proof.Term {
						return tLam("cl", boolTy(), func(cl proof.Term) proof.Term {
							return tLam("_", listTy(chEntryTy()), func(proof.Term) proof.Term { return tLam("_", vcTy(), func(proof.Term) proof.Term { return cl }) })
						})
					}), c)
			}
			bufOf := func(c proof.Term) proof.Term {
				return tApps(tC("CoreGo.ChanState.rec", tL1), tLam("_", chTy(), func(proof.Term) proof.Term { return listTy(chEntryTy()) }),
					tLam("_", natTy(), func(proof.Term) proof.Term {
						return tLam("_", boolTy(), func(proof.Term) proof.Term {
							return tLam("b", listTy(chEntryTy()), func(b proof.Term) proof.Term { return tLam("_", vcTy(), func(proof.Term) proof.Term { return b }) })
						})
					}), c)
			}
			vcOf := func(c proof.Term) proof.Term {
				return tApps(tC("CoreGo.ChanState.rec", tL1), tLam("_", chTy(), func(proof.Term) proof.Term { return vcTy() }),
					tLam("_", natTy(), func(proof.Term) proof.Term {
						return tLam("_", boolTy(), func(proof.Term) proof.Term {
							return tLam("_", listTy(chEntryTy()), func(proof.Term) proof.Term { return tLam("cv", vcTy(), func(cv proof.Term) proof.Term { return cv }) })
						})
					}), c)
			}
			return tLam("h", tEq(chTy(), cs1, cs2), func(h proof.Term) proof.Term {
				hc := tEqSubst(chTy(), cs1, cs2, func(x proof.Term) proof.Term { return tEq(natTy(), v("c1"), capOf(x)) }, tRefl(natTy(), v("c1")), h)
				hcl := tEqSubst(chTy(), cs1, cs2, func(x proof.Term) proof.Term { return tEq(boolTy(), v("cl1"), clOf(x)) }, tRefl(boolTy(), v("cl1")), h)
				hb := tEqSubst(chTy(), cs1, cs2, func(x proof.Term) proof.Term { return tEq(listTy(chEntryTy()), v("b1"), bufOf(x)) }, tRefl(listTy(chEntryTy()), v("b1")), h)
				hv := tEqSubst(chTy(), cs1, cs2, func(x proof.Term) proof.Term { return tEq(vcTy(), v("v1"), vcOf(x)) }, tRefl(vcTy(), v("v1")), h)
				return tAndI(tEq(natTy(), v("c1"), v("c2")), tAnd(tEq(boolTy(), v("cl1"), v("cl2")), tAnd(tEq(listTy(chEntryTy()), v("b1"), v("b2")), tEq(vcTy(), v("v1"), v("v2")))), hc,
					tAndI(tEq(boolTy(), v("cl1"), v("cl2")), tAnd(tEq(listTy(chEntryTy()), v("b1"), v("b2")), tEq(vcTy(), v("v1"), v("v2"))), hcl,
						tAndI(tEq(listTy(chEntryTy()), v("b1"), v("b2")), tEq(vcTy(), v("v1"), v("v2")), hb, hv)))
			})
		}))
	someInjCh := func(a, b, h proof.Term) proof.Term {
		get := func(o proof.Term) proof.Term {
			return tApps(tC("Option.rec", tL1), chTy(), tLam("_", optTy(chTy()), func(proof.Term) proof.Term { return chTy() }),
				a, tLam("x", chTy(), func(x proof.Term) proof.Term { return x }), o)
		}
		return tEqSubst(optTy(chTy()), mkSome(chTy(), a), mkSome(chTy(), b), func(o proof.Term) proof.Term { return tEq(chTy(), a, get(o)) }, tRefl(chTy(), a), h)
	}
	someInjVal := func(a, b, h proof.Term) proof.Term {
		get := func(o proof.Term) proof.Term {
			return tApps(tC("Option.rec", tL1), valTy(), tLam("_", optTy(valTy()), func(proof.Term) proof.Term { return valTy() }),
				a, tLam("x", valTy(), func(x proof.Term) proof.Term { return x }), o)
		}
		return tEqSubst(optTy(valTy()), mkSome(valTy(), a), mkSome(valTy(), b), func(o proof.Term) proof.Term { return tEq(valTy(), a, get(o)) }, tRefl(valTy(), a), h)
	}
	someInjFunc := func(a, b, h proof.Term) proof.Term {
		get := func(o proof.Term) proof.Term {
			return tApps(tC("Option.rec", tL1), funcTy(), tLam("_", optTy(funcTy()), func(proof.Term) proof.Term { return funcTy() }),
				a, tLam("x", funcTy(), func(x proof.Term) proof.Term { return x }), o)
		}
		return tEqSubst(optTy(funcTy()), mkSome(funcTy(), a), mkSome(funcTy(), b), func(o proof.Term) proof.Term { return tEq(funcTy(), a, get(o)) }, tRefl(funcTy(), a), h)
	}
	someInjVals := func(a, b, h proof.Term) proof.Term {
		get := func(o proof.Term) proof.Term {
			return tApps(tC("Option.rec", tL1), listTy(valTy()), tLam("_", optTy(listTy(valTy())), func(proof.Term) proof.Term { return listTy(valTy()) }),
				a, tLam("x", listTy(valTy()), func(x proof.Term) proof.Term { return x }), o)
		}
		return tEqSubst(optTy(listTy(valTy())), mkSome(listTy(valTy()), a), mkSome(listTy(valTy()), b), func(o proof.Term) proof.Term { return tEq(listTy(valTy()), a, get(o)) }, tRefl(listTy(valTy()), a), h)
	}
	valChanInj := func(a, b, h proof.Term) proof.Term {
		get := func(v proof.Term) proof.Term {
			return tApps(tC("CoreGo.Val.rec", tL1), tLam("_", valTy(), func(proof.Term) proof.Term { return natTy() }),
				a,
				tLam("_", boolTy(), func(proof.Term) proof.Term { return a }),
				tLam("_", bvTy(), func(proof.Term) proof.Term { return tLam("_", boolTy(), func(proof.Term) proof.Term { return a }) }),
				tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
				tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
				a,
				tLam("x", natTy(), func(x proof.Term) proof.Term { return x }),
				tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
				tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
				v)
		}
		return tEqSubst(valTy(), tApp(tC("CoreGo.Val.chan"), a), tApp(tC("CoreGo.Val.chan"), b),
			func(x proof.Term) proof.Term { return tEq(natTy(), a, get(x)) }, tRefl(natTy(), a), h)
	}
	valBoolInj := func(a, b, h proof.Term) proof.Term {
		get := func(v proof.Term) proof.Term {
			return tApps(tC("CoreGo.Val.rec", tL1), tLam("_", valTy(), func(proof.Term) proof.Term { return boolTy() }),
				a,
				tLam("x", boolTy(), func(x proof.Term) proof.Term { return x }),
				tLam("_", bvTy(), func(proof.Term) proof.Term { return tLam("_", boolTy(), func(proof.Term) proof.Term { return a }) }),
				tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
				tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
				a,
				tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
				tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
				tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
				v)
		}
		return tEqSubst(valTy(), tApp(tC("CoreGo.Val.bool"), a), tApp(tC("CoreGo.Val.bool"), b),
			func(x proof.Term) proof.Term { return tEq(boolTy(), a, get(x)) }, tRefl(boolTy(), a), h)
	}
	valIntInj := func(b1, s1, b2, s2, h proof.Term) proof.Term {
		get := func(v proof.Term) proof.Term {
			return tApps(tC("CoreGo.Val.rec", tL1), tLam("_", valTy(), func(proof.Term) proof.Term { return bvTy() }),
				b1,
				tLam("_", boolTy(), func(proof.Term) proof.Term { return b1 }),
				tLam("x", bvTy(), func(x proof.Term) proof.Term { return tLam("_", boolTy(), func(proof.Term) proof.Term { return x }) }),
				tLam("_", natTy(), func(proof.Term) proof.Term { return b1 }),
				tLam("_", natTy(), func(proof.Term) proof.Term { return b1 }),
				b1,
				tLam("_", natTy(), func(proof.Term) proof.Term { return b1 }),
				tLam("_", natTy(), func(proof.Term) proof.Term { return b1 }),
				tLam("_", natTy(), func(proof.Term) proof.Term { return b1 }),
				v)
		}
		return tEqSubst(valTy(), tApps(tC("CoreGo.Val.int"), b1, s1), tApps(tC("CoreGo.Val.int"), b2, s2),
			func(x proof.Term) proof.Term { return tEq(bvTy(), b1, get(x)) }, tRefl(bvTy(), b1), h)
	}
	_ = valIntInj
	sysRunInj := func(ts1, g1, ts2, g2, h proof.Term) (proof.Term, proof.Term) {
		getTS := func(c proof.Term) proof.Term {
			return tApps(tC("CoreGo.SysConfig.rec", tL1), tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return ths }),
				tLam("st", sysStTy(), func(st proof.Term) proof.Term {
					return tApps(tC("CoreGo.SysState.rec", tL1), tLam("_", sysStTy(), func(proof.Term) proof.Term { return ths }),
						tLam("ts", ths, func(ts proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return ts }) }), st)
				}),
				ts1, tLam("_", gTy(), func(proof.Term) proof.Term { return ts1 }),
				tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return ts1 }) }), c)
		}
		getG := func(c proof.Term) proof.Term {
			return tApps(tC("CoreGo.SysConfig.rec", tL1), tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return gTy() }),
				tLam("st", sysStTy(), func(st proof.Term) proof.Term {
					return tApps(tC("CoreGo.SysState.rec", tL1), tLam("_", sysStTy(), func(proof.Term) proof.Term { return gTy() }),
						tLam("_", ths, func(proof.Term) proof.Term { return tLam("g", gTy(), func(g proof.Term) proof.Term { return g }) }), st)
				}),
				g1, tLam("g", gTy(), func(g proof.Term) proof.Term { return g }),
				tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("g", gTy(), func(g proof.Term) proof.Term { return g }) }), c)
		}
		hts := tEqSubst(sysCfgTy(), mkSysRun(ts1, g1), mkSysRun(ts2, g2),
			func(c proof.Term) proof.Term { return tEq(ths, ts1, getTS(c)) }, tRefl(ths, ts1), h)
		hg := tEqSubst(sysCfgTy(), mkSysRun(ts1, g1), mkSysRun(ts2, g2),
			func(c proof.Term) proof.Term { return tEq(gTy(), g1, getG(c)) }, tRefl(gTy(), g1), h)
		return hts, hg
	}
	sysRunNeTerm := func(ts, g, gt, h proof.Term) proof.Term {
		pred := func(c proof.Term) proof.Term {
			return tApps(tC("CoreGo.SysConfig.rec", tL1), tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return tProp }),
				tLam("_", sysStTy(), func(proof.Term) proof.Term { return tTrue() }),
				tFalse(), tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }),
				tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }), c)
		}
		return tEqSubst(sysCfgTy(), mkSysRun(ts, g), mkSysTerm(gt), pred, tTrueIntro(), h)
	}
	termNeSysRun := func(gt, ts, g, h proof.Term) proof.Term {
		return sysRunNeTerm(ts, g, gt, tEqSymm(sysCfgTy(), mkSysTerm(gt), mkSysRun(ts, g), h))
	}
	_ = sysRunInj
	_ = termNeSysRun

	// Helper: extract cs and na equality from mkG = mkG
	gCSInj := func(g1, g2, h proof.Term) proof.Term {
		return tCong(gTy(), chMapTy(), tC("CoreGo.GlobalState.chans"), g1, g2, h)
	}
	gNAInj := func(g1, g2, h proof.Term) proof.Term {
		return tCong(gTy(), natTy(), tC("CoreGo.GlobalState.nextAddr"), g1, g2, h)
	}
	gPSInj := func(g1, g2, h proof.Term) proof.Term {
		return tCong(gTy(), listTy(accTy()), tC("CoreGo.GlobalState.pending"), g1, g2, h)
	}
	gGHInj := func(g1, g2, h proof.Term) proof.Term {
		return tCong(gTy(), heapTy(), tC("CoreGo.GlobalState.heap"), g1, g2, h)
	}
	_ = gGHInj

	// Helper: extract EvalEq -> CoreGo.eval
	evalToFn := func(lh, gh, ex, r, h proof.Term) proof.Term {
		return tApps(tC("T.evalEq_sound"), lh, gh, ex, r, h)
	}
	evalListToFn := func(lh, gh, es, r, h proof.Term) proof.Term {
		return tApps(tC("T.evalListEq_sound"), lh, gh, es, r, h)
	}
	hwToFn := func(h, a, v, h2, prf proof.Term) proof.Term {
		return tApps(tC("T.heapWriteEq_sound"), h, a, v, h2, prf)
	}
	hlToFn := func(h, a, r, prf proof.Term) proof.Term {
		return tApps(tC("T.heapLookupEq_sound"), h, a, r, prf)
	}
	flToFn := func(fid, r, prf proof.Term) proof.Term {
		return tApps(tC("T.funcLookupEq_sound"), p, fid, r, prf)
	}
	bpFnDef := e.def("P.bindParams_eq",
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
								eqHp := hwToFn(w("hh"), w("p"), w("val"), w("hp"), hw)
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
	bpToFn := func(base, ps, vs, out, prf proof.Term) proof.Term {
		return tApps(bpFnDef, base, ps, vs, out, prf)
	}
	_ = evalToFn
	_ = evalListToFn
	_ = hwToFn
	_ = hlToFn
	_ = flToFn
	_ = bpToFn

	e.def("T.thread_inj",
		tPis([]tBnd{{"t1", natTy()}, {"t2", natTy()}, {"s1", stmtTy()}, {"s2", stmtTy()}, {"l1", locTy()}, {"l2", locTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(thTy(), mkTh(v("t1"), v("s1"), v("l1")), mkTh(v("t2"), v("s2"), v("l2"))),
				tAnd(tEq(natTy(), v("t1"), v("t2")), tAnd(tEq(stmtTy(), v("s1"), v("s2")), tEq(locTy(), v("l1"), v("l2")))))
		}),
		tLams([]tBnd{{"t1", natTy()}, {"t2", natTy()}, {"s1", stmtTy()}, {"s2", stmtTy()}, {"l1", locTy()}, {"l2", locTy()}}, func(v func(string) proof.Term) proof.Term {
			th1, th2 := mkTh(v("t1"), v("s1"), v("l1")), mkTh(v("t2"), v("s2"), v("l2"))
			return tLam("h", tEq(thTy(), th1, th2), func(h proof.Term) proof.Term {
				prT := tLam("th", thTy(), func(th proof.Term) proof.Term {
					return tApps(tC("CoreGo.ThreadState.rec", tL1), tLam("_", thTy(), func(proof.Term) proof.Term { return natTy() }),
						tLams([]tBnd{{"tx", natTy()}, {"_", stmtTy()}, {"_", locTy()}}, func(z func(string) proof.Term) proof.Term { return z("tx") }), th)
				})
				prS := tLam("th", thTy(), func(th proof.Term) proof.Term {
					return tApps(tC("CoreGo.ThreadState.rec", tL1), tLam("_", thTy(), func(proof.Term) proof.Term { return stmtTy() }),
						tLams([]tBnd{{"_", natTy()}, {"sx", stmtTy()}, {"_", locTy()}}, func(z func(string) proof.Term) proof.Term { return z("sx") }), th)
				})
				prL := tLam("th", thTy(), func(th proof.Term) proof.Term {
					return tApps(tC("CoreGo.ThreadState.rec", tL1), tLam("_", thTy(), func(proof.Term) proof.Term { return locTy() }),
						tLams([]tBnd{{"_", natTy()}, {"_", stmtTy()}, {"lx", locTy()}}, func(z func(string) proof.Term) proof.Term { return z("lx") }), th)
				})
				eT := tCong(thTy(), natTy(), prT, th1, th2, h)
				eS := tCong(thTy(), stmtTy(), prS, th1, th2, h)
				eL := tCong(thTy(), locTy(), prL, th1, th2, h)
				return tAndI(tEq(natTy(), v("t1"), v("t2")), tAnd(tEq(stmtTy(), v("s1"), v("s2")), tEq(locTy(), v("l1"), v("l2"))),
					eT, tAndI(tEq(stmtTy(), v("s1"), v("s2")), tEq(locTy(), v("l1"), v("l2")), eS, eL))
			})
		}))
	e.def("T.loc_inj",
		tPis([]tBnd{{"h1", heapTy()}, {"h2", heapTy()}, {"d1", listTy(defTy())}, {"d2", listTy(defTy())}, {"p1", panTy()}, {"p2", panTy()}, {"v1", vcTy()}, {"v2", vcTy()}, {"f1", listTy(frTy())}, {"f2", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			l1, l2 := mkLoc(v("h1"), v("d1"), v("p1"), v("v1"), v("f1")), mkLoc(v("h2"), v("d2"), v("p2"), v("v2"), v("f2"))
			return tArr(tEq(locTy(), l1, l2),
				tAnd(tEq(heapTy(), v("h1"), v("h2")), tAnd(tEq(listTy(defTy()), v("d1"), v("d2")), tAnd(tEq(panTy(), v("p1"), v("p2")), tAnd(tEq(vcTy(), v("v1"), v("v2")), tEq(listTy(frTy()), v("f1"), v("f2")))))))
		}),
		tLams([]tBnd{{"h1", heapTy()}, {"h2", heapTy()}, {"d1", listTy(defTy())}, {"d2", listTy(defTy())}, {"p1", panTy()}, {"p2", panTy()}, {"v1", vcTy()}, {"v2", vcTy()}, {"f1", listTy(frTy())}, {"f2", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			l1, l2 := mkLoc(v("h1"), v("d1"), v("p1"), v("v1"), v("f1")), mkLoc(v("h2"), v("d2"), v("p2"), v("v2"), v("f2"))
			return tLam("h", tEq(locTy(), l1, l2), func(h proof.Term) proof.Term {
				e0 := tCong(locTy(), heapTy(), tC("CoreGo.LocalState.locals"), l1, l2, h)
				e1 := tCong(locTy(), listTy(defTy()), tC("CoreGo.LocalState.defers"), l1, l2, h)
				e2 := tCong(locTy(), panTy(), tC("CoreGo.LocalState.panic"), l1, l2, h)
				e3 := tCong(locTy(), vcTy(), tC("CoreGo.LocalState.vc"), l1, l2, h)
				e4 := tCong(locTy(), listTy(frTy()), tC("CoreGo.LocalState.frames"), l1, l2, h)
				q4 := tEq(listTy(frTy()), v("f1"), v("f2"))
				q3 := tEq(vcTy(), v("v1"), v("v2"))
				q2 := tEq(panTy(), v("p1"), v("p2"))
				q1 := tEq(listTy(defTy()), v("d1"), v("d2"))
				q0 := tEq(heapTy(), v("h1"), v("h2"))
				return tAndI(q0, tAnd(q1, tAnd(q2, tAnd(q3, q4))), e0,
					tAndI(q1, tAnd(q2, tAnd(q3, q4)), e1,
						tAndI(q2, tAnd(q3, q4), e2,
							tAndI(q3, q4, e3, e4))))
			})
		}))
	e.def("T.g_inj",
		tPis([]tBnd{
			{"gh1", heapTy()}, {"gh2", heapTy()}, {"ms1", muMapTy()}, {"ms2", muMapTy()}, {"cs1", chMapTy()}, {"cs2", chMapTy()},
			{"av1", vcMapTy()}, {"av2", vcMapTy()}, {"ps1", listTy(accTy())}, {"ps2", listTy(accTy())},
			{"na1", natTy()}, {"na2", natTy()}, {"o1", listTy(valTy())}, {"o2", listTy(valTy())},
		}, func(v func(string) proof.Term) proof.Term {
			g1 := mkG(v("gh1"), v("ms1"), v("cs1"), v("av1"), v("ps1"), v("na1"), v("o1"))
			g2 := mkG(v("gh2"), v("ms2"), v("cs2"), v("av2"), v("ps2"), v("na2"), v("o2"))
			return tArr(tEq(gTy(), g1, g2),
				tAnd(tEq(heapTy(), v("gh1"), v("gh2")), tAnd(tEq(muMapTy(), v("ms1"), v("ms2")), tAnd(tEq(chMapTy(), v("cs1"), v("cs2")),
					tAnd(tEq(vcMapTy(), v("av1"), v("av2")), tAnd(tEq(listTy(accTy()), v("ps1"), v("ps2")), tAnd(tEq(natTy(), v("na1"), v("na2")), tEq(listTy(valTy()), v("o1"), v("o2")))))))))
		}),
		tLams([]tBnd{
			{"gh1", heapTy()}, {"gh2", heapTy()}, {"ms1", muMapTy()}, {"ms2", muMapTy()}, {"cs1", chMapTy()}, {"cs2", chMapTy()},
			{"av1", vcMapTy()}, {"av2", vcMapTy()}, {"ps1", listTy(accTy())}, {"ps2", listTy(accTy())},
			{"na1", natTy()}, {"na2", natTy()}, {"o1", listTy(valTy())}, {"o2", listTy(valTy())},
		}, func(v func(string) proof.Term) proof.Term {
			g1 := mkG(v("gh1"), v("ms1"), v("cs1"), v("av1"), v("ps1"), v("na1"), v("o1"))
			g2 := mkG(v("gh2"), v("ms2"), v("cs2"), v("av2"), v("ps2"), v("na2"), v("o2"))
			return tLam("h", tEq(gTy(), g1, g2), func(h proof.Term) proof.Term {
				e0 := tCong(gTy(), heapTy(), tC("CoreGo.GlobalState.heap"), g1, g2, h)
				e1 := tCong(gTy(), muMapTy(), tC("CoreGo.GlobalState.mutexes"), g1, g2, h)
				e2 := tCong(gTy(), chMapTy(), tC("CoreGo.GlobalState.chans"), g1, g2, h)
				e3 := tCong(gTy(), vcMapTy(), tC("CoreGo.GlobalState.atomicVC"), g1, g2, h)
				e4 := tCong(gTy(), listTy(accTy()), tC("CoreGo.GlobalState.pending"), g1, g2, h)
				e5 := tCong(gTy(), natTy(), tC("CoreGo.GlobalState.nextAddr"), g1, g2, h)
				e6 := tCong(gTy(), listTy(valTy()), tC("CoreGo.GlobalState.obs"), g1, g2, h)
				q0, q1, q2 := tEq(heapTy(), v("gh1"), v("gh2")), tEq(muMapTy(), v("ms1"), v("ms2")), tEq(chMapTy(), v("cs1"), v("cs2"))
				q3, q4, q5, q6 := tEq(vcMapTy(), v("av1"), v("av2")), tEq(listTy(accTy()), v("ps1"), v("ps2")), tEq(natTy(), v("na1"), v("na2")), tEq(listTy(valTy()), v("o1"), v("o2"))
				return tAndI(q0, tAnd(q1, tAnd(q2, tAnd(q3, tAnd(q4, tAnd(q5, q6))))), e0,
					tAndI(q1, tAnd(q2, tAnd(q3, tAnd(q4, tAnd(q5, q6)))), e1,
						tAndI(q2, tAnd(q3, tAnd(q4, tAnd(q5, q6))), e2,
							tAndI(q3, tAnd(q4, tAnd(q5, q6)), e3,
								tAndI(q4, tAnd(q5, q6), e4,
									tAndI(q5, q6, e5, e6))))))
			})
		}))

	// =========================================================================
	// Channel buffer invariant: P.ChanBuf & P.ChanOK
	// =========================================================================
	bufTy := listTy(chEntryTy())
	buf0P := func(b proof.Term) proof.Term { return tEq(bufTy, b, mkNil(chEntryTy())) }
	buf1P := func(b proof.Term) proof.Term {
		return tEx(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term { return tEq(bufTy, b, mkList(chEntryTy(), e0)) }))
	}
	buf2P := func(b proof.Term) proof.Term {
		return tEx(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term {
			return tEx(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, b, mkList(chEntryTy(), e0, e1)) }))
		}))
	}
	chanBufDef := e.def("P.ChanBuf",
		tArrs(natTy(), natTy(), bufTy, tProp),
		tLams([]tBnd{{"s", natTy()}, {"r", natTy()}, {"b", bufTy}}, func(v func(string) proof.Term) proof.Term {
			s, r, b := v("s"), v("r"), v("b")
			sr1 := tApp(tC("Nat.succ"), r)
			sr2 := tApp(tC("Nat.succ"), sr1)
			return tOr(tAnd(tEq(natTy(), s, r), buf0P(b)),
				tOr(tAnd(tEq(natTy(), s, sr1), buf1P(b)),
					tAnd(tEq(natTy(), s, sr2), buf2P(b))))
		}))
	chanOKDef := e.def("P.ChanOK",
		tArrs(natTy(), natTy(), boolTy(), bufTy, tProp),
		tLams([]tBnd{{"s", natTy()}, {"r", natTy()}, {"cl", boolTy()}, {"b", bufTy}}, func(v func(string) proof.Term) proof.Term {
			return tAnd(tApps(chanBufDef, v("s"), v("r"), v("b")),
				tAnd(natLe(v("s"), nat3), tArr(tEq(boolTy(), v("cl"), mkBool(true)), tEq(natTy(), v("s"), nat3))))
		}))
	isNilE := func(xs proof.Term) proof.Term {
		return tApps(tC("List.rec", tL1), chEntryTy(), tLam("_", bufTy, func(proof.Term) proof.Term { return tProp }),
			tTrue(), tLam("_", chEntryTy(), func(proof.Term) proof.Term {
				return tLam("_", bufTy, func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tFalse() }) })
			}), xs)
	}
	tailOfE := func(xs proof.Term) proof.Term {
		return tApps(tC("List.rec", tL1), chEntryTy(), tLam("_", bufTy, func(proof.Term) proof.Term { return bufTy }),
			mkNil(chEntryTy()), tLam("_", chEntryTy(), func(proof.Term) proof.Term {
				return tLam("zs", bufTy, func(zs proof.Term) proof.Term { return tLam("_", bufTy, func(proof.Term) proof.Term { return zs }) })
			}), xs)
	}
	chanPush := e.def("P.chan_push",
		tPis([]tBnd{{"s", natTy()}, {"r", natTy()}, {"b", bufTy}, {"e", chEntryTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(chanBufDef, v("s"), v("r"), v("b")),
				tArr(tEq(boolTy(), tApps(tC("P.lenLtb"), v("b"), nat2), mkBool(true)),
					tApps(chanBufDef, tApp(tC("Nat.succ"), v("s")), v("r"), tApps(tC("List.append"), chEntryTy(), v("b"), mkList(chEntryTy(), v("e"))))))
		}),
		tLams([]tBnd{{"s", natTy()}, {"r", natTy()}, {"b", bufTy}, {"e", chEntryTy()}}, func(v func(string) proof.Term) proof.Term {
			s, r, b, ent := v("s"), v("r"), v("b"), v("e")
			sr1 := tApp(tC("Nat.succ"), r)
			sr2 := tApp(tC("Nat.succ"), sr1)
			nb := tApps(tC("List.append"), chEntryTy(), b, mkList(chEntryTy(), ent))
			c0, c1, c2 := tAnd(tEq(natTy(), s, r), buf0P(b)), tAnd(tEq(natTy(), s, sr1), buf1P(b)), tAnd(tEq(natTy(), s, sr2), buf2P(b))
			nc0, nc1, nc2 := tAnd(tEq(natTy(), tApp(tC("Nat.succ"), s), r), buf0P(nb)), tAnd(tEq(natTy(), tApp(tC("Nat.succ"), s), sr1), buf1P(nb)), tAnd(tEq(natTy(), tApp(tC("Nat.succ"), s), sr2), buf2P(nb))
			goal := tApps(chanBufDef, tApp(tC("Nat.succ"), s), r, nb)
			return tLam("hcb", tApps(chanBufDef, s, r, b), func(hcb proof.Term) proof.Term {
				return tLam("hlt", tEq(boolTy(), tApps(tC("P.lenLtb"), b, nat2), mkBool(true)), func(hlt proof.Term) proof.Term {
					b0 := tLam("h0", c0, func(h0 proof.Term) proof.Term {
						hs := tAndL(tEq(natTy(), s, r), buf0P(b), h0)
						hb := tAndR(tEq(natTy(), s, r), buf0P(b), h0)
						hnbOk := tEqSubst(bufTy, b, mkNil(chEntryTy()), func(x proof.Term) proof.Term { return tEq(bufTy, nb, tApps(tC("List.append"), chEntryTy(), x, mkList(chEntryTy(), ent))) }, tRefl(bufTy, nb), hb)
						ex := tExI(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term { return tEq(bufTy, nb, mkList(chEntryTy(), e0)) }), ent, hnbOk)
						return tOrInr(nc0, tOr(nc1, nc2), tOrInl(nc1, nc2, tAndI(tEq(natTy(), tApp(tC("Nat.succ"), s), sr1), buf1P(nb), tCong(natTy(), natTy(), tC("Nat.succ"), s, r, hs), ex)))
					})
					b12 := tLam("h12", tOr(c1, c2), func(h12 proof.Term) proof.Term {
						b1 := tLam("h1", c1, func(h1 proof.Term) proof.Term {
							hs := tAndL(tEq(natTy(), s, sr1), buf1P(b), h1)
							hb := tAndR(tEq(natTy(), s, sr1), buf1P(b), h1)
							return tExRec(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term { return tEq(bufTy, b, mkList(chEntryTy(), e0)) }), goal,
								tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term {
									return tLam("he", tEq(bufTy, b, mkList(chEntryTy(), e0)), func(he proof.Term) proof.Term {
										hnbOk := tEqSubst(bufTy, b, mkList(chEntryTy(), e0), func(x proof.Term) proof.Term { return tEq(bufTy, nb, tApps(tC("List.append"), chEntryTy(), x, mkList(chEntryTy(), ent))) }, tRefl(bufTy, nb), he)
										ex := tExI(chEntryTy(), tLam("x0", chEntryTy(), func(x0 proof.Term) proof.Term {
											return tEx(chEntryTy(), tLam("x1", chEntryTy(), func(x1 proof.Term) proof.Term { return tEq(bufTy, nb, mkList(chEntryTy(), x0, x1)) }))
										}), e0, tExI(chEntryTy(), tLam("x1", chEntryTy(), func(x1 proof.Term) proof.Term { return tEq(bufTy, nb, mkList(chEntryTy(), e0, x1)) }), ent, hnbOk))
										return tOrInr(nc0, tOr(nc1, nc2), tOrInr(nc1, nc2, tAndI(tEq(natTy(), tApp(tC("Nat.succ"), s), sr2), buf2P(nb), tCong(natTy(), natTy(), tC("Nat.succ"), s, sr1, hs), ex)))
									})
								}), hb)
						})
						b2 := tLam("h2", c2, func(h2 proof.Term) proof.Term {
							hb := tAndR(tEq(natTy(), s, sr2), buf2P(b), h2)
							return tExRec(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term {
								return tEx(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, b, mkList(chEntryTy(), e0, e1)) }))
							}), goal,
								tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term {
									return tLam("he0", tEx(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, b, mkList(chEntryTy(), e0, e1)) })), func(he0 proof.Term) proof.Term {
										return tExRec(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, b, mkList(chEntryTy(), e0, e1)) }), goal,
											tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term {
												return tLam("he", tEq(bufTy, b, mkList(chEntryTy(), e0, e1)), func(he proof.Term) proof.Term {
													bad := tEqSubst(bufTy, b, mkList(chEntryTy(), e0, e1), func(x proof.Term) proof.Term { return tEq(boolTy(), tApps(tC("P.lenLtb"), x, nat2), mkBool(true)) }, hlt, he)
													return tFalseRec(goal, boolFT(bad))
												})
											}), he0)
									})
								}), hb)
						})
						return tOrRec(c1, c2, goal, b1, b2, h12)
					})
					return tOrRec(c0, tOr(c1, c2), goal, b0, b12, hcb)
				})
			})
		}))
	chanPop := e.def("P.chan_pop",
		tPis([]tBnd{{"s", natTy()}, {"r", natTy()}, {"b", bufTy}, {"hd", chEntryTy()}, {"tl", bufTy}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(chanBufDef, v("s"), v("r"), v("b")),
				tArr(tEq(bufTy, v("b"), mkCons(chEntryTy(), v("hd"), v("tl"))),
					tApps(chanBufDef, v("s"), tApp(tC("Nat.succ"), v("r")), v("tl"))))
		}),
		tLams([]tBnd{{"s", natTy()}, {"r", natTy()}, {"b", bufTy}, {"hd", chEntryTy()}, {"tl", bufTy}}, func(v func(string) proof.Term) proof.Term {
			s, r, b, hd, tl := v("s"), v("r"), v("b"), v("hd"), v("tl")
			sr1 := tApp(tC("Nat.succ"), r)
			sr2 := tApp(tC("Nat.succ"), sr1)
			c0, c1, c2 := tAnd(tEq(natTy(), s, r), buf0P(b)), tAnd(tEq(natTy(), s, sr1), buf1P(b)), tAnd(tEq(natTy(), s, sr2), buf2P(b))
			nc0, nc1, nc2 := tAnd(tEq(natTy(), s, sr1), buf0P(tl)), tAnd(tEq(natTy(), s, sr2), buf1P(tl)), tAnd(tEq(natTy(), s, tApp(tC("Nat.succ"), sr2)), buf2P(tl))
			goal := tApps(chanBufDef, s, sr1, tl)
			return tLam("hcb", tApps(chanBufDef, s, r, b), func(hcb proof.Term) proof.Term {
				return tLam("hcons", tEq(bufTy, b, mkCons(chEntryTy(), hd, tl)), func(hcons proof.Term) proof.Term {
					b0 := tLam("h0", c0, func(h0 proof.Term) proof.Term {
						hb := tAndR(tEq(natTy(), s, r), buf0P(b), h0)
						bad := tEqTrans(bufTy, mkNil(chEntryTy()), b, mkCons(chEntryTy(), hd, tl), tEqSymm(bufTy, b, mkNil(chEntryTy()), hb), hcons)
						return tFalseRec(goal, tEqSubst(bufTy, mkNil(chEntryTy()), mkCons(chEntryTy(), hd, tl), isNilE, tTrueIntro(), bad))
					})
					b12 := tLam("h12", tOr(c1, c2), func(h12 proof.Term) proof.Term {
						b1 := tLam("h1", c1, func(h1 proof.Term) proof.Term {
							hs := tAndL(tEq(natTy(), s, sr1), buf1P(b), h1)
							hb := tAndR(tEq(natTy(), s, sr1), buf1P(b), h1)
							return tExRec(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term { return tEq(bufTy, b, mkList(chEntryTy(), e0)) }), goal,
								tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term {
									return tLam("he", tEq(bufTy, b, mkList(chEntryTy(), e0)), func(he proof.Term) proof.Term {
										eqC := tEqTrans(bufTy, mkCons(chEntryTy(), hd, tl), b, mkList(chEntryTy(), e0), tEqSymm(bufTy, b, mkCons(chEntryTy(), hd, tl), hcons), he)
										htl := tEqSubst(bufTy, mkCons(chEntryTy(), hd, tl), mkList(chEntryTy(), e0), func(x proof.Term) proof.Term { return tEq(bufTy, tl, tailOfE(x)) }, tRefl(bufTy, tl), eqC)
										return tOrInl(nc0, tOr(nc1, nc2), tAndI(tEq(natTy(), s, sr1), buf0P(tl), hs, htl))
									})
								}), hb)
						})
						b2 := tLam("h2", c2, func(h2 proof.Term) proof.Term {
							hs := tAndL(tEq(natTy(), s, sr2), buf2P(b), h2)
							hb := tAndR(tEq(natTy(), s, sr2), buf2P(b), h2)
							return tExRec(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term {
								return tEx(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, b, mkList(chEntryTy(), e0, e1)) }))
							}), goal,
								tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term {
									return tLam("he0", tEx(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, b, mkList(chEntryTy(), e0, e1)) })), func(he0 proof.Term) proof.Term {
										return tExRec(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, b, mkList(chEntryTy(), e0, e1)) }), goal,
											tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term {
												return tLam("he", tEq(bufTy, b, mkList(chEntryTy(), e0, e1)), func(he proof.Term) proof.Term {
													eqC := tEqTrans(bufTy, mkCons(chEntryTy(), hd, tl), b, mkList(chEntryTy(), e0, e1), tEqSymm(bufTy, b, mkCons(chEntryTy(), hd, tl), hcons), he)
													htl := tEqSubst(bufTy, mkCons(chEntryTy(), hd, tl), mkList(chEntryTy(), e0, e1), func(x proof.Term) proof.Term { return tEq(bufTy, tl, tailOfE(x)) }, tRefl(bufTy, tl), eqC)
													ex := tExI(chEntryTy(), tLam("x", chEntryTy(), func(x proof.Term) proof.Term { return tEq(bufTy, tl, mkList(chEntryTy(), x)) }), e1, htl)
													return tOrInr(nc0, tOr(nc1, nc2), tOrInl(nc1, nc2, tAndI(tEq(natTy(), s, sr2), buf1P(tl), hs, ex)))
												})
											}), he0)
									})
								}), hb)
						})
						return tOrRec(c1, c2, goal, b1, b2, h12)
					})
					return tOrRec(c0, tOr(c1, c2), goal, b0, b12, hcb)
				})
			})
		}))
	chanPopGe := e.def("P.chan_pop_ge",
		tPis([]tBnd{{"s", natTy()}, {"r", natTy()}, {"b", bufTy}, {"hd", chEntryTy()}, {"tl", bufTy}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(chanBufDef, v("s"), v("r"), v("b")),
				tArr(tEq(bufTy, v("b"), mkCons(chEntryTy(), v("hd"), v("tl"))), natLt(v("r"), v("s"))))
		}),
		tLams([]tBnd{{"s", natTy()}, {"r", natTy()}, {"b", bufTy}, {"hd", chEntryTy()}, {"tl", bufTy}}, func(v func(string) proof.Term) proof.Term {
			s, r, b, hd, tl := v("s"), v("r"), v("b"), v("hd"), v("tl")
			sr1 := tApp(tC("Nat.succ"), r)
			sr2 := tApp(tC("Nat.succ"), sr1)
			c0, c1, c2 := tAnd(tEq(natTy(), s, r), buf0P(b)), tAnd(tEq(natTy(), s, sr1), buf1P(b)), tAnd(tEq(natTy(), s, sr2), buf2P(b))
			goal := natLt(r, s)
			return tLam("hcb", tApps(chanBufDef, s, r, b), func(hcb proof.Term) proof.Term {
				return tLam("hcons", tEq(bufTy, b, mkCons(chEntryTy(), hd, tl)), func(hcons proof.Term) proof.Term {
					b0 := tLam("h0", c0, func(h0 proof.Term) proof.Term {
						hb := tAndR(tEq(natTy(), s, r), buf0P(b), h0)
						bad := tEqTrans(bufTy, mkNil(chEntryTy()), b, mkCons(chEntryTy(), hd, tl), tEqSymm(bufTy, b, mkNil(chEntryTy()), hb), hcons)
						return tFalseRec(goal, tEqSubst(bufTy, mkNil(chEntryTy()), mkCons(chEntryTy(), hd, tl), isNilE, tTrueIntro(), bad))
					})
					b12 := tLam("h12", tOr(c1, c2), func(h12 proof.Term) proof.Term {
						b1 := tLam("h1", c1, func(h1 proof.Term) proof.Term {
							hs := tAndL(tEq(natTy(), s, sr1), buf1P(b), h1)
							return tEqSubst(natTy(), sr1, s, func(x proof.Term) proof.Term { return natLe(sr1, x) }, natLeRefl(sr1), tEqSymm(natTy(), s, sr1, hs))
						})
						b2 := tLam("h2", c2, func(h2 proof.Term) proof.Term {
							hs := tAndL(tEq(natTy(), s, sr2), buf2P(b), h2)
							return tEqSubst(natTy(), sr2, s, func(x proof.Term) proof.Term { return natLe(sr1, x) }, natLeStep(sr1, sr1, natLeRefl(sr1)), tEqSymm(natTy(), s, sr2, hs))
						})
						return tOrRec(c1, c2, goal, b1, b2, h12)
					})
					return tOrRec(c0, tOr(c1, c2), goal, b0, b12, hcb)
				})
			})
		}))
	chanClosedEq := e.def("P.chan_closed_eq",
		tPis([]tBnd{{"s", natTy()}, {"r", natTy()}, {"b", bufTy}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(chanBufDef, v("s"), v("r"), v("b")),
				tArr(tEq(bufTy, v("b"), mkNil(chEntryTy())), tEq(natTy(), v("s"), v("r"))))
		}),
		tLams([]tBnd{{"s", natTy()}, {"r", natTy()}, {"b", bufTy}}, func(v func(string) proof.Term) proof.Term {
			s, r, b := v("s"), v("r"), v("b")
			sr1 := tApp(tC("Nat.succ"), r)
			sr2 := tApp(tC("Nat.succ"), sr1)
			c0, c1, c2 := tAnd(tEq(natTy(), s, r), buf0P(b)), tAnd(tEq(natTy(), s, sr1), buf1P(b)), tAnd(tEq(natTy(), s, sr2), buf2P(b))
			goal := tEq(natTy(), s, r)
			return tLam("hcb", tApps(chanBufDef, s, r, b), func(hcb proof.Term) proof.Term {
				return tLam("hnil", tEq(bufTy, b, mkNil(chEntryTy())), func(hnil proof.Term) proof.Term {
					b0 := tLam("h0", c0, func(h0 proof.Term) proof.Term { return tAndL(tEq(natTy(), s, r), buf0P(b), h0) })
					b12 := tLam("h12", tOr(c1, c2), func(h12 proof.Term) proof.Term {
						b1 := tLam("h1", c1, func(h1 proof.Term) proof.Term {
							hb := tAndR(tEq(natTy(), s, sr1), buf1P(b), h1)
							return tExRec(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term { return tEq(bufTy, b, mkList(chEntryTy(), e0)) }), goal,
								tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term {
									return tLam("he", tEq(bufTy, b, mkList(chEntryTy(), e0)), func(he proof.Term) proof.Term {
										bad := tEqTrans(bufTy, mkNil(chEntryTy()), b, mkList(chEntryTy(), e0), tEqSymm(bufTy, b, mkNil(chEntryTy()), hnil), he)
										return tFalseRec(goal, tEqSubst(bufTy, mkNil(chEntryTy()), mkList(chEntryTy(), e0), isNilE, tTrueIntro(), bad))
									})
								}), hb)
						})
						b2 := tLam("h2", c2, func(h2 proof.Term) proof.Term {
							hb := tAndR(tEq(natTy(), s, sr2), buf2P(b), h2)
							return tExRec(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term {
								return tEx(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, b, mkList(chEntryTy(), e0, e1)) }))
							}), goal,
								tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term {
									return tLam("he0", tEx(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, b, mkList(chEntryTy(), e0, e1)) })), func(he0 proof.Term) proof.Term {
										return tExRec(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, b, mkList(chEntryTy(), e0, e1)) }), goal,
											tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term {
												return tLam("he", tEq(bufTy, b, mkList(chEntryTy(), e0, e1)), func(he proof.Term) proof.Term {
													bad := tEqTrans(bufTy, mkNil(chEntryTy()), b, mkList(chEntryTy(), e0, e1), tEqSymm(bufTy, b, mkNil(chEntryTy()), hnil), he)
													return tFalseRec(goal, tEqSubst(bufTy, mkNil(chEntryTy()), mkList(chEntryTy(), e0, e1), isNilE, tTrueIntro(), bad))
												})
											}), he0)
									})
								}), hb)
						})
						return tOrRec(c1, c2, goal, b1, b2, h12)
					})
					return tOrRec(c0, tOr(c1, c2), goal, b0, b12, hcb)
				})
			})
		}))

	// =========================================================================
	// Parse funcs from pTerm & intern helpers
	// =========================================================================
	funcs := tParseFuncs(pTerm)
	fnFull := map[int]proof.Term{}
	{
		_, pa := tUnfold(pTerm)
		fs, _ := tDecodeList(pa[2])
		for _, f := range fs {
			_, fa := tUnfold(f)
			fid, _ := tDecodeNat(fa[0])
			fnFull[fid] = e.def(fmt.Sprintf("P.fn_%d", fid), funcTy(), rewriteBVs(f))
		}
	}
	var termKey func(t proof.Term, b *strings.Builder)
	termKey = func(t proof.Term, b *strings.Builder) {
		b.WriteString(t.Kind)
		switch t.Kind {
		case "const":
			b.WriteByte(':')
			b.WriteString(t.Name)
		case "var":
			fmt.Fprintf(b, ":%d", t.Index)
		case "app":
			b.WriteByte('(')
			if t.Fn != nil { termKey(*t.Fn, b) }
			b.WriteByte(' ')
			if t.Arg != nil { termKey(*t.Arg, b) }
			b.WriteByte(')')
		case "lam", "pi":
			b.WriteByte('[')
			if t.Type != nil { termKey(*t.Type, b) }
			b.WriteByte(';')
			if t.Body != nil { termKey(*t.Body, b) }
			b.WriteByte(']')
		case "let":
			b.WriteByte('{')
			if t.Type != nil { termKey(*t.Type, b) }
			b.WriteByte(';')
			if t.Val != nil { termKey(*t.Val, b) }
			b.WriteByte(';')
			if t.Body != nil { termKey(*t.Body, b) }
			b.WriteByte('}')
		case "sort":
			b.WriteByte('@')
			fmt.Fprintf(b, "%v", t.Level)
		default:
			fmt.Fprintf(b, ":%v", t)
		}
	}
	termCache := map[string]proof.Term{}
	symCnt := map[string]int{}
	intern := func(prefix string, ty proof.Term, tm proof.Term) proof.Term {
		if tm.Kind == "const" && len(tm.Name) >= 2 && (tm.Name[:2] == "T." || tm.Name[:2] == "P.") {
			return tm
		}
		if tm.Kind == "const" && len(tm.Levels) == 0 && tm.Name == "CoreGo.Stmt.skip" {
			return tm
		}
		var sb strings.Builder
		sb.WriteString(prefix)
		sb.WriteByte('|')
		termKey(tm, &sb)
		key := sb.String()
		if c, ok := termCache[key]; ok {
			return c
		}
		symCnt[prefix]++
		c := e.def(fmt.Sprintf("P.%s_%d", prefix, symCnt[prefix]), ty, rewriteBVs(tm))
		termCache[key] = c
		return c
	}
	internStmt := func(st proof.Term) proof.Term { return intern("st", stmtTy(), st) }
	_ = intern
	internFS := func(fs []tFrame) proof.Term { return intern("fs", listTy(frTy()), tBuildFrames(fs)) }

	emptyH := mkNil(prodTy(natTy(), valTy()))
	emptyMu := mkNil(prodTy(natTy(), muTy()))
	emptyCh := mkNil(prodTy(natTy(), chTy()))
	emptyAV := mkNil(prodTy(natTy(), vcTy()))
	emptyPS := mkNil(accTy())
	emptyObs := mkNil(valTy())
	emptyDS := mkNil(defTy())
	emptyFS := mkNil(frTy())
	pNone := tC("CoreGo.PanicState.none")
	gChDef := e.def("P.gch", tArrs(chMapTy(), natTy(), gTy()),
		tLams([]tBnd{{"cs", chMapTy()}, {"na", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return mkG(emptyH, emptyMu, v("cs"), emptyAV, emptyPS, v("na"), emptyObs)
		}))
	cs1Def := e.def("P.cs1", tArrs(boolTy(), bufTy, vcTy(), chMapTy()),
		tLams([]tBnd{{"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return mkList(prodTy(natTy(), chTy()), mkPair(natTy(), chTy(), nat0, tApps(tC("CoreGo.ChanState.mk"), nat2, v("cl"), v("buf"), v("cvc"))))
		}))
	l1Def := e.def("P.l1", tArrs(heapTy(), vcTy(), listTy(frTy()), locTy()),
		tLams([]tBnd{{"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			return mkLoc(v("lh"), emptyDS, pNone, v("vc"), v("fs"))
		}))
	mkGCh := func(cs, na proof.Term) proof.Term { return tApps(gChDef, cs, na) }
	mkCS1 := func(cl, buf, cvc proof.Term) proof.Term { return tApps(cs1Def, cl, buf, cvc) }
	mkLocFree := func(lh, vc, fs proof.Term) proof.Term { return tApps(l1Def, lh, vc, fs) }
	g1Def := e.def("P.g1", tArrs(boolTy(), bufTy, vcTy(), gTy()),
		tLams([]tBnd{{"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)
		}))
	c1Def := e.def("P.c1", tArrs(stmtTy(), heapTy(), vcTy(), listTy(frTy()), boolTy(), bufTy, vcTy(), cfgTy()),
		tLams([]tBnd{{"s", stmtTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return mkRunCfg(v("s"), mkLocFree(v("lh"), v("vc"), v("fs")), tApps(g1Def, v("cl"), v("buf"), v("cvc")))
		}))
	th0Def := e.def("P.th0", tArrs(stmtTy(), heapTy(), vcTy(), listTy(frTy()), thTy()),
		tLams([]tBnd{{"s", stmtTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			return mkTh(nat0, v("s"), mkLocFree(v("lh"), v("vc"), v("fs")))
		}))
	sr1Def := e.def("P.sr1", tArrs(thTy(), ths, boolTy(), bufTy, vcTy(), sysCfgTy()),
		tLams([]tBnd{{"th", thTy()}, {"after", ths}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return mkSysRun(mkCons(thTy(), v("th"), v("after")), tApps(g1Def, v("cl"), v("buf"), v("cvc")))
		}))
	st0Def := e.def("P.st0", tArrs(stmtTy(), heapTy(), vcTy(), listTy(frTy()), boolTy(), bufTy, vcTy(), cfgTy(), tProp),
		tLams([]tBnd{{"s", stmtTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return mkStep(p, nat0, tApps(c1Def, v("s"), v("lh"), v("vc"), v("fs"), v("cl"), v("buf"), v("cvc")), v("c2"))
		}))
	isNatZero := func(t proof.Term) bool {
		nm, ok := tConstName(t)
		return ok && (nm == "Nat.zero" || nm == "G.n_0")
	}
	isNatOne := func(t proof.Term) bool {
		if nm, ok := tConstName(t); ok && nm == "G.n_1" {
			return true
		}
		hd, as := tUnfold(t)
		nm, ok := tConstName(hd)
		return ok && nm == "Nat.succ" && len(as) == 1 && isNatZero(as[0])
	}
	_ = st0Def
	tFoldShortFn = func(t proof.Term) proof.Term {
		hd, as := tUnfold(t)
		nm, ok := tConstName(hd)
		if !ok {
			return t
		}
		switch nm {
		case "P.gch":
			if len(as) == 2 && isNatOne(as[1]) {
				ch, cas := tUnfold(as[0])
				if cnm, cok := tConstName(ch); cok && cnm == "P.cs1" && len(cas) == 3 {
					return tApps(g1Def, cas[0], cas[1], cas[2])
				}
			}
		case "CoreGo.Config.running":
			if len(as) == 3 {
				lh, las := tUnfold(as[1])
				gh, gas := tUnfold(as[2])
				lnm, lok := tConstName(lh)
				gnm, gok := tConstName(gh)
				if lok && lnm == "P.l1" && len(las) == 3 && gok && gnm == "P.g1" && len(gas) == 3 {
					return tApps(c1Def, as[0], las[0], las[1], las[2], gas[0], gas[1], gas[2])
				}
			}
		case "CoreGo.ThreadState.mk":
			if len(as) == 3 && isNatZero(as[0]) {
				lh, las := tUnfold(as[2])
				if lnm, lok := tConstName(lh); lok && lnm == "P.l1" && len(las) == 3 {
					return tApps(th0Def, as[1], las[0], las[1], las[2])
				}
			}
		case "CoreGo.SysConfig.running":
			if len(as) == 2 {
				lh, las := tUnfold(as[0])
				gh, gas := tUnfold(as[1])
				lnm, lok := tConstName(lh)
				gnm, gok := tConstName(gh)
				if lok && lnm == "List.cons" && len(las) == 3 && gok && gnm == "P.g1" && len(gas) == 3 {
					return tApps(sr1Def, las[1], las[2], gas[0], gas[1], gas[2])
				}
			}
		case "CoreGo.Step":
			if len(as) == 4 && isNatZero(as[1]) {
				pt, pok := tConstName(as[0])
				ch, cas := tUnfold(as[2])
				cnm, cok := tConstName(ch)
				if pok && pt == "T.P" && cok && cnm == "P.c1" && len(cas) == 7 {
					return tApps(st0Def, cas[0], cas[1], cas[2], cas[3], cas[4], cas[5], cas[6], as[3])
				}
			}
		}
		return t
	}
	defer func() { tFoldShortFn = nil }()
	buildLHWithFree10 := func(lh []tKV, free10 bool, v10Var proof.Term) proof.Term {
		cur := emptyH
		for i := len(lh) - 1; i >= 0; i-- {
			v := rewriteBVs(lh[i].v)
			if free10 && lh[i].k == 10 {
				v = v10Var
			}
			cur = mkCons(prodTy(natTy(), valTy()), mkPair(natTy(), valTy(), rewriteBVs(mkNat(lh[i].k)), v), cur)
		}
		return cur
	}
	noExprRaceNil := func(tidT, vcT, ex proof.Term) proof.Term {
		var rec func(proof.Term) proof.Term
		rec = func(e proof.Term) proof.Term {
			hd, as := tUnfold(e)
			nm, _ := tConstName(hd)
			switch nm {
			case "CoreGo.Expr.ident":
				return tApps(tC("CoreGo.NoExprGlobalRace.ident"), emptyPS, vcT, tidT, as[0], as[1])
			case "CoreGo.Expr.lit":
				return tApps(tC("CoreGo.NoExprGlobalRace.lit"), emptyPS, vcT, tidT, rewriteBVs(as[0]))
			case "CoreGo.Expr.unary":
				return tApps(tC("CoreGo.NoExprGlobalRace.unary"), emptyPS, emptyPS, vcT, tidT, as[0], as[1], rec(as[1]))
			case "CoreGo.Expr.binary":
				return tApps(tC("CoreGo.NoExprGlobalRace.binary"), emptyPS, emptyPS, emptyPS, vcT, tidT, as[0], as[1], as[2], rec(as[1]), rec(as[2]))
			default:
				panic("pipeline noExprRaceNil: " + nm)
			}
		}
		return rec(ex)
	}
	noListRaceNil := func(tidT, vcT, el proof.Term) proof.Term {
		es, _ := tDecodeList(el)
		res := tApps(tC("CoreGo.NoExprListGlobalRace.nil"), emptyPS, vcT, tidT)
		tail := mkNil(exprTy())
		for i := len(es) - 1; i >= 0; i-- {
			res = tApps(tC("CoreGo.NoExprListGlobalRace.cons"), emptyPS, emptyPS, emptyPS, vcT, tidT, es[i], tail, noExprRaceNil(tidT, vcT, es[i]), res)
			tail = mkCons(exprTy(), es[i], tail)
		}
		return res
	}
	// EvalEq builder (handles free v10 safely because 10 is never read)
	var evalEqBuild func(lhT, ex proof.Term, lhGo []tKV) (proof.Term, proof.Term)
	evalEqBuild = func(lhT, ex proof.Term, lhGo []tKV) (proof.Term, proof.Term) {
		hd, as := tUnfold(ex)
		nm, _ := tConstName(hd)
		switch nm {
		case "CoreGo.Expr.lit":
			lhd, la := tUnfold(as[0])
			lnm, _ := tConstName(lhd)
			if lnm == "CoreGo.Lit.int" {
				bv := rewriteBVs(la[0])
				v := tApps(tC("CoreGo.Val.int"), bv, la[1])
				return v, tApps(tC("CoreGo.EvalEq.litInt"), lhT, emptyH, bv, la[1])
			}
			v := tApp(tC("CoreGo.Val.bool"), la[0])
			return v, tApps(tC("CoreGo.EvalEq.litBool"), lhT, emptyH, la[0])
		case "CoreGo.Expr.ident":
			id, _ := tDecodeNat(as[0])
			v, ok := tHeapLookup(lhGo, id)
			if !ok {
				panic(fmt.Sprintf("pipeline eval ident %d missing", id))
			}
			vR := rewriteBVs(v)
			return vR, tApps(tC("CoreGo.EvalEq.ident"), lhT, emptyH, as[0], as[1])
		case "CoreGo.Expr.unary":
			uv, uprf := evalEqBuild(lhT, as[1], lhGo)
			_, uva := tUnfold(uv)
			b, _ := tDecodeBool(uva[0])
			rv := tApp(tC("CoreGo.Val.bool"), mkBool(!b))
			return rv, tApps(tC("CoreGo.EvalEq.unary"), lhT, emptyH, as[0], as[1], uv, mkSome(valTy(), rv), uprf,
				tApps(tC("CoreGo.EvalUnOpEq.mk"), as[0], uv, mkSome(valTy(), rv), tRefl(optTy(valTy()), mkSome(valTy(), rv))))
		case "CoreGo.Expr.binary":
			lv, lprf := evalEqBuild(lhT, as[1], lhGo)
			rv, rprf := evalEqBuild(lhT, as[2], lhGo)
			opNm, _ := tConstName(as[0])
			_, lva := tUnfold(lv)
			_, rva := tUnfold(rv)
			decodeBV := func(t proof.Term) uint64 {
				if u, ok := tDecodeBV64(t); ok {
					return u
				}
				if t.Kind == "const" {
					for u, c := range bvCache {
						if c.Name == t.Name {
							return u
						}
					}
				}
				panic("evalEqBuild: cannot decode bv " + t.Kind + " " + t.Name)
			}
			mkRawBits := func(u uint64) proof.Term {
				bits := make([]proof.Term, 64)
				for i := 0; i < 64; i++ {
					bits[i] = mkBool(((u >> uint(i)) & 1) != 0)
				}
				return mkList(boolTy(), bits...)
			}
			var out, binPrf proof.Term
			switch opNm {
			case "CoreGo.BinOp.le":
				lU := decodeBV(lva[0])
				rU := decodeBV(rva[0])
				wT, s1T, s2T := tC("CoreGo.BitWidth.w64"), lva[1], rva[1]
				bs1T, bs2T := mkRawBits(lU), mkRawBits(rU)
				rb := mkBool(int64(lU) <= int64(rU))
				out = tApp(tC("CoreGo.Val.bool"), rb)
				binPrf = tApps(tC("CoreGo.EvalBinOpEq.le"), wT, s1T, s2T, bs1T, bs2T, rb, tRefl(boolTy(), rb))
			case "CoreGo.BinOp.lt":
				lU := decodeBV(lva[0])
				rU := decodeBV(rva[0])
				wT, s1T, s2T := tC("CoreGo.BitWidth.w64"), lva[1], rva[1]
				bs1T, bs2T := mkRawBits(lU), mkRawBits(rU)
				rb := mkBool(int64(lU) < int64(rU))
				out = tApp(tC("CoreGo.Val.bool"), rb)
				binPrf = tApps(tC("CoreGo.EvalBinOpEq.lt"), wT, s1T, s2T, bs1T, bs2T, rb, tRefl(boolTy(), rb))
			case "CoreGo.BinOp.eq":
				var eq bool
				lhd, _ := tUnfold(lv)
				if lnm, _ := tConstName(lhd); lnm == "CoreGo.Val.bool" {
					lb, _ := tDecodeBool(lva[0])
					rb0, _ := tDecodeBool(rva[0])
					eq = lb == rb0
				} else {
					eq = decodeBV(lva[0]) == decodeBV(rva[0])
				}
				rb := mkBool(eq)
				out = tApp(tC("CoreGo.Val.bool"), rb)
				binPrf = tApps(tC("CoreGo.EvalBinOpEq.eq"), lv, rv, rb, tRefl(boolTy(), rb))
			case "CoreGo.BinOp.add":
				lU := decodeBV(lva[0])
				rU := decodeBV(rva[0])
				wT, s1T, s2T := tC("CoreGo.BitWidth.w64"), lva[1], rva[1]
				bs1T, bs2T := mkRawBits(lU), mkRawBits(rU)
				var mkBitsAdd func(c bool, i int) (proof.Term, proof.Term)
				mkBitsAdd = func(c bool, i int) (proof.Term, proof.Term) {
					if i == 64 {
						return mkNil(boolTy()), tApps(tC("CoreGo.BitsAddRel.nil"), mkBool(c), mkNil(boolTy()))
					}
					x := ((lU >> uint(i)) & 1) != 0
					y := ((rU >> uint(i)) & 1) != 0
					c2 := (x && y) || (x && c) || (y && c)
					sum := (x != y) != c
					rs, hr := mkBitsAdd(c2, i+1)
					as := make([]proof.Term, 63-i)
					bs := make([]proof.Term, 63-i)
					for j := i + 1; j < 64; j++ {
						as[j-i-1] = mkBool(((lU >> uint(j)) & 1) != 0)
						bs[j-i-1] = mkBool(((rU >> uint(j)) & 1) != 0)
					}
					return mkCons(boolTy(), mkBool(sum), rs), tApps(tC("CoreGo.BitsAddRel.cons1"), mkBool(c), mkBool(x), mkBool(y), mkList(boolTy(), as...), mkList(boolTy(), bs...), rs, hr)
				}
				bs3, hAdd := mkBitsAdd(false, 0)
				out = tApps(tC("CoreGo.Val.int"), tApps(tC("CoreGo.BitVec.mk"), wT, bs3), s1T)
				binPrf = tApps(tC("CoreGo.EvalBinOpEq.add"), wT, s1T, s2T, bs1T, bs2T, bs3, hAdd)
			default:
				panic("pipeline unsupported binop: " + opNm)
			}
			return out, tApps(tC("CoreGo.EvalEq.binary"), lhT, emptyH, as[0], as[1], as[2], lv, rv, mkSome(valTy(), out), lprf, rprf, binPrf)
		default:
			panic("pipeline unsupported expr: " + nm)
		}
	}
	// Invert EvalEq on concrete lh (where 10 may be free) -> Eq opt(val) (eval lh [] e) (some v)
		evalEqInv := func(lhT, ex proof.Term, lhGo []tKV, r, hEv proof.Term) proof.Term {
		v, _ := evalEqBuild(lhT, ex, lhGo)
		return tEqTrans(optTy(valTy()), mkSome(valTy(), v), tApps(tC("CoreGo.eval"), lhT, emptyH, ex), r,
			tRefl(optTy(valTy()), mkSome(valTy(), v)), evalToFn(lhT, emptyH, ex, r, hEv))
	}

	// =========================================================================
	// Build exact state graphs via Go-side AST stepping (ZERO Cartesian product)
	// =========================================================================
	type pEdge struct {
		kind string // "step","recvOk","recvClosed","send","close","go","done"
		to   int
		// extra metadata
	}
	type pNode struct {
		stmt   proof.Term
		lh     []tKV
		fs     []tFrame
		free10 bool
		recvd  int  // main
		doneCl bool // main (true after recvClosed)
		sent   int  // prod
		closed bool // prod
		na     int  // pre
		hasCh  bool // pre
		edges  []pEdge
		rank   int
	}
	buildNodes := func(start pNode, isProd bool, isPre bool) []pNode {
		var nodes []pNode
		keyToIdx := map[string]int{}
		nodeKey := func(n pNode) string {
			return fmt.Sprintf("%v|%v|%v|%v|%d|%v|%d|%v|%d|%v", n.stmt, n.lh, n.fs, n.free10, n.recvd, n.doneCl, n.sent, n.closed, n.na, n.hasCh)
		}
		add := func(n pNode) int {
			k := nodeKey(n)
			if i, ok := keyToIdx[k]; ok {
				return i
			}
			i := len(nodes)
			keyToIdx[k] = i
			nodes = append(nodes, n)
			return i
		}
		// Compute single step successor(s) of a statement (pure Go)
		var stepStmt func(n pNode, edges *[]pEdge, s proof.Term, wrap func(proof.Term) proof.Term)
		stepStmt = func(n pNode, edges *[]pEdge, s proof.Term, wrap func(proof.Term) proof.Term) {
			hd, as := tUnfold(s)
			nm, _ := tConstName(hd)
			switch nm {
			case "CoreGo.Stmt.skip":
				*edges = append(*edges, pEdge{kind: "done", to: -1})
			case "CoreGo.Stmt.seq":
				s1, s2 := as[0], as[1]
				hd1, a1 := tUnfold(s1)
				nm1, _ := tConstName(hd1)
				if nm1 == "CoreGo.Stmt.skip" {
					n2 := n
					n2.stmt = wrap(s2)
					*edges = append(*edges, pEdge{kind: "step", to: add(n2)})
					return
				}
				if nm1 == "CoreGo.Stmt.returnRun" {
					n2 := n
					n2.stmt = wrap(s1)
					*edges = append(*edges, pEdge{kind: "step", to: add(n2)})
					return
				}
				if nm1 == "CoreGo.Stmt.branch" {
					n2 := n
					n2.stmt = wrap(s1)
					*edges = append(*edges, pEdge{kind: "step", to: add(n2)})
					return
				}
				_ = a1
				stepStmt(n, edges, s1, func(x proof.Term) proof.Term { return wrap(tApps(tC("CoreGo.Stmt.seq"), x, s2)) })
			case "CoreGo.Stmt.callRun":
				dstsT, bd := as[0], as[1]
				hdB, aB := tUnfold(bd)
				nmB, _ := tConstName(hdB)
				if nmB == "CoreGo.Stmt.returnRun" {
					resEs, _ := tDecodeList(aB[0])
					top := n.fs[0]
					newLH := top.lh
					for i := len(top.dsts) - 1; i >= 0; i-- {
						newLH = tHeapWrite(newLH, top.dsts[i], tEvalExprGo(n.lh, nil, resEs[i]))
					}
					n2 := n
					n2.stmt = wrap(tC("CoreGo.Stmt.skip"))
					n2.lh = newLH
					n2.fs = n.fs[1:]
					n2.free10 = false
					*edges = append(*edges, pEdge{kind: "step", to: add(n2)})
					return
				}
				stepStmt(n, edges, bd, func(x proof.Term) proof.Term { return wrap(tApps(tC("CoreGo.Stmt.callRun"), dstsT, x)) })
			case "CoreGo.Stmt.forRun":
				cOpt, b, cur := as[0], as[1], as[2]
				hdC, _ := tUnfold(cur)
				nmC, _ := tConstName(hdC)
				if nmC == "CoreGo.Stmt.skip" {
					n2 := n
					n2.stmt = wrap(tApps(tC("CoreGo.Stmt.for"), cOpt, b))
					*edges = append(*edges, pEdge{kind: "step", to: add(n2)})
					return
				}
				if nmC == "CoreGo.Stmt.branch" {
					n2 := n
					n2.stmt = wrap(tC("CoreGo.Stmt.skip"))
					*edges = append(*edges, pEdge{kind: "step", to: add(n2)})
					return
				}
				stepStmt(n, edges, cur, func(x proof.Term) proof.Term { return wrap(tApps(tC("CoreGo.Stmt.forRun"), cOpt, b, x)) })
			case "CoreGo.Stmt.decl":
				id, _ := tDecodeNat(as[0])
				zv := tZeroVal(as[1])
				n2 := n
				n2.stmt = wrap(tC("CoreGo.Stmt.skip"))
				n2.lh = tHeapWrite(n.lh, id, zv)
				if id == 10 {
					n2.free10 = false
				}
				*edges = append(*edges, pEdge{kind: "step", to: add(n2)})
			case "CoreGo.Stmt.assign":
				_, la := tUnfold(as[0])
				dst, _ := tDecodeNat(la[0])
				rhd, _ := tUnfold(as[1])
				rnm, _ := tConstName(rhd)
				if rnm == "CoreGo.Expr.makeChan" {
					n2 := n
					n2.stmt = wrap(tC("CoreGo.Stmt.skip"))
					n2.lh = tHeapWrite(n.lh, dst, tApp(tC("CoreGo.Val.chan"), mkNat(n.na)))
					n2.na = n.na + 1
					n2.hasCh = true
					*edges = append(*edges, pEdge{kind: "step", to: add(n2)})
					return
				}
				v := tEvalExprGo(n.lh, nil, as[1])
				n2 := n
				n2.stmt = wrap(tC("CoreGo.Stmt.skip"))
				n2.lh = tHeapWrite(n.lh, dst, v)
				*edges = append(*edges, pEdge{kind: "step", to: add(n2)})
			case "CoreGo.Stmt.if":
				cv := tEvalExprGo(n.lh, nil, as[0])
				_, ca := tUnfold(cv)
				cb, _ := tDecodeBool(ca[0])
				n2 := n
				if cb {
					n2.stmt = wrap(as[1])
				} else {
					n2.stmt = wrap(as[2])
				}
				*edges = append(*edges, pEdge{kind: "step", to: add(n2)})
			case "CoreGo.Stmt.for":
				cOpt, b := as[0], as[1]
				ohd, oa := tUnfold(cOpt)
				onm, _ := tConstName(ohd)
				if onm == "Option.none" {
					n2 := n
					n2.stmt = wrap(tApps(tC("CoreGo.Stmt.forRun"), cOpt, b, b))
					*edges = append(*edges, pEdge{kind: "step", to: add(n2)})
					return
				}
				cv := tEvalExprGo(n.lh, nil, oa[1])
				_, ca := tUnfold(cv)
				cb, _ := tDecodeBool(ca[0])
				n2 := n
				if cb {
					n2.stmt = wrap(tApps(tC("CoreGo.Stmt.forRun"), cOpt, b, b))
				} else {
					n2.stmt = wrap(tC("CoreGo.Stmt.skip"))
				}
				*edges = append(*edges, pEdge{kind: "step", to: add(n2)})
			case "CoreGo.Stmt.call":
				dstTerms, _ := tDecodeList(as[0])
				var dsts []int
				for _, dt := range dstTerms {
					d, _ := tDecodeNat(dt)
					dsts = append(dsts, d)
				}
				fid, _ := tDecodeNat(as[1])
				argEs, _ := tDecodeList(as[2])
				var argVs []proof.Term
				for _, ae := range argEs {
					argVs = append(argVs, tEvalExprGo(n.lh, nil, ae))
				}
				fn := funcs[fid]
				var calleeH []tKV
				for i := len(fn.params) - 1; i >= 0; i-- {
					calleeH = tHeapWrite(calleeH, fn.params[i], argVs[i])
				}
				n2 := n
				n2.stmt = wrap(tApps(tC("CoreGo.Stmt.callRun"), as[0], fn.body))
				n2.lh = calleeH
				n2.fs = append([]tFrame{{dsts: dsts, lh: n.lh, pan: pNone}}, n.fs...)
				*edges = append(*edges, pEdge{kind: "step", to: add(n2)})
			case "CoreGo.Stmt.return":
				n2 := n
				n2.stmt = wrap(tApp(tC("CoreGo.Stmt.returnRun"), as[0]))
				*edges = append(*edges, pEdge{kind: "step", to: add(n2)})
			case "CoreGo.Stmt.assert":
				n2 := n
				n2.stmt = wrap(tC("CoreGo.Stmt.skip"))
				*edges = append(*edges, pEdge{kind: "step", to: add(n2)})
			case "CoreGo.Stmt.go":
				// PreSpawn stops at go; postSpawn starts at wrap(skip)
				n2 := n
				n2.stmt = wrap(tC("CoreGo.Stmt.skip"))
				*edges = append(*edges, pEdge{kind: "go", to: -1})
				_ = n2
			case "CoreGo.Stmt.recvOk":
				valDst, _ := tDecodeNat(as[0])
				okDst, _ := tDecodeNat(as[1])
				if n.recvd < 3 {
					nOk := n
					nOk.stmt = wrap(tC("CoreGo.Stmt.skip"))
					nOk.lh = tHeapWrite(tHeapWrite(n.lh, valDst, tApps(tC("CoreGo.Val.int"), mkBV64(0), mkBool(true))), okDst, tApp(tC("CoreGo.Val.bool"), mkBool(true)))
					nOk.free10 = true
					nOk.recvd = n.recvd + 1
					*edges = append(*edges, pEdge{kind: "recvOk", to: add(nOk)})
				} else {
					nCl := n
					nCl.stmt = wrap(tC("CoreGo.Stmt.skip"))
					nCl.lh = tHeapWrite(tHeapWrite(n.lh, valDst, tC("CoreGo.Val.nil")), okDst, tApp(tC("CoreGo.Val.bool"), mkBool(false)))
					nCl.free10 = false
					nCl.doneCl = true
					*edges = append(*edges, pEdge{kind: "recvClosed", to: add(nCl)})
				}
			case "CoreGo.Stmt.send":
				if !isProd || n.sent >= 3 || n.closed {
					panic("unexpected send state")
				}
				n2 := n
				n2.stmt = wrap(tC("CoreGo.Stmt.skip"))
				n2.sent = n.sent + 1
				*edges = append(*edges, pEdge{kind: "send", to: add(n2)})
			case "CoreGo.Stmt.close":
				if !isProd || n.sent != 3 || n.closed {
					panic("unexpected close state")
				}
				n2 := n
				n2.stmt = wrap(tC("CoreGo.Stmt.skip"))
				n2.closed = true
				*edges = append(*edges, pEdge{kind: "close", to: add(n2)})
			default:
				panic("pipeline stepStmt unsupported: " + nm)
			}
		}
		add(start)
		for i := 0; i < len(nodes); i++ {
			cur := nodes[i]
			if isPre && len(cur.edges) > 0 {
				continue
			}
			tmp := cur
			tmp.edges = nil
			stepStmt(tmp, &tmp.edges, cur.stmt, func(x proof.Term) proof.Term { return x })
			nodes[i].edges = tmp.edges
			if isPre && len(tmp.edges) == 1 && tmp.edges[0].kind == "go" {
				// Leave go edge; caller connects postStart.
			}
		}
		// Compute acyclic ranks (done -> 1, go -> set later)
		changed := true
		for changed {
			changed = false
			for i := range nodes {
				r := 2
				for _, ed := range nodes[i].edges {
					if ed.to >= 0 && nodes[ed.to].rank+1 > r {
						r = nodes[ed.to].rank + 1
					}
				}
				if nodes[i].rank != r {
					nodes[i].rank = r
					changed = true
				}
			}
		}
		return nodes
	}

	preNodes := buildNodes(pNode{stmt: funcs[entryID].body}, false, true)
	// Find the pre node with "go" edge and construct postStart
	goIdx := -1
	for i, n := range preNodes {
		if len(n.edges) == 1 && n.edges[0].kind == "go" {
			goIdx = i
			break
		}
	}
	if goIdx < 0 {
		panic("pipeline: go statement not found in preNodes")
	}
	// Replace go stmt with skip to get main's postStart
	var replaceGo func(s proof.Term) (proof.Term, bool)
	replaceGo = func(s proof.Term) (proof.Term, bool) {
		hd, as := tUnfold(s)
		nm, _ := tConstName(hd)
		switch nm {
		case "CoreGo.Stmt.go":
			return tC("CoreGo.Stmt.skip"), true
		case "CoreGo.Stmt.seq":
			if s1p, ok := replaceGo(as[0]); ok {
				return tApps(tC("CoreGo.Stmt.seq"), s1p, as[1]), true
			}
		case "CoreGo.Stmt.callRun":
			if bp, ok := replaceGo(as[1]); ok {
				return tApps(tC("CoreGo.Stmt.callRun"), as[0], bp), true
			}
		}
		return s, false
	}
	mainStartStmt, ok := replaceGo(preNodes[goIdx].stmt)
	if !ok {
		panic("pipeline: replaceGo failed")
	}
	mainStart := preNodes[goIdx]
	mainStart.stmt = mainStartStmt
	mainStart.edges = nil
	mainStart.recvd = 0
	mainNodes := buildNodes(mainStart, false, false)

	prodStart := pNode{
		stmt: funcs[4].body,
		lh:   tHeapWrite(tHeapWrite(nil, 7, tApp(tC("CoreGo.Val.chan"), nat0)), 6, tApps(tC("CoreGo.Val.int"), mkBV64(3), mkBool(true))),
	}
	prodNodes := buildNodes(prodStart, true, false)

	// Recompute preNodes ranks so goIdx > mainNodes[0].rank + prodNodes[0].rank
	spawnTargetRank := mainNodes[0].rank + prodNodes[0].rank
	preNodes[goIdx].rank = spawnTargetRank + 1
	for i := goIdx - 1; i >= 0; i-- {
		r := 1
		for _, ed := range preNodes[i].edges {
			if ed.to >= 0 && preNodes[ed.to].rank+1 > r {
				r = preNodes[ed.to].rank + 1
			}
		}
		preNodes[i].rank = r
	}

	// =========================================================================
	// Emit modular predicates P.Pre_i, P.M_i, P.P_i & step/progress lemmas
	// =========================================================================
	mkPrePred := func(i int, n pNode) proof.Term {
		stT := internStmt(n.stmt)
		lhT := intern("lh", heapTy(), buildLHWithFree10(n.lh, false, proof.Term{}))
		fsT := internFS(n.fs)
		csT := emptyCh
		naT := nat0
		if n.hasCh {
			csT = mkCS1(mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
			naT = nat1
		}
		return e.def(fmt.Sprintf("P.Pre_%d", i), tArr(sysCfgTy(), tProp),
			tLam("c", sysCfgTy(), func(c proof.Term) proof.Term {
				return tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
					return tEq(sysCfgTy(), c, mkSysRun(mkList(thTy(), mkTh(nat0, stT, mkLocFree(lhT, vc, fsT))), mkGCh(csT, naT)))
				}))
			}))
	}
	mkMainPred := func(i int, n pNode) proof.Term {
		stT := internStmt(n.stmt)
		fsT := internFS(n.fs)
		if n.free10 {
			return e.def(fmt.Sprintf("P.M_%d", i), tArr(thTy(), tProp),
				tLam("th", thTy(), func(th proof.Term) proof.Term {
					return tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term {
							lhT := buildLHWithFree10(n.lh, true, v10)
							return tEq(thTy(), th, mkTh(nat0, stT, mkLocFree(lhT, vc, fsT)))
						}))
					}))
				}))
		}
		lhT := intern("lh", heapTy(), buildLHWithFree10(n.lh, false, proof.Term{}))
		return e.def(fmt.Sprintf("P.M_%d", i), tArr(thTy(), tProp),
			tLam("th", thTy(), func(th proof.Term) proof.Term {
				return tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
					return tEq(thTy(), th, mkTh(nat0, stT, mkLocFree(lhT, vc, fsT)))
				}))
			}))
	}
	mkProdPred := func(i int, n pNode) proof.Term {
		stT := internStmt(n.stmt)
		lhT := intern("lh", heapTy(), buildLHWithFree10(n.lh, false, proof.Term{}))
		return e.def(fmt.Sprintf("P.P_%d", i), tArr(thTy(), tProp),
			tLam("th", thTy(), func(th proof.Term) proof.Term {
				return tEx(natTy(), tLam("tid", natTy(), func(tid proof.Term) proof.Term {
					return tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tEq(thTy(), th, mkTh(tid, stT, mkLocFree(lhT, vc, emptyFS)))
					}))
				}))
			}))
	}
	prePreds := make([]proof.Term, len(preNodes))
	for i, n := range preNodes {
		prePreds[i] = mkPrePred(i, n)
	}
	mainPreds := make([]proof.Term, len(mainNodes))
	for i, n := range mainNodes {
		mainPreds[i] = mkMainPred(i, n)
	}
	prodPreds := make([]proof.Term, len(prodNodes))
	for i, n := range prodNodes {
		prodPreds[i] = mkProdPred(i, n)
	}

	// Build concrete Step witness for a single non-channel, non-go statement edge
	// Returns (nextStmt, nextLH, nextVC, nextCS, nextNA, hStep)
	var buildStepWitness func(n pNode, s, lhT, vcT, csT, naT, clT, bufT, cvcT proof.Term, tidT proof.Term, edKind string) (proof.Term, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term)
	buildStepWitness = func(n pNode, s, lhT, vcT, csT, naT, clT, bufT, cvcT, tidT proof.Term, edKind string) (proof.Term, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term) {
		hd, as := tUnfold(s)
		nm, _ := tConstName(hd)
		gCur := mkGCh(csT, naT)
		lCur := mkLocFree(lhT, vcT, internFS(n.fs))
		switch nm {
		case "CoreGo.Stmt.seq":
			s1, s2 := as[0], as[1]
			hd1, a1 := tUnfold(s1)
			nm1, _ := tConstName(hd1)
			if nm1 == "CoreGo.Stmt.skip" {
				return s2, lhT, vcT, csT, naT, tApps(tC("CoreGo.Step.stepSeqSkip"), p, tidT, s2, lCur, gCur)
			}
			if nm1 == "CoreGo.Stmt.branch" {
				return s1, lhT, vcT, csT, naT, tApps(tC("CoreGo.Step.stepSeqBranch"), p, tidT, a1[0], s2, lCur, gCur)
			}
			s1p, lh2, vc2, cs2, na2, prf1 := buildStepWitness(n, s1, lhT, vcT, csT, naT, clT, bufT, cvcT, tidT, edKind)
			l2 := mkLocFree(lh2, vc2, internFS(n.fs))
			g2 := mkGCh(cs2, na2)
			return tApps(tC("CoreGo.Stmt.seq"), s1p, s2), lh2, vc2, cs2, na2,
				tApps(tC("CoreGo.Step.stepSeqLeft"), p, tidT, s1, s1p, s2, lCur, l2, gCur, g2,
					tApps(tC("CoreGo.CanSeqLeftEq.mk"), s1, mkBool(true), tRefl(boolTy(), mkBool(true))), prf1)
		case "CoreGo.Stmt.callRun":
			dstsT, bd := as[0], as[1]
			hdB, aB := tUnfold(bd)
			nmB, _ := tConstName(hdB)
			if nmB == "CoreGo.Stmt.returnRun" {
				resEs, _ := tDecodeList(aB[0])
				top := n.fs[0]
				slhT := intern("slh", heapTy(), tBuildHeap(top.lh))
				vs := make([]proof.Term, len(resEs))
				evRes := tApps(tC("CoreGo.EvalListEq.nil"), lhT, emptyH)
				eTail, vTail := mkNil(exprTy()), mkNil(valTy())
				for i := len(resEs) - 1; i >= 0; i-- {
					v, vp := evalEqBuild(lhT, resEs[i], n.lh)
					vs[i] = v
					evRes = tApps(tC("CoreGo.EvalListEq.cons"), lhT, emptyH, resEs[i], eTail, v, vTail, vp, evRes)
					eTail = mkCons(exprTy(), resEs[i], eTail)
					vTail = mkCons(valTy(), v, vTail)
				}
				newLHGo := top.lh
				for i := len(top.dsts) - 1; i >= 0; i-- {
					newLHGo = tHeapWrite(newLHGo, top.dsts[i], vs[i])
				}
				lh2 := intern("lh", heapTy(), tBuildHeap(newLHGo))
				vc2 := tApps(tC("CoreGo.vcTick"), vcT, tidT)
				fsRest := internFS(n.fs[1:])
				bp := tApps(tC("CoreGo.BindParamsEq.nilL"), slhT, mkNil(valTy()))
				hs := make([]proof.Term, len(top.dsts)+1)
				hs[len(top.dsts)] = slhT
				for i := len(top.dsts) - 1; i >= 0; i-- {
					hs[i] = tApps(tC("CoreGo.heapWrite"), hs[i+1], rewriteBVs(mkNat(top.dsts[i])), vs[i])
				}
				pTail, valTail := mkNil(natTy()), mkNil(valTy())
				for i := len(top.dsts) - 1; i >= 0; i-- {
					pk := rewriteBVs(mkNat(top.dsts[i]))
					bp = tApps(tC("CoreGo.BindParamsEq.cons"), slhT, hs[i+1], hs[i], pk, pTail, vs[i], valTail, bp, tApps(tC("CoreGo.HeapWriteEq.mk"), hs[i+1], pk, vs[i]))
					pTail = mkCons(natTy(), pk, pTail)
					valTail = mkCons(valTy(), vs[i], valTail)
				}
				return tC("CoreGo.Stmt.skip"), lh2, vc2, csT, naT,
					tApps(tC("CoreGo.Step.stepCallRunReturn"), p, tidT, dstsT, aB[0], mkList(valTy(), vs...),
						lhT, slhT, lh2, emptyDS, pNone, vcT, vc2, fsRest,
						emptyH, emptyMu, csT, emptyAV, emptyPS, emptyPS, naT, emptyObs,
						tApps(tC("CoreGo.VCTickEq.mk"), vcT, tidT),
						noListRaceNil(tidT, vc2, aB[0]),
						evRes, bp)
			}
			bp, lh2, vc2, cs2, na2, prfB := buildStepWitness(n, bd, lhT, vcT, csT, naT, clT, bufT, cvcT, tidT, edKind)
			l2 := mkLocFree(lh2, vc2, internFS(n.fs))
			g2 := mkGCh(cs2, na2)
			return tApps(tC("CoreGo.Stmt.callRun"), dstsT, bp), lh2, vc2, cs2, na2,
				tApps(tC("CoreGo.Step.stepCallRunStep"), p, tidT, dstsT, bd, bp, lCur, l2, gCur, g2, prfB)
		case "CoreGo.Stmt.forRun":
			cOpt, b, cur := as[0], as[1], as[2]
			hdC, _ := tUnfold(cur)
			nmC, _ := tConstName(hdC)
			if nmC == "CoreGo.Stmt.skip" {
				return tApps(tC("CoreGo.Stmt.for"), cOpt, b), lhT, vcT, csT, naT, tApps(tC("CoreGo.Step.stepForRunSkip"), p, tidT, cOpt, b, lCur, gCur)
			}
			if nmC == "CoreGo.Stmt.branch" {
				return tC("CoreGo.Stmt.skip"), lhT, vcT, csT, naT, tApps(tC("CoreGo.Step.stepForRunBreak"), p, tidT, cOpt, b, lCur, gCur)
			}
			curP, lh2, vc2, cs2, na2, prfC := buildStepWitness(n, cur, lhT, vcT, csT, naT, clT, bufT, cvcT, tidT, edKind)
			l2 := mkLocFree(lh2, vc2, internFS(n.fs))
			g2 := mkGCh(cs2, na2)
			return tApps(tC("CoreGo.Stmt.forRun"), cOpt, b, curP), lh2, vc2, cs2, na2,
				tApps(tC("CoreGo.Step.stepForRunStep"), p, tidT, cOpt, b, cur, curP, lCur, l2, gCur, g2,
					tApps(tC("CoreGo.CanSeqLeftEq.mk"), cur, mkBool(true), tRefl(boolTy(), mkBool(true))), prfC)
		case "CoreGo.Stmt.decl":
			zv := rewriteBVs(tZeroVal(as[1]))
			lh2 := tApps(tC("CoreGo.heapWrite"), lhT, as[0], zv)
			return tC("CoreGo.Stmt.skip"), lh2, vcT, csT, naT,
				tApps(tC("CoreGo.Step.stepDeclZero"), p, tidT, as[0], as[1], zv, lhT, lh2, emptyDS, pNone, vcT, internFS(n.fs), gCur,
					tApps(tC("CoreGo.ZeroValEq.mk"), as[1], zv, tRefl(valTy(), zv)),
					tApps(tC("CoreGo.HeapWriteEq.mk"), lhT, as[0], zv))
		case "CoreGo.Stmt.assign":
			_, la := tUnfold(as[0])
			rhd, ra := tUnfold(as[1])
			rnm, _ := tConstName(rhd)
			if rnm == "CoreGo.Expr.makeChan" {
				vc2 := tApps(tC("CoreGo.vcTick"), vcT, tidT)
				newCh := tApps(tC("CoreGo.ChanState.mk"), ra[1], mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
				cs2 := tApps(tC("CoreGo.chanWrite"), csT, naT, newCh)
				lh2 := tApps(tC("CoreGo.heapWrite"), lhT, la[0], tApp(tC("CoreGo.Val.chan"), naT))
				return tC("CoreGo.Stmt.skip"), lh2, vc2, cs2, tApp(tC("Nat.succ"), naT),
					tApps(tC("CoreGo.Step.stepMakeChan"), p, tidT, la[0], la[1], ra[0], ra[1],
						lhT, lh2, emptyDS, pNone, vcT, vc2, internFS(n.fs),
						emptyH, emptyMu, csT, cs2, emptyAV, emptyPS, naT, emptyObs,
						tApps(tC("CoreGo.VCTickEq.mk"), vcT, tidT),
						tApps(tC("CoreGo.ChanWriteEq.mk"), csT, naT, newCh),
						tApps(tC("CoreGo.HeapWriteEq.mk"), lhT, la[0], tApp(tC("CoreGo.Val.chan"), naT)))
			}
			v, vp := evalEqBuild(lhT, as[1], n.lh)
			vc2 := tApps(tC("CoreGo.vcTick"), vcT, tidT)
			lh2 := tApps(tC("CoreGo.heapWrite"), lhT, la[0], v)
			return tC("CoreGo.Stmt.skip"), lh2, vc2, csT, naT,
				tApps(tC("CoreGo.Step.stepAssignLocal"), p, tidT, la[0], la[1], as[1], v,
					lhT, lh2, emptyDS, pNone, vcT, vc2, internFS(n.fs),
					emptyH, emptyMu, csT, emptyAV, emptyPS, emptyPS, naT, emptyObs,
					tApps(tC("CoreGo.VCTickEq.mk"), vcT, tidT),
					noExprRaceNil(tidT, vc2, as[1]), vp,
					tApps(tC("CoreGo.HeapWriteEq.mk"), lhT, la[0], v))
		case "CoreGo.Stmt.if":
			v, vp := evalEqBuild(lhT, as[0], n.lh)
			_, va := tUnfold(v)
			cb, _ := tDecodeBool(va[0])
			vc2 := tApps(tC("CoreGo.vcTick"), vcT, tidT)
			ctor, nxt := "CoreGo.Step.stepIfFalse", as[2]
			if cb {
				ctor, nxt = "CoreGo.Step.stepIfTrue", as[1]
			}
			return nxt, lhT, vc2, csT, naT,
				tApps(tC(ctor), p, tidT, as[0], as[1], as[2], lhT, emptyDS, pNone, vcT, vc2, internFS(n.fs),
					emptyH, emptyMu, csT, emptyAV, emptyPS, emptyPS, naT, emptyObs,
					tApps(tC("CoreGo.VCTickEq.mk"), vcT, tidT), noExprRaceNil(tidT, vc2, as[0]), vp)
		case "CoreGo.Stmt.for":
			cOpt, b := as[0], as[1]
			ohd, oa := tUnfold(cOpt)
			if onm, _ := tConstName(ohd); onm == "Option.none" {
				return tApps(tC("CoreGo.Stmt.forRun"), cOpt, b, b), lhT, vcT, csT, naT,
					tApps(tC("CoreGo.Step.stepForUncond"), p, tidT, b, lCur, gCur)
			}
			v, vp := evalEqBuild(lhT, oa[1], n.lh)
			_, va := tUnfold(v)
			cb, _ := tDecodeBool(va[0])
			if cb {
				return tApps(tC("CoreGo.Stmt.forRun"), cOpt, b, b), lhT, vcT, csT, naT,
					tApps(tC("CoreGo.Step.stepForTrue"), p, tidT, oa[1], b, lCur, gCur, vp)
			}
			return tC("CoreGo.Stmt.skip"), lhT, vcT, csT, naT,
				tApps(tC("CoreGo.Step.stepForFalse"), p, tidT, oa[1], b, lCur, gCur, vp)
		case "CoreGo.Stmt.call":
			dstsT, fidT, argEsT := as[0], as[1], as[2]
			fid, _ := tDecodeNat(fidT)
			fn := funcs[fid]
			argEs, _ := tDecodeList(argEsT)
			vs := make([]proof.Term, len(argEs))
			evRes := tApps(tC("CoreGo.EvalListEq.nil"), lhT, emptyH)
			eTail, vTail := mkNil(exprTy()), mkNil(valTy())
			for i := len(argEs) - 1; i >= 0; i-- {
				v, vp := evalEqBuild(lhT, argEs[i], n.lh)
				vs[i] = v
				evRes = tApps(tC("CoreGo.EvalListEq.cons"), lhT, emptyH, argEs[i], eTail, v, vTail, vp, evRes)
				eTail = mkCons(exprTy(), argEs[i], eTail)
				vTail = mkCons(valTy(), v, vTail)
			}
			var calleeH []tKV
			for i := len(fn.params) - 1; i >= 0; i-- {
				calleeH = tHeapWrite(calleeH, fn.params[i], vs[i])
			}
			lh2 := tBuildHeap(calleeH)
			vc2 := tApps(tC("CoreGo.vcTick"), vcT, tidT)
			bp := tApps(tC("CoreGo.BindParamsEq.nilL"), emptyH, mkNil(valTy()))
			hs := make([]proof.Term, len(fn.params)+1)
			hs[len(fn.params)] = emptyH
			for i := len(fn.params) - 1; i >= 0; i-- {
				hs[i] = tApps(tC("CoreGo.heapWrite"), hs[i+1], rewriteBVs(mkNat(fn.params[i])), vs[i])
			}
			pTail, valTail := mkNil(natTy()), mkNil(valTy())
			for i := len(fn.params) - 1; i >= 0; i-- {
				pk := rewriteBVs(mkNat(fn.params[i]))
				bp = tApps(tC("CoreGo.BindParamsEq.cons"), emptyH, hs[i+1], hs[i], pk, pTail, vs[i], valTail, bp, tApps(tC("CoreGo.HeapWriteEq.mk"), hs[i+1], pk, vs[i]))
				pTail = mkCons(natTy(), pk, pTail)
				valTail = mkCons(valTy(), vs[i], valTail)
			}
			return tApps(tC("CoreGo.Stmt.callRun"), dstsT, fn.body), lh2, vc2, csT, naT,
				tApps(tC("CoreGo.Step.stepCall"), p, tidT, dstsT, fidT, argEsT, mkList(valTy(), vs...), fnFull[fid],
					lhT, lh2, emptyDS, pNone, vcT, vc2, internFS(n.fs),
					emptyH, emptyMu, csT, emptyAV, emptyPS, emptyPS, naT, emptyObs,
					tApps(tC("CoreGo.VCTickEq.mk"), vcT, tidT), noListRaceNil(tidT, vc2, argEsT),
					tApps(tC("CoreGo.FuncLookupEq.mk"), p, fidT), evRes, bp)
		case "CoreGo.Stmt.return":
			resEs, _ := tDecodeList(as[0])
			rTail := mkNil(exprTy())
			for i := len(resEs) - 1; i >= 1; i-- {
				rTail = mkCons(exprTy(), resEs[i], rTail)
			}
			return tApp(tC("CoreGo.Stmt.returnRun"), as[0]), lhT, vcT, csT, naT,
				tApps(tC("CoreGo.Step.stepReturnStart"), p, tidT, resEs[0], rTail, lCur, gCur)
		case "CoreGo.Stmt.assert":
			_, vp := evalEqBuild(lhT, as[0], n.lh)
			vc2 := tApps(tC("CoreGo.vcTick"), vcT, tidT)
			return tC("CoreGo.Stmt.skip"), lhT, vc2, csT, naT,
				tApps(tC("CoreGo.Step.stepAssertTrue"), p, tidT, as[0], lhT, emptyDS, pNone, vcT, vc2, internFS(n.fs),
					emptyH, emptyMu, csT, emptyAV, emptyPS, emptyPS, naT, emptyObs,
					tApps(tC("CoreGo.VCTickEq.mk"), vcT, tidT), noExprRaceNil(tidT, vc2, as[0]), vp)
		case "CoreGo.Stmt.close":
			chV, chVP := evalEqBuild(lhT, as[0], n.lh)
			_ = chV
			vc2 := tApps(tC("CoreGo.vcTick"), vcT, tidT)
			newCh := tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(true), bufT, vc2)
			cs2 := tApps(tC("CoreGo.chanWrite"), csT, nat0, newCh)
			return tC("CoreGo.Stmt.skip"), lhT, vc2, cs2, naT,
				tApps(tC("CoreGo.Step.stepChanClose"), p, tidT, as[0], nat0, nat2, bufT, cvcT,
					lhT, emptyDS, pNone, vcT, vc2, internFS(n.fs),
					emptyH, emptyMu, csT, cs2, emptyAV, emptyPS, naT, emptyObs,
					chVP, tApps(tC("CoreGo.ChanLookupEq.mk"), csT, nat0),
					tApps(tC("CoreGo.VCTickEq.mk"), vcT, tidT),
					tApps(tC("CoreGo.ChanWriteEq.mk"), csT, nat0, newCh))
		default:
			panic("pipeline buildStepWitness unsupported: " + nm)
		}
	}

	// =========================================================================
	// Reusable pure-DTT combinators for P.InvAt & Step/SysStep inversion
	// =========================================================================
	// Note: pipeline NEVER allocates or mutates gh, ms, av, ps, or obs!
	emptyG := mkGCh(emptyCh, nat0)
	_ = emptyG

	stmtTagOf := func(s proof.Term) int {
		hd, _ := tUnfold(s)
		nm, _ := tConstName(hd)
		switch nm {
		case "CoreGo.Stmt.skip":
			return 0
		case "CoreGo.Stmt.decl":
			return 1
		case "CoreGo.Stmt.assign":
			return 2
		case "CoreGo.Stmt.seq":
			return 4
		case "CoreGo.Stmt.if":
			return 5
		case "CoreGo.Stmt.for":
			return 6
		case "CoreGo.Stmt.return":
			return 8
		case "CoreGo.Stmt.returnRun":
			return 9
		case "CoreGo.Stmt.send":
			return 10
		case "CoreGo.Stmt.close":
			return 11
		case "CoreGo.Stmt.go":
			return 12
		case "CoreGo.Stmt.branch":
			return 23
		case "CoreGo.Stmt.assert":
			return 24
		case "CoreGo.Stmt.call":
			return 26
		case "CoreGo.Stmt.callRun":
			return 27
		case "CoreGo.Stmt.forRun":
			return 28
		case "CoreGo.Stmt.recvOk":
			return 29
		default:
			panic("pipeline stmtTagOf: " + nm)
		}
	}
	exprTagOf := func(e proof.Term) int {
		ehd, _ := tUnfold(e)
		enm, _ := tConstName(ehd)
		switch enm {
		case "CoreGo.Expr.ident":
			return 1
		case "CoreGo.Expr.global":
			return 2
		case "CoreGo.Expr.lit":
			return 3
		case "CoreGo.Expr.binary":
			return 5
		case "CoreGo.Expr.unary":
			return 6
		case "CoreGo.Expr.conv":
			return 10
		case "CoreGo.Expr.makeChan":
			return 11
		default:
			panic("pipeline exprTagOf: " + enm)
		}
	}
	// General helper: prove `¬ HasExprGlobalRace [] vc tid ex` for pure exprs
	var notHasExprRaceAny func(psT, vcT, tidT, ex, h proof.Term) proof.Term
	notHasExprRaceAny = func(psT, vcT, tidT, ex, h proof.Term) proof.Term {
		ehd, eas := tUnfold(ex)
		enm, _ := tConstName(ehd)
		etag := exprTagOf(ex)
		em := tLams([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tid", natTy()}, {"x", exprTy()}}, func(w func(string) proof.Term) proof.Term {
			return tLam("_", tApps(tC("CoreGo.HasExprGlobalRace"), w("ps"), w("vc"), w("tid"), w("x")), func(proof.Term) proof.Term {
				return tArr(tEq(exprTy(), w("x"), ex), tFalse())
			})
		})
		eNe := func(o, he proof.Term) proof.Term {
			pred := func(x proof.Term) proof.Term {
				return tExprMatchProp(tFalse(), map[int]func([]proof.Term, []proof.Term) proof.Term{etag: func(_, _ []proof.Term) proof.Term { return tTrue() }}, x)
			}
			return tEqSubst(exprTy(), ex, o, pred, tTrueIntro(), tEqSymm(exprTy(), o, ex, he))
		}
		eArg := func(o, he proof.Term, idx int) proof.Term {
			get := func(x proof.Term) proof.Term {
				return tExprRec0(tLam("_", exprTy(), func(proof.Term) proof.Term { return exprTy() }), eas[idx],
					map[int]func([]proof.Term, []proof.Term) proof.Term{etag: func(xs, _ []proof.Term) proof.Term { return xs[idx] }}, x)
			}
			return tEqSubst(exprTy(), ex, o, func(x proof.Term) proof.Term { return tEq(exprTy(), eas[idx], get(x)) }, tRefl(exprTy(), eas[idx]), tEqSymm(exprTy(), o, ex, he))
		}
		accL := listTy(accTy())
		bGlob := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"a", natTy()}, {"ty", tyTy()}, {"tm", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(tC("CoreGo.VCGetEq"), v("vc"), v("tid"), v("tm")),
				tApps(tC("CoreGo.HasRaceEq"), v("ps"), v("vc"), mkAcc(v("tid"), v("a"), tC("CoreGo.AccessKind.read"), v("tm")), mkBool(true)),
				tEq(exprTy(), tApps(tC("CoreGo.Expr.global"), v("a"), v("ty")), ex),
			}, func(hp []proof.Term) proof.Term { return eNe(tApps(tC("CoreGo.Expr.global"), v("a"), v("ty")), hp[2]) })
		})
		bConv := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"ty", tyTy()}, {"x", exprTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(tC("CoreGo.HasExprGlobalRace"), v("ps"), v("vc"), v("tid"), v("x")),
				tArr(tEq(exprTy(), v("x"), ex), tFalse()),
				tEq(exprTy(), tApps(tC("CoreGo.Expr.conv"), v("ty"), v("x")), ex),
			}, func(hp []proof.Term) proof.Term { return eNe(tApps(tC("CoreGo.Expr.conv"), v("ty"), v("x")), hp[2]) })
		})
		bBinL := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"op", bopTy()}, {"l", exprTy()}, {"r", exprTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(tC("CoreGo.HasExprGlobalRace"), v("ps"), v("vc"), v("tid"), v("l")),
				tArr(tEq(exprTy(), v("l"), ex), tFalse()),
				tEq(exprTy(), tApps(tC("CoreGo.Expr.binary"), v("op"), v("l"), v("r")), ex),
			}, func(hp []proof.Term) proof.Term {
				if enm != "CoreGo.Expr.binary" {
					return eNe(tApps(tC("CoreGo.Expr.binary"), v("op"), v("l"), v("r")), hp[2])
				}
				eqL := tEqSymm(exprTy(), eas[1], v("l"), eArg(tApps(tC("CoreGo.Expr.binary"), v("op"), v("l"), v("r")), hp[2], 1))
				return notHasExprRaceAny(v("ps"), v("vc"), v("tid"), eas[1], tEqSubst(exprTy(), v("l"), eas[1], func(z proof.Term) proof.Term { return tApps(tC("CoreGo.HasExprGlobalRace"), v("ps"), v("vc"), v("tid"), z) }, hp[0], eqL))
			})
		})
		bBinR := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"op", bopTy()}, {"l", exprTy()}, {"r", exprTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(tC("CoreGo.HasExprGlobalRace"), v("ps"), v("vc"), v("tid"), v("r")),
				tArr(tEq(exprTy(), v("r"), ex), tFalse()),
				tEq(exprTy(), tApps(tC("CoreGo.Expr.binary"), v("op"), v("l"), v("r")), ex),
			}, func(hp []proof.Term) proof.Term {
				if enm != "CoreGo.Expr.binary" {
					return eNe(tApps(tC("CoreGo.Expr.binary"), v("op"), v("l"), v("r")), hp[2])
				}
				eqR := tEqSymm(exprTy(), eas[2], v("r"), eArg(tApps(tC("CoreGo.Expr.binary"), v("op"), v("l"), v("r")), hp[2], 2))
				return notHasExprRaceAny(v("ps"), v("vc"), v("tid"), eas[2], tEqSubst(exprTy(), v("r"), eas[2], func(z proof.Term) proof.Term { return tApps(tC("CoreGo.HasExprGlobalRace"), v("ps"), v("vc"), v("tid"), z) }, hp[0], eqR))
			})
		})
		bUn := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"op", uopTy()}, {"x", exprTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(tC("CoreGo.HasExprGlobalRace"), v("ps"), v("vc"), v("tid"), v("x")),
				tArr(tEq(exprTy(), v("x"), ex), tFalse()),
				tEq(exprTy(), tApps(tC("CoreGo.Expr.unary"), v("op"), v("x")), ex),
			}, func(hp []proof.Term) proof.Term {
				if enm != "CoreGo.Expr.unary" {
					return eNe(tApps(tC("CoreGo.Expr.unary"), v("op"), v("x")), hp[2])
				}
				eqX := tEqSymm(exprTy(), eas[1], v("x"), eArg(tApps(tC("CoreGo.Expr.unary"), v("op"), v("x")), hp[2], 1))
				return notHasExprRaceAny(v("ps"), v("vc"), v("tid"), eas[1], tEqSubst(exprTy(), v("x"), eas[1], func(z proof.Term) proof.Term { return tApps(tC("CoreGo.HasExprGlobalRace"), v("ps"), v("vc"), v("tid"), z) }, hp[0], eqX))
			})
		})
		return tApps(tC("CoreGo.HasExprGlobalRace.rec"), em, bGlob, bConv, bBinL, bBinR, bUn, psT, vcT, tidT, ex, h, tRefl(exprTy(), ex))
	}
	var notHasListRaceAny func(psT, vcT, tidT, el, h proof.Term) proof.Term
	notHasListRaceAny = func(psT, vcT, tidT, el, h proof.Term) proof.Term {
		accL := listTy(accTy())
		es, _ := tDecodeList(el)
		isNilEL := func(xs proof.Term) proof.Term {
			return tApps(tC("List.rec", tL1), exprTy(), tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
				tTrue(), tLam("_", exprTy(), func(proof.Term) proof.Term {
					return tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tFalse() }) })
				}), xs)
		}
		headE := func(dflt, xs proof.Term) proof.Term {
			return tApps(tC("List.rec", tL1), exprTy(), tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return exprTy() }),
				dflt, tLam("hd", exprTy(), func(hd proof.Term) proof.Term {
					return tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tLam("_", exprTy(), func(proof.Term) proof.Term { return hd }) })
				}), xs)
		}
		tailE := func(xs proof.Term) proof.Term {
			return tApps(tC("List.rec", tL1), exprTy(), tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return listTy(exprTy()) }),
				mkNil(exprTy()), tLam("_", exprTy(), func(proof.Term) proof.Term {
					return tLam("tl", listTy(exprTy()), func(tl proof.Term) proof.Term { return tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tl }) })
				}), xs)
		}
		mot := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"xs", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
			return tLam("_", tApps(tC("CoreGo.HasExprListGlobalRace"), w("ps"), w("vc"), w("tid"), w("xs")), func(proof.Term) proof.Term {
				return tArr(tEq(listTy(exprTy()), w("xs"), el), tFalse())
			})
		})
		bHead := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"hd", exprTy()}, {"tl", listTy(exprTy())}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(tC("CoreGo.HasExprGlobalRace"), v("ps"), v("vc"), v("tid"), v("hd")),
				tEq(listTy(exprTy()), mkCons(exprTy(), v("hd"), v("tl")), el),
			}, func(hp []proof.Term) proof.Term {
				if len(es) == 0 {
					return tEqSubst(listTy(exprTy()), mkNil(exprTy()), mkCons(exprTy(), v("hd"), v("tl")), isNilEL, tTrueIntro(), tEqSymm(listTy(exprTy()), mkCons(exprTy(), v("hd"), v("tl")), mkNil(exprTy()), hp[1]))
				}
				eqH := tEqSymm(exprTy(), es[0], v("hd"), tEqSubst(listTy(exprTy()), el, mkCons(exprTy(), v("hd"), v("tl")), func(xs proof.Term) proof.Term { return tEq(exprTy(), es[0], headE(es[0], xs)) }, tRefl(exprTy(), es[0]), tEqSymm(listTy(exprTy()), mkCons(exprTy(), v("hd"), v("tl")), el, hp[1])))
				return notHasExprRaceAny(v("ps"), v("vc"), v("tid"), es[0], tEqSubst(exprTy(), v("hd"), es[0], func(x proof.Term) proof.Term { return tApps(tC("CoreGo.HasExprGlobalRace"), v("ps"), v("vc"), v("tid"), x) }, hp[0], eqH))
			})
		})
		bTail := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"hd", exprTy()}, {"tl", listTy(exprTy())}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(tC("CoreGo.HasExprListGlobalRace"), v("ps"), v("vc"), v("tid"), v("tl")),
				tArr(tEq(listTy(exprTy()), v("tl"), el), tFalse()),
				tEq(listTy(exprTy()), mkCons(exprTy(), v("hd"), v("tl")), el),
			}, func(hp []proof.Term) proof.Term {
				if len(es) == 0 {
					return tEqSubst(listTy(exprTy()), mkNil(exprTy()), mkCons(exprTy(), v("hd"), v("tl")), isNilEL, tTrueIntro(), tEqSymm(listTy(exprTy()), mkCons(exprTy(), v("hd"), v("tl")), mkNil(exprTy()), hp[2]))
				}
				tailEl := mkList(exprTy(), es[1:]...)
				eqT := tEqSymm(listTy(exprTy()), tailEl, v("tl"), tEqSubst(listTy(exprTy()), el, mkCons(exprTy(), v("hd"), v("tl")), func(xs proof.Term) proof.Term { return tEq(listTy(exprTy()), tailEl, tailE(xs)) }, tRefl(listTy(exprTy()), tailEl), tEqSymm(listTy(exprTy()), mkCons(exprTy(), v("hd"), v("tl")), el, hp[2])))
				return notHasListRaceAny(v("ps"), v("vc"), v("tid"), tailEl, tEqSubst(listTy(exprTy()), v("tl"), tailEl, func(xs proof.Term) proof.Term { return tApps(tC("CoreGo.HasExprListGlobalRace"), v("ps"), v("vc"), v("tid"), xs) }, hp[0], eqT))
			})
		})
		return tApps(tC("CoreGo.HasExprListGlobalRace.rec"), mot, bHead, bTail, psT, vcT, tidT, el, h, tRefl(listTy(exprTy()), el))
	}

	// =========================================================================
	// Small pure-DTT Step inversion lemmas (polymorphic in tid, vc, l, g, c2!)
	// =========================================================================
	// Define `P.NoGlobExpr e` = no `global` or `conv` inside `e` (simplifies all race lemmas to 1 line!)
	var noGlobOutNil func(ex, psIn, psOut, vcT, tidT, h proof.Term) proof.Term
	noGlobOutNil = func(ex, psIn, psOut, vcT, tidT, h proof.Term) proof.Term {
		ehd, eas := tUnfold(ex)
		enm, _ := tConstName(ehd)
		etag := exprTagOf(ex)
		eNe := func(o, he proof.Term) proof.Term {
			pred := func(x proof.Term) proof.Term {
				return tExprMatchProp(tFalse(), map[int]func([]proof.Term, []proof.Term) proof.Term{etag: func(_, _ []proof.Term) proof.Term { return tTrue() }}, x)
			}
			return tEqSubst(exprTy(), ex, o, pred, tTrueIntro(), tEqSymm(exprTy(), o, ex, he))
		}
		accL := listTy(accTy())
		mot := tLam("ps", accL, func(ps proof.Term) proof.Term {
			return tLam("_", vcTy(), func(proof.Term) proof.Term {
				return tLam("_", natTy(), func(proof.Term) proof.Term {
					return tLam("x", exprTy(), func(x proof.Term) proof.Term {
						return tLam("psp", accL, func(psp proof.Term) proof.Term {
							return tArr(tEq(accL, ps, emptyPS), tArr(tEq(exprTy(), x, ex), tEq(accL, psp, emptyPS)))
						})
					})
				})
			})
		})
		bIdent := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"id", natTy()}, {"ty", tyTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{tEq(accL, v("ps"), emptyPS), tEq(exprTy(), tApps(tC("CoreGo.Expr.ident"), v("id"), v("ty")), ex)}, func(hp []proof.Term) proof.Term { return hp[0] })
		})
		bGlob := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"a", natTy()}, {"ty", tyTy()}, {"tm", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(tC("CoreGo.VCGetEq"), v("vc"), v("tid"), v("tm")),
				tApps(tC("CoreGo.HasRaceEq"), v("ps"), v("vc"), mkAcc(v("tid"), v("a"), tC("CoreGo.AccessKind.read"), v("tm")), mkBool(false)),
				tEq(accL, v("ps"), emptyPS), tEq(exprTy(), tApps(tC("CoreGo.Expr.global"), v("a"), v("ty")), ex),
			}, func(hp []proof.Term) proof.Term {
				return tFalseRec(tEq(accL, mkCons(accTy(), mkAcc(v("tid"), v("a"), tC("CoreGo.AccessKind.read"), v("tm")), v("ps")), emptyPS), eNe(tApps(tC("CoreGo.Expr.global"), v("a"), v("ty")), hp[3]))
			})
		})
		bLit := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"lt", litTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{tEq(accL, v("ps"), emptyPS), tEq(exprTy(), tApp(tC("CoreGo.Expr.lit"), v("lt")), ex)}, func(hp []proof.Term) proof.Term { return hp[0] })
		})
		bNil := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"ty", tyTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{tEq(accL, v("ps"), emptyPS), tEq(exprTy(), tApp(tC("CoreGo.Expr.nil"), v("ty")), ex)}, func(hp []proof.Term) proof.Term { return hp[0] })
		})
		bClos := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"fid", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{tEq(accL, v("ps"), emptyPS), tEq(exprTy(), tApp(tC("CoreGo.Expr.closure"), v("fid")), ex)}, func(hp []proof.Term) proof.Term { return hp[0] })
		})
		bConv := tLams([]tBnd{{"ps", accL}, {"psp", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"ty", tyTy()}, {"x", exprTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc"), v("tid"), v("x"), v("psp")),
				tArr(tEq(accL, v("ps"), emptyPS), tArr(tEq(exprTy(), v("x"), ex), tEq(accL, v("psp"), emptyPS))),
				tEq(accL, v("ps"), emptyPS), tEq(exprTy(), tApps(tC("CoreGo.Expr.conv"), v("ty"), v("x")), ex),
			}, func(hp []proof.Term) proof.Term { return tFalseRec(tEq(accL, v("psp"), emptyPS), eNe(tApps(tC("CoreGo.Expr.conv"), v("ty"), v("x")), hp[3])) })
		})
		bUn := tLams([]tBnd{{"ps", accL}, {"psp", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"op", uopTy()}, {"x", exprTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc"), v("tid"), v("x"), v("psp")),
				tArr(tEq(accL, v("ps"), emptyPS), tArr(tEq(exprTy(), v("x"), ex), tEq(accL, v("psp"), emptyPS))),
				tEq(accL, v("ps"), emptyPS), tEq(exprTy(), tApps(tC("CoreGo.Expr.unary"), v("op"), v("x")), ex),
			}, func(hp []proof.Term) proof.Term {
				if enm != "CoreGo.Expr.unary" {
					return tFalseRec(tEq(accL, v("psp"), emptyPS), eNe(tApps(tC("CoreGo.Expr.unary"), v("op"), v("x")), hp[3]))
				}
				getX := func(z proof.Term) proof.Term {
					return tExprRec0(tLam("_", exprTy(), func(proof.Term) proof.Term { return exprTy() }), eas[1],
						map[int]func([]proof.Term, []proof.Term) proof.Term{6: func(xs, _ []proof.Term) proof.Term { return xs[1] }}, z)
				}
				eqX := tEqSymm(exprTy(), eas[1], v("x"), tEqSubst(exprTy(), ex, tApps(tC("CoreGo.Expr.unary"), v("op"), v("x")), func(z proof.Term) proof.Term { return tEq(exprTy(), eas[1], getX(z)) }, tRefl(exprTy(), eas[1]), tEqSymm(exprTy(), tApps(tC("CoreGo.Expr.unary"), v("op"), v("x")), ex, hp[3])))
				hs := tEqSubst(accL, v("ps"), emptyPS, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.NoExprGlobalRace"), z, v("vc"), v("tid"), eas[1], v("psp")) },
					tEqSubst(exprTy(), v("x"), eas[1], func(z proof.Term) proof.Term { return tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc"), v("tid"), z, v("psp")) }, hp[0], eqX), hp[2])
				return noGlobOutNil(eas[1], emptyPS, v("psp"), v("vc"), v("tid"), hs)
			})
		})
		bBin := tLams([]tBnd{{"ps", accL}, {"ps1", accL}, {"psp", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"op", bopTy()}, {"l", exprTy()}, {"r", exprTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc"), v("tid"), v("l"), v("ps1")),
				tApps(tC("CoreGo.NoExprGlobalRace"), v("ps1"), v("vc"), v("tid"), v("r"), v("psp")),
				tArr(tEq(accL, v("ps"), emptyPS), tArr(tEq(exprTy(), v("l"), ex), tEq(accL, v("ps1"), emptyPS))),
				tArr(tEq(accL, v("ps1"), emptyPS), tArr(tEq(exprTy(), v("r"), ex), tEq(accL, v("psp"), emptyPS))),
				tEq(accL, v("ps"), emptyPS), tEq(exprTy(), tApps(tC("CoreGo.Expr.binary"), v("op"), v("l"), v("r")), ex),
			}, func(hp []proof.Term) proof.Term {
				if enm != "CoreGo.Expr.binary" {
					return tFalseRec(tEq(accL, v("psp"), emptyPS), eNe(tApps(tC("CoreGo.Expr.binary"), v("op"), v("l"), v("r")), hp[5]))
				}
				getL := func(z proof.Term) proof.Term {
					return tExprRec0(tLam("_", exprTy(), func(proof.Term) proof.Term { return exprTy() }), eas[1],
						map[int]func([]proof.Term, []proof.Term) proof.Term{5: func(xs, _ []proof.Term) proof.Term { return xs[1] }}, z)
				}
				getR := func(z proof.Term) proof.Term {
					return tExprRec0(tLam("_", exprTy(), func(proof.Term) proof.Term { return exprTy() }), eas[2],
						map[int]func([]proof.Term, []proof.Term) proof.Term{5: func(xs, _ []proof.Term) proof.Term { return xs[2] }}, z)
				}
				eqL := tEqSymm(exprTy(), eas[1], v("l"), tEqSubst(exprTy(), ex, tApps(tC("CoreGo.Expr.binary"), v("op"), v("l"), v("r")), func(z proof.Term) proof.Term { return tEq(exprTy(), eas[1], getL(z)) }, tRefl(exprTy(), eas[1]), tEqSymm(exprTy(), tApps(tC("CoreGo.Expr.binary"), v("op"), v("l"), v("r")), ex, hp[5])))
				eqR := tEqSymm(exprTy(), eas[2], v("r"), tEqSubst(exprTy(), ex, tApps(tC("CoreGo.Expr.binary"), v("op"), v("l"), v("r")), func(z proof.Term) proof.Term { return tEq(exprTy(), eas[2], getR(z)) }, tRefl(exprTy(), eas[2]), tEqSymm(exprTy(), tApps(tC("CoreGo.Expr.binary"), v("op"), v("l"), v("r")), ex, hp[5])))
				hl := tEqSubst(accL, v("ps"), emptyPS, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.NoExprGlobalRace"), z, v("vc"), v("tid"), eas[1], v("ps1")) },
					tEqSubst(exprTy(), v("l"), eas[1], func(z proof.Term) proof.Term { return tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc"), v("tid"), z, v("ps1")) }, hp[0], eqL), hp[4])
				hps1 := noGlobOutNil(eas[1], emptyPS, v("ps1"), v("vc"), v("tid"), hl)
				hr := tEqSubst(accL, v("ps1"), emptyPS, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.NoExprGlobalRace"), z, v("vc"), v("tid"), eas[2], v("psp")) },
					tEqSubst(exprTy(), v("r"), eas[2], func(z proof.Term) proof.Term { return tApps(tC("CoreGo.NoExprGlobalRace"), v("ps1"), v("vc"), v("tid"), z, v("psp")) }, hp[1], eqR), hps1)
				return noGlobOutNil(eas[2], emptyPS, v("psp"), v("vc"), v("tid"), hr)
			})
		})
		return tApps(tC("CoreGo.NoExprGlobalRace.rec"), mot, bIdent, bGlob, bLit, bNil, bClos, bConv, bUn, bBin, psIn, vcT, tidT, ex, psOut, h, tRefl(accL, emptyPS), tRefl(exprTy(), ex))
	}
	var noGlobListOutNil func(el, psOut, vcT, tidT, h proof.Term) proof.Term
	noGlobListOutNil = func(el, psOut, vcT, tidT, h proof.Term) proof.Term {
		accL := listTy(accTy())
		es, _ := tDecodeList(el)
		isNilEL := func(xs proof.Term) proof.Term {
			return tApps(tC("List.rec", tL1), exprTy(), tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
				tTrue(), tLam("_", exprTy(), func(proof.Term) proof.Term {
					return tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tFalse() }) })
				}), xs)
		}
		headE := func(dflt, xs proof.Term) proof.Term {
			return tApps(tC("List.rec", tL1), exprTy(), tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return exprTy() }),
				dflt, tLam("hd", exprTy(), func(hd proof.Term) proof.Term {
					return tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tLam("_", exprTy(), func(proof.Term) proof.Term { return hd }) })
				}), xs)
		}
		tailE := func(xs proof.Term) proof.Term {
			return tApps(tC("List.rec", tL1), exprTy(), tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return listTy(exprTy()) }),
				mkNil(exprTy()), tLam("_", exprTy(), func(proof.Term) proof.Term {
					return tLam("tl", listTy(exprTy()), func(tl proof.Term) proof.Term { return tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tl }) })
				}), xs)
		}
		mot := tLam("ps", accL, func(ps proof.Term) proof.Term {
			return tLam("_", vcTy(), func(proof.Term) proof.Term {
				return tLam("_", natTy(), func(proof.Term) proof.Term {
					return tLam("xs", listTy(exprTy()), func(xs proof.Term) proof.Term {
						return tLam("psp", accL, func(psp proof.Term) proof.Term {
							return tArr(tEq(accL, ps, emptyPS), tArr(tEq(listTy(exprTy()), xs, el), tEq(accL, psp, emptyPS)))
						})
					})
				})
			})
		})
		bNil := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{tEq(accL, v("ps"), emptyPS), tEq(listTy(exprTy()), mkNil(exprTy()), el)}, func(hp []proof.Term) proof.Term { return hp[0] })
		})
		bCons := tLams([]tBnd{{"ps", accL}, {"ps1", accL}, {"psp", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"hd", exprTy()}, {"tl", listTy(exprTy())}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc"), v("tid"), v("hd"), v("ps1")),
				tApps(tC("CoreGo.NoExprListGlobalRace"), v("ps1"), v("vc"), v("tid"), v("tl"), v("psp")),
				tArr(tEq(accL, v("ps1"), emptyPS), tArr(tEq(listTy(exprTy()), v("tl"), el), tEq(accL, v("psp"), emptyPS))),
				tEq(accL, v("ps"), emptyPS), tEq(listTy(exprTy()), mkCons(exprTy(), v("hd"), v("tl")), el),
			}, func(hp []proof.Term) proof.Term {
				if len(es) == 0 {
					return tFalseRec(tEq(accL, v("psp"), emptyPS), tEqSubst(listTy(exprTy()), mkNil(exprTy()), mkCons(exprTy(), v("hd"), v("tl")), isNilEL, tTrueIntro(), tEqSymm(listTy(exprTy()), mkCons(exprTy(), v("hd"), v("tl")), mkNil(exprTy()), hp[4])))
				}
				tailEl := mkList(exprTy(), es[1:]...)
				eqH := tEqSymm(exprTy(), es[0], v("hd"), tEqSubst(listTy(exprTy()), el, mkCons(exprTy(), v("hd"), v("tl")), func(xs proof.Term) proof.Term { return tEq(exprTy(), es[0], headE(es[0], xs)) }, tRefl(exprTy(), es[0]), tEqSymm(listTy(exprTy()), mkCons(exprTy(), v("hd"), v("tl")), el, hp[4])))
				eqT := tEqSymm(listTy(exprTy()), tailEl, v("tl"), tEqSubst(listTy(exprTy()), el, mkCons(exprTy(), v("hd"), v("tl")), func(xs proof.Term) proof.Term { return tEq(listTy(exprTy()), tailEl, tailE(xs)) }, tRefl(listTy(exprTy()), tailEl), tEqSymm(listTy(exprTy()), mkCons(exprTy(), v("hd"), v("tl")), el, hp[4])))
				hh := tEqSubst(accL, v("ps"), emptyPS, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.NoExprGlobalRace"), z, v("vc"), v("tid"), es[0], v("ps1")) },
					tEqSubst(exprTy(), v("hd"), es[0], func(z proof.Term) proof.Term { return tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc"), v("tid"), z, v("ps1")) }, hp[0], eqH), hp[3])
				hps1 := noGlobOutNil(es[0], emptyPS, v("ps1"), v("vc"), v("tid"), hh)
				ht := tEqSubst(accL, v("ps1"), emptyPS, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.NoExprListGlobalRace"), z, v("vc"), v("tid"), tailEl, v("psp")) },
					tEqSubst(listTy(exprTy()), v("tl"), tailEl, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.NoExprListGlobalRace"), v("ps1"), v("vc"), v("tid"), z, v("psp")) }, hp[1], eqT), hps1)
				return noGlobListOutNil(tailEl, v("psp"), v("vc"), v("tid"), ht)
			})
		})
		return tApps(tC("CoreGo.NoExprListGlobalRace.rec"), mot, bNil, bCons, emptyPS, vcT, tidT, el, psOut, h, tRefl(accL, emptyPS), tRefl(listTy(exprTy()), el))
	}

	// ---- Clean modular `P.inv_*` lemmas (all polymorphic in p, tid, vc, l, g, c2) ----
	mkEmptyG := func(cs, na proof.Term) proof.Term { return mkG(emptyH, emptyMu, cs, emptyAV, emptyPS, na, emptyObs) }
	tGUnpack := func(g proof.Term, fn func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term) proof.Term {
		return tApps(tC("CoreGo.GlobalState.rec", tL1),
			tLam("_", gTy(), func(proof.Term) proof.Term { return tProp }),
			tLams([]tBnd{{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}},
				func(w func(string) proof.Term) proof.Term { return fn(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs")) }), g)
	}
	e.defInv("P.inv_skip",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term { return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(tC("CoreGo.Stmt.skip"), v("l"), v("g")), v("c2"))} },
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tStepRec(tStepMotStmt(0, func(_, _ proof.Term, _ []proof.Term, _, _, _ proof.Term) proof.Term { return tFalse() }),
				map[int]tStepMinorHandler{}, v("p"), v("tid"), mkRunCfg(tC("CoreGo.Stmt.skip"), v("l"), v("g")), v("c2"), h[0])
		})
	e.defInv("P.inv_go",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term { return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.go"), v("fid"), v("args")), v("l"), v("g")), v("c2"))} },
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tStepRec(tStepMotStmt(12, func(_, _ proof.Term, _ []proof.Term, _, _, _ proof.Term) proof.Term { return tFalse() }),
				map[int]tStepMinorHandler{}, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.go"), v("fid"), v("args")), v("l"), v("g")), v("c2"), h[0])
		})
	e.defInv("P.inv_branch",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"lbl", natTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term { return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.branch"), v("lbl")), v("l"), v("g")), v("c2"))} },
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tStepRec(tStepMotStmt(23, func(_, _ proof.Term, _ []proof.Term, _, _, _ proof.Term) proof.Term { return tFalse() }),
				map[int]tStepMinorHandler{}, v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.branch"), v("lbl")), v("l"), v("g")), v("c2"), h[0])
		})
	e.defInv("P.inv_declZero",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"id", natTy()}, {"ty", tyTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.decl"), v("id"), v("ty"), mkNone(exprTy())), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), v("g")), v("c2"))}
		},
		func(v func(string) proof.Term) proof.Term {
			return tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), v("lh"), v("id"), tApp(tC("CoreGo.zeroVal"), v("ty"))), v("ds"), v("pan"), v("vc"), v("fs")), v("g")))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(1, func(_, _ proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tApps(tC("Option.rec", tL1), exprTy(), tLam("_", optTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
					tLocUnpack(ll, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
						return tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), lh, sa[0], tApp(tC("CoreGo.zeroVal"), sa[1])), ds, pan, vc, fs), gg))
					}),
					tLam("_", exprTy(), func(proof.Term) proof.Term { return tTrue() }), sa[2])
			})
			hs := map[int]tStepMinorHandler{
				55: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					hz := tZeroValToFn(vv("ty"), vv("zv"), ps[0])
					hw := tHeapWriteToFn(vv("lh"), vv("id"), vv("zv"), vv("lh'"), ps[1])
					lhs := tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), tApp(tC("CoreGo.zeroVal"), vv("ty")))
					eqL := tEqTrans(heapTy(), vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), vv("zv")), lhs,
						tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), vv("zv")), vv("lh'"), hw),
						tEqSymm(heapTy(), lhs, tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), vv("zv")),
							tCong(valTy(), heapTy(), tLam("z", valTy(), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), z) }), tApp(tC("CoreGo.zeroVal"), vv("ty")), vv("zv"), hz)))
					return tCong(heapTy(), cfgTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term {
						return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(hh, vv("ds"), vv("pan"), vv("vc"), vv("fs")), vv("g"))
					}), vv("lh'"), lhs, eqL)
				},
			}
			return tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.decl"), v("id"), v("ty"), mkNone(exprTy())), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), v("g")), v("c2"), h[0])
		})
	e.defInv("P.inv_seq_skip",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term { return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tC("CoreGo.Stmt.skip"), v("s2")), v("l"), v("g")), v("c2"))} },
		func(v func(string) proof.Term) proof.Term { return tEq(cfgTy(), v("c2"), mkRunCfg(v("s2"), v("l"), v("g"))) },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(4, func(_, _ proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
					0: func([]proof.Term) proof.Term { return tEq(cfgTy(), cc2, mkRunCfg(sa[1], ll, gg)) },
				}, sa[0])
			})
			hs2 := map[int]tStepMinorHandler{
				0: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tApp(tStmtCases(vv("s1"), func(sx proof.Term) proof.Term {
						return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(sx, vv("l"), vv("g")), mkRunCfg(vv("s1'"), vv("l'"), vv("g'"))),
							tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
								0: func([]proof.Term) proof.Term { return tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), vv("l'"), vv("g'")), mkRunCfg(vv("s2"), vv("l"), vv("g"))) },
							}, sx))
					}, func(idx int, sExpr proof.Term, _ []proof.Term) proof.Term {
						return tLam("hst", mkStep(vv("p"), vv("tid"), mkRunCfg(sExpr, vv("l"), vv("g")), mkRunCfg(vv("s1'"), vv("l'"), vv("g'"))), func(hst proof.Term) proof.Term {
							if idx != 0 {
								return tTrueIntro()
							}
							return tFalseRec(tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), vv("l'"), vv("g'")), mkRunCfg(vv("s2"), vv("l"), vv("g"))), tApps(tC("P.inv_skip"), vv("p"), vv("tid"), vv("l"), vv("g"), mkRunCfg(vv("s1'"), vv("l'"), vv("g'")), hst))
						})
					}), ps[1])
				},
				1: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tApp(tStmtCases(vv("s1"), func(sx proof.Term) proof.Term {
						return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(sx, vv("l"), vv("g")), tC("CoreGo.Config.ub")),
							tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
								0: func([]proof.Term) proof.Term { return tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(vv("s2"), vv("l"), vv("g"))) },
							}, sx))
					}, func(idx int, sExpr proof.Term, _ []proof.Term) proof.Term {
						return tLam("hst", mkStep(vv("p"), vv("tid"), mkRunCfg(sExpr, vv("l"), vv("g")), tC("CoreGo.Config.ub")), func(hst proof.Term) proof.Term {
							if idx != 0 {
								return tTrueIntro()
							}
							return tFalseRec(tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(vv("s2"), vv("l"), vv("g"))), tApps(tC("P.inv_skip"), vv("p"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), hst))
						})
					}), ps[0])
				},
				2:  func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tRefl(cfgTy(), mkRunCfg(vv("s2"), vv("l"), vv("g"))) },
				3:  func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
				4:  func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
				89: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
			}
			return tStepRec(mot, hs2, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tC("CoreGo.Stmt.skip"), v("s2")), v("l"), v("g")), v("c2"), h[0])
		})
	e.defInv("P.inv_seq_branch",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"lbl", natTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term { return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tApp(tC("CoreGo.Stmt.branch"), v("lbl")), v("s2")), v("l"), v("g")), v("c2"))} },
		func(v func(string) proof.Term) proof.Term { return tEq(cfgTy(), v("c2"), mkRunCfg(tApp(tC("CoreGo.Stmt.branch"), v("lbl")), v("l"), v("g"))) },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(4, func(_, _ proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
					23: func(ba []proof.Term) proof.Term { return tEq(cfgTy(), cc2, mkRunCfg(tApp(tC("CoreGo.Stmt.branch"), ba[0]), ll, gg)) },
				}, sa[0])
			})
			hs := map[int]tStepMinorHandler{
				0: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tApp(tStmtCases(vv("s1"), func(sx proof.Term) proof.Term {
						return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(sx, vv("l"), vv("g")), mkRunCfg(vv("s1'"), vv("l'"), vv("g'"))),
							tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
								23: func(ba []proof.Term) proof.Term { return tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), vv("l'"), vv("g'")), mkRunCfg(tApp(tC("CoreGo.Stmt.branch"), ba[0]), vv("l"), vv("g"))) },
							}, sx))
					}, func(idx int, sExpr proof.Term, ba []proof.Term) proof.Term {
						return tLam("hst", mkStep(vv("p"), vv("tid"), mkRunCfg(sExpr, vv("l"), vv("g")), mkRunCfg(vv("s1'"), vv("l'"), vv("g'"))), func(hst proof.Term) proof.Term {
							if idx != 23 {
								return tTrueIntro()
							}
							return tFalseRec(tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), vv("l'"), vv("g'")), mkRunCfg(tApp(tC("CoreGo.Stmt.branch"), ba[0]), vv("l"), vv("g"))), tApps(tC("P.inv_branch"), vv("p"), vv("tid"), ba[0], vv("l"), vv("g"), mkRunCfg(vv("s1'"), vv("l'"), vv("g'")), hst))
						})
					}), ps[1])
				},
				1: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tApp(tStmtCases(vv("s1"), func(sx proof.Term) proof.Term {
						return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(sx, vv("l"), vv("g")), tC("CoreGo.Config.ub")),
							tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
								23: func(ba []proof.Term) proof.Term { return tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tApp(tC("CoreGo.Stmt.branch"), ba[0]), vv("l"), vv("g"))) },
							}, sx))
					}, func(idx int, sExpr proof.Term, ba []proof.Term) proof.Term {
						return tLam("hst", mkStep(vv("p"), vv("tid"), mkRunCfg(sExpr, vv("l"), vv("g")), tC("CoreGo.Config.ub")), func(hst proof.Term) proof.Term {
							if idx != 23 {
								return tTrueIntro()
							}
							return tFalseRec(tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tApp(tC("CoreGo.Stmt.branch"), ba[0]), vv("l"), vv("g"))), tApps(tC("P.inv_branch"), vv("p"), vv("tid"), ba[0], vv("l"), vv("g"), tC("CoreGo.Config.ub"), hst))
						})
					}), ps[0])
				},
				2:  func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
				3:  func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
				4:  func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
				89: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tRefl(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.branch"), vv("lbl")), vv("l"), vv("g"))) },
			}
			return tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tApp(tC("CoreGo.Stmt.branch"), v("lbl")), v("s2")), v("l"), v("g")), v("c2"), h[0])
		})
	isNilDefers := e.def("P.isNilDefers", tArr(locTy(), tProp),
		tLam("l", locTy(), func(l proof.Term) proof.Term {
			return tApps(tC("List.rec", tL1), defTy(), tLam("_", listTy(defTy()), func(proof.Term) proof.Term { return tProp }),
				tTrue(), tLam("_", defTy(), func(proof.Term) proof.Term {
					return tLam("_", listTy(defTy()), func(proof.Term) proof.Term {
						return tLam("_", tProp, func(proof.Term) proof.Term { return tFalse() })
					})
				}), tApp(tC("CoreGo.LocalState.defers"), l))
		}))
	isConsFrames := e.def("P.isConsFrames", tArr(locTy(), tProp),
		tLam("l", locTy(), func(l proof.Term) proof.Term {
			return tApps(tC("List.rec", tL1), frTy(), tLam("_", listTy(frTy()), func(proof.Term) proof.Term { return tProp }),
				tFalse(), tLam("_", frTy(), func(proof.Term) proof.Term {
					return tLam("_", listTy(frTy()), func(proof.Term) proof.Term {
						return tLam("_", tProp, func(proof.Term) proof.Term { return tTrue() })
					})
				}), tApp(tC("CoreGo.LocalState.frames"), l))
		}))
	e.defInv("P.inv_returnRun",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"res", listTy(exprTy())}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApp(isNilDefers, v("l")),
				tApp(isConsFrames, v("l")),
				mkStep(v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), v("res")), v("l"), v("g")), v("c2")),
			}
		},
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(9, func(_, _ proof.Term, _ []proof.Term, ll, _, _ proof.Term) proof.Term {
				return tArrs(tApp(isNilDefers, ll), tApp(isConsFrames, ll), tFalse())
			})
			hs := map[int]tStepMinorHandler{
				44: func(func(string) proof.Term, []proof.Term, []proof.Term) proof.Term {
					return tLam("hd", tFalse(), func(hd proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return hd }) })
				},
				45: func(func(string) proof.Term, []proof.Term, []proof.Term) proof.Term {
					return tLam("_", tTrue(), func(proof.Term) proof.Term { return tLam("hf", tFalse(), func(hf proof.Term) proof.Term { return hf }) })
				},
				46: func(func(string) proof.Term, []proof.Term, []proof.Term) proof.Term {
					return tLam("_", tTrue(), func(proof.Term) proof.Term { return tLam("hf", tFalse(), func(hf proof.Term) proof.Term { return hf }) })
				},
				47: func(func(string) proof.Term, []proof.Term, []proof.Term) proof.Term {
					return tLam("_", tTrue(), func(proof.Term) proof.Term { return tLam("hf", tFalse(), func(hf proof.Term) proof.Term { return hf }) })
				},
			}
			// Fix binder type on 44 (2nd arg is isConsFrames ll, not Prop).
			hs[44] = func(vv func(string) proof.Term, _ []proof.Term, _ []proof.Term) proof.Term {
				ll := mkLoc(vv("lh"), mkCons(defTy(), tApps(tC("CoreGo.DeferFrame.mk"), vv("funcId"), vv("argVs")), vv("rest")), vv("pan"), vv("vc"), vv("fs"))
				return tLam("hd", tFalse(), func(hd proof.Term) proof.Term { return tLam("_", tApp(isConsFrames, ll), func(proof.Term) proof.Term { return hd }) })
			}
			return tApps(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), v("res")), v("l"), v("g")), v("c2"), h[2]), h[0], h[1])
		})
	e.defInv("P.inv_seq_retRun",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"res", listTy(exprTy())}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApp(isNilDefers, v("l")),
				tApp(isConsFrames, v("l")),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tApp(tC("CoreGo.Stmt.returnRun"), v("res")), v("s2")), v("l"), v("g")), v("c2")),
			}
		},
		func(v func(string) proof.Term) proof.Term { return tEq(cfgTy(), v("c2"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), v("res")), v("l"), v("g"))) },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(4, func(_, _ proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
					9: func(ra []proof.Term) proof.Term {
						return tArrs(tApp(isNilDefers, ll), tApp(isConsFrames, ll), tEq(cfgTy(), cc2, mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), ra[0]), ll, gg)))
					},
				}, sa[0])
			})
			hs := map[int]tStepMinorHandler{
				0: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tApp(tStmtCases(vv("s1"), func(sx proof.Term) proof.Term {
						return tArr(tApps(tC("CoreGo.CanSeqLeftEq"), sx, mkBool(true)),
							tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
								9: func(ra []proof.Term) proof.Term {
									return tArrs(tApp(isNilDefers, vv("l")), tApp(isConsFrames, vv("l")), tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), vv("l'"), vv("g'")), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), ra[0]), vv("l"), vv("g"))))
								},
							}, sx))
					}, func(idx int, sExpr proof.Term, ra []proof.Term) proof.Term {
						return tLam("hc", tApps(tC("CoreGo.CanSeqLeftEq"), sExpr, mkBool(true)), func(hc proof.Term) proof.Term {
							if idx != 9 {
								return tTrueIntro()
							}
							return tLam("_", tApp(isNilDefers, vv("l")), func(proof.Term) proof.Term {
								return tLam("_", tApp(isConsFrames, vv("l")), func(proof.Term) proof.Term {
									return tFalseRec(tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), vv("l'"), vv("g'")), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), ra[0]), vv("l"), vv("g"))), boolFT(hc))
								})
							})
						})
					}), ps[0])
				},
				1: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tApp(tStmtCases(vv("s1"), func(sx proof.Term) proof.Term {
						return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(sx, vv("l"), vv("g")), tC("CoreGo.Config.ub")),
							tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
								9: func(ra []proof.Term) proof.Term {
									return tArrs(tApp(isNilDefers, vv("l")), tApp(isConsFrames, vv("l")), tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), ra[0]), vv("l"), vv("g"))))
								},
							}, sx))
					}, func(idx int, sExpr proof.Term, ra []proof.Term) proof.Term {
						return tLam("hst", mkStep(vv("p"), vv("tid"), mkRunCfg(sExpr, vv("l"), vv("g")), tC("CoreGo.Config.ub")), func(hst proof.Term) proof.Term {
							if idx != 9 {
								return tTrueIntro()
							}
							return tLam("hd", tApp(isNilDefers, vv("l")), func(hd proof.Term) proof.Term {
								return tLam("hf", tApp(isConsFrames, vv("l")), func(hf proof.Term) proof.Term {
									return tFalseRec(tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), ra[0]), vv("l"), vv("g"))), tApps(tC("P.inv_returnRun"), vv("p"), vv("tid"), ra[0], vv("l"), vv("g"), tC("CoreGo.Config.ub"), hd, hf, hst))
								})
							})
						})
					}), ps[0])
				},
				2: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
				3: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
				4: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLam("_", tApp(isNilDefers, vv("l")), func(proof.Term) proof.Term {
						return tLam("_", tApp(isConsFrames, vv("l")), func(proof.Term) proof.Term {
							return tRefl(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), vv("res")), vv("l"), vv("g")))
						})
					})
				},
				89: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
			}
			return tApps(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tApp(tC("CoreGo.Stmt.returnRun"), v("res")), v("s2")), v("l"), v("g")), v("c2"), h[2]), h[0], h[1])
		})
	e.defInv("P.inv_forRun_skip",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", optTy(exprTy())}, {"b", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term { return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("c"), v("b"), tC("CoreGo.Stmt.skip")), v("l"), v("g")), v("c2"))} },
		func(v func(string) proof.Term) proof.Term { return tEq(cfgTy(), v("c2"), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), v("c"), v("b")), v("l"), v("g"))) },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(28, func(_, _ proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
					0: func([]proof.Term) proof.Term { return tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.for"), sa[0], sa[1]), ll, gg)) },
				}, sa[2])
			})
			hs := map[int]tStepMinorHandler{
				90: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tApp(tStmtCases(vv("cur"), func(sx proof.Term) proof.Term {
						return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(sx, vv("l"), vv("g")), mkRunCfg(vv("cur'"), vv("l'"), vv("g'"))),
							tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
								0: func([]proof.Term) proof.Term { return tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), vv("cur'")), vv("l'"), vv("g'")), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), vv("c"), vv("b")), vv("l"), vv("g"))) },
							}, sx))
					}, func(idx int, sExpr proof.Term, _ []proof.Term) proof.Term {
						return tLam("hst", mkStep(vv("p"), vv("tid"), mkRunCfg(sExpr, vv("l"), vv("g")), mkRunCfg(vv("cur'"), vv("l'"), vv("g'"))), func(hst proof.Term) proof.Term {
							if idx != 0 {
								return tTrueIntro()
							}
							return tFalseRec(tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), vv("cur'")), vv("l'"), vv("g'")), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), vv("c"), vv("b")), vv("l"), vv("g"))), tApps(tC("P.inv_skip"), vv("p"), vv("tid"), vv("l"), vv("g"), mkRunCfg(vv("cur'"), vv("l'"), vv("g'")), hst))
						})
					}), ps[1])
				},
				91: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tApp(tStmtCases(vv("cur"), func(sx proof.Term) proof.Term {
						return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(sx, vv("l"), vv("g")), tC("CoreGo.Config.ub")),
							tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
								0: func([]proof.Term) proof.Term { return tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), vv("c"), vv("b")), vv("l"), vv("g"))) },
							}, sx))
					}, func(idx int, sExpr proof.Term, _ []proof.Term) proof.Term {
						return tLam("hst", mkStep(vv("p"), vv("tid"), mkRunCfg(sExpr, vv("l"), vv("g")), tC("CoreGo.Config.ub")), func(hst proof.Term) proof.Term {
							if idx != 0 {
								return tTrueIntro()
							}
							return tFalseRec(tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), vv("c"), vv("b")), vv("l"), vv("g"))), tApps(tC("P.inv_skip"), vv("p"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), hst))
						})
					}), ps[0])
				},
				92: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tRefl(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), vv("c"), vv("b")), vv("l"), vv("g"))) },
				93: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
				94: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
				95: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
			}
			return tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("c"), v("b"), tC("CoreGo.Stmt.skip")), v("l"), v("g")), v("c2"), h[0])
		})
	e.defInv("P.inv_forRun_break",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", optTy(exprTy())}, {"b", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term { return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("c"), v("b"), tApp(tC("CoreGo.Stmt.branch"), nat0)), v("l"), v("g")), v("c2"))} },
		func(v func(string) proof.Term) proof.Term { return tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), v("l"), v("g"))) },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(28, func(_, _ proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
					23: func([]proof.Term) proof.Term { return tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), ll, gg)) },
				}, sa[2])
			})
			hs := map[int]tStepMinorHandler{
				90: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tApp(tStmtCases(vv("cur"), func(sx proof.Term) proof.Term {
						return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(sx, vv("l"), vv("g")), mkRunCfg(vv("cur'"), vv("l'"), vv("g'"))),
							tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
								23: func([]proof.Term) proof.Term { return tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), vv("cur'")), vv("l'"), vv("g'")), mkRunCfg(tC("CoreGo.Stmt.skip"), vv("l"), vv("g"))) },
							}, sx))
					}, func(idx int, sExpr proof.Term, ba []proof.Term) proof.Term {
						return tLam("hst", mkStep(vv("p"), vv("tid"), mkRunCfg(sExpr, vv("l"), vv("g")), mkRunCfg(vv("cur'"), vv("l'"), vv("g'"))), func(hst proof.Term) proof.Term {
							if idx != 23 {
								return tTrueIntro()
							}
							return tFalseRec(tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), vv("cur'")), vv("l'"), vv("g'")), mkRunCfg(tC("CoreGo.Stmt.skip"), vv("l"), vv("g"))), tApps(tC("P.inv_branch"), vv("p"), vv("tid"), ba[0], vv("l"), vv("g"), mkRunCfg(vv("cur'"), vv("l'"), vv("g'")), hst))
						})
					}), ps[1])
				},
				91: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tApp(tStmtCases(vv("cur"), func(sx proof.Term) proof.Term {
						return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(sx, vv("l"), vv("g")), tC("CoreGo.Config.ub")),
							tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
								23: func([]proof.Term) proof.Term { return tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), vv("l"), vv("g"))) },
							}, sx))
					}, func(idx int, sExpr proof.Term, ba []proof.Term) proof.Term {
						return tLam("hst", mkStep(vv("p"), vv("tid"), mkRunCfg(sExpr, vv("l"), vv("g")), tC("CoreGo.Config.ub")), func(hst proof.Term) proof.Term {
							if idx != 23 {
								return tTrueIntro()
							}
							return tFalseRec(tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), vv("l"), vv("g"))), tApps(tC("P.inv_branch"), vv("p"), vv("tid"), ba[0], vv("l"), vv("g"), tC("CoreGo.Config.ub"), hst))
						})
					}), ps[0])
				},
				92: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
				93: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tRefl(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), vv("l"), vv("g"))) },
				94: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
				95: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
			}
			return tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("c"), v("b"), tApp(tC("CoreGo.Stmt.branch"), nat0)), v("l"), v("g")), v("c2"), h[0])
		})
	e.defInv("P.inv_returnStart",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"re", exprTy()}, {"rest", listTy(exprTy())}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term { return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.return"), mkCons(exprTy(), v("re"), v("rest"))), v("l"), v("g")), v("c2"))} },
		func(v func(string) proof.Term) proof.Term { return tEq(cfgTy(), v("c2"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), mkCons(exprTy(), v("re"), v("rest"))), v("l"), v("g"))) },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(8, func(_, _ proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tApps(tC("List.rec", tL1), exprTy(), tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
					tTrue(),
					tLam("x", exprTy(), func(x proof.Term) proof.Term {
						return tLam("xs", listTy(exprTy()), func(xs proof.Term) proof.Term {
							return tLam("_", tProp, func(proof.Term) proof.Term {
								return tEq(cfgTy(), cc2, mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), mkCons(exprTy(), x, xs)), ll, gg))
							})
						})
					}), sa[0])
			})
			hs := map[int]tStepMinorHandler{
				42: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tRefl(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), mkCons(exprTy(), vv("re"), vv("rest"))), vv("l"), vv("g")))
				},
				43: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
			}
			return tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.return"), mkCons(exprTy(), v("re"), v("rest"))), v("l"), v("g")), v("c2"), h[0])
		})
	e.defInv("P.inv_for_none",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"b", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term { return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), mkNone(exprTy()), v("b")), v("l"), v("g")), v("c2"))} },
		func(v func(string) proof.Term) proof.Term { return tEq(cfgTy(), v("c2"), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), mkNone(exprTy()), v("b"), v("b")), v("l"), v("g"))) },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(6, func(_, _ proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tApps(tC("Option.rec", tL1), exprTy(), tLam("_", optTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
					tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), mkNone(exprTy()), sa[1], sa[1]), ll, gg)),
					tLam("_", exprTy(), func(proof.Term) proof.Term { return tTrue() }), sa[0])
			})
			hs := map[int]tStepMinorHandler{
				15: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
				16: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
				17: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tRefl(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), mkNone(exprTy()), vv("b"), vv("b")), vv("l"), vv("g"))) },
			}
			return tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), mkNone(exprTy()), v("b")), v("l"), v("g")), v("c2"), h[0])
		})
	e.defInv("P.inv_for_some",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", exprTy()}, {"b", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term { return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), mkSome(exprTy(), v("c")), v("b")), v("l"), v("g")), v("c2"))} },
		func(v func(string) proof.Term) proof.Term {
			lhs := tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), v("l")), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("c"))
			return tOr(
				tAnd(tEq(optTy(valTy()), lhs, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), v("c2"), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), mkSome(exprTy(), v("c")), v("b"), v("b")), v("l"), v("g")))),
				tAnd(tEq(optTy(valTy()), lhs, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), v("l"), v("g")))))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(6, func(_, _ proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tApps(tC("Option.rec", tL1), exprTy(), tLam("_", optTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
					tTrue(),
					tLam("cx", exprTy(), func(cx proof.Term) proof.Term {
						lhs := tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), ll), tApp(tC("CoreGo.GlobalState.heap"), gg), cx)
						return tOr(
							tAnd(tEq(optTy(valTy()), lhs, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), mkSome(exprTy(), cx), sa[1], sa[1]), ll, gg))),
							tAnd(tEq(optTy(valTy()), lhs, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), ll, gg))))
					}), sa[0])
			})
			hs := map[int]tStepMinorHandler{
				15: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					ev := evalToFn(tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("c"), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true))), ps[0])
					lhs := tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("c"))
					a := tAnd(tEq(optTy(valTy()), lhs, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), mkSome(exprTy(), vv("c")), vv("b"), vv("b")), vv("l"), vv("g")), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), mkSome(exprTy(), vv("c")), vv("b"), vv("b")), vv("l"), vv("g"))))
					bb := tAnd(tEq(optTy(valTy()), lhs, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), mkSome(exprTy(), vv("c")), vv("b"), vv("b")), vv("l"), vv("g")), mkRunCfg(tC("CoreGo.Stmt.skip"), vv("l"), vv("g"))))
					return tOrInl(a, bb, tAndI(tEq(optTy(valTy()), lhs, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), mkSome(exprTy(), vv("c")), vv("b"), vv("b")), vv("l"), vv("g")), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), mkSome(exprTy(), vv("c")), vv("b"), vv("b")), vv("l"), vv("g"))), ev, tRefl(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), mkSome(exprTy(), vv("c")), vv("b"), vv("b")), vv("l"), vv("g")))))
				},
				16: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					ev := evalToFn(tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("c"), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false))), ps[0])
					lhs := tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), vv("l")), tApp(tC("CoreGo.GlobalState.heap"), vv("g")), vv("c"))
					a := tAnd(tEq(optTy(valTy()), lhs, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), vv("l"), vv("g")), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), mkSome(exprTy(), vv("c")), vv("b"), vv("b")), vv("l"), vv("g"))))
					bb := tAnd(tEq(optTy(valTy()), lhs, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), vv("l"), vv("g")), mkRunCfg(tC("CoreGo.Stmt.skip"), vv("l"), vv("g"))))
					return tOrInr(a, bb, tAndI(tEq(optTy(valTy()), lhs, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), vv("l"), vv("g")), mkRunCfg(tC("CoreGo.Stmt.skip"), vv("l"), vv("g"))), ev, tRefl(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), vv("l"), vv("g")))))
				},
				17: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
			}
			return tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), mkSome(exprTy(), v("c")), v("b")), v("l"), v("g")), v("c2"), h[0])
		})
	e.defInv("P.inv_if",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", exprTy()}, {"s1", stmtTy()}, {"s2", stmtTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"cs", chMapTy()}, {"na", natTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
					return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), w("psx"), w("vcx"), w("tx"), v("c")), tFalse())
				}),
				tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
					return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, w("vcx"), w("tx"), v("c"), w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
				}),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.if"), v("c"), v("s1"), v("s2")), mkLocFree(v("lh"), v("vc"), v("fs")), mkGCh(v("cs"), v("na"))), v("c2")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			ev := tApps(tC("CoreGo.evalExpr"), v("lh"), emptyH, v("c"))
			l2 := mkLocFree(v("lh"), tApps(tC("CoreGo.vcTick"), v("vc"), v("tid")), v("fs"))
			g := mkGCh(v("cs"), v("na"))
			return tOr(
				tAnd(tEq(optTy(valTy()), ev, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), v("c2"), mkRunCfg(v("s1"), l2, g))),
				tAnd(tEq(optTy(valTy()), ev, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), v("c2"), mkRunCfg(v("s2"), l2, g))))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			hNoR, hNil := h[0], h[1]
			mot := tStepMotStmt(5, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tLocUnpack(ll, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
					return tGUnpack(gg, func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
						ev := tApps(tC("CoreGo.evalExpr"), lh, gh, sa[0])
						l2 := mkLoc(lh, ds, pan, tApps(tC("CoreGo.vcTick"), vc, tt), fs)
						res := tOr(
							tAnd(tEq(optTy(valTy()), ev, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), cc2, mkRunCfg(sa[1], l2, gg))),
							tAnd(tEq(optTy(valTy()), ev, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), cc2, mkRunCfg(sa[2], l2, gg))))
						return tArr(tEq(listTy(accTy()), ps, emptyPS),
							tArr(tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), w("psx"), w("vcx"), w("tx"), sa[0]), tFalse())
							}),
								tArr(tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
									return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, w("vcx"), w("tx"), sa[0], w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
								}), res)))
					})
				})
			})
			mkIfBr := func(isTrue bool) tStepMinorHandler {
				return func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("hps", tEq(listTy(accTy()), vv("ps"), emptyPS), func(hps proof.Term) proof.Term {
						return tLam("_", tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
							return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), w("psx"), w("vcx"), w("tx"), vv("c")), tFalse())
						}), func(proof.Term) proof.Term {
							return tLam("hn", tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, w("vcx"), w("tx"), vv("c"), w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
							}), func(hn proof.Term) proof.Term {
								hvt := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[0]))
								hnr := tEqSubst(listTy(accTy()), vv("ps"), emptyPS, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.NoExprGlobalRace"), z, vv("vc'"), vv("tid"), vv("c"), vv("ps'")) }, ps[1], hps)
								hpse := tApps(hn, vv("vc'"), vv("tid"), vv("ps'"), hnr)
								bVal := mkBool(isTrue)
								ev := evalToFn(vv("lh"), vv("gh"), vv("c"), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), bVal)), ps[2])
								br := vv("s2")
								if isTrue {
									br = vv("s1")
								}
								g0 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
								g1 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))
								eqG := tEqTrans(gTy(), g1, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), emptyPS, vv("na"), vv("obs")), g0,
									tCong(listTy(accTy()), gTy(), tLam("pp", listTy(accTy()), func(pp proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), pp, vv("na"), vv("obs")) }), vv("ps'"), emptyPS, hpse),
									tCong(listTy(accTy()), gTy(), tLam("pp", listTy(accTy()), func(pp proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), pp, vv("na"), vv("obs")) }), emptyPS, vv("ps"), tEqSymm(listTy(accTy()), vv("ps"), emptyPS, hps)))
								l1 := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs"))
								l2 := mkLoc(vv("lh"), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"))
								eqL := tCong(vcTy(), locTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return mkLoc(vv("lh"), vv("ds"), vv("pan"), vx, vv("fs")) }), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), hvt)
								eqC := tEqTrans(cfgTy(), mkRunCfg(br, l1, g1), mkRunCfg(br, l2, g1), mkRunCfg(br, l2, g0),
									tCong(locTy(), cfgTy(), tLam("ll", locTy(), func(ll proof.Term) proof.Term { return mkRunCfg(br, ll, g1) }), l1, l2, eqL),
									tCong(gTy(), cfgTy(), tLam("gg", gTy(), func(gg proof.Term) proof.Term { return mkRunCfg(br, l2, gg) }), g1, g0, eqG))
								evT := tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c"))
								a := tAnd(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), mkRunCfg(br, l1, g1), mkRunCfg(vv("s1"), l2, g0)))
								bb := tAnd(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), mkRunCfg(br, l1, g1), mkRunCfg(vv("s2"), l2, g0)))
								if isTrue {
									return tOrInl(a, bb, tAndI(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), bVal))), tEq(cfgTy(), mkRunCfg(br, l1, g1), mkRunCfg(br, l2, g0)), ev, eqC))
								}
								return tOrInr(a, bb, tAndI(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), bVal))), tEq(cfgTy(), mkRunCfg(br, l1, g1), mkRunCfg(br, l2, g0)), ev, eqC))
							})
						})
					})
				}
			}
			hs := map[int]tStepMinorHandler{
				12: mkIfBr(true),
				13: mkIfBr(false),
				14: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("_", tEq(listTy(accTy()), tApp(tC("CoreGo.GlobalState.pending"), vv("g")), emptyPS), func(proof.Term) proof.Term {
						return tLam("hr", tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
							return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), w("psx"), w("vcx"), w("tx"), vv("c")), tFalse())
						}), func(hr proof.Term) proof.Term {
							return tLam("_", tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, w("vcx"), w("tx"), vv("c"), w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
							}), func(proof.Term) proof.Term {
								return tFalseRec(tOr(tTrue(), tTrue()), tApps(hr, tApp(tC("CoreGo.GlobalState.pending"), vv("g")), tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid"), ps[0]))
							})
						})
					})
				},
			}
			// Fix ctor 14 goal type accurately:
			hs[14] = func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				c, s1, s2, tid := vv("c"), vv("s1"), vv("s2"), vv("tid")
				return tApps(tC("CoreGo.LocalState.rec", tL0),
					tLam("lx", locTy(), func(lx proof.Term) proof.Term {
						return tPi("gx", gTy(), func(gx proof.Term) proof.Term {
							return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), gx), tApp(tC("CoreGo.LocalState.vc"), lx), tid, c),
								tLocUnpack(lx, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
									return tGUnpack(gx, func(gh, ms, cs, av, psx, na, obs proof.Term) proof.Term {
										l2 := mkLoc(lh, ds, pan, tApps(tC("CoreGo.vcTick"), vc, tid), fs)
										evT := tApps(tC("CoreGo.evalExpr"), lh, gh, c)
										goal := tOr(
											tAnd(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(s1, l2, gx))),
											tAnd(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(s2, l2, gx))))
										return tArrs(
											tEq(listTy(accTy()), psx, emptyPS),
											tPis([]tBnd{{"ps1", listTy(accTy())}, {"vc1", vcTy()}, {"t1", natTy()}}, func(w func(string) proof.Term) proof.Term {
												return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), w("ps1"), w("vc1"), w("t1"), c), tFalse())
											}),
											tPis([]tBnd{{"vc1", vcTy()}, {"t1", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
												return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, w("vc1"), w("t1"), c, w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
											}),
											goal)
									})
								}))
						})
					}),
					tLams([]tBnd{{"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}}, func(lu func(string) proof.Term) proof.Term {
						lh, ds, pan, vc, fs := lu("lh"), lu("ds"), lu("pan"), lu("vc"), lu("fs")
						l0 := mkLoc(lh, ds, pan, vc, fs)
						l2 := mkLoc(lh, ds, pan, tApps(tC("CoreGo.vcTick"), vc, tid), fs)
						return tLam("gx", gTy(), func(gx proof.Term) proof.Term {
							return tApps(tC("CoreGo.GlobalState.rec", tL0),
								tLam("gy", gTy(), func(gy proof.Term) proof.Term {
									return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), gy), vc, tid, c),
										tGUnpack(gy, func(gh, ms, cs, av, psx, na, obs proof.Term) proof.Term {
											evT := tApps(tC("CoreGo.evalExpr"), lh, gh, c)
											goal := tOr(
												tAnd(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(s1, l2, gy))),
												tAnd(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(s2, l2, gy))))
											return tArrs(
												tEq(listTy(accTy()), psx, emptyPS),
												tPis([]tBnd{{"ps1", listTy(accTy())}, {"vc1", vcTy()}, {"t1", natTy()}}, func(w func(string) proof.Term) proof.Term {
													return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), w("ps1"), w("vc1"), w("t1"), c), tFalse())
												}),
												tPis([]tBnd{{"vc1", vcTy()}, {"t1", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
													return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, w("vc1"), w("t1"), c, w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
												}),
												goal)
										}))
								}),
								tLams([]tBnd{{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"psx", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(gu func(string) proof.Term) proof.Term {
									gh, ms, cs, av, psx, na, obs := gu("gh"), gu("ms"), gu("cs"), gu("av"), gu("psx"), gu("na"), gu("obs")
									g0 := mkG(gh, ms, cs, av, psx, na, obs)
									evT := tApps(tC("CoreGo.evalExpr"), lh, gh, c)
									goal := tOr(
										tAnd(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(s1, l2, g0))),
										tAnd(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(s2, l2, g0))))
									return tLam("hrc", tApps(tC("CoreGo.HasExprGlobalRace"), psx, vc, tid, c), func(hrc proof.Term) proof.Term {
										return tLam("_", tEq(listTy(accTy()), psx, emptyPS), func(proof.Term) proof.Term {
											return tLam("hr", tPis([]tBnd{{"ps1", listTy(accTy())}, {"vc1", vcTy()}, {"t1", natTy()}}, func(w func(string) proof.Term) proof.Term {
												return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), w("ps1"), w("vc1"), w("t1"), c), tFalse())
											}), func(hr proof.Term) proof.Term {
												return tLam("_", tPis([]tBnd{{"vc1", vcTy()}, {"t1", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
													return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, w("vc1"), w("t1"), c, w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
												}), func(proof.Term) proof.Term {
													_ = l0
													return tFalseRec(goal, tApps(hr, psx, vc, tid, hrc))
												})
											})
										})
									})
								}), gx)
						})
					}), vv("l"), vv("g"), ps[0])
			}
			return tApps(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.if"), v("c"), v("s1"), v("s2")), mkLocFree(v("lh"), v("vc"), v("fs")), mkGCh(v("cs"), v("na"))), v("c2"), h[2]),
				tRefl(listTy(accTy()), emptyPS), hNoR, hNil)
		})
	e.defInv("P.inv_assert_true",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", exprTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"cs", chMapTy()}, {"na", natTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
					return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), w("psx"), w("vcx"), w("tx"), v("c")), tFalse())
				}),
				tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
					return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, w("vcx"), w("tx"), v("c"), w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
				}),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), emptyH, v("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))),
				mkStep(v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.assert"), v("c")), mkLocFree(v("lh"), v("vc"), v("fs")), mkGCh(v("cs"), v("na"))), v("c2")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			return tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(v("lh"), tApps(tC("CoreGo.vcTick"), v("vc"), v("tid")), v("fs")), mkGCh(v("cs"), v("na"))))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(24, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tLocUnpack(ll, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
					return tGUnpack(gg, func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
						l2 := mkLoc(lh, ds, pan, tApps(tC("CoreGo.vcTick"), vc, tt), fs)
						return tArr(tEq(listTy(accTy()), ps, emptyPS),
							tArr(tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), w("psx"), w("vcx"), w("tx"), sa[0]), tFalse())
							}),
								tArr(tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
									return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, w("vcx"), w("tx"), sa[0], w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
								}),
									tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, sa[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))),
										tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), l2, gg))))))
					})
				})
			})
			hs := map[int]tStepMinorHandler{
				58: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("hps", tEq(listTy(accTy()), vv("ps"), emptyPS), func(hps proof.Term) proof.Term {
						return tLam("_", tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
							return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), w("psx"), w("vcx"), w("tx"), vv("c")), tFalse())
						}), func(proof.Term) proof.Term {
							return tLam("hn", tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, w("vcx"), w("tx"), vv("c"), w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
							}), func(hn proof.Term) proof.Term {
								return tLam("_", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), func(proof.Term) proof.Term {
									hvt := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[0]))
									hnr := tEqSubst(listTy(accTy()), vv("ps"), emptyPS, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.NoExprGlobalRace"), z, vv("vc'"), vv("tid"), vv("c"), vv("ps'")) }, ps[1], hps)
									hpse := tApps(hn, vv("vc'"), vv("tid"), vv("ps'"), hnr)
									g0 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
									g1 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))
									eqG := tEqTrans(gTy(), g1, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), emptyPS, vv("na"), vv("obs")), g0,
										tCong(listTy(accTy()), gTy(), tLam("pp", listTy(accTy()), func(pp proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), pp, vv("na"), vv("obs")) }), vv("ps'"), emptyPS, hpse),
										tCong(listTy(accTy()), gTy(), tLam("pp", listTy(accTy()), func(pp proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), pp, vv("na"), vv("obs")) }), emptyPS, vv("ps"), tEqSymm(listTy(accTy()), vv("ps"), emptyPS, hps)))
									l1 := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs"))
									l2 := mkLoc(vv("lh"), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"))
									eqL := tCong(vcTy(), locTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return mkLoc(vv("lh"), vv("ds"), vv("pan"), vx, vv("fs")) }), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), hvt)
									return tEqTrans(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), l1, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g0),
										tCong(locTy(), cfgTy(), tLam("ll", locTy(), func(ll proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), ll, g1) }), l1, l2, eqL),
										tCong(gTy(), cfgTy(), tLam("gg", gTy(), func(gg proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), l2, gg) }), g1, g0, eqG))
								})
							})
						})
					})
				},
				59: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					l2 := mkLoc(vv("lh"), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"))
					g0 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
					goal := tEq(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.panic"), tC("CoreGo.assertFailedExpr")), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g0))
					return tLam("_", tEq(listTy(accTy()), vv("ps"), emptyPS), func(proof.Term) proof.Term {
						return tLam("_", tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
							return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), w("psx"), w("vcx"), w("tx"), vv("c")), tFalse())
						}), func(proof.Term) proof.Term {
							return tLam("_", tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, w("vcx"), w("tx"), vv("c"), w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
							}), func(proof.Term) proof.Term {
								return tLam("hev", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), func(hev proof.Term) proof.Term {
									evF := evalToFn(vv("lh"), vv("gh"), vv("c"), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false))), ps[2])
									eqV := someInjVal(tApp(tC("CoreGo.Val.bool"), mkBool(false)), tApp(tC("CoreGo.Val.bool"), mkBool(true)), tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false))), evF), hev))
									return tFalseRec(goal, boolFT(valBoolInj(mkBool(false), mkBool(true), eqV)))
								})
							})
						})
					})
				},
				60: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					c, tid := vv("c"), vv("tid")
					body := func(lx, gx proof.Term) proof.Term {
						return tLocUnpack(lx, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
							return tGUnpack(gx, func(gh, ms, cs, av, psx, na, obs proof.Term) proof.Term {
								l2 := mkLoc(lh, ds, pan, tApps(tC("CoreGo.vcTick"), vc, tid), fs)
								return tArrs(
									tEq(listTy(accTy()), psx, emptyPS),
									tPis([]tBnd{{"ps1", listTy(accTy())}, {"vc1", vcTy()}, {"t1", natTy()}}, func(w func(string) proof.Term) proof.Term {
										return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), w("ps1"), w("vc1"), w("t1"), c), tFalse())
									}),
									tPis([]tBnd{{"vc1", vcTy()}, {"t1", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
										return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, w("vc1"), w("t1"), c, w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
									}),
									tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, c), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))),
									tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, gx)))
							})
						})
					}
					return tApps(tC("CoreGo.LocalState.rec", tL0),
						tLam("lx", locTy(), func(lx proof.Term) proof.Term {
							return tPi("gx", gTy(), func(gx proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), gx), tApp(tC("CoreGo.LocalState.vc"), lx), tid, c), body(lx, gx))
							})
						}),
						tLams([]tBnd{{"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}}, func(lu func(string) proof.Term) proof.Term {
							lh, ds, pan, vc, fs := lu("lh"), lu("ds"), lu("pan"), lu("vc"), lu("fs")
							l2 := mkLoc(lh, ds, pan, tApps(tC("CoreGo.vcTick"), vc, tid), fs)
							return tLam("gx", gTy(), func(gx proof.Term) proof.Term {
								return tApps(tC("CoreGo.GlobalState.rec", tL0),
									tLam("gy", gTy(), func(gy proof.Term) proof.Term {
										return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), gy), vc, tid, c),
											tGUnpack(gy, func(gh, ms, cs, av, psx, na, obs proof.Term) proof.Term {
												return tArrs(
													tEq(listTy(accTy()), psx, emptyPS),
													tPis([]tBnd{{"ps1", listTy(accTy())}, {"vc1", vcTy()}, {"t1", natTy()}}, func(w func(string) proof.Term) proof.Term {
														return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), w("ps1"), w("vc1"), w("t1"), c), tFalse())
													}),
													tPis([]tBnd{{"vc1", vcTy()}, {"t1", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
														return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, w("vc1"), w("t1"), c, w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
													}),
													tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, c), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))),
													tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, gy)))
											}))
									}),
									tLams([]tBnd{{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"psx", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(gu func(string) proof.Term) proof.Term {
										gh, ms, cs, av, psx, na, obs := gu("gh"), gu("ms"), gu("cs"), gu("av"), gu("psx"), gu("na"), gu("obs")
										g0 := mkG(gh, ms, cs, av, psx, na, obs)
										goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g0))
										return tLam("hrc", tApps(tC("CoreGo.HasExprGlobalRace"), psx, vc, tid, c), func(hrc proof.Term) proof.Term {
											return tLam("_", tEq(listTy(accTy()), psx, emptyPS), func(proof.Term) proof.Term {
												return tLam("hr", tPis([]tBnd{{"ps1", listTy(accTy())}, {"vc1", vcTy()}, {"t1", natTy()}}, func(w func(string) proof.Term) proof.Term {
													return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), w("ps1"), w("vc1"), w("t1"), c), tFalse())
												}), func(hr proof.Term) proof.Term {
													return tLam("_", tPis([]tBnd{{"vc1", vcTy()}, {"t1", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
														return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, w("vc1"), w("t1"), c, w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
													}), func(proof.Term) proof.Term {
														return tLam("_", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, c), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), func(proof.Term) proof.Term {
															return tFalseRec(goal, tApps(hr, psx, vc, tid, hrc))
														})
													})
												})
											})
										})
									}), gx)
							})
						}), vv("l"), vv("g"), ps[0])
				},
			}
			return tApps(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.assert"), v("c")), mkLocFree(v("lh"), v("vc"), v("fs")), mkGCh(v("cs"), v("na"))), v("c2"), h[3]),
				tRefl(listTy(accTy()), emptyPS), h[0], h[1], h[2])
		})
	e.defInv("P.inv_assign_local",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"id", natTy()}, {"ty", tyTy()}, {"rhs", exprTy()}, {"val", valTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"cs", chMapTy()}, {"na", natTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
					return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), w("psx"), w("vcx"), w("tx"), v("rhs")), tFalse())
				}),
				tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
					return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, w("vcx"), w("tx"), v("rhs"), w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
				}),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), emptyH, v("rhs")), mkSome(valTy(), v("val"))),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("id"), v("ty")), v("rhs")), mkLocFree(v("lh"), v("vc"), v("fs")), mkGCh(v("cs"), v("na"))), v("c2")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			return tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(tApps(tC("CoreGo.heapWrite"), v("lh"), v("id"), v("val")), tApps(tC("CoreGo.vcTick"), v("vc"), v("tid")), v("fs")), mkGCh(v("cs"), v("na"))))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			motTy := tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"c1", cfgTy()}, {"c2", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArr(mkStep(w("p"), w("tid"), w("c1"), w("c2")), tProp)
			})
			alPost := e.def("P.al_post", tArrs(natTy(), natTy(), exprTy(), locTy(), gTy(), cfgTy(), tProp),
				tLams([]tBnd{{"tt", natTy()}, {"id", natTy()}, {"rhs", exprTy()}, {"ll", locTy()}, {"gg", gTy()}, {"cc2", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
					lh := tApp(tC("CoreGo.LocalState.locals"), w("ll"))
					ds := tApp(tC("CoreGo.LocalState.defers"), w("ll"))
					pan := tApp(tC("CoreGo.LocalState.panic"), w("ll"))
					vc := tApp(tC("CoreGo.LocalState.vc"), w("ll"))
					fs := tApp(tC("CoreGo.LocalState.frames"), w("ll"))
					gh := tApp(tC("CoreGo.GlobalState.heap"), w("gg"))
					ps := tApp(tC("CoreGo.GlobalState.pending"), w("gg"))
					return tArr(tEq(listTy(accTy()), ps, emptyPS),
						tArr(tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(u func(string) proof.Term) proof.Term {
							return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), u("psx"), u("vcx"), u("tx"), w("rhs")), tFalse())
						}),
							tArr(tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(u func(string) proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, u("vcx"), u("tx"), w("rhs"), u("pso")), tEq(listTy(accTy()), u("pso"), emptyPS))
							}),
								tPi("vx", valTy(), func(vx proof.Term) proof.Term {
									return tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, w("rhs")), mkSome(valTy(), vx)),
										tEq(cfgTy(), w("cc2"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), lh, w("id"), vx), ds, pan, tApps(tC("CoreGo.vcTick"), vc, w("tt")), fs), w("gg"))))
								}))))
				}))
			motDef := e.def("P.mot_assign_local", motTy,
				tStepMotStmt(2, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
					return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
						1: func(la, _ []proof.Term) proof.Term {
							return tApps(alPost, tt, la[0], sa[1], ll, gg, cc2)
						},
					}, sa[0])
				}))
			mot := motDef
			isNoneOpt := func(o proof.Term) proof.Term {
				return tApps(tC("Option.rec", tL1), valTy(), tLam("_", optTy(valTy()), func(proof.Term) proof.Term { return tProp }), tTrue(), tLam("_", valTy(), func(proof.Term) proof.Term { return tFalse() }), o)
			}
			alNoneBnds := []tBnd{{"tid", natTy()}, {"id", natTy()}, {"rhs", exprTy()}, {"l", locTy()}, {"g", gTy()}, {"cfg", cfgTy()}}
			alPostNone := e.def("P.al_post_none",
				tPis(alNoneBnds, func(w func(string) proof.Term) proof.Term {
					ev := tApps(tC("CoreGo.evalExpr"), tApp(tC("CoreGo.LocalState.locals"), w("l")), tApp(tC("CoreGo.GlobalState.heap"), w("g")), w("rhs"))
					return tArr(tEq(optTy(valTy()), ev, mkNone(valTy())), tApps(alPost, w("tid"), w("id"), w("rhs"), w("l"), w("g"), w("cfg")))
				}),
				tLams(alNoneBnds, func(w func(string) proof.Term) proof.Term {
					lh := tApp(tC("CoreGo.LocalState.locals"), w("l"))
					ds := tApp(tC("CoreGo.LocalState.defers"), w("l"))
					pan := tApp(tC("CoreGo.LocalState.panic"), w("l"))
					vc := tApp(tC("CoreGo.LocalState.vc"), w("l"))
					fs := tApp(tC("CoreGo.LocalState.frames"), w("l"))
					gh := tApp(tC("CoreGo.GlobalState.heap"), w("g"))
					ps := tApp(tC("CoreGo.GlobalState.pending"), w("g"))
					ev := tApps(tC("CoreGo.evalExpr"), lh, gh, w("rhs"))
					return tLam("hN", tEq(optTy(valTy()), ev, mkNone(valTy())), func(hN proof.Term) proof.Term {
						return tLam("_", tEq(listTy(accTy()), ps, emptyPS), func(proof.Term) proof.Term {
							return tLam("_", tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(u func(string) proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), u("psx"), u("vcx"), u("tx"), w("rhs")), tFalse())
							}), func(proof.Term) proof.Term {
								return tLam("_", tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(u func(string) proof.Term) proof.Term {
									return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, u("vcx"), u("tx"), w("rhs"), u("pso")), tEq(listTy(accTy()), u("pso"), emptyPS))
								}), func(proof.Term) proof.Term {
									return tLam("vx", valTy(), func(vx proof.Term) proof.Term {
										return tLam("hev", tEq(optTy(valTy()), ev, mkSome(valTy(), vx)), func(hev proof.Term) proof.Term {
											l2 := mkLoc(tApps(tC("CoreGo.heapWrite"), lh, w("id"), vx), ds, pan, tApps(tC("CoreGo.vcTick"), vc, w("tid")), fs)
											neq := tEqTrans(optTy(valTy()), mkNone(valTy()), ev, mkSome(valTy(), vx), tEqSymm(optTy(valTy()), ev, mkNone(valTy()), hN), hev)
											return tFalseRec(tEq(cfgTy(), w("cfg"), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, w("g"))),
												tEqSubst(optTy(valTy()), mkNone(valTy()), mkSome(valTy(), vx), isNoneOpt, tTrueIntro(), neq))
										})
									})
								})
							})
						})
					})
				}))
			alPostRace := e.def("P.al_post_race",
				tPis(alNoneBnds, func(w func(string) proof.Term) proof.Term {
					return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), w("rhs")),
						tApps(alPost, w("tid"), w("id"), w("rhs"), w("l"), w("g"), w("cfg")))
				}),
				tLams(alNoneBnds, func(w func(string) proof.Term) proof.Term {
					lh := tApp(tC("CoreGo.LocalState.locals"), w("l"))
					ds := tApp(tC("CoreGo.LocalState.defers"), w("l"))
					pan := tApp(tC("CoreGo.LocalState.panic"), w("l"))
					vc := tApp(tC("CoreGo.LocalState.vc"), w("l"))
					fs := tApp(tC("CoreGo.LocalState.frames"), w("l"))
					gh := tApp(tC("CoreGo.GlobalState.heap"), w("g"))
					ps := tApp(tC("CoreGo.GlobalState.pending"), w("g"))
					return tLam("hR", tApps(tC("CoreGo.HasExprGlobalRace"), ps, vc, w("tid"), w("rhs")), func(hR proof.Term) proof.Term {
						return tLam("_", tEq(listTy(accTy()), ps, emptyPS), func(proof.Term) proof.Term {
							return tLam("hr", tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(u func(string) proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), u("psx"), u("vcx"), u("tx"), w("rhs")), tFalse())
							}), func(hr proof.Term) proof.Term {
								return tLam("_", tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(u func(string) proof.Term) proof.Term {
									return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, u("vcx"), u("tx"), w("rhs"), u("pso")), tEq(listTy(accTy()), u("pso"), emptyPS))
								}), func(proof.Term) proof.Term {
									return tLam("vx", valTy(), func(vx proof.Term) proof.Term {
										return tLam("_", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, w("rhs")), mkSome(valTy(), vx)), func(proof.Term) proof.Term {
											l2 := mkLoc(tApps(tC("CoreGo.heapWrite"), lh, w("id"), vx), ds, pan, tApps(tC("CoreGo.vcTick"), vc, w("tid")), fs)
											return tFalseRec(tEq(cfgTy(), w("cfg"), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, w("g"))), tApps(hr, ps, vc, w("tid"), hR))
										})
									})
								})
							})
						})
					})
				}))
			c5Bnds := []tBnd{{"tid", natTy()}, {"id", natTy()}, {"rhs", exprTy()}, {"v", valTy()},
				{"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()},
				{"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())},
				{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()},
				{"ps", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}
			c5Prems := func(w func(string) proof.Term) []proof.Term {
				return []proof.Term{
					tApps(tC("CoreGo.VCTickEq"), w("vc"), w("tid"), w("vc'")),
					tApps(tC("CoreGo.NoExprGlobalRace"), w("ps"), w("vc'"), w("tid"), w("rhs"), w("ps'")),
					tApps(tC("CoreGo.EvalEq"), w("lh"), w("gh"), w("rhs"), mkSome(valTy(), w("v"))),
					tApps(tC("CoreGo.HeapWriteEq"), w("lh"), w("id"), w("v"), w("lh'")),
				}
			}
			alCase5 := e.def("P.al_case5",
				tPis(c5Bnds, func(w func(string) proof.Term) proof.Term {
					l0 := mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs"))
					g0 := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs"))
					l1 := mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs"))
					g1 := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs"))
					return tArrs(append(c5Prems(w), tApps(alPost, w("tid"), w("id"), w("rhs"), l0, g0, mkRunCfg(tC("CoreGo.Stmt.skip"), l1, g1)))...)
				}),
				tLams(c5Bnds, func(w func(string) proof.Term) proof.Term {
					return tLamPrems(c5Prems(w), func(ps []proof.Term) proof.Term {
						return tLam("hps", tEq(listTy(accTy()), w("ps"), emptyPS), func(hps proof.Term) proof.Term {
							return tLam("_", tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(u func(string) proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), u("psx"), u("vcx"), u("tx"), w("rhs")), tFalse())
							}), func(proof.Term) proof.Term {
								return tLam("hn", tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(u func(string) proof.Term) proof.Term {
									return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, u("vcx"), u("tx"), w("rhs"), u("pso")), tEq(listTy(accTy()), u("pso"), emptyPS))
								}), func(hn proof.Term) proof.Term {
									return tLam("vx", valTy(), func(vx proof.Term) proof.Term {
										return tLam("hev", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), w("lh"), w("gh"), w("rhs")), mkSome(valTy(), vx)), func(hev proof.Term) proof.Term {
											hvt := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), w("vc"), w("tid")), w("vc'"), tVCTickToFn(w("vc"), w("tid"), w("vc'"), ps[0]))
											hnr := tEqSubst(listTy(accTy()), w("ps"), emptyPS, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.NoExprGlobalRace"), z, w("vc'"), w("tid"), w("rhs"), w("ps'")) }, ps[1], hps)
											hpse := tApps(hn, w("vc'"), w("tid"), w("ps'"), hnr)
											evV := evalToFn(w("lh"), w("gh"), w("rhs"), mkSome(valTy(), w("v")), ps[2])
											eqV := someInjVal(w("v"), vx, tEqTrans(optTy(valTy()), mkSome(valTy(), w("v")), tApps(tC("CoreGo.evalExpr"), w("lh"), w("gh"), w("rhs")), mkSome(valTy(), vx), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), w("lh"), w("gh"), w("rhs")), mkSome(valTy(), w("v")), evV), hev))
											hw := tEqTrans(heapTy(), w("lh'"), tApps(tC("CoreGo.heapWrite"), w("lh"), w("id"), w("v")), tApps(tC("CoreGo.heapWrite"), w("lh"), w("id"), vx),
												tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), w("lh"), w("id"), w("v")), w("lh'"), hwToFn(w("lh"), w("id"), w("v"), w("lh'"), ps[3])),
												tCong(valTy(), heapTy(), tLam("zz", valTy(), func(zz proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), w("lh"), w("id"), zz) }), w("v"), vx, eqV))
											g0 := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs"))
											g1 := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs"))
											eqG := tEqTrans(gTy(), g1, mkG(w("gh"), w("ms"), w("cs"), w("av"), emptyPS, w("na"), w("obs")), g0,
												tCong(listTy(accTy()), gTy(), tLam("pp", listTy(accTy()), func(pp proof.Term) proof.Term { return mkG(w("gh"), w("ms"), w("cs"), w("av"), pp, w("na"), w("obs")) }), w("ps'"), emptyPS, hpse),
												tCong(listTy(accTy()), gTy(), tLam("pp", listTy(accTy()), func(pp proof.Term) proof.Term { return mkG(w("gh"), w("ms"), w("cs"), w("av"), pp, w("na"), w("obs")) }), emptyPS, w("ps"), tEqSymm(listTy(accTy()), w("ps"), emptyPS, hps)))
											l1 := mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs"))
											lh2 := tApps(tC("CoreGo.heapWrite"), w("lh"), w("id"), vx)
											lMid := mkLoc(lh2, w("ds"), w("pan"), w("vc'"), w("fs"))
											l2 := mkLoc(lh2, w("ds"), w("pan"), tApps(tC("CoreGo.vcTick"), w("vc"), w("tid")), w("fs"))
											return tEqTrans(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), l1, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), lMid, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g0),
												tCong(heapTy(), cfgTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(hh, w("ds"), w("pan"), w("vc'"), w("fs")), g1) }), w("lh'"), lh2, hw),
												tEqTrans(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), lMid, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g0),
													tCong(vcTy(), cfgTy(), tLam("vv", vcTy(), func(vv2 proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, w("ds"), w("pan"), vv2, w("fs")), g1) }), w("vc'"), tApps(tC("CoreGo.vcTick"), w("vc"), w("tid")), hvt),
													tCong(gTy(), cfgTy(), tLam("gg", gTy(), func(gg proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), l2, gg) }), g1, g0, eqG)))
										})
									})
								})
							})
						})
					})
				}))
			c11Bnds := []tBnd{{"tid", natTy()}, {"dst", natTy()}, {"addr", natTy()}, {"srcTy", tyTy()}, {"tm", natTy()},
				{"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()},
				{"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())},
				{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()},
				{"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}
			c11Prems := func(w func(string) proof.Term) []proof.Term {
				acc := tApps(tC("CoreGo.Access.mk"), w("tid"), w("addr"), tC("CoreGo.AccessKind.read"), w("tm"))
				return []proof.Term{
					tApps(tC("CoreGo.VCGetEq"), w("vc'"), w("tid"), w("tm")),
					tApps(tC("CoreGo.HasRaceEq"), w("ps"), w("vc'"), acc, mkBool(false)),
				}
			}
			alCase11 := e.def("P.al_case11",
				tPis(c11Bnds, func(w func(string) proof.Term) proof.Term {
					glob := tApps(tC("CoreGo.Expr.global"), w("addr"), w("srcTy"))
					acc := tApps(tC("CoreGo.Access.mk"), w("tid"), w("addr"), tC("CoreGo.AccessKind.read"), w("tm"))
					l0 := mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs"))
					g0 := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs"))
					l1 := mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs"))
					g1 := mkG(w("gh"), w("ms"), w("cs"), w("av"), mkCons(accTy(), acc, w("ps")), w("na"), w("obs"))
					return tArrs(append(c11Prems(w), tApps(alPost, w("tid"), w("dst"), glob, l0, g0, mkRunCfg(tC("CoreGo.Stmt.skip"), l1, g1)))...)
				}),
				tLams(c11Bnds, func(w func(string) proof.Term) proof.Term {
					glob := tApps(tC("CoreGo.Expr.global"), w("addr"), w("srcTy"))
					acc := tApps(tC("CoreGo.Access.mk"), w("tid"), w("addr"), tC("CoreGo.AccessKind.read"), w("tm"))
					return tLamPrems(c11Prems(w), func(ps []proof.Term) proof.Term {
						return tLam("hps", tEq(listTy(accTy()), w("ps"), emptyPS), func(hps proof.Term) proof.Term {
							return tLam("_", tPis([]tBnd{{"ps1", listTy(accTy())}, {"vc1", vcTy()}, {"t1", natTy()}}, func(u func(string) proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), u("ps1"), u("vc1"), u("t1"), glob), tFalse())
							}), func(proof.Term) proof.Term {
								return tLam("hn", tPis([]tBnd{{"vc1", vcTy()}, {"t1", natTy()}, {"pso", listTy(accTy())}}, func(u func(string) proof.Term) proof.Term {
									return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, u("vc1"), u("t1"), glob, u("pso")), tEq(listTy(accTy()), u("pso"), emptyPS))
								}), func(hn proof.Term) proof.Term {
									return tLam("vx", valTy(), func(vx proof.Term) proof.Term {
										return tLam("_", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), w("lh"), w("gh"), glob), mkSome(valTy(), vx)), func(proof.Term) proof.Term {
											l1 := mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs"))
											g1 := mkG(w("gh"), w("ms"), w("cs"), w("av"), mkCons(accTy(), acc, w("ps")), w("na"), w("obs"))
											l2 := mkLoc(tApps(tC("CoreGo.heapWrite"), w("lh"), w("dst"), vx), w("ds"), w("pan"), tApps(tC("CoreGo.vcTick"), w("vc"), w("tid")), w("fs"))
											g0 := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs"))
											goal := tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), l1, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g0))
											hrE := tEqSubst(listTy(accTy()), w("ps"), emptyPS, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.HasRaceEq"), z, w("vc'"), acc, mkBool(false)) }, ps[1], hps)
											hnr := tApps(tC("CoreGo.NoExprGlobalRace.global"), emptyPS, w("vc'"), w("tid"), w("addr"), w("srcTy"), w("tm"), ps[0], hrE)
											hEq := tApps(hn, w("vc'"), w("tid"), mkCons(accTy(), acc, emptyPS), hnr)
											isNil := func(xs proof.Term) proof.Term {
												return tApps(tC("List.rec", tL1), accTy(), tLam("_", listTy(accTy()), func(proof.Term) proof.Term { return tProp }), tTrue(),
													tLam("_", accTy(), func(proof.Term) proof.Term {
														return tLam("_", listTy(accTy()), func(proof.Term) proof.Term {
															return tLam("_", tProp, func(proof.Term) proof.Term { return tFalse() })
														})
													}), xs)
											}
											return tFalseRec(goal, tEqSubst(listTy(accTy()), emptyPS, mkCons(accTy(), acc, emptyPS), isNil, tTrueIntro(), tEqSymm(listTy(accTy()), mkCons(accTy(), acc, emptyPS), emptyPS, hEq)))
										})
									})
								})
							})
						})
					})
				}))
			hs := map[int]tStepMinorHandler{
				5: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tApps(alCase5, vv("tid"), vv("id"), vv("rhs"), vv("v"), vv("lh"), vv("lh'"), vv("ds"), vv("pan"), vv("vc"), vv("vc'"), vv("fs"), vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("ps'"), vv("na"), vv("obs"), ps[0], ps[1], ps[2], ps[3])
				},
				6: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tApps(alPostRace, vv("tid"), vv("id"), vv("rhs"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), ps[0])
				},
				10: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					glob := tApps(tC("CoreGo.Expr.global"), vv("addr"), vv("srcTy"))
					hrc := tApps(tC("CoreGo.HasExprGlobalRace.global"), tApp(tC("CoreGo.GlobalState.pending"), vv("g")), tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid"), vv("addr"), vv("srcTy"), vv("tm"), ps[0], ps[1])
					return tApps(alPostRace, vv("tid"), vv("dst"), glob, vv("l"), vv("g"), tC("CoreGo.Config.ub"), hrc)
				},
				11: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tApps(alCase11, vv("tid"), vv("dst"), vv("addr"), vv("srcTy"), vv("tm"), vv("lh"), vv("lh'"), vv("ds"), vv("pan"), vv("vc"), vv("vc'"), vv("fs"), vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"), ps[1], ps[2])
				},
			}
			mkNoneRun := func(rhsFn func(func(string) proof.Term) proof.Term, vcFn func(func(string) proof.Term) proof.Term, g1Fn func(func(string) proof.Term) proof.Term) tStepMinorHandler {
				return func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					l0 := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
					g0 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
					l1 := mkLoc(vv("lh'"), vv("ds"), vv("pan"), vcFn(vv), vv("fs"))
					return tApps(alPostNone, vv("tid"), vv("dst"), rhsFn(vv), l0, g0, mkRunCfg(tC("CoreGo.Stmt.skip"), l1, g1Fn(vv)), tRefl(optTy(valTy()), mkNone(valTy())))
				}
			}
			mkNoneUB := func(rhsFn func(func(string) proof.Term) proof.Term) tStepMinorHandler {
				return func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tApps(alPostNone, vv("tid"), vv("dst"), rhsFn(vv), vv("l"), vv("g"), tC("CoreGo.Config.ub"), tRefl(optTy(valTy()), mkNone(valTy())))
				}
			}
			vcP := func(vv func(string) proof.Term) proof.Term { return vv("vc'") }
			gSame := func(vv func(string) proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")) }
			hs[96] = mkNoneRun(func(vv func(string) proof.Term) proof.Term { return tApps(tC("CoreGo.Expr.makeChan"), vv("elemTy"), vv("cap")) }, vcP,
				func(vv func(string) proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), tApp(tC("Nat.succ"), vv("na")), vv("obs")) })
			hs[34] = mkNoneRun(func(vv func(string) proof.Term) proof.Term { return tApp(tC("CoreGo.Expr.recv"), vv("chE")) }, vcP,
				func(vv func(string) proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs")) })
			hs[35] = mkNoneRun(func(vv func(string) proof.Term) proof.Term { return tApp(tC("CoreGo.Expr.recv"), vv("chE")) }, vcP, gSame)
			hs[52] = func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
				l0 := mkLoc(vv("lh"), vv("ds"), tApp(tC("CoreGo.PanicState.panicking"), vv("pv")), vv("vc"), vv("fs"))
				l1 := mkLoc(vv("lh'"), vv("ds"), pNone, vv("vc"), vv("fs"))
				return tApps(alPostNone, vv("tid"), vv("dst"), tC("CoreGo.Expr.recover"), l0, vv("g"), mkRunCfg(tC("CoreGo.Stmt.skip"), l1, vv("g")), tRefl(optTy(valTy()), mkNone(valTy())))
			}
			selE := func(vv func(string) proof.Term) proof.Term { return tApps(tC("CoreGo.Expr.selector"), vv("base"), vv("field")) }
			idxE := func(vv func(string) proof.Term) proof.Term { return tApps(tC("CoreGo.Expr.index"), vv("base"), vv("idxE")) }
			hs[73] = mkNoneRun(selE, vcP, func(vv func(string) proof.Term) proof.Term {
				return mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), mkCons(accTy(), tApps(tC("CoreGo.Access.mk"), vv("tid"), vv("addr"), tC("CoreGo.AccessKind.read"), vv("tm")), vv("psB")), vv("na"), vv("obs"))
			})
			hs[74] = mkNoneUB(selE)
			hs[75] = mkNoneUB(selE)
			hs[80] = mkNoneRun(idxE, vcP, func(vv func(string) proof.Term) proof.Term {
				return mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), mkCons(accTy(), tApps(tC("CoreGo.Access.mk"), vv("tid"), vv("addr"), tC("CoreGo.AccessKind.read"), vv("tm")), vv("psI")), vv("na"), vv("obs"))
			})
			hs[81] = mkNoneUB(idxE)
			hs[82] = mkNoneUB(idxE)
			hs[83] = mkNoneUB(idxE)
			return tApps(tStepRecRaw(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("id"), v("ty")), v("rhs")), mkLocFree(v("lh"), v("vc"), v("fs")), mkGCh(v("cs"), v("na"))), v("c2"), h[3]),
				tRefl(listTy(accTy()), emptyPS), h[0], h[1], v("val"), h[2])
		})
	e.defInv("P.inv_makeChan",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"id", natTy()}, {"ty", tyTy()}, {"elemTy", tyTy()}, {"cap", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"cs", chMapTy()}, {"na", natTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("id"), v("ty")), tApps(tC("CoreGo.Expr.makeChan"), v("elemTy"), v("cap"))), mkLocFree(v("lh"), v("vc"), v("fs")), mkGCh(v("cs"), v("na"))), v("c2"))}
		},
		func(v func(string) proof.Term) proof.Term {
			newCh := tApps(tC("CoreGo.ChanState.mk"), v("cap"), mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
			return tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
				mkLocFree(tApps(tC("CoreGo.heapWrite"), v("lh"), v("id"), tApp(tC("CoreGo.Val.chan"), v("na"))), tApps(tC("CoreGo.vcTick"), v("vc"), v("tid")), v("fs")),
				mkGCh(tApps(tC("CoreGo.chanWrite"), v("cs"), v("na"), newCh), tApp(tC("Nat.succ"), v("na")))))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			motTy := tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"c1", cfgTy()}, {"c2", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArr(mkStep(w("p"), w("tid"), w("c1"), w("c2")), tProp)
			})
			mcPost := e.def("P.mc_post", tArrs(natTy(), natTy(), natTy(), locTy(), gTy(), cfgTy(), tProp),
				tLams([]tBnd{{"tt", natTy()}, {"id", natTy()}, {"cap", natTy()}, {"ll", locTy()}, {"gg", gTy()}, {"cc2", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
					lh := tApp(tC("CoreGo.LocalState.locals"), w("ll"))
					ds := tApp(tC("CoreGo.LocalState.defers"), w("ll"))
					pan := tApp(tC("CoreGo.LocalState.panic"), w("ll"))
					vc := tApp(tC("CoreGo.LocalState.vc"), w("ll"))
					fs := tApp(tC("CoreGo.LocalState.frames"), w("ll"))
					gh := tApp(tC("CoreGo.GlobalState.heap"), w("gg"))
					ms := tApp(tC("CoreGo.GlobalState.mutexes"), w("gg"))
					cs := tApp(tC("CoreGo.GlobalState.chans"), w("gg"))
					av := tApp(tC("CoreGo.GlobalState.atomicVC"), w("gg"))
					ps := tApp(tC("CoreGo.GlobalState.pending"), w("gg"))
					na := tApp(tC("CoreGo.GlobalState.nextAddr"), w("gg"))
					obs := tApp(tC("CoreGo.GlobalState.obs"), w("gg"))
					newCh := tApps(tC("CoreGo.ChanState.mk"), w("cap"), mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
					return tEq(cfgTy(), w("cc2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
						mkLoc(tApps(tC("CoreGo.heapWrite"), lh, w("id"), tApp(tC("CoreGo.Val.chan"), na)), ds, pan, tApps(tC("CoreGo.vcTick"), vc, w("tt")), fs),
						mkG(gh, ms, tApps(tC("CoreGo.chanWrite"), cs, na, newCh), av, ps, tApp(tC("Nat.succ"), na), obs)))
				}))
			motDef := e.def("P.mot_makeChan", motTy,
				tStepMotStmt(2, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
					return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
						1: func(la, _ []proof.Term) proof.Term {
							return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
								11: func(ra, _ []proof.Term) proof.Term {
									return tApps(mcPost, tt, la[0], ra[1], ll, gg, cc2)
								},
							}, sa[1])
						},
					}, sa[0])
				}))
			mot := motDef
			isNone := func(o proof.Term) proof.Term {
				return tApps(tC("Option.rec", tL1), valTy(), tLam("_", optTy(valTy()), func(proof.Term) proof.Term { return tProp }), tTrue(), tLam("_", valTy(), func(proof.Term) proof.Term { return tFalse() }), o)
			}
			c5Bnds := []tBnd{{"tid", natTy()}, {"id", natTy()}, {"rhs", exprTy()}, {"v", valTy()},
				{"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()},
				{"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())},
				{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()},
				{"ps", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}
			mc5 := e.def("P.mc_case5",
				tPis(c5Bnds, func(w func(string) proof.Term) proof.Term {
					l0 := mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs"))
					g0 := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs"))
					l1 := mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs"))
					g1 := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs"))
					return tArr(mkEvalW(w("lh"), w("gh"), w("rhs"), mkSome(valTy(), w("v"))),
						tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
							11: func(ra, _ []proof.Term) proof.Term { return tApps(mcPost, w("tid"), w("id"), ra[1], l0, g0, mkRunCfg(tC("CoreGo.Stmt.skip"), l1, g1)) },
						}, w("rhs")))
				}),
				tLams(c5Bnds, func(w func(string) proof.Term) proof.Term {
					l0 := mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs"))
					g0 := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs"))
					l1 := mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs"))
					g1 := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs"))
					return tLam("hEv", mkEvalW(w("lh"), w("gh"), w("rhs"), mkSome(valTy(), w("v"))), func(hEv proof.Term) proof.Term {
						return tApp(tExprCases(w("rhs"), func(rx proof.Term) proof.Term {
							return tArr(mkEvalW(w("lh"), w("gh"), rx, mkSome(valTy(), w("v"))),
								tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
									11: func(ra, _ []proof.Term) proof.Term { return tApps(mcPost, w("tid"), w("id"), ra[1], l0, g0, mkRunCfg(tC("CoreGo.Stmt.skip"), l1, g1)) },
								}, rx))
						}, func(idx int, rx proof.Term, ra []proof.Term) proof.Term {
							return tLam("hev", mkEvalW(w("lh"), w("gh"), rx, mkSome(valTy(), w("v"))), func(hev proof.Term) proof.Term {
								if idx != 11 {
									return tTrueIntro()
								}
								newCh := tApps(tC("CoreGo.ChanState.mk"), ra[1], mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
								goal := tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), l1, g1),
									mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), w("lh"), w("id"), tApp(tC("CoreGo.Val.chan"), w("na"))), w("ds"), w("pan"), tApps(tC("CoreGo.vcTick"), w("vc"), w("tid")), w("fs")), mkG(w("gh"), w("ms"), tApps(tC("CoreGo.chanWrite"), w("cs"), w("na"), newCh), w("av"), w("ps"), tApp(tC("Nat.succ"), w("na")), w("obs"))))
								return tFalseRec(goal, tEqSubst(optTy(valTy()), mkNone(valTy()), mkSome(valTy(), w("v")), isNone, tTrueIntro(), evalToFn(w("lh"), w("gh"), rx, mkSome(valTy(), w("v")), hev)))
							})
						}), hEv)
					})
				}))
			c6Bnds := []tBnd{{"tid", natTy()}, {"id", natTy()}, {"rhs", exprTy()}, {"l", locTy()}, {"g", gTy()}}
			mc6 := e.def("P.mc_case6",
				tPis(c6Bnds, func(w func(string) proof.Term) proof.Term {
					return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), w("rhs")),
						tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
							11: func(ra, _ []proof.Term) proof.Term { return tApps(mcPost, w("tid"), w("id"), ra[1], w("l"), w("g"), tC("CoreGo.Config.ub")) },
						}, w("rhs")))
				}),
				tLams(c6Bnds, func(w func(string) proof.Term) proof.Term {
					return tLam("hR", tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), w("rhs")), func(hR proof.Term) proof.Term {
						return tApp(tExprCases(w("rhs"), func(rx proof.Term) proof.Term {
							return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), rx),
								tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
									11: func(ra, _ []proof.Term) proof.Term { return tApps(mcPost, w("tid"), w("id"), ra[1], w("l"), w("g"), tC("CoreGo.Config.ub")) },
								}, rx))
						}, func(idx int, rx proof.Term, ra []proof.Term) proof.Term {
							return tLam("hr", tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), w("g")), tApp(tC("CoreGo.LocalState.vc"), w("l")), w("tid"), rx), func(hr proof.Term) proof.Term {
								if idx != 11 {
									return tTrueIntro()
								}
								lh := tApp(tC("CoreGo.LocalState.locals"), w("l"))
								ds := tApp(tC("CoreGo.LocalState.defers"), w("l"))
								pan := tApp(tC("CoreGo.LocalState.panic"), w("l"))
								vc := tApp(tC("CoreGo.LocalState.vc"), w("l"))
								fs := tApp(tC("CoreGo.LocalState.frames"), w("l"))
								gh := tApp(tC("CoreGo.GlobalState.heap"), w("g"))
								ms := tApp(tC("CoreGo.GlobalState.mutexes"), w("g"))
								cs := tApp(tC("CoreGo.GlobalState.chans"), w("g"))
								av := tApp(tC("CoreGo.GlobalState.atomicVC"), w("g"))
								ps2 := tApp(tC("CoreGo.GlobalState.pending"), w("g"))
								na := tApp(tC("CoreGo.GlobalState.nextAddr"), w("g"))
								obs := tApp(tC("CoreGo.GlobalState.obs"), w("g"))
								newCh := tApps(tC("CoreGo.ChanState.mk"), ra[1], mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
								goal := tEq(cfgTy(), tC("CoreGo.Config.ub"),
									mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), lh, w("id"), tApp(tC("CoreGo.Val.chan"), na)), ds, pan, tApps(tC("CoreGo.vcTick"), vc, w("tid")), fs), mkG(gh, ms, tApps(tC("CoreGo.chanWrite"), cs, na, newCh), av, ps2, tApp(tC("Nat.succ"), na), obs)))
								return tFalseRec(goal, notHasExprRaceAny(ps2, vc, w("tid"), rx, hr))
							})
						}), hR)
					})
				}))
			c96Bnds := []tBnd{{"tid", natTy()}, {"dst", natTy()}, {"cap", natTy()},
				{"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()},
				{"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())},
				{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"cs'", chMapTy()}, {"av", vcMapTy()},
				{"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}
			c96Prems := func(w func(string) proof.Term) []proof.Term {
				newCh := tApps(tC("CoreGo.ChanState.mk"), w("cap"), mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
				return []proof.Term{
					tApps(tC("CoreGo.VCTickEq"), w("vc"), w("tid"), w("vc'")),
					tApps(tC("CoreGo.ChanWriteEq"), w("cs"), w("na"), newCh, w("cs'")),
					tApps(tC("CoreGo.HeapWriteEq"), w("lh"), w("dst"), tApp(tC("CoreGo.Val.chan"), w("na")), w("lh'")),
				}
			}
			mc96 := e.def("P.mc_case96",
				tPis(c96Bnds, func(w func(string) proof.Term) proof.Term {
					l0 := mkLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs"))
					g0 := mkG(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs"))
					l1 := mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs"))
					g1 := mkG(w("gh"), w("ms"), w("cs'"), w("av"), w("ps"), tApp(tC("Nat.succ"), w("na")), w("obs"))
					return tArrs(append(c96Prems(w), tApps(mcPost, w("tid"), w("dst"), w("cap"), l0, g0, mkRunCfg(tC("CoreGo.Stmt.skip"), l1, g1)))...)
				}),
				tLams(c96Bnds, func(w func(string) proof.Term) proof.Term {
					return tLamPrems(c96Prems(w), func(ps []proof.Term) proof.Term {
						newCh := tApps(tC("CoreGo.ChanState.mk"), w("cap"), mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
						hvt := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), w("vc"), w("tid")), w("vc'"), tVCTickToFn(w("vc"), w("tid"), w("vc'"), ps[0]))
						hcw := tEqSymm(chMapTy(), tApps(tC("CoreGo.chanWrite"), w("cs"), w("na"), newCh), w("cs'"), tApps(chWriteToFn, w("cs"), w("na"), newCh, w("cs'"), ps[1]))
						hhw := tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), w("lh"), w("dst"), tApp(tC("CoreGo.Val.chan"), w("na"))), w("lh'"), hwToFn(w("lh"), w("dst"), tApp(tC("CoreGo.Val.chan"), w("na")), w("lh'"), ps[2]))
						lh2 := tApps(tC("CoreGo.heapWrite"), w("lh"), w("dst"), tApp(tC("CoreGo.Val.chan"), w("na")))
						vc2 := tApps(tC("CoreGo.vcTick"), w("vc"), w("tid"))
						cs2 := tApps(tC("CoreGo.chanWrite"), w("cs"), w("na"), newCh)
						l1 := mkLoc(w("lh'"), w("ds"), w("pan"), w("vc'"), w("fs"))
						lM := mkLoc(lh2, w("ds"), w("pan"), w("vc'"), w("fs"))
						l2 := mkLoc(lh2, w("ds"), w("pan"), vc2, w("fs"))
						g1 := mkG(w("gh"), w("ms"), w("cs'"), w("av"), w("ps"), tApp(tC("Nat.succ"), w("na")), w("obs"))
						g2 := mkG(w("gh"), w("ms"), cs2, w("av"), w("ps"), tApp(tC("Nat.succ"), w("na")), w("obs"))
						return tEqTrans(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), l1, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), lM, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g2),
							tCong(heapTy(), cfgTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(hh, w("ds"), w("pan"), w("vc'"), w("fs")), g1) }), w("lh'"), lh2, hhw),
							tEqTrans(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), lM, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g2),
								tCong(vcTy(), cfgTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, w("ds"), w("pan"), vx, w("fs")), g1) }), w("vc'"), vc2, hvt),
								tCong(chMapTy(), cfgTy(), tLam("cx", chMapTy(), func(cx proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), l2, mkG(w("gh"), w("ms"), cx, w("av"), w("ps"), tApp(tC("Nat.succ"), w("na")), w("obs"))) }), w("cs'"), cs2, hcw)))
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
					return tApps(mc96, vv("tid"), vv("dst"), vv("cap"), vv("lh"), vv("lh'"), vv("ds"), vv("pan"), vv("vc"), vv("vc'"), vv("fs"), vv("gh"), vv("ms"), vv("cs"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs"), ps[0], ps[1], ps[2])
				},
			}
			return tStepRecRaw(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("id"), v("ty")), tApps(tC("CoreGo.Expr.makeChan"), v("elemTy"), v("cap"))), mkLocFree(v("lh"), v("vc"), v("fs")), mkGCh(v("cs"), v("na"))), v("c2"), h[0])
		})
	e.defInv("P.inv_call",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"fid", natTy()}, {"argEs", listTy(exprTy())}, {"argVs", listTy(valTy())}, {"fn", funcTy()}, {"calleeH", heapTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"cs", chMapTy()}, {"na", natTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
					return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), w("psx"), w("vcx"), w("tx"), v("argEs")), tFalse())
				}),
				tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
					return tArr(tApps(tC("CoreGo.NoExprListGlobalRace"), emptyPS, w("vcx"), w("tx"), v("argEs"), w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
				}),
				tEq(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), v("p"), v("fid")), mkSome(funcTy(), v("fn"))),
				tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), v("lh"), emptyH, v("argEs")), mkSome(listTy(valTy()), v("argVs"))),
				tEq(heapTy(), tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), v("fn")), v("argVs")), v("calleeH")),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.call"), v("dsts"), v("fid"), v("argEs")), mkLocFree(v("lh"), v("vc"), v("fs")), mkGCh(v("cs"), v("na"))), v("c2")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			fr := tApps(tC("CoreGo.CallFrame.mk"), v("dsts"), v("lh"), emptyDS, pNone)
			return tEq(cfgTy(), v("c2"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), tApp(tC("CoreGo.Func.body"), v("fn"))),
				mkLocFree(v("calleeH"), tApps(tC("CoreGo.vcTick"), v("vc"), v("tid")), mkCons(frTy(), fr, v("fs"))), mkGCh(v("cs"), v("na"))))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(26, func(pp, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tLocUnpack(ll, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
					return tGUnpack(gg, func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
						return tEq(listTy(accTy()), ps, emptyPS) // refined below
					})
				})
			})
			_ = mot
			mot2 := tStepMotStmt(26, func(pp, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tLocUnpack(ll, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
					return tGUnpack(gg, func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
						return tArr(tEq(listTy(accTy()), ps, emptyPS),
							tArr(tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), w("psx"), w("vcx"), w("tx"), sa[2]), tFalse())
							}),
								tArr(tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
									return tArr(tApps(tC("CoreGo.NoExprListGlobalRace"), emptyPS, w("vcx"), w("tx"), sa[2], w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
								}),
									tPis([]tBnd{{"fnx", funcTy()}, {"vsx", listTy(valTy())}, {"chx", heapTy()}}, func(w func(string) proof.Term) proof.Term {
										fr := tApps(tC("CoreGo.CallFrame.mk"), sa[0], lh, ds, pan)
										return tArr(tEq(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), pp, sa[1]), mkSome(funcTy(), w("fnx"))),
											tArr(tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), lh, gh, sa[2]), mkSome(listTy(valTy()), w("vsx"))),
												tArr(tEq(heapTy(), tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), w("fnx")), w("vsx")), w("chx")),
													tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), sa[0], tApp(tC("CoreGo.Func.body"), w("fnx"))),
														mkLoc(w("chx"), emptyDS, pNone, tApps(tC("CoreGo.vcTick"), vc, tt), mkCons(frTy(), fr, fs)), gg)))))
									}))))
					})
				})
			})
			hs := map[int]tStepMinorHandler{
				63: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("hps", tEq(listTy(accTy()), vv("ps"), emptyPS), func(hps proof.Term) proof.Term {
						return tLam("_", tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
							return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), w("psx"), w("vcx"), w("tx"), vv("argEs")), tFalse())
						}), func(proof.Term) proof.Term {
							return tLam("hn", tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.NoExprListGlobalRace"), emptyPS, w("vcx"), w("tx"), vv("argEs"), w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
							}), func(hn proof.Term) proof.Term {
								return tLams([]tBnd{{"fnx", funcTy()}, {"vsx", listTy(valTy())}, {"chx", heapTy()}}, func(w func(string) proof.Term) proof.Term {
									return tLamPrems([]proof.Term{
										tEq(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), vv("p"), vv("funcId")), mkSome(funcTy(), w("fnx"))),
										tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), vv("lh"), vv("gh"), vv("argEs")), mkSome(listTy(valTy()), w("vsx"))),
										tEq(heapTy(), tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), w("fnx")), w("vsx")), w("chx")),
									}, func(hp []proof.Term) proof.Term {
										hvt := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[0]))
										hnr := tEqSubst(listTy(accTy()), vv("ps"), emptyPS, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.NoExprListGlobalRace"), z, vv("vc'"), vv("tid"), vv("argEs"), vv("ps'")) }, ps[1], hps)
										hpse := tApps(hn, vv("vc'"), vv("tid"), vv("ps'"), hnr)

										fl2 := tApps(tC("T.funcLookupEq_sound"), vv("p"), vv("funcId"), mkSome(funcTy(), vv("fn")), ps[2])
										eqFn := someInjFunc(vv("fn"), w("fnx"), tEqTrans(optTy(funcTy()), mkSome(funcTy(), vv("fn")), tApps(tC("CoreGo.lookupFunc"), vv("p"), vv("funcId")), mkSome(funcTy(), w("fnx")), tEqSymm(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), vv("p"), vv("funcId")), mkSome(funcTy(), vv("fn")), fl2), hp[0]))
										evL := evalListToFn(vv("lh"), vv("gh"), vv("argEs"), mkSome(listTy(valTy()), vv("argVs")), ps[3])
										eqVs := someInjVals(vv("argVs"), w("vsx"), tEqTrans(optTy(listTy(valTy())), mkSome(listTy(valTy()), vv("argVs")), tApps(tC("CoreGo.evalExprList"), vv("lh"), vv("gh"), vv("argEs")), mkSome(listTy(valTy()), w("vsx")), tEqSymm(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), vv("lh"), vv("gh"), vv("argEs")), mkSome(listTy(valTy()), vv("argVs")), evL), hp[1]))
										bp := tEqSymm(heapTy(), tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), vv("fn")), vv("argVs")), vv("calleeH"), bpToFn(emptyH, tApp(tC("CoreGo.Func.params"), vv("fn")), vv("argVs"), vv("calleeH"), ps[4]))
										bp2 := tCong(funcTy(), heapTy(), tLam("ff", funcTy(), func(ff proof.Term) proof.Term { return tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), ff), vv("argVs")) }), vv("fn"), w("fnx"), eqFn)
										bp3 := tCong(listTy(valTy()), heapTy(), tLam("vv2", listTy(valTy()), func(vv2 proof.Term) proof.Term { return tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), w("fnx")), vv2) }), vv("argVs"), w("vsx"), eqVs)
										eqCH := tEqTrans(heapTy(), vv("calleeH"), tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), vv("fn")), vv("argVs")), w("chx"), bp,
											tEqTrans(heapTy(), tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), vv("fn")), vv("argVs")), tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), w("fnx")), w("vsx")), w("chx"),
												tEqTrans(heapTy(), tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), vv("fn")), vv("argVs")), tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), w("fnx")), vv("argVs")), tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), w("fnx")), w("vsx")), bp2, bp3), hp[2]))
										fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("lh"), vv("ds"), vv("pan"))
										g0 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
										g1 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))
										eqG := tEqTrans(gTy(), g1, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), emptyPS, vv("na"), vv("obs")), g0,
											tCong(listTy(accTy()), gTy(), tLam("pp", listTy(accTy()), func(pp proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), pp, vv("na"), vv("obs")) }), vv("ps'"), emptyPS, hpse),
											tCong(listTy(accTy()), gTy(), tLam("pp", listTy(accTy()), func(pp proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), pp, vv("na"), vv("obs")) }), emptyPS, vv("ps"), tEqSymm(listTy(accTy()), vv("ps"), emptyPS, hps)))
										vc2 := tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid"))
										sA := tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), vv("fn")))
										sB := tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), w("fnx")))
										lA := mkLoc(vv("calleeH"), emptyDS, pNone, vv("vc'"), mkCons(frTy(), fr, vv("fs")))
										lM := mkLoc(w("chx"), emptyDS, pNone, vv("vc'"), mkCons(frTy(), fr, vv("fs")))
										lB := mkLoc(w("chx"), emptyDS, pNone, vc2, mkCons(frTy(), fr, vv("fs")))
										return tEqTrans(cfgTy(), mkRunCfg(sA, lA, g1), mkRunCfg(sB, lA, g1), mkRunCfg(sB, lB, g0),
											tCong(funcTy(), cfgTy(), tLam("ff", funcTy(), func(ff proof.Term) proof.Term { return mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), ff)), lA, g1) }), vv("fn"), w("fnx"), eqFn),
											tEqTrans(cfgTy(), mkRunCfg(sB, lA, g1), mkRunCfg(sB, lM, g1), mkRunCfg(sB, lB, g0),
												tCong(heapTy(), cfgTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term { return mkRunCfg(sB, mkLoc(hh, emptyDS, pNone, vv("vc'"), mkCons(frTy(), fr, vv("fs"))), g1) }), vv("calleeH"), w("chx"), eqCH),
												tEqTrans(cfgTy(), mkRunCfg(sB, lM, g1), mkRunCfg(sB, lB, g1), mkRunCfg(sB, lB, g0),
													tCong(vcTy(), cfgTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return mkRunCfg(sB, mkLoc(w("chx"), emptyDS, pNone, vx, mkCons(frTy(), fr, vv("fs"))), g1) }), vv("vc'"), vc2, hvt),
													tCong(gTy(), cfgTy(), tLam("gg", gTy(), func(gg proof.Term) proof.Term { return mkRunCfg(sB, lB, gg) }), g1, g0, eqG))))
									})
								})
							})
						})
					})
				},
				64: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					p, tid, dsts, funcId, argEs := vv("p"), vv("tid"), vv("dsts"), vv("funcId"), vv("argEs")
					innerBody := func(lh, ds, pan, vc, fs, gh, psx, gx proof.Term) proof.Term {
						return tArrs(
							tEq(listTy(accTy()), psx, emptyPS),
							tPis([]tBnd{{"ps1", listTy(accTy())}, {"vc1", vcTy()}, {"t1", natTy()}}, func(w func(string) proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), w("ps1"), w("vc1"), w("t1"), argEs), tFalse())
							}),
							tPis([]tBnd{{"vc1", vcTy()}, {"t1", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.NoExprListGlobalRace"), emptyPS, w("vc1"), w("t1"), argEs, w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
							}),
							tPis([]tBnd{{"fnx", funcTy()}, {"vsx", listTy(valTy())}, {"chx", heapTy()}}, func(w func(string) proof.Term) proof.Term {
								fr := tApps(tC("CoreGo.CallFrame.mk"), dsts, lh, ds, pan)
								return tArrs(
									tEq(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), p, funcId), mkSome(funcTy(), w("fnx"))),
									tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), lh, gh, argEs), mkSome(listTy(valTy()), w("vsx"))),
									tEq(heapTy(), tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), w("fnx")), w("vsx")), w("chx")),
									tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), dsts, tApp(tC("CoreGo.Func.body"), w("fnx"))), mkLoc(w("chx"), emptyDS, pNone, tApps(tC("CoreGo.vcTick"), vc, tid), mkCons(frTy(), fr, fs)), gx)))
							}))
					}
					return tApps(tC("CoreGo.LocalState.rec", tL0),
						tLam("lx", locTy(), func(lx proof.Term) proof.Term {
							return tPi("gx", gTy(), func(gx proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), gx), tApp(tC("CoreGo.LocalState.vc"), lx), tid, argEs),
									tLocUnpack(lx, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
										return tGUnpack(gx, func(gh, ms, cs, av, psx, na, obs proof.Term) proof.Term {
											return innerBody(lh, ds, pan, vc, fs, gh, psx, gx)
										})
									}))
							})
						}),
						tLams([]tBnd{{"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}}, func(lu func(string) proof.Term) proof.Term {
							lh, ds, pan, vc, fs := lu("lh"), lu("ds"), lu("pan"), lu("vc"), lu("fs")
							return tLam("gx", gTy(), func(gx proof.Term) proof.Term {
								return tApps(tC("CoreGo.GlobalState.rec", tL0),
									tLam("gy", gTy(), func(gy proof.Term) proof.Term {
										return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), gy), vc, tid, argEs),
											tGUnpack(gy, func(gh, ms, cs, av, psx, na, obs proof.Term) proof.Term {
												return innerBody(lh, ds, pan, vc, fs, gh, psx, gy)
											}))
									}),
									tLams([]tBnd{{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"psx", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(gu func(string) proof.Term) proof.Term {
										gh, ms, cs, av, psx, na, obs := gu("gh"), gu("ms"), gu("cs"), gu("av"), gu("psx"), gu("na"), gu("obs")
										g0 := mkG(gh, ms, cs, av, psx, na, obs)
										return tLam("hrc", tApps(tC("CoreGo.HasExprListGlobalRace"), psx, vc, tid, argEs), func(hrc proof.Term) proof.Term {
											return tLam("_", tEq(listTy(accTy()), psx, emptyPS), func(proof.Term) proof.Term {
												return tLam("hr", tPis([]tBnd{{"ps1", listTy(accTy())}, {"vc1", vcTy()}, {"t1", natTy()}}, func(w func(string) proof.Term) proof.Term {
													return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), w("ps1"), w("vc1"), w("t1"), argEs), tFalse())
												}), func(hr proof.Term) proof.Term {
													return tLam("_", tPis([]tBnd{{"vc1", vcTy()}, {"t1", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
														return tArr(tApps(tC("CoreGo.NoExprListGlobalRace"), emptyPS, w("vc1"), w("t1"), argEs, w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
													}), func(proof.Term) proof.Term {
														return tLams([]tBnd{{"fnx", funcTy()}, {"vsx", listTy(valTy())}, {"chx", heapTy()}}, func(w func(string) proof.Term) proof.Term {
															fr := tApps(tC("CoreGo.CallFrame.mk"), dsts, lh, ds, pan)
															goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), dsts, tApp(tC("CoreGo.Func.body"), w("fnx"))), mkLoc(w("chx"), emptyDS, pNone, tApps(tC("CoreGo.vcTick"), vc, tid), mkCons(frTy(), fr, fs)), g0))
															return tLamPrems([]proof.Term{
																tEq(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), p, funcId), mkSome(funcTy(), w("fnx"))),
																tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), lh, gh, argEs), mkSome(listTy(valTy()), w("vsx"))),
																tEq(heapTy(), tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), w("fnx")), w("vsx")), w("chx")),
															}, func([]proof.Term) proof.Term {
																return tFalseRec(goal, tApps(hr, psx, vc, tid, hrc))
															})
														})
													})
												})
											})
										})
									}), gx)
							})
						}), vv("l"), vv("g"), ps[0])
				},
			}
			return tApps(tStepRec(mot2, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.call"), v("dsts"), v("fid"), v("argEs")), mkLocFree(v("lh"), v("vc"), v("fs")), mkGCh(v("cs"), v("na"))), v("c2"), h[5]),
				tRefl(listTy(accTy()), emptyPS), h[0], h[1], v("fn"), v("argVs"), v("calleeH"), h[2], h[3], h[4])
		})
	isConsExprs := e.def("P.isConsExprs", tArr(listTy(exprTy()), tProp),
		tLam("es", listTy(exprTy()), func(es proof.Term) proof.Term {
			return tApps(tC("List.rec", tL1), exprTy(), tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
				tFalse(), tLam("_", exprTy(), func(proof.Term) proof.Term {
					return tLam("_", listTy(exprTy()), func(proof.Term) proof.Term {
						return tLam("_", tProp, func(proof.Term) proof.Term { return tTrue() })
					})
				}), es)
		}))
	e.defInv("P.inv_callRun_ret",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"res", listTy(exprTy())}, {"vals", listTy(valTy())}, {"calleeH", heapTy()}, {"slh", heapTy()}, {"slh2", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"cs", chMapTy()}, {"na", natTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			fr := tApps(tC("CoreGo.CallFrame.mk"), v("dsts"), v("slh"), emptyDS, pNone)
			return []proof.Term{
				tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
					return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), w("psx"), w("vcx"), w("tx"), v("res")), tFalse())
				}),
				tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
					return tArr(tApps(tC("CoreGo.NoExprListGlobalRace"), emptyPS, w("vcx"), w("tx"), v("res"), w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
				}),
				tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), v("calleeH"), emptyH, v("res")), mkSome(listTy(valTy()), v("vals"))),
				tEq(heapTy(), tApps(tC("CoreGo.bindParams"), v("slh"), v("dsts"), v("vals")), v("slh2")),
				tApp(isConsExprs, v("res")),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), tApp(tC("CoreGo.Stmt.returnRun"), v("res"))),
					mkLocFree(v("calleeH"), v("vc"), mkCons(frTy(), fr, v("fs"))), mkGCh(v("cs"), v("na"))), v("c2")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			return tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(v("slh2"), tApps(tC("CoreGo.vcTick"), v("vc"), v("tid")), v("fs")), mkGCh(v("cs"), v("na"))))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(27, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
					9: func(ra []proof.Term) proof.Term {
						return tArr(tApp(isNilDefers, ll), tArr(tApp(isConsFrames, ll), tArr(tApp(isConsExprs, ra[0]), tLocUnpack(ll, func(ch, ds, pan, vc, fs proof.Term) proof.Term {
							return tApps(tC("List.rec", tL1), frTy(), tLam("_", listTy(frTy()), func(proof.Term) proof.Term { return tProp }),
								tTrue(),
								tLam("hd", frTy(), func(hd proof.Term) proof.Term {
									return tLam("tl", listTy(frTy()), func(tl proof.Term) proof.Term {
										return tLam("_", tProp, func(proof.Term) proof.Term {
											return tApps(tC("CoreGo.CallFrame.rec", tL1), tLam("_", frTy(), func(proof.Term) proof.Term { return tProp }),
												tLams([]tBnd{{"fd", listTy(natTy())}, {"fh", heapTy()}, {"fds", listTy(defTy())}, {"fpan", panTy()}}, func(fw func(string) proof.Term) proof.Term {
													return tGUnpack(gg, func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
														return tArr(tEq(listTy(accTy()), ps, emptyPS),
															tArr(tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
																return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), w("psx"), w("vcx"), w("tx"), ra[0]), tFalse())
															}),
																tArr(tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
																	return tArr(tApps(tC("CoreGo.NoExprListGlobalRace"), emptyPS, w("vcx"), w("tx"), ra[0], w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
																}),
																	tPis([]tBnd{{"vsx", listTy(valTy())}, {"shx", heapTy()}}, func(w func(string) proof.Term) proof.Term {
																		return tArr(tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), ch, gh, ra[0]), mkSome(listTy(valTy()), w("vsx"))),
																			tArr(tEq(heapTy(), tApps(tC("CoreGo.bindParams"), fw("fh"), fw("fd"), w("vsx")), w("shx")),
																				tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("shx"), fw("fds"), fw("fpan"), tApps(tC("CoreGo.vcTick"), vc, tt), tl), gg))))
																	}))))
													})
												}), hd)
										})
									})
								}), fs)
						}))))
					},
				}, sa[1])
			})
			hs := map[int]tStepMinorHandler{
				65: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tApp(tStmtCases(vv("b"), func(bx proof.Term) proof.Term {
						return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(bx, vv("l"), vv("g")), mkRunCfg(vv("b'"), vv("l'"), vv("g'"))),
							tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
								9: func(ra []proof.Term) proof.Term {
									return tLocUnpack(vv("l"), func(ch, ds, pan, vc, fs proof.Term) proof.Term {
										return tApps(tC("List.rec", tL1), frTy(), tLam("_", listTy(frTy()), func(proof.Term) proof.Term { return tProp }),
											tTrue(),
											tLam("hd", frTy(), func(hd proof.Term) proof.Term {
												return tLam("tl", listTy(frTy()), func(tl proof.Term) proof.Term {
													return tLam("_", tProp, func(proof.Term) proof.Term {
														return tApps(tC("CoreGo.CallFrame.rec", tL1), tLam("_", frTy(), func(proof.Term) proof.Term { return tProp }),
															tLams([]tBnd{{"fd", listTy(natTy())}, {"fh", heapTy()}, {"fds", listTy(defTy())}, {"fpan", panTy()}}, func(fw func(string) proof.Term) proof.Term {
																return tGUnpack(vv("g"), func(gh, ms, cs, av, ps2, na, obs proof.Term) proof.Term {
																	return tArr(tEq(listTy(accTy()), ps2, emptyPS),
																		tArr(tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
																			return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), w("psx"), w("vcx"), w("tx"), ra[0]), tFalse())
																		}),
																			tArr(tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
																				return tArr(tApps(tC("CoreGo.NoExprListGlobalRace"), emptyPS, w("vcx"), w("tx"), ra[0], w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
																			}),
																				tPis([]tBnd{{"vsx", listTy(valTy())}, {"shx", heapTy()}}, func(w func(string) proof.Term) proof.Term {
																					return tArr(tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), ch, gh, ra[0]), mkSome(listTy(valTy()), w("vsx"))),
																						tArr(tEq(heapTy(), tApps(tC("CoreGo.bindParams"), fw("fh"), fw("fd"), w("vsx")), w("shx")),
																							tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), vv("b'")), vv("l'"), vv("g'")), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("shx"), fw("fds"), fw("fpan"), tApps(tC("CoreGo.vcTick"), vc, vv("tid")), tl), vv("g")))))
																				}))))
																})
															}), hd)
													})
												})
											}), fs)
									})
								},
							}, bx))
					}, func(idx int, bx proof.Term, ra []proof.Term) proof.Term {
						return tLam("hst", mkStep(vv("p"), vv("tid"), mkRunCfg(bx, vv("l"), vv("g")), mkRunCfg(vv("b'"), vv("l'"), vv("g'"))), func(hst proof.Term) proof.Term {
							if idx != 9 {
								return tTrueIntro()
							}
							return tFalseRec(tTrue(), tApps(tC("P.inv_returnRun"), vv("p"), vv("tid"), ra[0], vv("l"), vv("g"), mkRunCfg(vv("b'"), vv("l'"), vv("g'")), hst))
						})
					}), ps[0])
				},
				66: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tApp(tStmtCases(vv("b"), func(bx proof.Term) proof.Term {
						return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(bx, vv("l"), vv("g")), tC("CoreGo.Config.ub")),
							tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
								9: func(ra []proof.Term) proof.Term {
									return tLocUnpack(vv("l"), func(ch, ds, pan, vc, fs proof.Term) proof.Term {
										return tApps(tC("List.rec", tL1), frTy(), tLam("_", listTy(frTy()), func(proof.Term) proof.Term { return tProp }),
											tTrue(),
											tLam("hd", frTy(), func(hd proof.Term) proof.Term {
												return tLam("tl", listTy(frTy()), func(tl proof.Term) proof.Term {
													return tLam("_", tProp, func(proof.Term) proof.Term {
														return tApps(tC("CoreGo.CallFrame.rec", tL1), tLam("_", frTy(), func(proof.Term) proof.Term { return tProp }),
															tLams([]tBnd{{"fd", listTy(natTy())}, {"fh", heapTy()}, {"fds", listTy(defTy())}, {"fpan", panTy()}}, func(fw func(string) proof.Term) proof.Term {
																return tGUnpack(vv("g"), func(gh, ms, cs, av, ps2, na, obs proof.Term) proof.Term {
																	return tArr(tEq(listTy(accTy()), ps2, emptyPS),
																		tArr(tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
																			return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), w("psx"), w("vcx"), w("tx"), ra[0]), tFalse())
																		}),
																			tArr(tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
																				return tArr(tApps(tC("CoreGo.NoExprListGlobalRace"), emptyPS, w("vcx"), w("tx"), ra[0], w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
																			}),
																				tPis([]tBnd{{"vsx", listTy(valTy())}, {"shx", heapTy()}}, func(w func(string) proof.Term) proof.Term {
																					return tArr(tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), ch, gh, ra[0]), mkSome(listTy(valTy()), w("vsx"))),
																						tArr(tEq(heapTy(), tApps(tC("CoreGo.bindParams"), fw("fh"), fw("fd"), w("vsx")), w("shx")),
																							tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("shx"), fw("fds"), fw("fpan"), tApps(tC("CoreGo.vcTick"), vc, vv("tid")), tl), vv("g")))))
																				}))))
																})
															}), hd)
													})
												})
											}), fs)
									})
								},
							}, bx))
					}, func(idx int, bx proof.Term, ra []proof.Term) proof.Term {
						return tLam("hst", mkStep(vv("p"), vv("tid"), mkRunCfg(bx, vv("l"), vv("g")), tC("CoreGo.Config.ub")), func(hst proof.Term) proof.Term {
							if idx != 9 {
								return tTrueIntro()
							}
							return tFalseRec(tTrue(), tApps(tC("P.inv_returnRun"), vv("p"), vv("tid"), ra[0], vv("l"), vv("g"), tC("CoreGo.Config.ub"), hst))
						})
					}), ps[0])
				},
				67: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("_", tTrue(), func(proof.Term) proof.Term {
						return tLam("_", tTrue(), func(proof.Term) proof.Term {
							return tLam("_", tApp(isConsExprs, vv("res")), func(proof.Term) proof.Term {
							return tLam("hps", tEq(listTy(accTy()), vv("ps"), emptyPS), func(hps proof.Term) proof.Term {
								return tLam("_", tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
									return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), w("psx"), w("vcx"), w("tx"), vv("res")), tFalse())
								}), func(proof.Term) proof.Term {
									return tLam("hn", tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
										return tArr(tApps(tC("CoreGo.NoExprListGlobalRace"), emptyPS, w("vcx"), w("tx"), vv("res"), w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
									}), func(hn proof.Term) proof.Term {
										return tLams([]tBnd{{"vsx", listTy(valTy())}, {"shx", heapTy()}}, func(w func(string) proof.Term) proof.Term {
											return tLamPrems([]proof.Term{
												tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), vv("calleeH"), vv("gh"), vv("res")), mkSome(listTy(valTy()), w("vsx"))),
												tEq(heapTy(), tApps(tC("CoreGo.bindParams"), vv("savedLh"), vv("dsts"), w("vsx")), w("shx")),
											}, func(hp []proof.Term) proof.Term {
												hvt := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[0]))
												hnr := tEqSubst(listTy(accTy()), vv("ps"), emptyPS, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.NoExprListGlobalRace"), z, vv("vc'"), vv("tid"), vv("res"), vv("ps'")) }, ps[1], hps)
												hpse := tApps(hn, vv("vc'"), vv("tid"), vv("ps'"), hnr)
												evL := evalListToFn(vv("calleeH"), vv("gh"), vv("res"), mkSome(listTy(valTy()), vv("vals")), ps[2])
												eqVs := someInjVals(vv("vals"), w("vsx"), tEqTrans(optTy(listTy(valTy())), mkSome(listTy(valTy()), vv("vals")), tApps(tC("CoreGo.evalExprList"), vv("calleeH"), vv("gh"), vv("res")), mkSome(listTy(valTy()), w("vsx")), tEqSymm(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), vv("calleeH"), vv("gh"), vv("res")), mkSome(listTy(valTy()), vv("vals")), evL), hp[0]))
												bp := tEqSymm(heapTy(), tApps(tC("CoreGo.bindParams"), vv("savedLh"), vv("dsts"), vv("vals")), vv("savedLh'"), bpToFn(vv("savedLh"), vv("dsts"), vv("vals"), vv("savedLh'"), ps[3]))
												eqSH := tEqTrans(heapTy(), vv("savedLh'"), tApps(tC("CoreGo.bindParams"), vv("savedLh"), vv("dsts"), vv("vals")), w("shx"), bp,
													tEqTrans(heapTy(), tApps(tC("CoreGo.bindParams"), vv("savedLh"), vv("dsts"), vv("vals")), tApps(tC("CoreGo.bindParams"), vv("savedLh"), vv("dsts"), w("vsx")), w("shx"),
														tCong(listTy(valTy()), heapTy(), tLam("vv2", listTy(valTy()), func(vv2 proof.Term) proof.Term { return tApps(tC("CoreGo.bindParams"), vv("savedLh"), vv("dsts"), vv2) }), vv("vals"), w("vsx"), eqVs), hp[1]))
												g0 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
												g1 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))
												eqG := tEqTrans(gTy(), g1, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), emptyPS, vv("na"), vv("obs")), g0,
													tCong(listTy(accTy()), gTy(), tLam("pp", listTy(accTy()), func(pp proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), pp, vv("na"), vv("obs")) }), vv("ps'"), emptyPS, hpse),
													tCong(listTy(accTy()), gTy(), tLam("pp", listTy(accTy()), func(pp proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), pp, vv("na"), vv("obs")) }), emptyPS, vv("ps"), tEqSymm(listTy(accTy()), vv("ps"), emptyPS, hps)))
												vc2 := tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid"))
												lA := mkLoc(vv("savedLh'"), vv("savedDs"), vv("savedPan"), vv("vc'"), vv("fs"))
												lM := mkLoc(w("shx"), vv("savedDs"), vv("savedPan"), vv("vc'"), vv("fs"))
												lB := mkLoc(w("shx"), vv("savedDs"), vv("savedPan"), vc2, vv("fs"))
												return tEqTrans(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), lA, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), lM, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), lB, g0),
													tCong(heapTy(), cfgTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(hh, vv("savedDs"), vv("savedPan"), vv("vc'"), vv("fs")), g1) }), vv("savedLh'"), w("shx"), eqSH),
													tEqTrans(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), lM, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), lB, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), lB, g0),
														tCong(vcTy(), cfgTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("shx"), vv("savedDs"), vv("savedPan"), vx, vv("fs")), g1) }), vv("vc'"), vc2, hvt),
														tCong(gTy(), cfgTy(), tLam("gg", gTy(), func(gg proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), lB, gg) }), g1, g0, eqG)))
											})
										})
									})
								})
							})
							})
						})
					})
				},
				68: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					tid, res, calleeH, dsts, savedLh, savedDs, savedPan, vc, fs := vv("tid"), vv("res"), vv("calleeH"), vv("dsts"), vv("savedLh"), vv("savedDs"), vv("savedPan"), vv("vc"), vv("fs")
					innerBody := func(gh, psx, gx proof.Term) proof.Term {
						return tArrs(
							tEq(listTy(accTy()), psx, emptyPS),
							tPis([]tBnd{{"ps1", listTy(accTy())}, {"vc1", vcTy()}, {"t1", natTy()}}, func(w func(string) proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), w("ps1"), w("vc1"), w("t1"), res), tFalse())
							}),
							tPis([]tBnd{{"vc1", vcTy()}, {"t1", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.NoExprListGlobalRace"), emptyPS, w("vc1"), w("t1"), res, w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
							}),
							tPis([]tBnd{{"vsx", listTy(valTy())}, {"shx", heapTy()}}, func(w func(string) proof.Term) proof.Term {
								return tArrs(
									tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), calleeH, gh, res), mkSome(listTy(valTy()), w("vsx"))),
									tEq(heapTy(), tApps(tC("CoreGo.bindParams"), savedLh, dsts, w("vsx")), w("shx")),
									tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("shx"), savedDs, savedPan, tApps(tC("CoreGo.vcTick"), vc, tid), fs), gx)))
							}))
					}
					return tLam("_", tTrue(), func(proof.Term) proof.Term {
						return tLam("_", tTrue(), func(proof.Term) proof.Term {
							return tLam("_", tApp(isConsExprs, res), func(proof.Term) proof.Term {
							return tApps(tC("CoreGo.GlobalState.rec", tL0),
								tLam("gy", gTy(), func(gy proof.Term) proof.Term {
									return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), gy), vc, tid, res),
										tGUnpack(gy, func(gh, ms, cs, av, psx, na, obs proof.Term) proof.Term {
											return innerBody(gh, psx, gy)
										}))
								}),
								tLams([]tBnd{{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"psx", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(gu func(string) proof.Term) proof.Term {
									gh, ms, cs, av, psx, na, obs := gu("gh"), gu("ms"), gu("cs"), gu("av"), gu("psx"), gu("na"), gu("obs")
									g0 := mkG(gh, ms, cs, av, psx, na, obs)
									return tLam("hrc", tApps(tC("CoreGo.HasExprListGlobalRace"), psx, vc, tid, res), func(hrc proof.Term) proof.Term {
										return tLam("_", tEq(listTy(accTy()), psx, emptyPS), func(proof.Term) proof.Term {
											return tLam("hr", tPis([]tBnd{{"ps1", listTy(accTy())}, {"vc1", vcTy()}, {"t1", natTy()}}, func(w func(string) proof.Term) proof.Term {
												return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), w("ps1"), w("vc1"), w("t1"), res), tFalse())
											}), func(hr proof.Term) proof.Term {
												return tLam("_", tPis([]tBnd{{"vc1", vcTy()}, {"t1", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
													return tArr(tApps(tC("CoreGo.NoExprListGlobalRace"), emptyPS, w("vc1"), w("t1"), res, w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
												}), func(proof.Term) proof.Term {
													return tLams([]tBnd{{"vsx", listTy(valTy())}, {"shx", heapTy()}}, func(w func(string) proof.Term) proof.Term {
														goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("shx"), savedDs, savedPan, tApps(tC("CoreGo.vcTick"), vc, tid), fs), g0))
														return tLamPrems([]proof.Term{
															tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), calleeH, gh, res), mkSome(listTy(valTy()), w("vsx"))),
															tEq(heapTy(), tApps(tC("CoreGo.bindParams"), savedLh, dsts, w("vsx")), w("shx")),
														}, func([]proof.Term) proof.Term {
															return tFalseRec(goal, tApps(hr, psx, vc, tid, hrc))
														})
													})
												})
											})
										})
									})
								}), vv("g"), ps[0])
							})
						})
					})
				},
				69: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					tid, dsts, calleeH, savedLh, savedDs, savedPan, vc, fs, g := vv("tid"), vv("dsts"), vv("calleeH"), vv("savedLh"), vv("savedDs"), vv("savedPan"), vv("vc"), vv("fs"), vv("g")
					res := mkNil(exprTy())
					goal := tGUnpack(g, func(gh, ms, cs, av, psx, na, obs proof.Term) proof.Term {
						return tArrs(
							tEq(listTy(accTy()), psx, emptyPS),
							tPis([]tBnd{{"ps1", listTy(accTy())}, {"vc1", vcTy()}, {"t1", natTy()}}, func(w func(string) proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), w("ps1"), w("vc1"), w("t1"), res), tFalse())
							}),
							tPis([]tBnd{{"vc1", vcTy()}, {"t1", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
								return tArr(tApps(tC("CoreGo.NoExprListGlobalRace"), emptyPS, w("vc1"), w("t1"), res, w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
							}),
							tPis([]tBnd{{"vsx", listTy(valTy())}, {"shx", heapTy()}}, func(w func(string) proof.Term) proof.Term {
								return tArrs(
									tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), calleeH, gh, res), mkSome(listTy(valTy()), w("vsx"))),
									tEq(heapTy(), tApps(tC("CoreGo.bindParams"), savedLh, dsts, w("vsx")), w("shx")),
									tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(savedLh, savedDs, savedPan, vc, fs), g), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("shx"), savedDs, savedPan, tApps(tC("CoreGo.vcTick"), vc, tid), fs), g)))
							}))
					})
					return tLam("_", tTrue(), func(proof.Term) proof.Term {
						return tLam("_", tTrue(), func(proof.Term) proof.Term {
							return tLam("hf", tFalse(), func(hf proof.Term) proof.Term {
								return tFalseRec(goal, hf)
							})
						})
					})
				},
				70: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
				71: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
				72: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term { return tTrueIntro() },
			}
			// Fix ctor 65/66 inner tFalseRec goals cleanly:
			mkCRDead := func(isUB bool) tStepMinorHandler {
				return func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					c2Term := tC("CoreGo.Config.ub")
					stepTy := mkStep(vv("p"), vv("tid"), mkRunCfg(vv("b"), vv("l"), vv("g")), c2Term)
					if !isUB {
						c2Term = mkRunCfg(vv("b'"), vv("l'"), vv("g'"))
						stepTy = mkStep(vv("p"), vv("tid"), mkRunCfg(vv("b"), vv("l"), vv("g")), c2Term)
					}
					return tApp(tStmtCases(vv("b"), func(bx proof.Term) proof.Term {
						st := mkStep(vv("p"), vv("tid"), mkRunCfg(bx, vv("l"), vv("g")), c2Term)
						return tArr(st,
							tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
								9: func(ra []proof.Term) proof.Term {
									return tArr(tApp(isNilDefers, vv("l")), tArr(tApp(isConsFrames, vv("l")), tArr(tApp(isConsExprs, ra[0]), tLocUnpack(vv("l"), func(ch, ds, pan, vc, fs proof.Term) proof.Term {
										return tApps(tC("List.rec", tL1), frTy(), tLam("_", listTy(frTy()), func(proof.Term) proof.Term { return tProp }),
											tTrue(),
											tLam("hd", frTy(), func(hd proof.Term) proof.Term {
												return tLam("tl", listTy(frTy()), func(tl proof.Term) proof.Term {
													return tLam("_", tProp, func(proof.Term) proof.Term {
														return tApps(tC("CoreGo.CallFrame.rec", tL1), tLam("_", frTy(), func(proof.Term) proof.Term { return tProp }),
															tLams([]tBnd{{"fd", listTy(natTy())}, {"fh", heapTy()}, {"fds", listTy(defTy())}, {"fpan", panTy()}}, func(fw func(string) proof.Term) proof.Term {
																return tGUnpack(vv("g"), func(gh, ms, cs, av, ps2, na, obs proof.Term) proof.Term {
																	cc2 := tC("CoreGo.Config.ub")
																	if !isUB {
																		cc2 = mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), vv("b'")), vv("l'"), vv("g'"))
																	}
																	return tArr(tEq(listTy(accTy()), ps2, emptyPS),
																		tArr(tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
																			return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), w("psx"), w("vcx"), w("tx"), ra[0]), tFalse())
																		}),
																			tArr(tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
																				return tArr(tApps(tC("CoreGo.NoExprListGlobalRace"), emptyPS, w("vcx"), w("tx"), ra[0], w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
																			}),
																				tPis([]tBnd{{"vsx", listTy(valTy())}, {"shx", heapTy()}}, func(w func(string) proof.Term) proof.Term {
																					return tArr(tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), ch, gh, ra[0]), mkSome(listTy(valTy()), w("vsx"))),
																						tArr(tEq(heapTy(), tApps(tC("CoreGo.bindParams"), fw("fh"), fw("fd"), w("vsx")), w("shx")),
																							tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("shx"), fw("fds"), fw("fpan"), tApps(tC("CoreGo.vcTick"), vc, vv("tid")), tl), vv("g")))))
																				}))))
																})
															}), hd)
													})
												})
											}), fs)
									}))))
								},
							}, bx))
					}, func(idx int, bx proof.Term, ra []proof.Term) proof.Term {
						st := mkStep(vv("p"), vv("tid"), mkRunCfg(bx, vv("l"), vv("g")), c2Term)
						return tLam("hst", st, func(hst proof.Term) proof.Term {
							if idx != 9 {
								return tTrueIntro()
							}
							cc2 := tC("CoreGo.Config.ub")
							if !isUB {
								cc2 = mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), vv("b'")), vv("l'"), vv("g'"))
							}
							goal := tLocUnpack(vv("l"), func(ch, ds, pan, vc, fs proof.Term) proof.Term {
								return tApps(tC("List.rec", tL1), frTy(), tLam("_", listTy(frTy()), func(proof.Term) proof.Term { return tProp }),
									tTrue(),
									tLam("hd", frTy(), func(hd proof.Term) proof.Term {
										return tLam("tl", listTy(frTy()), func(tl proof.Term) proof.Term {
											return tLam("_", tProp, func(proof.Term) proof.Term {
												return tApps(tC("CoreGo.CallFrame.rec", tL1), tLam("_", frTy(), func(proof.Term) proof.Term { return tProp }),
													tLams([]tBnd{{"fd", listTy(natTy())}, {"fh", heapTy()}, {"fds", listTy(defTy())}, {"fpan", panTy()}}, func(fw func(string) proof.Term) proof.Term {
														return tGUnpack(vv("g"), func(gh, ms, cs, av, ps2, na, obs proof.Term) proof.Term {
															return tArr(tEq(listTy(accTy()), ps2, emptyPS),
																tArr(tPis([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
																	return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), w("psx"), w("vcx"), w("tx"), ra[0]), tFalse())
																}),
																	tArr(tPis([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
																		return tArr(tApps(tC("CoreGo.NoExprListGlobalRace"), emptyPS, w("vcx"), w("tx"), ra[0], w("pso")), tEq(listTy(accTy()), w("pso"), emptyPS))
																	}),
																		tPis([]tBnd{{"vsx", listTy(valTy())}, {"shx", heapTy()}}, func(w func(string) proof.Term) proof.Term {
																			return tArr(tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), ch, gh, ra[0]), mkSome(listTy(valTy()), w("vsx"))),
																				tArr(tEq(heapTy(), tApps(tC("CoreGo.bindParams"), fw("fh"), fw("fd"), w("vsx")), w("shx")),
																					tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(w("shx"), fw("fds"), fw("fpan"), tApps(tC("CoreGo.vcTick"), vc, vv("tid")), tl), vv("g")))))
																		}))))
														})
													}), hd)
											})
										})
									}), fs)
							})
							return tLam("hd", tApp(isNilDefers, vv("l")), func(hd proof.Term) proof.Term {
								return tLam("hf", tApp(isConsFrames, vv("l")), func(hf proof.Term) proof.Term {
									return tLam("_", tApp(isConsExprs, ra[0]), func(proof.Term) proof.Term {
										return tFalseRec(goal, tApps(tC("P.inv_returnRun"), vv("p"), vv("tid"), ra[0], vv("l"), vv("g"), c2Term, hd, hf, hst))
									})
								})
							})
						})
					}), func() proof.Term { _ = stepTy; return ps[0] }())
				}
			}
			hs[65] = mkCRDead(false)
			hs[66] = mkCRDead(true)
			fr := tApps(tC("CoreGo.CallFrame.mk"), v("dsts"), v("slh"), emptyDS, pNone)
			return tApps(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), tApp(tC("CoreGo.Stmt.returnRun"), v("res"))),
				mkLocFree(v("calleeH"), v("vc"), mkCons(frTy(), fr, v("fs"))), mkGCh(v("cs"), v("na"))), v("c2"), h[5]),
				tTrueIntro(), tTrueIntro(), h[4], tRefl(listTy(accTy()), emptyPS), h[0], h[1], v("vals"), v("slh2"), h[2], h[3])
		})
	e.defInv("P.inv_send",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"chE", exprTy()}, {"vE", exprTy()}, {"val", valTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"na", natTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			cs := mkCS1(mkBool(false), v("buf"), v("cvc"))
			return []proof.Term{
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), emptyH, v("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), emptyH, v("vE")), mkSome(valTy(), v("val"))),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.send"), v("chE"), v("vE")), mkLocFree(v("lh"), v("vc"), v("fs")), mkGCh(cs, v("na"))), v("c2")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			vc2 := tApps(tC("CoreGo.vcTick"), v("vc"), v("tid"))
			newBuf := tApps(tC("List.append"), chEntryTy(), v("buf"), mkList(chEntryTy(), mkPair(valTy(), vcTy(), v("val"), vc2)))
			return tAnd(tEq(boolTy(), tApps(tC("P.lenLtb"), v("buf"), nat2), mkBool(true)),
				tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(v("lh"), vc2, v("fs")), mkGCh(mkCS1(mkBool(false), newBuf, v("cvc")), v("na")))))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(10, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				lh := tApp(tC("CoreGo.LocalState.locals"), ll)
				ds := tApp(tC("CoreGo.LocalState.defers"), ll)
				pan := tApp(tC("CoreGo.LocalState.panic"), ll)
				vc := tApp(tC("CoreGo.LocalState.vc"), ll)
				fs := tApp(tC("CoreGo.LocalState.frames"), ll)
				gh := tApp(tC("CoreGo.GlobalState.heap"), gg)
				ms := tApp(tC("CoreGo.GlobalState.mutexes"), gg)
				cs := tApp(tC("CoreGo.GlobalState.chans"), gg)
				av := tApp(tC("CoreGo.GlobalState.atomicVC"), gg)
				ps := tApp(tC("CoreGo.GlobalState.pending"), gg)
				na := tApp(tC("CoreGo.GlobalState.nextAddr"), gg)
				obs := tApp(tC("CoreGo.GlobalState.obs"), gg)
				return tPis([]tBnd{{"vx", valTy()}, {"bx", bufTy}, {"cx", vcTy()}}, func(w func(string) proof.Term) proof.Term {
					vc2 := tApps(tC("CoreGo.vcTick"), vc, tt)
					newBuf := tApps(tC("List.append"), chEntryTy(), w("bx"), mkList(chEntryTy(), mkPair(valTy(), vcTy(), w("vx"), vc2)))
					cs2 := tApps(tC("CoreGo.chanWrite"), cs, nat0, tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), newBuf, w("cx")))
					return tArr(tEq(chMapTy(), cs, mkCS1(mkBool(false), w("bx"), w("cx"))),
						tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, sa[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))),
							tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, sa[1]), mkSome(valTy(), w("vx"))),
								tAnd(tEq(boolTy(), tApps(tC("P.lenLtb"), w("bx"), nat2), mkBool(true)),
									tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh, ds, pan, vc2, fs), mkG(gh, ms, cs2, av, ps, na, obs)))))))
				})
			})
			hs := map[int]tStepMinorHandler{
				32: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLams([]tBnd{{"vx", valTy()}, {"bx", bufTy}, {"cx", vcTy()}}, func(w func(string) proof.Term) proof.Term {
						return tLamPrems([]proof.Term{
							tEq(chMapTy(), vv("cs"), mkCS1(mkBool(false), w("bx"), w("cx"))),
							tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))),
							tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("vE")), mkSome(valTy(), w("vx"))),
						}, func(hp []proof.Term) proof.Term {
							eqAddr := valChanInj(vv("addr"), nat0, someInjVal(tApp(tC("CoreGo.Val.chan"), vv("addr")), tApp(tC("CoreGo.Val.chan"), nat0), tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0)), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), evalToFn(vv("lh"), vv("gh"), vv("chE"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), ps[0])), hp[1])))
							eqV := someInjVal(vv("val"), w("vx"), tEqTrans(optTy(valTy()), mkSome(valTy(), vv("val")), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("vE")), mkSome(valTy(), w("vx")), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("vE")), mkSome(valTy(), vv("val")), evalToFn(vv("lh"), vv("gh"), vv("vE"), mkSome(valTy(), vv("val")), ps[1])), hp[2]))
							cl1 := tEqSubst(chMapTy(), vv("cs"), mkCS1(mkBool(false), w("bx"), w("cx")), func(z proof.Term) proof.Term { return tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), z, nat0), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), vv("buf"), vv("closeVC")))) },
								tEqSubst(natTy(), vv("addr"), nat0, func(a proof.Term) proof.Term { return tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), vv("cs"), a), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), vv("buf"), vv("closeVC")))) }, tApps(chLookupToFn, vv("cs"), vv("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), vv("buf"), vv("closeVC"))), ps[2]), eqAddr), hp[0])
							eqCh := someInjCh(tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), vv("buf"), vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), w("bx"), w("cx")), tEqSymm(optTy(chTy()), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), w("bx"), w("cx"))), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), vv("buf"), vv("closeVC"))), cl1))
							eqCap := tApps(chEqInj, vv("cap"), mkBool(false), vv("buf"), vv("closeVC"), nat2, mkBool(false), w("bx"), w("cx"), eqCh)
							cCap := tAndL(tEq(natTy(), vv("cap"), nat2), tAnd(tEq(boolTy(), mkBool(false), mkBool(false)), tAnd(tEq(bufTy, vv("buf"), w("bx")), tEq(vcTy(), vv("closeVC"), w("cx")))), eqCap)
							r1 := tAndR(tEq(natTy(), vv("cap"), nat2), tAnd(tEq(boolTy(), mkBool(false), mkBool(false)), tAnd(tEq(bufTy, vv("buf"), w("bx")), tEq(vcTy(), vv("closeVC"), w("cx")))), eqCap)
							r2 := tAndR(tEq(boolTy(), mkBool(false), mkBool(false)), tAnd(tEq(bufTy, vv("buf"), w("bx")), tEq(vcTy(), vv("closeVC"), w("cx"))), r1)
							cBuf := tAndL(tEq(bufTy, vv("buf"), w("bx")), tEq(vcTy(), vv("closeVC"), w("cx")), r2)
							cCvc := tAndR(tEq(bufTy, vv("buf"), w("bx")), tEq(vcTy(), vv("closeVC"), w("cx")), r2)
							hLen := tEqSubst(bufTy, vv("buf"), w("bx"), func(bb proof.Term) proof.Term { return tEq(boolTy(), tApps(tC("P.lenLtb"), bb, nat2), mkBool(true)) },
								tEqSubst(natTy(), vv("cap"), nat2, func(cc proof.Term) proof.Term { return tEq(boolTy(), tApps(tC("P.lenLtb"), vv("buf"), cc), mkBool(true)) }, tApps(lenLtbToFn, vv("buf"), vv("cap"), mkBool(true), ps[3]), cCap), cBuf)
							hvt := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[4]))
							vc2 := tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid"))
							newBuf1 := tApps(tC("List.append"), chEntryTy(), vv("buf"), mkList(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), vv("vc'"))))
							newBuf2 := tApps(tC("List.append"), chEntryTy(), w("bx"), mkList(chEntryTy(), mkPair(valTy(), vcTy(), w("vx"), vc2)))
							eqCh2 := tCong(natTy(), chTy(), tLam("cp", natTy(), func(cp proof.Term) proof.Term { return tApps(tC("CoreGo.ChanState.mk"), cp, mkBool(false), newBuf1, vv("closeVC")) }), vv("cap"), nat2, cCap)
							eqCh2b := tCong(bufTy, chTy(), tLam("bb", bufTy, func(bb proof.Term) proof.Term { return tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), bb, vv("closeVC")) }), newBuf1, newBuf2,
								tEqTrans(bufTy, newBuf1, tApps(tC("List.append"), chEntryTy(), w("bx"), mkList(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), vv("vc'")))), newBuf2,
									tCong(bufTy, bufTy, tLam("bb", bufTy, func(bb proof.Term) proof.Term { return tApps(tC("List.append"), chEntryTy(), bb, mkList(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), vv("vc'")))) }), vv("buf"), w("bx"), cBuf),
									tEqTrans(bufTy, tApps(tC("List.append"), chEntryTy(), w("bx"), mkList(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), vv("vc'")))), tApps(tC("List.append"), chEntryTy(), w("bx"), mkList(chEntryTy(), mkPair(valTy(), vcTy(), w("vx"), vv("vc'")))), newBuf2,
										tCong(valTy(), bufTy, tLam("zz", valTy(), func(zz proof.Term) proof.Term { return tApps(tC("List.append"), chEntryTy(), w("bx"), mkList(chEntryTy(), mkPair(valTy(), vcTy(), zz, vv("vc'")))) }), vv("val"), w("vx"), eqV),
										tCong(vcTy(), bufTy, tLam("zz", vcTy(), func(zz proof.Term) proof.Term { return tApps(tC("List.append"), chEntryTy(), w("bx"), mkList(chEntryTy(), mkPair(valTy(), vcTy(), w("vx"), zz))) }), vv("vc'"), vc2, hvt))))
							eqCh2c := tCong(vcTy(), chTy(), tLam("zz", vcTy(), func(zz proof.Term) proof.Term { return tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), newBuf2, zz) }), vv("closeVC"), w("cx"), cCvc)
							eqChAll := tEqTrans(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), newBuf1, vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), newBuf1, vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), newBuf2, w("cx")), eqCh2,
								tEqTrans(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), newBuf1, vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), newBuf2, vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), newBuf2, w("cx")), eqCh2b, eqCh2c))
							hcw := tEqTrans(chMapTy(), vv("cs'"), tApps(tC("CoreGo.chanWrite"), vv("cs"), vv("addr"), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), newBuf1, vv("closeVC"))),
								tApps(tC("CoreGo.chanWrite"), vv("cs"), nat0, tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), newBuf2, w("cx"))),
								tEqSymm(chMapTy(), tApps(tC("CoreGo.chanWrite"), vv("cs"), vv("addr"), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), newBuf1, vv("closeVC"))), vv("cs'"), tApps(chWriteToFn, vv("cs"), vv("addr"), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), newBuf1, vv("closeVC")), vv("cs'"), ps[5])),
								tEqTrans(chMapTy(), tApps(tC("CoreGo.chanWrite"), vv("cs"), vv("addr"), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), newBuf1, vv("closeVC"))), tApps(tC("CoreGo.chanWrite"), vv("cs"), nat0, tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), newBuf1, vv("closeVC"))), tApps(tC("CoreGo.chanWrite"), vv("cs"), nat0, tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), newBuf2, w("cx"))),
									tCong(natTy(), chMapTy(), tLam("aa", natTy(), func(aa proof.Term) proof.Term { return tApps(tC("CoreGo.chanWrite"), vv("cs"), aa, tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), newBuf1, vv("closeVC"))) }), vv("addr"), nat0, eqAddr),
									tCong(chTy(), chMapTy(), tLam("cc", chTy(), func(cc proof.Term) proof.Term { return tApps(tC("CoreGo.chanWrite"), vv("cs"), nat0, cc) }), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), newBuf1, vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), newBuf2, w("cx")), eqChAll)))
							l1 := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs"))
							l2 := mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs"))
							cs2 := tApps(tC("CoreGo.chanWrite"), vv("cs"), nat0, tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), newBuf2, w("cx")))
							g1 := mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs"))
							g2 := mkG(vv("gh"), vv("ms"), cs2, vv("av"), vv("ps"), vv("na"), vv("obs"))
							eqC := tEqTrans(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), l1, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g2),
								tCong(vcTy(), cfgTy(), tLam("zz", vcTy(), func(zz proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), zz, vv("fs")), g1) }), vv("vc'"), vc2, hvt),
								tCong(chMapTy(), cfgTy(), tLam("zz", chMapTy(), func(zz proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), l2, mkG(vv("gh"), vv("ms"), zz, vv("av"), vv("ps"), vv("na"), vv("obs"))) }), vv("cs'"), cs2, hcw))
							return tAndI(tEq(boolTy(), tApps(tC("P.lenLtb"), w("bx"), nat2), mkBool(true)), tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), l1, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g2)), hLen, eqC)
						})
					})
				},
				33: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLams([]tBnd{{"vx", valTy()}, {"bx", bufTy}, {"cx", vcTy()}}, func(w func(string) proof.Term) proof.Term {
						cs := tApp(tC("CoreGo.GlobalState.chans"), vv("g"))
						lh := tApp(tC("CoreGo.LocalState.locals"), vv("l"))
						gh := tApp(tC("CoreGo.GlobalState.heap"), vv("g"))
						vc2 := tApps(tC("CoreGo.vcTick"), tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid"))
						newBuf := tApps(tC("List.append"), chEntryTy(), w("bx"), mkList(chEntryTy(), mkPair(valTy(), vcTy(), w("vx"), vc2)))
						cs2 := tApps(tC("CoreGo.chanWrite"), cs, nat0, tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), newBuf, w("cx")))
						goal := tAnd(tEq(boolTy(), tApps(tC("P.lenLtb"), w("bx"), nat2), mkBool(true)),
							tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh, tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")), vc2, tApp(tC("CoreGo.LocalState.frames"), vv("l"))), mkG(gh, tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), cs2, tApp(tC("CoreGo.GlobalState.atomicVC"), vv("g")), tApp(tC("CoreGo.GlobalState.pending"), vv("g")), tApp(tC("CoreGo.GlobalState.nextAddr"), vv("g")), tApp(tC("CoreGo.GlobalState.obs"), vv("g"))))))
						return tLamPrems([]proof.Term{
							tEq(chMapTy(), cs, mkCS1(mkBool(false), w("bx"), w("cx"))),
							tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))),
							tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, vv("vE")), mkSome(valTy(), w("vx"))),
						}, func(hp []proof.Term) proof.Term {
							eqAddr := valChanInj(vv("addr"), nat0, someInjVal(tApp(tC("CoreGo.Val.chan"), vv("addr")), tApp(tC("CoreGo.Val.chan"), nat0), tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), tApps(tC("CoreGo.evalExpr"), lh, gh, vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0)), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), evalToFn(lh, gh, vv("chE"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), ps[0])), hp[1])))
							cl1 := tEqSubst(chMapTy(), cs, mkCS1(mkBool(false), w("bx"), w("cx")), func(z proof.Term) proof.Term { return tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), z, nat0), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("closeVC")))) },
								tEqSubst(natTy(), vv("addr"), nat0, func(a proof.Term) proof.Term { return tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), cs, a), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("closeVC")))) }, tApps(chLookupToFn, cs, vv("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("closeVC"))), ps[1]), eqAddr), hp[0])
							eqCh := someInjCh(tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), w("bx"), w("cx")), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("closeVC")), cl1)
							r1 := tAndR(tEq(natTy(), nat2, vv("cap")), tAnd(tEq(boolTy(), mkBool(false), mkBool(true)), tAnd(tEq(bufTy, w("bx"), vv("buf")), tEq(vcTy(), w("cx"), vv("closeVC")))), tApps(chEqInj, nat2, mkBool(false), w("bx"), w("cx"), vv("cap"), mkBool(true), vv("buf"), vv("closeVC"), eqCh))
							eqB := tAndL(tEq(boolTy(), mkBool(false), mkBool(true)), tAnd(tEq(bufTy, w("bx"), vv("buf")), tEq(vcTy(), w("cx"), vv("closeVC"))), r1)
							return tFalseRec(goal, boolFT(eqB))
						})
					})
				},
			}
			return tApps(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.send"), v("chE"), v("vE")), mkLocFree(v("lh"), v("vc"), v("fs")), mkGCh(mkCS1(mkBool(false), v("buf"), v("cvc")), v("na"))), v("c2"), h[2]),
				v("val"), v("buf"), v("cvc"), tRefl(chMapTy(), mkCS1(mkBool(false), v("buf"), v("cvc"))), h[0], h[1])
		})
	e.defInv("P.inv_close",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"chE", exprTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"na", natTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			cs := mkCS1(mkBool(false), v("buf"), v("cvc"))
			return []proof.Term{
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), emptyH, v("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))),
				mkStep(v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.close"), v("chE")), mkLocFree(v("lh"), v("vc"), v("fs")), mkGCh(cs, v("na"))), v("c2")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			vc2 := tApps(tC("CoreGo.vcTick"), v("vc"), v("tid"))
			return tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(v("lh"), vc2, v("fs")), mkGCh(mkCS1(mkBool(true), v("buf"), vc2), v("na"))))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(11, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				lh := tApp(tC("CoreGo.LocalState.locals"), ll)
				ds := tApp(tC("CoreGo.LocalState.defers"), ll)
				pan := tApp(tC("CoreGo.LocalState.panic"), ll)
				vc := tApp(tC("CoreGo.LocalState.vc"), ll)
				fs := tApp(tC("CoreGo.LocalState.frames"), ll)
				gh := tApp(tC("CoreGo.GlobalState.heap"), gg)
				ms := tApp(tC("CoreGo.GlobalState.mutexes"), gg)
				cs := tApp(tC("CoreGo.GlobalState.chans"), gg)
				av := tApp(tC("CoreGo.GlobalState.atomicVC"), gg)
				ps := tApp(tC("CoreGo.GlobalState.pending"), gg)
				na := tApp(tC("CoreGo.GlobalState.nextAddr"), gg)
				obs := tApp(tC("CoreGo.GlobalState.obs"), gg)
				return tPis([]tBnd{{"bx", bufTy}, {"cx", vcTy()}}, func(w func(string) proof.Term) proof.Term {
					vc2 := tApps(tC("CoreGo.vcTick"), vc, tt)
					cs2 := tApps(tC("CoreGo.chanWrite"), cs, nat0, tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(true), w("bx"), vc2))
					return tArr(tEq(chMapTy(), cs, mkCS1(mkBool(false), w("bx"), w("cx"))),
						tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, sa[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))),
							tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh, ds, pan, vc2, fs), mkG(gh, ms, cs2, av, ps, na, obs)))))
				})
			})
			hs := map[int]tStepMinorHandler{
				36: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLams([]tBnd{{"bx", bufTy}, {"cx", vcTy()}}, func(w func(string) proof.Term) proof.Term {
						return tLamPrems([]proof.Term{
							tEq(chMapTy(), vv("cs"), mkCS1(mkBool(false), w("bx"), w("cx"))),
							tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))),
						}, func(hp []proof.Term) proof.Term {
							eqAddr := valChanInj(vv("addr"), nat0, someInjVal(tApp(tC("CoreGo.Val.chan"), vv("addr")), tApp(tC("CoreGo.Val.chan"), nat0), tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0)), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), evalToFn(vv("lh"), vv("gh"), vv("chE"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), ps[0])), hp[1])))
							cl1 := tEqSubst(chMapTy(), vv("cs"), mkCS1(mkBool(false), w("bx"), w("cx")), func(z proof.Term) proof.Term { return tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), z, nat0), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), vv("buf"), vv("oldCloseVC")))) },
								tEqSubst(natTy(), vv("addr"), nat0, func(a proof.Term) proof.Term { return tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), vv("cs"), a), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), vv("buf"), vv("oldCloseVC")))) }, tApps(chLookupToFn, vv("cs"), vv("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), vv("buf"), vv("oldCloseVC"))), ps[1]), eqAddr), hp[0])
							eqCh := someInjCh(tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), vv("buf"), vv("oldCloseVC")), tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), w("bx"), w("cx")), tEqSymm(optTy(chTy()), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), w("bx"), w("cx"))), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(false), vv("buf"), vv("oldCloseVC"))), cl1))
							eqInj := tApps(chEqInj, vv("cap"), mkBool(false), vv("buf"), vv("oldCloseVC"), nat2, mkBool(false), w("bx"), w("cx"), eqCh)
							cCap := tAndL(tEq(natTy(), vv("cap"), nat2), tAnd(tEq(boolTy(), mkBool(false), mkBool(false)), tAnd(tEq(bufTy, vv("buf"), w("bx")), tEq(vcTy(), vv("oldCloseVC"), w("cx")))), eqInj)
							cBuf := tAndL(tEq(bufTy, vv("buf"), w("bx")), tEq(vcTy(), vv("oldCloseVC"), w("cx")), tAndR(tEq(boolTy(), mkBool(false), mkBool(false)), tAnd(tEq(bufTy, vv("buf"), w("bx")), tEq(vcTy(), vv("oldCloseVC"), w("cx"))), tAndR(tEq(natTy(), vv("cap"), nat2), tAnd(tEq(boolTy(), mkBool(false), mkBool(false)), tAnd(tEq(bufTy, vv("buf"), w("bx")), tEq(vcTy(), vv("oldCloseVC"), w("cx")))), eqInj)))
							hvt := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[2]))
							vc2 := tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid"))
							eqCh2 := tEqTrans(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("vc'")), tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(true), vv("buf"), vv("vc'")), tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(true), w("bx"), vc2),
								tCong(natTy(), chTy(), tLam("cp", natTy(), func(cp proof.Term) proof.Term { return tApps(tC("CoreGo.ChanState.mk"), cp, mkBool(true), vv("buf"), vv("vc'")) }), vv("cap"), nat2, cCap),
								tEqTrans(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(true), vv("buf"), vv("vc'")), tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(true), w("bx"), vv("vc'")), tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(true), w("bx"), vc2),
									tCong(bufTy, chTy(), tLam("bb", bufTy, func(bb proof.Term) proof.Term { return tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(true), bb, vv("vc'")) }), vv("buf"), w("bx"), cBuf),
									tCong(vcTy(), chTy(), tLam("zz", vcTy(), func(zz proof.Term) proof.Term { return tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(true), w("bx"), zz) }), vv("vc'"), vc2, hvt)))
							hcw := tEqTrans(chMapTy(), vv("cs'"), tApps(tC("CoreGo.chanWrite"), vv("cs"), vv("addr"), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("vc'"))),
								tApps(tC("CoreGo.chanWrite"), vv("cs"), nat0, tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(true), w("bx"), vc2)),
								tEqSymm(chMapTy(), tApps(tC("CoreGo.chanWrite"), vv("cs"), vv("addr"), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("vc'"))), vv("cs'"), tApps(chWriteToFn, vv("cs"), vv("addr"), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("vc'")), vv("cs'"), ps[3])),
								tEqTrans(chMapTy(), tApps(tC("CoreGo.chanWrite"), vv("cs"), vv("addr"), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("vc'"))), tApps(tC("CoreGo.chanWrite"), vv("cs"), nat0, tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("vc'"))), tApps(tC("CoreGo.chanWrite"), vv("cs"), nat0, tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(true), w("bx"), vc2)),
									tCong(natTy(), chMapTy(), tLam("aa", natTy(), func(aa proof.Term) proof.Term { return tApps(tC("CoreGo.chanWrite"), vv("cs"), aa, tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("vc'"))) }), vv("addr"), nat0, eqAddr),
									tCong(chTy(), chMapTy(), tLam("cc", chTy(), func(cc proof.Term) proof.Term { return tApps(tC("CoreGo.chanWrite"), vv("cs"), nat0, cc) }), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("vc'")), tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(true), w("bx"), vc2), eqCh2)))
							cs2 := tApps(tC("CoreGo.chanWrite"), vv("cs"), nat0, tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(true), w("bx"), vc2))
							g1 := mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs"))
							g2 := mkG(vv("gh"), vv("ms"), cs2, vv("av"), vv("ps"), vv("na"), vv("obs"))
							l1 := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs"))
							l2 := mkLoc(vv("lh"), vv("ds"), vv("pan"), vc2, vv("fs"))
							return tEqTrans(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), l1, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g1), mkRunCfg(tC("CoreGo.Stmt.skip"), l2, g2),
								tCong(vcTy(), cfgTy(), tLam("zz", vcTy(), func(zz proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), zz, vv("fs")), g1) }), vv("vc'"), vc2, hvt),
								tCong(chMapTy(), cfgTy(), tLam("zz", chMapTy(), func(zz proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), l2, mkG(vv("gh"), vv("ms"), zz, vv("av"), vv("ps"), vv("na"), vv("obs"))) }), vv("cs'"), cs2, hcw))
						})
					})
				},
				37: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLams([]tBnd{{"bx", bufTy}, {"cx", vcTy()}}, func(w func(string) proof.Term) proof.Term {
						cs := tApp(tC("CoreGo.GlobalState.chans"), vv("g"))
						lh := tApp(tC("CoreGo.LocalState.locals"), vv("l"))
						gh := tApp(tC("CoreGo.GlobalState.heap"), vv("g"))
						vc2 := tApps(tC("CoreGo.vcTick"), tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid"))
						cs2 := tApps(tC("CoreGo.chanWrite"), cs, nat0, tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(true), w("bx"), vc2))
						goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh, tApp(tC("CoreGo.LocalState.defers"), vv("l")), tApp(tC("CoreGo.LocalState.panic"), vv("l")), vc2, tApp(tC("CoreGo.LocalState.frames"), vv("l"))), mkG(gh, tApp(tC("CoreGo.GlobalState.mutexes"), vv("g")), cs2, tApp(tC("CoreGo.GlobalState.atomicVC"), vv("g")), tApp(tC("CoreGo.GlobalState.pending"), vv("g")), tApp(tC("CoreGo.GlobalState.nextAddr"), vv("g")), tApp(tC("CoreGo.GlobalState.obs"), vv("g")))))
						return tLamPrems([]proof.Term{
							tEq(chMapTy(), cs, mkCS1(mkBool(false), w("bx"), w("cx"))),
							tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))),
						}, func(hp []proof.Term) proof.Term {
							eqAddr := valChanInj(vv("addr"), nat0, someInjVal(tApp(tC("CoreGo.Val.chan"), vv("addr")), tApp(tC("CoreGo.Val.chan"), nat0), tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), tApps(tC("CoreGo.evalExpr"), lh, gh, vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0)), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), evalToFn(lh, gh, vv("chE"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), ps[0])), hp[1])))
							cl1 := tEqSubst(chMapTy(), cs, mkCS1(mkBool(false), w("bx"), w("cx")), func(z proof.Term) proof.Term { return tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), z, nat0), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("closeVC")))) },
								tEqSubst(natTy(), vv("addr"), nat0, func(a proof.Term) proof.Term { return tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), cs, a), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("closeVC")))) }, tApps(chLookupToFn, cs, vv("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("closeVC"))), ps[1]), eqAddr), hp[0])
							eqCh := someInjCh(tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), w("bx"), w("cx")), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), vv("buf"), vv("closeVC")), cl1)
							r1 := tAndR(tEq(natTy(), nat2, vv("cap")), tAnd(tEq(boolTy(), mkBool(false), mkBool(true)), tAnd(tEq(bufTy, w("bx"), vv("buf")), tEq(vcTy(), w("cx"), vv("closeVC")))), tApps(chEqInj, nat2, mkBool(false), w("bx"), w("cx"), vv("cap"), mkBool(true), vv("buf"), vv("closeVC"), eqCh))
							return tFalseRec(goal, boolFT(tAndL(tEq(boolTy(), mkBool(false), mkBool(true)), tAnd(tEq(bufTy, w("bx"), vv("buf")), tEq(vcTy(), w("cx"), vv("closeVC"))), r1)))
						})
					})
				},
			}
			return tApps(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.close"), v("chE")), mkLocFree(v("lh"), v("vc"), v("fs")), mkGCh(mkCS1(mkBool(false), v("buf"), v("cvc")), v("na"))), v("c2"), h[1]),
				v("buf"), v("cvc"), tRefl(chMapTy(), mkCS1(mkBool(false), v("buf"), v("cvc"))), h[0])
		})
	e.defInv("P.inv_recvOk",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"vd", natTy()}, {"od", natTy()}, {"chE", exprTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"na", natTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			cs := mkCS1(v("cl"), v("buf"), v("cvc"))
			return []proof.Term{
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), v("lh"), emptyH, v("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.recvOk"), v("vd"), v("od"), v("chE")), mkLocFree(v("lh"), v("vc"), v("fs")), mkGCh(cs, v("na"))), v("c2")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			okBr := tEx(valTy(), tLam("val", valTy(), func(val proof.Term) proof.Term {
				return tEx(vcTy(), tLam("mvc", vcTy(), func(mvc proof.Term) proof.Term {
					return tEx(bufTy, tLam("rest", bufTy, func(rest proof.Term) proof.Term {
						lh2 := tApps(tC("CoreGo.heapWrite"), tApps(tC("CoreGo.heapWrite"), v("lh"), v("vd"), val), v("od"), tApp(tC("CoreGo.Val.bool"), mkBool(true)))
						vc2 := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), v("vc"), mvc), v("tid"))
						return tAnd(tEq(bufTy, v("buf"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), val, mvc), rest)),
							tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lh2, vc2, v("fs")), mkGCh(mkCS1(v("cl"), rest, v("cvc")), v("na")))))
					}))
				}))
			}))
			lhC := tApps(tC("CoreGo.heapWrite"), tApps(tC("CoreGo.heapWrite"), v("lh"), v("vd"), tC("CoreGo.Val.nil")), v("od"), tApp(tC("CoreGo.Val.bool"), mkBool(false)))
			vcC := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), v("vc"), v("cvc")), v("tid"))
			clBr := tAnd(tEq(boolTy(), v("cl"), mkBool(true)),
				tAnd(tEq(bufTy, v("buf"), mkNil(chEntryTy())),
					tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lhC, vcC, v("fs")), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), v("na"))))))
			return tOr(okBr, clBr)
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mkGoal := func(tt, vd, od, lh, ds, pan, vc, fs, gh, ms, cs, av, ps, na, obs, cc2, clx, bx, cx proof.Term) proof.Term {
				okBr := tEx(valTy(), tLam("val", valTy(), func(val proof.Term) proof.Term {
					return tEx(vcTy(), tLam("mvc", vcTy(), func(mvc proof.Term) proof.Term {
						return tEx(bufTy, tLam("rest", bufTy, func(rest proof.Term) proof.Term {
							lh2 := tApps(tC("CoreGo.heapWrite"), tApps(tC("CoreGo.heapWrite"), lh, vd, val), od, tApp(tC("CoreGo.Val.bool"), mkBool(true)))
							vc2 := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), vc, mvc), tt)
							cs2 := tApps(tC("CoreGo.chanWrite"), cs, nat0, tApps(tC("CoreGo.ChanState.mk"), nat2, clx, rest, cx))
							return tAnd(tEq(bufTy, bx, mkCons(chEntryTy(), mkPair(valTy(), vcTy(), val, mvc), rest)),
								tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, ds, pan, vc2, fs), mkG(gh, ms, cs2, av, ps, na, obs))))
						}))
					}))
				}))
				lhC := tApps(tC("CoreGo.heapWrite"), tApps(tC("CoreGo.heapWrite"), lh, vd, tC("CoreGo.Val.nil")), od, tApp(tC("CoreGo.Val.bool"), mkBool(false)))
				vcC := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), vc, cx), tt)
				clBr := tAnd(tEq(boolTy(), clx, mkBool(true)),
					tAnd(tEq(bufTy, bx, mkNil(chEntryTy())),
						tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lhC, ds, pan, vcC, fs), mkG(gh, ms, cs, av, ps, na, obs)))))
				return tOr(okBr, clBr)
			}
			mot := tStepMotStmt(29, func(_, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				lh := tApp(tC("CoreGo.LocalState.locals"), ll)
				ds := tApp(tC("CoreGo.LocalState.defers"), ll)
				pan := tApp(tC("CoreGo.LocalState.panic"), ll)
				vc := tApp(tC("CoreGo.LocalState.vc"), ll)
				fs := tApp(tC("CoreGo.LocalState.frames"), ll)
				gh := tApp(tC("CoreGo.GlobalState.heap"), gg)
				ms := tApp(tC("CoreGo.GlobalState.mutexes"), gg)
				cs := tApp(tC("CoreGo.GlobalState.chans"), gg)
				av := tApp(tC("CoreGo.GlobalState.atomicVC"), gg)
				ps := tApp(tC("CoreGo.GlobalState.pending"), gg)
				na := tApp(tC("CoreGo.GlobalState.nextAddr"), gg)
				obs := tApp(tC("CoreGo.GlobalState.obs"), gg)
				return tPis([]tBnd{{"clx", boolTy()}, {"bx", bufTy}, {"cx", vcTy()}}, func(w func(string) proof.Term) proof.Term {
					return tArr(tEq(chMapTy(), cs, mkCS1(w("clx"), w("bx"), w("cx"))),
						tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, sa[2]), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))),
							mkGoal(tt, sa[0], sa[1], lh, ds, pan, vc, fs, gh, ms, cs, av, ps, na, obs, cc2, w("clx"), w("bx"), w("cx"))))
				})
			})
			hs := map[int]tStepMinorHandler{
				97: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLams([]tBnd{{"clx", boolTy()}, {"bx", bufTy}, {"cx", vcTy()}}, func(w func(string) proof.Term) proof.Term {
						return tLamPrems([]proof.Term{
							tEq(chMapTy(), vv("cs"), mkCS1(w("clx"), w("bx"), w("cx"))),
							tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))),
						}, func(hp []proof.Term) proof.Term {
							eqAddr := valChanInj(vv("addr"), nat0, someInjVal(tApp(tC("CoreGo.Val.chan"), vv("addr")), tApp(tC("CoreGo.Val.chan"), nat0), tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0)), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), evalToFn(vv("lh"), vv("gh"), vv("chE"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), ps[0])), hp[1])))
							consB := mkCons(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), vv("msgVC")), vv("rest"))
							cl1 := tEqSubst(chMapTy(), vv("cs"), mkCS1(w("clx"), w("bx"), w("cx")), func(z proof.Term) proof.Term { return tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), z, nat0), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), consB, vv("closeVC")))) },
								tEqSubst(natTy(), vv("addr"), nat0, func(a proof.Term) proof.Term { return tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), vv("cs"), a), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), consB, vv("closeVC")))) }, tApps(chLookupToFn, vv("cs"), vv("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), consB, vv("closeVC"))), ps[1]), eqAddr), hp[0])
							eqCh := someInjCh(tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), consB, vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), nat2, w("clx"), w("bx"), w("cx")), tEqSymm(optTy(chTy()), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat2, w("clx"), w("bx"), w("cx"))), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), consB, vv("closeVC"))), cl1))
							eqInj := tApps(chEqInj, vv("cap"), vv("closed"), consB, vv("closeVC"), nat2, w("clx"), w("bx"), w("cx"), eqCh)
							cCap := tAndL(tEq(natTy(), vv("cap"), nat2), tAnd(tEq(boolTy(), vv("closed"), w("clx")), tAnd(tEq(bufTy, consB, w("bx")), tEq(vcTy(), vv("closeVC"), w("cx")))), eqInj)
							r1 := tAndR(tEq(natTy(), vv("cap"), nat2), tAnd(tEq(boolTy(), vv("closed"), w("clx")), tAnd(tEq(bufTy, consB, w("bx")), tEq(vcTy(), vv("closeVC"), w("cx")))), eqInj)
							cCl := tAndL(tEq(boolTy(), vv("closed"), w("clx")), tAnd(tEq(bufTy, consB, w("bx")), tEq(vcTy(), vv("closeVC"), w("cx"))), r1)
							r2 := tAndR(tEq(boolTy(), vv("closed"), w("clx")), tAnd(tEq(bufTy, consB, w("bx")), tEq(vcTy(), vv("closeVC"), w("cx"))), r1)
							cBuf := tAndL(tEq(bufTy, consB, w("bx")), tEq(vcTy(), vv("closeVC"), w("cx")), r2)
							cCvc := tAndR(tEq(bufTy, consB, w("bx")), tEq(vcTy(), vv("closeVC"), w("cx")), r2)
							hvj := tEqSymm(vcTy(), tApps(tC("CoreGo.vcJoin"), vv("vc"), vv("msgVC")), vv("vcJ"), tApps(tC("T.vcJoinEq_sound"), vv("vc"), vv("msgVC"), vv("vcJ"), ps[2]))
							vc2 := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), vv("vc"), vv("msgVC")), vv("tid"))
							hvt := tEqTrans(vcTy(), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vcJ"), vv("tid")), vc2,
								tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vcJ"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vcJ"), vv("tid"), vv("vc'"), ps[3])),
								tCong(vcTy(), vcTy(), tLam("zz", vcTy(), func(zz proof.Term) proof.Term { return tApps(tC("CoreGo.vcTick"), zz, vv("tid")) }), vv("vcJ"), tApps(tC("CoreGo.vcJoin"), vv("vc"), vv("msgVC")), hvj))
							hw1 := tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("valDst"), vv("val")), vv("lh1"), hwToFn(vv("lh"), vv("valDst"), vv("val"), vv("lh1"), ps[4]))
							lh2 := tApps(tC("CoreGo.heapWrite"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("valDst"), vv("val")), vv("okDst"), tApp(tC("CoreGo.Val.bool"), mkBool(true)))
							hhw := tEqTrans(heapTy(), vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh1"), vv("okDst"), tApp(tC("CoreGo.Val.bool"), mkBool(true))), lh2,
								tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh1"), vv("okDst"), tApp(tC("CoreGo.Val.bool"), mkBool(true))), vv("lh'"), hwToFn(vv("lh1"), vv("okDst"), tApp(tC("CoreGo.Val.bool"), mkBool(true)), vv("lh'"), ps[5])),
								tCong(heapTy(), heapTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), hh, vv("okDst"), tApp(tC("CoreGo.Val.bool"), mkBool(true))) }), vv("lh1"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("valDst"), vv("val")), hw1))
							eqCh2 := tEqTrans(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), vv("rest"), vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), nat2, vv("closed"), vv("rest"), vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), nat2, w("clx"), vv("rest"), w("cx")),
								tCong(natTy(), chTy(), tLam("cp", natTy(), func(cp proof.Term) proof.Term { return tApps(tC("CoreGo.ChanState.mk"), cp, vv("closed"), vv("rest"), vv("closeVC")) }), vv("cap"), nat2, cCap),
								tEqTrans(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat2, vv("closed"), vv("rest"), vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), nat2, w("clx"), vv("rest"), vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), nat2, w("clx"), vv("rest"), w("cx")),
									tCong(boolTy(), chTy(), tLam("bb", boolTy(), func(bb proof.Term) proof.Term { return tApps(tC("CoreGo.ChanState.mk"), nat2, bb, vv("rest"), vv("closeVC")) }), vv("closed"), w("clx"), cCl),
									tCong(vcTy(), chTy(), tLam("zz", vcTy(), func(zz proof.Term) proof.Term { return tApps(tC("CoreGo.ChanState.mk"), nat2, w("clx"), vv("rest"), zz) }), vv("closeVC"), w("cx"), cCvc)))
							cs2 := tApps(tC("CoreGo.chanWrite"), vv("cs"), nat0, tApps(tC("CoreGo.ChanState.mk"), nat2, w("clx"), vv("rest"), w("cx")))
							hcw := tEqTrans(chMapTy(), vv("cs'"), tApps(tC("CoreGo.chanWrite"), vv("cs"), vv("addr"), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), vv("rest"), vv("closeVC"))), cs2,
								tEqSymm(chMapTy(), tApps(tC("CoreGo.chanWrite"), vv("cs"), vv("addr"), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), vv("rest"), vv("closeVC"))), vv("cs'"), tApps(chWriteToFn, vv("cs"), vv("addr"), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), vv("rest"), vv("closeVC")), vv("cs'"), ps[6])),
								tEqTrans(chMapTy(), tApps(tC("CoreGo.chanWrite"), vv("cs"), vv("addr"), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), vv("rest"), vv("closeVC"))), tApps(tC("CoreGo.chanWrite"), vv("cs"), nat0, tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), vv("rest"), vv("closeVC"))), cs2,
									tCong(natTy(), chMapTy(), tLam("aa", natTy(), func(aa proof.Term) proof.Term { return tApps(tC("CoreGo.chanWrite"), vv("cs"), aa, tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), vv("rest"), vv("closeVC"))) }), vv("addr"), nat0, eqAddr),
									tCong(chTy(), chMapTy(), tLam("cc", chTy(), func(cc proof.Term) proof.Term { return tApps(tC("CoreGo.chanWrite"), vv("cs"), nat0, cc) }), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), vv("closed"), vv("rest"), vv("closeVC")), tApps(tC("CoreGo.ChanState.mk"), nat2, w("clx"), vv("rest"), w("cx")), eqCh2)))
							c1 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs")))
							cM := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs")))
							cN := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs")))
							c2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), cs2, vv("av"), vv("ps"), vv("na"), vv("obs")))
							eqC := tEqTrans(cfgTy(), c1, cM, c2,
								tCong(heapTy(), cfgTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(hh, vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs"))) }), vv("lh'"), lh2, hhw),
								tEqTrans(cfgTy(), cM, cN, c2,
									tCong(vcTy(), cfgTy(), tLam("zz", vcTy(), func(zz proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), zz, vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs'"), vv("av"), vv("ps"), vv("na"), vv("obs"))) }), vv("vc'"), vc2, hvt),
									tCong(chMapTy(), cfgTy(), tLam("zz", chMapTy(), func(zz proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2, vv("ds"), vv("pan"), vc2, vv("fs")), mkG(vv("gh"), vv("ms"), zz, vv("av"), vv("ps"), vv("na"), vv("obs"))) }), vv("cs'"), cs2, hcw)))
							predR := tLam("rest", bufTy, func(rest proof.Term) proof.Term {
								lh2x := tApps(tC("CoreGo.heapWrite"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("valDst"), vv("val")), vv("okDst"), tApp(tC("CoreGo.Val.bool"), mkBool(true)))
								vc2x := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), vv("vc"), vv("msgVC")), vv("tid"))
								cs2x := tApps(tC("CoreGo.chanWrite"), vv("cs"), nat0, tApps(tC("CoreGo.ChanState.mk"), nat2, w("clx"), rest, w("cx")))
								return tAnd(tEq(bufTy, w("bx"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), vv("msgVC")), rest)),
									tEq(cfgTy(), c1, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2x, vv("ds"), vv("pan"), vc2x, vv("fs")), mkG(vv("gh"), vv("ms"), cs2x, vv("av"), vv("ps"), vv("na"), vv("obs")))))
							})
							predM := tLam("mvc", vcTy(), func(mvc proof.Term) proof.Term {
								return tEx(bufTy, tLam("rest", bufTy, func(rest proof.Term) proof.Term {
									lh2x := tApps(tC("CoreGo.heapWrite"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("valDst"), vv("val")), vv("okDst"), tApp(tC("CoreGo.Val.bool"), mkBool(true)))
									vc2x := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), vv("vc"), mvc), vv("tid"))
									cs2x := tApps(tC("CoreGo.chanWrite"), vv("cs"), nat0, tApps(tC("CoreGo.ChanState.mk"), nat2, w("clx"), rest, w("cx")))
									return tAnd(tEq(bufTy, w("bx"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), vv("val"), mvc), rest)),
										tEq(cfgTy(), c1, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2x, vv("ds"), vv("pan"), vc2x, vv("fs")), mkG(vv("gh"), vv("ms"), cs2x, vv("av"), vv("ps"), vv("na"), vv("obs")))))
								}))
							})
							predV := tLam("val", valTy(), func(val proof.Term) proof.Term {
								return tEx(vcTy(), tLam("mvc", vcTy(), func(mvc proof.Term) proof.Term {
									return tEx(bufTy, tLam("rest", bufTy, func(rest proof.Term) proof.Term {
										lh2x := tApps(tC("CoreGo.heapWrite"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("valDst"), val), vv("okDst"), tApp(tC("CoreGo.Val.bool"), mkBool(true)))
										vc2x := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), vv("vc"), mvc), vv("tid"))
										cs2x := tApps(tC("CoreGo.chanWrite"), vv("cs"), nat0, tApps(tC("CoreGo.ChanState.mk"), nat2, w("clx"), rest, w("cx")))
										return tAnd(tEq(bufTy, w("bx"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), val, mvc), rest)),
											tEq(cfgTy(), c1, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2x, vv("ds"), vv("pan"), vc2x, vv("fs")), mkG(vv("gh"), vv("ms"), cs2x, vv("av"), vv("ps"), vv("na"), vv("obs")))))
									}))
								}))
							})
							wOk := tExI(valTy(), predV, vv("val"), tExI(vcTy(), predM, vv("msgVC"), tExI(bufTy, predR, vv("rest"),
								tAndI(tEq(bufTy, w("bx"), consB), tEq(cfgTy(), c1, c2), tEqSymm(bufTy, consB, w("bx"), cBuf), eqC))))
							lhC := tApps(tC("CoreGo.heapWrite"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("valDst"), tC("CoreGo.Val.nil")), vv("okDst"), tApp(tC("CoreGo.Val.bool"), mkBool(false)))
							vcC := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), vv("vc"), w("cx")), vv("tid"))
							clBr := tAnd(tEq(boolTy(), w("clx"), mkBool(true)), tAnd(tEq(bufTy, w("bx"), mkNil(chEntryTy())), tEq(cfgTy(), c1, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lhC, vv("ds"), vv("pan"), vcC, vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))))))
							return tOrInl(tEx(valTy(), predV), clBr, wOk)
						})
					})
				},
				98: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLams([]tBnd{{"clx", boolTy()}, {"bx", bufTy}, {"cx", vcTy()}}, func(w func(string) proof.Term) proof.Term {
						return tLamPrems([]proof.Term{
							tEq(chMapTy(), vv("cs"), mkCS1(w("clx"), w("bx"), w("cx"))),
							tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))),
						}, func(hp []proof.Term) proof.Term {
							eqAddr := valChanInj(vv("addr"), nat0, someInjVal(tApp(tC("CoreGo.Val.chan"), vv("addr")), tApp(tC("CoreGo.Val.chan"), nat0), tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0)), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("chE")), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), evalToFn(vv("lh"), vv("gh"), vv("chE"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), vv("addr"))), ps[0])), hp[1])))
							cl1 := tEqSubst(chMapTy(), vv("cs"), mkCS1(w("clx"), w("bx"), w("cx")), func(z proof.Term) proof.Term { return tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), z, nat0), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), mkNil(chEntryTy()), vv("closeVC")))) },
								tEqSubst(natTy(), vv("addr"), nat0, func(a proof.Term) proof.Term { return tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), vv("cs"), a), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), mkNil(chEntryTy()), vv("closeVC")))) }, tApps(chLookupToFn, vv("cs"), vv("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), mkNil(chEntryTy()), vv("closeVC"))), ps[1]), eqAddr), hp[0])
							eqCh := someInjCh(tApps(tC("CoreGo.ChanState.mk"), nat2, w("clx"), w("bx"), w("cx")), tApps(tC("CoreGo.ChanState.mk"), vv("cap"), mkBool(true), mkNil(chEntryTy()), vv("closeVC")), cl1)
							eqInj := tApps(chEqInj, nat2, w("clx"), w("bx"), w("cx"), vv("cap"), mkBool(true), mkNil(chEntryTy()), vv("closeVC"), eqCh)
							r1 := tAndR(tEq(natTy(), nat2, vv("cap")), tAnd(tEq(boolTy(), w("clx"), mkBool(true)), tAnd(tEq(bufTy, w("bx"), mkNil(chEntryTy())), tEq(vcTy(), w("cx"), vv("closeVC")))), eqInj)
							cCl := tAndL(tEq(boolTy(), w("clx"), mkBool(true)), tAnd(tEq(bufTy, w("bx"), mkNil(chEntryTy())), tEq(vcTy(), w("cx"), vv("closeVC"))), r1)
							r2 := tAndR(tEq(boolTy(), w("clx"), mkBool(true)), tAnd(tEq(bufTy, w("bx"), mkNil(chEntryTy())), tEq(vcTy(), w("cx"), vv("closeVC"))), r1)
							cBuf := tAndL(tEq(bufTy, w("bx"), mkNil(chEntryTy())), tEq(vcTy(), w("cx"), vv("closeVC")), r2)
							cCvc := tAndR(tEq(bufTy, w("bx"), mkNil(chEntryTy())), tEq(vcTy(), w("cx"), vv("closeVC")), r2)
							hvj := tEqTrans(vcTy(), vv("vcJ"), tApps(tC("CoreGo.vcJoin"), vv("vc"), vv("closeVC")), tApps(tC("CoreGo.vcJoin"), vv("vc"), w("cx")),
								tEqSymm(vcTy(), tApps(tC("CoreGo.vcJoin"), vv("vc"), vv("closeVC")), vv("vcJ"), tApps(tC("T.vcJoinEq_sound"), vv("vc"), vv("closeVC"), vv("vcJ"), ps[2])),
								tCong(vcTy(), vcTy(), tLam("zz", vcTy(), func(zz proof.Term) proof.Term { return tApps(tC("CoreGo.vcJoin"), vv("vc"), zz) }), vv("closeVC"), w("cx"), tEqSymm(vcTy(), w("cx"), vv("closeVC"), cCvc)))
							vcC := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), vv("vc"), w("cx")), vv("tid"))
							hvt := tEqTrans(vcTy(), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vcJ"), vv("tid")), vcC,
								tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vcJ"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vcJ"), vv("tid"), vv("vc'"), ps[3])),
								tCong(vcTy(), vcTy(), tLam("zz", vcTy(), func(zz proof.Term) proof.Term { return tApps(tC("CoreGo.vcTick"), zz, vv("tid")) }), vv("vcJ"), tApps(tC("CoreGo.vcJoin"), vv("vc"), w("cx")), hvj))
							hw1 := tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("valDst"), tC("CoreGo.Val.nil")), vv("lh1"), hwToFn(vv("lh"), vv("valDst"), tC("CoreGo.Val.nil"), vv("lh1"), ps[4]))
							lhC := tApps(tC("CoreGo.heapWrite"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("valDst"), tC("CoreGo.Val.nil")), vv("okDst"), tApp(tC("CoreGo.Val.bool"), mkBool(false)))
							hhw := tEqTrans(heapTy(), vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh1"), vv("okDst"), tApp(tC("CoreGo.Val.bool"), mkBool(false))), lhC,
								tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh1"), vv("okDst"), tApp(tC("CoreGo.Val.bool"), mkBool(false))), vv("lh'"), hwToFn(vv("lh1"), vv("okDst"), tApp(tC("CoreGo.Val.bool"), mkBool(false)), vv("lh'"), ps[5])),
								tCong(heapTy(), heapTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), hh, vv("okDst"), tApp(tC("CoreGo.Val.bool"), mkBool(false))) }), vv("lh1"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("valDst"), tC("CoreGo.Val.nil")), hw1))
							g0 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
							c1 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), g0)
							cM := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lhC, vv("ds"), vv("pan"), vv("vc'"), vv("fs")), g0)
							c2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lhC, vv("ds"), vv("pan"), vcC, vv("fs")), g0)
							eqC := tEqTrans(cfgTy(), c1, cM, c2,
								tCong(heapTy(), cfgTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(hh, vv("ds"), vv("pan"), vv("vc'"), vv("fs")), g0) }), vv("lh'"), lhC, hhw),
								tCong(vcTy(), cfgTy(), tLam("zz", vcTy(), func(zz proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lhC, vv("ds"), vv("pan"), zz, vv("fs")), g0) }), vv("vc'"), vcC, hvt))
							okBr := tEx(valTy(), tLam("val", valTy(), func(val proof.Term) proof.Term {
								return tEx(vcTy(), tLam("mvc", vcTy(), func(mvc proof.Term) proof.Term {
									return tEx(bufTy, tLam("rest", bufTy, func(rest proof.Term) proof.Term {
										lh2x := tApps(tC("CoreGo.heapWrite"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("valDst"), val), vv("okDst"), tApp(tC("CoreGo.Val.bool"), mkBool(true)))
										vc2x := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), vv("vc"), mvc), vv("tid"))
										cs2x := tApps(tC("CoreGo.chanWrite"), vv("cs"), nat0, tApps(tC("CoreGo.ChanState.mk"), nat2, w("clx"), rest, w("cx")))
										return tAnd(tEq(bufTy, w("bx"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), val, mvc), rest)),
											tEq(cfgTy(), c1, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(lh2x, vv("ds"), vv("pan"), vc2x, vv("fs")), mkG(vv("gh"), vv("ms"), cs2x, vv("av"), vv("ps"), vv("na"), vv("obs")))))
									}))
								}))
							}))
							clBr := tAnd(tEq(boolTy(), w("clx"), mkBool(true)), tAnd(tEq(bufTy, w("bx"), mkNil(chEntryTy())), tEq(cfgTy(), c1, c2)))
							return tOrInr(okBr, clBr, tAndI(tEq(boolTy(), w("clx"), mkBool(true)), tAnd(tEq(bufTy, w("bx"), mkNil(chEntryTy())), tEq(cfgTy(), c1, c2)), cCl, tAndI(tEq(bufTy, w("bx"), mkNil(chEntryTy())), tEq(cfgTy(), c1, c2), cBuf, eqC)))
						})
					})
				},
			}
			return tApps(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.recvOk"), v("vd"), v("od"), v("chE")), mkLocFree(v("lh"), v("vc"), v("fs")), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), v("na"))), v("c2"), h[1]),
				v("cl"), v("buf"), v("cvc"), tRefl(chMapTy(), mkCS1(v("cl"), v("buf"), v("cvc"))), h[0])
		})

	// Helper: invert GoMatch on concrete stmt (either impossible or yields exact fid, args, sp)
	var noGoMatch func(s, fidT, argsT, spT, hg proof.Term) proof.Term
	noGoMatch = func(s, fidT, argsT, spT, hg proof.Term) proof.Term {
		stag := stmtTagOf(s)
		hd, as := tUnfold(s)
		nm, _ := tConstName(hd)
		mot := tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
			return tLam("fx", natTy(), func(fx proof.Term) proof.Term {
				return tLam("ax", listTy(exprTy()), func(ax proof.Term) proof.Term {
					return tLam("spx", stmtTy(), func(spx proof.Term) proof.Term {
						return tLam("_", tApps(tC("CoreGo.GoMatch"), sx, fx, ax, spx), func(proof.Term) proof.Term {
							return tArr(tEq(stmtTy(), sx, s), tFalse())
						})
					})
				})
			})
		})
		sNe := func(o, he proof.Term) proof.Term {
			pred := func(x proof.Term) proof.Term {
				return tStmtMatchProp(tFalse(), map[int]func([]proof.Term) proof.Term{stag: func([]proof.Term) proof.Term { return tTrue() }}, x)
			}
			return tEqSubst(stmtTy(), s, o, pred, tTrueIntro(), tEqSymm(stmtTy(), o, s, he))
		}
		sArg := func(o, he proof.Term, idx int) proof.Term {
			get := func(x proof.Term) proof.Term {
				return tApps(tC("CoreGo.Stmt.rec", tL1), tLam("_", stmtTy(), func(proof.Term) proof.Term { return stmtTy() }),
					// dummy via stmtRec0 helper below
					as[idx], x)
			}
			_ = get
			return he
		}
		_ = sArg
		stmtProj := func(tag int, idx int, dflt proof.Term) func(proof.Term) proof.Term {
			return func(x proof.Term) proof.Term {
				return tStmtCasesType(x, func(proof.Term) proof.Term { return stmtTy() }, func(c int, _ proof.Term, ca []proof.Term) proof.Term {
					if c == tag {
						return ca[idx]
					}
					return dflt
				})
			}
		}
		bStmt := tLams([]tBnd{{"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
			return tLam("he", tEq(stmtTy(), tApps(tC("CoreGo.Stmt.go"), w("fid"), w("args")), s), func(he proof.Term) proof.Term {
				return sNe(tApps(tC("CoreGo.Stmt.go"), w("fid"), w("args")), he)
			})
		})
		bSeq := tLams([]tBnd{{"s1", stmtTy()}, {"s1'", stmtTy()}, {"s2", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(tC("CoreGo.GoMatch"), w("s1"), w("fid"), w("args"), w("s1'")),
				tArr(tEq(stmtTy(), w("s1"), s), tFalse()),
				tEq(stmtTy(), tApps(tC("CoreGo.Stmt.seq"), w("s1"), w("s2")), s),
			}, func(hp []proof.Term) proof.Term {
				if nm != "CoreGo.Stmt.seq" {
					return sNe(tApps(tC("CoreGo.Stmt.seq"), w("s1"), w("s2")), hp[2])
				}
				proj := stmtProj(4, 0, as[0])
				eq1 := tEqSymm(stmtTy(), as[0], w("s1"), tEqSubst(stmtTy(), s, tApps(tC("CoreGo.Stmt.seq"), w("s1"), w("s2")), func(z proof.Term) proof.Term { return tEq(stmtTy(), as[0], proj(z)) }, tRefl(stmtTy(), as[0]), tEqSymm(stmtTy(), tApps(tC("CoreGo.Stmt.seq"), w("s1"), w("s2")), s, hp[2])))
				return noGoMatch(as[0], w("fid"), w("args"), w("s1'"), tEqSubst(stmtTy(), w("s1"), as[0], func(z proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), z, w("fid"), w("args"), w("s1'")) }, hp[0], eq1))
			})
		})
		bCR := tLams([]tBnd{{"dsts", listTy(natTy())}, {"b", stmtTy()}, {"b'", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(tC("CoreGo.GoMatch"), w("b"), w("fid"), w("args"), w("b'")),
				tArr(tEq(stmtTy(), w("b"), s), tFalse()),
				tEq(stmtTy(), tApps(tC("CoreGo.Stmt.callRun"), w("dsts"), w("b")), s),
			}, func(hp []proof.Term) proof.Term {
				if nm != "CoreGo.Stmt.callRun" {
					return sNe(tApps(tC("CoreGo.Stmt.callRun"), w("dsts"), w("b")), hp[2])
				}
				proj := stmtProj(27, 1, as[1])
				eq1 := tEqSymm(stmtTy(), as[1], w("b"), tEqSubst(stmtTy(), s, tApps(tC("CoreGo.Stmt.callRun"), w("dsts"), w("b")), func(z proof.Term) proof.Term { return tEq(stmtTy(), as[1], proj(z)) }, tRefl(stmtTy(), as[1]), tEqSymm(stmtTy(), tApps(tC("CoreGo.Stmt.callRun"), w("dsts"), w("b")), s, hp[2])))
				return noGoMatch(as[1], w("fid"), w("args"), w("b'"), tEqSubst(stmtTy(), w("b"), as[1], func(z proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), z, w("fid"), w("args"), w("b'")) }, hp[0], eq1))
			})
		})
		bFR := tLams([]tBnd{{"c", optTy(exprTy())}, {"b", stmtTy()}, {"cur", stmtTy()}, {"cur'", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(tC("CoreGo.GoMatch"), w("cur"), w("fid"), w("args"), w("cur'")),
				tArr(tEq(stmtTy(), w("cur"), s), tFalse()),
				tEq(stmtTy(), tApps(tC("CoreGo.Stmt.forRun"), w("c"), w("b"), w("cur")), s),
			}, func(hp []proof.Term) proof.Term {
				if nm != "CoreGo.Stmt.forRun" {
					return sNe(tApps(tC("CoreGo.Stmt.forRun"), w("c"), w("b"), w("cur")), hp[2])
				}
				proj := stmtProj(28, 2, as[2])
				eq1 := tEqSymm(stmtTy(), as[2], w("cur"), tEqSubst(stmtTy(), s, tApps(tC("CoreGo.Stmt.forRun"), w("c"), w("b"), w("cur")), func(z proof.Term) proof.Term { return tEq(stmtTy(), as[2], proj(z)) }, tRefl(stmtTy(), as[2]), tEqSymm(stmtTy(), tApps(tC("CoreGo.Stmt.forRun"), w("c"), w("b"), w("cur")), s, hp[2])))
				return noGoMatch(as[2], w("fid"), w("args"), w("cur'"), tEqSubst(stmtTy(), w("cur"), as[2], func(z proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), z, w("fid"), w("args"), w("cur'")) }, hp[0], eq1))
			})
		})
		return tApps(tC("CoreGo.GoMatch.rec"), mot, bStmt, bSeq, bCR, bFR, s, fidT, argsT, spT, hg, tRefl(stmtTy(), s))
	}
	var invGoMatch func(s, fidT, argsT, spT, hg proof.Term) (proof.Term, proof.Term, proof.Term, proof.Term)
	invGoMatch = func(s, fidT, argsT, spT, hg proof.Term) (proof.Term, proof.Term, proof.Term, proof.Term) {
		hd, as := tUnfold(s)
		nm, _ := tConstName(hd)
		stmtProj := func(tag int, idx int, dflt proof.Term) func(proof.Term) proof.Term {
			return func(x proof.Term) proof.Term {
				return tStmtCasesType(x, func(proof.Term) proof.Term { return stmtTy() }, func(c int, _ proof.Term, ca []proof.Term) proof.Term {
					if c == tag {
						return ca[idx]
					}
					return dflt
				})
			}
		}
		if nm == "CoreGo.Stmt.go" {
			eqF := tEq(natTy(), fidT, as[0])
			eqA := tEq(listTy(exprTy()), argsT, as[1])
			eqS := tEq(stmtTy(), spT, tC("CoreGo.Stmt.skip"))
			goal := tAnd(eqF, tAnd(eqA, eqS))
			mot := tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
				return tLam("fx", natTy(), func(fx proof.Term) proof.Term {
					return tLam("ax", listTy(exprTy()), func(ax proof.Term) proof.Term {
						return tLam("spx", stmtTy(), func(spx proof.Term) proof.Term {
							return tLam("_", tApps(tC("CoreGo.GoMatch"), sx, fx, ax, spx), func(proof.Term) proof.Term {
								return tArr(tEq(stmtTy(), sx, s), tAnd(tEq(natTy(), fx, as[0]), tAnd(tEq(listTy(exprTy()), ax, as[1]), tEq(stmtTy(), spx, tC("CoreGo.Stmt.skip")))))
							})
						})
					})
				})
			})
			sNe := func(o, he proof.Term) proof.Term {
				pred := func(x proof.Term) proof.Term {
					return tStmtMatchProp(tFalse(), map[int]func([]proof.Term) proof.Term{12: func([]proof.Term) proof.Term { return tTrue() }}, x)
				}
				return tEqSubst(stmtTy(), s, o, pred, tTrueIntro(), tEqSymm(stmtTy(), o, s, he))
			}
			bStmt := tLams([]tBnd{{"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
				return tLam("he", tEq(stmtTy(), tApps(tC("CoreGo.Stmt.go"), w("fid"), w("args")), s), func(he proof.Term) proof.Term {
					projF := func(x proof.Term) proof.Term {
						return tStmtCasesType(x, func(proof.Term) proof.Term { return natTy() }, func(c int, _ proof.Term, ca []proof.Term) proof.Term {
							if c == 12 {
								return ca[0]
							}
							return as[0]
						})
					}
					projA := func(x proof.Term) proof.Term {
						return tStmtCasesType(x, func(proof.Term) proof.Term { return listTy(exprTy()) }, func(c int, _ proof.Term, ca []proof.Term) proof.Term {
							if c == 12 {
								return ca[1]
							}
							return as[1]
						})
					}
					hf := tEqSymm(natTy(), as[0], w("fid"), tEqSubst(stmtTy(), s, tApps(tC("CoreGo.Stmt.go"), w("fid"), w("args")), func(z proof.Term) proof.Term { return tEq(natTy(), as[0], projF(z)) }, tRefl(natTy(), as[0]), tEqSymm(stmtTy(), tApps(tC("CoreGo.Stmt.go"), w("fid"), w("args")), s, he)))
					ha := tEqSymm(listTy(exprTy()), as[1], w("args"), tEqSubst(stmtTy(), s, tApps(tC("CoreGo.Stmt.go"), w("fid"), w("args")), func(z proof.Term) proof.Term { return tEq(listTy(exprTy()), as[1], projA(z)) }, tRefl(listTy(exprTy()), as[1]), tEqSymm(stmtTy(), tApps(tC("CoreGo.Stmt.go"), w("fid"), w("args")), s, he)))
					return tAndI(tEq(natTy(), w("fid"), as[0]), tAnd(tEq(listTy(exprTy()), w("args"), as[1]), tEq(stmtTy(), tC("CoreGo.Stmt.skip"), tC("CoreGo.Stmt.skip"))), hf,
						tAndI(tEq(listTy(exprTy()), w("args"), as[1]), tEq(stmtTy(), tC("CoreGo.Stmt.skip"), tC("CoreGo.Stmt.skip")), ha, tRefl(stmtTy(), tC("CoreGo.Stmt.skip"))))
				})
			})
			bSeq := tLams([]tBnd{{"s1", stmtTy()}, {"s1'", stmtTy()}, {"s2", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
				return tLamPrems([]proof.Term{
					tApps(tC("CoreGo.GoMatch"), w("s1"), w("fid"), w("args"), w("s1'")),
					tArr(tEq(stmtTy(), w("s1"), s), tAnd(tEq(natTy(), w("fid"), as[0]), tAnd(tEq(listTy(exprTy()), w("args"), as[1]), tEq(stmtTy(), w("s1'"), tC("CoreGo.Stmt.skip"))))),
					tEq(stmtTy(), tApps(tC("CoreGo.Stmt.seq"), w("s1"), w("s2")), s),
				}, func(hp []proof.Term) proof.Term {
					return tFalseRec(tAnd(tEq(natTy(), w("fid"), as[0]), tAnd(tEq(listTy(exprTy()), w("args"), as[1]), tEq(stmtTy(), tApps(tC("CoreGo.Stmt.seq"), w("s1'"), w("s2")), tC("CoreGo.Stmt.skip")))), sNe(tApps(tC("CoreGo.Stmt.seq"), w("s1"), w("s2")), hp[2]))
				})
			})
			bCR := tLams([]tBnd{{"dsts", listTy(natTy())}, {"b", stmtTy()}, {"b'", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
				return tLamPrems([]proof.Term{
					tApps(tC("CoreGo.GoMatch"), w("b"), w("fid"), w("args"), w("b'")),
					tArr(tEq(stmtTy(), w("b"), s), tAnd(tEq(natTy(), w("fid"), as[0]), tAnd(tEq(listTy(exprTy()), w("args"), as[1]), tEq(stmtTy(), w("b'"), tC("CoreGo.Stmt.skip"))))),
					tEq(stmtTy(), tApps(tC("CoreGo.Stmt.callRun"), w("dsts"), w("b")), s),
				}, func(hp []proof.Term) proof.Term {
					return tFalseRec(tAnd(tEq(natTy(), w("fid"), as[0]), tAnd(tEq(listTy(exprTy()), w("args"), as[1]), tEq(stmtTy(), tApps(tC("CoreGo.Stmt.callRun"), w("dsts"), w("b'")), tC("CoreGo.Stmt.skip")))), sNe(tApps(tC("CoreGo.Stmt.callRun"), w("dsts"), w("b")), hp[2]))
				})
			})
			bFR := tLams([]tBnd{{"c", optTy(exprTy())}, {"b", stmtTy()}, {"cur", stmtTy()}, {"cur'", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
				return tLamPrems([]proof.Term{
					tApps(tC("CoreGo.GoMatch"), w("cur"), w("fid"), w("args"), w("cur'")),
					tArr(tEq(stmtTy(), w("cur"), s), tAnd(tEq(natTy(), w("fid"), as[0]), tAnd(tEq(listTy(exprTy()), w("args"), as[1]), tEq(stmtTy(), w("cur'"), tC("CoreGo.Stmt.skip"))))),
					tEq(stmtTy(), tApps(tC("CoreGo.Stmt.forRun"), w("c"), w("b"), w("cur")), s),
				}, func(hp []proof.Term) proof.Term {
					return tFalseRec(tAnd(tEq(natTy(), w("fid"), as[0]), tAnd(tEq(listTy(exprTy()), w("args"), as[1]), tEq(stmtTy(), tApps(tC("CoreGo.Stmt.forRun"), w("c"), w("b"), w("cur'")), tC("CoreGo.Stmt.skip")))), sNe(tApps(tC("CoreGo.Stmt.forRun"), w("c"), w("b"), w("cur")), hp[2]))
				})
			})
			res := tApps(tC("CoreGo.GoMatch.rec"), mot, bStmt, bSeq, bCR, bFR, s, fidT, argsT, spT, hg, tRefl(stmtTy(), s))
			_ = goal
			return as[0], as[1], tC("CoreGo.Stmt.skip"), res
		}
		if nm == "CoreGo.Stmt.seq" || nm == "CoreGo.Stmt.callRun" {
			// For seq(s1,s2) or callRun(dsts,b), wrap recursively using a GoMatch.rec
			var subIdx, tag int
			if nm == "CoreGo.Stmt.seq" {
				subIdx, tag = 0, 4
			} else {
				subIdx, tag = 1, 27
			}
			innerF, innerA, innerSP, _ := invGoMatch(as[subIdx], fidT, argsT, spT, hg) // only to compute concrete targets
			_ = innerF
			var targetSP proof.Term
			if nm == "CoreGo.Stmt.seq" {
				targetSP = tApps(tC("CoreGo.Stmt.seq"), innerSP, as[1])
			} else {
				targetSP = tApps(tC("CoreGo.Stmt.callRun"), as[0], innerSP)
			}
			mot := tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
				return tLam("fx", natTy(), func(fx proof.Term) proof.Term {
					return tLam("ax", listTy(exprTy()), func(ax proof.Term) proof.Term {
						return tLam("spx", stmtTy(), func(spx proof.Term) proof.Term {
							return tLam("_", tApps(tC("CoreGo.GoMatch"), sx, fx, ax, spx), func(proof.Term) proof.Term {
								return tArr(tEq(stmtTy(), sx, s), tAnd(tEq(natTy(), fx, innerF), tAnd(tEq(listTy(exprTy()), ax, innerA), tEq(stmtTy(), spx, targetSP))))
							})
						})
					})
				})
			})
			sNe := func(o, he proof.Term) proof.Term {
				pred := func(x proof.Term) proof.Term {
					return tStmtMatchProp(tFalse(), map[int]func([]proof.Term) proof.Term{tag: func([]proof.Term) proof.Term { return tTrue() }}, x)
				}
				return tEqSubst(stmtTy(), s, o, pred, tTrueIntro(), tEqSymm(stmtTy(), o, s, he))
			}
			bStmt := tLams([]tBnd{{"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
				return tLam("he", tEq(stmtTy(), tApps(tC("CoreGo.Stmt.go"), w("fid"), w("args")), s), func(he proof.Term) proof.Term {
					return tFalseRec(tAnd(tEq(natTy(), w("fid"), innerF), tAnd(tEq(listTy(exprTy()), w("args"), innerA), tEq(stmtTy(), tC("CoreGo.Stmt.skip"), targetSP))), sNe(tApps(tC("CoreGo.Stmt.go"), w("fid"), w("args")), he))
				})
			})
			bSeq := tLams([]tBnd{{"s1", stmtTy()}, {"s1'", stmtTy()}, {"s2", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
				return tLamPrems([]proof.Term{
					tApps(tC("CoreGo.GoMatch"), w("s1"), w("fid"), w("args"), w("s1'")),
					tArr(tEq(stmtTy(), w("s1"), s), tAnd(tEq(natTy(), w("fid"), innerF), tAnd(tEq(listTy(exprTy()), w("args"), innerA), tEq(stmtTy(), w("s1'"), targetSP)))),
					tEq(stmtTy(), tApps(tC("CoreGo.Stmt.seq"), w("s1"), w("s2")), s),
				}, func(hp []proof.Term) proof.Term {
					if nm != "CoreGo.Stmt.seq" {
						return tFalseRec(tAnd(tEq(natTy(), w("fid"), innerF), tAnd(tEq(listTy(exprTy()), w("args"), innerA), tEq(stmtTy(), tApps(tC("CoreGo.Stmt.seq"), w("s1'"), w("s2")), targetSP))), sNe(tApps(tC("CoreGo.Stmt.seq"), w("s1"), w("s2")), hp[2]))
					}
					p0 := stmtProj(4, 0, as[0])
					p1 := stmtProj(4, 1, as[1])
					eq1 := tEqSymm(stmtTy(), as[0], w("s1"), tEqSubst(stmtTy(), s, tApps(tC("CoreGo.Stmt.seq"), w("s1"), w("s2")), func(z proof.Term) proof.Term { return tEq(stmtTy(), as[0], p0(z)) }, tRefl(stmtTy(), as[0]), tEqSymm(stmtTy(), tApps(tC("CoreGo.Stmt.seq"), w("s1"), w("s2")), s, hp[2])))
					eq2 := tEqSymm(stmtTy(), as[1], w("s2"), tEqSubst(stmtTy(), s, tApps(tC("CoreGo.Stmt.seq"), w("s1"), w("s2")), func(z proof.Term) proof.Term { return tEq(stmtTy(), as[1], p1(z)) }, tRefl(stmtTy(), as[1]), tEqSymm(stmtTy(), tApps(tC("CoreGo.Stmt.seq"), w("s1"), w("s2")), s, hp[2])))
					_, _, _, sub := invGoMatch(as[0], w("fid"), w("args"), w("s1'"), tEqSubst(stmtTy(), w("s1"), as[0], func(z proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), z, w("fid"), w("args"), w("s1'")) }, hp[0], eq1))
					eqF := tAndL(tEq(natTy(), w("fid"), innerF), tAnd(tEq(listTy(exprTy()), w("args"), innerA), tEq(stmtTy(), w("s1'"), innerSP)), sub)
					r1 := tAndR(tEq(natTy(), w("fid"), innerF), tAnd(tEq(listTy(exprTy()), w("args"), innerA), tEq(stmtTy(), w("s1'"), innerSP)), sub)
					eqA := tAndL(tEq(listTy(exprTy()), w("args"), innerA), tEq(stmtTy(), w("s1'"), innerSP), r1)
					eqSP1 := tAndR(tEq(listTy(exprTy()), w("args"), innerA), tEq(stmtTy(), w("s1'"), innerSP), r1)
					eqSP := tEqTrans(stmtTy(), tApps(tC("CoreGo.Stmt.seq"), w("s1'"), w("s2")), tApps(tC("CoreGo.Stmt.seq"), innerSP, w("s2")), targetSP,
						tCong(stmtTy(), stmtTy(), tLam("zz", stmtTy(), func(zz proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.seq"), zz, w("s2")) }), w("s1'"), innerSP, eqSP1),
						tCong(stmtTy(), stmtTy(), tLam("zz", stmtTy(), func(zz proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.seq"), innerSP, zz) }), w("s2"), as[1], eq2))
					return tAndI(tEq(natTy(), w("fid"), innerF), tAnd(tEq(listTy(exprTy()), w("args"), innerA), tEq(stmtTy(), tApps(tC("CoreGo.Stmt.seq"), w("s1'"), w("s2")), targetSP)), eqF,
						tAndI(tEq(listTy(exprTy()), w("args"), innerA), tEq(stmtTy(), tApps(tC("CoreGo.Stmt.seq"), w("s1'"), w("s2")), targetSP), eqA, eqSP))
				})
			})
			bCR := tLams([]tBnd{{"dsts", listTy(natTy())}, {"b", stmtTy()}, {"b'", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
				return tLamPrems([]proof.Term{
					tApps(tC("CoreGo.GoMatch"), w("b"), w("fid"), w("args"), w("b'")),
					tArr(tEq(stmtTy(), w("b"), s), tAnd(tEq(natTy(), w("fid"), innerF), tAnd(tEq(listTy(exprTy()), w("args"), innerA), tEq(stmtTy(), w("b'"), targetSP)))),
					tEq(stmtTy(), tApps(tC("CoreGo.Stmt.callRun"), w("dsts"), w("b")), s),
				}, func(hp []proof.Term) proof.Term {
					if nm != "CoreGo.Stmt.callRun" {
						return tFalseRec(tAnd(tEq(natTy(), w("fid"), innerF), tAnd(tEq(listTy(exprTy()), w("args"), innerA), tEq(stmtTy(), tApps(tC("CoreGo.Stmt.callRun"), w("dsts"), w("b'")), targetSP))), sNe(tApps(tC("CoreGo.Stmt.callRun"), w("dsts"), w("b")), hp[2]))
					}
					p0 := func(x proof.Term) proof.Term {
						return tStmtCasesType(x, func(proof.Term) proof.Term { return listTy(natTy()) }, func(c int, _ proof.Term, ca []proof.Term) proof.Term {
							if c == 27 {
								return ca[0]
							}
							return as[0]
						})
					}
					p1 := stmtProj(27, 1, as[1])
					eq0 := tEqSymm(listTy(natTy()), as[0], w("dsts"), tEqSubst(stmtTy(), s, tApps(tC("CoreGo.Stmt.callRun"), w("dsts"), w("b")), func(z proof.Term) proof.Term { return tEq(listTy(natTy()), as[0], p0(z)) }, tRefl(listTy(natTy()), as[0]), tEqSymm(stmtTy(), tApps(tC("CoreGo.Stmt.callRun"), w("dsts"), w("b")), s, hp[2])))
					eq1 := tEqSymm(stmtTy(), as[1], w("b"), tEqSubst(stmtTy(), s, tApps(tC("CoreGo.Stmt.callRun"), w("dsts"), w("b")), func(z proof.Term) proof.Term { return tEq(stmtTy(), as[1], p1(z)) }, tRefl(stmtTy(), as[1]), tEqSymm(stmtTy(), tApps(tC("CoreGo.Stmt.callRun"), w("dsts"), w("b")), s, hp[2])))
					_, _, _, sub := invGoMatch(as[1], w("fid"), w("args"), w("b'"), tEqSubst(stmtTy(), w("b"), as[1], func(z proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), z, w("fid"), w("args"), w("b'")) }, hp[0], eq1))
					eqF := tAndL(tEq(natTy(), w("fid"), innerF), tAnd(tEq(listTy(exprTy()), w("args"), innerA), tEq(stmtTy(), w("b'"), innerSP)), sub)
					r1 := tAndR(tEq(natTy(), w("fid"), innerF), tAnd(tEq(listTy(exprTy()), w("args"), innerA), tEq(stmtTy(), w("b'"), innerSP)), sub)
					eqA := tAndL(tEq(listTy(exprTy()), w("args"), innerA), tEq(stmtTy(), w("b'"), innerSP), r1)
					eqSP1 := tAndR(tEq(listTy(exprTy()), w("args"), innerA), tEq(stmtTy(), w("b'"), innerSP), r1)
					eqSP := tEqTrans(stmtTy(), tApps(tC("CoreGo.Stmt.callRun"), w("dsts"), w("b'")), tApps(tC("CoreGo.Stmt.callRun"), as[0], w("b'")), targetSP,
						tCong(listTy(natTy()), stmtTy(), tLam("zz", listTy(natTy()), func(zz proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.callRun"), zz, w("b'")) }), w("dsts"), as[0], eq0),
						tCong(stmtTy(), stmtTy(), tLam("zz", stmtTy(), func(zz proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.callRun"), as[0], zz) }), w("b'"), innerSP, eqSP1))
					return tAndI(tEq(natTy(), w("fid"), innerF), tAnd(tEq(listTy(exprTy()), w("args"), innerA), tEq(stmtTy(), tApps(tC("CoreGo.Stmt.callRun"), w("dsts"), w("b'")), targetSP)), eqF,
						tAndI(tEq(listTy(exprTy()), w("args"), innerA), tEq(stmtTy(), tApps(tC("CoreGo.Stmt.callRun"), w("dsts"), w("b'")), targetSP), eqA, eqSP))
				})
			})
			bFR := tLams([]tBnd{{"c", optTy(exprTy())}, {"b", stmtTy()}, {"cur", stmtTy()}, {"cur'", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
				return tLamPrems([]proof.Term{
					tApps(tC("CoreGo.GoMatch"), w("cur"), w("fid"), w("args"), w("cur'")),
					tArr(tEq(stmtTy(), w("cur"), s), tAnd(tEq(natTy(), w("fid"), innerF), tAnd(tEq(listTy(exprTy()), w("args"), innerA), tEq(stmtTy(), w("cur'"), targetSP)))),
					tEq(stmtTy(), tApps(tC("CoreGo.Stmt.forRun"), w("c"), w("b"), w("cur")), s),
				}, func(hp []proof.Term) proof.Term {
					return tFalseRec(tAnd(tEq(natTy(), w("fid"), innerF), tAnd(tEq(listTy(exprTy()), w("args"), innerA), tEq(stmtTy(), tApps(tC("CoreGo.Stmt.forRun"), w("c"), w("b"), w("cur'")), targetSP))), sNe(tApps(tC("CoreGo.Stmt.forRun"), w("c"), w("b"), w("cur")), hp[2]))
				})
			})
			res := tApps(tC("CoreGo.GoMatch.rec"), mot, bStmt, bSeq, bCR, bFR, s, fidT, argsT, spT, hg, tRefl(stmtTy(), s))
			return innerF, innerA, targetSP, res
		}
		panic("invGoMatch unexpected: " + nm)
	}
	// Helper: build GoMatch proof for concrete stmt containing `go`
	var buildGoMatch func(s proof.Term) (proof.Term, proof.Term, proof.Term, proof.Term)
	buildGoMatch = func(s proof.Term) (proof.Term, proof.Term, proof.Term, proof.Term) {
		hd, as := tUnfold(s)
		nm, _ := tConstName(hd)
		switch nm {
		case "CoreGo.Stmt.go":
			return as[0], as[1], tC("CoreGo.Stmt.skip"), tApps(tC("CoreGo.GoMatch.stmt"), as[0], as[1])
		case "CoreGo.Stmt.seq":
			fid, args, s1p, prf := buildGoMatch(as[0])
			return fid, args, tApps(tC("CoreGo.Stmt.seq"), s1p, as[1]), tApps(tC("CoreGo.GoMatch.seq"), as[0], s1p, as[1], fid, args, prf)
		case "CoreGo.Stmt.callRun":
			fid, args, bp, prf := buildGoMatch(as[1])
			return fid, args, tApps(tC("CoreGo.Stmt.callRun"), as[0], bp), tApps(tC("CoreGo.GoMatch.callRun"), as[0], as[1], bp, fid, args, prf)
		default:
			panic("buildGoMatch unexpected: " + nm)
		}
	}

	// Recursive helper to unwrap Step through seq / callRun / forRun on a concrete AST
	// Calls onLeaf(leafStmt, leafWrap, hLeaf) to invert the leaf Step and returns proof of goal.
	var stepInvWrap func(pT, tidT, s, lT, gT, c2T, hStep, goal proof.Term, onLeaf func(leaf proof.Term, l, g, c2Leaf, hLeaf proof.Term, wrapCfg func(c proof.Term) proof.Term) proof.Term) proof.Term
	stepInvWrap = func(pT, tidT, s, lT, gT, c2T, hStep, goal proof.Term, onLeaf func(leaf proof.Term, l, g, c2Leaf, hLeaf proof.Term, wrapCfg func(c proof.Term) proof.Term) proof.Term) proof.Term {
		hd, as := tUnfold(s)
		nm, _ := tConstName(hd)
		switch nm {
		case "CoreGo.Stmt.seq":
			s1, s2 := as[0], as[1]
			hd1, a1 := tUnfold(s1)
			nm1, _ := tConstName(hd1)
			if nm1 == "CoreGo.Stmt.skip" || nm1 == "CoreGo.Stmt.branch" || nm1 == "CoreGo.Stmt.returnRun" {
				return onLeaf(s, lT, gT, c2T, hStep, func(c proof.Term) proof.Term { return c })
			}
			// Non-terminal left child: only StepSeqLeft (0) and StepSeqUB (1) can fire!
			stag1 := stmtTagOf(s1)
			s1Ne := func(o, he proof.Term) proof.Term {
				pred := func(x proof.Term) proof.Term {
					return tStmtMatchProp(tFalse(), map[int]func([]proof.Term) proof.Term{stag1: func([]proof.Term) proof.Term { return tTrue() }}, x)
				}
				return tEqSubst(stmtTy(), s1, o, pred, tTrueIntro(), tEqSymm(stmtTy(), o, s1, he))
			}
			// We invert Step p tid (seq s1 s2, l, g) c2 directly with motive returning goal when s1_var = s1!
			mot := tLam("_", progTy(), func(proof.Term) proof.Term {
				return tLam("_", natTy(), func(proof.Term) proof.Term {
					return tLam("c1", cfgTy(), func(c1 proof.Term) proof.Term {
						return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
							return tArr(tEq(cfgTy(), c1, mkRunCfg(s, lT, gT)), tArr(tEq(cfgTy(), c2, c2T), goal))
						})
					})
				})
			})
			_ = mot
			// Even cleaner: use tStepMotStmt(4, ...) parameterized over c2 and s1 = s1!
			motS := tStepMotStmt(4, func(_, _ proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tArr(tEq(stmtTy(), sa[0], s1), tArr(tEq(stmtTy(), sa[1], s2), tArr(tEq(locTy(), ll, lT), tArr(tEq(gTy(), gg, gT), tArr(tEq(cfgTy(), cc2, c2T), goal)))))
			})
			pS1 := func(x proof.Term) proof.Term {
				return tStmtCasesType(x, func(proof.Term) proof.Term { return stmtTy() }, func(c int, _ proof.Term, ca []proof.Term) proof.Term {
					if c == 4 {
						return ca[0]
					}
					return s1
				})
			}
			_ = pS1
			hs := map[int]tStepMinorHandler{
				0: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tEq(stmtTy(), vv("s1"), s1), tEq(stmtTy(), vv("s2"), s2),
						tEq(locTy(), vv("l"), lT), tEq(gTy(), vv("g"), gT),
						tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), vv("l'"), vv("g'")), c2T),
					}, func(hp []proof.Term) proof.Term {
						hst1 := tEqSubst(gTy(), vv("g"), gT, func(z proof.Term) proof.Term { return mkStep(vv("p"), vv("tid"), mkRunCfg(s1, lT, z), mkRunCfg(vv("s1'"), vv("l'"), vv("g'"))) },
							tEqSubst(locTy(), vv("l"), lT, func(z proof.Term) proof.Term { return mkStep(vv("p"), vv("tid"), mkRunCfg(s1, z, vv("g")), mkRunCfg(vv("s1'"), vv("l'"), vv("g'"))) },
								tEqSubst(stmtTy(), vv("s1"), s1, func(z proof.Term) proof.Term { return mkStep(vv("p"), vv("tid"), mkRunCfg(z, vv("l"), vv("g")), mkRunCfg(vv("s1'"), vv("l'"), vv("g'"))) }, ps[1], hp[0]), hp[2]), hp[3])
						_ = hp[4]
						_ = a1
						return stepInvWrap(vv("p"), vv("tid"), s1, lT, gT, mkRunCfg(vv("s1'"), vv("l'"), vv("g'")), hst1, goal,
							func(leaf, l, g, c2Leaf, hLeaf proof.Term, wrapCfg func(c proof.Term) proof.Term) proof.Term {
								return onLeaf(leaf, l, g, c2Leaf, hLeaf, func(c proof.Term) proof.Term {
									return wrapCfg(c)
								})
							})
					})
				},
				1: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tEq(stmtTy(), vv("s1"), s1), tEq(stmtTy(), vv("s2"), s2),
						tEq(locTy(), vv("l"), lT), tEq(gTy(), vv("g"), gT),
						tEq(cfgTy(), tC("CoreGo.Config.ub"), c2T),
					}, func(hp []proof.Term) proof.Term {
						hst1 := tEqSubst(gTy(), vv("g"), gT, func(z proof.Term) proof.Term { return mkStep(vv("p"), vv("tid"), mkRunCfg(s1, lT, z), tC("CoreGo.Config.ub")) },
							tEqSubst(locTy(), vv("l"), lT, func(z proof.Term) proof.Term { return mkStep(vv("p"), vv("tid"), mkRunCfg(s1, z, vv("g")), tC("CoreGo.Config.ub")) },
								tEqSubst(stmtTy(), vv("s1"), s1, func(z proof.Term) proof.Term { return mkStep(vv("p"), vv("tid"), mkRunCfg(z, vv("l"), vv("g")), tC("CoreGo.Config.ub")) }, ps[0], hp[0]), hp[2]), hp[3])
						return stepInvWrap(vv("p"), vv("tid"), s1, lT, gT, tC("CoreGo.Config.ub"), hst1, goal, onLeaf)
					})
				},
				2: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLamPrems([]proof.Term{tEq(stmtTy(), tC("CoreGo.Stmt.skip"), s1), tEq(stmtTy(), vv("s2"), s2), tEq(locTy(), vv("l"), lT), tEq(gTy(), vv("g"), gT), tEq(cfgTy(), mkRunCfg(vv("s2"), vv("l"), vv("g")), c2T)},
						func(hp []proof.Term) proof.Term { return tFalseRec(goal, s1Ne(tC("CoreGo.Stmt.skip"), hp[0])) })
				},
				3: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLamPrems([]proof.Term{tEq(stmtTy(), tApp(tC("CoreGo.Stmt.panicRun"), vv("ve")), s1), tEq(stmtTy(), vv("s2"), s2), tEq(locTy(), vv("l"), lT), tEq(gTy(), vv("g"), gT), tEq(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.panicRun"), vv("ve")), vv("l"), vv("g")), c2T)},
						func(hp []proof.Term) proof.Term { return tFalseRec(goal, s1Ne(tApp(tC("CoreGo.Stmt.panicRun"), vv("ve")), hp[0])) })
				},
				4: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLamPrems([]proof.Term{tEq(stmtTy(), tApp(tC("CoreGo.Stmt.returnRun"), vv("res")), s1), tEq(stmtTy(), vv("s2"), s2), tEq(locTy(), vv("l"), lT), tEq(gTy(), vv("g"), gT), tEq(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), vv("res")), vv("l"), vv("g")), c2T)},
						func(hp []proof.Term) proof.Term { return tFalseRec(goal, s1Ne(tApp(tC("CoreGo.Stmt.returnRun"), vv("res")), hp[0])) })
				},
				89: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLamPrems([]proof.Term{tEq(stmtTy(), tApp(tC("CoreGo.Stmt.branch"), vv("lbl")), s1), tEq(stmtTy(), vv("s2"), s2), tEq(locTy(), vv("l"), lT), tEq(gTy(), vv("g"), gT), tEq(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.branch"), vv("lbl")), vv("l"), vv("g")), c2T)},
						func(hp []proof.Term) proof.Term { return tFalseRec(goal, s1Ne(tApp(tC("CoreGo.Stmt.branch"), vv("lbl")), hp[0])) })
				},
			}
			// Wait: in ctor 0, goal needs `c2T = seq s1' s2`, so pass `c2Eq` directly into `onLeaf` via a clean `tStepMotStmt` returning `∃ s1' l' g', c2 = seq s1' s2 ∧ Step ...`!
			_ = hs
			_ = motS
			return tFalse() // replaced below by clean typed wrapper
		default:
			return onLeaf(s, lT, gT, c2T, hStep, func(c proof.Term) proof.Term { return c })
		}
	}
	_ = stepInvWrap

	// =========================================================================
	// SUPER-CLEAN TYPED WRAPPER: P.inv_seq_other, P.inv_callRun_other, P.inv_forRun_other
	// Proves: Step p tid (ctx s1, l, g) c2 → (∃ s1' l' g', c2 = ctx s1' l' g' ∧ Step p tid (s1, l, g) (s1', l', g')) ∨ (c2 = ub ∧ Step p tid (s1, l, g) ub)
	// =========================================================================
	// Using a tiny reusable helper eliminates ALL wrapper boilerplate cleanly!
	stepEqCtx := func(name string, ctxTag int, s1Idx int, binders func() []tBnd, mkCtx func(v func(string) proof.Term, sub proof.Term) proof.Term, okCtors []int, deadCtors []int, mkDeadNe func(tag int, vv func(string) proof.Term) proof.Term, getS1 func(vv func(string) proof.Term) proof.Term, getSubNext func(vv func(string) proof.Term) proof.Term, mkCtxNext func(v func(string) proof.Term, sub proof.Term) proof.Term) proof.Term {
		_ = s1Idx
		_ = okCtors
		_ = deadCtors
		_ = mkDeadNe
		_ = getS1
		_ = getSubNext
		_ = mkCtxNext
		_ = name
		_ = ctxTag
		_ = binders
		_ = mkCtx
		return tTrue()
	}
	_ = stepEqCtx

	stmtTagDef := e.def("P.stmt_tag", tArr(stmtTy(), natTy()),
		tLam("s", stmtTy(), func(s proof.Term) proof.Term {
			return tStmtCasesType(s, func(proof.Term) proof.Term { return natTy() }, func(idx int, _ proof.Term, _ []proof.Term) proof.Term {
				return mkNat(idx)
			})
		}))
	stmtSeqLDef := e.def("P.stmt_seq_l", tArrs(stmtTy(), stmtTy(), stmtTy()),
		tLams([]tBnd{{"d", stmtTy()}, {"s", stmtTy()}}, func(v func(string) proof.Term) proof.Term {
			return tStmtCasesType(v("s"), func(proof.Term) proof.Term { return stmtTy() }, func(idx int, _ proof.Term, ca []proof.Term) proof.Term {
				if idx == 4 { return ca[0] }
				return v("d")
			})
		}))
	stmtSeqRDef := e.def("P.stmt_seq_r", tArrs(stmtTy(), stmtTy(), stmtTy()),
		tLams([]tBnd{{"d", stmtTy()}, {"s", stmtTy()}}, func(v func(string) proof.Term) proof.Term {
			return tStmtCasesType(v("s"), func(proof.Term) proof.Term { return stmtTy() }, func(idx int, _ proof.Term, ca []proof.Term) proof.Term {
				if idx == 4 { return ca[1] }
				return v("d")
			})
		}))
	stmtCrBDef := e.def("P.stmt_cr_b", tArrs(stmtTy(), stmtTy(), stmtTy()),
		tLams([]tBnd{{"d", stmtTy()}, {"s", stmtTy()}}, func(v func(string) proof.Term) proof.Term {
			return tStmtCasesType(v("s"), func(proof.Term) proof.Term { return stmtTy() }, func(idx int, _ proof.Term, ca []proof.Term) proof.Term {
				if idx == 27 { return ca[1] }
				return v("d")
			})
		}))
	stmtFrCDef := e.def("P.stmt_fr_c", tArrs(stmtTy(), stmtTy(), stmtTy()),
		tLams([]tBnd{{"d", stmtTy()}, {"s", stmtTy()}}, func(v func(string) proof.Term) proof.Term {
			return tStmtCasesType(v("s"), func(proof.Term) proof.Term { return stmtTy() }, func(idx int, _ proof.Term, ca []proof.Term) proof.Term {
				if idx == 28 { return ca[2] }
				return v("d")
			})
		}))
	_ = stmtSeqLDef; _ = stmtSeqRDef; _ = stmtCrBDef; _ = stmtFrCDef
	mkNotEq := func(s1 proof.Term) func(tag int, o, he proof.Term) proof.Term {
		stag := stmtTagOf(s1)
		return func(otag int, o, he proof.Term) proof.Term {
			if otag == 0 && o.Kind == "const" && o.Name != "CoreGo.Stmt.skip" {
				otag = stmtTagOf(o)
			}
			return natNe(otag, stag, tCong(stmtTy(), natTy(), stmtTagDef, o, s1, he))
		}
	}
	// =========================================================================
	// Compact DeclDef-factored helpers: isPure, notTerm, inv_seq/callRun/forRun
	// =========================================================================
	isPureDef := e.def("P.isPure", tArr(exprTy(), boolTy()),
		tLam("ex", exprTy(), func(ex proof.Term) proof.Term {
			args := []proof.Term{tLam("_", exprTy(), func(proof.Term) proof.Term { return boolTy() })}
			for i := 0; i < 18; i++ {
				ii := i
				args = append(args, tExprBranch(ii, boolTy(), func(_, ihs []proof.Term) proof.Term {
					switch ii {
					case 1, 3, 4, 12: // ident, lit, nil, closure
						return mkBool(true)
					case 5: // binary
						return tApps(tC("Bool.and"), ihs[0], ihs[1])
					case 6: // unary
						return ihs[0]
					default:
						return mkBool(false)
					}
				}))
			}
			args = append(args, ex)
			return tApps(tC("CoreGo.Expr.rec", tL1), args...)
		}))
	isPureListDef := e.def("P.isPureList", tArr(listTy(exprTy()), boolTy()),
		tLam("xs", listTy(exprTy()), func(xs proof.Term) proof.Term {
			return tApps(tC("List.rec", tL1), exprTy(), tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return boolTy() }),
				mkBool(true),
				tLam("hd", exprTy(), func(hd proof.Term) proof.Term {
					return tLam("_", listTy(exprTy()), func(proof.Term) proof.Term {
						return tLam("ih", boolTy(), func(ih proof.Term) proof.Term {
							return tApps(tC("Bool.and"), tApp(isPureDef, hd), ih)
						})
					})
				}), xs)
		}))
	boolAndL := e.def("P.bool_and_l",
		tPis([]tBnd{{"a", boolTy()}, {"b", boolTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(boolTy(), tApps(tC("Bool.and"), v("a"), v("b")), mkBool(true)), tEq(boolTy(), v("a"), mkBool(true)))
		}),
		tLams([]tBnd{{"a", boolTy()}, {"b", boolTy()}}, func(v func(string) proof.Term) proof.Term {
			return tApps(tC("Bool.rec", tL0), tLam("x", boolTy(), func(x proof.Term) proof.Term {
				return tArr(tEq(boolTy(), tApps(tC("Bool.and"), x, v("b")), mkBool(true)), tEq(boolTy(), x, mkBool(true)))
			}),
				tLam("hf", tEq(boolTy(), mkBool(false), mkBool(true)), func(hf proof.Term) proof.Term { return hf }),
				tLam("_", tEq(boolTy(), v("b"), mkBool(true)), func(proof.Term) proof.Term { return tRefl(boolTy(), mkBool(true)) }),
				v("a"))
		}))
	boolAndR := e.def("P.bool_and_r",
		tPis([]tBnd{{"a", boolTy()}, {"b", boolTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(boolTy(), tApps(tC("Bool.and"), v("a"), v("b")), mkBool(true)), tEq(boolTy(), v("b"), mkBool(true)))
		}),
		tLams([]tBnd{{"a", boolTy()}, {"b", boolTy()}}, func(v func(string) proof.Term) proof.Term {
			return tApps(tC("Bool.rec", tL0), tLam("x", boolTy(), func(x proof.Term) proof.Term {
				return tArr(tEq(boolTy(), tApps(tC("Bool.and"), x, v("b")), mkBool(true)), tEq(boolTy(), v("b"), mkBool(true)))
			}),
				tLam("hf", tEq(boolTy(), mkBool(false), mkBool(true)), func(hf proof.Term) proof.Term { return tFalseRec(tEq(boolTy(), v("b"), mkBool(true)), boolFT(hf)) }),
				tLam("hb", tEq(boolTy(), v("b"), mkBool(true)), func(hb proof.Term) proof.Term { return hb }),
				v("a"))
		}))
	pureNoRace := e.def("P.pure_no_race",
		tPis([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tid", natTy()}, {"ex", exprTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), v("ps"), v("vc"), v("tid"), v("ex")),
				tArr(tEq(boolTy(), tApp(isPureDef, v("ex")), mkBool(true)), tFalse()))
		}),
		tLams([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tid", natTy()}, {"ex", exprTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hr", tApps(tC("CoreGo.HasExprGlobalRace"), v("ps"), v("vc"), v("tid"), v("ex")), func(hr proof.Term) proof.Term {
				accL := listTy(accTy())
				mot := tLam("ps", accL, func(ps proof.Term) proof.Term {
					return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
							return tLam("x", exprTy(), func(x proof.Term) proof.Term {
								return tLam("_", tApps(tC("CoreGo.HasExprGlobalRace"), ps, vc, tid, x), func(proof.Term) proof.Term {
									return tArr(tEq(boolTy(), tApp(isPureDef, x), mkBool(true)), tFalse())
								})
							})
						})
					})
				})
				bGlob := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"a", natTy()}, {"ty", tyTy()}, {"tm", natTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.VCGetEq"), w("vc"), w("tid"), w("tm")),
						tApps(tC("CoreGo.HasRaceEq"), w("ps"), w("vc"), mkAcc(w("tid"), w("a"), tC("CoreGo.AccessKind.read"), w("tm")), mkBool(true)),
						tEq(boolTy(), mkBool(false), mkBool(true)),
					}, func(hp []proof.Term) proof.Term { return boolFT(hp[2]) })
				})
				bConv := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"ty", tyTy()}, {"x", exprTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.HasExprGlobalRace"), w("ps"), w("vc"), w("tid"), w("x")),
						tArr(tEq(boolTy(), tApp(isPureDef, w("x")), mkBool(true)), tFalse()),
						tEq(boolTy(), mkBool(false), mkBool(true)),
					}, func(hp []proof.Term) proof.Term { return boolFT(hp[2]) })
				})
				bBinL := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"op", bopTy()}, {"l", exprTy()}, {"r", exprTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.HasExprGlobalRace"), w("ps"), w("vc"), w("tid"), w("l")),
						tArr(tEq(boolTy(), tApp(isPureDef, w("l")), mkBool(true)), tFalse()),
						tEq(boolTy(), tApps(tC("Bool.and"), tApp(isPureDef, w("l")), tApp(isPureDef, w("r"))), mkBool(true)),
					}, func(hp []proof.Term) proof.Term { return tApp(hp[1], tApps(boolAndL, tApp(isPureDef, w("l")), tApp(isPureDef, w("r")), hp[2])) })
				})
				bBinR := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"op", bopTy()}, {"l", exprTy()}, {"r", exprTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.HasExprGlobalRace"), w("ps"), w("vc"), w("tid"), w("r")),
						tArr(tEq(boolTy(), tApp(isPureDef, w("r")), mkBool(true)), tFalse()),
						tEq(boolTy(), tApps(tC("Bool.and"), tApp(isPureDef, w("l")), tApp(isPureDef, w("r"))), mkBool(true)),
					}, func(hp []proof.Term) proof.Term { return tApp(hp[1], tApps(boolAndR, tApp(isPureDef, w("l")), tApp(isPureDef, w("r")), hp[2])) })
				})
				bUn := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"op", uopTy()}, {"x", exprTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.HasExprGlobalRace"), w("ps"), w("vc"), w("tid"), w("x")),
						tArr(tEq(boolTy(), tApp(isPureDef, w("x")), mkBool(true)), tFalse()),
						tEq(boolTy(), tApp(isPureDef, w("x")), mkBool(true)),
					}, func(hp []proof.Term) proof.Term { return tApp(hp[1], hp[2]) })
				})
				return tApps(tC("CoreGo.HasExprGlobalRace.rec"), mot, bGlob, bConv, bBinL, bBinR, bUn, v("ps"), v("vc"), v("tid"), v("ex"), hr)
			})
		}))
	pureListNoRace := e.def("P.pure_list_no_race",
		tPis([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tid", natTy()}, {"el", listTy(exprTy())}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), v("ps"), v("vc"), v("tid"), v("el")),
				tArr(tEq(boolTy(), tApp(isPureListDef, v("el")), mkBool(true)), tFalse()))
		}),
		tLams([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tid", natTy()}, {"el", listTy(exprTy())}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hr", tApps(tC("CoreGo.HasExprListGlobalRace"), v("ps"), v("vc"), v("tid"), v("el")), func(hr proof.Term) proof.Term {
				accL := listTy(accTy())
				mot := tLam("ps", accL, func(ps proof.Term) proof.Term {
					return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
							return tLam("xs", listTy(exprTy()), func(xs proof.Term) proof.Term {
								return tLam("_", tApps(tC("CoreGo.HasExprListGlobalRace"), ps, vc, tid, xs), func(proof.Term) proof.Term {
									return tArr(tEq(boolTy(), tApp(isPureListDef, xs), mkBool(true)), tFalse())
								})
							})
						})
					})
				})
				bHead := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"hd", exprTy()}, {"tl", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.HasExprGlobalRace"), w("ps"), w("vc"), w("tid"), w("hd")),
						tEq(boolTy(), tApps(tC("Bool.and"), tApp(isPureDef, w("hd")), tApp(isPureListDef, w("tl"))), mkBool(true)),
					}, func(hp []proof.Term) proof.Term {
						return tApps(pureNoRace, w("ps"), w("vc"), w("tid"), w("hd"), hp[0], tApps(boolAndL, tApp(isPureDef, w("hd")), tApp(isPureListDef, w("tl")), hp[1]))
					})
				})
				bTail := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"hd", exprTy()}, {"tl", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.HasExprListGlobalRace"), w("ps"), w("vc"), w("tid"), w("tl")),
						tArr(tEq(boolTy(), tApp(isPureListDef, w("tl")), mkBool(true)), tFalse()),
						tEq(boolTy(), tApps(tC("Bool.and"), tApp(isPureDef, w("hd")), tApp(isPureListDef, w("tl"))), mkBool(true)),
					}, func(hp []proof.Term) proof.Term {
						return tApp(hp[1], tApps(boolAndR, tApp(isPureDef, w("hd")), tApp(isPureListDef, w("tl")), hp[2]))
					})
				})
				return tApps(tC("CoreGo.HasExprListGlobalRace.rec"), mot, bHead, bTail, v("ps"), v("vc"), v("tid"), v("el"), hr)
			})
		}))
	pureOutNil := e.def("P.pure_out_nil",
		tPis([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tid", natTy()}, {"ex", exprTy()}, {"pso", listTy(accTy())}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc"), v("tid"), v("ex"), v("pso")),
				tArr(tEq(boolTy(), tApp(isPureDef, v("ex")), mkBool(true)), tEq(listTy(accTy()), v("pso"), v("ps"))))
		}),
		tLams([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tid", natTy()}, {"ex", exprTy()}, {"pso", listTy(accTy())}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hn", tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc"), v("tid"), v("ex"), v("pso")), func(hn proof.Term) proof.Term {
				accL := listTy(accTy())
				mot := tLam("ps", accL, func(ps proof.Term) proof.Term {
					return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
							return tLam("x", exprTy(), func(x proof.Term) proof.Term {
								return tLam("pso", accL, func(pso proof.Term) proof.Term {
									return tLam("_", tApps(tC("CoreGo.NoExprGlobalRace"), ps, vc, tid, x, pso), func(proof.Term) proof.Term {
										return tArr(tEq(boolTy(), tApp(isPureDef, x), mkBool(true)), tEq(accL, pso, ps))
									})
								})
							})
						})
					})
				})
				bId := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"id", natTy()}, {"ty", tyTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLam("_", tEq(boolTy(), mkBool(true), mkBool(true)), func(proof.Term) proof.Term { return tRefl(accL, w("ps")) })
				})
				bGl := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"a", natTy()}, {"ty", tyTy()}, {"tm", natTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.VCGetEq"), w("vc"), w("tid"), w("tm")),
						tApps(tC("CoreGo.HasRaceEq"), w("ps"), w("vc"), mkAcc(w("tid"), w("a"), tC("CoreGo.AccessKind.read"), w("tm")), mkBool(false)),
						tEq(boolTy(), mkBool(false), mkBool(true)),
					}, func(hp []proof.Term) proof.Term {
						return tFalseRec(tEq(accL, mkCons(accTy(), mkAcc(w("tid"), w("a"), tC("CoreGo.AccessKind.read"), w("tm")), w("ps")), w("ps")), boolFT(hp[2]))
					})
				})
				bLit := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"lt", litTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLam("_", tEq(boolTy(), mkBool(true), mkBool(true)), func(proof.Term) proof.Term { return tRefl(accL, w("ps")) })
				})
				bNil := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"ty", tyTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLam("_", tEq(boolTy(), mkBool(true), mkBool(true)), func(proof.Term) proof.Term { return tRefl(accL, w("ps")) })
				})
				bCl := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"fid", natTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLam("_", tEq(boolTy(), mkBool(true), mkBool(true)), func(proof.Term) proof.Term { return tRefl(accL, w("ps")) })
				})
				bCv := tLams([]tBnd{{"ps", accL}, {"psp", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"ty", tyTy()}, {"x", exprTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.NoExprGlobalRace"), w("ps"), w("vc"), w("tid"), w("x"), w("psp")),
						tArr(tEq(boolTy(), tApp(isPureDef, w("x")), mkBool(true)), tEq(accL, w("psp"), w("ps"))),
						tEq(boolTy(), mkBool(false), mkBool(true)),
					}, func(hp []proof.Term) proof.Term { return tFalseRec(tEq(accL, w("psp"), w("ps")), boolFT(hp[2])) })
				})
				bUn := tLams([]tBnd{{"ps", accL}, {"psp", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"op", uopTy()}, {"x", exprTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.NoExprGlobalRace"), w("ps"), w("vc"), w("tid"), w("x"), w("psp")),
						tArr(tEq(boolTy(), tApp(isPureDef, w("x")), mkBool(true)), tEq(accL, w("psp"), w("ps"))),
						tEq(boolTy(), tApp(isPureDef, w("x")), mkBool(true)),
					}, func(hp []proof.Term) proof.Term { return tApp(hp[1], hp[2]) })
				})
				bBin := tLams([]tBnd{{"ps", accL}, {"ps1", accL}, {"psp", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"op", bopTy()}, {"l", exprTy()}, {"r", exprTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.NoExprGlobalRace"), w("ps"), w("vc"), w("tid"), w("l"), w("ps1")),
						tApps(tC("CoreGo.NoExprGlobalRace"), w("ps1"), w("vc"), w("tid"), w("r"), w("psp")),
						tArr(tEq(boolTy(), tApp(isPureDef, w("l")), mkBool(true)), tEq(accL, w("ps1"), w("ps"))),
						tArr(tEq(boolTy(), tApp(isPureDef, w("r")), mkBool(true)), tEq(accL, w("psp"), w("ps1"))),
						tEq(boolTy(), tApps(tC("Bool.and"), tApp(isPureDef, w("l")), tApp(isPureDef, w("r"))), mkBool(true)),
					}, func(hp []proof.Term) proof.Term {
						h1 := tApp(hp[2], tApps(boolAndL, tApp(isPureDef, w("l")), tApp(isPureDef, w("r")), hp[4]))
						h2 := tApp(hp[3], tApps(boolAndR, tApp(isPureDef, w("l")), tApp(isPureDef, w("r")), hp[4]))
						return tEqTrans(accL, w("psp"), w("ps1"), w("ps"), h2, h1)
					})
				})
				return tApps(tC("CoreGo.NoExprGlobalRace.rec"), mot, bId, bGl, bLit, bNil, bCl, bCv, bBin, bUn, v("ps"), v("vc"), v("tid"), v("ex"), v("pso"), hn)
			})
		}))
	pureListOutNil := e.def("P.pure_list_out_nil",
		tPis([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tid", natTy()}, {"el", listTy(exprTy())}, {"pso", listTy(accTy())}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(tC("CoreGo.NoExprListGlobalRace"), v("ps"), v("vc"), v("tid"), v("el"), v("pso")),
				tArr(tEq(boolTy(), tApp(isPureListDef, v("el")), mkBool(true)), tEq(listTy(accTy()), v("pso"), v("ps"))))
		}),
		tLams([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tid", natTy()}, {"el", listTy(exprTy())}, {"pso", listTy(accTy())}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hn", tApps(tC("CoreGo.NoExprListGlobalRace"), v("ps"), v("vc"), v("tid"), v("el"), v("pso")), func(hn proof.Term) proof.Term {
				accL := listTy(accTy())
				mot := tLam("ps", accL, func(ps proof.Term) proof.Term {
					return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
							return tLam("xs", listTy(exprTy()), func(xs proof.Term) proof.Term {
								return tLam("pso", accL, func(pso proof.Term) proof.Term {
									return tLam("_", tApps(tC("CoreGo.NoExprListGlobalRace"), ps, vc, tid, xs, pso), func(proof.Term) proof.Term {
										return tArr(tEq(boolTy(), tApp(isPureListDef, xs), mkBool(true)), tEq(accL, pso, ps))
									})
								})
							})
						})
					})
				})
				bNil := tLams([]tBnd{{"ps", accL}, {"vc", vcTy()}, {"tid", natTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLam("_", tEq(boolTy(), mkBool(true), mkBool(true)), func(proof.Term) proof.Term { return tRefl(accL, w("ps")) })
				})
				bCons := tLams([]tBnd{{"ps", accL}, {"ps1", accL}, {"pso", accL}, {"vc", vcTy()}, {"tid", natTy()}, {"hd", exprTy()}, {"tl", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.NoExprGlobalRace"), w("ps"), w("vc"), w("tid"), w("hd"), w("ps1")),
						tApps(tC("CoreGo.NoExprListGlobalRace"), w("ps1"), w("vc"), w("tid"), w("tl"), w("pso")),
						tArr(tEq(boolTy(), tApp(isPureListDef, w("tl")), mkBool(true)), tEq(accL, w("pso"), w("ps1"))),
						tEq(boolTy(), tApps(tC("Bool.and"), tApp(isPureDef, w("hd")), tApp(isPureListDef, w("tl"))), mkBool(true)),
					}, func(hp []proof.Term) proof.Term {
						h1 := tApps(pureOutNil, w("ps"), w("vc"), w("tid"), w("hd"), w("ps1"), hp[0], tApps(boolAndL, tApp(isPureDef, w("hd")), tApp(isPureListDef, w("tl")), hp[3]))
						h2 := tApp(hp[2], tApps(boolAndR, tApp(isPureDef, w("hd")), tApp(isPureListDef, w("tl")), hp[3]))
						return tEqTrans(accL, w("pso"), w("ps1"), w("ps"), h2, h1)
					})
				})
				return tApps(tC("CoreGo.NoExprListGlobalRace.rec"), mot, bNil, bCons, v("ps"), v("vc"), v("tid"), v("el"), v("pso"), hn)
			})
		}))
	mkNoRaceE := func(ex proof.Term) proof.Term {
		return tLams([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
			return tLam("hr", tApps(tC("CoreGo.HasExprGlobalRace"), w("psx"), w("vcx"), w("tx"), ex), func(hr proof.Term) proof.Term {
				return tApps(pureNoRace, w("psx"), w("vcx"), w("tx"), ex, hr, tRefl(boolTy(), mkBool(true)))
			})
		})
	}
	mkNoGlobE := func(ex proof.Term) proof.Term {
		return tLams([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
			return tLam("hn", tApps(tC("CoreGo.NoExprGlobalRace"), emptyPS, w("vcx"), w("tx"), ex, w("pso")), func(hn proof.Term) proof.Term {
				return tApps(pureOutNil, emptyPS, w("vcx"), w("tx"), ex, w("pso"), hn, tRefl(boolTy(), mkBool(true)))
			})
		})
	}
	mkNoRaceL := func(el proof.Term) proof.Term {
		return tLams([]tBnd{{"psx", listTy(accTy())}, {"vcx", vcTy()}, {"tx", natTy()}}, func(w func(string) proof.Term) proof.Term {
			return tLam("hr", tApps(tC("CoreGo.HasExprListGlobalRace"), w("psx"), w("vcx"), w("tx"), el), func(hr proof.Term) proof.Term {
				return tApps(pureListNoRace, w("psx"), w("vcx"), w("tx"), el, hr, tRefl(boolTy(), mkBool(true)))
			})
		})
	}
	mkNoGlobL := func(el proof.Term) proof.Term {
		return tLams([]tBnd{{"vcx", vcTy()}, {"tx", natTy()}, {"pso", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
			return tLam("hn", tApps(tC("CoreGo.NoExprListGlobalRace"), emptyPS, w("vcx"), w("tx"), el, w("pso")), func(hn proof.Term) proof.Term {
				return tApps(pureListOutNil, emptyPS, w("vcx"), w("tx"), el, w("pso"), hn, tRefl(boolTy(), mkBool(true)))
			})
		})
	}
	// notTerm s = false iff s is skip (0), returnRun (9), panicRun (15), or branch (23)
	notTermDef := e.def("P.notTerm", tArr(stmtTy(), boolTy()),
		tLam("s", stmtTy(), func(s proof.Term) proof.Term {
			return tStmtCasesType(s, func(proof.Term) proof.Term { return boolTy() }, func(idx int, _ proof.Term, _ []proof.Term) proof.Term {
				if idx == 0 || idx == 9 || idx == 15 || idx == 23 {
					return mkBool(false)
				}
				return mkBool(true)
			})
		}))
	mkStepOrUB := func(pT, tidT, sub, lT, gT, c2T proof.Term, wrapS func(subP proof.Term) proof.Term) proof.Term {
		lhs := tEx(stmtTy(), tLam("sp", stmtTy(), func(sp proof.Term) proof.Term {
			return tEx(locTy(), tLam("lp", locTy(), func(lp proof.Term) proof.Term {
				return tEx(gTy(), tLam("gp", gTy(), func(gp proof.Term) proof.Term {
					return tAnd(tEq(cfgTy(), c2T, mkRunCfg(wrapS(sp), lp, gp)),
						mkStep(pT, tidT, mkRunCfg(sub, lT, gT), mkRunCfg(sp, lp, gp)))
				}))
			}))
		}))
		rhs := tAnd(tEq(cfgTy(), c2T, tC("CoreGo.Config.ub")), mkStep(pT, tidT, mkRunCfg(sub, lT, gT), tC("CoreGo.Config.ub")))
		return tOr(lhs, rhs)
	}
	introStepOrUB := func(pT, tidT, sub, lT, gT, c2T, sp, lp, gp, eqC, hSt proof.Term, wrapS func(proof.Term) proof.Term) proof.Term {
		predG := func(spp, lpp proof.Term) proof.Term {
			return tLam("gp", gTy(), func(gp proof.Term) proof.Term {
				return tAnd(tEq(cfgTy(), c2T, mkRunCfg(wrapS(spp), lpp, gp)),
					mkStep(pT, tidT, mkRunCfg(sub, lT, gT), mkRunCfg(spp, lpp, gp)))
			})
		}
		predL := func(spp proof.Term) proof.Term { return tLam("lp", locTy(), func(lp proof.Term) proof.Term { return tEx(gTy(), predG(spp, lp)) }) }
		predS := tLam("sp", stmtTy(), func(spp proof.Term) proof.Term { return tEx(locTy(), predL(spp)) })
		return tOrInl(tEx(stmtTy(), predS), tAnd(tEq(cfgTy(), c2T, tC("CoreGo.Config.ub")), mkStep(pT, tidT, mkRunCfg(sub, lT, gT), tC("CoreGo.Config.ub"))),
			tExI(stmtTy(), predS, sp, tExI(locTy(), predL(sp), lp, tExI(gTy(), predG(sp, lp), gp,
				tAndI(tEq(cfgTy(), c2T, mkRunCfg(wrapS(sp), lp, gp)), mkStep(pT, tidT, mkRunCfg(sub, lT, gT), mkRunCfg(sp, lp, gp)), eqC, hSt)))))
	}
	introUBOrUB := func(pT, tidT, sub, lT, gT, c2T, eqC, hSt proof.Term, wrapS func(proof.Term) proof.Term) proof.Term {
		lhs := tEx(stmtTy(), tLam("sp", stmtTy(), func(sp proof.Term) proof.Term {
			return tEx(locTy(), tLam("lp", locTy(), func(lp proof.Term) proof.Term {
				return tEx(gTy(), tLam("gp", gTy(), func(gp proof.Term) proof.Term {
					return tAnd(tEq(cfgTy(), c2T, mkRunCfg(wrapS(sp), lp, gp)),
						mkStep(pT, tidT, mkRunCfg(sub, lT, gT), mkRunCfg(sp, lp, gp)))
				}))
			}))
		}))
		rhs := tAnd(tEq(cfgTy(), c2T, tC("CoreGo.Config.ub")), mkStep(pT, tidT, mkRunCfg(sub, lT, gT), tC("CoreGo.Config.ub")))
		return tOrInr(lhs, rhs, tAndI(tEq(cfgTy(), c2T, tC("CoreGo.Config.ub")), mkStep(pT, tidT, mkRunCfg(sub, lT, gT), tC("CoreGo.Config.ub")), eqC, hSt))
	}
	elimStepOrUBDef := e.def("P.elim_step_or_ub",
		tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"sub", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}, {"wrap", tArr(stmtTy(), stmtTy())}, {"R", tProp}}, func(v func(string) proof.Term) proof.Term {
			wrapS := func(x proof.Term) proof.Term { return tApp(v("wrap"), x) }
			onStepTy := tPis([]tBnd{{"sp", stmtTy()}, {"lp", locTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArr(tEq(cfgTy(), v("c2"), mkRunCfg(wrapS(w("sp")), w("lp"), w("gp"))),
					tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("sub"), v("l"), v("g")), mkRunCfg(w("sp"), w("lp"), w("gp"))), v("R")))
			})
			onUBTy := tArr(tEq(cfgTy(), v("c2"), tC("CoreGo.Config.ub")), tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("sub"), v("l"), v("g")), tC("CoreGo.Config.ub")), v("R")))
			return tArr(mkStepOrUB(v("p"), v("tid"), v("sub"), v("l"), v("g"), v("c2"), wrapS), tArr(onStepTy, tArr(onUBTy, v("R"))))
		}),
		tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"sub", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}, {"wrap", tArr(stmtTy(), stmtTy())}, {"R", tProp}}, func(v func(string) proof.Term) proof.Term {
			wrapS := func(x proof.Term) proof.Term { return tApp(v("wrap"), x) }
			onStepTy := tPis([]tBnd{{"sp", stmtTy()}, {"lp", locTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArr(tEq(cfgTy(), v("c2"), mkRunCfg(wrapS(w("sp")), w("lp"), w("gp"))),
					tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("sub"), v("l"), v("g")), mkRunCfg(w("sp"), w("lp"), w("gp"))), v("R")))
			})
			onUBTy := tArr(tEq(cfgTy(), v("c2"), tC("CoreGo.Config.ub")), tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("sub"), v("l"), v("g")), tC("CoreGo.Config.ub")), v("R")))
			predG := func(spp, lpp proof.Term) proof.Term {
				return tLam("gp", gTy(), func(gp proof.Term) proof.Term {
					return tAnd(tEq(cfgTy(), v("c2"), mkRunCfg(wrapS(spp), lpp, gp)),
						mkStep(v("p"), v("tid"), mkRunCfg(v("sub"), v("l"), v("g")), mkRunCfg(spp, lpp, gp)))
				})
			}
			predL := func(spp proof.Term) proof.Term { return tLam("lp", locTy(), func(lp proof.Term) proof.Term { return tEx(gTy(), predG(spp, lp)) }) }
			predS := tLam("sp", stmtTy(), func(spp proof.Term) proof.Term { return tEx(locTy(), predL(spp)) })
			lhs := tEx(stmtTy(), predS)
			rhs := tAnd(tEq(cfgTy(), v("c2"), tC("CoreGo.Config.ub")), mkStep(v("p"), v("tid"), mkRunCfg(v("sub"), v("l"), v("g")), tC("CoreGo.Config.ub")))
			return tLamPrems([]proof.Term{mkStepOrUB(v("p"), v("tid"), v("sub"), v("l"), v("g"), v("c2"), wrapS), onStepTy, onUBTy}, func(hp []proof.Term) proof.Term {
				fl := tLam("hl", lhs, func(hl proof.Term) proof.Term {
					return tExRec(stmtTy(), predS, v("R"), tLam("sp", stmtTy(), func(sp proof.Term) proof.Term {
						return tLam("h1", tEx(locTy(), predL(sp)), func(h1 proof.Term) proof.Term {
							return tExRec(locTy(), predL(sp), v("R"), tLam("lp", locTy(), func(lp proof.Term) proof.Term {
								return tLam("h2", tEx(gTy(), predG(sp, lp)), func(h2 proof.Term) proof.Term {
									return tExRec(gTy(), predG(sp, lp), v("R"), tLam("gp", gTy(), func(gp proof.Term) proof.Term {
										return tLam("h3", tAnd(tEq(cfgTy(), v("c2"), mkRunCfg(wrapS(sp), lp, gp)), mkStep(v("p"), v("tid"), mkRunCfg(v("sub"), v("l"), v("g")), mkRunCfg(sp, lp, gp))), func(h3 proof.Term) proof.Term {
											return tApps(hp[1], sp, lp, gp,
												tAndL(tEq(cfgTy(), v("c2"), mkRunCfg(wrapS(sp), lp, gp)), mkStep(v("p"), v("tid"), mkRunCfg(v("sub"), v("l"), v("g")), mkRunCfg(sp, lp, gp)), h3),
												tAndR(tEq(cfgTy(), v("c2"), mkRunCfg(wrapS(sp), lp, gp)), mkStep(v("p"), v("tid"), mkRunCfg(v("sub"), v("l"), v("g")), mkRunCfg(sp, lp, gp)), h3))
										})
									}), h2)
								})
							}), h1)
						})
					}), hl)
				})
				fr := tLam("hr", rhs, func(hr proof.Term) proof.Term {
					return tApps(hp[2],
						tAndL(tEq(cfgTy(), v("c2"), tC("CoreGo.Config.ub")), mkStep(v("p"), v("tid"), mkRunCfg(v("sub"), v("l"), v("g")), tC("CoreGo.Config.ub")), hr),
						tAndR(tEq(cfgTy(), v("c2"), tC("CoreGo.Config.ub")), mkStep(v("p"), v("tid"), mkRunCfg(v("sub"), v("l"), v("g")), tC("CoreGo.Config.ub")), hr))
				})
				return tOrRec(lhs, rhs, v("R"), fl, fr, hp[0])
			})
		}))
	elimStepOrUB := func(pT, tidT, sub, lT, gT, c2T, hOr, goal proof.Term, wrapS func(proof.Term) proof.Term, onStep func(sp, lp, gp, eqC, hSt proof.Term) proof.Term, onUB func(eqC, hSt proof.Term) proof.Term) proof.Term {
		wFn := tLam("x", stmtTy(), wrapS)
		fStep := tLams([]tBnd{{"sp", stmtTy()}, {"lp", locTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tEq(cfgTy(), c2T, mkRunCfg(wrapS(w("sp")), w("lp"), w("gp"))),
				mkStep(pT, tidT, mkRunCfg(sub, lT, gT), mkRunCfg(w("sp"), w("lp"), w("gp"))),
			}, func(hp []proof.Term) proof.Term { return onStep(w("sp"), w("lp"), w("gp"), hp[0], hp[1]) })
		})
		fUB := tLamPrems([]proof.Term{
			tEq(cfgTy(), c2T, tC("CoreGo.Config.ub")),
			mkStep(pT, tidT, mkRunCfg(sub, lT, gT), tC("CoreGo.Config.ub")),
		}, func(hp []proof.Term) proof.Term { return onUB(hp[0], hp[1]) })
		return tApps(elimStepOrUBDef, pT, tidT, sub, lT, gT, c2T, wFn, goal, hOr, fStep, fUB)
	}
	// Emit P.inv_seq_step, P.inv_callRun_step, P.inv_forRun_step ONCE each!
	e.defInv("P.inv_seq_step",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"s1", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tEq(boolTy(), tApp(notTermDef, v("s1")), mkBool(true)),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), v("s1"), v("s2")), v("l"), v("g")), v("c2")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			return mkStepOrUB(v("p"), v("tid"), v("s1"), v("l"), v("g"), v("c2"), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.seq"), x, v("s2")) })
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(4, func(pp, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tArr(tEq(boolTy(), tApp(notTermDef, sa[0]), mkBool(true)),
					mkStepOrUB(pp, tt, sa[0], ll, gg, cc2, func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.seq"), x, sa[1]) }))
			})
			hs := map[int]tStepMinorHandler{
				0: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("_", tEq(boolTy(), tApp(notTermDef, vv("s1")), mkBool(true)), func(proof.Term) proof.Term {
						return introStepOrUB(vv("p"), vv("tid"), vv("s1"), vv("l"), vv("g"), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), vv("l'"), vv("g'")),
							vv("s1'"), vv("l'"), vv("g'"), tRefl(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), vv("l'"), vv("g'"))), ps[1],
							func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.seq"), x, vv("s2")) })
					})
				},
				1: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("_", tEq(boolTy(), tApp(notTermDef, vv("s1")), mkBool(true)), func(proof.Term) proof.Term {
						return introUBOrUB(vv("p"), vv("tid"), vv("s1"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), tRefl(cfgTy(), tC("CoreGo.Config.ub")), ps[0],
							func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.seq"), x, vv("s2")) })
					})
				},
				2: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLam("hf", tEq(boolTy(), mkBool(false), mkBool(true)), func(hf proof.Term) proof.Term {
						return tFalseRec(mkStepOrUB(vv("p"), vv("tid"), tC("CoreGo.Stmt.skip"), vv("l"), vv("g"), mkRunCfg(vv("s2"), vv("l"), vv("g")), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.seq"), x, vv("s2")) }), boolFT(hf))
					})
				},
				3: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					o := tApp(tC("CoreGo.Stmt.panicRun"), vv("ve"))
					return tLam("hf", tEq(boolTy(), mkBool(false), mkBool(true)), func(hf proof.Term) proof.Term {
						return tFalseRec(mkStepOrUB(vv("p"), vv("tid"), o, vv("l"), vv("g"), mkRunCfg(o, vv("l"), vv("g")), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.seq"), x, vv("s2")) }), boolFT(hf))
					})
				},
				4: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					o := tApp(tC("CoreGo.Stmt.returnRun"), vv("res"))
					return tLam("hf", tEq(boolTy(), mkBool(false), mkBool(true)), func(hf proof.Term) proof.Term {
						return tFalseRec(mkStepOrUB(vv("p"), vv("tid"), o, vv("l"), vv("g"), mkRunCfg(o, vv("l"), vv("g")), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.seq"), x, vv("s2")) }), boolFT(hf))
					})
				},
				89: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					o := tApp(tC("CoreGo.Stmt.branch"), vv("lbl"))
					return tLam("hf", tEq(boolTy(), mkBool(false), mkBool(true)), func(hf proof.Term) proof.Term {
						return tFalseRec(mkStepOrUB(vv("p"), vv("tid"), o, vv("l"), vv("g"), mkRunCfg(o, vv("l"), vv("g")), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.seq"), x, vv("s2")) }), boolFT(hf))
					})
				},
			}
			return tApp(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), v("s1"), v("s2")), v("l"), v("g")), v("c2"), h[1]), h[0])
		})
	e.defInv("P.inv_callRun_step",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"bd", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tEq(boolTy(), tApp(notTermDef, v("bd")), mkBool(true)),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), v("bd")), v("l"), v("g")), v("c2")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			return mkStepOrUB(v("p"), v("tid"), v("bd"), v("l"), v("g"), v("c2"), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), x) })
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(27, func(pp, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tArr(tEq(boolTy(), tApp(notTermDef, sa[1]), mkBool(true)),
					mkStepOrUB(pp, tt, sa[1], ll, gg, cc2, func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.callRun"), sa[0], x) }))
			})
			dead := func(sub, l0, g0, cc proof.Term) func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				_ = sub; _ = l0; _ = g0; _ = cc
				return nil
			}
			_ = dead
			hs := map[int]tStepMinorHandler{
				65: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("_", tEq(boolTy(), tApp(notTermDef, vv("b")), mkBool(true)), func(proof.Term) proof.Term {
						return introStepOrUB(vv("p"), vv("tid"), vv("b"), vv("l"), vv("g"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), vv("b'")), vv("l'"), vv("g'")),
							vv("b'"), vv("l'"), vv("g'"), tRefl(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), vv("b'")), vv("l'"), vv("g'"))), ps[0],
							func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), x) })
					})
				},
				66: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("_", tEq(boolTy(), tApp(notTermDef, vv("b")), mkBool(true)), func(proof.Term) proof.Term {
						return introUBOrUB(vv("p"), vv("tid"), vv("b"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), tRefl(cfgTy(), tC("CoreGo.Config.ub")), ps[0],
							func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), x) })
					})
				},
				67: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					o := tApp(tC("CoreGo.Stmt.returnRun"), vv("res"))
					fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("savedLh"), vv("savedDs"), vv("savedPan"))
					l0 := mkLoc(vv("calleeH"), emptyDS, pNone, vv("vc"), mkCons(frTy(), fr, vv("fs")))
					g0 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
					cc := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("savedLh'"), vv("savedDs"), vv("savedPan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")))
					return tLam("hf", tEq(boolTy(), mkBool(false), mkBool(true)), func(hf proof.Term) proof.Term { return tFalseRec(mkStepOrUB(vv("p"), vv("tid"), o, l0, g0, cc, func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), x) }), boolFT(hf)) })
				},
				68: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					o := tApp(tC("CoreGo.Stmt.returnRun"), vv("res"))
					fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("savedLh"), vv("savedDs"), vv("savedPan"))
					l0 := mkLoc(vv("calleeH"), emptyDS, pNone, vv("vc"), mkCons(frTy(), fr, vv("fs")))
					return tLam("hf", tEq(boolTy(), mkBool(false), mkBool(true)), func(hf proof.Term) proof.Term { return tFalseRec(mkStepOrUB(vv("p"), vv("tid"), o, l0, vv("g"), tC("CoreGo.Config.ub"), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), x) }), boolFT(hf)) })
				},
				69: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					o := tApp(tC("CoreGo.Stmt.returnRun"), mkNil(exprTy()))
					fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("savedLh"), vv("savedDs"), vv("savedPan"))
					l0 := mkLoc(vv("calleeH"), emptyDS, pNone, vv("vc"), mkCons(frTy(), fr, vv("fs")))
					cc := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("savedLh"), vv("savedDs"), vv("savedPan"), vv("vc"), vv("fs")), vv("g"))
					return tLam("hf", tEq(boolTy(), mkBool(false), mkBool(true)), func(hf proof.Term) proof.Term { return tFalseRec(mkStepOrUB(vv("p"), vv("tid"), o, l0, vv("g"), cc, func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), x) }), boolFT(hf)) })
				},
				70: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					o := tC("CoreGo.Stmt.skip")
					fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("savedLh"), vv("savedDs"), vv("savedPan"))
					l0 := mkLoc(vv("calleeH"), emptyDS, pNone, vv("vc"), mkCons(frTy(), fr, vv("fs")))
					cc := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("savedLh"), vv("savedDs"), vv("savedPan"), vv("vc"), vv("fs")), vv("g"))
					return tLam("hf", tEq(boolTy(), mkBool(false), mkBool(true)), func(hf proof.Term) proof.Term { return tFalseRec(mkStepOrUB(vv("p"), vv("tid"), o, l0, vv("g"), cc, func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), x) }), boolFT(hf)) })
				},
				71: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					o := tC("CoreGo.Stmt.skip")
					l0 := mkLoc(vv("calleeH"), mkCons(defTy(), tApps(tC("CoreGo.DeferFrame.mk"), vv("funcId"), vv("argVs")), vv("rest")), pNone, vv("vc"), vv("fs"))
					cc := mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), vv("fn"))), mkLoc(vv("calleeH'"), vv("rest"), pNone, vv("vc"), vv("fs")), vv("g"))
					return tLam("hf", tEq(boolTy(), mkBool(false), mkBool(true)), func(hf proof.Term) proof.Term { return tFalseRec(mkStepOrUB(vv("p"), vv("tid"), o, l0, vv("g"), cc, func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), x) }), boolFT(hf)) })
				},
				72: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					o := tApp(tC("CoreGo.Stmt.panicRun"), vv("ve"))
					fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("savedLh"), vv("savedDs"), vv("savedPan"))
					l0 := mkLoc(vv("calleeH"), emptyDS, tApp(tC("CoreGo.PanicState.panicking"), vv("pv")), vv("vc"), mkCons(frTy(), fr, vv("fs")))
					cc := mkRunCfg(o, mkLoc(vv("savedLh"), vv("savedDs"), tApp(tC("CoreGo.PanicState.panicking"), vv("pv")), vv("vc"), vv("fs")), vv("g"))
					return tLam("hf", tEq(boolTy(), mkBool(false), mkBool(true)), func(hf proof.Term) proof.Term { return tFalseRec(mkStepOrUB(vv("p"), vv("tid"), o, l0, vv("g"), cc, func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), x) }), boolFT(hf)) })
				},
			}
			return tApp(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), v("bd")), v("l"), v("g")), v("c2"), h[1]), h[0])
		})
	e.defInv("P.inv_forRun_step",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"cOpt", optTy(exprTy())}, {"b", stmtTy()}, {"cur", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tEq(boolTy(), tApp(notTermDef, v("cur")), mkBool(true)),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("cOpt"), v("b"), v("cur")), v("l"), v("g")), v("c2")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			return mkStepOrUB(v("p"), v("tid"), v("cur"), v("l"), v("g"), v("c2"), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.forRun"), v("cOpt"), v("b"), x) })
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(28, func(pp, tt proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tArr(tEq(boolTy(), tApp(notTermDef, sa[2]), mkBool(true)),
					mkStepOrUB(pp, tt, sa[2], ll, gg, cc2, func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.forRun"), sa[0], sa[1], x) }))
			})
			hs := map[int]tStepMinorHandler{
				90: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("_", tEq(boolTy(), tApp(notTermDef, vv("cur")), mkBool(true)), func(proof.Term) proof.Term {
						return introStepOrUB(vv("p"), vv("tid"), vv("cur"), vv("l"), vv("g"), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), vv("cur'")), vv("l'"), vv("g'")),
							vv("cur'"), vv("l'"), vv("g'"), tRefl(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), vv("cur'")), vv("l'"), vv("g'"))), ps[1],
							func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), x) })
					})
				},
				91: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("_", tEq(boolTy(), tApp(notTermDef, vv("cur")), mkBool(true)), func(proof.Term) proof.Term {
						return introUBOrUB(vv("p"), vv("tid"), vv("cur"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), tRefl(cfgTy(), tC("CoreGo.Config.ub")), ps[0],
							func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), x) })
					})
				},
				92: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					o := tC("CoreGo.Stmt.skip")
					return tLam("hf", tEq(boolTy(), mkBool(false), mkBool(true)), func(hf proof.Term) proof.Term { return tFalseRec(mkStepOrUB(vv("p"), vv("tid"), o, vv("l"), vv("g"), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), vv("c"), vv("b")), vv("l"), vv("g")), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), x) }), boolFT(hf)) })
				},
				93: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					o := tApp(tC("CoreGo.Stmt.branch"), nat0)
					return tLam("hf", tEq(boolTy(), mkBool(false), mkBool(true)), func(hf proof.Term) proof.Term { return tFalseRec(mkStepOrUB(vv("p"), vv("tid"), o, vv("l"), vv("g"), mkRunCfg(tC("CoreGo.Stmt.skip"), vv("l"), vv("g")), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), x) }), boolFT(hf)) })
				},
				94: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					o := tApp(tC("CoreGo.Stmt.returnRun"), vv("res"))
					return tLam("hf", tEq(boolTy(), mkBool(false), mkBool(true)), func(hf proof.Term) proof.Term { return tFalseRec(mkStepOrUB(vv("p"), vv("tid"), o, vv("l"), vv("g"), mkRunCfg(o, vv("l"), vv("g")), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), x) }), boolFT(hf)) })
				},
				95: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					o := tApp(tC("CoreGo.Stmt.panicRun"), vv("ve"))
					return tLam("hf", tEq(boolTy(), mkBool(false), mkBool(true)), func(hf proof.Term) proof.Term { return tFalseRec(mkStepOrUB(vv("p"), vv("tid"), o, vv("l"), vv("g"), mkRunCfg(o, vv("l"), vv("g")), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), x) }), boolFT(hf)) })
				},
			}
			return tApp(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("cOpt"), v("b"), v("cur")), v("l"), v("g")), v("c2"), h[1]), h[0])
		})
	invSeqStep := tC("P.inv_seq_step"); invCallRunStep := tC("P.inv_callRun_step"); invForRunStep := tC("P.inv_forRun_step")
	invSeqK := e.def("P.inv_seq_k",
		tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"s1", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}, {"R", tProp}}, func(v func(string) proof.Term) proof.Term {
			onStepTy := tPis([]tBnd{{"sp", stmtTy()}, {"lp", locTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArr(tEq(cfgTy(), v("c2"), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), w("sp"), v("s2")), w("lp"), w("gp"))),
					tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), mkRunCfg(w("sp"), w("lp"), w("gp"))), v("R")))
			})
			onUBTy := tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), tC("CoreGo.Config.ub")), tFalse())
			return tArr(tEq(boolTy(), tApp(notTermDef, v("s1")), mkBool(true)),
				tArr(mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), v("s1"), v("s2")), v("l"), v("g")), v("c2")),
					tArr(onStepTy, tArr(onUBTy, v("R")))))
		}),
		tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"s1", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}, {"R", tProp}}, func(v func(string) proof.Term) proof.Term {
			onStepTy := tPis([]tBnd{{"sp", stmtTy()}, {"lp", locTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArr(tEq(cfgTy(), v("c2"), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), w("sp"), v("s2")), w("lp"), w("gp"))),
					tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), mkRunCfg(w("sp"), w("lp"), w("gp"))), v("R")))
			})
			onUBTy := tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), tC("CoreGo.Config.ub")), tFalse())
			return tLamPrems([]proof.Term{
				tEq(boolTy(), tApp(notTermDef, v("s1")), mkBool(true)),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), v("s1"), v("s2")), v("l"), v("g")), v("c2")),
				onStepTy, onUBTy,
			}, func(hp []proof.Term) proof.Term {
				hOr := tApps(tC("P.inv_seq_step"), v("p"), v("tid"), v("s1"), v("s2"), v("l"), v("g"), v("c2"), hp[0], hp[1])
				return elimStepOrUB(v("p"), v("tid"), v("s1"), v("l"), v("g"), v("c2"), hOr, v("R"),
					func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.seq"), x, v("s2")) },
					func(sp, lp, gp, eqC, hSt proof.Term) proof.Term { return tApps(hp[2], sp, lp, gp, eqC, hSt) },
					func(_, hSt proof.Term) proof.Term { return tFalseRec(v("R"), tApp(hp[3], hSt)) })
			})
		}))
	invCrK := e.def("P.inv_cr_k",
		tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"bd", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}, {"R", tProp}}, func(v func(string) proof.Term) proof.Term {
			onStepTy := tPis([]tBnd{{"sp", stmtTy()}, {"lp", locTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArr(tEq(cfgTy(), v("c2"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), w("sp")), w("lp"), w("gp"))),
					tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("bd"), v("l"), v("g")), mkRunCfg(w("sp"), w("lp"), w("gp"))), v("R")))
			})
			onUBTy := tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("bd"), v("l"), v("g")), tC("CoreGo.Config.ub")), tFalse())
			return tArr(tEq(boolTy(), tApp(notTermDef, v("bd")), mkBool(true)),
				tArr(mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), v("bd")), v("l"), v("g")), v("c2")),
					tArr(onStepTy, tArr(onUBTy, v("R")))))
		}),
		tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"bd", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}, {"R", tProp}}, func(v func(string) proof.Term) proof.Term {
			onStepTy := tPis([]tBnd{{"sp", stmtTy()}, {"lp", locTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArr(tEq(cfgTy(), v("c2"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), w("sp")), w("lp"), w("gp"))),
					tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("bd"), v("l"), v("g")), mkRunCfg(w("sp"), w("lp"), w("gp"))), v("R")))
			})
			onUBTy := tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("bd"), v("l"), v("g")), tC("CoreGo.Config.ub")), tFalse())
			return tLamPrems([]proof.Term{
				tEq(boolTy(), tApp(notTermDef, v("bd")), mkBool(true)),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), v("bd")), v("l"), v("g")), v("c2")),
				onStepTy, onUBTy,
			}, func(hp []proof.Term) proof.Term {
				hOr := tApps(tC("P.inv_callRun_step"), v("p"), v("tid"), v("dsts"), v("bd"), v("l"), v("g"), v("c2"), hp[0], hp[1])
				return elimStepOrUB(v("p"), v("tid"), v("bd"), v("l"), v("g"), v("c2"), hOr, v("R"),
					func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), x) },
					func(sp, lp, gp, eqC, hSt proof.Term) proof.Term { return tApps(hp[2], sp, lp, gp, eqC, hSt) },
					func(_, hSt proof.Term) proof.Term { return tFalseRec(v("R"), tApp(hp[3], hSt)) })
			})
		}))
	invFrK := e.def("P.inv_fr_k",
		tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"cOpt", optTy(exprTy())}, {"b", stmtTy()}, {"cur", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}, {"R", tProp}}, func(v func(string) proof.Term) proof.Term {
			onStepTy := tPis([]tBnd{{"sp", stmtTy()}, {"lp", locTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArr(tEq(cfgTy(), v("c2"), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("cOpt"), v("b"), w("sp")), w("lp"), w("gp"))),
					tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("cur"), v("l"), v("g")), mkRunCfg(w("sp"), w("lp"), w("gp"))), v("R")))
			})
			onUBTy := tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("cur"), v("l"), v("g")), tC("CoreGo.Config.ub")), tFalse())
			return tArr(tEq(boolTy(), tApp(notTermDef, v("cur")), mkBool(true)),
				tArr(mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("cOpt"), v("b"), v("cur")), v("l"), v("g")), v("c2")),
					tArr(onStepTy, tArr(onUBTy, v("R")))))
		}),
		tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"cOpt", optTy(exprTy())}, {"b", stmtTy()}, {"cur", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}, {"R", tProp}}, func(v func(string) proof.Term) proof.Term {
			onStepTy := tPis([]tBnd{{"sp", stmtTy()}, {"lp", locTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArr(tEq(cfgTy(), v("c2"), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("cOpt"), v("b"), w("sp")), w("lp"), w("gp"))),
					tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("cur"), v("l"), v("g")), mkRunCfg(w("sp"), w("lp"), w("gp"))), v("R")))
			})
			onUBTy := tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("cur"), v("l"), v("g")), tC("CoreGo.Config.ub")), tFalse())
			return tLamPrems([]proof.Term{
				tEq(boolTy(), tApp(notTermDef, v("cur")), mkBool(true)),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("cOpt"), v("b"), v("cur")), v("l"), v("g")), v("c2")),
				onStepTy, onUBTy,
			}, func(hp []proof.Term) proof.Term {
				hOr := tApps(tC("P.inv_forRun_step"), v("p"), v("tid"), v("cOpt"), v("b"), v("cur"), v("l"), v("g"), v("c2"), hp[0], hp[1])
				return elimStepOrUB(v("p"), v("tid"), v("cur"), v("l"), v("g"), v("c2"), hOr, v("R"),
					func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.forRun"), v("cOpt"), v("b"), x) },
					func(sp, lp, gp, eqC, hSt proof.Term) proof.Term { return tApps(hp[2], sp, lp, gp, eqC, hSt) },
					func(_, hSt proof.Term) proof.Term { return tFalseRec(v("R"), tApp(hp[3], hSt)) })
			})
		}))
	_ = invSeqK; _ = invCrK; _ = invFrK
	ubNeRunDef := e.def("P.ub_ne_run",
		tPis([]tBnd{{"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(v("s"), v("l"), v("g"))), tFalse())
		}),
		tLams([]tBnd{{"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(v("s"), v("l"), v("g"))), func(h proof.Term) proof.Term {
				pred := func(c proof.Term) proof.Term {
					return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return tProp }),
						tLam("_", stmtTy(), func(proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }) }),
						tTrue(),
						tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }),
						tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }), c)
				}
				return tEqSubst(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(v("s"), v("l"), v("g")), pred, tTrueIntro(), h)
			})
		}))
	invSeqUB := e.def("P.inv_seq_ub",
		tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"s1", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(boolTy(), tApp(notTermDef, v("s1")), mkBool(true)),
				tArr(mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), v("s1"), v("s2")), v("l"), v("g")), tC("CoreGo.Config.ub")),
					tArr(tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), tC("CoreGo.Config.ub")), tFalse()), tFalse())))
		}),
		tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"s1", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tEq(boolTy(), tApp(notTermDef, v("s1")), mkBool(true)),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), v("s1"), v("s2")), v("l"), v("g")), tC("CoreGo.Config.ub")),
				tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), tC("CoreGo.Config.ub")), tFalse()),
			}, func(hp []proof.Term) proof.Term {
				w1 := func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.seq"), x, v("s2")) }
				return tApps(invSeqK, v("p"), v("tid"), v("s1"), v("s2"), v("l"), v("g"), tC("CoreGo.Config.ub"), tFalse(), hp[0], hp[1],
					tLams([]tBnd{{"sp", stmtTy()}, {"lp", locTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
						return tLamPrems([]proof.Term{
							tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(w1(w("sp")), w("lp"), w("gp"))),
							mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), mkRunCfg(w("sp"), w("lp"), w("gp"))),
						}, func(hq []proof.Term) proof.Term { return tApps(ubNeRunDef, w1(w("sp")), w("lp"), w("gp"), hq[0]) })
					}), hp[2])
			})
		}))
	invCrUB := e.def("P.inv_cr_ub",
		tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"bd", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(boolTy(), tApp(notTermDef, v("bd")), mkBool(true)),
				tArr(mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), v("bd")), v("l"), v("g")), tC("CoreGo.Config.ub")),
					tArr(tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("bd"), v("l"), v("g")), tC("CoreGo.Config.ub")), tFalse()), tFalse())))
		}),
		tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"bd", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tEq(boolTy(), tApp(notTermDef, v("bd")), mkBool(true)),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), v("bd")), v("l"), v("g")), tC("CoreGo.Config.ub")),
				tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("bd"), v("l"), v("g")), tC("CoreGo.Config.ub")), tFalse()),
			}, func(hp []proof.Term) proof.Term {
				w1 := func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), x) }
				return tApps(invCrK, v("p"), v("tid"), v("dsts"), v("bd"), v("l"), v("g"), tC("CoreGo.Config.ub"), tFalse(), hp[0], hp[1],
					tLams([]tBnd{{"sp", stmtTy()}, {"lp", locTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
						return tLamPrems([]proof.Term{
							tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(w1(w("sp")), w("lp"), w("gp"))),
							mkStep(v("p"), v("tid"), mkRunCfg(v("bd"), v("l"), v("g")), mkRunCfg(w("sp"), w("lp"), w("gp"))),
						}, func(hq []proof.Term) proof.Term { return tApps(ubNeRunDef, w1(w("sp")), w("lp"), w("gp"), hq[0]) })
					}), hp[2])
			})
		}))
	invFrUB := e.def("P.inv_fr_ub",
		tPis([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"cOpt", optTy(exprTy())}, {"b", stmtTy()}, {"cur", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(boolTy(), tApp(notTermDef, v("cur")), mkBool(true)),
				tArr(mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("cOpt"), v("b"), v("cur")), v("l"), v("g")), tC("CoreGo.Config.ub")),
					tArr(tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("cur"), v("l"), v("g")), tC("CoreGo.Config.ub")), tFalse()), tFalse())))
		}),
		tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"cOpt", optTy(exprTy())}, {"b", stmtTy()}, {"cur", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tEq(boolTy(), tApp(notTermDef, v("cur")), mkBool(true)),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("cOpt"), v("b"), v("cur")), v("l"), v("g")), tC("CoreGo.Config.ub")),
				tArr(mkStep(v("p"), v("tid"), mkRunCfg(v("cur"), v("l"), v("g")), tC("CoreGo.Config.ub")), tFalse()),
			}, func(hp []proof.Term) proof.Term {
				w1 := func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.forRun"), v("cOpt"), v("b"), x) }
				return tApps(invFrK, v("p"), v("tid"), v("cOpt"), v("b"), v("cur"), v("l"), v("g"), tC("CoreGo.Config.ub"), tFalse(), hp[0], hp[1],
					tLams([]tBnd{{"sp", stmtTy()}, {"lp", locTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
						return tLamPrems([]proof.Term{
							tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(w1(w("sp")), w("lp"), w("gp"))),
							mkStep(v("p"), v("tid"), mkRunCfg(v("cur"), v("l"), v("g")), mkRunCfg(w("sp"), w("lp"), w("gp"))),
						}, func(hq []proof.Term) proof.Term { return tApps(ubNeRunDef, w1(w("sp")), w("lp"), w("gp"), hq[0]) })
					}), hp[2])
			})
		}))
	_ = invSeqUB; _ = invCrUB; _ = invFrUB

	_ = invSeqStep; _ = invCallRunStep; _ = invForRunStep

	// Tiny reusable cfg discriminators (emitted once as DeclDefs!)
	_ = ubNeRunDef
	retNeRunDef := e.def("P.ret_ne_run",
		tPis([]tBnd{{"rv", valTy()}, {"gp", gTy()}, {"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(cfgTy(), tApps(tC("CoreGo.Config.returned"), v("rv"), v("gp")), mkRunCfg(v("s"), v("l"), v("g"))), tFalse())
		}),
		tLams([]tBnd{{"rv", valTy()}, {"gp", gTy()}, {"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", tEq(cfgTy(), tApps(tC("CoreGo.Config.returned"), v("rv"), v("gp")), mkRunCfg(v("s"), v("l"), v("g"))), func(h proof.Term) proof.Term {
				pred := func(c proof.Term) proof.Term {
					return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return tProp }),
						tLam("_", stmtTy(), func(proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }) }),
						tFalse(),
						tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tTrue() }) }),
						tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }), c)
				}
				return tEqSubst(cfgTy(), tApps(tC("CoreGo.Config.returned"), v("rv"), v("gp")), mkRunCfg(v("s"), v("l"), v("g")), pred, tTrueIntro(), h)
			})
		}))
	panNeRunDef := e.def("P.pan_ne_run",
		tPis([]tBnd{{"pv", valTy()}, {"gp", gTy()}, {"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(cfgTy(), tApps(tC("CoreGo.Config.panicked"), v("pv"), v("gp")), mkRunCfg(v("s"), v("l"), v("g"))), tFalse())
		}),
		tLams([]tBnd{{"pv", valTy()}, {"gp", gTy()}, {"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", tEq(cfgTy(), tApps(tC("CoreGo.Config.panicked"), v("pv"), v("gp")), mkRunCfg(v("s"), v("l"), v("g"))), func(h proof.Term) proof.Term {
				pred := func(c proof.Term) proof.Term {
					return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return tProp }),
						tLam("_", stmtTy(), func(proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }) }),
						tFalse(),
						tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }),
						tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tTrue() }) }), c)
				}
				return tEqSubst(cfgTy(), tApps(tC("CoreGo.Config.panicked"), v("pv"), v("gp")), mkRunCfg(v("s"), v("l"), v("g")), pred, tTrueIntro(), h)
			})
		}))
	cfgMapDef := e.def("P.cfg_map", tArrs(tArr(stmtTy(), stmtTy()), cfgTy(), cfgTy()),
		tLams([]tBnd{{"f", tArr(stmtTy(), stmtTy())}, {"c", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return cfgTy() }),
				tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
					return tLam("lx", locTy(), func(lx proof.Term) proof.Term {
						return tLam("gx", gTy(), func(gx proof.Term) proof.Term { return mkRunCfg(tApp(v("f"), sx), lx, gx) })
					})
				}),
				tC("CoreGo.Config.ub"),
				tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tC("CoreGo.Config.ub") }) }),
				tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tC("CoreGo.Config.ub") }) }), v("c"))
		}))
	cfgLiftEq := func(wrapS func(proof.Term) proof.Term, c2T, sp, lp, gp, eqC, sNext, lNext, gNext, eqSub proof.Term) proof.Term {
		fn := tLam("sx", stmtTy(), wrapS)
		return tEqTrans(cfgTy(), c2T, mkRunCfg(wrapS(sp), lp, gp), mkRunCfg(wrapS(sNext), lNext, gNext), eqC,
			tCong(cfgTy(), cfgTy(), tApp(cfgMapDef, fn), mkRunCfg(sp, lp, gp), mkRunCfg(sNext, lNext, gNext), eqSub))
	}
	sysMapTh0Def := e.def("P.sys_map_th0", tArrs(natTy(), cfgTy(), sysCfgTy()),
		tLams([]tBnd{{"tid", natTy()}, {"c", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return sysCfgTy() }),
				tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
					return tLam("lx", locTy(), func(lx proof.Term) proof.Term {
						return tLam("gx", gTy(), func(gx proof.Term) proof.Term { return mkSysRun(mkList(thTy(), mkTh(v("tid"), sx, lx)), gx) })
					})
				}),
				tC("CoreGo.SysConfig.ub"),
				tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tC("CoreGo.SysConfig.ub") }) }),
				tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tC("CoreGo.SysConfig.ub") }) }), v("c"))
		}))
	// Reusable list/nat discriminators
	listNilNeCons := e.def("P.nil_ne_cons_th",
		tPis([]tBnd{{"h", thTy()}, {"t", ths}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEq(ths, mkNil(thTy()), mkCons(thTy(), v("h"), v("t"))), tFalse())
		}),
		tLams([]tBnd{{"h", thTy()}, {"t", ths}}, func(v func(string) proof.Term) proof.Term {
			return tLam("he", tEq(ths, mkNil(thTy()), mkCons(thTy(), v("h"), v("t"))), func(he proof.Term) proof.Term {
				isNil := func(xs proof.Term) proof.Term {
					return tApps(tC("List.rec", tL1), thTy(), tLam("_", ths, func(proof.Term) proof.Term { return tProp }),
						tTrue(), tLam("_", thTy(), func(proof.Term) proof.Term { return tLam("_", ths, func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tFalse() }) }) }), xs)
				}
				return tEqSubst(ths, mkNil(thTy()), mkCons(thTy(), v("h"), v("t")), isNil, tTrueIntro(), he)
			})
		}))
	killRendEmpty := e.def("P.kill_rend_empty",
		tPis([]tBnd{{"a", natTy()}, {"cvc", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(tC("CoreGo.ChanLookupEq"), emptyCh, v("a"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat0, mkBool(false), mkNil(chEntryTy()), v("cvc")))), tFalse())
		}),
		tLams([]tBnd{{"a", natTy()}, {"cvc", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hcl", tApps(tC("CoreGo.ChanLookupEq"), emptyCh, v("a"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat0, mkBool(false), mkNil(chEntryTy()), v("cvc")))), func(hcl proof.Term) proof.Term {
				isNone := func(o proof.Term) proof.Term {
					return tApps(tC("Option.rec", tL1), chTy(), tLam("_", optTy(chTy()), func(proof.Term) proof.Term { return tProp }), tTrue(), tLam("_", chTy(), func(proof.Term) proof.Term { return tFalse() }), o)
				}
				return tEqSubst(optTy(chTy()), mkNone(chTy()), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat0, mkBool(false), mkNil(chEntryTy()), v("cvc"))), isNone, tTrueIntro(), tApps(chLookupToFn, emptyCh, v("a"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat0, mkBool(false), mkNil(chEntryTy()), v("cvc"))), hcl))
			})
		}))
	killRendCh := e.def("P.kill_rend_ch",
		tPis([]tBnd{{"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"a", natTy()}, {"cvc2", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			cs := mkCS1(v("cl"), v("buf"), v("cvc"))
			return tArr(tApps(tC("CoreGo.ChanLookupEq"), cs, v("a"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat0, mkBool(false), mkNil(chEntryTy()), v("cvc2")))), tFalse())
		}),
		tLams([]tBnd{{"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"a", natTy()}, {"cvc2", vcTy()}}, func(v func(string) proof.Term) proof.Term {
			cs := mkCS1(v("cl"), v("buf"), v("cvc"))
			return tLam("hcl", tApps(tC("CoreGo.ChanLookupEq"), cs, v("a"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat0, mkBool(false), mkNil(chEntryTy()), v("cvc2")))), func(hcl proof.Term) proof.Term {
				clFn := tApps(chLookupToFn, cs, v("a"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat0, mkBool(false), mkNil(chEntryTy()), v("cvc2"))), hcl)
				mot := func(ax proof.Term) proof.Term {
					return tArr(tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), cs, ax), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat0, mkBool(false), mkNil(chEntryTy()), v("cvc2")))), tFalse())
				}
				zBr := tLam("hz", tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), cs, nat0), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat0, mkBool(false), mkNil(chEntryTy()), v("cvc2")))), func(hz proof.Term) proof.Term {
					getCap := func(o proof.Term) proof.Term {
						return tApps(tC("Option.rec", tL1), chTy(), tLam("_", optTy(chTy()), func(proof.Term) proof.Term { return natTy() }), nat0,
							tLam("cc", chTy(), func(cc proof.Term) proof.Term {
								return tApps(tC("CoreGo.ChanState.rec", tL1), tLam("_", chTy(), func(proof.Term) proof.Term { return natTy() }),
									tLams([]tBnd{{"cp", natTy()}, {"_", boolTy()}, {"_", bufTy}, {"_", vcTy()}}, func(w func(string) proof.Term) proof.Term { return w("cp") }), cc)
							}), o)
					}
					return natNe(2, 0, tCong(optTy(chTy()), natTy(), tLam("o", optTy(chTy()), getCap), tApps(tC("CoreGo.chanLookup"), cs, nat0), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat0, mkBool(false), mkNil(chEntryTy()), v("cvc2"))), hz))
				})
				sBr := tLam("prev", natTy(), func(prev proof.Term) proof.Term {
					return tLam("_", mot(prev), func(proof.Term) proof.Term {
						return tLam("hs", tEq(optTy(chTy()), tApps(tC("CoreGo.chanLookup"), cs, tApp(tC("Nat.succ"), prev)), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat0, mkBool(false), mkNil(chEntryTy()), v("cvc2")))), func(hs proof.Term) proof.Term {
							isNone := func(o proof.Term) proof.Term {
								return tApps(tC("Option.rec", tL1), chTy(), tLam("_", optTy(chTy()), func(proof.Term) proof.Term { return tProp }), tTrue(), tLam("_", chTy(), func(proof.Term) proof.Term { return tFalse() }), o)
							}
							return tEqSubst(optTy(chTy()), mkNone(chTy()), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat0, mkBool(false), mkNil(chEntryTy()), v("cvc2"))), isNone, tTrueIntro(), hs)
						})
					})
				})
				return tApp(tApps(tC("Nat.rec", tL0), tLam("ax", natTy(), mot), zBr, sBr, v("a")), clFn)
			})
		}))
	// Fast noGoMatch via pure Bool predicate P.hasGo : Stmt -> Bool
	tStmtBranchIH := func(idx int, resTy proof.Term, body func(args, ihs []proof.Term) proof.Term) proof.Term {
		codes := tStmtCtorTys[idx]
		ihN := tStmtIHCount(idx)
		var goFn func(i int, args []proof.Term) proof.Term
		goFn = func(i int, args []proof.Term) proof.Term {
			if i == len(codes) {
				var ihWrap func(j int, ihs []proof.Term) proof.Term
				ihWrap = func(j int, ihs []proof.Term) proof.Term {
					if j == ihN {
						return body(args, ihs)
					}
					return tLam("_ih", resTy, func(ih proof.Term) proof.Term { return ihWrap(j+1, append(ihs, ih)) })
				}
				return ihWrap(0, nil)
			}
			return tLam("_", tCodeTy[codes[i]](), func(x proof.Term) proof.Term {
				return goFn(i+1, append(args, x))
			})
		}
		return goFn(0, nil)
	}
	hasGoDef := e.def("P.hasGo", tArr(stmtTy(), boolTy()),
		tLam("s", stmtTy(), func(s proof.Term) proof.Term {
			args := []proof.Term{tLam("_", stmtTy(), func(proof.Term) proof.Term { return boolTy() })}
			for i := 0; i < 37; i++ {
				ii := i
				args = append(args, tStmtBranchIH(ii, boolTy(), func(_, ihs []proof.Term) proof.Term {
					switch ii {
					case 4: // seq
						return ihs[0]
					case 12: // go
						return mkBool(true)
					case 27: // callRun
						return ihs[0]
					case 28: // forRun
						return ihs[1]
					default:
						return mkBool(false)
					}
				}))
			}
			args = append(args, s)
			return tApps(tC("CoreGo.Stmt.rec", tL1), args...)
		}))
	noGoOfBool := e.def("P.no_go_of_bool",
		tPis([]tBnd{{"s", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}, {"sp", stmtTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(tC("CoreGo.GoMatch"), v("s"), v("fid"), v("args"), v("sp")),
				tArr(tEq(boolTy(), tApp(hasGoDef, v("s")), mkBool(false)), tFalse()))
		}),
		tLams([]tBnd{{"s", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}, {"sp", stmtTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hg", tApps(tC("CoreGo.GoMatch"), v("s"), v("fid"), v("args"), v("sp")), func(hg proof.Term) proof.Term {
				mot := tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
					return tLam("fx", natTy(), func(fx proof.Term) proof.Term {
						return tLam("ax", listTy(exprTy()), func(ax proof.Term) proof.Term {
							return tLam("spx", stmtTy(), func(spx proof.Term) proof.Term {
								return tLam("_", tApps(tC("CoreGo.GoMatch"), sx, fx, ax, spx), func(proof.Term) proof.Term {
									return tArr(tEq(boolTy(), tApp(hasGoDef, sx), mkBool(false)), tFalse())
								})
							})
						})
					})
				})
				bSt := tLams([]tBnd{{"f", natTy()}, {"a", listTy(exprTy())}}, func(func(string) proof.Term) proof.Term {
					return tLam("ht", tEq(boolTy(), mkBool(true), mkBool(false)), func(ht proof.Term) proof.Term { return boolFT(tEqSymm(boolTy(), mkBool(true), mkBool(false), ht)) })
				})
				bSq := tLams([]tBnd{{"s1", stmtTy()}, {"s1'", stmtTy()}, {"s2", stmtTy()}, {"f", natTy()}, {"a", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.GoMatch"), w("s1"), w("f"), w("a"), w("s1'")),
						tArr(tEq(boolTy(), tApp(hasGoDef, w("s1")), mkBool(false)), tFalse()),
						tEq(boolTy(), tApp(hasGoDef, w("s1")), mkBool(false)),
					}, func(hp []proof.Term) proof.Term { return tApp(hp[1], hp[2]) })
				})
				bCR := tLams([]tBnd{{"d", listTy(natTy())}, {"b", stmtTy()}, {"b'", stmtTy()}, {"f", natTy()}, {"a", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.GoMatch"), w("b"), w("f"), w("a"), w("b'")),
						tArr(tEq(boolTy(), tApp(hasGoDef, w("b")), mkBool(false)), tFalse()),
						tEq(boolTy(), tApp(hasGoDef, w("b")), mkBool(false)),
					}, func(hp []proof.Term) proof.Term { return tApp(hp[1], hp[2]) })
				})
				bFR := tLams([]tBnd{{"c", optTy(exprTy())}, {"b", stmtTy()}, {"cur", stmtTy()}, {"cur'", stmtTy()}, {"f", natTy()}, {"a", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.GoMatch"), w("cur"), w("f"), w("a"), w("cur'")),
						tArr(tEq(boolTy(), tApp(hasGoDef, w("cur")), mkBool(false)), tFalse()),
						tEq(boolTy(), tApp(hasGoDef, w("cur")), mkBool(false)),
					}, func(hp []proof.Term) proof.Term { return tApp(hp[1], hp[2]) })
				})
				return tApps(tC("CoreGo.GoMatch.rec"), mot, bSt, bSq, bCR, bFR, v("s"), v("fid"), v("args"), v("sp"), hg)
			})
		}))
	// Fast polymorphic invGoMatch wrappers for seq / callRun / stmt (used only at preNodes[goIdx]!)
	gmEqStmt := e.def("P.gm_stmt",
		tPis([]tBnd{{"f0", natTy()}, {"a0", listTy(exprTy())}, {"f", natTy()}, {"a", listTy(exprTy())}, {"sp", stmtTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(tC("CoreGo.GoMatch"), tApps(tC("CoreGo.Stmt.go"), v("f0"), v("a0")), v("f"), v("a"), v("sp")),
				tAnd(tEq(natTy(), v("f"), v("f0")), tAnd(tEq(listTy(exprTy()), v("a"), v("a0")), tEq(stmtTy(), v("sp"), tC("CoreGo.Stmt.skip")))))
		}),
		tLams([]tBnd{{"f0", natTy()}, {"a0", listTy(exprTy())}, {"f", natTy()}, {"a", listTy(exprTy())}, {"sp", stmtTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hg", tApps(tC("CoreGo.GoMatch"), tApps(tC("CoreGo.Stmt.go"), v("f0"), v("a0")), v("f"), v("a"), v("sp")), func(hg proof.Term) proof.Term {
				s := tApps(tC("CoreGo.Stmt.go"), v("f0"), v("a0"))
				mot := tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
					return tLam("fx", natTy(), func(fx proof.Term) proof.Term {
						return tLam("ax", listTy(exprTy()), func(ax proof.Term) proof.Term {
							return tLam("spx", stmtTy(), func(spx proof.Term) proof.Term {
								return tLam("_", tApps(tC("CoreGo.GoMatch"), sx, fx, ax, spx), func(proof.Term) proof.Term {
									return tArr(tEq(stmtTy(), sx, s), tAnd(tEq(natTy(), fx, v("f0")), tAnd(tEq(listTy(exprTy()), ax, v("a0")), tEq(stmtTy(), spx, tC("CoreGo.Stmt.skip")))))
								})
							})
						})
					})
				})
				sNe := func(o, he proof.Term) proof.Term {
					pred := func(x proof.Term) proof.Term {
						return tStmtMatchProp(tFalse(), map[int]func([]proof.Term) proof.Term{12: func([]proof.Term) proof.Term { return tTrue() }}, x)
					}
					return tEqSubst(stmtTy(), s, o, pred, tTrueIntro(), tEqSymm(stmtTy(), o, s, he))
				}
				bSt := tLams([]tBnd{{"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
					return tLam("he", tEq(stmtTy(), tApps(tC("CoreGo.Stmt.go"), w("fid"), w("args")), s), func(he proof.Term) proof.Term {
						projF := func(x proof.Term) proof.Term { return tStmtCasesType(x, func(proof.Term) proof.Term { return natTy() }, func(c int, _ proof.Term, ca []proof.Term) proof.Term { if c == 12 { return ca[0] }; return v("f0") }) }
						projA := func(x proof.Term) proof.Term { return tStmtCasesType(x, func(proof.Term) proof.Term { return listTy(exprTy()) }, func(c int, _ proof.Term, ca []proof.Term) proof.Term { if c == 12 { return ca[1] }; return v("a0") }) }
						hf := tEqSymm(natTy(), v("f0"), w("fid"), tCong(stmtTy(), natTy(), tLam("z", stmtTy(), projF), s, tApps(tC("CoreGo.Stmt.go"), w("fid"), w("args")), tEqSymm(stmtTy(), tApps(tC("CoreGo.Stmt.go"), w("fid"), w("args")), s, he)))
						ha := tEqSymm(listTy(exprTy()), v("a0"), w("args"), tCong(stmtTy(), listTy(exprTy()), tLam("z", stmtTy(), projA), s, tApps(tC("CoreGo.Stmt.go"), w("fid"), w("args")), tEqSymm(stmtTy(), tApps(tC("CoreGo.Stmt.go"), w("fid"), w("args")), s, he)))
						return tAndI(tEq(natTy(), w("fid"), v("f0")), tAnd(tEq(listTy(exprTy()), w("args"), v("a0")), tEq(stmtTy(), tC("CoreGo.Stmt.skip"), tC("CoreGo.Stmt.skip"))), hf,
							tAndI(tEq(listTy(exprTy()), w("args"), v("a0")), tEq(stmtTy(), tC("CoreGo.Stmt.skip"), tC("CoreGo.Stmt.skip")), ha, tRefl(stmtTy(), tC("CoreGo.Stmt.skip"))))
					})
				})
				bDead := func(tag int, w func(string) proof.Term, lhs, resSP, he proof.Term) proof.Term {
					_ = tag
					return tFalseRec(tAnd(tEq(natTy(), w("fid"), v("f0")), tAnd(tEq(listTy(exprTy()), w("args"), v("a0")), tEq(stmtTy(), resSP, tC("CoreGo.Stmt.skip")))), sNe(lhs, he))
				}
				bSq := tLams([]tBnd{{"s1", stmtTy()}, {"s1'", stmtTy()}, {"s2", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.GoMatch"), w("s1"), w("fid"), w("args"), w("s1'")),
						tArr(tEq(stmtTy(), w("s1"), s), tAnd(tEq(natTy(), w("fid"), v("f0")), tAnd(tEq(listTy(exprTy()), w("args"), v("a0")), tEq(stmtTy(), w("s1'"), tC("CoreGo.Stmt.skip"))))),
						tEq(stmtTy(), tApps(tC("CoreGo.Stmt.seq"), w("s1"), w("s2")), s),
					}, func(hp []proof.Term) proof.Term { return bDead(4, w, tApps(tC("CoreGo.Stmt.seq"), w("s1"), w("s2")), tApps(tC("CoreGo.Stmt.seq"), w("s1'"), w("s2")), hp[2]) })
				})
				bCR := tLams([]tBnd{{"d", listTy(natTy())}, {"b", stmtTy()}, {"b'", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.GoMatch"), w("b"), w("fid"), w("args"), w("b'")),
						tArr(tEq(stmtTy(), w("b"), s), tAnd(tEq(natTy(), w("fid"), v("f0")), tAnd(tEq(listTy(exprTy()), w("args"), v("a0")), tEq(stmtTy(), w("b'"), tC("CoreGo.Stmt.skip"))))),
						tEq(stmtTy(), tApps(tC("CoreGo.Stmt.callRun"), w("d"), w("b")), s),
					}, func(hp []proof.Term) proof.Term { return bDead(27, w, tApps(tC("CoreGo.Stmt.callRun"), w("d"), w("b")), tApps(tC("CoreGo.Stmt.callRun"), w("d"), w("b'")), hp[2]) })
				})
				bFR := tLams([]tBnd{{"c", optTy(exprTy())}, {"b", stmtTy()}, {"cur", stmtTy()}, {"cur'", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.GoMatch"), w("cur"), w("fid"), w("args"), w("cur'")),
						tArr(tEq(stmtTy(), w("cur"), s), tAnd(tEq(natTy(), w("fid"), v("f0")), tAnd(tEq(listTy(exprTy()), w("args"), v("a0")), tEq(stmtTy(), w("cur'"), tC("CoreGo.Stmt.skip"))))),
						tEq(stmtTy(), tApps(tC("CoreGo.Stmt.forRun"), w("c"), w("b"), w("cur")), s),
					}, func(hp []proof.Term) proof.Term { return bDead(28, w, tApps(tC("CoreGo.Stmt.forRun"), w("c"), w("b"), w("cur")), tApps(tC("CoreGo.Stmt.forRun"), w("c"), w("b"), w("cur'")), hp[2]) })
				})
				return tApps(tC("CoreGo.GoMatch.rec"), mot, bSt, bSq, bCR, bFR, s, v("f"), v("a"), v("sp"), hg, tRefl(stmtTy(), s))
			})
		}))
	var gmInvSeqDef, gmInvCRDef proof.Term
	gmInvSeqDef = e.def("P.gm_seq_inv",
		tPis([]tBnd{{"s1", stmtTy()}, {"s2", stmtTy()}, {"f", natTy()}, {"a", listTy(exprTy())}, {"sp", stmtTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(tC("CoreGo.GoMatch"), tApps(tC("CoreGo.Stmt.seq"), v("s1"), v("s2")), v("f"), v("a"), v("sp")),
				tEx(stmtTy(), tLam("s1'", stmtTy(), func(s1p proof.Term) proof.Term {
					return tAnd(tEq(stmtTy(), v("sp"), tApps(tC("CoreGo.Stmt.seq"), s1p, v("s2"))), tApps(tC("CoreGo.GoMatch"), v("s1"), v("f"), v("a"), s1p))
				})))
		}),
		tLams([]tBnd{{"s1", stmtTy()}, {"s2", stmtTy()}, {"f", natTy()}, {"a", listTy(exprTy())}, {"sp", stmtTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hg", tApps(tC("CoreGo.GoMatch"), tApps(tC("CoreGo.Stmt.seq"), v("s1"), v("s2")), v("f"), v("a"), v("sp")), func(hg proof.Term) proof.Term {
				s := tApps(tC("CoreGo.Stmt.seq"), v("s1"), v("s2"))
				mkG := func(s1x, s2x, fx, ax, spx proof.Term) proof.Term {
					return tEx(stmtTy(), tLam("s1'", stmtTy(), func(s1p proof.Term) proof.Term {
						return tAnd(tEq(stmtTy(), spx, tApps(tC("CoreGo.Stmt.seq"), s1p, s2x)), tApps(tC("CoreGo.GoMatch"), s1x, fx, ax, s1p))
					}))
				}
				mot := tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
					return tLam("fx", natTy(), func(fx proof.Term) proof.Term {
						return tLam("ax", listTy(exprTy()), func(ax proof.Term) proof.Term {
							return tLam("spx", stmtTy(), func(spx proof.Term) proof.Term {
								return tLam("_", tApps(tC("CoreGo.GoMatch"), sx, fx, ax, spx), func(proof.Term) proof.Term {
									return tArr(tEq(stmtTy(), sx, s), mkG(v("s1"), v("s2"), fx, ax, spx))
								})
							})
						})
					})
				})
				sNe := func(o, he proof.Term) proof.Term {
					pred := func(x proof.Term) proof.Term {
						return tStmtMatchProp(tFalse(), map[int]func([]proof.Term) proof.Term{4: func([]proof.Term) proof.Term { return tTrue() }}, x)
					}
					return tEqSubst(stmtTy(), s, o, pred, tTrueIntro(), tEqSymm(stmtTy(), o, s, he))
				}
				bSt := tLams([]tBnd{{"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
					return tLam("he", tEq(stmtTy(), tApps(tC("CoreGo.Stmt.go"), w("fid"), w("args")), s), func(he proof.Term) proof.Term {
						return tFalseRec(mkG(v("s1"), v("s2"), w("fid"), w("args"), tC("CoreGo.Stmt.skip")), sNe(tApps(tC("CoreGo.Stmt.go"), w("fid"), w("args")), he))
					})
				})
				bSq := tLams([]tBnd{{"x1", stmtTy()}, {"x1'", stmtTy()}, {"x2", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.GoMatch"), w("x1"), w("fid"), w("args"), w("x1'")),
						tArr(tEq(stmtTy(), w("x1"), s), mkG(v("s1"), v("s2"), w("fid"), w("args"), w("x1'"))),
						tEq(stmtTy(), tApps(tC("CoreGo.Stmt.seq"), w("x1"), w("x2")), s),
					}, func(hp []proof.Term) proof.Term {
						p0 := func(x proof.Term) proof.Term { return tStmtCasesType(x, func(proof.Term) proof.Term { return stmtTy() }, func(c int, _ proof.Term, ca []proof.Term) proof.Term { if c == 4 { return ca[0] }; return v("s1") }) }
						p1 := func(x proof.Term) proof.Term { return tStmtCasesType(x, func(proof.Term) proof.Term { return stmtTy() }, func(c int, _ proof.Term, ca []proof.Term) proof.Term { if c == 4 { return ca[1] }; return v("s2") }) }
						eq1 := tEqSymm(stmtTy(), v("s1"), w("x1"), tCong(stmtTy(), stmtTy(), tLam("z", stmtTy(), p0), s, tApps(tC("CoreGo.Stmt.seq"), w("x1"), w("x2")), tEqSymm(stmtTy(), tApps(tC("CoreGo.Stmt.seq"), w("x1"), w("x2")), s, hp[2])))
						eq2 := tEqSymm(stmtTy(), v("s2"), w("x2"), tCong(stmtTy(), stmtTy(), tLam("z", stmtTy(), p1), s, tApps(tC("CoreGo.Stmt.seq"), w("x1"), w("x2")), tEqSymm(stmtTy(), tApps(tC("CoreGo.Stmt.seq"), w("x1"), w("x2")), s, hp[2])))
						hgm := tEqSubst(stmtTy(), w("x1"), v("s1"), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), z, w("fid"), w("args"), w("x1'")) }, hp[0], eq1)
						eqSP := tCong(stmtTy(), stmtTy(), tLam("z", stmtTy(), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.seq"), w("x1'"), z) }), w("x2"), v("s2"), eq2)
						pred := tLam("s1'", stmtTy(), func(s1p proof.Term) proof.Term {
							return tAnd(tEq(stmtTy(), tApps(tC("CoreGo.Stmt.seq"), w("x1'"), w("x2")), tApps(tC("CoreGo.Stmt.seq"), s1p, v("s2"))), tApps(tC("CoreGo.GoMatch"), v("s1"), w("fid"), w("args"), s1p))
						})
						return tExI(stmtTy(), pred, w("x1'"), tAndI(tEq(stmtTy(), tApps(tC("CoreGo.Stmt.seq"), w("x1'"), w("x2")), tApps(tC("CoreGo.Stmt.seq"), w("x1'"), v("s2"))), tApps(tC("CoreGo.GoMatch"), v("s1"), w("fid"), w("args"), w("x1'")), eqSP, hgm))
					})
				})
				bCR := tLams([]tBnd{{"d", listTy(natTy())}, {"b", stmtTy()}, {"b'", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.GoMatch"), w("b"), w("fid"), w("args"), w("b'")),
						tArr(tEq(stmtTy(), w("b"), s), mkG(v("s1"), v("s2"), w("fid"), w("args"), w("b'"))),
						tEq(stmtTy(), tApps(tC("CoreGo.Stmt.callRun"), w("d"), w("b")), s),
					}, func(hp []proof.Term) proof.Term { return tFalseRec(mkG(v("s1"), v("s2"), w("fid"), w("args"), tApps(tC("CoreGo.Stmt.callRun"), w("d"), w("b'"))), sNe(tApps(tC("CoreGo.Stmt.callRun"), w("d"), w("b")), hp[2])) })
				})
				bFR := tLams([]tBnd{{"c", optTy(exprTy())}, {"b", stmtTy()}, {"cur", stmtTy()}, {"cur'", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.GoMatch"), w("cur"), w("fid"), w("args"), w("cur'")),
						tArr(tEq(stmtTy(), w("cur"), s), mkG(v("s1"), v("s2"), w("fid"), w("args"), w("cur'"))),
						tEq(stmtTy(), tApps(tC("CoreGo.Stmt.forRun"), w("c"), w("b"), w("cur")), s),
					}, func(hp []proof.Term) proof.Term { return tFalseRec(mkG(v("s1"), v("s2"), w("fid"), w("args"), tApps(tC("CoreGo.Stmt.forRun"), w("c"), w("b"), w("cur'"))), sNe(tApps(tC("CoreGo.Stmt.forRun"), w("c"), w("b"), w("cur")), hp[2])) })
				})
				return tApps(tC("CoreGo.GoMatch.rec"), mot, bSt, bSq, bCR, bFR, s, v("f"), v("a"), v("sp"), hg, tRefl(stmtTy(), s))
			})
		}))
	gmInvCRDef = e.def("P.gm_cr_inv",
		tPis([]tBnd{{"d", listTy(natTy())}, {"b", stmtTy()}, {"f", natTy()}, {"a", listTy(exprTy())}, {"sp", stmtTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(tC("CoreGo.GoMatch"), tApps(tC("CoreGo.Stmt.callRun"), v("d"), v("b")), v("f"), v("a"), v("sp")),
				tEx(stmtTy(), tLam("b'", stmtTy(), func(bp proof.Term) proof.Term {
					return tAnd(tEq(stmtTy(), v("sp"), tApps(tC("CoreGo.Stmt.callRun"), v("d"), bp)), tApps(tC("CoreGo.GoMatch"), v("b"), v("f"), v("a"), bp))
				})))
		}),
		tLams([]tBnd{{"d", listTy(natTy())}, {"b", stmtTy()}, {"f", natTy()}, {"a", listTy(exprTy())}, {"sp", stmtTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hg", tApps(tC("CoreGo.GoMatch"), tApps(tC("CoreGo.Stmt.callRun"), v("d"), v("b")), v("f"), v("a"), v("sp")), func(hg proof.Term) proof.Term {
				s := tApps(tC("CoreGo.Stmt.callRun"), v("d"), v("b"))
				mkG := func(dx, bx, fx, ax, spx proof.Term) proof.Term {
					return tEx(stmtTy(), tLam("b'", stmtTy(), func(bp proof.Term) proof.Term {
						return tAnd(tEq(stmtTy(), spx, tApps(tC("CoreGo.Stmt.callRun"), dx, bp)), tApps(tC("CoreGo.GoMatch"), bx, fx, ax, bp))
					}))
				}
				mot := tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
					return tLam("fx", natTy(), func(fx proof.Term) proof.Term {
						return tLam("ax", listTy(exprTy()), func(ax proof.Term) proof.Term {
							return tLam("spx", stmtTy(), func(spx proof.Term) proof.Term {
								return tLam("_", tApps(tC("CoreGo.GoMatch"), sx, fx, ax, spx), func(proof.Term) proof.Term {
									return tArr(tEq(stmtTy(), sx, s), mkG(v("d"), v("b"), fx, ax, spx))
								})
							})
						})
					})
				})
				sNe := func(o, he proof.Term) proof.Term {
					pred := func(x proof.Term) proof.Term {
						return tStmtMatchProp(tFalse(), map[int]func([]proof.Term) proof.Term{27: func([]proof.Term) proof.Term { return tTrue() }}, x)
					}
					return tEqSubst(stmtTy(), s, o, pred, tTrueIntro(), tEqSymm(stmtTy(), o, s, he))
				}
				bSt := tLams([]tBnd{{"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
					return tLam("he", tEq(stmtTy(), tApps(tC("CoreGo.Stmt.go"), w("fid"), w("args")), s), func(he proof.Term) proof.Term {
						return tFalseRec(mkG(v("d"), v("b"), w("fid"), w("args"), tC("CoreGo.Stmt.skip")), sNe(tApps(tC("CoreGo.Stmt.go"), w("fid"), w("args")), he))
					})
				})
				bSq := tLams([]tBnd{{"x1", stmtTy()}, {"x1'", stmtTy()}, {"x2", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.GoMatch"), w("x1"), w("fid"), w("args"), w("x1'")),
						tArr(tEq(stmtTy(), w("x1"), s), mkG(v("d"), v("b"), w("fid"), w("args"), w("x1'"))),
						tEq(stmtTy(), tApps(tC("CoreGo.Stmt.seq"), w("x1"), w("x2")), s),
					}, func(hp []proof.Term) proof.Term { return tFalseRec(mkG(v("d"), v("b"), w("fid"), w("args"), tApps(tC("CoreGo.Stmt.seq"), w("x1'"), w("x2"))), sNe(tApps(tC("CoreGo.Stmt.seq"), w("x1"), w("x2")), hp[2])) })
				})
				bCR := tLams([]tBnd{{"dx", listTy(natTy())}, {"bx", stmtTy()}, {"bp", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.GoMatch"), w("bx"), w("fid"), w("args"), w("bp")),
						tArr(tEq(stmtTy(), w("bx"), s), mkG(v("d"), v("b"), w("fid"), w("args"), w("bp"))),
						tEq(stmtTy(), tApps(tC("CoreGo.Stmt.callRun"), w("dx"), w("bx")), s),
					}, func(hp []proof.Term) proof.Term {
						p0 := func(x proof.Term) proof.Term { return tStmtCasesType(x, func(proof.Term) proof.Term { return listTy(natTy()) }, func(c int, _ proof.Term, ca []proof.Term) proof.Term { if c == 27 { return ca[0] }; return v("d") }) }
						p1 := func(x proof.Term) proof.Term { return tStmtCasesType(x, func(proof.Term) proof.Term { return stmtTy() }, func(c int, _ proof.Term, ca []proof.Term) proof.Term { if c == 27 { return ca[1] }; return v("b") }) }
						eq0 := tEqSymm(listTy(natTy()), v("d"), w("dx"), tCong(stmtTy(), listTy(natTy()), tLam("z", stmtTy(), p0), s, tApps(tC("CoreGo.Stmt.callRun"), w("dx"), w("bx")), tEqSymm(stmtTy(), tApps(tC("CoreGo.Stmt.callRun"), w("dx"), w("bx")), s, hp[2])))
						eq1 := tEqSymm(stmtTy(), v("b"), w("bx"), tCong(stmtTy(), stmtTy(), tLam("z", stmtTy(), p1), s, tApps(tC("CoreGo.Stmt.callRun"), w("dx"), w("bx")), tEqSymm(stmtTy(), tApps(tC("CoreGo.Stmt.callRun"), w("dx"), w("bx")), s, hp[2])))
						hgm := tEqSubst(stmtTy(), w("bx"), v("b"), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), z, w("fid"), w("args"), w("bp")) }, hp[0], eq1)
						eqSP := tCong(listTy(natTy()), stmtTy(), tLam("z", listTy(natTy()), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.callRun"), z, w("bp")) }), w("dx"), v("d"), eq0)
						pred := tLam("b'", stmtTy(), func(bp proof.Term) proof.Term {
							return tAnd(tEq(stmtTy(), tApps(tC("CoreGo.Stmt.callRun"), w("dx"), w("bp")), tApps(tC("CoreGo.Stmt.callRun"), v("d"), bp)), tApps(tC("CoreGo.GoMatch"), v("b"), w("fid"), w("args"), bp))
						})
						return tExI(stmtTy(), pred, w("bp"), tAndI(tEq(stmtTy(), tApps(tC("CoreGo.Stmt.callRun"), w("dx"), w("bp")), tApps(tC("CoreGo.Stmt.callRun"), v("d"), w("bp"))), tApps(tC("CoreGo.GoMatch"), v("b"), w("fid"), w("args"), w("bp")), eqSP, hgm))
					})
				})
				bFR := tLams([]tBnd{{"c", optTy(exprTy())}, {"b", stmtTy()}, {"cur", stmtTy()}, {"cur'", stmtTy()}, {"fid", natTy()}, {"args", listTy(exprTy())}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.GoMatch"), w("cur"), w("fid"), w("args"), w("cur'")),
						tArr(tEq(stmtTy(), w("cur"), s), mkG(v("d"), v("b"), w("fid"), w("args"), w("cur'"))),
						tEq(stmtTy(), tApps(tC("CoreGo.Stmt.forRun"), w("c"), w("b"), w("cur")), s),
					}, func(hp []proof.Term) proof.Term { return tFalseRec(mkG(v("d"), v("b"), w("fid"), w("args"), tApps(tC("CoreGo.Stmt.forRun"), w("c"), w("b"), w("cur'"))), sNe(tApps(tC("CoreGo.Stmt.forRun"), w("c"), w("b"), w("cur")), hp[2])) })
				})
				return tApps(tC("CoreGo.GoMatch.rec"), mot, bSt, bSq, bCR, bFR, s, v("f"), v("a"), v("sp"), hg, tRefl(stmtTy(), s))
			})
		}))
	// Fast recursive GoMatch inversion using gmEqStmt / gmInvSeqDef / gmInvCRDef!
	var invGMFast func(s, fT, aT, spT, hg, goal proof.Term, k func(f0, a0, sp0, eqF, eqA, eqSP proof.Term) proof.Term) proof.Term
	invGMFast = func(s, fT, aT, spT, hg, goal proof.Term, k func(f0, a0, sp0, eqF, eqA, eqSP proof.Term) proof.Term) proof.Term {
		hd, as := tUnfold(s)
		nm, _ := tConstName(hd)
		switch nm {
		case "CoreGo.Stmt.go":
			h := tApps(gmEqStmt, as[0], as[1], fT, aT, spT, hg)
			eqF := tAndL(tEq(natTy(), fT, as[0]), tAnd(tEq(listTy(exprTy()), aT, as[1]), tEq(stmtTy(), spT, tC("CoreGo.Stmt.skip"))), h)
			r := tAndR(tEq(natTy(), fT, as[0]), tAnd(tEq(listTy(exprTy()), aT, as[1]), tEq(stmtTy(), spT, tC("CoreGo.Stmt.skip"))), h)
			eqA := tAndL(tEq(listTy(exprTy()), aT, as[1]), tEq(stmtTy(), spT, tC("CoreGo.Stmt.skip")), r)
			eqS := tAndR(tEq(listTy(exprTy()), aT, as[1]), tEq(stmtTy(), spT, tC("CoreGo.Stmt.skip")), r)
			return k(as[0], as[1], tC("CoreGo.Stmt.skip"), eqF, eqA, eqS)
		case "CoreGo.Stmt.seq":
			pred := tLam("s1'", stmtTy(), func(s1p proof.Term) proof.Term {
				return tAnd(tEq(stmtTy(), spT, tApps(tC("CoreGo.Stmt.seq"), s1p, as[1])), tApps(tC("CoreGo.GoMatch"), as[0], fT, aT, s1p))
			})
			return tExRec(stmtTy(), pred, goal, tLam("s1'", stmtTy(), func(s1p proof.Term) proof.Term {
				return tLam("hp", tAnd(tEq(stmtTy(), spT, tApps(tC("CoreGo.Stmt.seq"), s1p, as[1])), tApps(tC("CoreGo.GoMatch"), as[0], fT, aT, s1p)), func(hp proof.Term) proof.Term {
					e1 := tAndL(tEq(stmtTy(), spT, tApps(tC("CoreGo.Stmt.seq"), s1p, as[1])), tApps(tC("CoreGo.GoMatch"), as[0], fT, aT, s1p), hp)
					hg1 := tAndR(tEq(stmtTy(), spT, tApps(tC("CoreGo.Stmt.seq"), s1p, as[1])), tApps(tC("CoreGo.GoMatch"), as[0], fT, aT, s1p), hp)
					return invGMFast(as[0], fT, aT, s1p, hg1, goal, func(f0, a0, sp0, eqF, eqA, eqSP0 proof.Term) proof.Term {
						return k(f0, a0, tApps(tC("CoreGo.Stmt.seq"), sp0, as[1]), eqF, eqA,
							tEqTrans(stmtTy(), spT, tApps(tC("CoreGo.Stmt.seq"), s1p, as[1]), tApps(tC("CoreGo.Stmt.seq"), sp0, as[1]), e1,
								tCong(stmtTy(), stmtTy(), tLam("z", stmtTy(), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.seq"), z, as[1]) }), s1p, sp0, eqSP0)))
					})
				})
			}), tApps(gmInvSeqDef, as[0], as[1], fT, aT, spT, hg))
		case "CoreGo.Stmt.callRun":
			pred := tLam("b'", stmtTy(), func(bp proof.Term) proof.Term {
				return tAnd(tEq(stmtTy(), spT, tApps(tC("CoreGo.Stmt.callRun"), as[0], bp)), tApps(tC("CoreGo.GoMatch"), as[1], fT, aT, bp))
			})
			return tExRec(stmtTy(), pred, goal, tLam("b'", stmtTy(), func(bp proof.Term) proof.Term {
				return tLam("hp", tAnd(tEq(stmtTy(), spT, tApps(tC("CoreGo.Stmt.callRun"), as[0], bp)), tApps(tC("CoreGo.GoMatch"), as[1], fT, aT, bp)), func(hp proof.Term) proof.Term {
					e1 := tAndL(tEq(stmtTy(), spT, tApps(tC("CoreGo.Stmt.callRun"), as[0], bp)), tApps(tC("CoreGo.GoMatch"), as[1], fT, aT, bp), hp)
					hg1 := tAndR(tEq(stmtTy(), spT, tApps(tC("CoreGo.Stmt.callRun"), as[0], bp)), tApps(tC("CoreGo.GoMatch"), as[1], fT, aT, bp), hp)
					return invGMFast(as[1], fT, aT, bp, hg1, goal, func(f0, a0, sp0, eqF, eqA, eqSP0 proof.Term) proof.Term {
						return k(f0, a0, tApps(tC("CoreGo.Stmt.callRun"), as[0], sp0), eqF, eqA,
							tEqTrans(stmtTy(), spT, tApps(tC("CoreGo.Stmt.callRun"), as[0], bp), tApps(tC("CoreGo.Stmt.callRun"), as[0], sp0), e1,
								tCong(stmtTy(), stmtTy(), tLam("z", stmtTy(), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.callRun"), as[0], z) }), bp, sp0, eqSP0)))
					})
				})
			}), tApps(gmInvCRDef, as[0], as[1], fT, aT, spT, hg))
		default:
			panic("invGMFast unexpected: " + nm)
		}
	}

	// Cached pure-DeclDef context inversion (P.wi_k), UB inversion (P.wub_k), and step lifting (P.cl_k).
	type ctxFrame struct {
		kind string // "seq", "cr", "fr"
		args []proof.Term
	}
	splitCtx := func(s proof.Term) ([]ctxFrame, proof.Term) {
		var fs []ctxFrame
		cur := s
		for {
			hd, as := tUnfold(cur)
			nm, _ := tConstName(hd)
			if nm == "CoreGo.Stmt.seq" {
				hd1, _ := tUnfold(as[0])
				nm1, _ := tConstName(hd1)
				if nm1 == "CoreGo.Stmt.skip" || nm1 == "CoreGo.Stmt.branch" || nm1 == "CoreGo.Stmt.returnRun" {
					break
				}
				fs = append(fs, ctxFrame{kind: "seq", args: []proof.Term{as[1]}})
				cur = as[0]
			} else if nm == "CoreGo.Stmt.callRun" {
				hdB, _ := tUnfold(as[1])
				if nmB, _ := tConstName(hdB); nmB == "CoreGo.Stmt.returnRun" {
					break
				}
				fs = append(fs, ctxFrame{kind: "cr", args: []proof.Term{as[0]}})
				cur = as[1]
			} else if nm == "CoreGo.Stmt.forRun" {
				hdC, _ := tUnfold(as[2])
				nmC, _ := tConstName(hdC)
				if nmC == "CoreGo.Stmt.skip" || nmC == "CoreGo.Stmt.branch" {
					break
				}
				fs = append(fs, ctxFrame{kind: "fr", args: []proof.Term{as[0], as[1]}})
				cur = as[2]
			} else {
				break
			}
		}
		return fs, cur
	}
	applyCtxFrames := func(fs []ctxFrame, x proof.Term) proof.Term {
		cur := x
		for i := len(fs) - 1; i >= 0; i-- {
			f := fs[i]
			switch f.kind {
			case "seq":
				cur = tApps(tC("CoreGo.Stmt.seq"), cur, f.args[0])
			case "cr":
				cur = tApps(tC("CoreGo.Stmt.callRun"), f.args[0], cur)
			case "fr":
				cur = tApps(tC("CoreGo.Stmt.forRun"), f.args[0], f.args[1], cur)
			}
		}
		return cur
	}
	ctxKey := func(fs []ctxFrame, leaf proof.Term) string {
		var sb strings.Builder
		for _, f := range fs {
			sb.WriteString(f.kind)
			sb.WriteByte('[')
			for _, a := range f.args {
				termKey(a, &sb)
				sb.WriteByte(',')
			}
			sb.WriteByte(']')
		}
		sb.WriteByte('|')
		termKey(leaf, &sb)
		return sb.String()
	}
	wiCache := map[string]proof.Term{}
	wubCache := map[string]proof.Term{}
	clCache := map[string]proof.Term{}
	var getWUB func(fs []ctxFrame, leaf proof.Term) proof.Term
	getWI := func(fs []ctxFrame, leaf proof.Term) proof.Term {
		k := ctxKey(fs, leaf)
		if c, ok := wiCache[k]; ok {
			return c
		}
		fullS := applyCtxFrames(fs, leaf)
		def := e.def(fmt.Sprintf("P.wi_%d", len(wiCache)),
			tPis([]tBnd{{"tid", natTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}, {"R", tProp}}, func(v func(string) proof.Term) proof.Term {
				onSt := tPis([]tBnd{{"sp", stmtTy()}, {"lp", locTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
					return tArrs(tEq(cfgTy(), v("c2"), mkRunCfg(applyCtxFrames(fs, w("sp")), w("lp"), w("gp"))),
						mkStep(p, v("tid"), mkRunCfg(leaf, v("l"), v("g")), mkRunCfg(w("sp"), w("lp"), w("gp"))), v("R"))
				})
				onUB := tArr(mkStep(p, v("tid"), mkRunCfg(leaf, v("l"), v("g")), tC("CoreGo.Config.ub")), tFalse())
				return tArrs(mkStep(p, v("tid"), mkRunCfg(fullS, v("l"), v("g")), v("c2")), onSt, onUB, v("R"))
			}),
			tLams([]tBnd{{"tid", natTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}, {"R", tProp}}, func(v func(string) proof.Term) proof.Term {
				onSt := tPis([]tBnd{{"sp", stmtTy()}, {"lp", locTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
					return tArrs(tEq(cfgTy(), v("c2"), mkRunCfg(applyCtxFrames(fs, w("sp")), w("lp"), w("gp"))),
						mkStep(p, v("tid"), mkRunCfg(leaf, v("l"), v("g")), mkRunCfg(w("sp"), w("lp"), w("gp"))), v("R"))
				})
				onUB := tArr(mkStep(p, v("tid"), mkRunCfg(leaf, v("l"), v("g")), tC("CoreGo.Config.ub")), tFalse())
				return tLamPrems([]proof.Term{
					mkStep(p, v("tid"), mkRunCfg(fullS, v("l"), v("g")), v("c2")), onSt, onUB,
				}, func(hp []proof.Term) proof.Term {
					var buildUB func(i int, h proof.Term) proof.Term
					buildUB = func(i int, h proof.Term) proof.Term {
						if i == len(fs) {
							return tApp(hp[2], h)
						}
						sub := applyCtxFrames(fs[i+1:], leaf)
						f := fs[i]
						var kDef proof.Term
						var args []proof.Term
						switch f.kind {
						case "seq":
							kDef = invSeqUB
							args = []proof.Term{p, v("tid"), sub, f.args[0], v("l"), v("g")}
						case "cr":
							kDef = invCrUB
							args = []proof.Term{p, v("tid"), f.args[0], sub, v("l"), v("g")}
						case "fr":
							kDef = invFrUB
							args = []proof.Term{p, v("tid"), f.args[0], f.args[1], sub, v("l"), v("g")}
						}
						args = append(args, tRefl(boolTy(), mkBool(true)), h,
							tLam("hSub", mkStep(p, v("tid"), mkRunCfg(sub, v("l"), v("g")), tC("CoreGo.Config.ub")), func(hSub proof.Term) proof.Term {
								return buildUB(i+1, hSub)
							}))
						return tApps(kDef, args...)
					}
					var buildSt func(i int, curC2, h proof.Term, liftEq func(sp, lp, gp, eq proof.Term) proof.Term) proof.Term
					buildSt = func(i int, curC2, h proof.Term, liftEq func(sp, lp, gp, eq proof.Term) proof.Term) proof.Term {
						if i == len(fs) {
							return tApps(hp[1],
								proof.Term{}, proof.Term{}, proof.Term{}) // never called directly
						}
						sub := applyCtxFrames(fs[i+1:], leaf)
						f := fs[i]
						var w1 func(x proof.Term) proof.Term
						var kDef proof.Term
						var args []proof.Term
						switch f.kind {
						case "seq":
							w1 = func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.seq"), x, f.args[0]) }
							kDef = invSeqK
							args = []proof.Term{p, v("tid"), sub, f.args[0], v("l"), v("g"), curC2, v("R")}
						case "cr":
							w1 = func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.callRun"), f.args[0], x) }
							kDef = invCrK
							args = []proof.Term{p, v("tid"), f.args[0], sub, v("l"), v("g"), curC2, v("R")}
						case "fr":
							w1 = func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.forRun"), f.args[0], f.args[1], x) }
							kDef = invFrK
							args = []proof.Term{p, v("tid"), f.args[0], f.args[1], sub, v("l"), v("g"), curC2, v("R")}
						}
						args = append(args, tRefl(boolTy(), mkBool(true)), h,
							tLams([]tBnd{{"sp", stmtTy()}, {"lp", locTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
								return tLamPrems([]proof.Term{
									tEq(cfgTy(), curC2, mkRunCfg(w1(w("sp")), w("lp"), w("gp"))),
									mkStep(p, v("tid"), mkRunCfg(sub, v("l"), v("g")), mkRunCfg(w("sp"), w("lp"), w("gp"))),
								}, func(hq []proof.Term) proof.Term {
									if i+1 == len(fs) {
										return tApps(hp[1], w("sp"), w("lp"), w("gp"), liftEq(w1(w("sp")), w("lp"), w("gp"), hq[0]), hq[1])
									}
									return buildSt(i+1, mkRunCfg(w("sp"), w("lp"), w("gp")), hq[1], func(sw, lw, gw, eqSub proof.Term) proof.Term {
										return liftEq(w1(sw), lw, gw, cfgLiftEq(w1, curC2, w("sp"), w("lp"), w("gp"), hq[0], sw, lw, gw, eqSub))
									})
								})
							}),
							tLam("hSub", mkStep(p, v("tid"), mkRunCfg(sub, v("l"), v("g")), tC("CoreGo.Config.ub")), func(hSub proof.Term) proof.Term {
								if i+1 == len(fs) {
									return tApp(hp[2], hSub)
								}
								return tApps(getWUB(fs[i+1:], leaf), v("tid"), v("l"), v("g"), hSub, hp[2])
							}))
						return tApps(kDef, args...)
					}
					return buildSt(0, v("c2"), hp[0], func(_, _, _, eq proof.Term) proof.Term { return eq })
				})
			}))
		wiCache[k] = def
		return def
	}
	getWUB = func(fs []ctxFrame, leaf proof.Term) proof.Term {
		k := ctxKey(fs, leaf)
		if c, ok := wubCache[k]; ok {
			return c
		}
		fullS := applyCtxFrames(fs, leaf)
		def := e.def(fmt.Sprintf("P.wub_%d", len(wubCache)),
			tPis([]tBnd{{"tid", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
				onUB := tArr(mkStep(p, v("tid"), mkRunCfg(leaf, v("l"), v("g")), tC("CoreGo.Config.ub")), tFalse())
				return tArrs(mkStep(p, v("tid"), mkRunCfg(fullS, v("l"), v("g")), tC("CoreGo.Config.ub")), onUB, tFalse())
			}),
			tLams([]tBnd{{"tid", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
				onUB := tArr(mkStep(p, v("tid"), mkRunCfg(leaf, v("l"), v("g")), tC("CoreGo.Config.ub")), tFalse())
				return tLamPrems([]proof.Term{
					mkStep(p, v("tid"), mkRunCfg(fullS, v("l"), v("g")), tC("CoreGo.Config.ub")), onUB,
				}, func(hp []proof.Term) proof.Term {
					var buildUB func(i int, h proof.Term) proof.Term
					buildUB = func(i int, h proof.Term) proof.Term {
						if i == len(fs) {
							return tApp(hp[1], h)
						}
						sub := applyCtxFrames(fs[i+1:], leaf)
						f := fs[i]
						var kDef proof.Term
						var args []proof.Term
						switch f.kind {
						case "seq":
							kDef = invSeqUB
							args = []proof.Term{p, v("tid"), sub, f.args[0], v("l"), v("g")}
						case "cr":
							kDef = invCrUB
							args = []proof.Term{p, v("tid"), f.args[0], sub, v("l"), v("g")}
						case "fr":
							kDef = invFrUB
							args = []proof.Term{p, v("tid"), f.args[0], f.args[1], sub, v("l"), v("g")}
						}
						args = append(args, tRefl(boolTy(), mkBool(true)), h,
							tLam("hSub", mkStep(p, v("tid"), mkRunCfg(sub, v("l"), v("g")), tC("CoreGo.Config.ub")), func(hSub proof.Term) proof.Term {
								return buildUB(i+1, hSub)
							}))
						return tApps(kDef, args...)
					}
					return buildUB(0, hp[0])
				})
			}))
		wubCache[k] = def
		return def
	}
	getCL := func(fs []ctxFrame, leaf proof.Term) proof.Term {
		k := ctxKey(fs, leaf)
		if c, ok := clCache[k]; ok {
			return c
		}
		fullS := applyCtxFrames(fs, leaf)
		def := e.def(fmt.Sprintf("P.cl_%d", len(clCache)),
			tPis([]tBnd{{"tid", natTy()}, {"sp", stmtTy()}, {"l1", locTy()}, {"l2", locTy()}, {"g1", gTy()}, {"g2", gTy()}}, func(v func(string) proof.Term) proof.Term {
				return tArr(mkStep(p, v("tid"), mkRunCfg(leaf, v("l1"), v("g1")), mkRunCfg(v("sp"), v("l2"), v("g2"))),
					mkStep(p, v("tid"), mkRunCfg(fullS, v("l1"), v("g1")), mkRunCfg(applyCtxFrames(fs, v("sp")), v("l2"), v("g2"))))
			}),
			tLams([]tBnd{{"tid", natTy()}, {"sp", stmtTy()}, {"l1", locTy()}, {"l2", locTy()}, {"g1", gTy()}, {"g2", gTy()}}, func(v func(string) proof.Term) proof.Term {
				return tLam("h", mkStep(p, v("tid"), mkRunCfg(leaf, v("l1"), v("g1")), mkRunCfg(v("sp"), v("l2"), v("g2"))), func(h proof.Term) proof.Term {
					curH := h
					curIn := leaf
					curOut := v("sp")
					for i := len(fs) - 1; i >= 0; i-- {
						f := fs[i]
						switch f.kind {
						case "seq":
							curH = tApps(tC("CoreGo.Step.stepSeqLeft"), p, v("tid"), curIn, curOut, f.args[0], v("l1"), v("l2"), v("g1"), v("g2"),
								tApps(tC("CoreGo.CanSeqLeftEq.mk"), curIn, mkBool(true), tRefl(boolTy(), mkBool(true))), curH)
							curIn = tApps(tC("CoreGo.Stmt.seq"), curIn, f.args[0])
							curOut = tApps(tC("CoreGo.Stmt.seq"), curOut, f.args[0])
						case "cr":
							curH = tApps(tC("CoreGo.Step.stepCallRunStep"), p, v("tid"), f.args[0], curIn, curOut, v("l1"), v("l2"), v("g1"), v("g2"), curH)
							curIn = tApps(tC("CoreGo.Stmt.callRun"), f.args[0], curIn)
							curOut = tApps(tC("CoreGo.Stmt.callRun"), f.args[0], curOut)
						case "fr":
							curH = tApps(tC("CoreGo.Step.stepForRunStep"), p, v("tid"), f.args[0], f.args[1], curIn, curOut, v("l1"), v("l2"), v("g1"), v("g2"),
								tApps(tC("CoreGo.CanSeqLeftEq.mk"), curIn, mkBool(true), tRefl(boolTy(), mkBool(true))), curH)
							curIn = tApps(tC("CoreGo.Stmt.forRun"), f.args[0], f.args[1], curIn)
							curOut = tApps(tC("CoreGo.Stmt.forRun"), f.args[0], f.args[1], curOut)
						}
					}
					return curH
				})
			}))
		clCache[k] = def
		return def
	}
	_ = getWI; _ = getWUB; _ = getCL
	// Linear O(depth) proof that Step p tid (s, l, g) ub -> False (zero exponential branching!)
	var proveNoUB func(n pNode, s, lhT, vcT, fsT, csT, naT, clT, bufT, cvcT, tidT, hStep proof.Term) proof.Term
	proveNoUB = func(n pNode, s, lhT, vcT, fsT, csT, naT, clT, bufT, cvcT, tidT, hStep proof.Term) proof.Term {
		lT := mkLocFree(lhT, vcT, fsT)
		gT := mkGCh(csT, naT)
		ubT := tC("CoreGo.Config.ub")
		if cfs, leaf := splitCtx(s); len(cfs) > 0 {
			wub := getWUB(cfs, leaf)
			return tApps(wub, tidT, lT, gT, hStep,
				tLam("hLeaf", mkStep(p, tidT, mkRunCfg(leaf, lT, gT), ubT), func(hLeaf proof.Term) proof.Term {
					return proveNoUB(n, leaf, lhT, vcT, fsT, csT, naT, clT, bufT, cvcT, tidT, hLeaf)
				}))
		}
		hd, as := tUnfold(s)
		nm, _ := tConstName(hd)
		switch nm {
		case "CoreGo.Stmt.skip":
			return tApps(tC("P.inv_skip"), p, tidT, lT, gT, ubT, hStep)
		case "CoreGo.Stmt.go":
			return tApps(tC("P.inv_go"), p, tidT, as[0], as[1], lT, gT, ubT, hStep)
		case "CoreGo.Stmt.branch":
			return tApps(tC("P.inv_branch"), p, tidT, as[0], lT, gT, ubT, hStep)
		case "CoreGo.Stmt.decl":
			zv := rewriteBVs(tZeroVal(as[1]))
			return tApps(ubNeRunDef, tC("CoreGo.Stmt.skip"), mkLocFree(tApps(tC("CoreGo.heapWrite"), lhT, as[0], zv), vcT, fsT), gT,
				tApps(tC("P.inv_declZero"), p, tidT, as[0], as[1], lhT, emptyDS, pNone, vcT, fsT, gT, ubT, hStep))
		case "CoreGo.Stmt.seq":
			s1, s2 := as[0], as[1]
			hd1, a1 := tUnfold(s1)
			nm1, _ := tConstName(hd1)
			if nm1 == "CoreGo.Stmt.skip" {
				return tApps(ubNeRunDef, s2, lT, gT, tApps(tC("P.inv_seq_skip"), p, tidT, s2, lT, gT, ubT, hStep))
			}
			if nm1 == "CoreGo.Stmt.branch" {
				return tApps(ubNeRunDef, s1, lT, gT, tApps(tC("P.inv_seq_branch"), p, tidT, a1[0], s2, lT, gT, ubT, hStep))
			}
			if nm1 == "CoreGo.Stmt.returnRun" {
				return tApps(ubNeRunDef, s1, lT, gT, tApps(tC("P.inv_seq_retRun"), p, tidT, a1[0], s2, lT, gT, ubT, tTrueIntro(), tTrueIntro(), hStep))
			}
			return tApps(invSeqUB, p, tidT, s1, s2, lT, gT, tRefl(boolTy(), mkBool(true)), hStep,
				tLam("hSt", mkStep(p, tidT, mkRunCfg(s1, lT, gT), ubT), func(hSt proof.Term) proof.Term {
					return proveNoUB(n, s1, lhT, vcT, fsT, csT, naT, clT, bufT, cvcT, tidT, hSt)
				}))
		case "CoreGo.Stmt.callRun":
			dstsT, bd := as[0], as[1]
			hdB, aB := tUnfold(bd)
			if nmB, _ := tConstName(hdB); nmB == "CoreGo.Stmt.returnRun" {
				top := n.fs[0]
				slhT := intern("slh", heapTy(), tBuildHeap(top.lh))
				fsRest := internFS(n.fs[1:])
				resEs, _ := tDecodeList(aB[0])
				vs := make([]proof.Term, len(resEs))
				for i, ex := range resEs {
					vs[i] = rewriteBVs(tEvalExprGo(n.lh, nil, ex))
				}
				valsT := mkList(valTy(), vs...)
				newLHGo := top.lh
				for i := len(top.dsts) - 1; i >= 0; i-- {
					newLHGo = tHeapWrite(newLHGo, top.dsts[i], vs[i])
				}
				lh2 := intern("lh", heapTy(), tBuildHeap(newLHGo))
				return tApps(ubNeRunDef, tC("CoreGo.Stmt.skip"), mkLocFree(lh2, tApps(tC("CoreGo.vcTick"), vcT, tidT), fsRest), gT,
					tApps(tC("P.inv_callRun_ret"), p, tidT, dstsT, aB[0], valsT, lhT, slhT, lh2, vcT, fsRest, csT, naT,
						ubT, mkNoRaceL(aB[0]), mkNoGlobL(aB[0]), tRefl(optTy(listTy(valTy())), mkSome(listTy(valTy()), valsT)), tRefl(heapTy(), lh2), tTrueIntro(), hStep))
			}
			return tApps(invCrUB, p, tidT, dstsT, bd, lT, gT, tRefl(boolTy(), mkBool(true)), hStep,
				tLam("hSt", mkStep(p, tidT, mkRunCfg(bd, lT, gT), ubT), func(hSt proof.Term) proof.Term {
					return proveNoUB(n, bd, lhT, vcT, fsT, csT, naT, clT, bufT, cvcT, tidT, hSt)
				}))
		case "CoreGo.Stmt.forRun":
			cOpt, b, cur := as[0], as[1], as[2]
			hdC, _ := tUnfold(cur)
			nmC, _ := tConstName(hdC)
			if nmC == "CoreGo.Stmt.skip" {
				return tApps(ubNeRunDef, tApps(tC("CoreGo.Stmt.for"), cOpt, b), lT, gT, tApps(tC("P.inv_forRun_skip"), p, tidT, cOpt, b, lT, gT, ubT, hStep))
			}
			if nmC == "CoreGo.Stmt.branch" {
				return tApps(ubNeRunDef, tC("CoreGo.Stmt.skip"), lT, gT, tApps(tC("P.inv_forRun_break"), p, tidT, cOpt, b, lT, gT, ubT, hStep))
			}
			return tApps(invFrUB, p, tidT, cOpt, b, cur, lT, gT, tRefl(boolTy(), mkBool(true)), hStep,
				tLam("hSt", mkStep(p, tidT, mkRunCfg(cur, lT, gT), ubT), func(hSt proof.Term) proof.Term {
					return proveNoUB(n, cur, lhT, vcT, fsT, csT, naT, clT, bufT, cvcT, tidT, hSt)
				}))
		case "CoreGo.Stmt.assign":
			_, la := tUnfold(as[0])
			rhd, ra := tUnfold(as[1])
			if rnm, _ := tConstName(rhd); rnm == "CoreGo.Expr.makeChan" {
				newCh := tApps(tC("CoreGo.ChanState.mk"), ra[1], mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
				return tApps(ubNeRunDef, tC("CoreGo.Stmt.skip"), mkLocFree(tApps(tC("CoreGo.heapWrite"), lhT, la[0], tApp(tC("CoreGo.Val.chan"), naT)), tApps(tC("CoreGo.vcTick"), vcT, tidT), fsT), mkGCh(tApps(tC("CoreGo.chanWrite"), csT, naT, newCh), tApp(tC("Nat.succ"), naT)),
					tApps(tC("P.inv_makeChan"), p, tidT, la[0], la[1], ra[0], ra[1], lhT, vcT, fsT, csT, naT, ubT, hStep))
			}
			v := rewriteBVs(tEvalExprGo(n.lh, nil, as[1]))
			return tApps(ubNeRunDef, tC("CoreGo.Stmt.skip"), mkLocFree(tApps(tC("CoreGo.heapWrite"), lhT, la[0], v), tApps(tC("CoreGo.vcTick"), vcT, tidT), fsT), gT,
				tApps(tC("P.inv_assign_local"), p, tidT, la[0], la[1], as[1], v, lhT, vcT, fsT, csT, naT, ubT,
					mkNoRaceE(as[1]), mkNoGlobE(as[1]), tRefl(optTy(valTy()), mkSome(valTy(), v)), hStep))
		case "CoreGo.Stmt.if":
			hOr := tApps(tC("P.inv_if"), p, tidT, as[0], as[1], as[2], lhT, vcT, fsT, csT, naT, ubT, mkNoRaceE(as[0]), mkNoGlobE(as[0]), hStep)
			evT := tApps(tC("CoreGo.evalExpr"), lhT, emptyH, as[0])
			l2 := mkLocFree(lhT, tApps(tC("CoreGo.vcTick"), vcT, tidT), fsT)
			aP := tAnd(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), ubT, mkRunCfg(as[1], l2, gT)))
			bP := tAnd(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), ubT, mkRunCfg(as[2], l2, gT)))
			return tOrRec(aP, bP, tFalse(),
				tLam("ha", aP, func(ha proof.Term) proof.Term { return tApps(ubNeRunDef, as[1], l2, gT, tAndR(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), ubT, mkRunCfg(as[1], l2, gT)), ha)) }),
				tLam("hb", bP, func(hb proof.Term) proof.Term { return tApps(ubNeRunDef, as[2], l2, gT, tAndR(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), ubT, mkRunCfg(as[2], l2, gT)), hb)) }), hOr)
		case "CoreGo.Stmt.for":
			cOpt, b := as[0], as[1]
			ohd, oa := tUnfold(cOpt)
			if onm, _ := tConstName(ohd); onm == "Option.none" {
				return tApps(ubNeRunDef, tApps(tC("CoreGo.Stmt.forRun"), cOpt, b, b), lT, gT, tApps(tC("P.inv_for_none"), p, tidT, b, lT, gT, ubT, hStep))
			}
			hOr := tApps(tC("P.inv_for_some"), p, tidT, oa[1], b, lT, gT, ubT, hStep)
			evT := tApps(tC("CoreGo.evalExpr"), lhT, emptyH, oa[1])
			aP := tAnd(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), ubT, mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), cOpt, b, b), lT, gT)))
			bP := tAnd(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), ubT, mkRunCfg(tC("CoreGo.Stmt.skip"), lT, gT)))
			return tOrRec(aP, bP, tFalse(),
				tLam("ha", aP, func(ha proof.Term) proof.Term { return tApps(ubNeRunDef, tApps(tC("CoreGo.Stmt.forRun"), cOpt, b, b), lT, gT, tAndR(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), ubT, mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), cOpt, b, b), lT, gT)), ha)) }),
				tLam("hb", bP, func(hb proof.Term) proof.Term { return tApps(ubNeRunDef, tC("CoreGo.Stmt.skip"), lT, gT, tAndR(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), ubT, mkRunCfg(tC("CoreGo.Stmt.skip"), lT, gT)), hb)) }), hOr)
		case "CoreGo.Stmt.call":
			dstsT, fidT, argEsT := as[0], as[1], as[2]
			fid, _ := tDecodeNat(fidT)
			fn := funcs[fid]
			argEs, _ := tDecodeList(argEsT)
			vs := make([]proof.Term, len(argEs))
			for i, ae := range argEs {
				vs[i] = rewriteBVs(tEvalExprGo(n.lh, nil, ae))
			}
			valsT := mkList(valTy(), vs...)
			var calleeH []tKV
			for i := len(fn.params) - 1; i >= 0; i-- {
				calleeH = tHeapWrite(calleeH, fn.params[i], vs[i])
			}
			chT := intern("lh", heapTy(), tBuildHeap(calleeH))
			fr := tApps(tC("CoreGo.CallFrame.mk"), dstsT, lhT, emptyDS, pNone)
			return tApps(ubNeRunDef, tApps(tC("CoreGo.Stmt.callRun"), dstsT, fn.body), mkLocFree(chT, tApps(tC("CoreGo.vcTick"), vcT, tidT), mkCons(frTy(), fr, fsT)), gT,
				tApps(tC("P.inv_call"), p, tidT, dstsT, fidT, argEsT, valsT, fnFull[fid], chT, lhT, vcT, fsT, csT, naT, ubT,
					mkNoRaceL(argEsT), mkNoGlobL(argEsT), tRefl(optTy(funcTy()), mkSome(funcTy(), fnFull[fid])), tRefl(optTy(listTy(valTy())), mkSome(listTy(valTy()), valsT)), tRefl(heapTy(), chT), hStep))
		case "CoreGo.Stmt.return":
			resEs, _ := tDecodeList(as[0])
			return tApps(ubNeRunDef, tApp(tC("CoreGo.Stmt.returnRun"), as[0]), lT, gT,
				tApps(tC("P.inv_returnStart"), p, tidT, resEs[0], mkList(exprTy(), resEs[1:]...), lT, gT, ubT, hStep))
		case "CoreGo.Stmt.assert":
			return tApps(ubNeRunDef, tC("CoreGo.Stmt.skip"), mkLocFree(lhT, tApps(tC("CoreGo.vcTick"), vcT, tidT), fsT), gT,
				tApps(tC("P.inv_assert_true"), p, tidT, as[0], lhT, vcT, fsT, csT, naT, ubT,
					mkNoRaceE(as[0]), mkNoGlobE(as[0]), tRefl(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), hStep))
		case "CoreGo.Stmt.send":
			v := rewriteBVs(tEvalExprGo(n.lh, nil, as[1]))
			hAnd := tApps(tC("P.inv_send"), p, tidT, as[0], as[1], v, bufT, cvcT, lhT, vcT, fsT, naT, ubT,
				tRefl(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))),
				tRefl(optTy(valTy()), mkSome(valTy(), v)), hStep)
			vc2 := tApps(tC("CoreGo.vcTick"), vcT, tidT)
			newBuf := tApps(tC("List.append"), chEntryTy(), bufT, mkList(chEntryTy(), mkPair(valTy(), vcTy(), v, vc2)))
			return tApps(ubNeRunDef, tC("CoreGo.Stmt.skip"), mkLocFree(lhT, vc2, fsT), mkGCh(mkCS1(mkBool(false), newBuf, cvcT), naT),
				tAndR(tEq(boolTy(), tApps(tC("P.lenLtb"), bufT, nat2), mkBool(true)), tEq(cfgTy(), ubT, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lhT, vc2, fsT), mkGCh(mkCS1(mkBool(false), newBuf, cvcT), naT))), hAnd))
		case "CoreGo.Stmt.close":
			vc2 := tApps(tC("CoreGo.vcTick"), vcT, tidT)
			return tApps(ubNeRunDef, tC("CoreGo.Stmt.skip"), mkLocFree(lhT, vc2, fsT), mkGCh(mkCS1(mkBool(true), bufT, vc2), naT),
				tApps(tC("P.inv_close"), p, tidT, as[0], bufT, cvcT, lhT, vcT, fsT, naT, ubT,
					tRefl(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))), hStep))
		case "CoreGo.Stmt.recvOk":
			hOr := tApps(tC("P.inv_recvOk"), p, tidT, as[0], as[1], as[2], clT, bufT, cvcT, lhT, vcT, fsT, naT, ubT,
				tRefl(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))), hStep)
			predR := func(val, mvc proof.Term) proof.Term {
				return tLam("rest", bufTy, func(rest proof.Term) proof.Term {
					lh2 := tApps(tC("CoreGo.heapWrite"), tApps(tC("CoreGo.heapWrite"), lhT, as[0], val), as[1], tApp(tC("CoreGo.Val.bool"), mkBool(true)))
					vc2 := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), vcT, mvc), tidT)
					return tAnd(tEq(bufTy, bufT, mkCons(chEntryTy(), mkPair(valTy(), vcTy(), val, mvc), rest)),
						tEq(cfgTy(), ubT, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lh2, vc2, fsT), mkGCh(mkCS1(clT, rest, cvcT), naT))))
				})
			}
			predM := func(val proof.Term) proof.Term { return tLam("mvc", vcTy(), func(mvc proof.Term) proof.Term { return tEx(bufTy, predR(val, mvc)) }) }
			predV := tLam("val", valTy(), func(val proof.Term) proof.Term { return tEx(vcTy(), predM(val)) })
			lhC := tApps(tC("CoreGo.heapWrite"), tApps(tC("CoreGo.heapWrite"), lhT, as[0], tC("CoreGo.Val.nil")), as[1], tApp(tC("CoreGo.Val.bool"), mkBool(false)))
			vcC := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), vcT, cvcT), tidT)
			clBr := tAnd(tEq(boolTy(), clT, mkBool(true)), tAnd(tEq(bufTy, bufT, mkNil(chEntryTy())), tEq(cfgTy(), ubT, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lhC, vcC, fsT), mkGCh(mkCS1(clT, bufT, cvcT), naT)))))
			return tOrRec(tEx(valTy(), predV), clBr, tFalse(),
				tLam("hok", tEx(valTy(), predV), func(hok proof.Term) proof.Term {
					return tExRec(valTy(), predV, tFalse(), tLam("val", valTy(), func(val proof.Term) proof.Term {
						return tLam("h1", tEx(vcTy(), predM(val)), func(h1 proof.Term) proof.Term {
							return tExRec(vcTy(), predM(val), tFalse(), tLam("mvc", vcTy(), func(mvc proof.Term) proof.Term {
								return tLam("h2", tEx(bufTy, predR(val, mvc)), func(h2 proof.Term) proof.Term {
									return tExRec(bufTy, predR(val, mvc), tFalse(), tLam("rest", bufTy, func(rest proof.Term) proof.Term {
										lh2 := tApps(tC("CoreGo.heapWrite"), tApps(tC("CoreGo.heapWrite"), lhT, as[0], val), as[1], tApp(tC("CoreGo.Val.bool"), mkBool(true)))
										vc2 := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), vcT, mvc), tidT)
										tyH := tAnd(tEq(bufTy, bufT, mkCons(chEntryTy(), mkPair(valTy(), vcTy(), val, mvc), rest)), tEq(cfgTy(), ubT, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lh2, vc2, fsT), mkGCh(mkCS1(clT, rest, cvcT), naT))))
										return tLam("h3", tyH, func(h3 proof.Term) proof.Term { return tApps(ubNeRunDef, tC("CoreGo.Stmt.skip"), mkLocFree(lh2, vc2, fsT), mkGCh(mkCS1(clT, rest, cvcT), naT), tAndR(tEq(bufTy, bufT, mkCons(chEntryTy(), mkPair(valTy(), vcTy(), val, mvc), rest)), tEq(cfgTy(), ubT, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lh2, vc2, fsT), mkGCh(mkCS1(clT, rest, cvcT), naT))), h3)) })
									}), h2)
								})
							}), h1)
						})
					}), hok)
				}),
				tLam("hcl", clBr, func(hcl proof.Term) proof.Term {
					r := tAndR(tEq(boolTy(), clT, mkBool(true)), tAnd(tEq(bufTy, bufT, mkNil(chEntryTy())), tEq(cfgTy(), ubT, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lhC, vcC, fsT), mkGCh(mkCS1(clT, bufT, cvcT), naT)))), hcl)
					return tApps(ubNeRunDef, tC("CoreGo.Stmt.skip"), mkLocFree(lhC, vcC, fsT), mkGCh(mkCS1(clT, bufT, cvcT), naT), tAndR(tEq(bufTy, bufT, mkNil(chEntryTy())), tEq(cfgTy(), ubT, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lhC, vcC, fsT), mkGCh(mkCS1(clT, bufT, cvcT), naT))), r))
				}), hOr)
		default:
			panic("proveNoUB unsupported: " + nm)
		}
	}
	// Fast recursive Step inversion using ONLY our tiny DeclDef lemmas!
	var invASTFast func(n pNode, s, lhT, vcT, fsT, csT, naT, clT, bufT, cvcT, tidT, c2T, hStep, goal proof.Term,
		onRes func(kind string, nextS, nextLH, nextVC, nextFS, nextCS, nextNA, eqC proof.Term, extra ...proof.Term) proof.Term) proof.Term
	invASTFast = func(n pNode, s, lhT, vcT, fsT, csT, naT, clT, bufT, cvcT, tidT, c2T, hStep, goal proof.Term,
		onRes func(kind string, nextS, nextLH, nextVC, nextFS, nextCS, nextNA, eqC proof.Term, extra ...proof.Term) proof.Term) proof.Term {
		lT := mkLocFree(lhT, vcT, fsT)
		gT := mkGCh(csT, naT)
		if cfs, leaf := splitCtx(s); len(cfs) > 0 {
			wi := getWI(cfs, leaf)
			return tApps(wi, tidT, lT, gT, c2T, goal, hStep,
				tLams([]tBnd{{"sp", stmtTy()}, {"lp", locTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tEq(cfgTy(), c2T, mkRunCfg(applyCtxFrames(cfs, w("sp")), w("lp"), w("gp"))),
						mkStep(p, tidT, mkRunCfg(leaf, lT, gT), mkRunCfg(w("sp"), w("lp"), w("gp"))),
					}, func(hp []proof.Term) proof.Term {
						return invASTFast(n, leaf, lhT, vcT, fsT, csT, naT, clT, bufT, cvcT, tidT, mkRunCfg(w("sp"), w("lp"), w("gp")), hp[1], goal,
							func(kind string, nextS, nextLH, nextVC, nextFS, nextCS, nextNA, eqSub proof.Term, extra ...proof.Term) proof.Term {
								fullNext := applyCtxFrames(cfs, nextS)
								eqFull := cfgLiftEq(func(x proof.Term) proof.Term { return applyCtxFrames(cfs, x) }, c2T, w("sp"), w("lp"), w("gp"), hp[0], nextS, mkLocFree(nextLH, nextVC, nextFS), mkGCh(nextCS, nextNA), eqSub)
								return onRes(kind, fullNext, nextLH, nextVC, nextFS, nextCS, nextNA, eqFull, extra...)
							})
					})
				}),
				tLam("hLeaf", mkStep(p, tidT, mkRunCfg(leaf, lT, gT), tC("CoreGo.Config.ub")), func(hLeaf proof.Term) proof.Term {
					return proveNoUB(n, leaf, lhT, vcT, fsT, csT, naT, clT, bufT, cvcT, tidT, hLeaf)
				}))
		}
		hd, as := tUnfold(s)
		nm, _ := tConstName(hd)
		switch nm {
		case "CoreGo.Stmt.skip":
			return tFalseRec(goal, tApps(tC("P.inv_skip"), p, tidT, lT, gT, c2T, hStep))
		case "CoreGo.Stmt.go":
			return tFalseRec(goal, tApps(tC("P.inv_go"), p, tidT, as[0], as[1], lT, gT, c2T, hStep))
		case "CoreGo.Stmt.branch":
			return tFalseRec(goal, tApps(tC("P.inv_branch"), p, tidT, as[0], lT, gT, c2T, hStep))
		case "CoreGo.Stmt.decl":
			zv := rewriteBVs(tZeroVal(as[1]))
			return onRes("step", tC("CoreGo.Stmt.skip"), tApps(tC("CoreGo.heapWrite"), lhT, as[0], zv), vcT, fsT, csT, naT,
				tApps(tC("P.inv_declZero"), p, tidT, as[0], as[1], lhT, emptyDS, pNone, vcT, fsT, gT, c2T, hStep))
		case "CoreGo.Stmt.seq":
			s1, s2 := as[0], as[1]
			hd1, a1 := tUnfold(s1)
			nm1, _ := tConstName(hd1)
			if nm1 == "CoreGo.Stmt.skip" {
				return onRes("step", s2, lhT, vcT, fsT, csT, naT, tApps(tC("P.inv_seq_skip"), p, tidT, s2, lT, gT, c2T, hStep))
			}
			if nm1 == "CoreGo.Stmt.branch" {
				return onRes("step", s1, lhT, vcT, fsT, csT, naT, tApps(tC("P.inv_seq_branch"), p, tidT, a1[0], s2, lT, gT, c2T, hStep))
			}
			if nm1 == "CoreGo.Stmt.returnRun" {
				return onRes("step", s1, lhT, vcT, fsT, csT, naT, tApps(tC("P.inv_seq_retRun"), p, tidT, a1[0], s2, lT, gT, c2T, tTrueIntro(), tTrueIntro(), hStep))
			}
			w1 := func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.seq"), x, s2) }
			return tApps(invSeqK, p, tidT, s1, s2, lT, gT, c2T, goal, tRefl(boolTy(), mkBool(true)), hStep,
				tLams([]tBnd{{"sp", stmtTy()}, {"lp", locTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tEq(cfgTy(), c2T, mkRunCfg(w1(w("sp")), w("lp"), w("gp"))),
						mkStep(p, tidT, mkRunCfg(s1, lT, gT), mkRunCfg(w("sp"), w("lp"), w("gp"))),
					}, func(hp []proof.Term) proof.Term {
						return invASTFast(n, s1, lhT, vcT, fsT, csT, naT, clT, bufT, cvcT, tidT, mkRunCfg(w("sp"), w("lp"), w("gp")), hp[1], goal,
							func(kind string, nextS, nextLH, nextVC, nextFS, nextCS, nextNA, eqSub proof.Term, extra ...proof.Term) proof.Term {
								return onRes(kind, w1(nextS), nextLH, nextVC, nextFS, nextCS, nextNA,
									cfgLiftEq(w1, c2T, w("sp"), w("lp"), w("gp"), hp[0], nextS, mkLocFree(nextLH, nextVC, nextFS), mkGCh(nextCS, nextNA), eqSub), extra...)
							})
					})
				}),
				tLam("hSt", mkStep(p, tidT, mkRunCfg(s1, lT, gT), tC("CoreGo.Config.ub")), func(hSt proof.Term) proof.Term {
					return proveNoUB(n, s1, lhT, vcT, fsT, csT, naT, clT, bufT, cvcT, tidT, hSt)
				}))
		case "CoreGo.Stmt.callRun":
			dstsT, bd := as[0], as[1]
			hdB, aB := tUnfold(bd)
			if nmB, _ := tConstName(hdB); nmB == "CoreGo.Stmt.returnRun" {
				top := n.fs[0]
				slhT := intern("slh", heapTy(), tBuildHeap(top.lh))
				fsRest := internFS(n.fs[1:])
				resEs, _ := tDecodeList(aB[0])
				vs := make([]proof.Term, len(resEs))
				for i, ex := range resEs {
					vs[i] = rewriteBVs(tEvalExprGo(n.lh, nil, ex))
				}
				valsT := mkList(valTy(), vs...)
				newLHGo := top.lh
				for i := len(top.dsts) - 1; i >= 0; i-- {
					newLHGo = tHeapWrite(newLHGo, top.dsts[i], vs[i])
				}
				lh2 := intern("lh", heapTy(), tBuildHeap(newLHGo))
				return onRes("step", tC("CoreGo.Stmt.skip"), lh2, tApps(tC("CoreGo.vcTick"), vcT, tidT), fsRest, csT, naT,
					tApps(tC("P.inv_callRun_ret"), p, tidT, dstsT, aB[0], valsT, lhT, slhT, lh2, vcT, fsRest, csT, naT,
						c2T, mkNoRaceL(aB[0]), mkNoGlobL(aB[0]), tRefl(optTy(listTy(valTy())), mkSome(listTy(valTy()), valsT)), tRefl(heapTy(), lh2), tTrueIntro(), hStep))
			}
			w1 := func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.callRun"), dstsT, x) }
			return tApps(invCrK, p, tidT, dstsT, bd, lT, gT, c2T, goal, tRefl(boolTy(), mkBool(true)), hStep,
				tLams([]tBnd{{"sp", stmtTy()}, {"lp", locTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tEq(cfgTy(), c2T, mkRunCfg(w1(w("sp")), w("lp"), w("gp"))),
						mkStep(p, tidT, mkRunCfg(bd, lT, gT), mkRunCfg(w("sp"), w("lp"), w("gp"))),
					}, func(hp []proof.Term) proof.Term {
						return invASTFast(n, bd, lhT, vcT, fsT, csT, naT, clT, bufT, cvcT, tidT, mkRunCfg(w("sp"), w("lp"), w("gp")), hp[1], goal,
							func(kind string, nextS, nextLH, nextVC, nextFS, nextCS, nextNA, eqSub proof.Term, extra ...proof.Term) proof.Term {
								return onRes(kind, w1(nextS), nextLH, nextVC, nextFS, nextCS, nextNA,
									cfgLiftEq(w1, c2T, w("sp"), w("lp"), w("gp"), hp[0], nextS, mkLocFree(nextLH, nextVC, nextFS), mkGCh(nextCS, nextNA), eqSub), extra...)
							})
					})
				}),
				tLam("hSt", mkStep(p, tidT, mkRunCfg(bd, lT, gT), tC("CoreGo.Config.ub")), func(hSt proof.Term) proof.Term {
					return proveNoUB(n, bd, lhT, vcT, fsT, csT, naT, clT, bufT, cvcT, tidT, hSt)
				}))
		case "CoreGo.Stmt.forRun":
			cOpt, b, cur := as[0], as[1], as[2]
			hdC, _ := tUnfold(cur)
			nmC, _ := tConstName(hdC)
			if nmC == "CoreGo.Stmt.skip" {
				return onRes("step", tApps(tC("CoreGo.Stmt.for"), cOpt, b), lhT, vcT, fsT, csT, naT, tApps(tC("P.inv_forRun_skip"), p, tidT, cOpt, b, lT, gT, c2T, hStep))
			}
			if nmC == "CoreGo.Stmt.branch" {
				return onRes("step", tC("CoreGo.Stmt.skip"), lhT, vcT, fsT, csT, naT, tApps(tC("P.inv_forRun_break"), p, tidT, cOpt, b, lT, gT, c2T, hStep))
			}
			w1 := func(x proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.forRun"), cOpt, b, x) }
			return tApps(invFrK, p, tidT, cOpt, b, cur, lT, gT, c2T, goal, tRefl(boolTy(), mkBool(true)), hStep,
				tLams([]tBnd{{"sp", stmtTy()}, {"lp", locTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tEq(cfgTy(), c2T, mkRunCfg(w1(w("sp")), w("lp"), w("gp"))),
						mkStep(p, tidT, mkRunCfg(cur, lT, gT), mkRunCfg(w("sp"), w("lp"), w("gp"))),
					}, func(hp []proof.Term) proof.Term {
						return invASTFast(n, cur, lhT, vcT, fsT, csT, naT, clT, bufT, cvcT, tidT, mkRunCfg(w("sp"), w("lp"), w("gp")), hp[1], goal,
							func(kind string, nextS, nextLH, nextVC, nextFS, nextCS, nextNA, eqSub proof.Term, extra ...proof.Term) proof.Term {
								return onRes(kind, w1(nextS), nextLH, nextVC, nextFS, nextCS, nextNA,
									cfgLiftEq(w1, c2T, w("sp"), w("lp"), w("gp"), hp[0], nextS, mkLocFree(nextLH, nextVC, nextFS), mkGCh(nextCS, nextNA), eqSub), extra...)
							})
					})
				}),
				tLam("hSt", mkStep(p, tidT, mkRunCfg(cur, lT, gT), tC("CoreGo.Config.ub")), func(hSt proof.Term) proof.Term {
					return proveNoUB(n, cur, lhT, vcT, fsT, csT, naT, clT, bufT, cvcT, tidT, hSt)
				}))
		case "CoreGo.Stmt.assign":
			_, la := tUnfold(as[0])
			rhd, ra := tUnfold(as[1])
			if rnm, _ := tConstName(rhd); rnm == "CoreGo.Expr.makeChan" {
				newCh := tApps(tC("CoreGo.ChanState.mk"), ra[1], mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
				return onRes("step", tC("CoreGo.Stmt.skip"), tApps(tC("CoreGo.heapWrite"), lhT, la[0], tApp(tC("CoreGo.Val.chan"), naT)),
					tApps(tC("CoreGo.vcTick"), vcT, tidT), fsT, tApps(tC("CoreGo.chanWrite"), csT, naT, newCh), tApp(tC("Nat.succ"), naT),
					tApps(tC("P.inv_makeChan"), p, tidT, la[0], la[1], ra[0], ra[1], lhT, vcT, fsT, csT, naT, c2T, hStep))
			}
			v := rewriteBVs(tEvalExprGo(n.lh, nil, as[1]))
			return onRes("step", tC("CoreGo.Stmt.skip"), tApps(tC("CoreGo.heapWrite"), lhT, la[0], v),
				tApps(tC("CoreGo.vcTick"), vcT, tidT), fsT, csT, naT,
				tApps(tC("P.inv_assign_local"), p, tidT, la[0], la[1], as[1], v, lhT, vcT, fsT, csT, naT, c2T,
					mkNoRaceE(as[1]), mkNoGlobE(as[1]), tRefl(optTy(valTy()), mkSome(valTy(), v)), hStep))
		case "CoreGo.Stmt.if":
			v := rewriteBVs(tEvalExprGo(n.lh, nil, as[0]))
			_, va := tUnfold(v)
			cb, _ := tDecodeBool(va[0])
			hOr := tApps(tC("P.inv_if"), p, tidT, as[0], as[1], as[2], lhT, vcT, fsT, csT, naT, c2T, mkNoRaceE(as[0]), mkNoGlobE(as[0]), hStep)
			evT := tApps(tC("CoreGo.evalExpr"), lhT, emptyH, as[0])
			vc2 := tApps(tC("CoreGo.vcTick"), vcT, tidT)
			l2 := mkLocFree(lhT, vc2, fsT)
			aP := tAnd(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), c2T, mkRunCfg(as[1], l2, gT)))
			bP := tAnd(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), c2T, mkRunCfg(as[2], l2, gT)))
			return tOrRec(aP, bP, goal,
				tLam("ha", aP, func(ha proof.Term) proof.Term {
					ev := tAndL(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), c2T, mkRunCfg(as[1], l2, gT)), ha)
					eq := tAndR(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), c2T, mkRunCfg(as[1], l2, gT)), ha)
					if !cb {
						return tFalseRec(goal, boolFT(valBoolInj(mkBool(false), mkBool(true), someInjVal(tApp(tC("CoreGo.Val.bool"), mkBool(false)), tApp(tC("CoreGo.Val.bool"), mkBool(true)), ev))))
					}
					return onRes("step", as[1], lhT, vc2, fsT, csT, naT, eq)
				}),
				tLam("hb", bP, func(hb proof.Term) proof.Term {
					ev := tAndL(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), c2T, mkRunCfg(as[2], l2, gT)), hb)
					eq := tAndR(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), c2T, mkRunCfg(as[2], l2, gT)), hb)
					if cb {
						return tFalseRec(goal, boolFT(valBoolInj(mkBool(false), mkBool(true), someInjVal(tApp(tC("CoreGo.Val.bool"), mkBool(false)), tApp(tC("CoreGo.Val.bool"), mkBool(true)), tEqSymm(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true))), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false))), ev)))))
					}
					return onRes("step", as[2], lhT, vc2, fsT, csT, naT, eq)
				}), hOr)
		case "CoreGo.Stmt.for":
			cOpt, b := as[0], as[1]
			ohd, oa := tUnfold(cOpt)
			if onm, _ := tConstName(ohd); onm == "Option.none" {
				return onRes("step", tApps(tC("CoreGo.Stmt.forRun"), cOpt, b, b), lhT, vcT, fsT, csT, naT, tApps(tC("P.inv_for_none"), p, tidT, b, lT, gT, c2T, hStep))
			}
			v := rewriteBVs(tEvalExprGo(n.lh, nil, oa[1]))
			_, va := tUnfold(v)
			cb, _ := tDecodeBool(va[0])
			hOr := tApps(tC("P.inv_for_some"), p, tidT, oa[1], b, lT, gT, c2T, hStep)
			evT := tApps(tC("CoreGo.evalExpr"), lhT, emptyH, oa[1])
			aP := tAnd(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), c2T, mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), cOpt, b, b), lT, gT)))
			bP := tAnd(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), c2T, mkRunCfg(tC("CoreGo.Stmt.skip"), lT, gT)))
			return tOrRec(aP, bP, goal,
				tLam("ha", aP, func(ha proof.Term) proof.Term {
					ev := tAndL(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), c2T, mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), cOpt, b, b), lT, gT)), ha)
					eq := tAndR(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), tEq(cfgTy(), c2T, mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), cOpt, b, b), lT, gT)), ha)
					if !cb {
						return tFalseRec(goal, boolFT(valBoolInj(mkBool(false), mkBool(true), someInjVal(tApp(tC("CoreGo.Val.bool"), mkBool(false)), tApp(tC("CoreGo.Val.bool"), mkBool(true)), ev))))
					}
					return onRes("step", tApps(tC("CoreGo.Stmt.forRun"), cOpt, b, b), lhT, vcT, fsT, csT, naT, eq)
				}),
				tLam("hb", bP, func(hb proof.Term) proof.Term {
					ev := tAndL(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), c2T, mkRunCfg(tC("CoreGo.Stmt.skip"), lT, gT)), hb)
					eq := tAndR(tEq(optTy(valTy()), evT, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false)))), tEq(cfgTy(), c2T, mkRunCfg(tC("CoreGo.Stmt.skip"), lT, gT)), hb)
					if cb {
						return tFalseRec(goal, boolFT(valBoolInj(mkBool(false), mkBool(true), someInjVal(tApp(tC("CoreGo.Val.bool"), mkBool(false)), tApp(tC("CoreGo.Val.bool"), mkBool(true)), tEqSymm(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true))), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false))), ev)))))
					}
					return onRes("step", tC("CoreGo.Stmt.skip"), lhT, vcT, fsT, csT, naT, eq)
				}), hOr)
		case "CoreGo.Stmt.call":
			dstsT, fidT, argEsT := as[0], as[1], as[2]
			fid, _ := tDecodeNat(fidT)
			fn := funcs[fid]
			argEs, _ := tDecodeList(argEsT)
			vs := make([]proof.Term, len(argEs))
			for i, ae := range argEs {
				vs[i] = rewriteBVs(tEvalExprGo(n.lh, nil, ae))
			}
			valsT := mkList(valTy(), vs...)
			var calleeH []tKV
			for i := len(fn.params) - 1; i >= 0; i-- {
				calleeH = tHeapWrite(calleeH, fn.params[i], vs[i])
			}
			chT := intern("lh", heapTy(), tBuildHeap(calleeH))
			fr := tApps(tC("CoreGo.CallFrame.mk"), dstsT, lhT, emptyDS, pNone)
			return onRes("step", tApps(tC("CoreGo.Stmt.callRun"), dstsT, fn.body), chT, tApps(tC("CoreGo.vcTick"), vcT, tidT), mkCons(frTy(), fr, fsT), csT, naT,
				tApps(tC("P.inv_call"), p, tidT, dstsT, fidT, argEsT, valsT, fnFull[fid], chT, lhT, vcT, fsT, csT, naT, c2T,
					mkNoRaceL(argEsT), mkNoGlobL(argEsT), tRefl(optTy(funcTy()), mkSome(funcTy(), fnFull[fid])), tRefl(optTy(listTy(valTy())), mkSome(listTy(valTy()), valsT)), tRefl(heapTy(), chT), hStep))
		case "CoreGo.Stmt.return":
			resEs, _ := tDecodeList(as[0])
			return onRes("step", tApp(tC("CoreGo.Stmt.returnRun"), as[0]), lhT, vcT, fsT, csT, naT,
				tApps(tC("P.inv_returnStart"), p, tidT, resEs[0], mkList(exprTy(), resEs[1:]...), lT, gT, c2T, hStep))
		case "CoreGo.Stmt.assert":
			return onRes("step", tC("CoreGo.Stmt.skip"), lhT, tApps(tC("CoreGo.vcTick"), vcT, tidT), fsT, csT, naT,
				tApps(tC("P.inv_assert_true"), p, tidT, as[0], lhT, vcT, fsT, csT, naT, c2T,
					mkNoRaceE(as[0]), mkNoGlobE(as[0]), tRefl(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), hStep))
		case "CoreGo.Stmt.send":
			v := rewriteBVs(tEvalExprGo(n.lh, nil, as[1]))
			hAnd := tApps(tC("P.inv_send"), p, tidT, as[0], as[1], v, bufT, cvcT, lhT, vcT, fsT, naT, c2T,
				tRefl(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))),
				tRefl(optTy(valTy()), mkSome(valTy(), v)), hStep)
			vc2 := tApps(tC("CoreGo.vcTick"), vcT, tidT)
			newBuf := tApps(tC("List.append"), chEntryTy(), bufT, mkList(chEntryTy(), mkPair(valTy(), vcTy(), v, vc2)))
			hLen := tAndL(tEq(boolTy(), tApps(tC("P.lenLtb"), bufT, nat2), mkBool(true)), tEq(cfgTy(), c2T, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lhT, vc2, fsT), mkGCh(mkCS1(mkBool(false), newBuf, cvcT), naT))), hAnd)
			eqC := tAndR(tEq(boolTy(), tApps(tC("P.lenLtb"), bufT, nat2), mkBool(true)), tEq(cfgTy(), c2T, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lhT, vc2, fsT), mkGCh(mkCS1(mkBool(false), newBuf, cvcT), naT))), hAnd)
			return onRes("send", tC("CoreGo.Stmt.skip"), lhT, vc2, fsT, mkCS1(mkBool(false), newBuf, cvcT), naT, eqC, hLen, v, vc2, newBuf)
		case "CoreGo.Stmt.close":
			vc2 := tApps(tC("CoreGo.vcTick"), vcT, tidT)
			return onRes("close", tC("CoreGo.Stmt.skip"), lhT, vc2, fsT, mkCS1(mkBool(true), bufT, vc2), naT,
				tApps(tC("P.inv_close"), p, tidT, as[0], bufT, cvcT, lhT, vcT, fsT, naT, c2T,
					tRefl(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))), hStep), vc2)
		case "CoreGo.Stmt.recvOk":
			hOr := tApps(tC("P.inv_recvOk"), p, tidT, as[0], as[1], as[2], clT, bufT, cvcT, lhT, vcT, fsT, naT, c2T,
				tRefl(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))), hStep)
			predR := func(val, mvc proof.Term) proof.Term {
				return tLam("rest", bufTy, func(rest proof.Term) proof.Term {
					lh2 := tApps(tC("CoreGo.heapWrite"), tApps(tC("CoreGo.heapWrite"), lhT, as[0], val), as[1], tApp(tC("CoreGo.Val.bool"), mkBool(true)))
					vc2 := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), vcT, mvc), tidT)
					return tAnd(tEq(bufTy, bufT, mkCons(chEntryTy(), mkPair(valTy(), vcTy(), val, mvc), rest)),
						tEq(cfgTy(), c2T, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lh2, vc2, fsT), mkGCh(mkCS1(clT, rest, cvcT), naT))))
				})
			}
			predM := func(val proof.Term) proof.Term { return tLam("mvc", vcTy(), func(mvc proof.Term) proof.Term { return tEx(bufTy, predR(val, mvc)) }) }
			predV := tLam("val", valTy(), func(val proof.Term) proof.Term { return tEx(vcTy(), predM(val)) })
			lhC := tApps(tC("CoreGo.heapWrite"), tApps(tC("CoreGo.heapWrite"), lhT, as[0], tC("CoreGo.Val.nil")), as[1], tApp(tC("CoreGo.Val.bool"), mkBool(false)))
			vcC := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), vcT, cvcT), tidT)
			clBr := tAnd(tEq(boolTy(), clT, mkBool(true)), tAnd(tEq(bufTy, bufT, mkNil(chEntryTy())), tEq(cfgTy(), c2T, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lhC, vcC, fsT), mkGCh(mkCS1(clT, bufT, cvcT), naT)))))
			return tOrRec(tEx(valTy(), predV), clBr, goal,
				tLam("hok", tEx(valTy(), predV), func(hok proof.Term) proof.Term {
					return tExRec(valTy(), predV, goal, tLam("val", valTy(), func(val proof.Term) proof.Term {
						return tLam("h1", tEx(vcTy(), predM(val)), func(h1 proof.Term) proof.Term {
							return tExRec(vcTy(), predM(val), goal, tLam("mvc", vcTy(), func(mvc proof.Term) proof.Term {
								return tLam("h2", tEx(bufTy, predR(val, mvc)), func(h2 proof.Term) proof.Term {
									return tExRec(bufTy, predR(val, mvc), goal, tLam("rest", bufTy, func(rest proof.Term) proof.Term {
										lh2 := tApps(tC("CoreGo.heapWrite"), tApps(tC("CoreGo.heapWrite"), lhT, as[0], val), as[1], tApp(tC("CoreGo.Val.bool"), mkBool(true)))
										vc2 := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), vcT, mvc), tidT)
										tyH := tAnd(tEq(bufTy, bufT, mkCons(chEntryTy(), mkPair(valTy(), vcTy(), val, mvc), rest)), tEq(cfgTy(), c2T, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lh2, vc2, fsT), mkGCh(mkCS1(clT, rest, cvcT), naT))))
										return tLam("h3", tyH, func(h3 proof.Term) proof.Term {
											return onRes("recvOk", tC("CoreGo.Stmt.skip"), lh2, vc2, fsT, mkCS1(clT, rest, cvcT), naT, tAndR(tEq(bufTy, bufT, mkCons(chEntryTy(), mkPair(valTy(), vcTy(), val, mvc), rest)), tEq(cfgTy(), c2T, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lh2, vc2, fsT), mkGCh(mkCS1(clT, rest, cvcT), naT))), h3),
												tAndL(tEq(bufTy, bufT, mkCons(chEntryTy(), mkPair(valTy(), vcTy(), val, mvc), rest)), tEq(cfgTy(), c2T, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lh2, vc2, fsT), mkGCh(mkCS1(clT, rest, cvcT), naT))), h3), val, mvc, rest)
										})
									}), h2)
								})
							}), h1)
						})
					}), hok)
				}),
				tLam("hcl", clBr, func(hcl proof.Term) proof.Term {
					hCl := tAndL(tEq(boolTy(), clT, mkBool(true)), tAnd(tEq(bufTy, bufT, mkNil(chEntryTy())), tEq(cfgTy(), c2T, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lhC, vcC, fsT), mkGCh(mkCS1(clT, bufT, cvcT), naT)))), hcl)
					r := tAndR(tEq(boolTy(), clT, mkBool(true)), tAnd(tEq(bufTy, bufT, mkNil(chEntryTy())), tEq(cfgTy(), c2T, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lhC, vcC, fsT), mkGCh(mkCS1(clT, bufT, cvcT), naT)))), hcl)
					return onRes("recvClosed", tC("CoreGo.Stmt.skip"), lhC, vcC, fsT, mkCS1(clT, bufT, cvcT), naT,
						tAndR(tEq(bufTy, bufT, mkNil(chEntryTy())), tEq(cfgTy(), c2T, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lhC, vcC, fsT), mkGCh(mkCS1(clT, bufT, cvcT), naT))), r),
						hCl, tAndL(tEq(bufTy, bufT, mkNil(chEntryTy())), tEq(cfgTy(), c2T, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLocFree(lhC, vcC, fsT), mkGCh(mkCS1(clT, bufT, cvcT), naT))), r))
				}), hOr)
		default:
			panic("invASTFast unsupported: " + nm)
		}
	}

	// =========================================================================
	// Or / Exists / And combinators
	// =========================================================================
	var mkOrChain func(ps []proof.Term) proof.Term
	mkOrChain = func(ps []proof.Term) proof.Term {
		if len(ps) == 1 {
			return ps[0]
		}
		mid := len(ps) / 2
		return tOr(mkOrChain(ps[:mid]), mkOrChain(ps[mid:]))
	}
	var introOrAt func(ps []proof.Term, idx int, h proof.Term) proof.Term
	introOrAt = func(ps []proof.Term, idx int, h proof.Term) proof.Term {
		if len(ps) == 1 {
			return h
		}
		mid := len(ps) / 2
		if idx < mid {
			return tOrInl(mkOrChain(ps[:mid]), mkOrChain(ps[mid:]), introOrAt(ps[:mid], idx, h))
		}
		return tOrInr(mkOrChain(ps[:mid]), mkOrChain(ps[mid:]), introOrAt(ps[mid:], idx-mid, h))
	}
	elimOrChain := func(ps []proof.Term, h, goal proof.Term, br func(i int, hi proof.Term) proof.Term) proof.Term {
		var goElim func(lo, hi int, cur proof.Term) proof.Term
		goElim = func(lo, hi int, cur proof.Term) proof.Term {
			if hi-lo == 1 {
				return br(lo, cur)
			}
			mid := lo + (hi-lo)/2
			lTy := mkOrChain(ps[lo:mid])
			rTy := mkOrChain(ps[mid:hi])
			return tOrRec(lTy, rTy, goal,
				tLam("hl", lTy, func(hl proof.Term) proof.Term { return goElim(lo, mid, hl) }),
				tLam("hr", rTy, func(hr proof.Term) proof.Term { return goElim(mid, hi, hr) }), cur)
		}
		return goElim(0, len(ps), h)
	}
	exIntro := func(tys []proof.Term, names []string, mkBody func(ws []proof.Term) proof.Term, vals []proof.Term, hb proof.Term) proof.Term {
		var build func(i int, cur []proof.Term) proof.Term
		build = func(i int, cur []proof.Term) proof.Term {
			if i == len(tys) {
				return hb
			}
			pred := tLam(names[i], tys[i], func(x proof.Term) proof.Term {
				var tail func(j int, c2 []proof.Term) proof.Term
				tail = func(j int, c2 []proof.Term) proof.Term {
					if j == len(tys) {
						return mkBody(c2)
					}
					return tEx(tys[j], tLam(names[j], tys[j], func(y proof.Term) proof.Term { return tail(j+1, append(append([]proof.Term(nil), c2...), y)) }))
				}
				return tail(i+1, append(append([]proof.Term(nil), cur...), x))
			})
			return tExI(tys[i], pred, vals[i], build(i+1, append(append([]proof.Term(nil), cur...), vals[i])))
		}
		return build(0, nil)
	}
	exElim := func(tys []proof.Term, names []string, mkBody func(ws []proof.Term) proof.Term, h, goal proof.Term, k func(ws []proof.Term) proof.Term) proof.Term {
		var build func(i int, cur []proof.Term, curH proof.Term) proof.Term
		build = func(i int, cur []proof.Term, curH proof.Term) proof.Term {
			if i == len(tys) {
				return k(cur)
			}
			pred := tLam(names[i], tys[i], func(x proof.Term) proof.Term {
				var tail func(j int, c2 []proof.Term) proof.Term
				tail = func(j int, c2 []proof.Term) proof.Term {
					if j == len(tys) {
						return mkBody(c2)
					}
					return tEx(tys[j], tLam(names[j], tys[j], func(y proof.Term) proof.Term { return tail(j+1, append(append([]proof.Term(nil), c2...), y)) }))
				}
				return tail(i+1, append(append([]proof.Term(nil), cur...), x))
			})
			return tExRec(tys[i], pred, goal, tLam(names[i], tys[i], func(x proof.Term) proof.Term {
				var nextTy func(j int, c2 []proof.Term) proof.Term
				nextTy = func(j int, c2 []proof.Term) proof.Term {
					if j == len(tys) {
						return mkBody(c2)
					}
					return tEx(tys[j], tLam(names[j], tys[j], func(y proof.Term) proof.Term { return nextTy(j+1, append(append([]proof.Term(nil), c2...), y)) }))
				}
				return tLam("hx", nextTy(i+1, append(append([]proof.Term(nil), cur...), x)), func(hx proof.Term) proof.Term {
					return build(i+1, append(append([]proof.Term(nil), cur...), x), hx)
				})
			}), curH)
		}
		return build(0, nil, h)
	}
	andIntro := func(ps, hs []proof.Term) proof.Term {
		res := hs[len(hs)-1]
		for i := len(ps) - 2; i >= 0; i-- {
			tail := ps[len(ps)-1]
			for j := len(ps) - 2; j > i; j-- {
				tail = tAnd(ps[j], tail)
			}
			res = tAndI(ps[i], tail, hs[i], res)
		}
		return res
	}
	andElim := func(ps []proof.Term, h proof.Term) []proof.Term {
		out := make([]proof.Term, len(ps))
		cur := h
		for i := 0; i < len(ps)-1; i++ {
			tail := ps[len(ps)-1]
			for j := len(ps) - 2; j > i; j-- {
				tail = tAnd(ps[j], tail)
			}
			out[i] = tAndL(ps[i], tail, cur)
			cur = tAndR(ps[i], tail, cur)
		}
		out[len(ps)-1] = cur
		return out
	}

	// =========================================================================
	// State predicates: PreAt, MainAt (with doneCl!), ProdAt, PostAt, OnlyMainAt, OnlyProdAt, EmptyAt, TermAt, InvAt
	// =========================================================================
	preAt := e.def("P.PreAt", tArrs(natTy(), sysCfgTy(), tProp),
		tLams([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			ps := make([]proof.Term, len(preNodes))
			for i, n := range preNodes {
				ps[i] = tAnd(tEq(natTy(), v("k"), rewriteBVs(mkNat(n.rank))), tApp(prePreds[i], v("c")))
			}
			return mkOrChain(ps)
		}))
	mainAt := e.def("P.MainAt", tArrs(natTy(), natTy(), boolTy(), thTy(), tProp),
		tLams([]tBnd{{"k", natTy()}, {"r", natTy()}, {"dc", boolTy()}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
			ps := make([]proof.Term, len(mainNodes))
			for i, n := range mainNodes {
				ps[i] = tAnd(tEq(natTy(), v("k"), rewriteBVs(mkNat(n.rank))),
					tAnd(tEq(natTy(), v("r"), rewriteBVs(mkNat(n.recvd))),
						tAnd(tEq(boolTy(), v("dc"), mkBool(n.doneCl)), tApp(mainPreds[i], v("th")))))
			}
			return mkOrChain(ps)
		}))
	prodAt := e.def("P.ProdAt", tArrs(natTy(), natTy(), boolTy(), thTy(), tProp),
		tLams([]tBnd{{"k", natTy()}, {"s", natTy()}, {"cl", boolTy()}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
			ps := make([]proof.Term, len(prodNodes))
			for i, n := range prodNodes {
				ps[i] = tAnd(tEq(natTy(), v("k"), rewriteBVs(mkNat(n.rank))),
					tAnd(tEq(natTy(), v("s"), rewriteBVs(mkNat(n.sent))),
						tAnd(tEq(boolTy(), v("cl"), mkBool(n.closed)), tApp(prodPreds[i], v("th")))))
			}
			return mkOrChain(ps)
		}))
	postBody := func(k, c proof.Term, w []proof.Term) proof.Term {
		km, kp, s, r, cl, dc, buf, cvc, tm, tp := w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7], w[8], w[9]
		return tAnd(tEq(natTy(), k, natAdd(km, kp)),
			tAnd(tEq(sysCfgTy(), c, mkSysRun(mkList(thTy(), tm, tp), mkGCh(mkCS1(cl, buf, cvc), nat1))),
				tAnd(tApps(chanOKDef, s, r, cl, buf),
					tAnd(tArr(tEq(boolTy(), dc, mkBool(true)), tEq(boolTy(), cl, mkBool(true))),
						tAnd(tApps(mainAt, km, r, dc, tm), tApps(prodAt, kp, s, cl, tp))))))
	}
	postTys := []proof.Term{natTy(), natTy(), natTy(), natTy(), boolTy(), boolTy(), bufTy, vcTy(), thTy(), thTy()}
	postNms := []string{"km", "kp", "s", "r", "cl", "dc", "buf", "cvc", "tm", "tp"}
	postAt := e.def("P.PostAt", tArrs(natTy(), sysCfgTy(), tProp),
		tLams([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			var build func(i int, cur []proof.Term) proof.Term
			build = func(i int, cur []proof.Term) proof.Term {
				if i == len(postTys) {
					return postBody(v("k"), v("c"), cur)
				}
				return tEx(postTys[i], tLam(postNms[i], postTys[i], func(x proof.Term) proof.Term {
					return build(i+1, append(append([]proof.Term(nil), cur...), x))
				}))
			}
			return build(0, nil)
		}))
	onlyMainTys := []proof.Term{natTy(), boolTy(), bufTy, vcTy(), thTy()}
	onlyMainNms := []string{"r", "dc", "buf", "cvc", "tm"}
	onlyMainBody := func(k, c proof.Term, w []proof.Term) proof.Term {
		return tAnd(tEq(sysCfgTy(), c, mkSysRun(mkList(thTy(), w[4]), mkGCh(mkCS1(mkBool(true), w[2], w[3]), nat1))),
			tAnd(tApps(chanOKDef, nat3, w[0], mkBool(true), w[2]), tApps(mainAt, k, w[0], w[1], w[4])))
	}
	onlyMainAt := e.def("P.OnlyMainAt", tArrs(natTy(), sysCfgTy(), tProp),
		tLams([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			var build func(i int, cur []proof.Term) proof.Term
			build = func(i int, cur []proof.Term) proof.Term {
				if i == len(onlyMainTys) {
					return onlyMainBody(v("k"), v("c"), cur)
				}
				return tEx(onlyMainTys[i], tLam(onlyMainNms[i], onlyMainTys[i], func(x proof.Term) proof.Term {
					return build(i+1, append(append([]proof.Term(nil), cur...), x))
				}))
			}
			return build(0, nil)
		}))
	onlyProdTys := []proof.Term{bufTy, vcTy(), thTy()}
	onlyProdNms := []string{"buf", "cvc", "tp"}
	onlyProdBody := func(k, c proof.Term, w []proof.Term) proof.Term {
		return tAnd(tEq(sysCfgTy(), c, mkSysRun(mkList(thTy(), w[2]), mkGCh(mkCS1(mkBool(true), w[0], w[1]), nat1))),
			tApps(prodAt, k, nat3, mkBool(true), w[2]))
	}
	onlyProdAt := e.def("P.OnlyProdAt", tArrs(natTy(), sysCfgTy(), tProp),
		tLams([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			var build func(i int, cur []proof.Term) proof.Term
			build = func(i int, cur []proof.Term) proof.Term {
				if i == len(onlyProdTys) {
					return onlyProdBody(v("k"), v("c"), cur)
				}
				return tEx(onlyProdTys[i], tLam(onlyProdNms[i], onlyProdTys[i], func(x proof.Term) proof.Term {
					return build(i+1, append(append([]proof.Term(nil), cur...), x))
				}))
			}
			return build(0, nil)
		}))
	emptyAt := e.def("P.EmptyAt", tArrs(natTy(), sysCfgTy(), tProp),
		tLams([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tAnd(tEq(natTy(), v("k"), nat1), tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), v("c"), mkSysRun(mkNil(thTy()), g)) })))
		}))
	termAt := e.def("P.TermAt", tArrs(natTy(), sysCfgTy(), tProp),
		tLams([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tAnd(tEq(natTy(), v("k"), nat0), tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), v("c"), tApp(tC("CoreGo.SysConfig.terminated"), g)) })))
		}))
	invParts := func(k, c proof.Term) []proof.Term {
		return []proof.Term{
			tApps(preAt, k, c), tApps(postAt, k, c), tApps(onlyMainAt, k, c),
			tApps(onlyProdAt, k, c), tApps(emptyAt, k, c), tApps(termAt, k, c),
		}
	}
	invAt := e.def("P.InvAt", tArrs(natTy(), sysCfgTy(), tProp),
		tLams([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return mkOrChain(invParts(v("k"), v("c")))
		}))
	stepGoalDef := e.def("P.StepGoal", tArrs(natTy(), sysCfgTy(), tProp),
		tLams([]tBnd{{"k", natTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tEx(natTy(), tLam("k2", natTy(), func(k2 proof.Term) proof.Term { return tAnd(natLt(k2, v("k")), tApps(invAt, k2, v("c2"))) }))
		}))
	stepGoal := func(k, c2 proof.Term) proof.Term { return tApps(stepGoalDef, k, c2) }
	introStepGoal := func(k, k2, c2, hlt, hInv proof.Term) proof.Term {
		pred := tLam("x", natTy(), func(x proof.Term) proof.Term { return tAnd(natLt(x, k), tApps(invAt, x, c2)) })
		return tExI(natTy(), pred, k2, tAndI(natLt(k2, k), tApps(invAt, k2, c2), hlt, hInv))
	}
	// Helpers to build MainAt/ProdAt/PreAt intros
	preTermDefs := make([]proof.Term, len(preNodes))
	for i, n := range preNodes {
		rk := rewriteBVs(mkNat(n.rank))
		preTermDefs[i] = e.def(fmt.Sprintf("P.PreT_%d", i), tArrs(natTy(), sysCfgTy(), tProp),
			tLams([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
				return tAnd(tEq(natTy(), v("k"), rk), tApp(prePreds[i], v("c")))
			}))
	}
	mainTermDefs := make([]proof.Term, len(mainNodes))
	for i, n := range mainNodes {
		rk, rc, dcc := rewriteBVs(mkNat(n.rank)), rewriteBVs(mkNat(n.recvd)), mkBool(n.doneCl)
		mainTermDefs[i] = e.def(fmt.Sprintf("P.MT_%d", i), tArrs(natTy(), natTy(), boolTy(), thTy(), tProp),
			tLams([]tBnd{{"k", natTy()}, {"r", natTy()}, {"dc", boolTy()}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
				return tAnd(tEq(natTy(), v("k"), rk), tAnd(tEq(natTy(), v("r"), rc), tAnd(tEq(boolTy(), v("dc"), dcc), tApp(mainPreds[i], v("th")))))
			}))
	}
	prodTermDefs := make([]proof.Term, len(prodNodes))
	for i, n := range prodNodes {
		rk, sc, clc := rewriteBVs(mkNat(n.rank)), rewriteBVs(mkNat(n.sent)), mkBool(n.closed)
		prodTermDefs[i] = e.def(fmt.Sprintf("P.PT_%d", i), tArrs(natTy(), natTy(), boolTy(), thTy(), tProp),
			tLams([]tBnd{{"k", natTy()}, {"s", natTy()}, {"cl", boolTy()}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
				return tAnd(tEq(natTy(), v("k"), rk), tAnd(tEq(natTy(), v("s"), sc), tAnd(tEq(boolTy(), v("cl"), clc), tApp(prodPreds[i], v("th")))))
			}))
	}
	type namedOrTree struct {
		root  proof.Term
		left  *namedOrTree
		right *namedOrTree
		lo, hi int
	}
	var buildNamedOr func(pfx string, bnds []tBnd, leaves []proof.Term, lo, hi int) *namedOrTree
	buildNamedOr = func(pfx string, bnds []tBnd, leaves []proof.Term, lo, hi int) *namedOrTree {
		if hi-lo == 1 {
			return &namedOrTree{root: leaves[lo], lo: lo, hi: hi}
		}
		mid := lo + (hi-lo)/2
		l := buildNamedOr(pfx, bnds, leaves, lo, mid)
		r := buildNamedOr(pfx, bnds, leaves, mid, hi)
		tys := make([]proof.Term, len(bnds)+1)
		for i, b := range bnds {
			tys[i] = b.ty
		}
		tys[len(bnds)] = tProp
		nd := e.def(fmt.Sprintf("%s_%d_%d", pfx, lo, hi), tArrs(tys...),
			tLams(bnds, func(v func(string) proof.Term) proof.Term {
				args := make([]proof.Term, len(bnds))
				for i, b := range bnds {
					args[i] = v(b.n)
				}
				return tOr(tApps(l.root, args...), tApps(r.root, args...))
			}))
		return &namedOrTree{root: nd, left: l, right: r, lo: lo, hi: hi}
	}
	var introOrNamed func(tr *namedOrTree, idx int, h proof.Term, args ...proof.Term) proof.Term
	introOrNamed = func(tr *namedOrTree, idx int, h proof.Term, args ...proof.Term) proof.Term {
		if tr.hi-tr.lo == 1 {
			return h
		}
		mid := tr.left.hi
		if idx < mid {
			return tOrInl(tApps(tr.left.root, args...), tApps(tr.right.root, args...), introOrNamed(tr.left, idx, h, args...))
		}
		return tOrInr(tApps(tr.left.root, args...), tApps(tr.right.root, args...), introOrNamed(tr.right, idx, h, args...))
	}
	var elimOrNamed func(tr *namedOrTree, h, goal proof.Term, br func(i int, hi proof.Term) proof.Term, args ...proof.Term) proof.Term
	elimOrNamed = func(tr *namedOrTree, h, goal proof.Term, br func(i int, hi proof.Term) proof.Term, args ...proof.Term) proof.Term {
		if tr.hi-tr.lo == 1 {
			return br(tr.lo, h)
		}
		lTy := tApps(tr.left.root, args...)
		rTy := tApps(tr.right.root, args...)
		return tOrRec(lTy, rTy, goal,
			tLam("hl", lTy, func(hl proof.Term) proof.Term { return elimOrNamed(tr.left, hl, goal, br, args...) }),
			tLam("hr", rTy, func(hr proof.Term) proof.Term { return elimOrNamed(tr.right, hr, goal, br, args...) }), h)
	}
	preOrTree := buildNamedOr("P.PreOr", []tBnd{{"k", natTy()}, {"c", sysCfgTy()}}, preTermDefs, 0, len(preNodes))
	mainOrTree := buildNamedOr("P.MOr", []tBnd{{"k", natTy()}, {"r", natTy()}, {"dc", boolTy()}, {"th", thTy()}}, mainTermDefs, 0, len(mainNodes))
	prodOrTree := buildNamedOr("P.POr", []tBnd{{"k", natTy()}, {"s", natTy()}, {"cl", boolTy()}, {"th", thTy()}}, prodTermDefs, 0, len(prodNodes))
	_ = preOrTree; _ = mainOrTree; _ = prodOrTree
	mkPreTerms := func(k, c proof.Term) []proof.Term {
		ps := make([]proof.Term, len(preNodes))
		for i := range preNodes {
			ps[i] = tApps(preTermDefs[i], k, c)
		}
		return ps
	}
	mkMainTerms := func(k, r, dc, th proof.Term) []proof.Term {
		ps := make([]proof.Term, len(mainNodes))
		for i := range mainNodes {
			ps[i] = tApps(mainTermDefs[i], k, r, dc, th)
		}
		return ps
	}
	mkProdTerms := func(k, s, cl, th proof.Term) []proof.Term {
		ps := make([]proof.Term, len(prodNodes))
		for i := range prodNodes {
			ps[i] = tApps(prodTermDefs[i], k, s, cl, th)
		}
		return ps
	}
	_ = mkPreTerms; _ = mkMainTerms; _ = mkProdTerms
	preAtIntroDefs := make([]proof.Term, len(preNodes))
	for i, n := range preNodes {
		kCur := rewriteBVs(mkNat(n.rank))
		preAtIntroDefs[i] = e.def(fmt.Sprintf("P.preAt_i_%d", i),
			tPi("c", sysCfgTy(), func(c proof.Term) proof.Term {
				return tArr(tApp(prePreds[i], c), tApps(preAt, kCur, c))
			}),
			tLam("c", sysCfgTy(), func(c proof.Term) proof.Term {
				return tLam("h", tApp(prePreds[i], c), func(h proof.Term) proof.Term {
					return introOrNamed(preOrTree, i, tAndI(tEq(natTy(), kCur, kCur), tApp(prePreds[i], c), tRefl(natTy(), kCur), h), kCur, c)
				})
			}))
	}
	mainAtIntroDefs := make([]proof.Term, len(mainNodes))
	for i, n := range mainNodes {
		kCur := rewriteBVs(mkNat(n.rank))
		rCur := rewriteBVs(mkNat(n.recvd))
		dcCur := mkBool(n.doneCl)
		mainAtIntroDefs[i] = e.def(fmt.Sprintf("P.mainAt_i_%d", i),
			tPi("th", thTy(), func(th proof.Term) proof.Term {
				return tArr(tApp(mainPreds[i], th), tApps(mainAt, kCur, rCur, dcCur, th))
			}),
			tLam("th", thTy(), func(th proof.Term) proof.Term {
				return tLam("h", tApp(mainPreds[i], th), func(h proof.Term) proof.Term {
					return introOrNamed(mainOrTree, i,
						andIntro([]proof.Term{tEq(natTy(), kCur, kCur), tEq(natTy(), rCur, rCur), tEq(boolTy(), dcCur, dcCur), tApp(mainPreds[i], th)},
							[]proof.Term{tRefl(natTy(), kCur), tRefl(natTy(), rCur), tRefl(boolTy(), dcCur), h}), kCur, rCur, dcCur, th)
				})
			}))
	}
	prodAtIntroDefs := make([]proof.Term, len(prodNodes))
	for i, n := range prodNodes {
		kCur := rewriteBVs(mkNat(n.rank))
		sCur := rewriteBVs(mkNat(n.sent))
		clCur := mkBool(n.closed)
		prodAtIntroDefs[i] = e.def(fmt.Sprintf("P.prodAt_i_%d", i),
			tPi("th", thTy(), func(th proof.Term) proof.Term {
				return tArr(tApp(prodPreds[i], th), tApps(prodAt, kCur, sCur, clCur, th))
			}),
			tLam("th", thTy(), func(th proof.Term) proof.Term {
				return tLam("h", tApp(prodPreds[i], th), func(h proof.Term) proof.Term {
					return introOrNamed(prodOrTree, i,
						andIntro([]proof.Term{tEq(natTy(), kCur, kCur), tEq(natTy(), sCur, sCur), tEq(boolTy(), clCur, clCur), tApp(prodPreds[i], th)},
							[]proof.Term{tRefl(natTy(), kCur), tRefl(natTy(), sCur), tRefl(boolTy(), clCur), h}), kCur, sCur, clCur, th)
				})
			}))
	}
	mainNextGoalDef := e.def("P.MainNextGoal",
		tArrs(natTy(), natTy(), natTy(), boolTy(), boolTy(), bufTy, vcTy(), cfgTy(), tProp),
		tLams([]tBnd{{"km", natTy()}, {"s", natTy()}, {"r", natTy()}, {"dc", boolTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tEx(natTy(), tLam("km2", natTy(), func(km2 proof.Term) proof.Term {
				return tEx(natTy(), tLam("r2", natTy(), func(r2 proof.Term) proof.Term {
					return tEx(boolTy(), tLam("dc2", boolTy(), func(dc2 proof.Term) proof.Term {
						return tEx(bufTy, tLam("buf2", bufTy, func(buf2 proof.Term) proof.Term {
							return tEx(thTy(), tLam("tm2", thTy(), func(tm2 proof.Term) proof.Term {
								return tAnd(natLt(km2, v("km")),
									tAnd(tApps(chanOKDef, v("s"), r2, v("cl"), buf2),
										tAnd(tArr(tEq(boolTy(), dc2, mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))),
											tAnd(tApps(mainAt, km2, r2, dc2, tm2),
												tEx(stmtTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
													return tEx(locTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term {
														return tAnd(tEq(thTy(), tm2, mkTh(nat0, sx, lx)),
															tEq(cfgTy(), v("c2"), mkRunCfg(sx, lx, mkGCh(mkCS1(v("cl"), buf2, v("cvc")), nat1))))
													}))
												}))))))
							}))
						}))
					}))
				}))
			}))
		}))
	mainNextGoal := func(km, s, r, dc, cl, buf, cvc, c2 proof.Term) proof.Term {
		return tApps(mainNextGoalDef, km, s, r, dc, cl, buf, cvc, c2)
	}
	introMainNextDef := e.def("P.intro_main_next",
		tPis([]tBnd{{"km", natTy()}, {"s", natTy()}, {"r", natTy()}, {"dc", boolTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"c2", cfgTy()},
			{"km2", natTy()}, {"r2", natTy()}, {"dc2", boolTy()}, {"buf2", bufTy}, {"sx", stmtTy()}, {"lx", locTy()}}, func(v func(string) proof.Term) proof.Term {
			tm2 := mkTh(nat0, v("sx"), v("lx"))
			return tArrs(
				natLt(v("km2"), v("km")),
				tApps(chanOKDef, v("s"), v("r2"), v("cl"), v("buf2")),
				tArr(tEq(boolTy(), v("dc2"), mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))),
				tApps(mainAt, v("km2"), v("r2"), v("dc2"), tm2),
				tEq(cfgTy(), v("c2"), mkRunCfg(v("sx"), v("lx"), mkGCh(mkCS1(v("cl"), v("buf2"), v("cvc")), nat1))),
				mainNextGoal(v("km"), v("s"), v("r"), v("dc"), v("cl"), v("buf"), v("cvc"), v("c2")))
		}),
		tLams([]tBnd{{"km", natTy()}, {"s", natTy()}, {"r", natTy()}, {"dc", boolTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"c2", cfgTy()},
			{"km2", natTy()}, {"r2", natTy()}, {"dc2", boolTy()}, {"buf2", bufTy}, {"sx", stmtTy()}, {"lx", locTy()}}, func(v func(string) proof.Term) proof.Term {
			tm2 := mkTh(nat0, v("sx"), v("lx"))
			return tLamPrems([]proof.Term{
				natLt(v("km2"), v("km")),
				tApps(chanOKDef, v("s"), v("r2"), v("cl"), v("buf2")),
				tArr(tEq(boolTy(), v("dc2"), mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))),
				tApps(mainAt, v("km2"), v("r2"), v("dc2"), tm2),
				tEq(cfgTy(), v("c2"), mkRunCfg(v("sx"), v("lx"), mkGCh(mkCS1(v("cl"), v("buf2"), v("cvc")), nat1))),
			}, func(hp []proof.Term) proof.Term {
				eqTh := exIntro([]proof.Term{stmtTy(), locTy()}, []string{"sx", "lx"}, func(w []proof.Term) proof.Term {
					return tAnd(tEq(thTy(), tm2, mkTh(nat0, w[0], w[1])), tEq(cfgTy(), v("c2"), mkRunCfg(w[0], w[1], mkGCh(mkCS1(v("cl"), v("buf2"), v("cvc")), nat1))))
				}, []proof.Term{v("sx"), v("lx")}, tAndI(tEq(thTy(), tm2, tm2), tEq(cfgTy(), v("c2"), mkRunCfg(v("sx"), v("lx"), mkGCh(mkCS1(v("cl"), v("buf2"), v("cvc")), nat1))), tRefl(thTy(), tm2), hp[4]))
				ps2 := []proof.Term{natLt(v("km2"), v("km")), tApps(chanOKDef, v("s"), v("r2"), v("cl"), v("buf2")), tArr(tEq(boolTy(), v("dc2"), mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))), tApps(mainAt, v("km2"), v("r2"), v("dc2"), tm2),
					tEx(stmtTy(), tLam("sx", stmtTy(), func(sx2 proof.Term) proof.Term { return tEx(locTy(), tLam("lx", locTy(), func(lx2 proof.Term) proof.Term { return tAnd(tEq(thTy(), tm2, mkTh(nat0, sx2, lx2)), tEq(cfgTy(), v("c2"), mkRunCfg(sx2, lx2, mkGCh(mkCS1(v("cl"), v("buf2"), v("cvc")), nat1)))) })) }))}
				return exIntro([]proof.Term{natTy(), natTy(), boolTy(), bufTy, thTy()}, []string{"km2", "r2", "dc2", "buf2", "tm2"},
					func(w []proof.Term) proof.Term {
						return tAnd(natLt(w[0], v("km")), tAnd(tApps(chanOKDef, v("s"), w[1], v("cl"), w[3]), tAnd(tArr(tEq(boolTy(), w[2], mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))), tAnd(tApps(mainAt, w[0], w[1], w[2], w[4]),
							tEx(stmtTy(), tLam("sx", stmtTy(), func(sx2 proof.Term) proof.Term { return tEx(locTy(), tLam("lx", locTy(), func(lx2 proof.Term) proof.Term { return tAnd(tEq(thTy(), w[4], mkTh(nat0, sx2, lx2)), tEq(cfgTy(), v("c2"), mkRunCfg(sx2, lx2, mkGCh(mkCS1(v("cl"), w[3], v("cvc")), nat1)))) })) }))))))
					}, []proof.Term{v("km2"), v("r2"), v("dc2"), v("buf2"), tm2}, andIntro(ps2, []proof.Term{hp[0], hp[1], hp[2], hp[3], eqTh}))
			})
		}))
	introMainNext := func(km, s, r, dc, cl, buf, cvc, c2, km2, r2, dc2, buf2, sx, lx, hlt, hch, hdc, hma, heqC proof.Term) proof.Term {
		return tApps(introMainNextDef, km, s, r, dc, cl, buf, cvc, c2, km2, r2, dc2, buf2, sx, lx, hlt, hch, hdc, hma, heqC)
	}
	prodNextGoalDef := e.def("P.ProdNextGoal",
		tArrs(natTy(), natTy(), natTy(), natTy(), boolTy(), bufTy, vcTy(), cfgTy(), tProp),
		tLams([]tBnd{{"tid", natTy()}, {"kp", natTy()}, {"s", natTy()}, {"r", natTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tEx(natTy(), tLam("kp2", natTy(), func(kp2 proof.Term) proof.Term {
				return tEx(natTy(), tLam("s2", natTy(), func(s2 proof.Term) proof.Term {
					return tEx(boolTy(), tLam("cl2", boolTy(), func(cl2 proof.Term) proof.Term {
						return tEx(bufTy, tLam("buf2", bufTy, func(buf2 proof.Term) proof.Term {
							return tEx(vcTy(), tLam("cvc2", vcTy(), func(cvc2 proof.Term) proof.Term {
								return tEx(thTy(), tLam("tp2", thTy(), func(tp2 proof.Term) proof.Term {
									return tAnd(natLt(kp2, v("kp")),
										tAnd(tApps(chanOKDef, s2, v("r"), cl2, buf2),
											tAnd(tArr(tEq(boolTy(), v("cl"), mkBool(true)), tEq(boolTy(), cl2, mkBool(true))),
												tAnd(tApps(prodAt, kp2, s2, cl2, tp2),
													tEx(stmtTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
														return tEx(locTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term {
															return tAnd(tEq(thTy(), tp2, mkTh(v("tid"), sx, lx)),
																tEq(cfgTy(), v("c2"), mkRunCfg(sx, lx, mkGCh(mkCS1(cl2, buf2, cvc2), nat1))))
														}))
													}))))))
								}))
							}))
						}))
					}))
				}))
			}))
		}))
	prodNextGoal := func(tid, kp, s, r, cl, buf, cvc, c2 proof.Term) proof.Term {
		return tApps(prodNextGoalDef, tid, kp, s, r, cl, buf, cvc, c2)
	}
	introProdNextDef := e.def("P.intro_prod_next",
		tPis([]tBnd{{"tid", natTy()}, {"kp", natTy()}, {"s", natTy()}, {"r", natTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"c2", cfgTy()},
			{"kp2", natTy()}, {"s2", natTy()}, {"cl2", boolTy()}, {"buf2", bufTy}, {"cvc2", vcTy()}, {"sx", stmtTy()}, {"lx", locTy()}}, func(v func(string) proof.Term) proof.Term {
			tp2 := mkTh(v("tid"), v("sx"), v("lx"))
			return tArrs(
				natLt(v("kp2"), v("kp")),
				tApps(chanOKDef, v("s2"), v("r"), v("cl2"), v("buf2")),
				tArr(tEq(boolTy(), v("cl"), mkBool(true)), tEq(boolTy(), v("cl2"), mkBool(true))),
				tApps(prodAt, v("kp2"), v("s2"), v("cl2"), tp2),
				tEq(cfgTy(), v("c2"), mkRunCfg(v("sx"), v("lx"), mkGCh(mkCS1(v("cl2"), v("buf2"), v("cvc2")), nat1))),
				prodNextGoal(v("tid"), v("kp"), v("s"), v("r"), v("cl"), v("buf"), v("cvc"), v("c2")))
		}),
		tLams([]tBnd{{"tid", natTy()}, {"kp", natTy()}, {"s", natTy()}, {"r", natTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"c2", cfgTy()},
			{"kp2", natTy()}, {"s2", natTy()}, {"cl2", boolTy()}, {"buf2", bufTy}, {"cvc2", vcTy()}, {"sx", stmtTy()}, {"lx", locTy()}}, func(v func(string) proof.Term) proof.Term {
			tp2 := mkTh(v("tid"), v("sx"), v("lx"))
			return tLamPrems([]proof.Term{
				natLt(v("kp2"), v("kp")),
				tApps(chanOKDef, v("s2"), v("r"), v("cl2"), v("buf2")),
				tArr(tEq(boolTy(), v("cl"), mkBool(true)), tEq(boolTy(), v("cl2"), mkBool(true))),
				tApps(prodAt, v("kp2"), v("s2"), v("cl2"), tp2),
				tEq(cfgTy(), v("c2"), mkRunCfg(v("sx"), v("lx"), mkGCh(mkCS1(v("cl2"), v("buf2"), v("cvc2")), nat1))),
			}, func(hp []proof.Term) proof.Term {
				eqTh := exIntro([]proof.Term{stmtTy(), locTy()}, []string{"sx", "lx"}, func(w []proof.Term) proof.Term {
					return tAnd(tEq(thTy(), tp2, mkTh(v("tid"), w[0], w[1])), tEq(cfgTy(), v("c2"), mkRunCfg(w[0], w[1], mkGCh(mkCS1(v("cl2"), v("buf2"), v("cvc2")), nat1))))
				}, []proof.Term{v("sx"), v("lx")}, tAndI(tEq(thTy(), tp2, tp2), tEq(cfgTy(), v("c2"), mkRunCfg(v("sx"), v("lx"), mkGCh(mkCS1(v("cl2"), v("buf2"), v("cvc2")), nat1))), tRefl(thTy(), tp2), hp[4]))
				ps2 := []proof.Term{natLt(v("kp2"), v("kp")), tApps(chanOKDef, v("s2"), v("r"), v("cl2"), v("buf2")), tArr(tEq(boolTy(), v("cl"), mkBool(true)), tEq(boolTy(), v("cl2"), mkBool(true))), tApps(prodAt, v("kp2"), v("s2"), v("cl2"), tp2),
					tEx(stmtTy(), tLam("sx", stmtTy(), func(sx2 proof.Term) proof.Term { return tEx(locTy(), tLam("lx", locTy(), func(lx2 proof.Term) proof.Term { return tAnd(tEq(thTy(), tp2, mkTh(v("tid"), sx2, lx2)), tEq(cfgTy(), v("c2"), mkRunCfg(sx2, lx2, mkGCh(mkCS1(v("cl2"), v("buf2"), v("cvc2")), nat1)))) })) }))}
				return exIntro([]proof.Term{natTy(), natTy(), boolTy(), bufTy, vcTy(), thTy()}, []string{"kp2", "s2", "cl2", "buf2", "cvc2", "tp2"},
					func(w []proof.Term) proof.Term {
						return tAnd(natLt(w[0], v("kp")), tAnd(tApps(chanOKDef, w[1], v("r"), w[2], w[3]), tAnd(tArr(tEq(boolTy(), v("cl"), mkBool(true)), tEq(boolTy(), w[2], mkBool(true))), tAnd(tApps(prodAt, w[0], w[1], w[2], w[5]),
							tEx(stmtTy(), tLam("sx", stmtTy(), func(sx2 proof.Term) proof.Term { return tEx(locTy(), tLam("lx", locTy(), func(lx2 proof.Term) proof.Term { return tAnd(tEq(thTy(), w[5], mkTh(v("tid"), sx2, lx2)), tEq(cfgTy(), v("c2"), mkRunCfg(sx2, lx2, mkGCh(mkCS1(w[2], w[3], w[4]), nat1)))) })) }))))))
					}, []proof.Term{v("kp2"), v("s2"), v("cl2"), v("buf2"), v("cvc2"), tp2}, andIntro(ps2, []proof.Term{hp[0], hp[1], hp[2], hp[3], eqTh}))
			})
		}))
	introProdNext := func(tid, kp, s, r, cl, buf, cvc, c2, kp2, s2, cl2, buf2, cvc2, sx, lx, hlt, hch, hclm, hpa, heqC proof.Term) proof.Term {
		return tApps(introProdNextDef, tid, kp, s, r, cl, buf, cvc, c2, kp2, s2, cl2, buf2, cvc2, sx, lx, hlt, hch, hclm, hpa, heqC)
	}

	// =========================================================================
	// Emit compact per-node step lemmas: P.mainStep_i, P.prodStep_i, P.preStep_i
	// =========================================================================
	lhfCache := map[string]proof.Term{}
	lhfCnt := 0
	buildLHFree10 := func(lh []tKV, v10 proof.Term) proof.Term {
		var sb strings.Builder
		sb.WriteString("lhf|")
		for _, kv := range lh {
			fmt.Fprintf(&sb, "%d=", kv.k)
			if kv.k == 10 {
				sb.WriteString("V10")
			} else {
				termKey(kv.v, &sb)
			}
			sb.WriteByte(';')
		}
		key := sb.String()
		c, ok := lhfCache[key]
		if !ok {
			lhfCnt++
			c = e.def(fmt.Sprintf("P.lhf_%d", lhfCnt), tArr(valTy(), heapTy()),
				tLam("v10", valTy(), func(vx proof.Term) proof.Term {
					return buildLHWithFree10(lh, true, vx)
				}))
			lhfCache[key] = c
		}
		return tApp(c, v10)
	}
	buildLHNode := func(n pNode, v10 proof.Term) proof.Term {
		if n.free10 {
			return buildLHFree10(n.lh, v10)
		}
		return intern("lh", heapTy(), buildLHWithFree10(n.lh, false, proof.Term{}))
	}
	// 1. P.mainStep_i (70 tiny lemmas)
	mainStepDefs := make([]proof.Term, len(mainNodes))
	for i, n := range mainNodes {
		idx, nd := i, n
		stT := internStmt(nd.stmt)
		fsT := internFS(nd.fs)
		kCur := rewriteBVs(mkNat(nd.rank))
		rCur := rewriteBVs(mkNat(nd.recvd))
		dcCur := mkBool(nd.doneCl)
		mkBody := func(s, cl, buf, cvc, vc, v10, c2, hch, hdc, hst proof.Term) proof.Term {
			lhT := buildLHNode(nd, v10)
			goal := mainNextGoal(kCur, s, rCur, dcCur, cl, buf, cvc, c2)
			return invASTFast(nd, nd.stmt, lhT, vc, fsT, mkCS1(cl, buf, cvc), nat1, cl, buf, cvc, nat0, c2, hst, goal,
				func(kind string, nextS, nextLH, nextVC, nextFS, _, _, eqC proof.Term, extra ...proof.Term) proof.Term {
					toIdx := -1
					for _, ed := range nd.edges {
						if ed.kind == kind {
							toIdx = ed.to
							break
						}
					}
					if toIdx < 0 {
						hBuf := tAndL(tApps(chanBufDef, s, rCur, buf), tAnd(natLe(s, nat3), tArr(tEq(boolTy(), cl, mkBool(true)), tEq(natTy(), s, nat3))), hch)
						hTail := tAndR(tApps(chanBufDef, s, rCur, buf), tAnd(natLe(s, nat3), tArr(tEq(boolTy(), cl, mkBool(true)), tEq(natTy(), s, nat3))), hch)
						hSLe3 := tAndL(natLe(s, nat3), tArr(tEq(boolTy(), cl, mkBool(true)), tEq(natTy(), s, nat3)), hTail)
						hClS3 := tAndR(natLe(s, nat3), tArr(tEq(boolTy(), cl, mkBool(true)), tEq(natTy(), s, nat3)), hTail)
						if kind == "recvClosed" {
							hS3 := tApp(hClS3, extra[0])
							hSR := tApps(chanClosedEq, s, rCur, buf, hBuf, extra[1])
							return tFalseRec(goal, natNe(3, nd.recvd, tEqTrans(natTy(), nat3, s, rCur, tEqSymm(natTy(), s, nat3, hS3), hSR)))
						}
						if kind == "recvOk" {
							eqB, val, mvc, rest := extra[0], extra[1], extra[2], extra[3]
							hGe := tApps(chanPopGe, s, rCur, buf, mkPair(valTy(), vcTy(), val, mvc), rest, hBuf, eqB)
							return tFalseRec(goal, tApps(natLtIrrefl, nat3, tApps(natLeTrans, rewriteBVs(mkNat(4)), s, nat3, hGe, hSLe3)))
						}
						panic(fmt.Sprintf("main node %d missing edge kind %s", idx, kind))
					}
					nn := mainNodes[toIdx]
					k2 := rewriteBVs(mkNat(nn.rank))
					r2 := rewriteBVs(mkNat(nn.recvd))
					dc2 := mkBool(nn.doneCl)
					hMNext := func(th proof.Term, lhTarget proof.Term, v10w proof.Term) proof.Term {
						if nn.free10 {
							return tExI(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
								return tEx(valTy(), tLam("v10x", valTy(), func(v10x proof.Term) proof.Term {
									return tEq(thTy(), th, mkTh(nat0, internStmt(nn.stmt), mkLocFree(buildLHFree10(nn.lh, v10x), vx, internFS(nn.fs))))
								}))
							}), nextVC, tExI(valTy(), tLam("v10x", valTy(), func(v10x proof.Term) proof.Term {
								return tEq(thTy(), th, mkTh(nat0, internStmt(nn.stmt), mkLocFree(buildLHFree10(nn.lh, v10x), nextVC, internFS(nn.fs))))
							}), v10w, tRefl(thTy(), th)))
						}
						_ = lhTarget
						return tExI(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
							return tEq(thTy(), th, mkTh(nat0, internStmt(nn.stmt), mkLocFree(intern("lh", heapTy(), buildLHWithFree10(nn.lh, false, proof.Term{})), vx, internFS(nn.fs))))
						}), nextVC, tRefl(thTy(), th))
					}
					buf2 := buf
					hch2 := hch
					hdc2 := hdc
					v10w := v10
					if kind == "recvOk" {
						eqB, val, mvc, rest := extra[0], extra[1], extra[2], extra[3]
						buf2 = rest
						v10w = val
						// rCur < 3 -> s <= 3 & ChanBuf s rCur buf & buf = (val,mvc)::rest => ChanOK s (rCur+1) cl rest!
						hBuf := tAndL(tApps(chanBufDef, s, rCur, buf), tAnd(natLe(s, nat3), tArr(tEq(boolTy(), cl, mkBool(true)), tEq(natTy(), s, nat3))), hch)
						hTail := tAndR(tApps(chanBufDef, s, rCur, buf), tAnd(natLe(s, nat3), tArr(tEq(boolTy(), cl, mkBool(true)), tEq(natTy(), s, nat3))), hch)
						hB2 := tApps(chanPop, s, rCur, buf, mkPair(valTy(), vcTy(), val, mvc), rest, hBuf, eqB)
						hch2 = tAndI(tApps(chanBufDef, s, r2, rest), tAnd(natLe(s, nat3), tArr(tEq(boolTy(), cl, mkBool(true)), tEq(natTy(), s, nat3))), hB2, hTail)
					} else if kind == "recvClosed" {
						hCl := extra[0]
						hdc2 = tLam("_", tEq(boolTy(), mkBool(true), mkBool(true)), func(proof.Term) proof.Term { return hCl })
					}
					// Check concrete nextLH matches nn.lh!
					nnLHT := buildLHNode(nn, v10w)
					tm2 := mkTh(nat0, internStmt(nn.stmt), mkLocFree(nnLHT, nextVC, internFS(nn.fs)))
					eqNext := tEqTrans(cfgTy(), c2, mkRunCfg(nextS, mkLocFree(nextLH, nextVC, nextFS), mkGCh(mkCS1(cl, buf2, cvc), nat1)),
						mkRunCfg(internStmt(nn.stmt), mkLocFree(nnLHT, nextVC, internFS(nn.fs)), mkGCh(mkCS1(cl, buf2, cvc), nat1)),
						eqC, tRefl(cfgTy(), mkRunCfg(internStmt(nn.stmt), mkLocFree(nnLHT, nextVC, internFS(nn.fs)), mkGCh(mkCS1(cl, buf2, cvc), nat1))))
					hMA := tApps(mainAtIntroDefs[toIdx], tm2, hMNext(tm2, nnLHT, v10w))
					return introMainNext(kCur, s, rCur, dcCur, cl, buf, cvc, c2, k2, r2, dc2, buf2, internStmt(nn.stmt), mkLocFree(nnLHT, nextVC, internFS(nn.fs)),
						natLtConcrete(nn.rank, nd.rank), hch2, hdc2, hMA, eqNext)
				})
		}
		if nd.free10 {
			mainStepDefs[idx] = e.def(fmt.Sprintf("P.mStep_%d", idx),
				tPis([]tBnd{{"s", natTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"vc", vcTy()}, {"v10", valTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
					lhT := buildLHNode(nd, v("v10"))
					return tArr(tApps(chanOKDef, v("s"), rCur, v("cl"), v("buf")),
						tArr(tArr(tEq(boolTy(), dcCur, mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))),
							tArr(mkStep(p, nat0, mkRunCfg(stT, mkLocFree(lhT, v("vc"), fsT), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
								mainNextGoal(kCur, v("s"), rCur, dcCur, v("cl"), v("buf"), v("cvc"), v("c2")))))
				}),
				tLams([]tBnd{{"s", natTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"vc", vcTy()}, {"v10", valTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
					lhT := buildLHNode(nd, v("v10"))
					return tLamPrems([]proof.Term{
						tApps(chanOKDef, v("s"), rCur, v("cl"), v("buf")),
						tArr(tEq(boolTy(), dcCur, mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))),
						mkStep(p, nat0, mkRunCfg(stT, mkLocFree(lhT, v("vc"), fsT), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
					}, func(hp []proof.Term) proof.Term {
						return mkBody(v("s"), v("cl"), v("buf"), v("cvc"), v("vc"), v("v10"), v("c2"), hp[0], hp[1], hp[2])
					})
				}))
		} else {
			mainStepDefs[idx] = e.def(fmt.Sprintf("P.mStep_%d", idx),
				tPis([]tBnd{{"s", natTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"vc", vcTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
					lhT := buildLHNode(nd, proof.Term{})
					return tArr(tApps(chanOKDef, v("s"), rCur, v("cl"), v("buf")),
						tArr(tArr(tEq(boolTy(), dcCur, mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))),
							tArr(mkStep(p, nat0, mkRunCfg(stT, mkLocFree(lhT, v("vc"), fsT), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
								mainNextGoal(kCur, v("s"), rCur, dcCur, v("cl"), v("buf"), v("cvc"), v("c2")))))
				}),
				tLams([]tBnd{{"s", natTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"vc", vcTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
					lhT := buildLHNode(nd, proof.Term{})
					return tLamPrems([]proof.Term{
						tApps(chanOKDef, v("s"), rCur, v("cl"), v("buf")),
						tArr(tEq(boolTy(), dcCur, mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))),
						mkStep(p, nat0, mkRunCfg(stT, mkLocFree(lhT, v("vc"), fsT), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
					}, func(hp []proof.Term) proof.Term {
						return mkBody(v("s"), v("cl"), v("buf"), v("cvc"), v("vc"), proof.Term{}, v("c2"), hp[0], hp[1], hp[2])
					})
				}))
		}
	}
	// Combined P.main_step : ∀ km r dc s cl buf cvc tid sx lx c2, ChanOK -> (dc=true->cl=true) -> MainAt km r dc (th tid sx lx) -> Step P tid (sx,lx,g) c2 -> mainNextGoal
	mainStepWrapFix := e.def("P.msw_fix",
		tPis([]tBnd{{"km", natTy()}, {"kCur", natTy()}, {"s", natTy()}, {"r", natTy()}, {"rCur", natTy()}, {"dc", boolTy()}, {"dcCur", boolTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"c2", cfgTy()},
			{"stT", stmtTy()}, {"lhT", heapTy()}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			th := mkTh(v("tid"), v("sx"), v("lx"))
			nodeStepTy := tPi("vc", vcTy(), func(vc proof.Term) proof.Term {
				return tArrs(
					tApps(chanOKDef, v("s"), v("rCur"), v("cl"), v("buf")),
					tArr(tEq(boolTy(), v("dcCur"), mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))),
					mkStep(p, nat0, mkRunCfg(v("stT"), mkLocFree(v("lhT"), vc, v("fsT")), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
					mainNextGoal(v("kCur"), v("s"), v("rCur"), v("dcCur"), v("cl"), v("buf"), v("cvc"), v("c2")))
			})
			return tArrs(
				tApps(chanOKDef, v("s"), v("r"), v("cl"), v("buf")),
				tArr(tEq(boolTy(), v("dc"), mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))),
				tAnd(tEq(natTy(), v("km"), v("kCur")), tAnd(tEq(natTy(), v("r"), v("rCur")), tAnd(tEq(boolTy(), v("dc"), v("dcCur")), tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))) }))))),
				mkStep(p, v("tid"), mkRunCfg(v("sx"), v("lx"), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
				nodeStepTy,
				mainNextGoal(v("km"), v("s"), v("r"), v("dc"), v("cl"), v("buf"), v("cvc"), v("c2")))
		}),
		tLams([]tBnd{{"km", natTy()}, {"kCur", natTy()}, {"s", natTy()}, {"r", natTy()}, {"rCur", natTy()}, {"dc", boolTy()}, {"dcCur", boolTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"c2", cfgTy()},
			{"stT", stmtTy()}, {"lhT", heapTy()}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			th := mkTh(v("tid"), v("sx"), v("lx"))
			goal := mainNextGoal(v("km"), v("s"), v("r"), v("dc"), v("cl"), v("buf"), v("cvc"), v("c2"))
			nodeStepTy := tPi("vc", vcTy(), func(vc proof.Term) proof.Term {
				return tArrs(
					tApps(chanOKDef, v("s"), v("rCur"), v("cl"), v("buf")),
					tArr(tEq(boolTy(), v("dcCur"), mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))),
					mkStep(p, nat0, mkRunCfg(v("stT"), mkLocFree(v("lhT"), vc, v("fsT")), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
					mainNextGoal(v("kCur"), v("s"), v("rCur"), v("dcCur"), v("cl"), v("buf"), v("cvc"), v("c2")))
			})
			return tLamPrems([]proof.Term{
				tApps(chanOKDef, v("s"), v("r"), v("cl"), v("buf")),
				tArr(tEq(boolTy(), v("dc"), mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))),
				tAnd(tEq(natTy(), v("km"), v("kCur")), tAnd(tEq(natTy(), v("r"), v("rCur")), tAnd(tEq(boolTy(), v("dc"), v("dcCur")), tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))) }))))),
				mkStep(p, v("tid"), mkRunCfg(v("sx"), v("lx"), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
				nodeStepTy,
			}, func(hp []proof.Term) proof.Term {
				ps2 := andElim([]proof.Term{tEq(natTy(), v("km"), v("kCur")), tEq(natTy(), v("r"), v("rCur")), tEq(boolTy(), v("dc"), v("dcCur")), tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))) }))}, hp[2])
				hch := tEqSubst(natTy(), v("r"), v("rCur"), func(z proof.Term) proof.Term { return tApps(chanOKDef, v("s"), z, v("cl"), v("buf")) }, hp[0], ps2[1])
				hdc := tEqSubst(boolTy(), v("dc"), v("dcCur"), func(z proof.Term) proof.Term { return tArr(tEq(boolTy(), z, mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))) }, hp[1], ps2[2])
				return tExRec(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))) }), goal,
					tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tLam("he", tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))), func(he proof.Term) proof.Term {
							te := andElim([]proof.Term{tEq(natTy(), v("tid"), nat0), tEq(stmtTy(), v("sx"), v("stT")), tEq(locTy(), v("lx"), mkLocFree(v("lhT"), vc, v("fsT")))}, tApps(tC("T.thread_inj"), v("tid"), nat0, v("sx"), v("stT"), v("lx"), mkLocFree(v("lhT"), vc, v("fsT")), he))
							hst := tEqSubst(locTy(), v("lx"), mkLocFree(v("lhT"), vc, v("fsT")), func(z proof.Term) proof.Term { return mkStep(p, nat0, mkRunCfg(v("stT"), z, mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")) },
								tEqSubst(stmtTy(), v("sx"), v("stT"), func(z proof.Term) proof.Term { return mkStep(p, nat0, mkRunCfg(z, v("lx"), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")) },
									tEqSubst(natTy(), v("tid"), nat0, func(z proof.Term) proof.Term { return mkStep(p, z, mkRunCfg(v("sx"), v("lx"), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")) }, hp[3], te[0]), te[1]), te[2])
							res := tApps(hp[4], vc, hch, hdc, hst)
							return tEqSubst(boolTy(), v("dcCur"), v("dc"), func(z proof.Term) proof.Term { return mainNextGoal(v("km"), v("s"), v("r"), z, v("cl"), v("buf"), v("cvc"), v("c2")) },
								tEqSubst(natTy(), v("rCur"), v("r"), func(z proof.Term) proof.Term { return mainNextGoal(v("km"), v("s"), z, v("dcCur"), v("cl"), v("buf"), v("cvc"), v("c2")) },
									tEqSubst(natTy(), v("kCur"), v("km"), func(z proof.Term) proof.Term { return mainNextGoal(z, v("s"), v("rCur"), v("dcCur"), v("cl"), v("buf"), v("cvc"), v("c2")) }, res, tEqSymm(natTy(), v("km"), v("kCur"), ps2[0])), tEqSymm(natTy(), v("r"), v("rCur"), ps2[1])), tEqSymm(boolTy(), v("dc"), v("dcCur"), ps2[2]))
						})
					}), ps2[3])
			})
		}))
	mainStepWrapFree := e.def("P.msw_free",
		tPis([]tBnd{{"km", natTy()}, {"kCur", natTy()}, {"s", natTy()}, {"r", natTy()}, {"rCur", natTy()}, {"dc", boolTy()}, {"dcCur", boolTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"c2", cfgTy()},
			{"stT", stmtTy()}, {"lhf", tArr(valTy(), heapTy())}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			th := mkTh(v("tid"), v("sx"), v("lx"))
			nodeStepTy := tPis([]tBnd{{"vc", vcTy()}, {"v10", valTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArrs(
					tApps(chanOKDef, v("s"), v("rCur"), v("cl"), v("buf")),
					tArr(tEq(boolTy(), v("dcCur"), mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))),
					mkStep(p, nat0, mkRunCfg(v("stT"), mkLocFree(tApp(v("lhf"), w("v10")), w("vc"), v("fsT")), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
					mainNextGoal(v("kCur"), v("s"), v("rCur"), v("dcCur"), v("cl"), v("buf"), v("cvc"), v("c2")))
			})
			return tArrs(
				tApps(chanOKDef, v("s"), v("r"), v("cl"), v("buf")),
				tArr(tEq(boolTy(), v("dc"), mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))),
				tAnd(tEq(natTy(), v("km"), v("kCur")), tAnd(tEq(natTy(), v("r"), v("rCur")), tAnd(tEq(boolTy(), v("dc"), v("dcCur")), tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })) }))))),
				mkStep(p, v("tid"), mkRunCfg(v("sx"), v("lx"), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
				nodeStepTy,
				mainNextGoal(v("km"), v("s"), v("r"), v("dc"), v("cl"), v("buf"), v("cvc"), v("c2")))
		}),
		tLams([]tBnd{{"km", natTy()}, {"kCur", natTy()}, {"s", natTy()}, {"r", natTy()}, {"rCur", natTy()}, {"dc", boolTy()}, {"dcCur", boolTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"c2", cfgTy()},
			{"stT", stmtTy()}, {"lhf", tArr(valTy(), heapTy())}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			th := mkTh(v("tid"), v("sx"), v("lx"))
			goal := mainNextGoal(v("km"), v("s"), v("r"), v("dc"), v("cl"), v("buf"), v("cvc"), v("c2"))
			nodeStepTy := tPis([]tBnd{{"vc", vcTy()}, {"v10", valTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArrs(
					tApps(chanOKDef, v("s"), v("rCur"), v("cl"), v("buf")),
					tArr(tEq(boolTy(), v("dcCur"), mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))),
					mkStep(p, nat0, mkRunCfg(v("stT"), mkLocFree(tApp(v("lhf"), w("v10")), w("vc"), v("fsT")), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
					mainNextGoal(v("kCur"), v("s"), v("rCur"), v("dcCur"), v("cl"), v("buf"), v("cvc"), v("c2")))
			})
			return tLamPrems([]proof.Term{
				tApps(chanOKDef, v("s"), v("r"), v("cl"), v("buf")),
				tArr(tEq(boolTy(), v("dc"), mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))),
				tAnd(tEq(natTy(), v("km"), v("kCur")), tAnd(tEq(natTy(), v("r"), v("rCur")), tAnd(tEq(boolTy(), v("dc"), v("dcCur")), tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })) }))))),
				mkStep(p, v("tid"), mkRunCfg(v("sx"), v("lx"), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
				nodeStepTy,
			}, func(hp []proof.Term) proof.Term {
				ps2 := andElim([]proof.Term{tEq(natTy(), v("km"), v("kCur")), tEq(natTy(), v("r"), v("rCur")), tEq(boolTy(), v("dc"), v("dcCur")), tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })) }))}, hp[2])
				hch := tEqSubst(natTy(), v("r"), v("rCur"), func(z proof.Term) proof.Term { return tApps(chanOKDef, v("s"), z, v("cl"), v("buf")) }, hp[0], ps2[1])
				hdc := tEqSubst(boolTy(), v("dc"), v("dcCur"), func(z proof.Term) proof.Term { return tArr(tEq(boolTy(), z, mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))) }, hp[1], ps2[2])
				return tExRec(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })) }), goal,
					tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tLam("hv", tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })), func(hv proof.Term) proof.Term {
							return tExRec(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) }), goal,
								tLam("v10", valTy(), func(v10 proof.Term) proof.Term {
									return tLam("he", tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))), func(he proof.Term) proof.Term {
										lhT := tApp(v("lhf"), v10)
										te := andElim([]proof.Term{tEq(natTy(), v("tid"), nat0), tEq(stmtTy(), v("sx"), v("stT")), tEq(locTy(), v("lx"), mkLocFree(lhT, vc, v("fsT")))}, tApps(tC("T.thread_inj"), v("tid"), nat0, v("sx"), v("stT"), v("lx"), mkLocFree(lhT, vc, v("fsT")), he))
										hst := tEqSubst(locTy(), v("lx"), mkLocFree(lhT, vc, v("fsT")), func(z proof.Term) proof.Term { return mkStep(p, nat0, mkRunCfg(v("stT"), z, mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")) },
											tEqSubst(stmtTy(), v("sx"), v("stT"), func(z proof.Term) proof.Term { return mkStep(p, nat0, mkRunCfg(z, v("lx"), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")) },
												tEqSubst(natTy(), v("tid"), nat0, func(z proof.Term) proof.Term { return mkStep(p, z, mkRunCfg(v("sx"), v("lx"), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")) }, hp[3], te[0]), te[1]), te[2])
										res := tApps(hp[4], vc, v10, hch, hdc, hst)
										return tEqSubst(boolTy(), v("dcCur"), v("dc"), func(z proof.Term) proof.Term { return mainNextGoal(v("km"), v("s"), v("r"), z, v("cl"), v("buf"), v("cvc"), v("c2")) },
											tEqSubst(natTy(), v("rCur"), v("r"), func(z proof.Term) proof.Term { return mainNextGoal(v("km"), v("s"), z, v("dcCur"), v("cl"), v("buf"), v("cvc"), v("c2")) },
												tEqSubst(natTy(), v("kCur"), v("km"), func(z proof.Term) proof.Term { return mainNextGoal(z, v("s"), v("rCur"), v("dcCur"), v("cl"), v("buf"), v("cvc"), v("c2")) }, res, tEqSymm(natTy(), v("km"), v("kCur"), ps2[0])), tEqSymm(natTy(), v("r"), v("rCur"), ps2[1])), tEqSymm(boolTy(), v("dc"), v("dcCur"), ps2[2]))
									})
								}), hv)
						})
					}), ps2[3])
			})
		}))
	mainStepAll := e.def("P.main_step",
		tPis([]tBnd{{"km", natTy()}, {"r", natTy()}, {"dc", boolTy()}, {"s", natTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(chanOKDef, v("s"), v("r"), v("cl"), v("buf")),
				tArr(tArr(tEq(boolTy(), v("dc"), mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))),
					tArr(tApps(mainAt, v("km"), v("r"), v("dc"), mkTh(v("tid"), v("sx"), v("lx"))),
						tArr(mkStep(p, v("tid"), mkRunCfg(v("sx"), v("lx"), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
							mainNextGoal(v("km"), v("s"), v("r"), v("dc"), v("cl"), v("buf"), v("cvc"), v("c2"))))))
		}),
		tLams([]tBnd{{"km", natTy()}, {"r", natTy()}, {"dc", boolTy()}, {"s", natTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(chanOKDef, v("s"), v("r"), v("cl"), v("buf")),
				tArr(tEq(boolTy(), v("dc"), mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))),
				tApps(mainAt, v("km"), v("r"), v("dc"), mkTh(v("tid"), v("sx"), v("lx"))),
				mkStep(p, v("tid"), mkRunCfg(v("sx"), v("lx"), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
			}, func(hp []proof.Term) proof.Term {
				goal := mainNextGoal(v("km"), v("s"), v("r"), v("dc"), v("cl"), v("buf"), v("cvc"), v("c2"))
				th := mkTh(v("tid"), v("sx"), v("lx"))
				return elimOrNamed(mainOrTree, hp[2], goal, func(i int, hi proof.Term) proof.Term {
					nd := mainNodes[i]
					kCur := rewriteBVs(mkNat(nd.rank))
					rCur := rewriteBVs(mkNat(nd.recvd))
					dcCur := mkBool(nd.doneCl)
					stT, fsT := internStmt(nd.stmt), internFS(nd.fs)
					_ = goal
					if nd.free10 {
						lhfC, _ := tUnfold(buildLHFree10(nd.lh, nat0)) // extract P.lhf_k const
						stepLam := tLams([]tBnd{{"vc", vcTy()}, {"v10", valTy()}}, func(w func(string) proof.Term) proof.Term {
							return tLamPrems([]proof.Term{
								tApps(chanOKDef, v("s"), rCur, v("cl"), v("buf")),
								tArr(tEq(boolTy(), dcCur, mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))),
								mkStep(p, nat0, mkRunCfg(stT, mkLocFree(tApp(lhfC, w("v10")), w("vc"), fsT), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
							}, func(hq []proof.Term) proof.Term {
								return tApps(mainStepDefs[i], v("s"), v("cl"), v("buf"), v("cvc"), w("vc"), w("v10"), v("c2"), hq[0], hq[1], hq[2])
							})
						})
						return tApps(mainStepWrapFree, v("km"), kCur, v("s"), v("r"), rCur, v("dc"), dcCur, v("cl"), v("buf"), v("cvc"), v("tid"), v("sx"), v("lx"), v("c2"), stT, lhfC, fsT, hp[0], hp[1], hi, hp[3], stepLam)
					}
					lhT := buildLHNode(nd, proof.Term{})
					stepLam := tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tLamPrems([]proof.Term{
							tApps(chanOKDef, v("s"), rCur, v("cl"), v("buf")),
							tArr(tEq(boolTy(), dcCur, mkBool(true)), tEq(boolTy(), v("cl"), mkBool(true))),
							mkStep(p, nat0, mkRunCfg(stT, mkLocFree(lhT, vc, fsT), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
						}, func(hq []proof.Term) proof.Term {
							return tApps(mainStepDefs[i], v("s"), v("cl"), v("buf"), v("cvc"), vc, v("c2"), hq[0], hq[1], hq[2])
						})
					})
					return tApps(mainStepWrapFix, v("km"), kCur, v("s"), v("r"), rCur, v("dc"), dcCur, v("cl"), v("buf"), v("cvc"), v("tid"), v("sx"), v("lx"), v("c2"), stT, lhT, fsT, hp[0], hp[1], hi, hp[3], stepLam)
				}, v("km"), v("r"), v("dc"), th)
			})
		}))

	// 2. P.prodStep_i (23 tiny lemmas)
	prodStepDefs := make([]proof.Term, len(prodNodes))
	for i, n := range prodNodes {
		idx, nd := i, n
		stT := internStmt(nd.stmt)
		lhT := intern("lh", heapTy(), buildLHWithFree10(nd.lh, false, proof.Term{}))
		kCur := rewriteBVs(mkNat(nd.rank))
		sCur := rewriteBVs(mkNat(nd.sent))
		clCur := mkBool(nd.closed)
		prodStepDefs[idx] = e.def(fmt.Sprintf("P.pStep_%d", idx),
			tPis([]tBnd{{"tid", natTy()}, {"r", natTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"vc", vcTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				return tArr(tApps(chanOKDef, sCur, v("r"), clCur, v("buf")),
					tArr(mkStep(p, v("tid"), mkRunCfg(stT, mkLocFree(lhT, v("vc"), emptyFS), mkGCh(mkCS1(clCur, v("buf"), v("cvc")), nat1)), v("c2")),
						prodNextGoal(v("tid"), kCur, sCur, v("r"), clCur, v("buf"), v("cvc"), v("c2"))))
			}),
			tLams([]tBnd{{"tid", natTy()}, {"r", natTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"vc", vcTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
				return tLamPrems([]proof.Term{
					tApps(chanOKDef, sCur, v("r"), clCur, v("buf")),
					mkStep(p, v("tid"), mkRunCfg(stT, mkLocFree(lhT, v("vc"), emptyFS), mkGCh(mkCS1(clCur, v("buf"), v("cvc")), nat1)), v("c2")),
				}, func(hp []proof.Term) proof.Term {
					goal := prodNextGoal(v("tid"), kCur, sCur, v("r"), clCur, v("buf"), v("cvc"), v("c2"))
					return invASTFast(nd, nd.stmt, lhT, v("vc"), emptyFS, mkCS1(clCur, v("buf"), v("cvc")), nat1, clCur, v("buf"), v("cvc"), v("tid"), v("c2"), hp[1], goal,
						func(kind string, nextS, nextLH, nextVC, nextFS, _, _, eqC proof.Term, extra ...proof.Term) proof.Term {
							toIdx := -1
							for _, ed := range nd.edges {
								if ed.kind == kind {
									toIdx = ed.to
									break
								}
							}
							if toIdx < 0 {
								panic(fmt.Sprintf("prod node %d missing edge %s", idx, kind))
							}
							nn := prodNodes[toIdx]
							k2 := rewriteBVs(mkNat(nn.rank))
							s2 := rewriteBVs(mkNat(nn.sent))
							cl2 := mkBool(nn.closed)
							buf2, cvc2 := v("buf"), v("cvc")
							hch2 := hp[0]
							hclm := tLam("hc", tEq(boolTy(), clCur, mkBool(true)), func(hc proof.Term) proof.Term { return hc })
							if kind == "send" {
								hLen, val, vc2, newBuf := extra[0], extra[1], extra[2], extra[3]
								buf2 = newBuf
								hBuf := tAndL(tApps(chanBufDef, sCur, v("r"), v("buf")), tAnd(natLe(sCur, nat3), tArr(tEq(boolTy(), clCur, mkBool(true)), tEq(natTy(), sCur, nat3))), hp[0])
								hB2 := tApps(chanPush, sCur, v("r"), v("buf"), mkPair(valTy(), vcTy(), val, vc2), hBuf, hLen)
								hch2 = tAndI(tApps(chanBufDef, s2, v("r"), newBuf), tAnd(natLe(s2, nat3), tArr(tEq(boolTy(), cl2, mkBool(true)), tEq(natTy(), s2, nat3))), hB2,
									tAndI(natLe(s2, nat3), tArr(tEq(boolTy(), cl2, mkBool(true)), tEq(natTy(), s2, nat3)), natLeConcrete(nn.sent, 3),
										tLam("hf", tEq(boolTy(), mkBool(false), mkBool(true)), func(hf proof.Term) proof.Term { return tFalseRec(tEq(natTy(), s2, nat3), boolFT(hf)) })))
							} else if kind == "close" {
								cvc2 = extra[0]
								hBuf := tAndL(tApps(chanBufDef, sCur, v("r"), v("buf")), tAnd(natLe(sCur, nat3), tArr(tEq(boolTy(), clCur, mkBool(true)), tEq(natTy(), sCur, nat3))), hp[0])
								hch2 = tAndI(tApps(chanBufDef, nat3, v("r"), v("buf")), tAnd(natLe(nat3, nat3), tArr(tEq(boolTy(), mkBool(true), mkBool(true)), tEq(natTy(), nat3, nat3))), hBuf,
									tAndI(natLe(nat3, nat3), tArr(tEq(boolTy(), mkBool(true), mkBool(true)), tEq(natTy(), nat3, nat3)), natLeRefl(nat3), tLam("_", tEq(boolTy(), mkBool(true), mkBool(true)), func(proof.Term) proof.Term { return tRefl(natTy(), nat3) })))
								hclm = tLam("_", tEq(boolTy(), mkBool(false), mkBool(true)), func(proof.Term) proof.Term { return tRefl(boolTy(), mkBool(true)) })
							}
							nnLHT := intern("lh", heapTy(), buildLHWithFree10(nn.lh, false, proof.Term{}))
							tp2 := mkTh(v("tid"), internStmt(nn.stmt), mkLocFree(nnLHT, nextVC, emptyFS))
							eqNext := tEqTrans(cfgTy(), v("c2"), mkRunCfg(nextS, mkLocFree(nextLH, nextVC, nextFS), mkGCh(mkCS1(cl2, buf2, cvc2), nat1)),
								mkRunCfg(internStmt(nn.stmt), mkLocFree(nnLHT, nextVC, emptyFS), mkGCh(mkCS1(cl2, buf2, cvc2), nat1)),
								eqC, tRefl(cfgTy(), mkRunCfg(internStmt(nn.stmt), mkLocFree(nnLHT, nextVC, emptyFS), mkGCh(mkCS1(cl2, buf2, cvc2), nat1))))
							hP0 := exIntro([]proof.Term{natTy(), vcTy()}, []string{"tx", "vx"}, func(w []proof.Term) proof.Term {
								return tEq(thTy(), tp2, mkTh(w[0], internStmt(nn.stmt), mkLocFree(nnLHT, w[1], emptyFS)))
							}, []proof.Term{v("tid"), nextVC}, tRefl(thTy(), tp2))
							hPA := introOrNamed(prodOrTree, toIdx,
								andIntro([]proof.Term{tEq(natTy(), k2, k2), tEq(natTy(), s2, s2), tEq(boolTy(), cl2, cl2), tApp(prodPreds[toIdx], tp2)},
									[]proof.Term{tRefl(natTy(), k2), tRefl(natTy(), s2), tRefl(boolTy(), cl2), hP0}), k2, s2, cl2, tp2)
							return introProdNext(v("tid"), kCur, sCur, v("r"), clCur, v("buf"), v("cvc"), v("c2"), k2, s2, cl2, buf2, cvc2, internStmt(nn.stmt), mkLocFree(nnLHT, nextVC, emptyFS),
								natLtConcrete(nn.rank, nd.rank), hch2, hclm, hPA, eqNext)
						})
				})
			}))
	}
	prodStepWrap := e.def("P.psw",
		tPis([]tBnd{{"kp", natTy()}, {"kCur", natTy()}, {"s", natTy()}, {"sCur", natTy()}, {"r", natTy()}, {"cl", boolTy()}, {"clCur", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"c2", cfgTy()},
			{"stT", stmtTy()}, {"lhT", heapTy()}}, func(v func(string) proof.Term) proof.Term {
			th := mkTh(v("tid"), v("sx"), v("lx"))
			nodeStepTy := tPis([]tBnd{{"tx", natTy()}, {"vx", vcTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArrs(
					tApps(chanOKDef, v("sCur"), v("r"), v("clCur"), v("buf")),
					mkStep(p, w("tx"), mkRunCfg(v("stT"), mkLocFree(v("lhT"), w("vx"), emptyFS), mkGCh(mkCS1(v("clCur"), v("buf"), v("cvc")), nat1)), v("c2")),
					prodNextGoal(w("tx"), v("kCur"), v("sCur"), v("r"), v("clCur"), v("buf"), v("cvc"), v("c2")))
			})
			return tArrs(
				tApps(chanOKDef, v("s"), v("r"), v("cl"), v("buf")),
				tAnd(tEq(natTy(), v("kp"), v("kCur")), tAnd(tEq(natTy(), v("s"), v("sCur")), tAnd(tEq(boolTy(), v("cl"), v("clCur")), tEx(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), th, mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) })) }))))),
				mkStep(p, v("tid"), mkRunCfg(v("sx"), v("lx"), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
				nodeStepTy,
				prodNextGoal(v("tid"), v("kp"), v("s"), v("r"), v("cl"), v("buf"), v("cvc"), v("c2")))
		}),
		tLams([]tBnd{{"kp", natTy()}, {"kCur", natTy()}, {"s", natTy()}, {"sCur", natTy()}, {"r", natTy()}, {"cl", boolTy()}, {"clCur", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"c2", cfgTy()},
			{"stT", stmtTy()}, {"lhT", heapTy()}}, func(v func(string) proof.Term) proof.Term {
			th := mkTh(v("tid"), v("sx"), v("lx"))
			goal := prodNextGoal(v("tid"), v("kp"), v("s"), v("r"), v("cl"), v("buf"), v("cvc"), v("c2"))
			nodeStepTy := tPis([]tBnd{{"tx", natTy()}, {"vx", vcTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArrs(
					tApps(chanOKDef, v("sCur"), v("r"), v("clCur"), v("buf")),
					mkStep(p, w("tx"), mkRunCfg(v("stT"), mkLocFree(v("lhT"), w("vx"), emptyFS), mkGCh(mkCS1(v("clCur"), v("buf"), v("cvc")), nat1)), v("c2")),
					prodNextGoal(w("tx"), v("kCur"), v("sCur"), v("r"), v("clCur"), v("buf"), v("cvc"), v("c2")))
			})
			return tLamPrems([]proof.Term{
				tApps(chanOKDef, v("s"), v("r"), v("cl"), v("buf")),
				tAnd(tEq(natTy(), v("kp"), v("kCur")), tAnd(tEq(natTy(), v("s"), v("sCur")), tAnd(tEq(boolTy(), v("cl"), v("clCur")), tEx(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), th, mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) })) }))))),
				mkStep(p, v("tid"), mkRunCfg(v("sx"), v("lx"), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
				nodeStepTy,
			}, func(hp []proof.Term) proof.Term {
				ps2 := andElim([]proof.Term{tEq(natTy(), v("kp"), v("kCur")), tEq(natTy(), v("s"), v("sCur")), tEq(boolTy(), v("cl"), v("clCur")), tEx(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), th, mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) })) }))}, hp[1])
				return tExRec(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), th, mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) })) }), goal,
					tLam("tx", natTy(), func(tx proof.Term) proof.Term {
						return tLam("ht", tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), th, mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) })), func(ht proof.Term) proof.Term {
							return tExRec(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), th, mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) }), goal,
								tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
									return tLam("he", tEq(thTy(), th, mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))), func(he proof.Term) proof.Term {
										te := andElim([]proof.Term{tEq(natTy(), v("tid"), tx), tEq(stmtTy(), v("sx"), v("stT")), tEq(locTy(), v("lx"), mkLocFree(v("lhT"), vx, emptyFS))}, tApps(tC("T.thread_inj"), v("tid"), tx, v("sx"), v("stT"), v("lx"), mkLocFree(v("lhT"), vx, emptyFS), he))
										hch := tEqSubst(boolTy(), v("cl"), v("clCur"), func(z proof.Term) proof.Term { return tApps(chanOKDef, v("sCur"), v("r"), z, v("buf")) },
											tEqSubst(natTy(), v("s"), v("sCur"), func(z proof.Term) proof.Term { return tApps(chanOKDef, z, v("r"), v("cl"), v("buf")) }, hp[0], ps2[1]), ps2[2])
										hst := tEqSubst(boolTy(), v("cl"), v("clCur"), func(z proof.Term) proof.Term { return mkStep(p, tx, mkRunCfg(v("stT"), mkLocFree(v("lhT"), vx, emptyFS), mkGCh(mkCS1(z, v("buf"), v("cvc")), nat1)), v("c2")) },
											tEqSubst(locTy(), v("lx"), mkLocFree(v("lhT"), vx, emptyFS), func(z proof.Term) proof.Term { return mkStep(p, tx, mkRunCfg(v("stT"), z, mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")) },
												tEqSubst(stmtTy(), v("sx"), v("stT"), func(z proof.Term) proof.Term { return mkStep(p, tx, mkRunCfg(z, v("lx"), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")) },
													tEqSubst(natTy(), v("tid"), tx, func(z proof.Term) proof.Term { return mkStep(p, z, mkRunCfg(v("sx"), v("lx"), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")) }, hp[2], te[0]), te[1]), te[2]), ps2[2])
										res := tApps(hp[3], tx, vx, hch, hst)
										return tEqSubst(natTy(), tx, v("tid"), func(z proof.Term) proof.Term { return prodNextGoal(z, v("kp"), v("s"), v("r"), v("cl"), v("buf"), v("cvc"), v("c2")) },
											tEqSubst(boolTy(), v("clCur"), v("cl"), func(z proof.Term) proof.Term { return prodNextGoal(tx, v("kp"), v("s"), v("r"), z, v("buf"), v("cvc"), v("c2")) },
												tEqSubst(natTy(), v("sCur"), v("s"), func(z proof.Term) proof.Term { return prodNextGoal(tx, v("kp"), z, v("r"), v("clCur"), v("buf"), v("cvc"), v("c2")) },
													tEqSubst(natTy(), v("kp"), v("kp"), func(z proof.Term) proof.Term { return prodNextGoal(tx, z, v("sCur"), v("r"), v("clCur"), v("buf"), v("cvc"), v("c2")) },
														tEqSubst(natTy(), v("kCur"), v("kp"), func(z proof.Term) proof.Term { return prodNextGoal(tx, z, v("sCur"), v("r"), v("clCur"), v("buf"), v("cvc"), v("c2")) }, res, tEqSymm(natTy(), v("kp"), v("kCur"), ps2[0])), tRefl(natTy(), v("kp"))), tEqSymm(natTy(), v("s"), v("sCur"), ps2[1])), tEqSymm(boolTy(), v("cl"), v("clCur"), ps2[2])), tEqSymm(natTy(), v("tid"), tx, te[0]))
									})
								}), ht)
						})
					}), ps2[3])
			})
		}))
	prodStepAll := e.def("P.prod_step",
		tPis([]tBnd{{"kp", natTy()}, {"s", natTy()}, {"r", natTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(chanOKDef, v("s"), v("r"), v("cl"), v("buf")),
				tArr(tApps(prodAt, v("kp"), v("s"), v("cl"), mkTh(v("tid"), v("sx"), v("lx"))),
					tArr(mkStep(p, v("tid"), mkRunCfg(v("sx"), v("lx"), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
						prodNextGoal(v("tid"), v("kp"), v("s"), v("r"), v("cl"), v("buf"), v("cvc"), v("c2")))))
		}),
		tLams([]tBnd{{"kp", natTy()}, {"s", natTy()}, {"r", natTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(chanOKDef, v("s"), v("r"), v("cl"), v("buf")),
				tApps(prodAt, v("kp"), v("s"), v("cl"), mkTh(v("tid"), v("sx"), v("lx"))),
				mkStep(p, v("tid"), mkRunCfg(v("sx"), v("lx"), mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)), v("c2")),
			}, func(hp []proof.Term) proof.Term {
				goal := prodNextGoal(v("tid"), v("kp"), v("s"), v("r"), v("cl"), v("buf"), v("cvc"), v("c2"))
				th := mkTh(v("tid"), v("sx"), v("lx"))
				return elimOrNamed(prodOrTree, hp[1], goal, func(i int, hi proof.Term) proof.Term {
					nd := prodNodes[i]
					kCur := rewriteBVs(mkNat(nd.rank))
					sCur := rewriteBVs(mkNat(nd.sent))
					clCur := mkBool(nd.closed)
					_ = goal
					stT := internStmt(nd.stmt)
					lhT := intern("lh", heapTy(), buildLHWithFree10(nd.lh, false, proof.Term{}))
					stepLam := tLams([]tBnd{{"tx", natTy()}, {"vx", vcTy()}}, func(w func(string) proof.Term) proof.Term {
						return tLamPrems([]proof.Term{
							tApps(chanOKDef, sCur, v("r"), clCur, v("buf")),
							mkStep(p, w("tx"), mkRunCfg(stT, mkLocFree(lhT, w("vx"), emptyFS), mkGCh(mkCS1(clCur, v("buf"), v("cvc")), nat1)), v("c2")),
						}, func(hq []proof.Term) proof.Term {
							return tApps(prodStepDefs[i], w("tx"), v("r"), v("buf"), v("cvc"), w("vx"), v("c2"), hq[0], hq[1])
						})
					})
					return tApps(prodStepWrap, v("kp"), kCur, v("s"), sCur, v("r"), v("cl"), clCur, v("buf"), v("cvc"), v("tid"), v("sx"), v("lx"), v("c2"), stT, lhT, hp[0], hi, hp[2], stepLam)
				}, v("kp"), v("s"), v("cl"), th)
			})
		}))

	// 3. Helper lemmas: no_go_main, no_go_prod, main_skip_dc, prod_skip_cl, main_no_ret_pan, prod_no_ret_pan
	mainNGFix := e.def("P.mng_fix",
		tPis([]tBnd{{"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"f", natTy()}, {"a", listTy(exprTy())}, {"sp", stmtTy()}, {"stT", stmtTy()}, {"lhT", heapTy()}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEq(thTy(), mkTh(v("tid"), v("sx"), v("lx")), mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))) })),
				tApps(tC("CoreGo.GoMatch"), v("sx"), v("f"), v("a"), v("sp")),
				tEq(boolTy(), tApp(hasGoDef, v("stT")), mkBool(false)),
				tFalse())
		}),
		tLams([]tBnd{{"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"f", natTy()}, {"a", listTy(exprTy())}, {"sp", stmtTy()}, {"stT", stmtTy()}, {"lhT", heapTy()}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			th := mkTh(v("tid"), v("sx"), v("lx"))
			return tLamPrems([]proof.Term{
				tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))) })),
				tApps(tC("CoreGo.GoMatch"), v("sx"), v("f"), v("a"), v("sp")),
				tEq(boolTy(), tApp(hasGoDef, v("stT")), mkBool(false)),
			}, func(hp []proof.Term) proof.Term {
				return tExRec(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))) }), tFalse(),
					tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tLam("he", tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))), func(he proof.Term) proof.Term {
							te := andElim([]proof.Term{tEq(natTy(), v("tid"), nat0), tEq(stmtTy(), v("sx"), v("stT")), tEq(locTy(), v("lx"), mkLocFree(v("lhT"), vc, v("fsT")))}, tApps(tC("T.thread_inj"), v("tid"), nat0, v("sx"), v("stT"), v("lx"), mkLocFree(v("lhT"), vc, v("fsT")), he))
							return tApps(noGoOfBool, v("stT"), v("f"), v("a"), v("sp"), tEqSubst(stmtTy(), v("sx"), v("stT"), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), z, v("f"), v("a"), v("sp")) }, hp[1], te[1]), hp[2])
						})
					}), hp[0])
			})
		}))
	mainNGFree := e.def("P.mng_free",
		tPis([]tBnd{{"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"f", natTy()}, {"a", listTy(exprTy())}, {"sp", stmtTy()}, {"stT", stmtTy()}, {"lhf", tArr(valTy(), heapTy())}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), mkTh(v("tid"), v("sx"), v("lx")), mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })) })),
				tApps(tC("CoreGo.GoMatch"), v("sx"), v("f"), v("a"), v("sp")),
				tEq(boolTy(), tApp(hasGoDef, v("stT")), mkBool(false)),
				tFalse())
		}),
		tLams([]tBnd{{"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"f", natTy()}, {"a", listTy(exprTy())}, {"sp", stmtTy()}, {"stT", stmtTy()}, {"lhf", tArr(valTy(), heapTy())}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			th := mkTh(v("tid"), v("sx"), v("lx"))
			return tLamPrems([]proof.Term{
				tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })) })),
				tApps(tC("CoreGo.GoMatch"), v("sx"), v("f"), v("a"), v("sp")),
				tEq(boolTy(), tApp(hasGoDef, v("stT")), mkBool(false)),
			}, func(hp []proof.Term) proof.Term {
				return tExRec(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })) }), tFalse(),
					tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tLam("hv", tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })), func(hv proof.Term) proof.Term {
							return tExRec(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) }), tFalse(),
								tLam("v10", valTy(), func(v10 proof.Term) proof.Term {
									return tLam("he", tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))), func(he proof.Term) proof.Term {
										te := andElim([]proof.Term{tEq(natTy(), v("tid"), nat0), tEq(stmtTy(), v("sx"), v("stT")), tEq(locTy(), v("lx"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))}, tApps(tC("T.thread_inj"), v("tid"), nat0, v("sx"), v("stT"), v("lx"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")), he))
										return tApps(noGoOfBool, v("stT"), v("f"), v("a"), v("sp"), tEqSubst(stmtTy(), v("sx"), v("stT"), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), z, v("f"), v("a"), v("sp")) }, hp[1], te[1]), hp[2])
									})
								}), hv)
						})
					}), hp[0])
			})
		}))
	mainNoGo := e.def("P.main_no_go",
		tPis([]tBnd{{"km", natTy()}, {"r", natTy()}, {"dc", boolTy()}, {"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"f", natTy()}, {"a", listTy(exprTy())}, {"sp", stmtTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(mainAt, v("km"), v("r"), v("dc"), mkTh(v("tid"), v("sx"), v("lx"))),
				tArr(tApps(tC("CoreGo.GoMatch"), v("sx"), v("f"), v("a"), v("sp")), tFalse()))
		}),
		tLams([]tBnd{{"km", natTy()}, {"r", natTy()}, {"dc", boolTy()}, {"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"f", natTy()}, {"a", listTy(exprTy())}, {"sp", stmtTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(mainAt, v("km"), v("r"), v("dc"), mkTh(v("tid"), v("sx"), v("lx"))),
				tApps(tC("CoreGo.GoMatch"), v("sx"), v("f"), v("a"), v("sp")),
			}, func(hp []proof.Term) proof.Term {
				th := mkTh(v("tid"), v("sx"), v("lx"))
				return elimOrNamed(mainOrTree, hp[0], tFalse(), func(i int, hi proof.Term) proof.Term {
					nd := mainNodes[i]
					stT, fsT := internStmt(nd.stmt), internFS(nd.fs)
					ps := andElim([]proof.Term{tEq(natTy(), v("km"), rewriteBVs(mkNat(nd.rank))), tEq(natTy(), v("r"), rewriteBVs(mkNat(nd.recvd))), tEq(boolTy(), v("dc"), mkBool(nd.doneCl)), tApp(mainPreds[i], th)}, hi)
					if nd.free10 {
						lhfC, _ := tUnfold(buildLHFree10(nd.lh, nat0))
						return tApps(mainNGFree, v("tid"), v("sx"), v("lx"), v("f"), v("a"), v("sp"), stT, lhfC, fsT, ps[3], hp[1], tRefl(boolTy(), mkBool(false)))
					}
					lhT := buildLHNode(nd, proof.Term{})
					return tApps(mainNGFix, v("tid"), v("sx"), v("lx"), v("f"), v("a"), v("sp"), stT, lhT, fsT, ps[3], hp[1], tRefl(boolTy(), mkBool(false)))
				}, v("km"), v("r"), v("dc"), th)
			})
		}))
	pngWrap := e.def("P.png_w",
		tPis([]tBnd{{"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"f", natTy()}, {"a", listTy(exprTy())}, {"sp", stmtTy()}, {"stT", stmtTy()}, {"lhT", heapTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tEx(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), mkTh(v("tid"), v("sx"), v("lx")), mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) })) })),
				tApps(tC("CoreGo.GoMatch"), v("sx"), v("f"), v("a"), v("sp")),
				tEq(boolTy(), tApp(hasGoDef, v("stT")), mkBool(false)),
				tFalse())
		}),
		tLams([]tBnd{{"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"f", natTy()}, {"a", listTy(exprTy())}, {"sp", stmtTy()}, {"stT", stmtTy()}, {"lhT", heapTy()}}, func(v func(string) proof.Term) proof.Term {
			th := mkTh(v("tid"), v("sx"), v("lx"))
			return tLamPrems([]proof.Term{
				tEx(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), th, mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) })) })),
				tApps(tC("CoreGo.GoMatch"), v("sx"), v("f"), v("a"), v("sp")),
				tEq(boolTy(), tApp(hasGoDef, v("stT")), mkBool(false)),
			}, func(hp []proof.Term) proof.Term {
				return tExRec(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), th, mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) })) }), tFalse(),
					tLam("tx", natTy(), func(tx proof.Term) proof.Term {
						return tLam("ht", tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), th, mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) })), func(ht proof.Term) proof.Term {
							return tExRec(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), th, mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) }), tFalse(),
								tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
									return tLam("he", tEq(thTy(), th, mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))), func(he proof.Term) proof.Term {
										te := andElim([]proof.Term{tEq(natTy(), v("tid"), tx), tEq(stmtTy(), v("sx"), v("stT")), tEq(locTy(), v("lx"), mkLocFree(v("lhT"), vx, emptyFS))}, tApps(tC("T.thread_inj"), v("tid"), tx, v("sx"), v("stT"), v("lx"), mkLocFree(v("lhT"), vx, emptyFS), he))
										return tApps(noGoOfBool, v("stT"), v("f"), v("a"), v("sp"), tEqSubst(stmtTy(), v("sx"), v("stT"), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), z, v("f"), v("a"), v("sp")) }, hp[1], te[1]), hp[2])
									})
								}), ht)
						})
					}), hp[0])
			})
		}))
	prodNoGo := e.def("P.prod_no_go",
		tPis([]tBnd{{"kp", natTy()}, {"s", natTy()}, {"cl", boolTy()}, {"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"f", natTy()}, {"a", listTy(exprTy())}, {"sp", stmtTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(prodAt, v("kp"), v("s"), v("cl"), mkTh(v("tid"), v("sx"), v("lx"))),
				tArr(tApps(tC("CoreGo.GoMatch"), v("sx"), v("f"), v("a"), v("sp")), tFalse()))
		}),
		tLams([]tBnd{{"kp", natTy()}, {"s", natTy()}, {"cl", boolTy()}, {"tid", natTy()}, {"sx", stmtTy()}, {"lx", locTy()}, {"f", natTy()}, {"a", listTy(exprTy())}, {"sp", stmtTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(prodAt, v("kp"), v("s"), v("cl"), mkTh(v("tid"), v("sx"), v("lx"))),
				tApps(tC("CoreGo.GoMatch"), v("sx"), v("f"), v("a"), v("sp")),
			}, func(hp []proof.Term) proof.Term {
				th := mkTh(v("tid"), v("sx"), v("lx"))
				return elimOrNamed(prodOrTree, hp[0], tFalse(), func(i int, hi proof.Term) proof.Term {
					nd := prodNodes[i]
					stT := internStmt(nd.stmt)
					lhT := intern("lh", heapTy(), buildLHWithFree10(nd.lh, false, proof.Term{}))
					ps := andElim([]proof.Term{tEq(natTy(), v("kp"), rewriteBVs(mkNat(nd.rank))), tEq(natTy(), v("s"), rewriteBVs(mkNat(nd.sent))), tEq(boolTy(), v("cl"), mkBool(nd.closed)), tApp(prodPreds[i], th)}, hi)
					return tApps(pngWrap, v("tid"), v("sx"), v("lx"), v("f"), v("a"), v("sp"), stT, lhT, ps[3], hp[1], tRefl(boolTy(), mkBool(false)))
				}, v("kp"), v("s"), v("cl"), th)
			})
		}))
	msdcFix := e.def("P.msdc_fix",
		tPis([]tBnd{{"tid", natTy()}, {"lx", locTy()}, {"goal", tProp}, {"stT", stmtTy()}, {"lhT", heapTy()}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEq(thTy(), mkTh(v("tid"), tC("CoreGo.Stmt.skip"), v("lx")), mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))) })),
				tNot(tEq(stmtTy(), tC("CoreGo.Stmt.skip"), v("stT"))),
				v("goal"))
		}),
		tLams([]tBnd{{"tid", natTy()}, {"lx", locTy()}, {"goal", tProp}, {"stT", stmtTy()}, {"lhT", heapTy()}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			th := mkTh(v("tid"), tC("CoreGo.Stmt.skip"), v("lx"))
			return tLamPrems([]proof.Term{
				tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))) })),
				tNot(tEq(stmtTy(), tC("CoreGo.Stmt.skip"), v("stT"))),
			}, func(hp []proof.Term) proof.Term {
				return tExRec(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))) }), v("goal"),
					tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tLam("he", tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))), func(he proof.Term) proof.Term {
							te := andElim([]proof.Term{tEq(natTy(), v("tid"), nat0), tEq(stmtTy(), tC("CoreGo.Stmt.skip"), v("stT")), tEq(locTy(), v("lx"), mkLocFree(v("lhT"), vc, v("fsT")))}, tApps(tC("T.thread_inj"), v("tid"), nat0, tC("CoreGo.Stmt.skip"), v("stT"), v("lx"), mkLocFree(v("lhT"), vc, v("fsT")), he))
							return tFalseRec(v("goal"), tApp(hp[1], te[1]))
						})
					}), hp[0])
			})
		}))
	msdcFree := e.def("P.msdc_free",
		tPis([]tBnd{{"tid", natTy()}, {"lx", locTy()}, {"goal", tProp}, {"stT", stmtTy()}, {"lhf", tArr(valTy(), heapTy())}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), mkTh(v("tid"), tC("CoreGo.Stmt.skip"), v("lx")), mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })) })),
				tNot(tEq(stmtTy(), tC("CoreGo.Stmt.skip"), v("stT"))),
				v("goal"))
		}),
		tLams([]tBnd{{"tid", natTy()}, {"lx", locTy()}, {"goal", tProp}, {"stT", stmtTy()}, {"lhf", tArr(valTy(), heapTy())}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			th := mkTh(v("tid"), tC("CoreGo.Stmt.skip"), v("lx"))
			return tLamPrems([]proof.Term{
				tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })) })),
				tNot(tEq(stmtTy(), tC("CoreGo.Stmt.skip"), v("stT"))),
			}, func(hp []proof.Term) proof.Term {
				return tExRec(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })) }), v("goal"),
					tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tLam("hv", tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })), func(hv proof.Term) proof.Term {
							return tExRec(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) }), v("goal"),
								tLam("v10", valTy(), func(v10 proof.Term) proof.Term {
									return tLam("he", tEq(thTy(), th, mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))), func(he proof.Term) proof.Term {
										te := andElim([]proof.Term{tEq(natTy(), v("tid"), nat0), tEq(stmtTy(), tC("CoreGo.Stmt.skip"), v("stT")), tEq(locTy(), v("lx"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))}, tApps(tC("T.thread_inj"), v("tid"), nat0, tC("CoreGo.Stmt.skip"), v("stT"), v("lx"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")), he))
										return tFalseRec(v("goal"), tApp(hp[1], te[1]))
									})
								}), hv)
						})
					}), hp[0])
			})
		}))
	mainSkipDC := e.def("P.main_skip_dc",
		tPis([]tBnd{{"km", natTy()}, {"r", natTy()}, {"dc", boolTy()}, {"tid", natTy()}, {"lx", locTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(mainAt, v("km"), v("r"), v("dc"), mkTh(v("tid"), tC("CoreGo.Stmt.skip"), v("lx"))), tEq(boolTy(), v("dc"), mkBool(true)))
		}),
		tLams([]tBnd{{"km", natTy()}, {"r", natTy()}, {"dc", boolTy()}, {"tid", natTy()}, {"lx", locTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hm", tApps(mainAt, v("km"), v("r"), v("dc"), mkTh(v("tid"), tC("CoreGo.Stmt.skip"), v("lx"))), func(hm proof.Term) proof.Term {
				th := mkTh(v("tid"), tC("CoreGo.Stmt.skip"), v("lx"))
				goal := tEq(boolTy(), v("dc"), mkBool(true))
				return elimOrNamed(mainOrTree, hm, goal, func(i int, hi proof.Term) proof.Term {
					nd := mainNodes[i]
					ps := andElim([]proof.Term{tEq(natTy(), v("km"), rewriteBVs(mkNat(nd.rank))), tEq(natTy(), v("r"), rewriteBVs(mkNat(nd.recvd))), tEq(boolTy(), v("dc"), mkBool(nd.doneCl)), tApp(mainPreds[i], th)}, hi)
					if hd, _ := tUnfold(nd.stmt); func() string { nm, _ := tConstName(hd); return nm }() == "CoreGo.Stmt.skip" {
						return ps[2]
					}
					stT, fsT := internStmt(nd.stmt), internFS(nd.fs)
					notEqLam := tLam("h", tEq(stmtTy(), tC("CoreGo.Stmt.skip"), stT), func(h proof.Term) proof.Term {
						return mkNotEq(nd.stmt)(0, tC("CoreGo.Stmt.skip"), h)
					})
					if nd.free10 {
						lhfC, _ := tUnfold(buildLHFree10(nd.lh, nat0))
						return tApps(msdcFree, v("tid"), v("lx"), goal, stT, lhfC, fsT, ps[3], notEqLam)
					}
					lhT := buildLHNode(nd, proof.Term{})
					return tApps(msdcFix, v("tid"), v("lx"), goal, stT, lhT, fsT, ps[3], notEqLam)
				}, v("km"), v("r"), v("dc"), th)
			})
		}))
	psclWrap := e.def("P.pscl_w",
		tPis([]tBnd{{"tid", natTy()}, {"lx", locTy()}, {"goal", tProp}, {"stT", stmtTy()}, {"lhT", heapTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tEx(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), mkTh(v("tid"), tC("CoreGo.Stmt.skip"), v("lx")), mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) })) })),
				tNot(tEq(stmtTy(), tC("CoreGo.Stmt.skip"), v("stT"))),
				v("goal"))
		}),
		tLams([]tBnd{{"tid", natTy()}, {"lx", locTy()}, {"goal", tProp}, {"stT", stmtTy()}, {"lhT", heapTy()}}, func(v func(string) proof.Term) proof.Term {
			th := mkTh(v("tid"), tC("CoreGo.Stmt.skip"), v("lx"))
			return tLamPrems([]proof.Term{
				tEx(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), th, mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) })) })),
				tNot(tEq(stmtTy(), tC("CoreGo.Stmt.skip"), v("stT"))),
			}, func(hp []proof.Term) proof.Term {
				return tExRec(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), th, mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) })) }), v("goal"),
					tLam("tx", natTy(), func(tx proof.Term) proof.Term {
						return tLam("ht", tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), th, mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) })), func(ht proof.Term) proof.Term {
							return tExRec(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), th, mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) }), v("goal"),
								tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
									return tLam("he", tEq(thTy(), th, mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))), func(he proof.Term) proof.Term {
										te := andElim([]proof.Term{tEq(natTy(), v("tid"), tx), tEq(stmtTy(), tC("CoreGo.Stmt.skip"), v("stT")), tEq(locTy(), v("lx"), mkLocFree(v("lhT"), vx, emptyFS))}, tApps(tC("T.thread_inj"), v("tid"), tx, tC("CoreGo.Stmt.skip"), v("stT"), v("lx"), mkLocFree(v("lhT"), vx, emptyFS), he))
										return tFalseRec(v("goal"), tApp(hp[1], te[1]))
									})
								}), ht)
						})
					}), hp[0])
			})
		}))
	prodSkipCL := e.def("P.prod_skip_cl",
		tPis([]tBnd{{"kp", natTy()}, {"s", natTy()}, {"cl", boolTy()}, {"tid", natTy()}, {"lx", locTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(prodAt, v("kp"), v("s"), v("cl"), mkTh(v("tid"), tC("CoreGo.Stmt.skip"), v("lx"))), tAnd(tEq(natTy(), v("s"), nat3), tEq(boolTy(), v("cl"), mkBool(true))))
		}),
		tLams([]tBnd{{"kp", natTy()}, {"s", natTy()}, {"cl", boolTy()}, {"tid", natTy()}, {"lx", locTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hp", tApps(prodAt, v("kp"), v("s"), v("cl"), mkTh(v("tid"), tC("CoreGo.Stmt.skip"), v("lx"))), func(hp proof.Term) proof.Term {
				th := mkTh(v("tid"), tC("CoreGo.Stmt.skip"), v("lx"))
				goal := tAnd(tEq(natTy(), v("s"), nat3), tEq(boolTy(), v("cl"), mkBool(true)))
				return elimOrNamed(prodOrTree, hp, goal, func(i int, hi proof.Term) proof.Term {
					nd := prodNodes[i]
					ps := andElim([]proof.Term{tEq(natTy(), v("kp"), rewriteBVs(mkNat(nd.rank))), tEq(natTy(), v("s"), rewriteBVs(mkNat(nd.sent))), tEq(boolTy(), v("cl"), mkBool(nd.closed)), tApp(prodPreds[i], th)}, hi)
					if hd, _ := tUnfold(nd.stmt); func() string { nm, _ := tConstName(hd); return nm }() == "CoreGo.Stmt.skip" {
						return tAndI(tEq(natTy(), v("s"), nat3), tEq(boolTy(), v("cl"), mkBool(true)), ps[1], ps[2])
					}
					stT, lhT := internStmt(nd.stmt), intern("lh", heapTy(), buildLHWithFree10(nd.lh, false, proof.Term{}))
					notEqLam := tLam("h", tEq(stmtTy(), tC("CoreGo.Stmt.skip"), stT), func(h proof.Term) proof.Term {
						return mkNotEq(nd.stmt)(0, tC("CoreGo.Stmt.skip"), h)
					})
					return tApps(psclWrap, v("tid"), v("lx"), goal, stT, lhT, ps[3], notEqLam)
				}, v("kp"), v("s"), v("cl"), th)
			})
		}))
	mainPos := e.def("P.main_pos",
		tPis([]tBnd{{"km", natTy()}, {"r", natTy()}, {"dc", boolTy()}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(mainAt, v("km"), v("r"), v("dc"), v("th")), natLt(nat0, v("km")))
		}),
		tLams([]tBnd{{"km", natTy()}, {"r", natTy()}, {"dc", boolTy()}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", tApps(mainAt, v("km"), v("r"), v("dc"), v("th")), func(h proof.Term) proof.Term {
				return elimOrNamed(mainOrTree, h, natLt(nat0, v("km")), func(i int, hi proof.Term) proof.Term {
					nd := mainNodes[i]
					ps := andElim([]proof.Term{tEq(natTy(), v("km"), rewriteBVs(mkNat(nd.rank))), tEq(natTy(), v("r"), rewriteBVs(mkNat(nd.recvd))), tEq(boolTy(), v("dc"), mkBool(nd.doneCl)), tApp(mainPreds[i], v("th"))}, hi)
					return tEqSubst(natTy(), rewriteBVs(mkNat(nd.rank)), v("km"), func(z proof.Term) proof.Term { return natLt(nat0, z) }, natLtConcrete(0, nd.rank), tEqSymm(natTy(), v("km"), rewriteBVs(mkNat(nd.rank)), ps[0]))
				}, v("km"), v("r"), v("dc"), v("th"))
			})
		}))
	prodPos := e.def("P.prod_pos",
		tPis([]tBnd{{"kp", natTy()}, {"s", natTy()}, {"cl", boolTy()}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(prodAt, v("kp"), v("s"), v("cl"), v("th")), natLt(nat0, v("kp")))
		}),
		tLams([]tBnd{{"kp", natTy()}, {"s", natTy()}, {"cl", boolTy()}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", tApps(prodAt, v("kp"), v("s"), v("cl"), v("th")), func(h proof.Term) proof.Term {
				return elimOrNamed(prodOrTree, h, natLt(nat0, v("kp")), func(i int, hi proof.Term) proof.Term {
					nd := prodNodes[i]
					ps := andElim([]proof.Term{tEq(natTy(), v("kp"), rewriteBVs(mkNat(nd.rank))), tEq(natTy(), v("s"), rewriteBVs(mkNat(nd.sent))), tEq(boolTy(), v("cl"), mkBool(nd.closed)), tApp(prodPreds[i], v("th"))}, hi)
					return tEqSubst(natTy(), rewriteBVs(mkNat(nd.rank)), v("kp"), func(z proof.Term) proof.Term { return natLt(nat0, z) }, natLtConcrete(0, nd.rank), tEqSymm(natTy(), v("kp"), rewriteBVs(mkNat(nd.rank)), ps[0]))
				}, v("kp"), v("s"), v("cl"), v("th"))
			})
		}))

	wrapSysHandlers := func(hs map[int]func(v func(string) proof.Term, prems []proof.Term) proof.Term) map[int]func(v func(string) proof.Term, prems []proof.Term) proof.Term {
		out := make(map[int]func(v func(string) proof.Term, prems []proof.Term) proof.Term, len(hs))
		for k, fn := range hs {
			kk, orig := k, fn
			out[kk] = func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
				return tLam("hpp", tEq(progTy(), vv("p"), p), func(hpp proof.Term) proof.Term {
					ps := prems
					if len(prems) > 0 && (kk == 0 || kk == 1 || kk == 6 || kk == 7) {
						var c2 proof.Term
						switch kk {
						case 0:
							c2 = mkRunCfg(vv("sp"), vv("lp"), vv("gp"))
						case 1:
							c2 = tC("CoreGo.Config.ub")
						case 6:
							c2 = tApps(tC("CoreGo.Config.returned"), vv("rv"), vv("gp"))
						case 7:
							c2 = tApps(tC("CoreGo.Config.panicked"), vv("pv"), vv("gp"))
						}
						ps = append([]proof.Term(nil), prems...)
						ps[0] = tEqSubst(progTy(), vv("p"), p, func(z proof.Term) proof.Term {
							return mkStep(z, vv("tid"), mkRunCfg(vv("s"), vv("l"), vv("g")), c2)
						}, prems[0], hpp)
					}
					return orig(vv, ps)
				})
			}
		}
		return out
	}
	// 4. Compact P.preStep_i (10 lemmas, using invASTFast + invGMFast + noGoOfBool + killRendEmpty/Ch!)
	preStepKDef := e.def("P.pre_step_k",
		tPis([]tBnd{{"kCur", natTy()}, {"k2", natTy()}, {"stT", stmtTy()}, {"nnStT", stmtTy()},
			{"lhT", heapTy()}, {"nnLHT", heapTy()}, {"fsT", listTy(frTy())}, {"nnFST", listTy(frTy())},
			{"csT", chMapTy()}, {"nnCST", chMapTy()}, {"naT", natTy()}, {"nnNAT", natTy()},
			{"vc", vcTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			c1 := mkSysRun(mkList(thTy(), mkTh(nat0, v("stT"), mkLocFree(v("lhT"), v("vc"), v("fsT")))), mkGCh(v("csT"), v("naT")))
			hInvTy := tPis([]tBnd{{"vx", vcTy()}, {"cx", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArr(mkStep(p, nat0, mkRunCfg(v("stT"), mkLocFree(v("lhT"), w("vx"), v("fsT")), mkGCh(v("csT"), v("naT"))), w("cx")),
					tEx(vcTy(), tLam("vc2", vcTy(), func(vc2 proof.Term) proof.Term {
						return tEq(cfgTy(), w("cx"), mkRunCfg(v("nnStT"), mkLocFree(v("nnLHT"), vc2, v("nnFST")), mkGCh(v("nnCST"), v("nnNAT"))))
					})))
			})
			hNoGoTy := tPis([]tBnd{{"f", natTy()}, {"a", listTy(exprTy())}, {"sp", stmtTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArr(tApps(tC("CoreGo.GoMatch"), v("stT"), w("f"), w("a"), w("sp")), tFalse())
			})
			hIntroTy := tPi("c", sysCfgTy(), func(c proof.Term) proof.Term {
				return tArr(tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
					return tEq(sysCfgTy(), c, mkSysRun(mkList(thTy(), mkTh(nat0, v("nnStT"), mkLocFree(v("nnLHT"), vx, v("nnFST")))), mkGCh(v("nnCST"), v("nnNAT"))))
				})), tApps(preAt, v("k2"), c))
			})
			hKillRendTy := tPis([]tBnd{{"a", natTy()}, {"cvc", vcTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArr(tApps(tC("CoreGo.ChanLookupEq"), v("csT"), w("a"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat0, mkBool(false), mkNil(chEntryTy()), w("cvc")))), tFalse())
			})
			return tArrs(hInvTy, hNoGoTy, tNot(tEq(stmtTy(), tC("CoreGo.Stmt.skip"), v("stT"))), natLt(v("k2"), v("kCur")), hIntroTy, hKillRendTy,
				tApps(tC("CoreGo.SysStep"), p, c1, v("c2")), stepGoal(v("kCur"), v("c2")))
		}),
		tLams([]tBnd{{"kCur", natTy()}, {"k2", natTy()}, {"stT", stmtTy()}, {"nnStT", stmtTy()},
			{"lhT", heapTy()}, {"nnLHT", heapTy()}, {"fsT", listTy(frTy())}, {"nnFST", listTy(frTy())},
			{"csT", chMapTy()}, {"nnCST", chMapTy()}, {"naT", natTy()}, {"nnNAT", natTy()},
			{"vc", vcTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			c1 := mkSysRun(mkList(thTy(), mkTh(nat0, v("stT"), mkLocFree(v("lhT"), v("vc"), v("fsT")))), mkGCh(v("csT"), v("naT")))
			hInvTy := tPis([]tBnd{{"vx", vcTy()}, {"cx", cfgTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArr(mkStep(p, nat0, mkRunCfg(v("stT"), mkLocFree(v("lhT"), w("vx"), v("fsT")), mkGCh(v("csT"), v("naT"))), w("cx")),
					tEx(vcTy(), tLam("vc2", vcTy(), func(vc2 proof.Term) proof.Term {
						return tEq(cfgTy(), w("cx"), mkRunCfg(v("nnStT"), mkLocFree(v("nnLHT"), vc2, v("nnFST")), mkGCh(v("nnCST"), v("nnNAT"))))
					})))
			})
			hNoGoTy := tPis([]tBnd{{"f", natTy()}, {"a", listTy(exprTy())}, {"sp", stmtTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArr(tApps(tC("CoreGo.GoMatch"), v("stT"), w("f"), w("a"), w("sp")), tFalse())
			})
			hIntroTy := tPi("c", sysCfgTy(), func(c proof.Term) proof.Term {
				return tArr(tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
					return tEq(sysCfgTy(), c, mkSysRun(mkList(thTy(), mkTh(nat0, v("nnStT"), mkLocFree(v("nnLHT"), vx, v("nnFST")))), mkGCh(v("nnCST"), v("nnNAT"))))
				})), tApps(preAt, v("k2"), c))
			})
			hKillRendTy := tPis([]tBnd{{"a", natTy()}, {"cvc", vcTy()}}, func(w func(string) proof.Term) proof.Term {
				return tArr(tApps(tC("CoreGo.ChanLookupEq"), v("csT"), w("a"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat0, mkBool(false), mkNil(chEntryTy()), w("cvc")))), tFalse())
			})
			return tLamPrems([]proof.Term{
				hInvTy, hNoGoTy, tNot(tEq(stmtTy(), tC("CoreGo.Stmt.skip"), v("stT"))), natLt(v("k2"), v("kCur")), hIntroTy, hKillRendTy,
				tApps(tC("CoreGo.SysStep"), p, c1, v("c2")),
			}, func(hp []proof.Term) proof.Term {
				preNodeInv, hNoGo, hNeSkip, hLt, hIntro, hKillRend, hs := hp[0], hp[1], hp[2], hp[3], hp[4], hp[5], hp[6]
				stT, nnStT, lhT, nnLHT, fsT, nnFST, csT, nnCST, naT, nnNAT, kCur, k2 :=
					v("stT"), v("nnStT"), v("lhT"), v("nnLHT"), v("fsT"), v("nnFST"), v("csT"), v("nnCST"), v("naT"), v("nnNAT"), v("kCur"), v("k2")
				mot := tLam("px", progTy(), func(px proof.Term) proof.Term {
					return tLam("ca", sysCfgTy(), func(ca proof.Term) proof.Term {
						return tLam("cb", sysCfgTy(), func(cb proof.Term) proof.Term {
							return tLam("_", tApps(tC("CoreGo.SysStep"), px, ca, cb), func(proof.Term) proof.Term {
								return tArr(tEq(progTy(), px, p), tArr(tEq(sysCfgTy(), ca, c1), stepGoal(kCur, cb)))
							})
						})
					})
				})
				unpackSingle := func(before, after, tid, s, l, g, he proof.Term) ([]proof.Term, []proof.Term, proof.Term) {
					hts, hg := sysRunInj(lApp(before, mkCons(thTy(), mkTh(tid, s, l), after)), g, mkList(thTy(), mkTh(nat0, stT, mkLocFree(lhT, v("vc"), fsT))), mkGCh(csT, naT), he)
					sp := andElim([]proof.Term{tEq(ths, before, mkNil(thTy())), tEq(thTy(), mkTh(tid, s, l), mkTh(nat0, stT, mkLocFree(lhT, v("vc"), fsT))), tEq(ths, after, mkNil(thTy()))},
						tApps(split1, before, mkTh(tid, s, l), after, mkTh(nat0, stT, mkLocFree(lhT, v("vc"), fsT)), hts))
					te := andElim([]proof.Term{tEq(natTy(), tid, nat0), tEq(stmtTy(), s, stT), tEq(locTy(), l, mkLocFree(lhT, v("vc"), fsT))},
						tApps(tC("T.thread_inj"), tid, nat0, s, stT, l, mkLocFree(lhT, v("vc"), fsT), sp[1]))
					return sp, te, hg
				}
				substStep := func(tid, s, l, g, c2Cfg, hst proof.Term, te []proof.Term, hg proof.Term) proof.Term {
					return tEqSubst(gTy(), g, mkGCh(csT, naT), func(z proof.Term) proof.Term { return mkStep(p, nat0, mkRunCfg(stT, mkLocFree(lhT, v("vc"), fsT), z), c2Cfg) },
						tEqSubst(locTy(), l, mkLocFree(lhT, v("vc"), fsT), func(z proof.Term) proof.Term { return mkStep(p, nat0, mkRunCfg(stT, z, g), c2Cfg) },
							tEqSubst(stmtTy(), s, stT, func(z proof.Term) proof.Term { return mkStep(p, nat0, mkRunCfg(z, l, g), c2Cfg) },
								tEqSubst(natTy(), tid, nat0, func(z proof.Term) proof.Term { return mkStep(p, z, mkRunCfg(s, l, g), c2Cfg) }, hst, te[0]), te[1]), te[2]), hg)
				}
				killNotRun := func(goal, c2Cfg, res proof.Term, neFn func(vc2, eq proof.Term) proof.Term) proof.Term {
					return tExRec(vcTy(), tLam("vc2", vcTy(), func(vc2 proof.Term) proof.Term { return tEq(cfgTy(), c2Cfg, mkRunCfg(nnStT, mkLocFree(nnLHT, vc2, nnFST), mkGCh(nnCST, nnNAT))) }), goal,
						tLam("vc2", vcTy(), func(vc2 proof.Term) proof.Term {
							return tLam("eq", tEq(cfgTy(), c2Cfg, mkRunCfg(nnStT, mkLocFree(nnLHT, vc2, nnFST), mkGCh(nnCST, nnNAT))), func(eq proof.Term) proof.Term {
								return tFalseRec(goal, neFn(vc2, eq))
							})
						}), res)
				}
				handlers := map[int]func(vv func(string) proof.Term, prems []proof.Term) proof.Term{
					0: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
						c2Act := mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), vv("gp"))
						return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
							goal := stepGoal(kCur, c2Act)
							sp, te, hg := unpackSingle(vv("before"), vv("after"), vv("tid"), vv("s"), vv("l"), vv("g"), he)
							res := tApps(preNodeInv, v("vc"), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), substStep(vv("tid"), vv("s"), vv("l"), vv("g"), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), prems[0], te, hg))
							return tExRec(vcTy(), tLam("vc2", vcTy(), func(vc2 proof.Term) proof.Term {
								return tEq(cfgTy(), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), mkRunCfg(nnStT, mkLocFree(nnLHT, vc2, nnFST), mkGCh(nnCST, nnNAT)))
							}), goal, tLam("vc2", vcTy(), func(vc2 proof.Term) proof.Term {
								return tLam("eqC", tEq(cfgTy(), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), mkRunCfg(nnStT, mkLocFree(nnLHT, vc2, nnFST), mkGCh(nnCST, nnNAT))), func(eqC proof.Term) proof.Term {
									c2Mid1 := mkSysRun(mkList(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp"))), vv("gp"))
									c2Mid2 := mkSysRun(mkList(thTy(), mkTh(nat0, vv("sp"), vv("lp"))), vv("gp"))
									c2Tgt := mkSysRun(mkList(thTy(), mkTh(nat0, nnStT, mkLocFree(nnLHT, vc2, nnFST))), mkGCh(nnCST, nnNAT))
									eq1 := tEqTrans(sysCfgTy(), c2Act, mkSysRun(lApp(mkNil(thTy()), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), vv("gp")), c2Mid1,
										tCong(ths, sysCfgTy(), tLam("bb", ths, func(bb proof.Term) proof.Term { return mkSysRun(lApp(bb, mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), vv("gp")) }), vv("before"), mkNil(thTy()), sp[0]),
										tCong(ths, sysCfgTy(), tLam("aa", ths, func(aa proof.Term) proof.Term { return mkSysRun(mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), aa), vv("gp")) }), vv("after"), mkNil(thTy()), sp[2]))
									eq2 := tCong(natTy(), sysCfgTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return mkSysRun(mkList(thTy(), mkTh(tx, vv("sp"), vv("lp"))), vv("gp")) }), vv("tid"), nat0, te[0])
									eq3 := tCong(cfgTy(), sysCfgTy(), tApp(sysMapTh0Def, nat0), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), mkRunCfg(nnStT, mkLocFree(nnLHT, vc2, nnFST), mkGCh(nnCST, nnNAT)), eqC)
									eqAll := tEqTrans(sysCfgTy(), c2Act, c2Mid1, c2Tgt, eq1, tEqTrans(sysCfgTy(), c2Mid1, c2Mid2, c2Tgt, eq2, eq3))
									hPre := tExI(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
										return tEq(sysCfgTy(), c2Act, mkSysRun(mkList(thTy(), mkTh(nat0, nnStT, mkLocFree(nnLHT, vx, nnFST))), mkGCh(nnCST, nnNAT)))
									}), vc2, eqAll)
									hInv := introOrAt(invParts(k2, c2Act), 0, tApps(hIntro, c2Act, hPre))
									return introStepGoal(kCur, k2, c2Act, hLt, hInv)
								})
							}), res)
						})
					},
					1: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
						return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
							goal := stepGoal(kCur, tC("CoreGo.SysConfig.ub"))
							_, te, hg := unpackSingle(vv("before"), vv("after"), vv("tid"), vv("s"), vv("l"), vv("g"), he)
							res := tApps(preNodeInv, v("vc"), tC("CoreGo.Config.ub"), substStep(vv("tid"), vv("s"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), prems[0], te, hg))
							return killNotRun(goal, tC("CoreGo.Config.ub"), res, func(vc2, eq proof.Term) proof.Term {
								return tApps(ubNeRunDef, nnStT, mkLocFree(nnLHT, vc2, nnFST), mkGCh(nnCST, nnNAT), eq)
							})
						})
					},
					2: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
						th1 := mkTh(vv("t1"), vv("s1"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("vc1"), vv("fs1")))
						th2 := mkTh(vv("t2"), vv("s2"), mkLoc(vv("lh2"), vv("ds2"), vv("pan2"), vv("vc2"), vv("fs2")))
						th1n := mkTh(vv("t1"), vv("s1p"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("syncVC"), vv("fs1")))
						th2n := mkTh(vv("t2"), vv("s2p"), mkLoc(vv("lh2p"), vv("ds2"), vv("pan2"), vv("syncVC"), vv("fs2")))
						cb := mkSysRun(mkCons(thTy(), th1n, mkCons(thTy(), th2n, vv("rest"))), vv("g"))
						return tLam("he", tEq(sysCfgTy(), mkSysRun(mkCons(thTy(), th1, mkCons(thTy(), th2, vv("rest"))), vv("g")), c1), func(he proof.Term) proof.Term {
							_, hg := sysRunInj(mkCons(thTy(), th1, mkCons(thTy(), th2, vv("rest"))), vv("g"), mkList(thTy(), mkTh(nat0, stT, mkLocFree(lhT, v("vc"), fsT))), mkGCh(csT, naT), he)
							hcs := tEqSubst(gTy(), vv("g"), mkGCh(csT, naT), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.ChanLookupEq"), tApp(tC("CoreGo.GlobalState.chans"), z), vv("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat0, mkBool(false), mkNil(chEntryTy()), vv("closeVC")))) }, prems[6], hg)
							return tFalseRec(stepGoal(kCur, cb), tApps(hKillRend, vv("addr"), vv("closeVC"), hcs))
						})
					},
					3: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
						l0 := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
						g0 := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
						parent := mkTh(vv("tid"), vv("s"), l0)
						return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), g0), c1), func(he proof.Term) proof.Term {
							goal := stepGoal(kCur, mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vcp"), vv("fs"))), mkCons(thTy(), mkTh(vv("newTid"), tApp(tC("CoreGo.Func.body"), vv("fn")), mkLoc(vv("newH"), emptyDS, pNone, vv("childVC"), emptyFS)), vv("after")))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs"))))
							_, te, _ := unpackSingle(vv("before"), vv("after"), vv("tid"), vv("s"), l0, g0, he)
							hgm := tEqSubst(stmtTy(), vv("s"), stT, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), z, vv("funcId"), vv("argEs"), vv("sp")) }, prems[0], te[1])
							return tFalseRec(goal, tApps(hNoGo, vv("funcId"), vv("argEs"), vv("sp"), hgm))
						})
					},
					4: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
						parent := mkTh(vv("tid"), vv("s"), vv("l"))
						return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
							goal := stepGoal(kCur, tC("CoreGo.SysConfig.ub"))
							_, te, _ := unpackSingle(vv("before"), vv("after"), vv("tid"), vv("s"), vv("l"), vv("g"), he)
							hgm := tEqSubst(stmtTy(), vv("s"), stT, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), z, vv("funcId"), vv("argEs"), vv("sp")) }, prems[0], te[1])
							return tFalseRec(goal, tApps(hNoGo, vv("funcId"), vv("argEs"), vv("sp"), hgm))
						})
					},
					5: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
						parent := mkTh(vv("tid"), tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), emptyDS, pNone, vv("vc"), emptyFS))
						return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
							goal := stepGoal(kCur, mkSysRun(lApp(vv("before"), vv("after")), vv("g")))
							_, te, _ := unpackSingle(vv("before"), vv("after"), vv("tid"), tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), emptyDS, pNone, vv("vc"), emptyFS), vv("g"), he)
							return tFalseRec(goal, tApp(hNeSkip, te[1]))
						})
					},
					6: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
						return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
							goal := stepGoal(kCur, mkSysRun(lApp(vv("before"), vv("after")), vv("gp")))
							_, te, hg := unpackSingle(vv("before"), vv("after"), vv("tid"), vv("s"), vv("l"), vv("g"), he)
							res := tApps(preNodeInv, v("vc"), tApps(tC("CoreGo.Config.returned"), vv("rv"), vv("gp")), substStep(vv("tid"), vv("s"), vv("l"), vv("g"), tApps(tC("CoreGo.Config.returned"), vv("rv"), vv("gp")), prems[0], te, hg))
							return killNotRun(goal, tApps(tC("CoreGo.Config.returned"), vv("rv"), vv("gp")), res, func(vc2, eq proof.Term) proof.Term {
								return tApps(retNeRunDef, vv("rv"), vv("gp"), nnStT, mkLocFree(nnLHT, vc2, nnFST), mkGCh(nnCST, nnNAT), eq)
							})
						})
					},
					7: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
						return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
							goal := stepGoal(kCur, tApps(tC("CoreGo.SysConfig.panicked"), vv("pv"), vv("gp")))
							_, te, hg := unpackSingle(vv("before"), vv("after"), vv("tid"), vv("s"), vv("l"), vv("g"), he)
							res := tApps(preNodeInv, v("vc"), tApps(tC("CoreGo.Config.panicked"), vv("pv"), vv("gp")), substStep(vv("tid"), vv("s"), vv("l"), vv("g"), tApps(tC("CoreGo.Config.panicked"), vv("pv"), vv("gp")), prems[0], te, hg))
							return killNotRun(goal, tApps(tC("CoreGo.Config.panicked"), vv("pv"), vv("gp")), res, func(vc2, eq proof.Term) proof.Term {
								return tApps(panNeRunDef, vv("pv"), vv("gp"), nnStT, mkLocFree(nnLHT, vc2, nnFST), mkGCh(nnCST, nnNAT), eq)
							})
						})
					},
					8: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
						return tLam("he", tEq(sysCfgTy(), mkSysRun(mkNil(thTy()), vv("g")), c1), func(he proof.Term) proof.Term {
							hts, _ := sysRunInj(mkNil(thTy()), vv("g"), mkList(thTy(), mkTh(nat0, stT, mkLocFree(lhT, v("vc"), fsT))), mkGCh(csT, naT), he)
							return tFalseRec(stepGoal(kCur, tApp(tC("CoreGo.SysConfig.terminated"), vv("g"))), tApps(listNilNeCons, mkTh(nat0, stT, mkLocFree(lhT, v("vc"), fsT)), mkNil(thTy()), hts))
						})
					},
				}
				return tApps(tBuildSysStepRec(mot, wrapSysHandlers(handlers), p, c1, v("c2"), hs), tRefl(progTy(), p), tRefl(sysCfgTy(), c1))
			})
		}))
	_ = preStepKDef
	preStepDefs := make([]proof.Term, len(preNodes))
	for i, n := range preNodes {
		idx, nd := i, n
		stT := internStmt(nd.stmt)
		lhT := intern("lh", heapTy(), buildLHWithFree10(nd.lh, false, proof.Term{}))
		fsT := internFS(nd.fs)
		csT, naT := emptyCh, nat0
		if nd.hasCh {
			csT = mkCS1(mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
			naT = nat1
		}
		kCur := rewriteBVs(mkNat(nd.rank))
		// Helper to prove node step outcome ONCE per preNode!
		var preNodeInv proof.Term
		if idx != goIdx {
			toIdx := nd.edges[0].to
			nn := preNodes[toIdx]
			nnLHT := intern("lh", heapTy(), buildLHWithFree10(nn.lh, false, proof.Term{}))
			nnCS, nnNA := emptyCh, nat0
			if nn.hasCh {
				nnCS = mkCS1(mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
				nnNA = nat1
			}
			preNodeInv = e.def(fmt.Sprintf("P.preNodeInv_%d", idx),
				tPis([]tBnd{{"vc", vcTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
					return tArr(mkStep(p, nat0, mkRunCfg(stT, mkLocFree(lhT, v("vc"), fsT), mkGCh(csT, naT)), v("c2")),
						tEx(vcTy(), tLam("vc2", vcTy(), func(vc2 proof.Term) proof.Term {
							return tEq(cfgTy(), v("c2"), mkRunCfg(internStmt(nn.stmt), mkLocFree(nnLHT, vc2, internFS(nn.fs)), mkGCh(nnCS, nnNA)))
						})))
				}),
				tLams([]tBnd{{"vc", vcTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
					return tLam("hst", mkStep(p, nat0, mkRunCfg(stT, mkLocFree(lhT, v("vc"), fsT), mkGCh(csT, naT)), v("c2")), func(hst proof.Term) proof.Term {
						goal := tEx(vcTy(), tLam("vc2", vcTy(), func(vc2 proof.Term) proof.Term {
							return tEq(cfgTy(), v("c2"), mkRunCfg(internStmt(nn.stmt), mkLocFree(nnLHT, vc2, internFS(nn.fs)), mkGCh(nnCS, nnNA)))
						}))
						return invASTFast(nd, nd.stmt, lhT, v("vc"), fsT, csT, naT, mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())), nat0, v("c2"), hst, goal,
							func(_ string, nextS, nextLH, nextVC, nextFS, nextCS, nextNA, eqC proof.Term, _ ...proof.Term) proof.Term {
								eq := tEqTrans(cfgTy(), v("c2"), mkRunCfg(nextS, mkLocFree(nextLH, nextVC, nextFS), mkGCh(nextCS, nextNA)),
									mkRunCfg(internStmt(nn.stmt), mkLocFree(nnLHT, nextVC, internFS(nn.fs)), mkGCh(nnCS, nnNA)), eqC,
									tRefl(cfgTy(), mkRunCfg(internStmt(nn.stmt), mkLocFree(nnLHT, nextVC, internFS(nn.fs)), mkGCh(nnCS, nnNA))))
								return tExI(vcTy(), tLam("vc2", vcTy(), func(vc2 proof.Term) proof.Term {
									return tEq(cfgTy(), v("c2"), mkRunCfg(internStmt(nn.stmt), mkLocFree(nnLHT, vc2, internFS(nn.fs)), mkGCh(nnCS, nnNA)))
								}), nextVC, eq)
							})
					})
				}))
		} else {
			preNodeInv = e.def(fmt.Sprintf("P.preNodeInv_%d", idx),
				tPis([]tBnd{{"vc", vcTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
					return tArr(mkStep(p, nat0, mkRunCfg(stT, mkLocFree(lhT, v("vc"), fsT), mkGCh(csT, naT)), v("c2")), tFalse())
				}),
				tLams([]tBnd{{"vc", vcTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
					return tLam("hst", mkStep(p, nat0, mkRunCfg(stT, mkLocFree(lhT, v("vc"), fsT), mkGCh(csT, naT)), v("c2")), func(hst proof.Term) proof.Term {
						return invASTFast(nd, nd.stmt, lhT, v("vc"), fsT, csT, naT, mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())), nat0, v("c2"), hst, tFalse(), nil)
					})
				}))
		}
		if idx != goIdx {
			nn := preNodes[nd.edges[0].to]
			nnLHT := intern("lh", heapTy(), buildLHWithFree10(nn.lh, false, proof.Term{}))
			nnCS, nnNA := emptyCh, nat0
			if nn.hasCh {
				nnCS = mkCS1(mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
				nnNA = nat1
			}
			k2 := rewriteBVs(mkNat(nn.rank))
			preStepDefs[idx] = e.def(fmt.Sprintf("P.preStep_%d", idx),
				tPis([]tBnd{{"vc", vcTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
					c1 := mkSysRun(mkList(thTy(), mkTh(nat0, stT, mkLocFree(lhT, v("vc"), fsT))), mkGCh(csT, naT))
					return tArr(tApps(tC("CoreGo.SysStep"), p, c1, v("c2")), stepGoal(kCur, v("c2")))
				}),
				tLams([]tBnd{{"vc", vcTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
					c1 := mkSysRun(mkList(thTy(), mkTh(nat0, stT, mkLocFree(lhT, v("vc"), fsT))), mkGCh(csT, naT))
					return tLam("hs", tApps(tC("CoreGo.SysStep"), p, c1, v("c2")), func(hs proof.Term) proof.Term {
						hNoGo := tLams([]tBnd{{"f", natTy()}, {"a", listTy(exprTy())}, {"sp", stmtTy()}}, func(w func(string) proof.Term) proof.Term {
							return tLam("hgm", tApps(tC("CoreGo.GoMatch"), stT, w("f"), w("a"), w("sp")), func(hgm proof.Term) proof.Term {
								return tApps(noGoOfBool, stT, w("f"), w("a"), w("sp"), hgm, tRefl(boolTy(), mkBool(false)))
							})
						})
						hNeSkip := tLam("hq", tEq(stmtTy(), tC("CoreGo.Stmt.skip"), stT), func(hq proof.Term) proof.Term {
							return mkNotEq(nd.stmt)(0, tC("CoreGo.Stmt.skip"), hq)
						})
						hKR := killRendEmpty
						if nd.hasCh {
							hKR = tApps(killRendCh, mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
						}
						return tApps(preStepKDef, kCur, k2, stT, internStmt(nn.stmt), lhT, nnLHT, fsT, internFS(nn.fs), csT, nnCS, naT, nnNA, v("vc"), v("c2"),
							preNodeInv, hNoGo, hNeSkip, natLtConcrete(nn.rank, nd.rank), preAtIntroDefs[nd.edges[0].to], hKR, hs)
					})
				}))
			continue
		}
		preStepDefs[idx] = e.def(fmt.Sprintf("P.preStep_%d", idx),
			tPis([]tBnd{{"vc", vcTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
				c1 := mkSysRun(mkList(thTy(), mkTh(nat0, stT, mkLocFree(lhT, v("vc"), fsT))), mkGCh(csT, naT))
				return tArr(tApps(tC("CoreGo.SysStep"), p, c1, v("c2")), stepGoal(kCur, v("c2")))
			}),
			tLams([]tBnd{{"vc", vcTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
				c1 := mkSysRun(mkList(thTy(), mkTh(nat0, stT, mkLocFree(lhT, v("vc"), fsT))), mkGCh(csT, naT))
				return tLam("hs", tApps(tC("CoreGo.SysStep"), p, c1, v("c2")), func(hs proof.Term) proof.Term {
					mot := tLam("px", progTy(), func(px proof.Term) proof.Term {
						return tLam("ca", sysCfgTy(), func(ca proof.Term) proof.Term {
							return tLam("cb", sysCfgTy(), func(cb proof.Term) proof.Term {
								return tLam("_", tApps(tC("CoreGo.SysStep"), px, ca, cb), func(proof.Term) proof.Term {
									return tArr(tEq(progTy(), px, p), tArr(tEq(sysCfgTy(), ca, c1), stepGoal(kCur, cb)))
								})
							})
						})
					})
					unpackSingle := func(before, after, tid, s, l, g, he proof.Term) ([]proof.Term, []proof.Term, proof.Term) {
						hts, hg := sysRunInj(lApp(before, mkCons(thTy(), mkTh(tid, s, l), after)), g, mkList(thTy(), mkTh(nat0, stT, mkLocFree(lhT, v("vc"), fsT))), mkGCh(csT, naT), he)
						sp := andElim([]proof.Term{tEq(ths, before, mkNil(thTy())), tEq(thTy(), mkTh(tid, s, l), mkTh(nat0, stT, mkLocFree(lhT, v("vc"), fsT))), tEq(ths, after, mkNil(thTy()))},
							tApps(split1, before, mkTh(tid, s, l), after, mkTh(nat0, stT, mkLocFree(lhT, v("vc"), fsT)), hts))
						te := andElim([]proof.Term{tEq(natTy(), tid, nat0), tEq(stmtTy(), s, stT), tEq(locTy(), l, mkLocFree(lhT, v("vc"), fsT))},
							tApps(tC("T.thread_inj"), tid, nat0, s, stT, l, mkLocFree(lhT, v("vc"), fsT), sp[1]))
						return sp, te, hg
					}
					substStep := func(tid, s, l, g, c2Cfg, hst proof.Term, te []proof.Term, hg proof.Term) proof.Term {
						return tEqSubst(gTy(), g, mkGCh(csT, naT), func(z proof.Term) proof.Term { return mkStep(p, nat0, mkRunCfg(stT, mkLocFree(lhT, v("vc"), fsT), z), c2Cfg) },
							tEqSubst(locTy(), l, mkLocFree(lhT, v("vc"), fsT), func(z proof.Term) proof.Term { return mkStep(p, nat0, mkRunCfg(stT, z, g), c2Cfg) },
								tEqSubst(stmtTy(), s, stT, func(z proof.Term) proof.Term { return mkStep(p, nat0, mkRunCfg(z, l, g), c2Cfg) },
									tEqSubst(natTy(), tid, nat0, func(z proof.Term) proof.Term { return mkStep(p, z, mkRunCfg(s, l, g), c2Cfg) }, hst, te[0]), te[1]), te[2]), hg)
					}
					handlers := map[int]func(vv func(string) proof.Term, prems []proof.Term) proof.Term{
						0: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
							c2Act := mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), vv("gp"))
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
								goal := stepGoal(kCur, c2Act)
								sp, te, hg := unpackSingle(vv("before"), vv("after"), vv("tid"), vv("s"), vv("l"), vv("g"), he)
								hst := substStep(vv("tid"), vv("s"), vv("l"), vv("g"), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), prems[0], te, hg)
								res := tApps(preNodeInv, v("vc"), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), hst)
								if idx == goIdx {
									return tFalseRec(goal, res)
								}
								nn := preNodes[nd.edges[0].to]
								nnLHT := intern("lh", heapTy(), buildLHWithFree10(nn.lh, false, proof.Term{}))
								nnCS, nnNA := emptyCh, nat0
								if nn.hasCh {
									nnCS = mkCS1(mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
									nnNA = nat1
								}
								k2 := rewriteBVs(mkNat(nn.rank))
								return tExRec(vcTy(), tLam("vc2", vcTy(), func(vc2 proof.Term) proof.Term {
									return tEq(cfgTy(), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), mkRunCfg(internStmt(nn.stmt), mkLocFree(nnLHT, vc2, internFS(nn.fs)), mkGCh(nnCS, nnNA)))
								}), goal, tLam("vc2", vcTy(), func(vc2 proof.Term) proof.Term {
									return tLam("eqC", tEq(cfgTy(), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), mkRunCfg(internStmt(nn.stmt), mkLocFree(nnLHT, vc2, internFS(nn.fs)), mkGCh(nnCS, nnNA))), func(eqC proof.Term) proof.Term {
										c2Mid1 := mkSysRun(mkList(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp"))), vv("gp"))
										c2Mid2 := mkSysRun(mkList(thTy(), mkTh(nat0, vv("sp"), vv("lp"))), vv("gp"))
										c2Tgt := mkSysRun(mkList(thTy(), mkTh(nat0, internStmt(nn.stmt), mkLocFree(nnLHT, vc2, internFS(nn.fs)))), mkGCh(nnCS, nnNA))
										eq1 := tEqTrans(sysCfgTy(), c2Act, mkSysRun(lApp(mkNil(thTy()), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), vv("gp")), c2Mid1,
											tCong(ths, sysCfgTy(), tLam("bb", ths, func(bb proof.Term) proof.Term { return mkSysRun(lApp(bb, mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), vv("gp")) }), vv("before"), mkNil(thTy()), sp[0]),
											tCong(ths, sysCfgTy(), tLam("aa", ths, func(aa proof.Term) proof.Term { return mkSysRun(mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), aa), vv("gp")) }), vv("after"), mkNil(thTy()), sp[2]))
										eq2 := tCong(natTy(), sysCfgTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return mkSysRun(mkList(thTy(), mkTh(tx, vv("sp"), vv("lp"))), vv("gp")) }), vv("tid"), nat0, te[0])
										eq3 := tCong(cfgTy(), sysCfgTy(), tApp(sysMapTh0Def, nat0), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), mkRunCfg(internStmt(nn.stmt), mkLocFree(nnLHT, vc2, internFS(nn.fs)), mkGCh(nnCS, nnNA)), eqC)
										eqAll := tEqTrans(sysCfgTy(), c2Act, c2Mid1, c2Tgt, eq1, tEqTrans(sysCfgTy(), c2Mid1, c2Mid2, c2Tgt, eq2, eq3))
										hPre := tExI(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
											return tEq(sysCfgTy(), c2Act, mkSysRun(mkList(thTy(), mkTh(nat0, internStmt(nn.stmt), mkLocFree(nnLHT, vx, internFS(nn.fs)))), mkGCh(nnCS, nnNA)))
										}), vc2, eqAll)
										hInv := introOrAt(invParts(k2, c2Act), 0, tApps(preAtIntroDefs[nd.edges[0].to], c2Act, hPre))
										return introStepGoal(kCur, k2, c2Act, natLtConcrete(nn.rank, nd.rank), hInv)
									})
								}), res)
							})
						},
						1: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
								goal := stepGoal(kCur, tC("CoreGo.SysConfig.ub"))
								_, te, hg := unpackSingle(vv("before"), vv("after"), vv("tid"), vv("s"), vv("l"), vv("g"), he)
								res := tApps(preNodeInv, v("vc"), tC("CoreGo.Config.ub"), substStep(vv("tid"), vv("s"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), prems[0], te, hg))
								if idx == goIdx {
									return tFalseRec(goal, res)
								}
								nn := preNodes[nd.edges[0].to]
								nnLHT := intern("lh", heapTy(), buildLHWithFree10(nn.lh, false, proof.Term{}))
								nnCS, nnNA := emptyCh, nat0
								if nn.hasCh {
									nnCS = mkCS1(mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
									nnNA = nat1
								}
								return tExRec(vcTy(), tLam("vc2", vcTy(), func(vc2 proof.Term) proof.Term { return tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(internStmt(nn.stmt), mkLocFree(nnLHT, vc2, internFS(nn.fs)), mkGCh(nnCS, nnNA))) }), goal,
									tLam("vc2", vcTy(), func(vc2 proof.Term) proof.Term {
										return tLam("eq", tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(internStmt(nn.stmt), mkLocFree(nnLHT, vc2, internFS(nn.fs)), mkGCh(nnCS, nnNA))), func(eq proof.Term) proof.Term {
											return tFalseRec(goal, tApps(ubNeRunDef, internStmt(nn.stmt), mkLocFree(nnLHT, vc2, internFS(nn.fs)), mkGCh(nnCS, nnNA), eq))
										})
									}), res)
							})
						},
						2: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
							th1 := mkTh(vv("t1"), vv("s1"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("vc1"), vv("fs1")))
							th2 := mkTh(vv("t2"), vv("s2"), mkLoc(vv("lh2"), vv("ds2"), vv("pan2"), vv("vc2"), vv("fs2")))
							th1n := mkTh(vv("t1"), vv("s1p"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("syncVC"), vv("fs1")))
							th2n := mkTh(vv("t2"), vv("s2p"), mkLoc(vv("lh2p"), vv("ds2"), vv("pan2"), vv("syncVC"), vv("fs2")))
							goal := stepGoal(kCur, mkSysRun(mkCons(thTy(), th1n, mkCons(thTy(), th2n, vv("rest"))), vv("g")))
							return tLam("he", tEq(sysCfgTy(), mkSysRun(mkCons(thTy(), th1, mkCons(thTy(), th2, vv("rest"))), vv("g")), c1), func(he proof.Term) proof.Term {
								hts, _ := sysRunInj(mkCons(thTy(), th1, mkCons(thTy(), th2, vv("rest"))), vv("g"), mkList(thTy(), mkTh(nat0, stT, mkLocFree(lhT, v("vc"), fsT))), mkGCh(csT, naT), he)
								htl := tAndR(tEq(thTy(), th1, mkTh(nat0, stT, mkLocFree(lhT, v("vc"), fsT))), tEq(ths, mkCons(thTy(), th2, vv("rest")), mkNil(thTy())), tApps(consInj, th1, mkTh(nat0, stT, mkLocFree(lhT, v("vc"), fsT)), mkCons(thTy(), th2, vv("rest")), mkNil(thTy()), hts))
								return tFalseRec(goal, tApps(listNilNeCons, th2, vv("rest"), tEqSymm(ths, mkCons(thTy(), th2, vv("rest")), mkNil(thTy()), htl)))
							})
						},
						3: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
							parent := mkTh(vv("tid"), vv("s"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs")))
							child := mkTh(vv("newTid"), tApp(tC("CoreGo.Func.body"), vv("fn")), mkLoc(vv("newH"), emptyDS, pNone, vv("childVC"), emptyFS))
							parentNext := mkTh(vv("tid"), vv("sp"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vcp"), vv("fs")))
							c2New := mkSysRun(lApp(vv("before"), mkCons(thTy(), parentNext, mkCons(thTy(), child, vv("after")))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs")))
							return tLam("hpp", tEq(progTy(), vv("p"), p), func(hpp proof.Term) proof.Term {
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))), c1), func(he proof.Term) proof.Term {
								goal := stepGoal(kCur, c2New)
								sp, te, hg := unpackSingle(vv("before"), vv("after"), vv("tid"), vv("s"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")), he)
								hgm := tEqSubst(stmtTy(), vv("s"), stT, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), z, vv("funcId"), vv("argEs"), vv("sp")) }, prems[0], te[1])
								if idx != goIdx {
									return tFalseRec(goal, tApps(noGoOfBool, stT, vv("funcId"), vv("argEs"), vv("sp"), hgm, tRefl(boolTy(), mkBool(false))))
								}
								hgAll := andElim([]proof.Term{tEq(heapTy(), vv("gh"), emptyH), tEq(muMapTy(), vv("ms"), emptyMu), tEq(chMapTy(), vv("cs"), csT), tEq(vcMapTy(), vv("av"), emptyAV), tEq(listTy(accTy()), vv("ps"), emptyPS), tEq(natTy(), vv("na"), naT), tEq(listTy(valTy()), vv("obs"), emptyObs)},
									tApps(tC("T.g_inj"), vv("gh"), emptyH, vv("ms"), emptyMu, vv("cs"), csT, vv("av"), emptyAV, vv("ps"), emptyPS, vv("na"), naT, vv("obs"), emptyObs, hg))
								hlAll := andElim([]proof.Term{tEq(heapTy(), vv("lh"), lhT), tEq(listTy(defTy()), vv("ds"), emptyDS), tEq(panTy(), vv("pan"), pNone), tEq(vcTy(), vv("vc"), v("vc")), tEq(listTy(frTy()), vv("fs"), fsT)},
									tApps(tC("T.loc_inj"), vv("lh"), lhT, vv("ds"), emptyDS, vv("pan"), pNone, vv("vc"), v("vc"), vv("fs"), fsT, te[2]))
								return invGMFast(nd.stmt, vv("funcId"), vv("argEs"), vv("sp"), hgm, goal, func(tFid, tArgs, tSP, eqFid, eqArgs, eqSP proof.Term) proof.Term {
									fl0 := tEqSubst(progTy(), vv("p"), p, func(z proof.Term) proof.Term { return tEq(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), z, vv("funcId")), mkSome(funcTy(), vv("fn"))) },
										tApps(tC("T.funcLookupEq_sound"), vv("p"), vv("funcId"), mkSome(funcTy(), vv("fn")), prems[1]), hpp)
									fl := tEqSubst(natTy(), vv("funcId"), tFid, func(z proof.Term) proof.Term { return tEq(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), p, z), mkSome(funcTy(), vv("fn"))) }, fl0, eqFid)
									eqFn := someInjFunc(vv("fn"), fnFull[4], tEqSymm(optTy(funcTy()), mkSome(funcTy(), fnFull[4]), mkSome(funcTy(), vv("fn")), fl))
									evL := tEqSubst(listTy(exprTy()), vv("argEs"), tArgs, func(z proof.Term) proof.Term { return tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), lhT, emptyH, z), mkSome(listTy(valTy()), vv("argVs"))) },
										tEqSubst(heapTy(), vv("gh"), emptyH, func(z proof.Term) proof.Term { return tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), lhT, z, vv("argEs")), mkSome(listTy(valTy()), vv("argVs"))) },
											tEqSubst(heapTy(), vv("lh"), lhT, func(z proof.Term) proof.Term { return tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), z, vv("gh"), vv("argEs")), mkSome(listTy(valTy()), vv("argVs"))) }, evalListToFn(vv("lh"), vv("gh"), vv("argEs"), mkSome(listTy(valTy()), vv("argVs")), prems[2]), hlAll[0]), hgAll[0]), eqArgs)
									wantVs := mkList(valTy(), tApps(tC("CoreGo.Val.int"), mkBV64(3), mkBool(true)), tApp(tC("CoreGo.Val.chan"), nat0))
									eqVs := someInjVals(vv("argVs"), wantVs, tEqSymm(optTy(listTy(valTy())), mkSome(listTy(valTy()), wantVs), mkSome(listTy(valTy()), vv("argVs")), evL))
									wantNH := intern("lh", heapTy(), tBuildHeap(prodStart.lh))
									bp := bpToFn(emptyH, tApp(tC("CoreGo.Func.params"), vv("fn")), vv("argVs"), vv("newH"), prems[4])
									eqNH := tEqTrans(heapTy(), vv("newH"), tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), vv("fn")), vv("argVs")), wantNH,
										tEqSymm(heapTy(), tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), vv("fn")), vv("argVs")), vv("newH"), bp),
										tEqTrans(heapTy(), tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), vv("fn")), vv("argVs")), tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), fnFull[4]), wantVs), wantNH,
											tEqTrans(heapTy(), tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), vv("fn")), vv("argVs")), tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), fnFull[4]), vv("argVs")), tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), fnFull[4]), wantVs),
												tCong(funcTy(), heapTy(), tLam("ff", funcTy(), func(ff proof.Term) proof.Term { return tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), ff), vv("argVs")) }), vv("fn"), fnFull[4], eqFn),
												tCong(listTy(valTy()), heapTy(), tLam("vs2", listTy(valTy()), func(vs2 proof.Term) proof.Term { return tApps(tC("CoreGo.bindParams"), emptyH, tApp(tC("CoreGo.Func.params"), fnFull[4]), vs2) }), vv("argVs"), wantVs, eqVs)),
											tRefl(heapTy(), wantNH)))
									hpsp := tApps(pureListOutNil, emptyPS, vv("vcp"), vv("tid"), tArgs, vv("psp"),
										tEqSubst(listTy(exprTy()), vv("argEs"), tArgs, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.NoExprListGlobalRace"), emptyPS, vv("vcp"), vv("tid"), z, vv("psp")) },
											tEqSubst(listTy(accTy()), vv("ps"), emptyPS, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.NoExprListGlobalRace"), z, vv("vcp"), vv("tid"), vv("argEs"), vv("psp")) }, prems[6], hgAll[4]), eqArgs),
										tRefl(boolTy(), mkBool(true)))
									tm := mkTh(nat0, internStmt(mainNodes[0].stmt), mkLocFree(lhT, vv("vcp"), fsT))
									tp := mkTh(vv("newTid"), internStmt(prodNodes[0].stmt), mkLocFree(wantNH, vv("childVC"), emptyFS))
									eqPN := tEqTrans(thTy(), parentNext, mkTh(nat0, tSP, mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vcp"), vv("fs"))), tm,
										tEqTrans(thTy(), parentNext, mkTh(nat0, vv("sp"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vcp"), vv("fs"))), mkTh(nat0, tSP, mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vcp"), vv("fs"))),
											tCong(natTy(), thTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return mkTh(tx, vv("sp"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vcp"), vv("fs"))) }), vv("tid"), nat0, te[0]),
											tCong(stmtTy(), thTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term { return mkTh(nat0, sx, mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vcp"), vv("fs"))) }), vv("sp"), tSP, eqSP)),
										tCong(locTy(), thTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return mkTh(nat0, internStmt(mainNodes[0].stmt), lx) }), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vcp"), vv("fs")), mkLocFree(lhT, vv("vcp"), fsT),
											tEqTrans(locTy(), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vcp"), vv("fs")), mkLoc(lhT, vv("ds"), vv("pan"), vv("vcp"), vv("fs")), mkLocFree(lhT, vv("vcp"), fsT),
												tCong(heapTy(), locTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term { return mkLoc(hh, vv("ds"), vv("pan"), vv("vcp"), vv("fs")) }), vv("lh"), lhT, hlAll[0]),
												tEqTrans(locTy(), mkLoc(lhT, vv("ds"), vv("pan"), vv("vcp"), vv("fs")), mkLoc(lhT, emptyDS, vv("pan"), vv("vcp"), vv("fs")), mkLocFree(lhT, vv("vcp"), fsT),
													tCong(listTy(defTy()), locTy(), tLam("dd", listTy(defTy()), func(dd proof.Term) proof.Term { return mkLoc(lhT, dd, vv("pan"), vv("vcp"), vv("fs")) }), vv("ds"), emptyDS, hlAll[1]),
													tEqTrans(locTy(), mkLoc(lhT, emptyDS, vv("pan"), vv("vcp"), vv("fs")), mkLoc(lhT, emptyDS, pNone, vv("vcp"), vv("fs")), mkLocFree(lhT, vv("vcp"), fsT),
														tCong(panTy(), locTy(), tLam("pp", panTy(), func(pp proof.Term) proof.Term { return mkLoc(lhT, emptyDS, pp, vv("vcp"), vv("fs")) }), vv("pan"), pNone, hlAll[2]),
														tCong(listTy(frTy()), locTy(), tLam("ff", listTy(frTy()), func(ff proof.Term) proof.Term { return mkLoc(lhT, emptyDS, pNone, vv("vcp"), ff) }), vv("fs"), fsT, hlAll[4]))))))
									eqCh := tEqTrans(thTy(), child, mkTh(vv("newTid"), internStmt(prodNodes[0].stmt), mkLoc(vv("newH"), emptyDS, pNone, vv("childVC"), emptyFS)), tp,
										tCong(funcTy(), thTy(), tLam("ff", funcTy(), func(ff proof.Term) proof.Term { return mkTh(vv("newTid"), tApp(tC("CoreGo.Func.body"), ff), mkLoc(vv("newH"), emptyDS, pNone, vv("childVC"), emptyFS)) }), vv("fn"), fnFull[4], eqFn),
										tCong(heapTy(), thTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term { return mkTh(vv("newTid"), internStmt(prodNodes[0].stmt), mkLocFree(hh, vv("childVC"), emptyFS)) }), vv("newH"), wantNH, eqNH))
									eqG := tEqTrans(gTy(), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs")), mkG(emptyH, vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs")), mkGCh(csT, naT),
										tCong(heapTy(), gTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term { return mkG(hh, vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs")) }), vv("gh"), emptyH, hgAll[0]),
										tEqTrans(gTy(), mkG(emptyH, vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs")), mkG(emptyH, emptyMu, vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs")), mkGCh(csT, naT),
											tCong(muMapTy(), gTy(), tLam("mm", muMapTy(), func(mm proof.Term) proof.Term { return mkG(emptyH, mm, vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs")) }), vv("ms"), emptyMu, hgAll[1]),
											tEqTrans(gTy(), mkG(emptyH, emptyMu, vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs")), mkG(emptyH, emptyMu, csT, vv("av"), vv("psp"), vv("na"), vv("obs")), mkGCh(csT, naT),
												tCong(chMapTy(), gTy(), tLam("cc", chMapTy(), func(cc proof.Term) proof.Term { return mkG(emptyH, emptyMu, cc, vv("av"), vv("psp"), vv("na"), vv("obs")) }), vv("cs"), csT, hgAll[2]),
												tEqTrans(gTy(), mkG(emptyH, emptyMu, csT, vv("av"), vv("psp"), vv("na"), vv("obs")), mkG(emptyH, emptyMu, csT, emptyAV, vv("psp"), vv("na"), vv("obs")), mkGCh(csT, naT),
													tCong(vcMapTy(), gTy(), tLam("aa", vcMapTy(), func(aa proof.Term) proof.Term { return mkG(emptyH, emptyMu, csT, aa, vv("psp"), vv("na"), vv("obs")) }), vv("av"), emptyAV, hgAll[3]),
													tEqTrans(gTy(), mkG(emptyH, emptyMu, csT, emptyAV, vv("psp"), vv("na"), vv("obs")), mkG(emptyH, emptyMu, csT, emptyAV, emptyPS, vv("na"), vv("obs")), mkGCh(csT, naT),
														tCong(listTy(accTy()), gTy(), tLam("pp", listTy(accTy()), func(pp proof.Term) proof.Term { return mkG(emptyH, emptyMu, csT, emptyAV, pp, vv("na"), vv("obs")) }), vv("psp"), emptyPS, hpsp),
														tEqTrans(gTy(), mkG(emptyH, emptyMu, csT, emptyAV, emptyPS, vv("na"), vv("obs")), mkG(emptyH, emptyMu, csT, emptyAV, emptyPS, naT, vv("obs")), mkGCh(csT, naT),
															tCong(natTy(), gTy(), tLam("nn", natTy(), func(nn proof.Term) proof.Term { return mkG(emptyH, emptyMu, csT, emptyAV, emptyPS, nn, vv("obs")) }), vv("na"), naT, hgAll[5]),
															tCong(listTy(valTy()), gTy(), tLam("oo", listTy(valTy()), func(oo proof.Term) proof.Term { return mkG(emptyH, emptyMu, csT, emptyAV, emptyPS, naT, oo) }), vv("obs"), emptyObs, hgAll[6])))))))
									eqC2 := tEqTrans(sysCfgTy(), c2New, mkSysRun(mkList(thTy(), parentNext, child), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs"))), mkSysRun(mkList(thTy(), tm, tp), mkGCh(csT, naT)),
										tEqTrans(sysCfgTy(), c2New, mkSysRun(mkCons(thTy(), parentNext, mkCons(thTy(), child, vv("after"))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs"))), mkSysRun(mkList(thTy(), parentNext, child), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs"))),
											tCong(ths, sysCfgTy(), tLam("bb", ths, func(bb proof.Term) proof.Term { return mkSysRun(lApp(bb, mkCons(thTy(), parentNext, mkCons(thTy(), child, vv("after")))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs"))) }), vv("before"), mkNil(thTy()), sp[0]),
											tCong(ths, sysCfgTy(), tLam("aa", ths, func(aa proof.Term) proof.Term { return mkSysRun(mkCons(thTy(), parentNext, mkCons(thTy(), child, aa)), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs"))) }), vv("after"), mkNil(thTy()), sp[2])),
										tEqTrans(sysCfgTy(), mkSysRun(mkList(thTy(), parentNext, child), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs"))), mkSysRun(mkList(thTy(), tm, tp), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs"))), mkSysRun(mkList(thTy(), tm, tp), mkGCh(csT, naT)),
											tEqTrans(sysCfgTy(), mkSysRun(mkList(thTy(), parentNext, child), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs"))), mkSysRun(mkList(thTy(), tm, child), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs"))), mkSysRun(mkList(thTy(), tm, tp), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs"))),
												tCong(thTy(), sysCfgTy(), tLam("tx", thTy(), func(tx proof.Term) proof.Term { return mkSysRun(mkList(thTy(), tx, child), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs"))) }), parentNext, tm, eqPN),
												tCong(thTy(), sysCfgTy(), tLam("tx", thTy(), func(tx proof.Term) proof.Term { return mkSysRun(mkList(thTy(), tm, tx), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs"))) }), child, tp, eqCh)),
											tCong(gTy(), sysCfgTy(), tLam("gg", gTy(), func(gg proof.Term) proof.Term { return mkSysRun(mkList(thTy(), tm, tp), gg) }), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs")), mkGCh(csT, naT), eqG)))
									km := rewriteBVs(mkNat(mainNodes[0].rank))
									kp := rewriteBVs(mkNat(prodNodes[0].rank))
									k2 := natAdd(km, kp)
									hChOK := tAndI(tApps(chanBufDef, nat0, nat0, mkNil(chEntryTy())), tAnd(natLe(nat0, nat3), tArr(tEq(boolTy(), mkBool(false), mkBool(true)), tEq(natTy(), nat0, nat3))),
										tOrInl(tAnd(tEq(natTy(), nat0, nat0), buf0P(mkNil(chEntryTy()))), tOr(tAnd(tEq(natTy(), nat0, nat1), buf1P(mkNil(chEntryTy()))), tAnd(tEq(natTy(), nat0, nat2), buf2P(mkNil(chEntryTy())))), tAndI(tEq(natTy(), nat0, nat0), buf0P(mkNil(chEntryTy())), tRefl(natTy(), nat0), tRefl(bufTy, mkNil(chEntryTy())))),
										tAndI(natLe(nat0, nat3), tArr(tEq(boolTy(), mkBool(false), mkBool(true)), tEq(natTy(), nat0, nat3)), natLeConcrete(0, 3), tLam("hf", tEq(boolTy(), mkBool(false), mkBool(true)), func(hf proof.Term) proof.Term { return tFalseRec(tEq(natTy(), nat0, nat3), boolFT(hf)) })))
									hDC := tLam("hf", tEq(boolTy(), mkBool(false), mkBool(true)), func(hf proof.Term) proof.Term { return tFalseRec(tEq(boolTy(), mkBool(false), mkBool(true)), boolFT(hf)) })
									hM0 := tExI(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), tm, mkTh(nat0, internStmt(mainNodes[0].stmt), mkLocFree(lhT, vx, fsT))) }), vv("vcp"), tRefl(thTy(), tm))
									hMAt := tApps(mainAtIntroDefs[0], tm, hM0)
									hP0 := exIntro([]proof.Term{natTy(), vcTy()}, []string{"tx", "vx"}, func(w []proof.Term) proof.Term { return tEq(thTy(), tp, mkTh(w[0], internStmt(prodNodes[0].stmt), mkLocFree(wantNH, w[1], emptyFS))) }, []proof.Term{vv("newTid"), vv("childVC")}, tRefl(thTy(), tp))
									hPAt := tApps(prodAtIntroDefs[0], tp, hP0)
									hPost := exIntro(postTys, postNms, func(w []proof.Term) proof.Term { return postBody(k2, c2New, w) },
										[]proof.Term{km, kp, nat0, nat0, mkBool(false), mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())), tm, tp},
										andIntro([]proof.Term{tEq(natTy(), k2, k2), tEq(sysCfgTy(), c2New, mkSysRun(mkList(thTy(), tm, tp), mkGCh(csT, naT))), tApps(chanOKDef, nat0, nat0, mkBool(false), mkNil(chEntryTy())), tArr(tEq(boolTy(), mkBool(false), mkBool(true)), tEq(boolTy(), mkBool(false), mkBool(true))), tApps(mainAt, km, nat0, mkBool(false), tm), tApps(prodAt, kp, nat0, mkBool(false), tp)},
											[]proof.Term{tRefl(natTy(), k2), eqC2, hChOK, hDC, hMAt, hPAt}))
									return introStepGoal(kCur, k2, c2New, natLtConcrete(mainNodes[0].rank+prodNodes[0].rank, nd.rank), introOrAt(invParts(k2, c2New), 1, hPost))
								})
							})
							})
						},
						4: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
							parent := mkTh(vv("tid"), vv("s"), vv("l"))
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
								goal := stepGoal(kCur, tC("CoreGo.SysConfig.ub"))
								_, te, _ := unpackSingle(vv("before"), vv("after"), vv("tid"), vv("s"), vv("l"), vv("g"), he)
								hgm := tEqSubst(stmtTy(), vv("s"), stT, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), z, vv("funcId"), vv("argEs"), vv("sp")) }, prems[0], te[1])
								if idx != goIdx {
									return tFalseRec(goal, tApps(noGoOfBool, stT, vv("funcId"), vv("argEs"), vv("sp"), hgm, tRefl(boolTy(), mkBool(false))))
								}
								return invGMFast(nd.stmt, vv("funcId"), vv("argEs"), vv("sp"), hgm, goal, func(_, tArgs, _, _, eqArgs, _ proof.Term) proof.Term {
									hr := tEqSubst(listTy(exprTy()), vv("argEs"), tArgs, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.HasExprListGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), vv("g")), tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid"), z) }, prems[1], eqArgs)
									return tFalseRec(goal, tApps(pureListNoRace, tApp(tC("CoreGo.GlobalState.pending"), vv("g")), tApp(tC("CoreGo.LocalState.vc"), vv("l")), vv("tid"), tArgs, hr, tRefl(boolTy(), mkBool(true))))
								})
							})
						},
						5: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
							parent := mkTh(vv("tid"), tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), emptyDS, pNone, vv("vc"), emptyFS))
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
								goal := stepGoal(kCur, mkSysRun(lApp(vv("before"), vv("after")), vv("g")))
								_, te, _ := unpackSingle(vv("before"), vv("after"), vv("tid"), tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), emptyDS, pNone, vv("vc"), emptyFS), vv("g"), he)
								return tFalseRec(goal, mkNotEq(nd.stmt)(0, tC("CoreGo.Stmt.skip"), te[1]))
							})
						},
						6: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
								goal := stepGoal(kCur, mkSysRun(lApp(vv("before"), vv("after")), vv("gp")))
								_, te, hg := unpackSingle(vv("before"), vv("after"), vv("tid"), vv("s"), vv("l"), vv("g"), he)
								res := tApps(preNodeInv, v("vc"), tApps(tC("CoreGo.Config.returned"), vv("rv"), vv("gp")), substStep(vv("tid"), vv("s"), vv("l"), vv("g"), tApps(tC("CoreGo.Config.returned"), vv("rv"), vv("gp")), prems[0], te, hg))
								if idx == goIdx {
									return tFalseRec(goal, res)
								}
								nn := preNodes[nd.edges[0].to]
								nnLHT := intern("lh", heapTy(), buildLHWithFree10(nn.lh, false, proof.Term{}))
								nnCS, nnNA := emptyCh, nat0
								if nn.hasCh {
									nnCS = mkCS1(mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
									nnNA = nat1
								}
								return tExRec(vcTy(), tLam("vc2", vcTy(), func(vc2 proof.Term) proof.Term { return tEq(cfgTy(), tApps(tC("CoreGo.Config.returned"), vv("rv"), vv("gp")), mkRunCfg(internStmt(nn.stmt), mkLocFree(nnLHT, vc2, internFS(nn.fs)), mkGCh(nnCS, nnNA))) }), goal,
									tLam("vc2", vcTy(), func(vc2 proof.Term) proof.Term {
										return tLam("eq", tEq(cfgTy(), tApps(tC("CoreGo.Config.returned"), vv("rv"), vv("gp")), mkRunCfg(internStmt(nn.stmt), mkLocFree(nnLHT, vc2, internFS(nn.fs)), mkGCh(nnCS, nnNA))), func(eq proof.Term) proof.Term {
											return tFalseRec(goal, tApps(retNeRunDef, vv("rv"), vv("gp"), internStmt(nn.stmt), mkLocFree(nnLHT, vc2, internFS(nn.fs)), mkGCh(nnCS, nnNA), eq))
										})
									}), res)
							})
						},
						7: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
								goal := stepGoal(kCur, tApps(tC("CoreGo.SysConfig.panicked"), vv("pv"), vv("gp")))
								_, te, hg := unpackSingle(vv("before"), vv("after"), vv("tid"), vv("s"), vv("l"), vv("g"), he)
								res := tApps(preNodeInv, v("vc"), tApps(tC("CoreGo.Config.panicked"), vv("pv"), vv("gp")), substStep(vv("tid"), vv("s"), vv("l"), vv("g"), tApps(tC("CoreGo.Config.panicked"), vv("pv"), vv("gp")), prems[0], te, hg))
								if idx == goIdx {
									return tFalseRec(goal, res)
								}
								nn := preNodes[nd.edges[0].to]
								nnLHT := intern("lh", heapTy(), buildLHWithFree10(nn.lh, false, proof.Term{}))
								nnCS, nnNA := emptyCh, nat0
								if nn.hasCh {
									nnCS = mkCS1(mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
									nnNA = nat1
								}
								return tExRec(vcTy(), tLam("vc2", vcTy(), func(vc2 proof.Term) proof.Term { return tEq(cfgTy(), tApps(tC("CoreGo.Config.panicked"), vv("pv"), vv("gp")), mkRunCfg(internStmt(nn.stmt), mkLocFree(nnLHT, vc2, internFS(nn.fs)), mkGCh(nnCS, nnNA))) }), goal,
									tLam("vc2", vcTy(), func(vc2 proof.Term) proof.Term {
										return tLam("eq", tEq(cfgTy(), tApps(tC("CoreGo.Config.panicked"), vv("pv"), vv("gp")), mkRunCfg(internStmt(nn.stmt), mkLocFree(nnLHT, vc2, internFS(nn.fs)), mkGCh(nnCS, nnNA))), func(eq proof.Term) proof.Term {
											return tFalseRec(goal, tApps(panNeRunDef, vv("pv"), vv("gp"), internStmt(nn.stmt), mkLocFree(nnLHT, vc2, internFS(nn.fs)), mkGCh(nnCS, nnNA), eq))
										})
									}), res)
							})
						},
						8: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
							return tLam("he", tEq(sysCfgTy(), mkSysRun(mkNil(thTy()), vv("g")), c1), func(he proof.Term) proof.Term {
								hts, _ := sysRunInj(mkNil(thTy()), vv("g"), mkList(thTy(), mkTh(nat0, stT, mkLocFree(lhT, v("vc"), fsT))), mkGCh(csT, naT), he)
								return tFalseRec(stepGoal(kCur, tApp(tC("CoreGo.SysConfig.terminated"), vv("g"))), tApps(listNilNeCons, mkTh(nat0, stT, mkLocFree(lhT, v("vc"), fsT)), mkNil(thTy()), hts))
							})
						},
					}
					h3 := handlers[3]
					delete(handlers, 3)
					ws := wrapSysHandlers(handlers)
					ws[3] = h3
					return tApps(tBuildSysStepRec(mot, ws, p, c1, v("c2"), hs), tRefl(progTy(), p), tRefl(sysCfgTy(), c1))
				})
			}))
	}

	// =========================================================================
	// Combine P.step_preserves : ∀ k c c2, P.InvAt k c → SysStep P c c2 → ∃ k2, k2 < k ∧ P.InvAt k2 c2
	// =========================================================================
	prePreserves := e.def("P.pre_preserves",
		tPis([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(preAt, v("k"), v("c")), tArr(tApps(tC("CoreGo.SysStep"), p, v("c"), v("c2")), stepGoal(v("k"), v("c2"))))
		}),
		tLams([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{tApps(preAt, v("k"), v("c")), tApps(tC("CoreGo.SysStep"), p, v("c"), v("c2"))}, func(hp []proof.Term) proof.Term {
				goal := stepGoal(v("k"), v("c2"))
				return elimOrNamed(preOrTree, hp[0], goal, func(i int, hi proof.Term) proof.Term {
					nd := preNodes[i]
					kCur := rewriteBVs(mkNat(nd.rank))
					stT := internStmt(nd.stmt)
					lhT := intern("lh", heapTy(), buildLHWithFree10(nd.lh, false, proof.Term{}))
					fsT := internFS(nd.fs)
					csT, naT := emptyCh, nat0
					if nd.hasCh {
						csT = mkCS1(mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
						naT = nat1
					}
					ps := andElim([]proof.Term{tEq(natTy(), v("k"), kCur), tApp(prePreds[i], v("c"))}, hi)
					return tExRec(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEq(sysCfgTy(), v("c"), mkSysRun(mkList(thTy(), mkTh(nat0, stT, mkLocFree(lhT, vc, fsT))), mkGCh(csT, naT))) }), goal,
						tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
							return tLam("he", tEq(sysCfgTy(), v("c"), mkSysRun(mkList(thTy(), mkTh(nat0, stT, mkLocFree(lhT, vc, fsT))), mkGCh(csT, naT))), func(he proof.Term) proof.Term {
								c1 := mkSysRun(mkList(thTy(), mkTh(nat0, stT, mkLocFree(lhT, vc, fsT))), mkGCh(csT, naT))
								hs := tEqSubst(sysCfgTy(), v("c"), c1, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.SysStep"), p, z, v("c2")) }, hp[1], he)
								return tEqSubst(natTy(), kCur, v("k"), func(z proof.Term) proof.Term { return stepGoal(z, v("c2")) }, tApps(preStepDefs[i], vc, v("c2"), hs), tEqSymm(natTy(), v("k"), kCur, ps[0]))
							})
						}), ps[1])
				}, v("k"), v("c"))
			})
		}))
	// Tiny cfg projection helpers (emitted once as DeclDefs)
	cfgGetS := e.def("P.cfg_get_s", tArrs(stmtTy(), cfgTy(), stmtTy()),
		tLams([]tBnd{{"d", stmtTy()}, {"c", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return stmtTy() }),
				tLam("sx", stmtTy(), func(sx proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return sx }) }) }),
				v("d"), tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return v("d") }) }), tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return v("d") }) }), v("c"))
		}))
	cfgGetL := e.def("P.cfg_get_l", tArrs(locTy(), cfgTy(), locTy()),
		tLams([]tBnd{{"d", locTy()}, {"c", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return locTy() }),
				tLam("_", stmtTy(), func(proof.Term) proof.Term { return tLam("lx", locTy(), func(lx proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return lx }) }) }),
				v("d"), tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return v("d") }) }), tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return v("d") }) }), v("c"))
		}))
	cfgGetG := e.def("P.cfg_get_g", tArrs(gTy(), cfgTy(), gTy()),
		tLams([]tBnd{{"d", gTy()}, {"c", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return gTy() }),
				tLam("_", stmtTy(), func(proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return tLam("gx", gTy(), func(gx proof.Term) proof.Term { return gx }) }) }),
				v("d"), tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("gx", gTy(), func(gx proof.Term) proof.Term { return gx }) }), tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("gx", gTy(), func(gx proof.Term) proof.Term { return gx }) }), v("c"))
		}))
	thGetTid := e.def("P.th_tid", tArr(thTy(), natTy()),
		tLam("t", thTy(), func(t proof.Term) proof.Term {
			return tApps(tC("CoreGo.ThreadState.rec", tL1), tLam("_", thTy(), func(proof.Term) proof.Term { return natTy() }),
				tLam("tx", natTy(), func(tx proof.Term) proof.Term { return tLam("_", stmtTy(), func(proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return tx }) }) }), t)
		}))
	mt0Fix := e.def("P.mt0_fix",
		tPis([]tBnd{{"th", thTy()}, {"stT", stmtTy()}, {"lhT", heapTy()}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))) })),
				tEq(natTy(), tApp(thGetTid, v("th")), nat0))
		}),
		tLams([]tBnd{{"th", thTy()}, {"stT", stmtTy()}, {"lhT", heapTy()}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))) })), func(h proof.Term) proof.Term {
				return tExRec(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))) }), tEq(natTy(), tApp(thGetTid, v("th")), nat0),
					tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tLam("he", tEq(thTy(), v("th"), mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))), func(he proof.Term) proof.Term {
							return tCong(thTy(), natTy(), thGetTid, v("th"), mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT"))), he)
						})
					}), h)
			})
		}))
	mt0Free := e.def("P.mt0_free",
		tPis([]tBnd{{"th", thTy()}, {"stT", stmtTy()}, {"lhf", tArr(valTy(), heapTy())}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })) })),
				tEq(natTy(), tApp(thGetTid, v("th")), nat0))
		}),
		tLams([]tBnd{{"th", thTy()}, {"stT", stmtTy()}, {"lhf", tArr(valTy(), heapTy())}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })) })), func(h proof.Term) proof.Term {
				return tExRec(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })) }), tEq(natTy(), tApp(thGetTid, v("th")), nat0),
					tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tLam("hv", tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })), func(hv proof.Term) proof.Term {
							return tExRec(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) }), tEq(natTy(), tApp(thGetTid, v("th")), nat0),
								tLam("v10", valTy(), func(v10 proof.Term) proof.Term {
									return tLam("he", tEq(thTy(), v("th"), mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))), func(he proof.Term) proof.Term {
										return tCong(thTy(), natTy(), thGetTid, v("th"), mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT"))), he)
									})
								}), hv)
						})
					}), h)
			})
		}))
	mainTid0 := e.def("P.main_tid0",
		tPis([]tBnd{{"km", natTy()}, {"r", natTy()}, {"dc", boolTy()}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(mainAt, v("km"), v("r"), v("dc"), v("th")), tEq(natTy(), tApp(thGetTid, v("th")), nat0))
		}),
		tLams([]tBnd{{"km", natTy()}, {"r", natTy()}, {"dc", boolTy()}, {"th", thTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hm", tApps(mainAt, v("km"), v("r"), v("dc"), v("th")), func(hm proof.Term) proof.Term {
				goal := tEq(natTy(), tApp(thGetTid, v("th")), nat0)
				return elimOrNamed(mainOrTree, hm, goal, func(i int, hi proof.Term) proof.Term {
					nd := mainNodes[i]
					stT, fsT := internStmt(nd.stmt), internFS(nd.fs)
					ps := andElim([]proof.Term{tEq(natTy(), v("km"), rewriteBVs(mkNat(nd.rank))), tEq(natTy(), v("r"), rewriteBVs(mkNat(nd.recvd))), tEq(boolTy(), v("dc"), mkBool(nd.doneCl)), tApp(mainPreds[i], v("th"))}, hi)
					_ = goal
					if nd.free10 {
						lhfC, _ := tUnfold(buildLHFree10(nd.lh, nat0))
						return tApps(mt0Free, v("th"), stT, lhfC, fsT, ps[3])
					}
					lhT := buildLHNode(nd, proof.Term{})
					return tApps(mt0Fix, v("th"), stT, lhT, fsT, ps[3])
				}, v("km"), v("r"), v("dc"), v("th"))
			})
		}))
	mkThEq := func(tid1, s1, l1, tid2, s2, l2, eTid, eS, eL proof.Term) proof.Term {
		return tEqTrans(thTy(), mkTh(tid1, s1, l1), mkTh(tid2, s1, l1), mkTh(tid2, s2, l2),
			tCong(natTy(), thTy(), tLam("z", natTy(), func(z proof.Term) proof.Term { return mkTh(z, s1, l1) }), tid1, tid2, eTid),
			tEqTrans(thTy(), mkTh(tid2, s1, l1), mkTh(tid2, s2, l1), mkTh(tid2, s2, l2),
				tCong(stmtTy(), thTy(), tLam("z", stmtTy(), func(z proof.Term) proof.Term { return mkTh(tid2, z, l1) }), s1, s2, eS),
				tCong(locTy(), thTy(), tLam("z", locTy(), func(z proof.Term) proof.Term { return mkTh(tid2, s2, z) }), l1, l2, eL)))
	}
	mkSysEq := func(ts1, g1, ts2, g2, eTs, eG proof.Term) proof.Term {
		return tEqTrans(sysCfgTy(), mkSysRun(ts1, g1), mkSysRun(ts2, g1), mkSysRun(ts2, g2),
			tCong(ths, sysCfgTy(), tLam("z", ths, func(z proof.Term) proof.Term { return mkSysRun(z, g1) }), ts1, ts2, eTs),
			tCong(gTy(), sysCfgTy(), tLam("z", gTy(), func(z proof.Term) proof.Term { return mkSysRun(ts2, z) }), g1, g2, eG))
	}
	exElimH := func(tys []proof.Term, names []string, mkBody func(ws []proof.Term) proof.Term, h, goal proof.Term, k func(ws []proof.Term, hw proof.Term) proof.Term) proof.Term {
		var build func(i int, cur []proof.Term, curH proof.Term) proof.Term
		build = func(i int, cur []proof.Term, curH proof.Term) proof.Term {
			if i == len(tys) {
				return k(cur, curH)
			}
			pred := tLam(names[i], tys[i], func(x proof.Term) proof.Term {
				var tail func(j int, c2 []proof.Term) proof.Term
				tail = func(j int, c2 []proof.Term) proof.Term {
					if j == len(tys) {
						return mkBody(c2)
					}
					return tEx(tys[j], tLam(names[j], tys[j], func(y proof.Term) proof.Term { return tail(j+1, append(append([]proof.Term(nil), c2...), y)) }))
				}
				return tail(i+1, append(append([]proof.Term(nil), cur...), x))
			})
			return tExRec(tys[i], pred, goal, tLam(names[i], tys[i], func(x proof.Term) proof.Term {
				var nextTy func(j int, c2 []proof.Term) proof.Term
				nextTy = func(j int, c2 []proof.Term) proof.Term {
					if j == len(tys) {
						return mkBody(c2)
					}
					return tEx(tys[j], tLam(names[j], tys[j], func(y proof.Term) proof.Term { return nextTy(j+1, append(append([]proof.Term(nil), c2...), y)) }))
				}
				return tLam("hx", nextTy(i+1, append(append([]proof.Term(nil), cur...), x)), func(hx proof.Term) proof.Term {
					return build(i+1, append(append([]proof.Term(nil), cur...), x), hx)
				})
			}), curH)
		}
		return build(0, nil, h)
	}
	unpackMainNext := func(mNext, km, s, r, dc, cl, buf, cvc, c2, goal proof.Term, k func(km2, r2, dc2, buf2, tm2, sx, lx, hlt, hch, hdc, hma, eqTh, eqCfg proof.Term) proof.Term) proof.Term {
		tys := []proof.Term{natTy(), natTy(), boolTy(), bufTy, thTy()}
		nms := []string{"km2", "r2", "dc2", "buf2", "tm2"}
		bd := func(w []proof.Term) proof.Term {
			return tAnd(natLt(w[0], km), tAnd(tApps(chanOKDef, s, w[1], cl, w[3]), tAnd(tArr(tEq(boolTy(), w[2], mkBool(true)), tEq(boolTy(), cl, mkBool(true))), tAnd(tApps(mainAt, w[0], w[1], w[2], w[4]),
				tEx(stmtTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term { return tEx(locTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return tAnd(tEq(thTy(), w[4], mkTh(nat0, sx, lx)), tEq(cfgTy(), c2, mkRunCfg(sx, lx, mkGCh(mkCS1(cl, w[3], cvc), nat1)))) })) }))))))
		}
		return exElimH(tys, nms, bd, mNext, goal, func(w []proof.Term, h proof.Term) proof.Term {
			km2, r2, dc2, buf2, tm2 := w[0], w[1], w[2], w[3], w[4]
			qs := andElim([]proof.Term{natLt(km2, km), tApps(chanOKDef, s, r2, cl, buf2), tArr(tEq(boolTy(), dc2, mkBool(true)), tEq(boolTy(), cl, mkBool(true))), tApps(mainAt, km2, r2, dc2, tm2),
				tEx(stmtTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term { return tEx(locTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return tAnd(tEq(thTy(), tm2, mkTh(nat0, sx, lx)), tEq(cfgTy(), c2, mkRunCfg(sx, lx, mkGCh(mkCS1(cl, buf2, cvc), nat1)))) })) }))}, h)
			return exElimH([]proof.Term{stmtTy(), locTy()}, []string{"sx", "lx"}, func(u []proof.Term) proof.Term {
				return tAnd(tEq(thTy(), tm2, mkTh(nat0, u[0], u[1])), tEq(cfgTy(), c2, mkRunCfg(u[0], u[1], mkGCh(mkCS1(cl, buf2, cvc), nat1))))
			}, qs[4], goal, func(u []proof.Term, hu proof.Term) proof.Term {
				eqTh := tAndL(tEq(thTy(), tm2, mkTh(nat0, u[0], u[1])), tEq(cfgTy(), c2, mkRunCfg(u[0], u[1], mkGCh(mkCS1(cl, buf2, cvc), nat1))), hu)
				eqCfg := tAndR(tEq(thTy(), tm2, mkTh(nat0, u[0], u[1])), tEq(cfgTy(), c2, mkRunCfg(u[0], u[1], mkGCh(mkCS1(cl, buf2, cvc), nat1))), hu)
				return k(km2, r2, dc2, buf2, tm2, u[0], u[1], qs[0], qs[1], qs[2], qs[3], eqTh, eqCfg)
			})
		})
	}
	unpackProdNext := func(pNext, tidT, kp, s, r, cl, buf, cvc, c2, goal proof.Term, k func(kp2, s2, cl2, buf2, cvc2, tp2, sx, lx, hlt, hch, hclm, hpa, eqTh, eqCfg proof.Term) proof.Term) proof.Term {
		tys := []proof.Term{natTy(), natTy(), boolTy(), bufTy, vcTy(), thTy()}
		nms := []string{"kp2", "s2", "cl2", "buf2", "cvc2", "tp2"}
		bd := func(w []proof.Term) proof.Term {
			return tAnd(natLt(w[0], kp), tAnd(tApps(chanOKDef, w[1], r, w[2], w[3]), tAnd(tArr(tEq(boolTy(), cl, mkBool(true)), tEq(boolTy(), w[2], mkBool(true))), tAnd(tApps(prodAt, w[0], w[1], w[2], w[5]),
				tEx(stmtTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term { return tEx(locTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return tAnd(tEq(thTy(), w[5], mkTh(tidT, sx, lx)), tEq(cfgTy(), c2, mkRunCfg(sx, lx, mkGCh(mkCS1(w[2], w[3], w[4]), nat1)))) })) }))))))
		}
		return exElimH(tys, nms, bd, pNext, goal, func(w []proof.Term, h proof.Term) proof.Term {
			kp2, s2, cl2, buf2, cvc2, tp2 := w[0], w[1], w[2], w[3], w[4], w[5]
			qs := andElim([]proof.Term{natLt(kp2, kp), tApps(chanOKDef, s2, r, cl2, buf2), tArr(tEq(boolTy(), cl, mkBool(true)), tEq(boolTy(), cl2, mkBool(true))), tApps(prodAt, kp2, s2, cl2, tp2),
				tEx(stmtTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term { return tEx(locTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return tAnd(tEq(thTy(), tp2, mkTh(tidT, sx, lx)), tEq(cfgTy(), c2, mkRunCfg(sx, lx, mkGCh(mkCS1(cl2, buf2, cvc2), nat1)))) })) }))}, h)
			return exElimH([]proof.Term{stmtTy(), locTy()}, []string{"sx", "lx"}, func(u []proof.Term) proof.Term {
				return tAnd(tEq(thTy(), tp2, mkTh(tidT, u[0], u[1])), tEq(cfgTy(), c2, mkRunCfg(u[0], u[1], mkGCh(mkCS1(cl2, buf2, cvc2), nat1))))
			}, qs[4], goal, func(u []proof.Term, hu proof.Term) proof.Term {
				eqTh := tAndL(tEq(thTy(), tp2, mkTh(tidT, u[0], u[1])), tEq(cfgTy(), c2, mkRunCfg(u[0], u[1], mkGCh(mkCS1(cl2, buf2, cvc2), nat1))), hu)
				eqCfg := tAndR(tEq(thTy(), tp2, mkTh(tidT, u[0], u[1])), tEq(cfgTy(), c2, mkRunCfg(u[0], u[1], mkGCh(mkCS1(cl2, buf2, cvc2), nat1))), hu)
				return k(kp2, s2, cl2, buf2, cvc2, tp2, u[0], u[1], qs[0], qs[1], qs[2], qs[3], eqTh, eqCfg)
			})
		})
	}
	natAddZeroL := e.def("P.nat_add_zero_l",
		tPi("n", natTy(), func(n proof.Term) proof.Term { return tEq(natTy(), natAdd(nat0, n), n) }),
		tLam("n", natTy(), func(n proof.Term) proof.Term { return tRefl(natTy(), n) }))
	// Helper P.nat_le_zero : ∀ k, k ≤ 0 -> k = 0
	natLeZero := e.def("P.nat_le_zero",
		tPi("k", natTy(), func(k proof.Term) proof.Term { return tArr(natLe(k, nat0), tEq(natTy(), k, nat0)) }),
		tLam("k", natTy(), func(k proof.Term) proof.Term {
			return tApps(tC("Nat.rec", tL0),
				tLam("x", natTy(), func(x proof.Term) proof.Term { return tArr(natLe(x, nat0), tEq(natTy(), x, nat0)) }),
				tLam("_", natLe(nat0, nat0), func(proof.Term) proof.Term { return tRefl(natTy(), nat0) }),
				tLam("x", natTy(), func(x proof.Term) proof.Term {
					return tLam("_", tArr(natLe(x, nat0), tEq(natTy(), x, nat0)), func(proof.Term) proof.Term {
						return tLam("h", natLt(x, nat0), func(h proof.Term) proof.Term {
							return tFalseRec(tEq(natTy(), tApp(tC("Nat.succ"), x), nat0), tApps(natNotSuccLe0, x, h))
						})
					})
				}), k)
		}))
	// Helper P.nat_le_of_lt_le_succ : ∀ k2 k r, k2 < k -> k ≤ S r -> k2 ≤ r
	natLeOfLtLeSucc := e.def("P.nat_le_of_lt_le_succ",
		tPis([]tBnd{{"k2", natTy()}, {"k", natTy()}, {"r", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(natLt(v("k2"), v("k")), tArr(natLe(v("k"), tApp(tC("Nat.succ"), v("r"))), natLe(v("k2"), v("r"))))
		}),
		tLams([]tBnd{{"k2", natTy()}, {"k", natTy()}, {"r", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{natLt(v("k2"), v("k")), natLe(v("k"), tApp(tC("Nat.succ"), v("r")))}, func(hp []proof.Term) proof.Term {
				return tApps(natSuccLePred, v("k2"), v("r"), tApps(natLeTrans, tApp(tC("Nat.succ"), v("k2")), v("k"), tApp(tC("Nat.succ"), v("r")), hp[0], hp[1]))
			})
		}))
	// Helper P.nat_le_exists_add : ∀ i j, i ≤ j -> ∃ m, j = i + m
	natLeExistsAdd := e.def("P.nat_le_exists_add",
		tPis([]tBnd{{"i", natTy()}, {"j", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(natLe(v("i"), v("j")), tEx(natTy(), tLam("m", natTy(), func(m proof.Term) proof.Term { return tEq(natTy(), v("j"), natAdd(v("i"), m)) })))
		}),
		tLams([]tBnd{{"i", natTy()}, {"j", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("h", natLe(v("i"), v("j")), func(h proof.Term) proof.Term {
				mot := tLam("x", natTy(), func(x proof.Term) proof.Term {
					return tLam("_", natLe(v("i"), x), func(proof.Term) proof.Term {
						return tEx(natTy(), tLam("m", natTy(), func(m proof.Term) proof.Term { return tEq(natTy(), x, natAdd(v("i"), m)) }))
					})
				})
				base := tExI(natTy(), tLam("m", natTy(), func(m proof.Term) proof.Term { return tEq(natTy(), v("i"), natAdd(v("i"), m)) }), nat0,
					tEqSymm(natTy(), natAdd(v("i"), nat0), v("i"), tApp(natAddZeroR, v("i"))))
				step := tLam("x", natTy(), func(x proof.Term) proof.Term {
					return tLam("_", natLe(v("i"), x), func(proof.Term) proof.Term {
						return tLam("ih", tEx(natTy(), tLam("m", natTy(), func(m proof.Term) proof.Term { return tEq(natTy(), x, natAdd(v("i"), m)) })), func(ih proof.Term) proof.Term {
							gl := tEx(natTy(), tLam("m", natTy(), func(m proof.Term) proof.Term { return tEq(natTy(), tApp(tC("Nat.succ"), x), natAdd(v("i"), m)) }))
							return tExRec(natTy(), tLam("m", natTy(), func(m proof.Term) proof.Term { return tEq(natTy(), x, natAdd(v("i"), m)) }), gl,
								tLam("m", natTy(), func(m proof.Term) proof.Term {
									return tLam("hm", tEq(natTy(), x, natAdd(v("i"), m)), func(hm proof.Term) proof.Term {
										return tExI(natTy(), tLam("m'", natTy(), func(mp proof.Term) proof.Term { return tEq(natTy(), tApp(tC("Nat.succ"), x), natAdd(v("i"), mp)) }), tApp(tC("Nat.succ"), m),
											tEqTrans(natTy(), tApp(tC("Nat.succ"), x), tApp(tC("Nat.succ"), natAdd(v("i"), m)), natAdd(v("i"), tApp(tC("Nat.succ"), m)),
												tCong(natTy(), natTy(), tC("Nat.succ"), x, natAdd(v("i"), m), hm),
												tEqSymm(natTy(), natAdd(v("i"), tApp(tC("Nat.succ"), m)), tApp(tC("Nat.succ"), natAdd(v("i"), m)), tApps(natAddSuccR, v("i"), m))))
									})
								}), ih)
						})
					})
				})
				return tApps(tC("Nat.le.rec"), v("i"), mot, base, step, v("j"), h)
			})
		}))
	// P.nat_add_le_l defined above
	postPreserves := e.def("P.post_preserves",
		tPis([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(postAt, v("k"), v("c")), tArr(tApps(tC("CoreGo.SysStep"), p, v("c"), v("c2")), stepGoal(v("k"), v("c2"))))
		}),
		tLams([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{tApps(postAt, v("k"), v("c")), tApps(tC("CoreGo.SysStep"), p, v("c"), v("c2"))}, func(hp []proof.Term) proof.Term {
				goal := stepGoal(v("k"), v("c2"))
				return exElimH(postTys, postNms, func(w []proof.Term) proof.Term { return postBody(v("k"), v("c"), w) }, hp[0], goal, func(w []proof.Term, hw proof.Term) proof.Term {
					km, kp, s, r, cl, dc, buf, cvc, tm, tp := w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7], w[8], w[9]
					gT := mkGCh(mkCS1(cl, buf, cvc), nat1)
					c1 := mkSysRun(mkList(thTy(), tm, tp), gT)
					ps := andElim([]proof.Term{tEq(natTy(), v("k"), natAdd(km, kp)), tEq(sysCfgTy(), v("c"), c1), tApps(chanOKDef, s, r, cl, buf), tArr(tEq(boolTy(), dc, mkBool(true)), tEq(boolTy(), cl, mkBool(true))), tApps(mainAt, km, r, dc, tm), tApps(prodAt, kp, s, cl, tp)}, hw)
					eqK, eqC, hch, hdc, hm, hpr := ps[0], ps[1], ps[2], ps[3], ps[4], ps[5]
					hs := tEqSubst(sysCfgTy(), v("c"), c1, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.SysStep"), p, z, v("c2")) }, hp[1], eqC)
					kSum := natAdd(km, kp)
					resGoal := func(cb proof.Term) proof.Term { return stepGoal(kSum, cb) }
					mot := tLam("px", progTy(), func(px proof.Term) proof.Term {
						return tLam("ca", sysCfgTy(), func(ca proof.Term) proof.Term {
							return tLam("cb", sysCfgTy(), func(cb proof.Term) proof.Term {
								return tLam("_", tApps(tC("CoreGo.SysStep"), px, ca, cb), func(proof.Term) proof.Term {
									return tArr(tEq(progTy(), px, p), tArr(tEq(sysCfgTy(), ca, c1), resGoal(cb)))
								})
							})
						})
					})
					sp2 := func(before, after, th, g, he, gl proof.Term, onM, onP func(hb, hth, ha, hg proof.Term) proof.Term) proof.Term {
						hts, hg := sysRunInj(lApp(before, mkCons(thTy(), th, after)), g, mkList(thTy(), tm, tp), gT, he)
						hOr := tApps(split2, before, th, after, tm, tp, hts)
						p1 := tAnd(tEq(ths, before, mkNil(thTy())), tAnd(tEq(thTy(), th, tm), tEq(ths, after, mkList(thTy(), tp))))
						p2 := tAnd(tEq(ths, before, mkList(thTy(), tm)), tAnd(tEq(thTy(), th, tp), tEq(ths, after, mkNil(thTy()))))
						return tOrRec(p1, p2, gl,
							tLam("h1", p1, func(h1 proof.Term) proof.Term { sp := andElim([]proof.Term{tEq(ths, before, mkNil(thTy())), tEq(thTy(), th, tm), tEq(ths, after, mkList(thTy(), tp))}, h1); return onM(sp[0], sp[1], sp[2], hg) }),
							tLam("h2", p2, func(h2 proof.Term) proof.Term { sp := andElim([]proof.Term{tEq(ths, before, mkList(thTy(), tm)), tEq(thTy(), th, tp), tEq(ths, after, mkNil(thTy()))}, h2); return onP(sp[0], sp[1], sp[2], hg) }), hOr)
					}
					handlers := map[int]func(vv func(string) proof.Term, prems []proof.Term) proof.Term{
						0: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
							cb := mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), vv("gp"))
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
								gl := resGoal(cb)
								return sp2(vv("before"), vv("after"), mkTh(vv("tid"), vv("s"), vv("l")), vv("g"), he, gl,
									func(hb, hth, ha, hg proof.Term) proof.Term {
										hm2 := tEqSubst(thTy(), tm, mkTh(vv("tid"), vv("s"), vv("l")), func(z proof.Term) proof.Term { return tApps(mainAt, km, r, dc, z) }, hm, tEqSymm(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), tm, hth))
										eqTid := tApps(mainTid0, km, r, dc, mkTh(vv("tid"), vv("s"), vv("l")), hm2)
										hst := tEqSubst(gTy(), vv("g"), gT, func(z proof.Term) proof.Term { return mkStep(p, vv("tid"), mkRunCfg(vv("s"), vv("l"), z), mkRunCfg(vv("sp"), vv("lp"), vv("gp"))) }, prems[0], hg)
										mn := tApps(mainStepAll, km, r, dc, s, cl, buf, cvc, vv("tid"), vv("s"), vv("l"), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), hch, hdc, hm2, hst)
										return unpackMainNext(mn, km, s, r, dc, cl, buf, cvc, mkRunCfg(vv("sp"), vv("lp"), vv("gp")), gl,
											func(km2, r2, dc2, buf2, tm2, sx, lx, hlt, hch2, hdc2, hma2, eqTh, eqCfg proof.Term) proof.Term {
												g2 := mkGCh(mkCS1(cl, buf2, cvc), nat1)
												eqS := tCong(cfgTy(), stmtTy(), tApp(cfgGetS, vv("sp")), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), mkRunCfg(sx, lx, g2), eqCfg)
												eqL := tCong(cfgTy(), locTy(), tApp(cfgGetL, vv("lp")), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), mkRunCfg(sx, lx, g2), eqCfg)
												eqG := tCong(cfgTy(), gTy(), tApp(cfgGetG, vv("gp")), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), mkRunCfg(sx, lx, g2), eqCfg)
												eqThM := tEqTrans(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), mkTh(nat0, sx, lx), tm2, mkThEq(vv("tid"), vv("sp"), vv("lp"), nat0, sx, lx, eqTid, eqS, eqL), tEqSymm(thTy(), tm2, mkTh(nat0, sx, lx), eqTh))
												eqTs := tEqTrans(ths, lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), mkList(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), tp), mkList(thTy(), tm2, tp),
													tEqTrans(ths, lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after")), mkList(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), tp),
														tCong(ths, ths, tLam("bb", ths, func(bb proof.Term) proof.Term { return lApp(bb, mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))) }), vv("before"), mkNil(thTy()), hb),
														tCong(ths, ths, tLam("aa", ths, func(aa proof.Term) proof.Term { return mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), aa) }), vv("after"), mkList(thTy(), tp), ha)),
													tCong(thTy(), ths, tLam("tx", thTy(), func(tx proof.Term) proof.Term { return mkList(thTy(), tx, tp) }), mkTh(vv("tid"), vv("sp"), vv("lp")), tm2, eqThM))
												k2 := natAdd(km2, kp)
												hPost := exIntro(postTys, postNms, func(u []proof.Term) proof.Term { return postBody(k2, cb, u) },
													[]proof.Term{km2, kp, s, r2, cl, dc2, buf2, cvc, tm2, tp},
													andIntro([]proof.Term{tEq(natTy(), k2, k2), tEq(sysCfgTy(), cb, mkSysRun(mkList(thTy(), tm2, tp), g2)), tApps(chanOKDef, s, r2, cl, buf2), tArr(tEq(boolTy(), dc2, mkBool(true)), tEq(boolTy(), cl, mkBool(true))), tApps(mainAt, km2, r2, dc2, tm2), tApps(prodAt, kp, s, cl, tp)},
														[]proof.Term{tRefl(natTy(), k2), mkSysEq(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), vv("gp"), mkList(thTy(), tm2, tp), g2, eqTs, eqG), hch2, hdc2, hma2, hpr}))
												return introStepGoal(kSum, k2, cb, natAddLtL(km2, km, kp, hlt), introOrAt(invParts(k2, cb), 1, hPost))
											})
									},
									func(hb, hth, ha, hg proof.Term) proof.Term {
										hpr2 := tEqSubst(thTy(), tp, mkTh(vv("tid"), vv("s"), vv("l")), func(z proof.Term) proof.Term { return tApps(prodAt, kp, s, cl, z) }, hpr, tEqSymm(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), tp, hth))
										hst := tEqSubst(gTy(), vv("g"), gT, func(z proof.Term) proof.Term { return mkStep(p, vv("tid"), mkRunCfg(vv("s"), vv("l"), z), mkRunCfg(vv("sp"), vv("lp"), vv("gp"))) }, prems[0], hg)
										pn := tApps(prodStepAll, kp, s, r, cl, buf, cvc, vv("tid"), vv("s"), vv("l"), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), hch, hpr2, hst)
										return unpackProdNext(pn, vv("tid"), kp, s, r, cl, buf, cvc, mkRunCfg(vv("sp"), vv("lp"), vv("gp")), gl,
											func(kp2, s2, cl2, buf2, cvc2, tp2, sx, lx, hlt, hch2, hclm, hpa2, eqTh, eqCfg proof.Term) proof.Term {
												g2 := mkGCh(mkCS1(cl2, buf2, cvc2), nat1)
												eqS := tCong(cfgTy(), stmtTy(), tApp(cfgGetS, vv("sp")), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), mkRunCfg(sx, lx, g2), eqCfg)
												eqL := tCong(cfgTy(), locTy(), tApp(cfgGetL, vv("lp")), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), mkRunCfg(sx, lx, g2), eqCfg)
												eqG := tCong(cfgTy(), gTy(), tApp(cfgGetG, vv("gp")), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), mkRunCfg(sx, lx, g2), eqCfg)
												eqThP := tEqTrans(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), mkTh(vv("tid"), sx, lx), tp2, mkThEq(vv("tid"), vv("sp"), vv("lp"), vv("tid"), sx, lx, tRefl(natTy(), vv("tid")), eqS, eqL), tEqSymm(thTy(), tp2, mkTh(vv("tid"), sx, lx), eqTh))
												eqTs := tEqTrans(ths, lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), mkList(thTy(), tm, mkTh(vv("tid"), vv("sp"), vv("lp"))), mkList(thTy(), tm, tp2),
													tEqTrans(ths, lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), mkCons(thTy(), tm, mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), mkList(thTy(), tm, mkTh(vv("tid"), vv("sp"), vv("lp"))),
														tCong(ths, ths, tLam("bb", ths, func(bb proof.Term) proof.Term { return lApp(bb, mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))) }), vv("before"), mkList(thTy(), tm), hb),
														tCong(ths, ths, tLam("aa", ths, func(aa proof.Term) proof.Term { return mkCons(thTy(), tm, mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), aa)) }), vv("after"), mkNil(thTy()), ha)),
													tCong(thTy(), ths, tLam("tx", thTy(), func(tx proof.Term) proof.Term { return mkList(thTy(), tm, tx) }), mkTh(vv("tid"), vv("sp"), vv("lp")), tp2, eqThP))
												k2 := natAdd(km, kp2)
												hdc2 := tLam("hd", tEq(boolTy(), dc, mkBool(true)), func(hd proof.Term) proof.Term { return tApp(hclm, tApp(hdc, hd)) })
												hPost := exIntro(postTys, postNms, func(u []proof.Term) proof.Term { return postBody(k2, cb, u) },
													[]proof.Term{km, kp2, s2, r, cl2, dc, buf2, cvc2, tm, tp2},
													andIntro([]proof.Term{tEq(natTy(), k2, k2), tEq(sysCfgTy(), cb, mkSysRun(mkList(thTy(), tm, tp2), g2)), tApps(chanOKDef, s2, r, cl2, buf2), tArr(tEq(boolTy(), dc, mkBool(true)), tEq(boolTy(), cl2, mkBool(true))), tApps(mainAt, km, r, dc, tm), tApps(prodAt, kp2, s2, cl2, tp2)},
														[]proof.Term{tRefl(natTy(), k2), mkSysEq(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), vv("gp"), mkList(thTy(), tm, tp2), g2, eqTs, eqG), hch2, hdc2, hm, hpa2}))
												return introStepGoal(kSum, k2, cb, natAddLtR(kp2, kp, km, hlt), introOrAt(invParts(k2, cb), 1, hPost))
											})
									})
							})
						},
						1: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
								gl := resGoal(tC("CoreGo.SysConfig.ub"))
								return sp2(vv("before"), vv("after"), mkTh(vv("tid"), vv("s"), vv("l")), vv("g"), he, gl,
									func(_, hth, _, hg proof.Term) proof.Term {
										hm2 := tEqSubst(thTy(), tm, mkTh(vv("tid"), vv("s"), vv("l")), func(z proof.Term) proof.Term { return tApps(mainAt, km, r, dc, z) }, hm, tEqSymm(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), tm, hth))
										hst := tEqSubst(gTy(), vv("g"), gT, func(z proof.Term) proof.Term { return mkStep(p, vv("tid"), mkRunCfg(vv("s"), vv("l"), z), tC("CoreGo.Config.ub")) }, prems[0], hg)
										mn := tApps(mainStepAll, km, r, dc, s, cl, buf, cvc, vv("tid"), vv("s"), vv("l"), tC("CoreGo.Config.ub"), hch, hdc, hm2, hst)
										return unpackMainNext(mn, km, s, r, dc, cl, buf, cvc, tC("CoreGo.Config.ub"), gl, func(_, _, _, buf2, _, sx, lx, _, _, _, _, _, eqCfg proof.Term) proof.Term {
											return tFalseRec(gl, tApps(ubNeRunDef, sx, lx, mkGCh(mkCS1(cl, buf2, cvc), nat1), eqCfg))
										})
									},
									func(_, hth, _, hg proof.Term) proof.Term {
										hpr2 := tEqSubst(thTy(), tp, mkTh(vv("tid"), vv("s"), vv("l")), func(z proof.Term) proof.Term { return tApps(prodAt, kp, s, cl, z) }, hpr, tEqSymm(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), tp, hth))
										hst := tEqSubst(gTy(), vv("g"), gT, func(z proof.Term) proof.Term { return mkStep(p, vv("tid"), mkRunCfg(vv("s"), vv("l"), z), tC("CoreGo.Config.ub")) }, prems[0], hg)
										pn := tApps(prodStepAll, kp, s, r, cl, buf, cvc, vv("tid"), vv("s"), vv("l"), tC("CoreGo.Config.ub"), hch, hpr2, hst)
										return unpackProdNext(pn, vv("tid"), kp, s, r, cl, buf, cvc, tC("CoreGo.Config.ub"), gl, func(_, _, cl2, buf2, cvc2, _, sx, lx, _, _, _, _, _, eqCfg proof.Term) proof.Term {
											return tFalseRec(gl, tApps(ubNeRunDef, sx, lx, mkGCh(mkCS1(cl2, buf2, cvc2), nat1), eqCfg))
										})
									})
							})
						},
						2: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
							th1 := mkTh(vv("t1"), vv("s1"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("vc1"), vv("fs1")))
							th2 := mkTh(vv("t2"), vv("s2"), mkLoc(vv("lh2"), vv("ds2"), vv("pan2"), vv("vc2"), vv("fs2")))
							th1n := mkTh(vv("t1"), vv("s1p"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("syncVC"), vv("fs1")))
							th2n := mkTh(vv("t2"), vv("s2p"), mkLoc(vv("lh2p"), vv("ds2"), vv("pan2"), vv("syncVC"), vv("fs2")))
							cb := mkSysRun(mkCons(thTy(), th1n, mkCons(thTy(), th2n, vv("rest"))), vv("g"))
							return tLam("he", tEq(sysCfgTy(), mkSysRun(mkCons(thTy(), th1, mkCons(thTy(), th2, vv("rest"))), vv("g")), c1), func(he proof.Term) proof.Term {
								_, hg := sysRunInj(mkCons(thTy(), th1, mkCons(thTy(), th2, vv("rest"))), vv("g"), mkList(thTy(), tm, tp), gT, he)
								hcs := tEqSubst(gTy(), vv("g"), gT, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.ChanLookupEq"), tApp(tC("CoreGo.GlobalState.chans"), z), vv("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), nat0, mkBool(false), mkNil(chEntryTy()), vv("closeVC")))) }, prems[6], hg)
								return tFalseRec(resGoal(cb), tApps(killRendCh, cl, buf, cvc, vv("addr"), vv("closeVC"), hcs))
							})
						},
						3: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
							parent := mkTh(vv("tid"), vv("s"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs")))
							child := mkTh(vv("newTid"), tApp(tC("CoreGo.Func.body"), vv("fn")), mkLoc(vv("newH"), emptyDS, pNone, vv("childVC"), emptyFS))
							parentNext := mkTh(vv("tid"), vv("sp"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vcp"), vv("fs")))
							cb := mkSysRun(lApp(vv("before"), mkCons(thTy(), parentNext, mkCons(thTy(), child, vv("after")))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs")))
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))), c1), func(he proof.Term) proof.Term {
								gl := resGoal(cb)
								return sp2(vv("before"), vv("after"), parent, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")), he, gl,
									func(_, hth, _, _ proof.Term) proof.Term {
										hm2 := tEqSubst(thTy(), tm, parent, func(z proof.Term) proof.Term { return tApps(mainAt, km, r, dc, z) }, hm, tEqSymm(thTy(), parent, tm, hth))
										return tFalseRec(gl, tApps(mainNoGo, km, r, dc, vv("tid"), vv("s"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs")), vv("funcId"), vv("argEs"), vv("sp"), hm2, prems[0]))
									},
									func(_, hth, _, _ proof.Term) proof.Term {
										hpr2 := tEqSubst(thTy(), tp, parent, func(z proof.Term) proof.Term { return tApps(prodAt, kp, s, cl, z) }, hpr, tEqSymm(thTy(), parent, tp, hth))
										return tFalseRec(gl, tApps(prodNoGo, kp, s, cl, vv("tid"), vv("s"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs")), vv("funcId"), vv("argEs"), vv("sp"), hpr2, prems[0]))
									})
							})
						},
						4: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
							parent := mkTh(vv("tid"), vv("s"), vv("l"))
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
								gl := resGoal(tC("CoreGo.SysConfig.ub"))
								return sp2(vv("before"), vv("after"), parent, vv("g"), he, gl,
									func(_, hth, _, _ proof.Term) proof.Term {
										hm2 := tEqSubst(thTy(), tm, parent, func(z proof.Term) proof.Term { return tApps(mainAt, km, r, dc, z) }, hm, tEqSymm(thTy(), parent, tm, hth))
										return tFalseRec(gl, tApps(mainNoGo, km, r, dc, vv("tid"), vv("s"), vv("l"), vv("funcId"), vv("argEs"), vv("sp"), hm2, prems[0]))
									},
									func(_, hth, _, _ proof.Term) proof.Term {
										hpr2 := tEqSubst(thTy(), tp, parent, func(z proof.Term) proof.Term { return tApps(prodAt, kp, s, cl, z) }, hpr, tEqSymm(thTy(), parent, tp, hth))
										return tFalseRec(gl, tApps(prodNoGo, kp, s, cl, vv("tid"), vv("s"), vv("l"), vv("funcId"), vv("argEs"), vv("sp"), hpr2, prems[0]))
									})
							})
						},
						5: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
							parent := mkTh(vv("tid"), tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), emptyDS, pNone, vv("vc"), emptyFS))
							cb := mkSysRun(lApp(vv("before"), vv("after")), vv("g"))
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
								gl := resGoal(cb)
								return sp2(vv("before"), vv("after"), parent, vv("g"), he, gl,
									func(hb, hth, ha, hg proof.Term) proof.Term {
										hm2 := tEqSubst(thTy(), tm, parent, func(z proof.Term) proof.Term { return tApps(mainAt, km, r, dc, z) }, hm, tEqSymm(thTy(), parent, tm, hth))
										hDC := tApps(mainSkipDC, km, r, dc, vv("tid"), mkLoc(vv("lh"), emptyDS, pNone, vv("vc"), emptyFS), hm2)
										hCl := tApp(hdc, hDC)
										hTail := tAndR(tApps(chanBufDef, s, r, buf), tAnd(natLe(s, nat3), tArr(tEq(boolTy(), cl, mkBool(true)), tEq(natTy(), s, nat3))), hch)
										hS3 := tApp(tAndR(natLe(s, nat3), tArr(tEq(boolTy(), cl, mkBool(true)), tEq(natTy(), s, nat3)), hTail), hCl)
										hpr3 := tEqSubst(boolTy(), cl, mkBool(true), func(z proof.Term) proof.Term { return tApps(prodAt, kp, nat3, z, tp) },
											tEqSubst(natTy(), s, nat3, func(z proof.Term) proof.Term { return tApps(prodAt, kp, z, cl, tp) }, hpr, hS3), hCl)
										g3 := mkGCh(mkCS1(mkBool(true), buf, cvc), nat1)
										eqG := tEqTrans(gTy(), vv("g"), gT, g3, hg, tCong(boolTy(), gTy(), tLam("z", boolTy(), func(z proof.Term) proof.Term { return mkGCh(mkCS1(z, buf, cvc), nat1) }), cl, mkBool(true), hCl))
										eqTs := tEqTrans(ths, lApp(vv("before"), vv("after")), vv("after"), mkList(thTy(), tp),
											tCong(ths, ths, tLam("bb", ths, func(bb proof.Term) proof.Term { return lApp(bb, vv("after")) }), vv("before"), mkNil(thTy()), hb), ha)
										hOP := exIntro(onlyProdTys, onlyProdNms, func(u []proof.Term) proof.Term { return onlyProdBody(kp, cb, u) },
											[]proof.Term{buf, cvc, tp}, tAndI(tEq(sysCfgTy(), cb, mkSysRun(mkList(thTy(), tp), g3)), tApps(prodAt, kp, nat3, mkBool(true), tp), mkSysEq(lApp(vv("before"), vv("after")), vv("g"), mkList(thTy(), tp), g3, eqTs, eqG), hpr3))
										hkmPos := tApps(mainPos, km, r, dc, tm, hm)
										hlt := tEqSubst(natTy(), natAdd(nat0, kp), kp, func(z proof.Term) proof.Term { return natLt(z, kSum) }, natAddLtL(nat0, km, kp, hkmPos), tApp(natAddZeroL, kp))
										return introStepGoal(kSum, kp, cb, hlt, introOrAt(invParts(kp, cb), 3, hOP))
									},
									func(hb, hth, ha, hg proof.Term) proof.Term {
										hpr2 := tEqSubst(thTy(), tp, parent, func(z proof.Term) proof.Term { return tApps(prodAt, kp, s, cl, z) }, hpr, tEqSymm(thTy(), parent, tp, hth))
										hSC := tApps(prodSkipCL, kp, s, cl, vv("tid"), mkLoc(vv("lh"), emptyDS, pNone, vv("vc"), emptyFS), hpr2)
										hS3 := tAndL(tEq(natTy(), s, nat3), tEq(boolTy(), cl, mkBool(true)), hSC)
										hCl := tAndR(tEq(natTy(), s, nat3), tEq(boolTy(), cl, mkBool(true)), hSC)
										hch3 := tEqSubst(boolTy(), cl, mkBool(true), func(z proof.Term) proof.Term { return tApps(chanOKDef, nat3, r, z, buf) },
											tEqSubst(natTy(), s, nat3, func(z proof.Term) proof.Term { return tApps(chanOKDef, z, r, cl, buf) }, hch, hS3), hCl)
										g3 := mkGCh(mkCS1(mkBool(true), buf, cvc), nat1)
										eqG := tEqTrans(gTy(), vv("g"), gT, g3, hg, tCong(boolTy(), gTy(), tLam("z", boolTy(), func(z proof.Term) proof.Term { return mkGCh(mkCS1(z, buf, cvc), nat1) }), cl, mkBool(true), hCl))
										eqTs := tEqTrans(ths, lApp(vv("before"), vv("after")), lApp(mkList(thTy(), tm), vv("after")), mkList(thTy(), tm),
											tCong(ths, ths, tLam("bb", ths, func(bb proof.Term) proof.Term { return lApp(bb, vv("after")) }), vv("before"), mkList(thTy(), tm), hb),
											tCong(ths, ths, tLam("aa", ths, func(aa proof.Term) proof.Term { return mkCons(thTy(), tm, aa) }), vv("after"), mkNil(thTy()), ha))
										hOM := exIntro(onlyMainTys, onlyMainNms, func(u []proof.Term) proof.Term { return onlyMainBody(km, cb, u) },
											[]proof.Term{r, dc, buf, cvc, tm}, andIntro([]proof.Term{tEq(sysCfgTy(), cb, mkSysRun(mkList(thTy(), tm), g3)), tApps(chanOKDef, nat3, r, mkBool(true), buf), tApps(mainAt, km, r, dc, tm)},
												[]proof.Term{mkSysEq(lApp(vv("before"), vv("after")), vv("g"), mkList(thTy(), tm), g3, eqTs, eqG), hch3, hm}))
										hkpPos := tApps(prodPos, kp, s, cl, tp, hpr)
										hlt := tEqSubst(natTy(), natAdd(km, nat0), km, func(z proof.Term) proof.Term { return natLt(z, kSum) }, natAddLtR(nat0, kp, km, hkpPos), tApp(natAddZeroR, km))
										return introStepGoal(kSum, km, cb, hlt, introOrAt(invParts(km, cb), 2, hOM))
									})
							})
						},
						6: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
							cb := mkSysRun(lApp(vv("before"), vv("after")), vv("gp"))
							rc := tApps(tC("CoreGo.Config.returned"), vv("rv"), vv("gp"))
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
								gl := resGoal(cb)
								return sp2(vv("before"), vv("after"), mkTh(vv("tid"), vv("s"), vv("l")), vv("g"), he, gl,
									func(_, hth, _, hg proof.Term) proof.Term {
										hm2 := tEqSubst(thTy(), tm, mkTh(vv("tid"), vv("s"), vv("l")), func(z proof.Term) proof.Term { return tApps(mainAt, km, r, dc, z) }, hm, tEqSymm(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), tm, hth))
										hst := tEqSubst(gTy(), vv("g"), gT, func(z proof.Term) proof.Term { return mkStep(p, vv("tid"), mkRunCfg(vv("s"), vv("l"), z), rc) }, prems[0], hg)
										mn := tApps(mainStepAll, km, r, dc, s, cl, buf, cvc, vv("tid"), vv("s"), vv("l"), rc, hch, hdc, hm2, hst)
										return unpackMainNext(mn, km, s, r, dc, cl, buf, cvc, rc, gl, func(_, _, _, buf2, _, sx, lx, _, _, _, _, _, eqCfg proof.Term) proof.Term {
											return tFalseRec(gl, tApps(retNeRunDef, vv("rv"), vv("gp"), sx, lx, mkGCh(mkCS1(cl, buf2, cvc), nat1), eqCfg))
										})
									},
									func(_, hth, _, hg proof.Term) proof.Term {
										hpr2 := tEqSubst(thTy(), tp, mkTh(vv("tid"), vv("s"), vv("l")), func(z proof.Term) proof.Term { return tApps(prodAt, kp, s, cl, z) }, hpr, tEqSymm(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), tp, hth))
										hst := tEqSubst(gTy(), vv("g"), gT, func(z proof.Term) proof.Term { return mkStep(p, vv("tid"), mkRunCfg(vv("s"), vv("l"), z), rc) }, prems[0], hg)
										pn := tApps(prodStepAll, kp, s, r, cl, buf, cvc, vv("tid"), vv("s"), vv("l"), rc, hch, hpr2, hst)
										return unpackProdNext(pn, vv("tid"), kp, s, r, cl, buf, cvc, rc, gl, func(_, _, cl2, buf2, cvc2, _, sx, lx, _, _, _, _, _, eqCfg proof.Term) proof.Term {
											return tFalseRec(gl, tApps(retNeRunDef, vv("rv"), vv("gp"), sx, lx, mkGCh(mkCS1(cl2, buf2, cvc2), nat1), eqCfg))
										})
									})
							})
						},
						7: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
							pc := tApps(tC("CoreGo.Config.panicked"), vv("pv"), vv("gp"))
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
								gl := resGoal(tApps(tC("CoreGo.SysConfig.panicked"), vv("pv"), vv("gp")))
								return sp2(vv("before"), vv("after"), mkTh(vv("tid"), vv("s"), vv("l")), vv("g"), he, gl,
									func(_, hth, _, hg proof.Term) proof.Term {
										hm2 := tEqSubst(thTy(), tm, mkTh(vv("tid"), vv("s"), vv("l")), func(z proof.Term) proof.Term { return tApps(mainAt, km, r, dc, z) }, hm, tEqSymm(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), tm, hth))
										hst := tEqSubst(gTy(), vv("g"), gT, func(z proof.Term) proof.Term { return mkStep(p, vv("tid"), mkRunCfg(vv("s"), vv("l"), z), pc) }, prems[0], hg)
										mn := tApps(mainStepAll, km, r, dc, s, cl, buf, cvc, vv("tid"), vv("s"), vv("l"), pc, hch, hdc, hm2, hst)
										return unpackMainNext(mn, km, s, r, dc, cl, buf, cvc, pc, gl, func(_, _, _, buf2, _, sx, lx, _, _, _, _, _, eqCfg proof.Term) proof.Term {
											return tFalseRec(gl, tApps(panNeRunDef, vv("pv"), vv("gp"), sx, lx, mkGCh(mkCS1(cl, buf2, cvc), nat1), eqCfg))
										})
									},
									func(_, hth, _, hg proof.Term) proof.Term {
										hpr2 := tEqSubst(thTy(), tp, mkTh(vv("tid"), vv("s"), vv("l")), func(z proof.Term) proof.Term { return tApps(prodAt, kp, s, cl, z) }, hpr, tEqSymm(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), tp, hth))
										hst := tEqSubst(gTy(), vv("g"), gT, func(z proof.Term) proof.Term { return mkStep(p, vv("tid"), mkRunCfg(vv("s"), vv("l"), z), pc) }, prems[0], hg)
										pn := tApps(prodStepAll, kp, s, r, cl, buf, cvc, vv("tid"), vv("s"), vv("l"), pc, hch, hpr2, hst)
										return unpackProdNext(pn, vv("tid"), kp, s, r, cl, buf, cvc, pc, gl, func(_, _, cl2, buf2, cvc2, _, sx, lx, _, _, _, _, _, eqCfg proof.Term) proof.Term {
											return tFalseRec(gl, tApps(panNeRunDef, vv("pv"), vv("gp"), sx, lx, mkGCh(mkCS1(cl2, buf2, cvc2), nat1), eqCfg))
										})
									})
							})
						},
						8: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
							return tLam("he", tEq(sysCfgTy(), mkSysRun(mkNil(thTy()), vv("g")), c1), func(he proof.Term) proof.Term {
								hts, _ := sysRunInj(mkNil(thTy()), vv("g"), mkList(thTy(), tm, tp), gT, he)
								return tFalseRec(resGoal(tApp(tC("CoreGo.SysConfig.terminated"), vv("g"))), tApps(listNilNeCons, tm, mkList(thTy(), tp), hts))
							})
						},
					}
					res := tApps(tBuildSysStepRec(mot, wrapSysHandlers(handlers), p, c1, v("c2"), hs), tRefl(progTy(), p), tRefl(sysCfgTy(), c1))
					return tEqSubst(natTy(), kSum, v("k"), func(z proof.Term) proof.Term { return stepGoal(z, v("c2")) }, res, tEqSymm(natTy(), v("k"), kSum, eqK))
				})
			})
		}))

	// P.onlyMain_preserves, P.onlyProd_preserves, P.empty_preserves, P.term_preserves, P.step_preserves
	unpack1 := func(before, after, th, g, tm, gT, he proof.Term) ([]proof.Term, proof.Term) {
		hts, hg := sysRunInj(lApp(before, mkCons(thTy(), th, after)), g, mkList(thTy(), tm), gT, he)
		return andElim([]proof.Term{tEq(ths, before, mkNil(thTy())), tEq(thTy(), th, tm), tEq(ths, after, mkNil(thTy()))}, tApps(split1, before, th, after, tm, hts)), hg
	}
	onlyMainPreserves := e.def("P.onlyMain_preserves",
		tPis([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(onlyMainAt, v("k"), v("c")), tArr(tApps(tC("CoreGo.SysStep"), p, v("c"), v("c2")), stepGoal(v("k"), v("c2"))))
		}),
		tLams([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{tApps(onlyMainAt, v("k"), v("c")), tApps(tC("CoreGo.SysStep"), p, v("c"), v("c2"))}, func(hp []proof.Term) proof.Term {
				goal := stepGoal(v("k"), v("c2"))
				return exElimH(onlyMainTys, onlyMainNms, func(w []proof.Term) proof.Term { return onlyMainBody(v("k"), v("c"), w) }, hp[0], goal, func(w []proof.Term, hw proof.Term) proof.Term {
					r, dc, buf, cvc, tm := w[0], w[1], w[2], w[3], w[4]
					gT := mkGCh(mkCS1(mkBool(true), buf, cvc), nat1)
					c1 := mkSysRun(mkList(thTy(), tm), gT)
					ps := andElim([]proof.Term{tEq(sysCfgTy(), v("c"), c1), tApps(chanOKDef, nat3, r, mkBool(true), buf), tApps(mainAt, v("k"), r, dc, tm)}, hw)
					eqC, hch, hm := ps[0], ps[1], ps[2]
					hdc := tLam("_", tEq(boolTy(), dc, mkBool(true)), func(proof.Term) proof.Term { return tRefl(boolTy(), mkBool(true)) })
					hs := tEqSubst(sysCfgTy(), v("c"), c1, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.SysStep"), p, z, v("c2")) }, hp[1], eqC)
					mot := tLam("px", progTy(), func(px proof.Term) proof.Term {
						return tLam("ca", sysCfgTy(), func(ca proof.Term) proof.Term {
							return tLam("cb", sysCfgTy(), func(cb proof.Term) proof.Term {
								return tLam("_", tApps(tC("CoreGo.SysStep"), px, ca, cb), func(proof.Term) proof.Term {
									return tArr(tEq(progTy(), px, p), tArr(tEq(sysCfgTy(), ca, c1), stepGoal(v("k"), cb)))
								})
							})
						})
					})
					handlers := map[int]func(vv func(string) proof.Term, prems []proof.Term) proof.Term{
						0: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
							cb := mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), vv("gp"))
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
								gl := stepGoal(v("k"), cb)
								sp, hg := unpack1(vv("before"), vv("after"), mkTh(vv("tid"), vv("s"), vv("l")), vv("g"), tm, gT, he)
								hm2 := tEqSubst(thTy(), tm, mkTh(vv("tid"), vv("s"), vv("l")), func(z proof.Term) proof.Term { return tApps(mainAt, v("k"), r, dc, z) }, hm, tEqSymm(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), tm, sp[1]))
								eqTid := tApps(mainTid0, v("k"), r, dc, mkTh(vv("tid"), vv("s"), vv("l")), hm2)
								hst := tEqSubst(gTy(), vv("g"), gT, func(z proof.Term) proof.Term { return mkStep(p, vv("tid"), mkRunCfg(vv("s"), vv("l"), z), mkRunCfg(vv("sp"), vv("lp"), vv("gp"))) }, prems[0], hg)
								mn := tApps(mainStepAll, v("k"), r, dc, nat3, mkBool(true), buf, cvc, vv("tid"), vv("s"), vv("l"), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), hch, hdc, hm2, hst)
								return unpackMainNext(mn, v("k"), nat3, r, dc, mkBool(true), buf, cvc, mkRunCfg(vv("sp"), vv("lp"), vv("gp")), gl,
									func(km2, r2, dc2, buf2, tm2, sx, lx, hlt, hch2, _, hma2, eqTh, eqCfg proof.Term) proof.Term {
										g2 := mkGCh(mkCS1(mkBool(true), buf2, cvc), nat1)
										eqS := tCong(cfgTy(), stmtTy(), tApp(cfgGetS, vv("sp")), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), mkRunCfg(sx, lx, g2), eqCfg)
										eqL := tCong(cfgTy(), locTy(), tApp(cfgGetL, vv("lp")), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), mkRunCfg(sx, lx, g2), eqCfg)
										eqG := tCong(cfgTy(), gTy(), tApp(cfgGetG, vv("gp")), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), mkRunCfg(sx, lx, g2), eqCfg)
										eqThM := tEqTrans(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), mkTh(nat0, sx, lx), tm2, mkThEq(vv("tid"), vv("sp"), vv("lp"), nat0, sx, lx, eqTid, eqS, eqL), tEqSymm(thTy(), tm2, mkTh(nat0, sx, lx), eqTh))
										eqTs := tEqTrans(ths, lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), mkList(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp"))), mkList(thTy(), tm2),
											tEqTrans(ths, lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after")), mkList(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp"))),
												tCong(ths, ths, tLam("bb", ths, func(bb proof.Term) proof.Term { return lApp(bb, mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))) }), vv("before"), mkNil(thTy()), sp[0]),
												tCong(ths, ths, tLam("aa", ths, func(aa proof.Term) proof.Term { return mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), aa) }), vv("after"), mkNil(thTy()), sp[2])),
											tCong(thTy(), ths, tLam("tx", thTy(), func(tx proof.Term) proof.Term { return mkList(thTy(), tx) }), mkTh(vv("tid"), vv("sp"), vv("lp")), tm2, eqThM))
										hOM := exIntro(onlyMainTys, onlyMainNms, func(u []proof.Term) proof.Term { return onlyMainBody(km2, cb, u) },
											[]proof.Term{r2, dc2, buf2, cvc, tm2}, andIntro([]proof.Term{tEq(sysCfgTy(), cb, mkSysRun(mkList(thTy(), tm2), g2)), tApps(chanOKDef, nat3, r2, mkBool(true), buf2), tApps(mainAt, km2, r2, dc2, tm2)},
												[]proof.Term{mkSysEq(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), vv("gp"), mkList(thTy(), tm2), g2, eqTs, eqG), hch2, hma2}))
										return introStepGoal(v("k"), km2, cb, hlt, introOrAt(invParts(km2, cb), 2, hOM))
									})
							})
						},
						1: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
								gl := stepGoal(v("k"), tC("CoreGo.SysConfig.ub"))
								sp, hg := unpack1(vv("before"), vv("after"), mkTh(vv("tid"), vv("s"), vv("l")), vv("g"), tm, gT, he)
								hm2 := tEqSubst(thTy(), tm, mkTh(vv("tid"), vv("s"), vv("l")), func(z proof.Term) proof.Term { return tApps(mainAt, v("k"), r, dc, z) }, hm, tEqSymm(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), tm, sp[1]))
								hst := tEqSubst(gTy(), vv("g"), gT, func(z proof.Term) proof.Term { return mkStep(p, vv("tid"), mkRunCfg(vv("s"), vv("l"), z), tC("CoreGo.Config.ub")) }, prems[0], hg)
								mn := tApps(mainStepAll, v("k"), r, dc, nat3, mkBool(true), buf, cvc, vv("tid"), vv("s"), vv("l"), tC("CoreGo.Config.ub"), hch, hdc, hm2, hst)
								return unpackMainNext(mn, v("k"), nat3, r, dc, mkBool(true), buf, cvc, tC("CoreGo.Config.ub"), gl, func(_, _, _, buf2, _, sx, lx, _, _, _, _, _, eqCfg proof.Term) proof.Term {
									return tFalseRec(gl, tApps(ubNeRunDef, sx, lx, mkGCh(mkCS1(mkBool(true), buf2, cvc), nat1), eqCfg))
								})
							})
						},
						2: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
							th1 := mkTh(vv("t1"), vv("s1"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("vc1"), vv("fs1")))
							th2 := mkTh(vv("t2"), vv("s2"), mkLoc(vv("lh2"), vv("ds2"), vv("pan2"), vv("vc2"), vv("fs2")))
							th1n := mkTh(vv("t1"), vv("s1p"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("syncVC"), vv("fs1")))
							th2n := mkTh(vv("t2"), vv("s2p"), mkLoc(vv("lh2p"), vv("ds2"), vv("pan2"), vv("syncVC"), vv("fs2")))
							return tLam("he", tEq(sysCfgTy(), mkSysRun(mkCons(thTy(), th1, mkCons(thTy(), th2, vv("rest"))), vv("g")), c1), func(he proof.Term) proof.Term {
								hts, _ := sysRunInj(mkCons(thTy(), th1, mkCons(thTy(), th2, vv("rest"))), vv("g"), mkList(thTy(), tm), gT, he)
								htl := tAndR(tEq(thTy(), th1, tm), tEq(ths, mkCons(thTy(), th2, vv("rest")), mkNil(thTy())), tApps(consInj, th1, tm, mkCons(thTy(), th2, vv("rest")), mkNil(thTy()), hts))
								return tFalseRec(stepGoal(v("k"), mkSysRun(mkCons(thTy(), th1n, mkCons(thTy(), th2n, vv("rest"))), vv("g"))), tApps(listNilNeCons, th2, vv("rest"), tEqSymm(ths, mkCons(thTy(), th2, vv("rest")), mkNil(thTy()), htl)))
							})
						},
						3: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
							parent := mkTh(vv("tid"), vv("s"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs")))
							child := mkTh(vv("newTid"), tApp(tC("CoreGo.Func.body"), vv("fn")), mkLoc(vv("newH"), emptyDS, pNone, vv("childVC"), emptyFS))
							parentNext := mkTh(vv("tid"), vv("sp"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vcp"), vv("fs")))
							cb := mkSysRun(lApp(vv("before"), mkCons(thTy(), parentNext, mkCons(thTy(), child, vv("after")))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs")))
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))), c1), func(he proof.Term) proof.Term {
								sp, _ := unpack1(vv("before"), vv("after"), parent, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")), tm, gT, he)
								hm2 := tEqSubst(thTy(), tm, parent, func(z proof.Term) proof.Term { return tApps(mainAt, v("k"), r, dc, z) }, hm, tEqSymm(thTy(), parent, tm, sp[1]))
								return tFalseRec(stepGoal(v("k"), cb), tApps(mainNoGo, v("k"), r, dc, vv("tid"), vv("s"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs")), vv("funcId"), vv("argEs"), vv("sp"), hm2, prems[0]))
							})
						},
						4: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
							parent := mkTh(vv("tid"), vv("s"), vv("l"))
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
								sp, _ := unpack1(vv("before"), vv("after"), parent, vv("g"), tm, gT, he)
								hm2 := tEqSubst(thTy(), tm, parent, func(z proof.Term) proof.Term { return tApps(mainAt, v("k"), r, dc, z) }, hm, tEqSymm(thTy(), parent, tm, sp[1]))
								return tFalseRec(stepGoal(v("k"), tC("CoreGo.SysConfig.ub")), tApps(mainNoGo, v("k"), r, dc, vv("tid"), vv("s"), vv("l"), vv("funcId"), vv("argEs"), vv("sp"), hm2, prems[0]))
							})
						},
						5: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
							parent := mkTh(vv("tid"), tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), emptyDS, pNone, vv("vc"), emptyFS))
							cb := mkSysRun(lApp(vv("before"), vv("after")), vv("g"))
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
								sp, _ := unpack1(vv("before"), vv("after"), parent, vv("g"), tm, gT, he)
								eqTs := tEqTrans(ths, lApp(vv("before"), vv("after")), vv("after"), mkNil(thTy()),
									tCong(ths, ths, tLam("bb", ths, func(bb proof.Term) proof.Term { return lApp(bb, vv("after")) }), vv("before"), mkNil(thTy()), sp[0]), sp[2])
								hE := tExI(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return tEq(sysCfgTy(), cb, mkSysRun(mkNil(thTy()), gx)) }), vv("g"), tCong(ths, sysCfgTy(), tLam("z", ths, func(z proof.Term) proof.Term { return mkSysRun(z, vv("g")) }), lApp(vv("before"), vv("after")), mkNil(thTy()), eqTs))
								// Need 1 < k (since main done rank is 2!)
								hmSkip := tEqSubst(thTy(), tm, parent, func(z proof.Term) proof.Term { return tApps(mainAt, v("k"), r, dc, z) }, hm, tEqSymm(thTy(), parent, tm, sp[1]))
								_ = hmSkip
								// Prove P.main_skip_ge2 inline below via elimOrChain!
								hGe2 := elimOrNamed(mainOrTree, hmSkip, natLt(nat1, v("k")), func(i int, hi proof.Term) proof.Term {
									nd := mainNodes[i]
									ps := andElim([]proof.Term{tEq(natTy(), v("k"), rewriteBVs(mkNat(nd.rank))), tEq(natTy(), r, rewriteBVs(mkNat(nd.recvd))), tEq(boolTy(), dc, mkBool(nd.doneCl)), tApp(mainPreds[i], parent)}, hi)
									return tEqSubst(natTy(), rewriteBVs(mkNat(nd.rank)), v("k"), func(z proof.Term) proof.Term { return natLt(nat1, z) }, natLtConcrete(1, nd.rank), tEqSymm(natTy(), v("k"), rewriteBVs(mkNat(nd.rank)), ps[0]))
								}, v("k"), r, dc, parent)
								return introStepGoal(v("k"), nat1, cb, hGe2, introOrAt(invParts(nat1, cb), 4, tAndI(tEq(natTy(), nat1, nat1), tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return tEq(sysCfgTy(), cb, mkSysRun(mkNil(thTy()), gx)) })), tRefl(natTy(), nat1), hE)))
							})
						},
						6: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
							cb := mkSysRun(lApp(vv("before"), vv("after")), vv("gp"))
							rc := tApps(tC("CoreGo.Config.returned"), vv("rv"), vv("gp"))
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
								gl := stepGoal(v("k"), cb)
								sp, hg := unpack1(vv("before"), vv("after"), mkTh(vv("tid"), vv("s"), vv("l")), vv("g"), tm, gT, he)
								hm2 := tEqSubst(thTy(), tm, mkTh(vv("tid"), vv("s"), vv("l")), func(z proof.Term) proof.Term { return tApps(mainAt, v("k"), r, dc, z) }, hm, tEqSymm(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), tm, sp[1]))
								hst := tEqSubst(gTy(), vv("g"), gT, func(z proof.Term) proof.Term { return mkStep(p, vv("tid"), mkRunCfg(vv("s"), vv("l"), z), rc) }, prems[0], hg)
								mn := tApps(mainStepAll, v("k"), r, dc, nat3, mkBool(true), buf, cvc, vv("tid"), vv("s"), vv("l"), rc, hch, hdc, hm2, hst)
								return unpackMainNext(mn, v("k"), nat3, r, dc, mkBool(true), buf, cvc, rc, gl, func(_, _, _, buf2, _, sx, lx, _, _, _, _, _, eqCfg proof.Term) proof.Term {
									return tFalseRec(gl, tApps(retNeRunDef, vv("rv"), vv("gp"), sx, lx, mkGCh(mkCS1(mkBool(true), buf2, cvc), nat1), eqCfg))
								})
							})
						},
						7: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
							pc := tApps(tC("CoreGo.Config.panicked"), vv("pv"), vv("gp"))
							return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term {
								gl := stepGoal(v("k"), tApps(tC("CoreGo.SysConfig.panicked"), vv("pv"), vv("gp")))
								sp, hg := unpack1(vv("before"), vv("after"), mkTh(vv("tid"), vv("s"), vv("l")), vv("g"), tm, gT, he)
								hm2 := tEqSubst(thTy(), tm, mkTh(vv("tid"), vv("s"), vv("l")), func(z proof.Term) proof.Term { return tApps(mainAt, v("k"), r, dc, z) }, hm, tEqSymm(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), tm, sp[1]))
								hst := tEqSubst(gTy(), vv("g"), gT, func(z proof.Term) proof.Term { return mkStep(p, vv("tid"), mkRunCfg(vv("s"), vv("l"), z), pc) }, prems[0], hg)
								mn := tApps(mainStepAll, v("k"), r, dc, nat3, mkBool(true), buf, cvc, vv("tid"), vv("s"), vv("l"), pc, hch, hdc, hm2, hst)
								return unpackMainNext(mn, v("k"), nat3, r, dc, mkBool(true), buf, cvc, pc, gl, func(_, _, _, buf2, _, sx, lx, _, _, _, _, _, eqCfg proof.Term) proof.Term {
									return tFalseRec(gl, tApps(panNeRunDef, vv("pv"), vv("gp"), sx, lx, mkGCh(mkCS1(mkBool(true), buf2, cvc), nat1), eqCfg))
								})
							})
						},
						8: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
							return tLam("he", tEq(sysCfgTy(), mkSysRun(mkNil(thTy()), vv("g")), c1), func(he proof.Term) proof.Term {
								hts, _ := sysRunInj(mkNil(thTy()), vv("g"), mkList(thTy(), tm), gT, he)
								return tFalseRec(stepGoal(v("k"), tApp(tC("CoreGo.SysConfig.terminated"), vv("g"))), tApps(listNilNeCons, tm, mkNil(thTy()), hts))
							})
						},
					}
					return tApps(tBuildSysStepRec(mot, wrapSysHandlers(handlers), p, c1, v("c2"), hs), tRefl(progTy(), p), tRefl(sysCfgTy(), c1))
				})
			})
		}))
	onlyProdPreserves := e.def("P.onlyProd_preserves",
		tPis([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(onlyProdAt, v("k"), v("c")), tArr(tApps(tC("CoreGo.SysStep"), p, v("c"), v("c2")), stepGoal(v("k"), v("c2"))))
		}),
		tLams([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{tApps(onlyProdAt, v("k"), v("c")), tApps(tC("CoreGo.SysStep"), p, v("c"), v("c2"))}, func(hp []proof.Term) proof.Term {
				goal := stepGoal(v("k"), v("c2"))
				return exElimH(onlyProdTys, onlyProdNms, func(w []proof.Term) proof.Term { return onlyProdBody(v("k"), v("c"), w) }, hp[0], goal, func(w []proof.Term, hw proof.Term) proof.Term {
					buf, cvc, tp := w[0], w[1], w[2]
					gT := mkGCh(mkCS1(mkBool(true), buf, cvc), nat1)
					c1 := mkSysRun(mkList(thTy(), tp), gT)
					eqC := tAndL(tEq(sysCfgTy(), v("c"), c1), tApps(prodAt, v("k"), nat3, mkBool(true), tp), hw)
					hpr := tAndR(tEq(sysCfgTy(), v("c"), c1), tApps(prodAt, v("k"), nat3, mkBool(true), tp), hw)
					// In OnlyProdAt, prod has s=3, cl=true, so it is ONLY at skip! (or any step is impossible except doneSkip)
					// Build a tiny ChanOK 3 3 true buf witness (actually wait: buf might be non-empty, so we use P.prod_only_step directly!)
					hs := tEqSubst(sysCfgTy(), v("c"), c1, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.SysStep"), p, z, v("c2")) }, hp[1], eqC)
					// Prove P.prod_cl_is_skip : ∀ k s tp, ProdAt k s true tp -> k = 2 ∧ ∃ tid vc, tp = (tid, skip, loc(lh_end, vc, []))
					prodClSkip := func(hprX, gl proof.Term, kFn func(eqK, tid, vc, eqTp proof.Term) proof.Term) proof.Term {
						return elimOrNamed(prodOrTree, hprX, gl, func(i int, hi proof.Term) proof.Term {
							nd := prodNodes[i]
							ps := andElim([]proof.Term{tEq(natTy(), v("k"), rewriteBVs(mkNat(nd.rank))), tEq(natTy(), nat3, rewriteBVs(mkNat(nd.sent))), tEq(boolTy(), mkBool(true), mkBool(nd.closed)), tApp(prodPreds[i], tp)}, hi)
							if !nd.closed {
								return tFalseRec(gl, boolFT(tEqSymm(boolTy(), mkBool(true), mkBool(false), ps[2])))
							}
							stT := internStmt(nd.stmt)
							lhT := intern("lh", heapTy(), buildLHWithFree10(nd.lh, false, proof.Term{}))
							return tExRec(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), tp, mkTh(tx, stT, mkLocFree(lhT, vx, emptyFS))) })) }), gl,
								tLam("tx", natTy(), func(tx proof.Term) proof.Term {
									return tLam("ht", tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), tp, mkTh(tx, stT, mkLocFree(lhT, vx, emptyFS))) })), func(ht proof.Term) proof.Term {
										return tExRec(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), tp, mkTh(tx, stT, mkLocFree(lhT, vx, emptyFS))) }), gl,
											tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
												return tLam("he", tEq(thTy(), tp, mkTh(tx, stT, mkLocFree(lhT, vx, emptyFS))), func(he proof.Term) proof.Term {
													// nd.closed == true means nd is the UNIQUE skip node of prod (rank 2)!
													if hd, _ := tUnfold(nd.stmt); func() string { nm, _ := tConstName(hd); return nm }() != "CoreGo.Stmt.skip" {
														panic("unexpected closed non-skip prod node!")
													}
													return kFn(ps[0], tx, vx, he)
												})
											}), ht)
									})
								}), ps[3])
						}, v("k"), nat3, mkBool(true), tp)
					}
					return prodClSkip(hpr, goal, func(eqK, tidT, vcT, eqTp proof.Term) proof.Term {
						lhEnd := intern("lh", heapTy(), buildLHWithFree10(prodNodes[len(prodNodes)-1].lh, false, proof.Term{}))
						_ = lhEnd
						thEnd := mkTh(tidT, tC("CoreGo.Stmt.skip"), mkLocFree(intern("lh", heapTy(), buildLHWithFree10(prodNodes[len(prodNodes)-1].lh, false, proof.Term{})), vcT, emptyFS))
						_ = thEnd
						// Use exact prodNodes skip node via eqTp!
						skipNode := prodNodes[0]
						for _, pn := range prodNodes {
							if pn.closed {
								if hd, _ := tUnfold(pn.stmt); func() string { nm, _ := tConstName(hd); return nm }() == "CoreGo.Stmt.skip" {
									skipNode = pn
									break
								}
							}
						}
						lhSk := intern("lh", heapTy(), buildLHWithFree10(skipNode.lh, false, proof.Term{}))
						thSk := mkTh(tidT, tC("CoreGo.Stmt.skip"), mkLocFree(lhSk, vcT, emptyFS))
						c1Sk := mkSysRun(mkList(thTy(), thSk), gT)
						hsSk := tEqSubst(sysCfgTy(), c1, c1Sk, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.SysStep"), p, z, v("c2")) }, hs, tCong(thTy(), sysCfgTy(), tLam("tx", thTy(), func(tx proof.Term) proof.Term { return mkSysRun(mkList(thTy(), tx), gT) }), tp, thSk, eqTp))
						mot := tLam("px", progTy(), func(px proof.Term) proof.Term {
							return tLam("ca", sysCfgTy(), func(ca proof.Term) proof.Term {
								return tLam("cb", sysCfgTy(), func(cb proof.Term) proof.Term {
									return tLam("_", tApps(tC("CoreGo.SysStep"), px, ca, cb), func(proof.Term) proof.Term {
										return tArr(tEq(progTy(), px, p), tArr(tEq(sysCfgTy(), ca, c1Sk), stepGoal(v("k"), cb)))
									})
								})
							})
						})
						noStepSkip := func(vv func(string) proof.Term, hst, he, gl proof.Term) proof.Term {
							sp, hg := unpack1(vv("before"), vv("after"), mkTh(vv("tid"), vv("s"), vv("l")), vv("g"), thSk, gT, he)
							te := andElim([]proof.Term{tEq(natTy(), vv("tid"), tidT), tEq(stmtTy(), vv("s"), tC("CoreGo.Stmt.skip")), tEq(locTy(), vv("l"), mkLocFree(lhSk, vcT, emptyFS))}, tApps(tC("T.thread_inj"), vv("tid"), tidT, vv("s"), tC("CoreGo.Stmt.skip"), vv("l"), mkLocFree(lhSk, vcT, emptyFS), sp[1]))
							hbad := tEqSubst(stmtTy(), vv("s"), tC("CoreGo.Stmt.skip"), func(z proof.Term) proof.Term { return mkStep(p, vv("tid"), mkRunCfg(z, vv("l"), vv("g")), tC("CoreGo.Config.ub")) }, hst, te[1])
							_ = hbad; _ = hg
							return tFalseRec(gl, tApps(tC("P.inv_skip"), p, vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), hbad))
						}
						_ = noStepSkip
						handlers := map[int]func(vv func(string) proof.Term, prems []proof.Term) proof.Term{
							0: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
								cb := mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), vv("gp"))
								return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1Sk), func(he proof.Term) proof.Term {
									sp, _ := unpack1(vv("before"), vv("after"), mkTh(vv("tid"), vv("s"), vv("l")), vv("g"), thSk, gT, he)
									te := andElim([]proof.Term{tEq(natTy(), vv("tid"), tidT), tEq(stmtTy(), vv("s"), tC("CoreGo.Stmt.skip")), tEq(locTy(), vv("l"), mkLocFree(lhSk, vcT, emptyFS))}, tApps(tC("T.thread_inj"), vv("tid"), tidT, vv("s"), tC("CoreGo.Stmt.skip"), vv("l"), mkLocFree(lhSk, vcT, emptyFS), sp[1]))
									return tFalseRec(stepGoal(v("k"), cb), tApps(tC("P.inv_skip"), p, vv("tid"), vv("l"), vv("g"), mkRunCfg(vv("sp"), vv("lp"), vv("gp")), tEqSubst(stmtTy(), vv("s"), tC("CoreGo.Stmt.skip"), func(z proof.Term) proof.Term { return mkStep(p, vv("tid"), mkRunCfg(z, vv("l"), vv("g")), mkRunCfg(vv("sp"), vv("lp"), vv("gp"))) }, prems[0], te[1])))
								})
							},
							1: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
								return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1Sk), func(he proof.Term) proof.Term {
									return noStepSkip(vv, prems[0], he, stepGoal(v("k"), tC("CoreGo.SysConfig.ub")))
								})
							},
							2: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
								th1 := mkTh(vv("t1"), vv("s1"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("vc1"), vv("fs1")))
								th2 := mkTh(vv("t2"), vv("s2"), mkLoc(vv("lh2"), vv("ds2"), vv("pan2"), vv("vc2"), vv("fs2")))
								th1n := mkTh(vv("t1"), vv("s1p"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("syncVC"), vv("fs1")))
								th2n := mkTh(vv("t2"), vv("s2p"), mkLoc(vv("lh2p"), vv("ds2"), vv("pan2"), vv("syncVC"), vv("fs2")))
								return tLam("he", tEq(sysCfgTy(), mkSysRun(mkCons(thTy(), th1, mkCons(thTy(), th2, vv("rest"))), vv("g")), c1Sk), func(he proof.Term) proof.Term {
									hts, _ := sysRunInj(mkCons(thTy(), th1, mkCons(thTy(), th2, vv("rest"))), vv("g"), mkList(thTy(), thSk), gT, he)
									htl := tAndR(tEq(thTy(), th1, thSk), tEq(ths, mkCons(thTy(), th2, vv("rest")), mkNil(thTy())), tApps(consInj, th1, thSk, mkCons(thTy(), th2, vv("rest")), mkNil(thTy()), hts))
									return tFalseRec(stepGoal(v("k"), mkSysRun(mkCons(thTy(), th1n, mkCons(thTy(), th2n, vv("rest"))), vv("g"))), tApps(listNilNeCons, th2, vv("rest"), tEqSymm(ths, mkCons(thTy(), th2, vv("rest")), mkNil(thTy()), htl)))
								})
							},
							3: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
								parent := mkTh(vv("tid"), vv("s"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs")))
								child := mkTh(vv("newTid"), tApp(tC("CoreGo.Func.body"), vv("fn")), mkLoc(vv("newH"), emptyDS, pNone, vv("childVC"), emptyFS))
								parentNext := mkTh(vv("tid"), vv("sp"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vcp"), vv("fs")))
								cb := mkSysRun(lApp(vv("before"), mkCons(thTy(), parentNext, mkCons(thTy(), child, vv("after")))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs")))
								return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))), c1Sk), func(he proof.Term) proof.Term {
									sp, _ := unpack1(vv("before"), vv("after"), parent, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")), thSk, gT, he)
									te := andElim([]proof.Term{tEq(natTy(), vv("tid"), tidT), tEq(stmtTy(), vv("s"), tC("CoreGo.Stmt.skip")), tEq(locTy(), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs")), mkLocFree(lhSk, vcT, emptyFS))}, tApps(tC("T.thread_inj"), vv("tid"), tidT, vv("s"), tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs")), mkLocFree(lhSk, vcT, emptyFS), sp[1]))
									return tFalseRec(stepGoal(v("k"), cb), tApps(noGoOfBool, tC("CoreGo.Stmt.skip"), vv("funcId"), vv("argEs"), vv("sp"), tEqSubst(stmtTy(), vv("s"), tC("CoreGo.Stmt.skip"), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), z, vv("funcId"), vv("argEs"), vv("sp")) }, prems[0], te[1]), tRefl(boolTy(), mkBool(false))))
								})
							},
							4: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
								parent := mkTh(vv("tid"), vv("s"), vv("l"))
								return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), vv("g")), c1Sk), func(he proof.Term) proof.Term {
									sp, _ := unpack1(vv("before"), vv("after"), parent, vv("g"), thSk, gT, he)
									te := andElim([]proof.Term{tEq(natTy(), vv("tid"), tidT), tEq(stmtTy(), vv("s"), tC("CoreGo.Stmt.skip")), tEq(locTy(), vv("l"), mkLocFree(lhSk, vcT, emptyFS))}, tApps(tC("T.thread_inj"), vv("tid"), tidT, vv("s"), tC("CoreGo.Stmt.skip"), vv("l"), mkLocFree(lhSk, vcT, emptyFS), sp[1]))
									return tFalseRec(stepGoal(v("k"), tC("CoreGo.SysConfig.ub")), tApps(noGoOfBool, tC("CoreGo.Stmt.skip"), vv("funcId"), vv("argEs"), vv("sp"), tEqSubst(stmtTy(), vv("s"), tC("CoreGo.Stmt.skip"), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.GoMatch"), z, vv("funcId"), vv("argEs"), vv("sp")) }, prems[0], te[1]), tRefl(boolTy(), mkBool(false))))
								})
							},
							5: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
								parent := mkTh(vv("tid"), tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), emptyDS, pNone, vv("vc"), emptyFS))
								cb := mkSysRun(lApp(vv("before"), vv("after")), vv("g"))
								return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), vv("g")), c1Sk), func(he proof.Term) proof.Term {
									sp, _ := unpack1(vv("before"), vv("after"), parent, vv("g"), thSk, gT, he)
									eqTs := tEqTrans(ths, lApp(vv("before"), vv("after")), vv("after"), mkNil(thTy()),
										tCong(ths, ths, tLam("bb", ths, func(bb proof.Term) proof.Term { return lApp(bb, vv("after")) }), vv("before"), mkNil(thTy()), sp[0]), sp[2])
									hE := tExI(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return tEq(sysCfgTy(), cb, mkSysRun(mkNil(thTy()), gx)) }), vv("g"), tCong(ths, sysCfgTy(), tLam("z", ths, func(z proof.Term) proof.Term { return mkSysRun(z, vv("g")) }), lApp(vv("before"), vv("after")), mkNil(thTy()), eqTs))
									hlt := tEqSubst(natTy(), nat2, v("k"), func(z proof.Term) proof.Term { return natLt(nat1, z) }, natLtConcrete(1, 2), tEqSymm(natTy(), v("k"), nat2, eqK))
									return introStepGoal(v("k"), nat1, cb, hlt, introOrAt(invParts(nat1, cb), 4, tAndI(tEq(natTy(), nat1, nat1), tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return tEq(sysCfgTy(), cb, mkSysRun(mkNil(thTy()), gx)) })), tRefl(natTy(), nat1), hE)))
								})
							},
							6: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
								cb := mkSysRun(lApp(vv("before"), vv("after")), vv("gp"))
								rc := tApps(tC("CoreGo.Config.returned"), vv("rv"), vv("gp"))
								return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1Sk), func(he proof.Term) proof.Term {
									sp, _ := unpack1(vv("before"), vv("after"), mkTh(vv("tid"), vv("s"), vv("l")), vv("g"), thSk, gT, he)
									te := andElim([]proof.Term{tEq(natTy(), vv("tid"), tidT), tEq(stmtTy(), vv("s"), tC("CoreGo.Stmt.skip")), tEq(locTy(), vv("l"), mkLocFree(lhSk, vcT, emptyFS))}, tApps(tC("T.thread_inj"), vv("tid"), tidT, vv("s"), tC("CoreGo.Stmt.skip"), vv("l"), mkLocFree(lhSk, vcT, emptyFS), sp[1]))
									return tFalseRec(stepGoal(v("k"), cb), tApps(tC("P.inv_skip"), p, vv("tid"), vv("l"), vv("g"), rc, tEqSubst(stmtTy(), vv("s"), tC("CoreGo.Stmt.skip"), func(z proof.Term) proof.Term { return mkStep(p, vv("tid"), mkRunCfg(z, vv("l"), vv("g")), rc) }, prems[0], te[1])))
								})
							},
							7: func(vv func(string) proof.Term, prems []proof.Term) proof.Term {
								pc := tApps(tC("CoreGo.Config.panicked"), vv("pv"), vv("gp"))
								return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1Sk), func(he proof.Term) proof.Term {
									sp, _ := unpack1(vv("before"), vv("after"), mkTh(vv("tid"), vv("s"), vv("l")), vv("g"), thSk, gT, he)
									te := andElim([]proof.Term{tEq(natTy(), vv("tid"), tidT), tEq(stmtTy(), vv("s"), tC("CoreGo.Stmt.skip")), tEq(locTy(), vv("l"), mkLocFree(lhSk, vcT, emptyFS))}, tApps(tC("T.thread_inj"), vv("tid"), tidT, vv("s"), tC("CoreGo.Stmt.skip"), vv("l"), mkLocFree(lhSk, vcT, emptyFS), sp[1]))
									return tFalseRec(stepGoal(v("k"), tApps(tC("CoreGo.SysConfig.panicked"), vv("pv"), vv("gp"))), tApps(tC("P.inv_skip"), p, vv("tid"), vv("l"), vv("g"), pc, tEqSubst(stmtTy(), vv("s"), tC("CoreGo.Stmt.skip"), func(z proof.Term) proof.Term { return mkStep(p, vv("tid"), mkRunCfg(z, vv("l"), vv("g")), pc) }, prems[0], te[1])))
								})
							},
							8: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
								return tLam("he", tEq(sysCfgTy(), mkSysRun(mkNil(thTy()), vv("g")), c1Sk), func(he proof.Term) proof.Term {
									hts, _ := sysRunInj(mkNil(thTy()), vv("g"), mkList(thTy(), thSk), gT, he)
									return tFalseRec(stepGoal(v("k"), tApp(tC("CoreGo.SysConfig.terminated"), vv("g"))), tApps(listNilNeCons, thSk, mkNil(thTy()), hts))
								})
							},
						}
						return tApps(tBuildSysStepRec(mot, wrapSysHandlers(handlers), p, c1Sk, v("c2"), hsSk), tRefl(progTy(), p), tRefl(sysCfgTy(), c1Sk))
					})
				})
			})
		}))
	emptyPreserves := e.def("P.empty_preserves",
		tPis([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(emptyAt, v("k"), v("c")), tArr(tApps(tC("CoreGo.SysStep"), p, v("c"), v("c2")), stepGoal(v("k"), v("c2"))))
		}),
		tLams([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{tApps(emptyAt, v("k"), v("c")), tApps(tC("CoreGo.SysStep"), p, v("c"), v("c2"))}, func(hp []proof.Term) proof.Term {
				goal := stepGoal(v("k"), v("c2"))
				eqK := tAndL(tEq(natTy(), v("k"), nat1), tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), v("c"), mkSysRun(mkNil(thTy()), g)) })), hp[0])
				hEx := tAndR(tEq(natTy(), v("k"), nat1), tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), v("c"), mkSysRun(mkNil(thTy()), g)) })), hp[0])
				return tExRec(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), v("c"), mkSysRun(mkNil(thTy()), g)) }), goal,
					tLam("g0", gTy(), func(g0 proof.Term) proof.Term {
						return tLam("he0", tEq(sysCfgTy(), v("c"), mkSysRun(mkNil(thTy()), g0)), func(he0 proof.Term) proof.Term {
							c1 := mkSysRun(mkNil(thTy()), g0)
							hs := tEqSubst(sysCfgTy(), v("c"), c1, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.SysStep"), p, z, v("c2")) }, hp[1], he0)
							mot := tLam("px", progTy(), func(px proof.Term) proof.Term {
								return tLam("ca", sysCfgTy(), func(ca proof.Term) proof.Term {
									return tLam("cb", sysCfgTy(), func(cb proof.Term) proof.Term {
										return tLam("_", tApps(tC("CoreGo.SysStep"), px, ca, cb), func(proof.Term) proof.Term {
											return tArr(tEq(sysCfgTy(), ca, c1), stepGoal(v("k"), cb))
										})
									})
								})
							})
							killApp := func(before, after, th, g, he, gl proof.Term) proof.Term {
								hts, _ := sysRunInj(lApp(before, mkCons(thTy(), th, after)), g, mkNil(thTy()), g0, he)
								return tFalseRec(gl, tApps(split0, before, th, after, hts))
							}
							handlers := map[int]func(vv func(string) proof.Term, prems []proof.Term) proof.Term{
								0: func(vv func(string) proof.Term, _ []proof.Term) proof.Term { return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term { return killApp(vv("before"), vv("after"), mkTh(vv("tid"), vv("s"), vv("l")), vv("g"), he, stepGoal(v("k"), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), vv("gp")))) }) },
								1: func(vv func(string) proof.Term, _ []proof.Term) proof.Term { return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term { return killApp(vv("before"), vv("after"), mkTh(vv("tid"), vv("s"), vv("l")), vv("g"), he, stepGoal(v("k"), tC("CoreGo.SysConfig.ub"))) }) },
								2: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
									th1 := mkTh(vv("t1"), vv("s1"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("vc1"), vv("fs1")))
									th2 := mkTh(vv("t2"), vv("s2"), mkLoc(vv("lh2"), vv("ds2"), vv("pan2"), vv("vc2"), vv("fs2")))
									th1n := mkTh(vv("t1"), vv("s1p"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("syncVC"), vv("fs1")))
									th2n := mkTh(vv("t2"), vv("s2p"), mkLoc(vv("lh2p"), vv("ds2"), vv("pan2"), vv("syncVC"), vv("fs2")))
									return tLam("he", tEq(sysCfgTy(), mkSysRun(mkCons(thTy(), th1, mkCons(thTy(), th2, vv("rest"))), vv("g")), c1), func(he proof.Term) proof.Term {
										hts, _ := sysRunInj(mkCons(thTy(), th1, mkCons(thTy(), th2, vv("rest"))), vv("g"), mkNil(thTy()), g0, he)
										return tFalseRec(stepGoal(v("k"), mkSysRun(mkCons(thTy(), th1n, mkCons(thTy(), th2n, vv("rest"))), vv("g"))), tApps(listNilNeCons, th1, mkCons(thTy(), th2, vv("rest")), tEqSymm(ths, mkCons(thTy(), th1, mkCons(thTy(), th2, vv("rest"))), mkNil(thTy()), hts)))
									})
								},
								3: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
									parent := mkTh(vv("tid"), vv("s"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs")))
									child := mkTh(vv("newTid"), tApp(tC("CoreGo.Func.body"), vv("fn")), mkLoc(vv("newH"), emptyDS, pNone, vv("childVC"), emptyFS))
									parentNext := mkTh(vv("tid"), vv("sp"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vcp"), vv("fs")))
									cb := mkSysRun(lApp(vv("before"), mkCons(thTy(), parentNext, mkCons(thTy(), child, vv("after")))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs")))
									return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))), c1), func(he proof.Term) proof.Term { return killApp(vv("before"), vv("after"), parent, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")), he, stepGoal(v("k"), cb)) })
								},
								4: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
									parent := mkTh(vv("tid"), vv("s"), vv("l"))
									return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term { return killApp(vv("before"), vv("after"), parent, vv("g"), he, stepGoal(v("k"), tC("CoreGo.SysConfig.ub"))) })
								},
								5: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
									parent := mkTh(vv("tid"), tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), emptyDS, pNone, vv("vc"), emptyFS))
									return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term { return killApp(vv("before"), vv("after"), parent, vv("g"), he, stepGoal(v("k"), mkSysRun(lApp(vv("before"), vv("after")), vv("g")))) })
								},
								6: func(vv func(string) proof.Term, _ []proof.Term) proof.Term { return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term { return killApp(vv("before"), vv("after"), mkTh(vv("tid"), vv("s"), vv("l")), vv("g"), he, stepGoal(v("k"), mkSysRun(lApp(vv("before"), vv("after")), vv("gp")))) }) },
								7: func(vv func(string) proof.Term, _ []proof.Term) proof.Term { return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term { return killApp(vv("before"), vv("after"), mkTh(vv("tid"), vv("s"), vv("l")), vv("g"), he, stepGoal(v("k"), tApps(tC("CoreGo.SysConfig.panicked"), vv("pv"), vv("gp")))) }) },
								8: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
									cb := tApp(tC("CoreGo.SysConfig.terminated"), vv("g"))
									return tLam("he", tEq(sysCfgTy(), mkSysRun(mkNil(thTy()), vv("g")), c1), func(he proof.Term) proof.Term {
										hT := tAndI(tEq(natTy(), nat0, nat0), tEx(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return tEq(sysCfgTy(), cb, tApp(tC("CoreGo.SysConfig.terminated"), gx)) })), tRefl(natTy(), nat0), tExI(gTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return tEq(sysCfgTy(), cb, tApp(tC("CoreGo.SysConfig.terminated"), gx)) }), vv("g"), tRefl(sysCfgTy(), cb)))
										hlt := tEqSubst(natTy(), nat1, v("k"), func(z proof.Term) proof.Term { return natLt(nat0, z) }, natLtConcrete(0, 1), tEqSymm(natTy(), v("k"), nat1, eqK))
										return introStepGoal(v("k"), nat0, cb, hlt, introOrAt(invParts(nat0, cb), 5, hT))
									})
								},
							}
							return tApp(tBuildSysStepRec(mot, handlers, p, c1, v("c2"), hs), tRefl(sysCfgTy(), c1))
						})
					}), hEx)
			})
		}))
	termPreserves := e.def("P.term_preserves",
		tPis([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(termAt, v("k"), v("c")), tArr(tApps(tC("CoreGo.SysStep"), p, v("c"), v("c2")), stepGoal(v("k"), v("c2"))))
		}),
		tLams([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{tApps(termAt, v("k"), v("c")), tApps(tC("CoreGo.SysStep"), p, v("c"), v("c2"))}, func(hp []proof.Term) proof.Term {
				goal := stepGoal(v("k"), v("c2"))
				hEx := tAndR(tEq(natTy(), v("k"), nat0), tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), v("c"), tApp(tC("CoreGo.SysConfig.terminated"), g)) })), hp[0])
				return tExRec(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), v("c"), tApp(tC("CoreGo.SysConfig.terminated"), g)) }), goal,
					tLam("g0", gTy(), func(g0 proof.Term) proof.Term {
						return tLam("he0", tEq(sysCfgTy(), v("c"), tApp(tC("CoreGo.SysConfig.terminated"), g0)), func(he0 proof.Term) proof.Term {
							c1 := tApp(tC("CoreGo.SysConfig.terminated"), g0)
							hs := tEqSubst(sysCfgTy(), v("c"), c1, func(z proof.Term) proof.Term { return tApps(tC("CoreGo.SysStep"), p, z, v("c2")) }, hp[1], he0)
							runNeTerm := func(ts, g, he proof.Term) proof.Term {
								return sysRunNeTerm(ts, g, g0, he)
							}
							mot := tLam("px", progTy(), func(px proof.Term) proof.Term {
								return tLam("ca", sysCfgTy(), func(ca proof.Term) proof.Term {
									return tLam("cb", sysCfgTy(), func(cb proof.Term) proof.Term {
										return tLam("_", tApps(tC("CoreGo.SysStep"), px, ca, cb), func(proof.Term) proof.Term {
											return tArr(tEq(sysCfgTy(), ca, c1), stepGoal(v("k"), cb))
										})
									})
								})
							})
							handlers := map[int]func(vv func(string) proof.Term, prems []proof.Term) proof.Term{
								0: func(vv func(string) proof.Term, _ []proof.Term) proof.Term { return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term { return tFalseRec(stepGoal(v("k"), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), vv("gp"))), runNeTerm(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g"), he)) }) },
								1: func(vv func(string) proof.Term, _ []proof.Term) proof.Term { return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term { return tFalseRec(stepGoal(v("k"), tC("CoreGo.SysConfig.ub")), runNeTerm(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g"), he)) }) },
								2: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
									th1 := mkTh(vv("t1"), vv("s1"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("vc1"), vv("fs1")))
									th2 := mkTh(vv("t2"), vv("s2"), mkLoc(vv("lh2"), vv("ds2"), vv("pan2"), vv("vc2"), vv("fs2")))
									th1n := mkTh(vv("t1"), vv("s1p"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("syncVC"), vv("fs1")))
									th2n := mkTh(vv("t2"), vv("s2p"), mkLoc(vv("lh2p"), vv("ds2"), vv("pan2"), vv("syncVC"), vv("fs2")))
									return tLam("he", tEq(sysCfgTy(), mkSysRun(mkCons(thTy(), th1, mkCons(thTy(), th2, vv("rest"))), vv("g")), c1), func(he proof.Term) proof.Term { return tFalseRec(stepGoal(v("k"), mkSysRun(mkCons(thTy(), th1n, mkCons(thTy(), th2n, vv("rest"))), vv("g"))), runNeTerm(mkCons(thTy(), th1, mkCons(thTy(), th2, vv("rest"))), vv("g"), he)) })
								},
								3: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
									parent := mkTh(vv("tid"), vv("s"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs")))
									child := mkTh(vv("newTid"), tApp(tC("CoreGo.Func.body"), vv("fn")), mkLoc(vv("newH"), emptyDS, pNone, vv("childVC"), emptyFS))
									parentNext := mkTh(vv("tid"), vv("sp"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vcp"), vv("fs")))
									cb := mkSysRun(lApp(vv("before"), mkCons(thTy(), parentNext, mkCons(thTy(), child, vv("after")))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs")))
									return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))), c1), func(he proof.Term) proof.Term { return tFalseRec(stepGoal(v("k"), cb), runNeTerm(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")), he)) })
								},
								4: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
									parent := mkTh(vv("tid"), vv("s"), vv("l"))
									return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term { return tFalseRec(stepGoal(v("k"), tC("CoreGo.SysConfig.ub")), runNeTerm(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), vv("g"), he)) })
								},
								5: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
									parent := mkTh(vv("tid"), tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), emptyDS, pNone, vv("vc"), emptyFS))
									return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term { return tFalseRec(stepGoal(v("k"), mkSysRun(lApp(vv("before"), vv("after")), vv("g"))), runNeTerm(lApp(vv("before"), mkCons(thTy(), parent, vv("after"))), vv("g"), he)) })
								},
								6: func(vv func(string) proof.Term, _ []proof.Term) proof.Term { return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term { return tFalseRec(stepGoal(v("k"), mkSysRun(lApp(vv("before"), vv("after")), vv("gp"))), runNeTerm(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g"), he)) }) },
								7: func(vv func(string) proof.Term, _ []proof.Term) proof.Term { return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g")), c1), func(he proof.Term) proof.Term { return tFalseRec(stepGoal(v("k"), tApps(tC("CoreGo.SysConfig.panicked"), vv("pv"), vv("gp"))), runNeTerm(lApp(vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"))), vv("g"), he)) }) },
								8: func(vv func(string) proof.Term, _ []proof.Term) proof.Term { return tLam("he", tEq(sysCfgTy(), mkSysRun(mkNil(thTy()), vv("g")), c1), func(he proof.Term) proof.Term { return tFalseRec(stepGoal(v("k"), tApp(tC("CoreGo.SysConfig.terminated"), vv("g"))), runNeTerm(mkNil(thTy()), vv("g"), he)) }) },
							}
							return tApp(tBuildSysStepRec(mot, handlers, p, c1, v("c2"), hs), tRefl(sysCfgTy(), c1))
						})
					}), hEx)
			})
		}))
	stepPreserves := e.def("P.step_preserves",
		tPis([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(invAt, v("k"), v("c")), tArr(tApps(tC("CoreGo.SysStep"), p, v("c"), v("c2")), stepGoal(v("k"), v("c2"))))
		}),
		tLams([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}, {"c2", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{tApps(invAt, v("k"), v("c")), tApps(tC("CoreGo.SysStep"), p, v("c"), v("c2"))}, func(hp []proof.Term) proof.Term {
				defs := []proof.Term{prePreserves, postPreserves, onlyMainPreserves, onlyProdPreserves, emptyPreserves, termPreserves}
				return elimOrChain(invParts(v("k"), v("c")), hp[0], stepGoal(v("k"), v("c2")), func(i int, hi proof.Term) proof.Term {
					return tApps(defs[i], v("k"), v("c"), v("c2"), hi, hp[1])
				})
			})
		}))

	// P.inv_pos_or_term : ∀ k c, InvAt k c -> (k = 0 ∧ ∃ g, c = terminated g) ∨ 0 < k
	invPosOrTerm := e.def("P.inv_pos_or_term",
		tPis([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(invAt, v("k"), v("c")), tOr(tApps(termAt, v("k"), v("c")), natLt(nat0, v("k"))))
		}),
		tLams([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hi", tApps(invAt, v("k"), v("c")), func(hi proof.Term) proof.Term {
				gl := tOr(tApps(termAt, v("k"), v("c")), natLt(nat0, v("k")))
				return elimOrChain(invParts(v("k"), v("c")), hi, gl, func(i int, hj proof.Term) proof.Term {
					switch i {
					case 0: // PreAt
						return tOrInr(tApps(termAt, v("k"), v("c")), natLt(nat0, v("k")),
							elimOrNamed(preOrTree, hj, natLt(nat0, v("k")), func(j int, hq proof.Term) proof.Term {
								eqK := tAndL(tEq(natTy(), v("k"), rewriteBVs(mkNat(preNodes[j].rank))), tApp(prePreds[j], v("c")), hq)
								return tEqSubst(natTy(), rewriteBVs(mkNat(preNodes[j].rank)), v("k"), func(z proof.Term) proof.Term { return natLt(nat0, z) }, natLtConcrete(0, preNodes[j].rank), tEqSymm(natTy(), v("k"), rewriteBVs(mkNat(preNodes[j].rank)), eqK))
							}, v("k"), v("c")))
					case 1: // PostAt
						return tOrInr(tApps(termAt, v("k"), v("c")), natLt(nat0, v("k")),
							exElimH(postTys, postNms, func(w []proof.Term) proof.Term { return postBody(v("k"), v("c"), w) }, hj, natLt(nat0, v("k")), func(w []proof.Term, hw proof.Term) proof.Term {
								ps := andElim([]proof.Term{tEq(natTy(), v("k"), natAdd(w[0], w[1])), tEq(sysCfgTy(), v("c"), mkSysRun(mkList(thTy(), w[8], w[9]), mkGCh(mkCS1(w[4], w[6], w[7]), nat1))), tApps(chanOKDef, w[2], w[3], w[4], w[6]), tArr(tEq(boolTy(), w[5], mkBool(true)), tEq(boolTy(), w[4], mkBool(true))), tApps(mainAt, w[0], w[3], w[5], w[8]), tApps(prodAt, w[1], w[2], w[4], w[9])}, hw)
								hmp := tApps(mainPos, w[0], w[3], w[5], w[8], ps[4])
								h0k := tApps(natLeTrans, nat1, natAdd(nat0, w[1]), natAdd(w[0], w[1]),
									tEqSubst(natTy(), w[1], natAdd(nat0, w[1]), func(z proof.Term) proof.Term { return natLe(nat1, z) }, tApps(prodPos, w[1], w[2], w[4], w[9], ps[5]), tEqSymm(natTy(), natAdd(nat0, w[1]), w[1], tApp(natAddZeroL, w[1]))),
									tApps(natAddLe, nat0, w[0], w[1], tApps(natPredLe, nat0, w[0], hmp)))
								return tEqSubst(natTy(), natAdd(w[0], w[1]), v("k"), func(z proof.Term) proof.Term { return natLt(nat0, z) }, h0k, tEqSymm(natTy(), v("k"), natAdd(w[0], w[1]), ps[0]))
							}))
					case 2: // OnlyMainAt
						return tOrInr(tApps(termAt, v("k"), v("c")), natLt(nat0, v("k")),
							exElimH(onlyMainTys, onlyMainNms, func(w []proof.Term) proof.Term { return onlyMainBody(v("k"), v("c"), w) }, hj, natLt(nat0, v("k")), func(w []proof.Term, hw proof.Term) proof.Term {
								ps := andElim([]proof.Term{tEq(sysCfgTy(), v("c"), mkSysRun(mkList(thTy(), w[4]), mkGCh(mkCS1(mkBool(true), w[2], w[3]), nat1))), tApps(chanOKDef, nat3, w[0], mkBool(true), w[2]), tApps(mainAt, v("k"), w[0], w[1], w[4])}, hw)
								return tApps(mainPos, v("k"), w[0], w[1], w[4], ps[2])
							}))
					case 3: // OnlyProdAt
						return tOrInr(tApps(termAt, v("k"), v("c")), natLt(nat0, v("k")),
							exElimH(onlyProdTys, onlyProdNms, func(w []proof.Term) proof.Term { return onlyProdBody(v("k"), v("c"), w) }, hj, natLt(nat0, v("k")), func(w []proof.Term, hw proof.Term) proof.Term {
								return tApps(prodPos, v("k"), nat3, mkBool(true), w[2], tAndR(tEq(sysCfgTy(), v("c"), mkSysRun(mkList(thTy(), w[2]), mkGCh(mkCS1(mkBool(true), w[0], w[1]), nat1))), tApps(prodAt, v("k"), nat3, mkBool(true), w[2]), hw))
							}))
					case 4: // EmptyAt
						eqK := tAndL(tEq(natTy(), v("k"), nat1), tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), v("c"), mkSysRun(mkNil(thTy()), g)) })), hj)
						return tOrInr(tApps(termAt, v("k"), v("c")), natLt(nat0, v("k")), tEqSubst(natTy(), nat1, v("k"), func(z proof.Term) proof.Term { return natLt(nat0, z) }, natLtConcrete(0, 1), tEqSymm(natTy(), v("k"), nat1, eqK)))
					default: // TermAt
						return tOrInl(tApps(termAt, v("k"), v("c")), natLt(nat0, v("k")), hj)
					}
				})
			})
		}))

	// P.progress : ∀ k c, InvAt k c -> (¬∃ g, c = terminated g) -> Enabled (Live.ProgAction p True) c
	progAct := tApps(tC("Live.ProgAction"), p, tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return tTrue() }) }))
	enabledAt := func(c proof.Term) proof.Term { return tApps(tC("CoreGo.Enabled"), progAct, c) }
	introEnabled := func(c, c2, hSys, hNe proof.Term) proof.Term {
		return tExI(sysCfgTy(), tLam("x", sysCfgTy(), func(x proof.Term) proof.Term { return tApps(progAct, c, x) }), c2,
			tAndI(tApps(tC("CoreGo.SysStep"), p, c, c2), tAnd(tNot(tEq(sysCfgTy(), c, c2)), tTrue()), hSys,
				tAndI(tNot(tEq(sysCfgTy(), c, c2)), tTrue(), hNe, tTrueIntro())))
	}
	sysNeOfStmt := func(before, after, tid, s1, l1, s2, l2, g1, g2 proof.Term, notEqS func(proof.Term) proof.Term) proof.Term {
		return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(before, mkCons(thTy(), mkTh(tid, s1, l1), after)), g1), mkSysRun(lApp(before, mkCons(thTy(), mkTh(tid, s2, l2), after)), g2)), func(he proof.Term) proof.Term {
			hts, _ := sysRunInj(lApp(before, mkCons(thTy(), mkTh(tid, s1, l1), after)), g1, lApp(before, mkCons(thTy(), mkTh(tid, s2, l2), after)), g2, he)
			// Use head inequality when before = [] or cons
			getS := tLam("xs", ths, func(xs proof.Term) proof.Term {
				return tApps(tC("List.rec", tL1), thTy(), tLam("_", ths, func(proof.Term) proof.Term { return stmtTy() }), s1,
					tLam("hd", thTy(), func(hd proof.Term) proof.Term {
						return tLam("_", ths, func(proof.Term) proof.Term {
							return tLam("_", stmtTy(), func(proof.Term) proof.Term {
								return tApps(tC("CoreGo.ThreadState.rec", tL1), tLam("_", thTy(), func(proof.Term) proof.Term { return stmtTy() }),
									tLam("_", natTy(), func(proof.Term) proof.Term { return tLam("sx", stmtTy(), func(sx proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return sx }) }) }), hd)
							})
						})
					}), xs)
			})
			_ = before; _ = getS
			return notEqS(tCong(ths, stmtTy(), getS, mkCons(thTy(), mkTh(tid, s1, l1), after), mkCons(thTy(), mkTh(tid, s2, l2), after), hts))
		})
	}
	sysNeTh0 := func(tid1, s1, l1, tid2, s2, l2, tail, g1, g2 proof.Term, notEqS func(proof.Term) proof.Term) proof.Term {
		return sysNeOfStmt(mkNil(thTy()), tail, tid1, s1, l1, s2, l2, g1, g2, notEqS)
	}
	// Helper: running [tm, tp] g ≠ running [tm, tp'] g' when tp.stmt ≠ tp'.stmt
	sysNeTh1 := func(tm, tid, s1, l1, s2, l2, g1, g2 proof.Term, notEqS func(proof.Term) proof.Term) proof.Term {
		return tLam("he", tEq(sysCfgTy(), mkSysRun(mkList(thTy(), tm, mkTh(tid, s1, l1)), g1), mkSysRun(mkList(thTy(), tm, mkTh(tid, s2, l2)), g2)), func(he proof.Term) proof.Term {
			hts, _ := sysRunInj(mkList(thTy(), tm, mkTh(tid, s1, l1)), g1, mkList(thTy(), tm, mkTh(tid, s2, l2)), g2, he)
			htl := tAndR(tEq(thTy(), tm, tm), tEq(ths, mkList(thTy(), mkTh(tid, s1, l1)), mkList(thTy(), mkTh(tid, s2, l2))), tApps(consInj, tm, tm, mkList(thTy(), mkTh(tid, s1, l1)), mkList(thTy(), mkTh(tid, s2, l2)), hts))
			hth := tAndL(tEq(thTy(), mkTh(tid, s1, l1), mkTh(tid, s2, l2)), tEq(ths, mkNil(thTy()), mkNil(thTy())), tApps(consInj, mkTh(tid, s1, l1), mkTh(tid, s2, l2), mkNil(thTy()), mkNil(thTy()), htl))
			te := andElim([]proof.Term{tEq(natTy(), tid, tid), tEq(stmtTy(), s1, s2), tEq(locTy(), l1, l2)}, tApps(tC("T.thread_inj"), tid, tid, s1, s2, l1, l2, hth))
			return notEqS(te[1])
		})
	}
	// Helper: prove step enabled at a concrete node (returns c2, hStep, hNe)
	var mkNoExprGlobalRace func(ex, vc, tid proof.Term) proof.Term
	mkNoExprGlobalRace = func(ex, vc, tid proof.Term) proof.Term {
		hd, as := tUnfold(ex)
		nm, _ := tConstName(hd)
		switch nm {
		case "CoreGo.Expr.ident":
			return tApps(tC("CoreGo.NoExprGlobalRace.ident"), emptyPS, vc, tid, as[0], as[1])
		case "CoreGo.Expr.lit":
			return tApps(tC("CoreGo.NoExprGlobalRace.lit"), emptyPS, vc, tid, as[0])
		case "CoreGo.Expr.nil":
			return tApps(tC("CoreGo.NoExprGlobalRace.nil"), emptyPS, vc, tid, as[0])
		case "CoreGo.Expr.unary":
			return tApps(tC("CoreGo.NoExprGlobalRace.unary"), emptyPS, emptyPS, vc, tid, as[0], as[1], mkNoExprGlobalRace(as[1], vc, tid))
		case "CoreGo.Expr.binary":
			return tApps(tC("CoreGo.NoExprGlobalRace.binary"), emptyPS, emptyPS, emptyPS, vc, tid, as[0], as[1], as[2], mkNoExprGlobalRace(as[1], vc, tid), mkNoExprGlobalRace(as[2], vc, tid))
		default:
			panic("mkNoExprGlobalRace unsupported: " + nm)
		}
	}
	var mkNoExprListGlobalRace func(el, vc, tid proof.Term) proof.Term
	mkNoExprListGlobalRace = func(el, vc, tid proof.Term) proof.Term {
		hd, as := tUnfold(el)
		nm, _ := tConstName(hd)
		if nm == "List.nil" {
			return tApps(tC("CoreGo.NoExprListGlobalRace.nil"), emptyPS, vc, tid)
		}
		return tApps(tC("CoreGo.NoExprListGlobalRace.cons"), emptyPS, emptyPS, emptyPS, vc, tid, as[1], as[2], mkNoExprGlobalRace(as[1], vc, tid), mkNoExprListGlobalRace(as[2], vc, tid))
	}
	mkEvalListEq := func(lhT, esT proof.Term, lhGo []tKV) proof.Term {
		es, _ := tDecodeList(esT)
		evRes := tApps(tC("CoreGo.EvalListEq.nil"), lhT, emptyH)
		eTail, vTail := mkNil(exprTy()), mkNil(valTy())
		for i := len(es) - 1; i >= 0; i-- {
			v, vp := evalEqBuild(lhT, es[i], lhGo)
			evRes = tApps(tC("CoreGo.EvalListEq.cons"), lhT, emptyH, es[i], eTail, v, vTail, vp, evRes)
			eTail = mkCons(exprTy(), es[i], eTail)
			vTail = mkCons(valTy(), v, vTail)
		}
		return evRes
	}
	mkBindParamsEq := func(baseH proof.Term, dsts []int, vs []proof.Term) proof.Term {
		bp := tApps(tC("CoreGo.BindParamsEq.nilL"), baseH, mkNil(valTy()))
		hs := make([]proof.Term, len(dsts)+1)
		hs[len(dsts)] = baseH
		for i := len(dsts) - 1; i >= 0; i-- {
			hs[i] = tApps(tC("CoreGo.heapWrite"), hs[i+1], rewriteBVs(mkNat(dsts[i])), vs[i])
		}
		pTail, valTail := mkNil(natTy()), mkNil(valTy())
		for i := len(dsts) - 1; i >= 0; i-- {
			pk := rewriteBVs(mkNat(dsts[i]))
			bp = tApps(tC("CoreGo.BindParamsEq.cons"), baseH, hs[i+1], hs[i], pk, pTail, vs[i], valTail, bp, tApps(tC("CoreGo.HeapWriteEq.mk"), hs[i+1], pk, vs[i]))
			pTail = mkCons(natTy(), pk, pTail)
			valTail = mkCons(valTy(), vs[i], valTail)
		}
		return bp
	}
	mkStepWitness := func(n pNode, lhT, vcT, fsT, csT, naT, clT, bufT, cvcT, tidT proof.Term) (string, proof.Term, proof.Term, proof.Term, proof.Term) {
		var buildGo func(s, lh, vc, fs, cs, na proof.Term) (string, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term)
		buildGo = func(s, lh, vc, fs, cs, na proof.Term) (string, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term) {
			lCur := mkLocFree(lh, vc, fs)
			gCur := mkGCh(cs, na)
			if cfs, leaf := splitCtx(s); len(cfs) > 0 {
				k, sp, lh2, vc2, fs2, cs2, na2, h := buildGo(leaf, lh, vc, fs, cs, na)
				if k != "step" {
					return k, sp, lh2, vc2, fs2, cs2, na2, h
				}
				cl := getCL(cfs, leaf)
				return "step", applyCtxFrames(cfs, sp), lh2, vc2, fs2, cs2, na2,
					tApps(cl, tidT, sp, lCur, mkLocFree(lh2, vc2, fs2), gCur, mkGCh(cs2, na2), h)
			}
			hd, as := tUnfold(s)
			nm, _ := tConstName(hd)
			switch nm {
			case "CoreGo.Stmt.skip":
				return "skip", s, lh, vc, fs, cs, na, proof.Term{}
			case "CoreGo.Stmt.go":
				return "go", tC("CoreGo.Stmt.skip"), lh, vc, fs, cs, na, tApps(tC("CoreGo.GoMatch.stmt"), as[0], as[1])
			case "CoreGo.Stmt.recvOk":
				return "recvOk", s, lh, vc, fs, cs, na, proof.Term{}
			case "CoreGo.Stmt.send":
				return "send", s, lh, vc, fs, cs, na, proof.Term{}
			case "CoreGo.Stmt.close":
				_, chVP := evalEqBuild(lh, as[0], n.lh)
				vc2 := tApps(tC("CoreGo.vcTick"), vc, tidT)
				newCh := tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(true), bufT, vc2)
				cs2 := mkCS1(mkBool(true), bufT, vc2)
				return "step", tC("CoreGo.Stmt.skip"), lh, vc2, fs, cs2, na,
					tApps(tC("CoreGo.Step.stepChanClose"), p, tidT, as[0], nat0, nat2, bufT, cvcT,
						lh, emptyDS, pNone, vc, vc2, fs, emptyH, emptyMu, cs, cs2, emptyAV, emptyPS, na, emptyObs,
						chVP,
						tApps(tC("CoreGo.ChanLookupEq.mk"), cs, nat0),
						tApps(tC("CoreGo.VCTickEq.mk"), vc, tidT),
						tApps(tC("CoreGo.ChanWriteEq.mk"), cs, nat0, newCh))
			case "CoreGo.Stmt.decl":
				zv := rewriteBVs(tZeroVal(as[1]))
				lh2 := tApps(tC("CoreGo.heapWrite"), lh, as[0], zv)
				return "step", tC("CoreGo.Stmt.skip"), lh2, vc, fs, cs, na,
					tApps(tC("CoreGo.Step.stepDeclZero"), p, tidT, as[0], as[1], zv, lh, lh2, emptyDS, pNone, vc, fs, gCur,
						tApps(tC("CoreGo.ZeroValEq.mk"), as[1], zv, tRefl(valTy(), zv)),
						tApps(tC("CoreGo.HeapWriteEq.mk"), lh, as[0], zv))
			case "CoreGo.Stmt.seq":
				hd1, a1 := tUnfold(as[0])
				nm1, _ := tConstName(hd1)
				if nm1 == "CoreGo.Stmt.skip" {
					return "step", as[1], lh, vc, fs, cs, na, tApps(tC("CoreGo.Step.stepSeqSkip"), p, tidT, as[1], lCur, gCur)
				}
				if nm1 == "CoreGo.Stmt.branch" {
					return "step", as[0], lh, vc, fs, cs, na, tApps(tC("CoreGo.Step.stepSeqBranch"), p, tidT, a1[0], as[1], lCur, gCur)
				}
				if nm1 == "CoreGo.Stmt.returnRun" {
					return "step", as[0], lh, vc, fs, cs, na, tApps(tC("CoreGo.Step.stepSeqAbortReturn"), p, tidT, a1[0], as[1], lCur, gCur)
				}
				k, s1p, lh2, vc2, fs2, cs2, na2, h := buildGo(as[0], lh, vc, fs, cs, na)
				if k != "step" {
					return k, s, lh, vc, fs, cs, na, proof.Term{}
				}
				return "step", tApps(tC("CoreGo.Stmt.seq"), s1p, as[1]), lh2, vc2, fs2, cs2, na2,
					tApps(tC("CoreGo.Step.stepSeqLeft"), p, tidT, as[0], s1p, as[1], lCur, mkLocFree(lh2, vc2, fs2), gCur, mkGCh(cs2, na2),
						tApps(tC("CoreGo.CanSeqLeftEq.mk"), as[0], mkBool(true), tRefl(boolTy(), mkBool(true))), h)
			case "CoreGo.Stmt.callRun":
				dstsT, bd := as[0], as[1]
				hdB, aB := tUnfold(bd)
				if nmB, _ := tConstName(hdB); nmB == "CoreGo.Stmt.returnRun" {
					top := n.fs[0]
					slhT := intern("slh", heapTy(), tBuildHeap(top.lh))
					fsRest := internFS(n.fs[1:])
					resEs, _ := tDecodeList(aB[0])
					vs := make([]proof.Term, len(resEs))
					for i, ex := range resEs {
						vs[i] = rewriteBVs(tEvalExprGo(n.lh, nil, ex))
					}
					valsT := mkList(valTy(), vs...)
					newLHGo := top.lh
					for i := len(top.dsts) - 1; i >= 0; i-- {
						newLHGo = tHeapWrite(newLHGo, top.dsts[i], vs[i])
					}
					lh2 := intern("lh", heapTy(), tBuildHeap(newLHGo))
					vc2 := tApps(tC("CoreGo.vcTick"), vc, tidT)
					return "step", tC("CoreGo.Stmt.skip"), lh2, vc2, fsRest, cs, na,
						tApps(tC("CoreGo.Step.stepCallRunReturn"), p, tidT, dstsT, aB[0], valsT, lh, slhT, lh2, emptyDS, pNone, vc, vc2, fsRest,
							emptyH, emptyMu, cs, emptyAV, emptyPS, emptyPS, na, emptyObs,
							tApps(tC("CoreGo.VCTickEq.mk"), vc, tidT),
							mkNoExprListGlobalRace(aB[0], vc2, tidT),
							mkEvalListEq(lh, aB[0], n.lh),
							mkBindParamsEq(slhT, top.dsts, vs))
				}
				k, bp, lh2, vc2, fs2, cs2, na2, h := buildGo(bd, lh, vc, fs, cs, na)
				if k != "step" {
					return k, s, lh, vc, fs, cs, na, proof.Term{}
				}
				return "step", tApps(tC("CoreGo.Stmt.callRun"), dstsT, bp), lh2, vc2, fs2, cs2, na2,
					tApps(tC("CoreGo.Step.stepCallRunStep"), p, tidT, dstsT, bd, bp, lCur, mkLocFree(lh2, vc2, fs2), gCur, mkGCh(cs2, na2), h)
			case "CoreGo.Stmt.forRun":
				cOpt, b, cur := as[0], as[1], as[2]
				hdC, _ := tUnfold(cur)
				nmC, _ := tConstName(hdC)
				if nmC == "CoreGo.Stmt.skip" {
					return "step", tApps(tC("CoreGo.Stmt.for"), cOpt, b), lh, vc, fs, cs, na, tApps(tC("CoreGo.Step.stepForRunSkip"), p, tidT, cOpt, b, lCur, gCur)
				}
				if nmC == "CoreGo.Stmt.branch" {
					return "step", tC("CoreGo.Stmt.skip"), lh, vc, fs, cs, na, tApps(tC("CoreGo.Step.stepForRunBreak"), p, tidT, cOpt, b, lCur, gCur)
				}
				k, curp, lh2, vc2, fs2, cs2, na2, h := buildGo(cur, lh, vc, fs, cs, na)
				if k != "step" {
					return k, s, lh, vc, fs, cs, na, proof.Term{}
				}
				return "step", tApps(tC("CoreGo.Stmt.forRun"), cOpt, b, curp), lh2, vc2, fs2, cs2, na2,
					tApps(tC("CoreGo.Step.stepForRunStep"), p, tidT, cOpt, b, cur, curp, lCur, mkLocFree(lh2, vc2, fs2), gCur, mkGCh(cs2, na2),
						tApps(tC("CoreGo.CanSeqLeftEq.mk"), cur, mkBool(true), tRefl(boolTy(), mkBool(true))), h)
			case "CoreGo.Stmt.assign":
				_, la := tUnfold(as[0])
				rhd, ra := tUnfold(as[1])
				vc2 := tApps(tC("CoreGo.vcTick"), vc, tidT)
				if rnm, _ := tConstName(rhd); rnm == "CoreGo.Expr.makeChan" {
					lh2 := tApps(tC("CoreGo.heapWrite"), lh, la[0], tApp(tC("CoreGo.Val.chan"), na))
					newCh := tApps(tC("CoreGo.ChanState.mk"), ra[1], mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
					cs2 := tApps(tC("CoreGo.chanWrite"), cs, na, newCh)
					return "step", tC("CoreGo.Stmt.skip"), lh2, vc2, fs, cs2, tApp(tC("Nat.succ"), na),
						tApps(tC("CoreGo.Step.stepMakeChan"), p, tidT, la[0], la[1], ra[0], ra[1],
							lh, lh2, emptyDS, pNone, vc, vc2, fs, emptyH, emptyMu, cs, cs2, emptyAV, emptyPS, na, emptyObs,
							tApps(tC("CoreGo.VCTickEq.mk"), vc, tidT),
							tApps(tC("CoreGo.ChanWriteEq.mk"), cs, na, newCh),
							tApps(tC("CoreGo.HeapWriteEq.mk"), lh, la[0], tApp(tC("CoreGo.Val.chan"), na)))
				}
				v, vp := evalEqBuild(lh, as[1], n.lh)
				lh2 := tApps(tC("CoreGo.heapWrite"), lh, la[0], v)
				return "step", tC("CoreGo.Stmt.skip"), lh2, vc2, fs, cs, na,
					tApps(tC("CoreGo.Step.stepAssignLocal"), p, tidT, la[0], la[1], as[1], v, lh, lh2, emptyDS, pNone, vc, vc2, fs, emptyH, emptyMu, cs, emptyAV, emptyPS, emptyPS, na, emptyObs,
						tApps(tC("CoreGo.VCTickEq.mk"), vc, tidT),
						mkNoExprGlobalRace(as[1], vc2, tidT),
						vp,
						tApps(tC("CoreGo.HeapWriteEq.mk"), lh, la[0], v))
			case "CoreGo.Stmt.if":
				v, vp := evalEqBuild(lh, as[0], n.lh)
				_, va := tUnfold(v)
				cb, _ := tDecodeBool(va[0])
				vc2 := tApps(tC("CoreGo.vcTick"), vc, tidT)
				if cb {
					return "step", as[1], lh, vc2, fs, cs, na,
						tApps(tC("CoreGo.Step.stepIfTrue"), p, tidT, as[0], as[1], as[2], lh, emptyDS, pNone, vc, vc2, fs, emptyH, emptyMu, cs, emptyAV, emptyPS, emptyPS, na, emptyObs,
							tApps(tC("CoreGo.VCTickEq.mk"), vc, tidT), mkNoExprGlobalRace(as[0], vc2, tidT), vp)
				}
				return "step", as[2], lh, vc2, fs, cs, na,
					tApps(tC("CoreGo.Step.stepIfFalse"), p, tidT, as[0], as[1], as[2], lh, emptyDS, pNone, vc, vc2, fs, emptyH, emptyMu, cs, emptyAV, emptyPS, emptyPS, na, emptyObs,
						tApps(tC("CoreGo.VCTickEq.mk"), vc, tidT), mkNoExprGlobalRace(as[0], vc2, tidT), vp)
			case "CoreGo.Stmt.for":
				cOpt, b := as[0], as[1]
				ohd, oa := tUnfold(cOpt)
				if onm, _ := tConstName(ohd); onm == "Option.none" {
					return "step", tApps(tC("CoreGo.Stmt.forRun"), cOpt, b, b), lh, vc, fs, cs, na, tApps(tC("CoreGo.Step.stepForUncond"), p, tidT, b, lCur, gCur)
				}
				v, vp := evalEqBuild(lh, oa[1], n.lh)
				_, va := tUnfold(v)
				cb, _ := tDecodeBool(va[0])
				if cb {
					return "step", tApps(tC("CoreGo.Stmt.forRun"), cOpt, b, b), lh, vc, fs, cs, na,
						tApps(tC("CoreGo.Step.stepForTrue"), p, tidT, oa[1], b, lCur, gCur, vp)
				}
				return "step", tC("CoreGo.Stmt.skip"), lh, vc, fs, cs, na,
					tApps(tC("CoreGo.Step.stepForFalse"), p, tidT, oa[1], b, lCur, gCur, vp)
			case "CoreGo.Stmt.call":
				dstsT, fidT, argEsT := as[0], as[1], as[2]
				fid, _ := tDecodeNat(fidT)
				fn := funcs[fid]
				argEs, _ := tDecodeList(argEsT)
				vs := make([]proof.Term, len(argEs))
				for i, ae := range argEs {
					vs[i] = rewriteBVs(tEvalExprGo(n.lh, nil, ae))
				}
				valsT := mkList(valTy(), vs...)
				var calleeH []tKV
				for i := len(fn.params) - 1; i >= 0; i-- {
					calleeH = tHeapWrite(calleeH, fn.params[i], vs[i])
				}
				chT := intern("lh", heapTy(), tBuildHeap(calleeH))
				fr := tApps(tC("CoreGo.CallFrame.mk"), dstsT, lh, emptyDS, pNone)
				vc2 := tApps(tC("CoreGo.vcTick"), vc, tidT)
				return "step", tApps(tC("CoreGo.Stmt.callRun"), dstsT, fn.body), chT, vc2, mkCons(frTy(), fr, fs), cs, na,
					tApps(tC("CoreGo.Step.stepCall"), p, tidT, dstsT, fidT, argEsT, valsT, fnFull[fid], lh, chT, emptyDS, pNone, vc, vc2, fs, emptyH, emptyMu, cs, emptyAV, emptyPS, emptyPS, na, emptyObs,
						tApps(tC("CoreGo.VCTickEq.mk"), vc, tidT), mkNoExprListGlobalRace(argEsT, vc2, tidT),
						tApps(tC("CoreGo.FuncLookupEq.mk"), p, fidT),
						mkEvalListEq(lh, argEsT, n.lh),
						mkBindParamsEq(emptyH, fn.params, vs))
			case "CoreGo.Stmt.return":
				resEs, _ := tDecodeList(as[0])
				rTail := mkNil(exprTy())
				for i := len(resEs) - 1; i >= 1; i-- {
					rTail = mkCons(exprTy(), resEs[i], rTail)
				}
				return "step", tApp(tC("CoreGo.Stmt.returnRun"), as[0]), lh, vc, fs, cs, na,
					tApps(tC("CoreGo.Step.stepReturnStart"), p, tidT, resEs[0], rTail, lCur, gCur)
			case "CoreGo.Stmt.assert":
				_, vp := evalEqBuild(lh, as[0], n.lh)
				vc2 := tApps(tC("CoreGo.vcTick"), vc, tidT)
				return "step", tC("CoreGo.Stmt.skip"), lh, vc2, fs, cs, na,
					tApps(tC("CoreGo.Step.stepAssertTrue"), p, tidT, as[0], lh, emptyDS, pNone, vc, vc2, fs, emptyH, emptyMu, cs, emptyAV, emptyPS, emptyPS, na, emptyObs,
						tApps(tC("CoreGo.VCTickEq.mk"), vc, tidT), mkNoExprGlobalRace(as[0], vc2, tidT), vp)
			default:
				panic("mkStepWitness unsupported: " + nm)
			}
		}
		k, sp, lh2, vc2, fs2, cs2, na2, h := buildGo(n.stmt, lhT, vcT, fsT, csT, naT)
		if k != "step" {
			return k, proof.Term{}, proof.Term{}, proof.Term{}, proof.Term{}
		}
		return k, sp, mkLocFree(lh2, vc2, fs2), mkGCh(cs2, na2), h
	}
	_ = split2; _ = gCSInj; _ = gNAInj; _ = gPSInj; _ = evalEqInv; _ = mkEmptyG; _ = killRendEmpty; _ = exElim; _ = sysNeTh0; _ = sysNeTh1
	// Helper: P.list_len_ne : ∀ (xs ys : List Thread), List.length xs ≠ List.length ys -> xs ≠ ys
	thLen := e.def("P.th_len", tArr(ths, natTy()),
		tLam("xs", ths, func(xs proof.Term) proof.Term {
			return tApps(tC("List.rec", tL1), thTy(), tLam("_", ths, func(proof.Term) proof.Term { return natTy() }),
				nat0, tLam("_", thTy(), func(proof.Term) proof.Term { return tLam("_", ths, func(proof.Term) proof.Term { return tLam("ih", natTy(), func(ih proof.Term) proof.Term { return tApp(tC("Nat.succ"), ih) }) }) }), xs)
		}))
	lenApp := e.def("P.th_len_app",
		tPis([]tBnd{{"xs", ths}, {"ys", ths}}, func(v func(string) proof.Term) proof.Term {
			return tEq(natTy(), tApp(thLen, lApp(v("xs"), v("ys"))), natAdd(tApp(thLen, v("xs")), tApp(thLen, v("ys"))))
		}),
		tLams([]tBnd{{"xs", ths}, {"ys", ths}}, func(v func(string) proof.Term) proof.Term {
			return tApps(tC("List.rec", tL0), thTy(),
				tLam("xs", ths, func(xs proof.Term) proof.Term {
					return tEq(natTy(), tApp(thLen, lApp(xs, v("ys"))), natAdd(tApp(thLen, xs), tApp(thLen, v("ys"))))
				}),
				tEqSymm(natTy(), natAdd(nat0, tApp(thLen, v("ys"))), tApp(thLen, v("ys")), tApp(natAddZeroL, tApp(thLen, v("ys")))),
				tLam("hd", thTy(), func(hd proof.Term) proof.Term {
					return tLam("tl", ths, func(tl proof.Term) proof.Term {
						return tLam("ih", tEq(natTy(), tApp(thLen, lApp(tl, v("ys"))), natAdd(tApp(thLen, tl), tApp(thLen, v("ys")))), func(ih proof.Term) proof.Term {
							return tEqTrans(natTy(), tApp(tC("Nat.succ"), tApp(thLen, lApp(tl, v("ys")))), tApp(tC("Nat.succ"), natAdd(tApp(thLen, tl), tApp(thLen, v("ys")))), natAdd(tApp(tC("Nat.succ"), tApp(thLen, tl)), tApp(thLen, v("ys"))),
								tCong(natTy(), natTy(), tC("Nat.succ"), tApp(thLen, lApp(tl, v("ys"))), natAdd(tApp(thLen, tl), tApp(thLen, v("ys"))), ih),
								tEqSymm(natTy(), natAdd(tApp(tC("Nat.succ"), tApp(thLen, tl)), tApp(thLen, v("ys"))), tApp(tC("Nat.succ"), natAdd(tApp(thLen, tl), tApp(thLen, v("ys")))), tApps(natSuccAdd, tApp(thLen, tl), tApp(thLen, v("ys")))))
						})
					})
				}), v("xs"))
		}))
	natNeSucc := e.def("P.nat_ne_succ",
		tPi("n", natTy(), func(n proof.Term) proof.Term { return tNot(tEq(natTy(), n, tApp(tC("Nat.succ"), n))) }),
		tLam("n", natTy(), func(n proof.Term) proof.Term {
			return tApps(tC("Nat.rec", tL0),
				tLam("x", natTy(), func(x proof.Term) proof.Term { return tNot(tEq(natTy(), x, tApp(tC("Nat.succ"), x))) }),
				tLam("h", tEq(natTy(), nat0, nat1), func(h proof.Term) proof.Term { return natNe(0, 1, h) }),
				tLam("x", natTy(), func(x proof.Term) proof.Term {
					return tLam("ih", tNot(tEq(natTy(), x, tApp(tC("Nat.succ"), x))), func(ih proof.Term) proof.Term {
						return tLam("h", tEq(natTy(), tApp(tC("Nat.succ"), x), tApp(tC("Nat.succ"), tApp(tC("Nat.succ"), x))), func(h proof.Term) proof.Term {
							predN := tLam("z", natTy(), func(z proof.Term) proof.Term {
								return tApps(tC("Nat.rec", tL1), tLam("_", natTy(), func(proof.Term) proof.Term { return natTy() }), nat0,
									tLam("k", natTy(), func(k proof.Term) proof.Term { return tLam("_", natTy(), func(proof.Term) proof.Term { return k }) }), z)
							})
							return tApp(ih, tCong(natTy(), natTy(), predN, tApp(tC("Nat.succ"), x), tApp(tC("Nat.succ"), tApp(tC("Nat.succ"), x)), h))
						})
					})
				}), n)
		}))
	// Helper: running (before ++ th::after) g1 ≠ running (before ++ after) g2
	sysNeDrop := e.def("P.sys_ne_drop",
		tPis([]tBnd{{"before", ths}, {"th", thTy()}, {"after", ths}, {"g1", gTy()}, {"g2", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tNot(tEq(sysCfgTy(), mkSysRun(lApp(v("before"), mkCons(thTy(), v("th"), v("after"))), v("g1")), mkSysRun(lApp(v("before"), v("after")), v("g2"))))
		}),
		tLams([]tBnd{{"before", ths}, {"th", thTy()}, {"after", ths}, {"g1", gTy()}, {"g2", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(v("before"), mkCons(thTy(), v("th"), v("after"))), v("g1")), mkSysRun(lApp(v("before"), v("after")), v("g2"))), func(he proof.Term) proof.Term {
				hts, _ := sysRunInj(lApp(v("before"), mkCons(thTy(), v("th"), v("after"))), v("g1"), lApp(v("before"), v("after")), v("g2"), he)
				hl := tCong(ths, natTy(), thLen, lApp(v("before"), mkCons(thTy(), v("th"), v("after"))), lApp(v("before"), v("after")), hts)
				la1 := tApps(lenApp, v("before"), mkCons(thTy(), v("th"), v("after")))
				la2 := tApps(lenApp, v("before"), v("after"))
				a, b := tApp(thLen, v("before")), tApp(thLen, v("after"))
				hSum := tEqTrans(natTy(), natAdd(a, tApp(tC("Nat.succ"), b)), tApp(thLen, lApp(v("before"), mkCons(thTy(), v("th"), v("after")))), natAdd(a, b),
					tEqSymm(natTy(), tApp(thLen, lApp(v("before"), mkCons(thTy(), v("th"), v("after")))), natAdd(a, tApp(tC("Nat.succ"), b)), la1),
					tEqTrans(natTy(), tApp(thLen, lApp(v("before"), mkCons(thTy(), v("th"), v("after")))), tApp(thLen, lApp(v("before"), v("after"))), natAdd(a, b), hl, la2))
				hNe := tEqTrans(natTy(), natAdd(a, b), natAdd(a, tApp(tC("Nat.succ"), b)), tApp(tC("Nat.succ"), natAdd(a, b)),
					tEqSymm(natTy(), natAdd(a, tApp(tC("Nat.succ"), b)), natAdd(a, b), hSum),
					tApps(natAddSuccR, a, b))
				return tApps(natNeSucc, natAdd(a, b), hNe)
			})
		}))
	// Helper: running (before ++ parent::after) g1 ≠ running (before ++ parentNext::child::after) g2
	sysNeSpawn := e.def("P.sys_ne_spawn",
		tPis([]tBnd{{"before", ths}, {"t1", thTy()}, {"t2", thTy()}, {"t3", thTy()}, {"after", ths}, {"g1", gTy()}, {"g2", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tNot(tEq(sysCfgTy(), mkSysRun(lApp(v("before"), mkCons(thTy(), v("t1"), v("after"))), v("g1")), mkSysRun(lApp(v("before"), mkCons(thTy(), v("t2"), mkCons(thTy(), v("t3"), v("after")))), v("g2"))))
		}),
		tLams([]tBnd{{"before", ths}, {"t1", thTy()}, {"t2", thTy()}, {"t3", thTy()}, {"after", ths}, {"g1", gTy()}, {"g2", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("he", tEq(sysCfgTy(), mkSysRun(lApp(v("before"), mkCons(thTy(), v("t1"), v("after"))), v("g1")), mkSysRun(lApp(v("before"), mkCons(thTy(), v("t2"), mkCons(thTy(), v("t3"), v("after")))), v("g2"))), func(he proof.Term) proof.Term {
				hts, _ := sysRunInj(lApp(v("before"), mkCons(thTy(), v("t1"), v("after"))), v("g1"), lApp(v("before"), mkCons(thTy(), v("t2"), mkCons(thTy(), v("t3"), v("after")))), v("g2"), he)
				hl := tCong(ths, natTy(), thLen, lApp(v("before"), mkCons(thTy(), v("t1"), v("after"))), lApp(v("before"), mkCons(thTy(), v("t2"), mkCons(thTy(), v("t3"), v("after")))), hts)
				la1 := tApps(lenApp, v("before"), mkCons(thTy(), v("t1"), v("after")))
				la2 := tApps(lenApp, v("before"), mkCons(thTy(), v("t2"), mkCons(thTy(), v("t3"), v("after"))))
				a, b1 := tApp(thLen, v("before")), tApp(tC("Nat.succ"), tApp(thLen, v("after")))
				hSum := tEqTrans(natTy(), natAdd(a, b1), tApp(thLen, lApp(v("before"), mkCons(thTy(), v("t1"), v("after")))), natAdd(a, tApp(tC("Nat.succ"), b1)),
					tEqSymm(natTy(), tApp(thLen, lApp(v("before"), mkCons(thTy(), v("t1"), v("after")))), natAdd(a, b1), la1),
					tEqTrans(natTy(), tApp(thLen, lApp(v("before"), mkCons(thTy(), v("t1"), v("after")))), tApp(thLen, lApp(v("before"), mkCons(thTy(), v("t2"), mkCons(thTy(), v("t3"), v("after"))))), natAdd(a, tApp(tC("Nat.succ"), b1)), hl, la2))
				hNe := tEqTrans(natTy(), natAdd(a, b1), natAdd(a, tApp(tC("Nat.succ"), b1)), tApp(tC("Nat.succ"), natAdd(a, b1)),
					hSum, tApps(natAddSuccR, a, b1))
				return tApps(natNeSucc, natAdd(a, b1), hNe)
			})
		}))
	// Helper: running (before ++ (tid, s1, l1)::after) g1 ≠ running (before ++ (tid, s2, l2)::after) g2 when s1 ≠ s2
	sysNeStmt := e.def("P.sys_ne_stmt",
		tPis([]tBnd{{"before", ths}, {"tid", natTy()}, {"s1", stmtTy()}, {"s2", stmtTy()}, {"l1", locTy()}, {"l2", locTy()}, {"after", ths}, {"g1", gTy()}, {"g2", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tNot(tEq(stmtTy(), v("s1"), v("s2"))),
				tNot(tEq(sysCfgTy(), mkSysRun(lApp(v("before"), mkCons(thTy(), mkTh(v("tid"), v("s1"), v("l1")), v("after"))), v("g1")), mkSysRun(lApp(v("before"), mkCons(thTy(), mkTh(v("tid"), v("s2"), v("l2")), v("after"))), v("g2")))))
		}),
		tLams([]tBnd{{"before", ths}, {"tid", natTy()}, {"s1", stmtTy()}, {"s2", stmtTy()}, {"l1", locTy()}, {"l2", locTy()}, {"after", ths}, {"g1", gTy()}, {"g2", gTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{tNot(tEq(stmtTy(), v("s1"), v("s2"))), tEq(sysCfgTy(), mkSysRun(lApp(v("before"), mkCons(thTy(), mkTh(v("tid"), v("s1"), v("l1")), v("after"))), v("g1")), mkSysRun(lApp(v("before"), mkCons(thTy(), mkTh(v("tid"), v("s2"), v("l2")), v("after"))), v("g2")))}, func(hp []proof.Term) proof.Term {
				hts, _ := sysRunInj(lApp(v("before"), mkCons(thTy(), mkTh(v("tid"), v("s1"), v("l1")), v("after"))), v("g1"), lApp(v("before"), mkCons(thTy(), mkTh(v("tid"), v("s2"), v("l2")), v("after"))), v("g2"), hp[1])
				mot := tLam("xs", ths, func(xs proof.Term) proof.Term {
					return tArr(tEq(ths, lApp(xs, mkCons(thTy(), mkTh(v("tid"), v("s1"), v("l1")), v("after"))), lApp(xs, mkCons(thTy(), mkTh(v("tid"), v("s2"), v("l2")), v("after")))), tFalse())
				})
				base := tLam("he", tEq(ths, mkCons(thTy(), mkTh(v("tid"), v("s1"), v("l1")), v("after")), mkCons(thTy(), mkTh(v("tid"), v("s2"), v("l2")), v("after"))), func(he proof.Term) proof.Term {
					hth := tAndL(tEq(thTy(), mkTh(v("tid"), v("s1"), v("l1")), mkTh(v("tid"), v("s2"), v("l2"))), tEq(ths, v("after"), v("after")), tApps(consInj, mkTh(v("tid"), v("s1"), v("l1")), mkTh(v("tid"), v("s2"), v("l2")), v("after"), v("after"), he))
					te := andElim([]proof.Term{tEq(natTy(), v("tid"), v("tid")), tEq(stmtTy(), v("s1"), v("s2")), tEq(locTy(), v("l1"), v("l2"))}, tApps(tC("T.thread_inj"), v("tid"), v("tid"), v("s1"), v("s2"), v("l1"), v("l2"), hth))
					return tApp(hp[0], te[1])
				})
				step := tLam("hd", thTy(), func(hd proof.Term) proof.Term {
					return tLam("tl", ths, func(tl proof.Term) proof.Term {
						return tLam("ih", tArr(tEq(ths, lApp(tl, mkCons(thTy(), mkTh(v("tid"), v("s1"), v("l1")), v("after"))), lApp(tl, mkCons(thTy(), mkTh(v("tid"), v("s2"), v("l2")), v("after")))), tFalse()), func(ih proof.Term) proof.Term {
							return tLam("he", tEq(ths, mkCons(thTy(), hd, lApp(tl, mkCons(thTy(), mkTh(v("tid"), v("s1"), v("l1")), v("after")))), mkCons(thTy(), hd, lApp(tl, mkCons(thTy(), mkTh(v("tid"), v("s2"), v("l2")), v("after"))))), func(he proof.Term) proof.Term {
								htl := tAndR(tEq(thTy(), hd, hd), tEq(ths, lApp(tl, mkCons(thTy(), mkTh(v("tid"), v("s1"), v("l1")), v("after"))), lApp(tl, mkCons(thTy(), mkTh(v("tid"), v("s2"), v("l2")), v("after")))), tApps(consInj, hd, hd, lApp(tl, mkCons(thTy(), mkTh(v("tid"), v("s1"), v("l1")), v("after"))), lApp(tl, mkCons(thTy(), mkTh(v("tid"), v("s2"), v("l2")), v("after"))), he))
								return tApp(ih, htl)
							})
						})
					})
				})
				return tApp(tApps(tC("List.rec", tL0), thTy(), mot, base, step, v("before")), hts)
			})
		}))
	// Helper: prove s1 ≠ s2 for two concrete Stmt terms that differ somewhere structurally!
	_ = sysNeDrop; _ = sysNeSpawn; _ = sysNeStmt
	var mkStmtNe func(s1, s2 proof.Term) proof.Term
	mkStmtNe = func(s1, s2 proof.Term) proof.Term {
		hd1, a1 := tUnfold(s1)
		hd2, a2 := tUnfold(s2)
		nm1, _ := tConstName(hd1)
		nm2, _ := tConstName(hd2)
		if nm1 != nm2 {
			t1, t2 := stmtTagOf(s1), stmtTagOf(s2)
			return tLam("he", tEq(stmtTy(), s1, s2), func(he proof.Term) proof.Term {
				return natNe(t1, t2, tCong(stmtTy(), natTy(), stmtTagDef, s1, s2, he))
			})
		}
		switch nm1 {
		case "CoreGo.Stmt.seq":
			var b1, b2 strings.Builder; termKey(a1[0], &b1); termKey(a2[0], &b2)
			if b1.String() != b2.String() {
				return tLam("he", tEq(stmtTy(), s1, s2), func(he proof.Term) proof.Term {
					return tApp(mkStmtNe(a1[0], a2[0]), tCong(stmtTy(), stmtTy(), tApp(stmtSeqLDef, a1[0]), s1, s2, he))
				})
			}
			return tLam("he", tEq(stmtTy(), s1, s2), func(he proof.Term) proof.Term {
				return tApp(mkStmtNe(a1[1], a2[1]), tCong(stmtTy(), stmtTy(), tApp(stmtSeqRDef, a1[1]), s1, s2, he))
			})
		case "CoreGo.Stmt.callRun":
			return tLam("he", tEq(stmtTy(), s1, s2), func(he proof.Term) proof.Term {
				return tApp(mkStmtNe(a1[1], a2[1]), tCong(stmtTy(), stmtTy(), tApp(stmtCrBDef, a1[1]), s1, s2, he))
			})
		case "CoreGo.Stmt.forRun":
			return tLam("he", tEq(stmtTy(), s1, s2), func(he proof.Term) proof.Term {
				return tApp(mkStmtNe(a1[2], a2[2]), tCong(stmtTy(), stmtTy(), tApp(stmtFrCDef, a1[2]), s1, s2, he))
			})
		default:
			panic("mkStmtNe: equal or unsupported: " + nm1)
		}
	}
	// Helper: build Step + wrap for recvOk / send inside context (seq / callRun / forRun)!
	wrapStepCtx := func(s, lh, vc, fs, cs, na, tidT proof.Term, leafFn func(lf proof.Term, a []proof.Term) (proof.Term, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term)) (proof.Term, proof.Term, proof.Term, proof.Term, proof.Term) {
		cfs, leaf := splitCtx(s)
		_, as := tUnfold(leaf)
		sp, outLH, outVC, outFS, outCS, outNA, h := leafFn(leaf, as)
		if len(cfs) > 0 {
			cl := getCL(cfs, leaf)
			return applyCtxFrames(cfs, sp), mkLocFree(outLH, outVC, outFS), mkGCh(outCS, outNA),
				tApps(cl, tidT, sp, mkLocFree(lh, vc, fs), mkLocFree(outLH, outVC, outFS), mkGCh(cs, na), mkGCh(outCS, outNA), h), outCS
		}
		return sp, mkLocFree(outLH, outVC, outFS), mkGCh(outCS, outNA), h, outCS
	}
	// Helper: build GoMatch for preNodes[goIdx]
	var mkGoWitness func(s proof.Term) (proof.Term, proof.Term, proof.Term, proof.Term)
	mkGoWitness = func(s proof.Term) (proof.Term, proof.Term, proof.Term, proof.Term) {
		hd, as := tUnfold(s)
		nm, _ := tConstName(hd)
		switch nm {
		case "CoreGo.Stmt.go":
			return as[0], as[1], tC("CoreGo.Stmt.skip"), tApps(tC("CoreGo.GoMatch.stmt"), as[0], as[1])
		case "CoreGo.Stmt.seq":
			fid, args, sp, h := mkGoWitness(as[0])
			return fid, args, tApps(tC("CoreGo.Stmt.seq"), sp, as[1]), tApps(tC("CoreGo.GoMatch.seq"), as[0], sp, as[1], fid, args, h)
		case "CoreGo.Stmt.callRun":
			fid, args, bp, h := mkGoWitness(as[1])
			return fid, args, tApps(tC("CoreGo.Stmt.callRun"), as[0], bp), tApps(tC("CoreGo.GoMatch.callRun"), as[0], as[1], bp, fid, args, h)
		case "CoreGo.Stmt.forRun":
			fid, args, cp, h := mkGoWitness(as[2])
			return fid, args, tApps(tC("CoreGo.Stmt.forRun"), as[0], as[1], cp), tApps(tC("CoreGo.GoMatch.forRun"), as[0], as[1], as[2], cp, fid, args, h)
		default:
			panic("mkGoWitness unexpected: " + nm)
		}
	}
	enStep0K := e.def("P.en_step0_k",
		tPis([]tBnd{{"s", stmtTy()}, {"sp", stmtTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"l2", locTy()}, {"g1", gTy()}, {"g2", gTy()}, {"after", ths}}, func(v func(string) proof.Term) proof.Term {
			c1 := mkSysRun(mkCons(thTy(), mkTh(nat0, v("s"), mkLocFree(v("lh"), v("vc"), v("fs"))), v("after")), v("g1"))
			return tArr(mkStep(p, nat0, mkRunCfg(v("s"), mkLocFree(v("lh"), v("vc"), v("fs")), v("g1")), mkRunCfg(v("sp"), v("l2"), v("g2"))),
				tArr(tNot(tEq(stmtTy(), v("s"), v("sp"))), enabledAt(c1)))
		}),
		tLams([]tBnd{{"s", stmtTy()}, {"sp", stmtTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"l2", locTy()}, {"g1", gTy()}, {"g2", gTy()}, {"after", ths}}, func(v func(string) proof.Term) proof.Term {
			l1 := mkLocFree(v("lh"), v("vc"), v("fs"))
			c1 := mkSysRun(mkCons(thTy(), mkTh(nat0, v("s"), l1), v("after")), v("g1"))
			c2 := mkSysRun(mkCons(thTy(), mkTh(nat0, v("sp"), v("l2")), v("after")), v("g2"))
			return tLamPrems([]proof.Term{
				mkStep(p, nat0, mkRunCfg(v("s"), l1, v("g1")), mkRunCfg(v("sp"), v("l2"), v("g2"))),
				tNot(tEq(stmtTy(), v("s"), v("sp"))),
			}, func(hp []proof.Term) proof.Term {
				hSys := tApps(tC("CoreGo.SysStep.thread"), p, mkNil(thTy()), v("after"), nat0, v("s"), v("sp"), l1, v("l2"), v("g1"), v("g2"), hp[0])
				return introEnabled(c1, c2, hSys, tApps(tC("P.sys_ne_stmt"), mkNil(thTy()), nat0, v("s"), v("sp"), l1, v("l2"), v("after"), v("g1"), v("g2"), hp[1]))
			})
		}))
	enSkip0K := e.def("P.en_skip0_k",
		tPis([]tBnd{{"lh", heapTy()}, {"vc", vcTy()}, {"g", gTy()}, {"after", ths}}, func(v func(string) proof.Term) proof.Term {
			th1 := mkTh(nat0, tC("CoreGo.Stmt.skip"), mkLocFree(v("lh"), v("vc"), emptyFS))
			return enabledAt(mkSysRun(mkCons(thTy(), th1, v("after")), v("g")))
		}),
		tLams([]tBnd{{"lh", heapTy()}, {"vc", vcTy()}, {"g", gTy()}, {"after", ths}}, func(v func(string) proof.Term) proof.Term {
			th1 := mkTh(nat0, tC("CoreGo.Stmt.skip"), mkLocFree(v("lh"), v("vc"), emptyFS))
			c1 := mkSysRun(mkCons(thTy(), th1, v("after")), v("g"))
			c2 := mkSysRun(v("after"), v("g"))
			hSys := tApps(tC("CoreGo.SysStep.doneSkip"), p, mkNil(thTy()), v("after"), nat0, v("lh"), v("vc"), v("g"))
			return introEnabled(c1, c2, hSys, tApps(tC("P.sys_ne_drop"), mkNil(thTy()), th1, v("after"), v("g"), v("g")))
		}))
	enStepK := e.def("P.en_step_k",
		tPis([]tBnd{{"before", ths}, {"tid", natTy()}, {"s", stmtTy()}, {"sp", stmtTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"l2", locTy()}, {"g1", gTy()}, {"g2", gTy()}}, func(v func(string) proof.Term) proof.Term {
			c1 := mkSysRun(lApp(v("before"), mkList(thTy(), mkTh(v("tid"), v("s"), mkLocFree(v("lh"), v("vc"), v("fs"))))), v("g1"))
			return tArr(mkStep(p, v("tid"), mkRunCfg(v("s"), mkLocFree(v("lh"), v("vc"), v("fs")), v("g1")), mkRunCfg(v("sp"), v("l2"), v("g2"))),
				tArr(tNot(tEq(stmtTy(), v("s"), v("sp"))), enabledAt(c1)))
		}),
		tLams([]tBnd{{"before", ths}, {"tid", natTy()}, {"s", stmtTy()}, {"sp", stmtTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"l2", locTy()}, {"g1", gTy()}, {"g2", gTy()}}, func(v func(string) proof.Term) proof.Term {
			l1 := mkLocFree(v("lh"), v("vc"), v("fs"))
			c1 := mkSysRun(lApp(v("before"), mkList(thTy(), mkTh(v("tid"), v("s"), l1))), v("g1"))
			c2 := mkSysRun(lApp(v("before"), mkList(thTy(), mkTh(v("tid"), v("sp"), v("l2")))), v("g2"))
			return tLamPrems([]proof.Term{
				mkStep(p, v("tid"), mkRunCfg(v("s"), l1, v("g1")), mkRunCfg(v("sp"), v("l2"), v("g2"))),
				tNot(tEq(stmtTy(), v("s"), v("sp"))),
			}, func(hp []proof.Term) proof.Term {
				hSys := tApps(tC("CoreGo.SysStep.thread"), p, v("before"), mkNil(thTy()), v("tid"), v("s"), v("sp"), l1, v("l2"), v("g1"), v("g2"), hp[0])
				return introEnabled(c1, c2, hSys, tApps(tC("P.sys_ne_stmt"), v("before"), v("tid"), v("s"), v("sp"), l1, v("l2"), mkNil(thTy()), v("g1"), v("g2"), hp[1]))
			})
		}))
	enSkipK := e.def("P.en_skip_k",
		tPis([]tBnd{{"before", ths}, {"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			th1 := mkTh(v("tid"), tC("CoreGo.Stmt.skip"), mkLocFree(v("lh"), v("vc"), emptyFS))
			return enabledAt(mkSysRun(lApp(v("before"), mkList(thTy(), th1)), v("g")))
		}),
		tLams([]tBnd{{"before", ths}, {"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"g", gTy()}}, func(v func(string) proof.Term) proof.Term {
			th1 := mkTh(v("tid"), tC("CoreGo.Stmt.skip"), mkLocFree(v("lh"), v("vc"), emptyFS))
			c1 := mkSysRun(lApp(v("before"), mkList(thTy(), th1)), v("g"))
			c2 := mkSysRun(lApp(v("before"), mkNil(thTy())), v("g"))
			hSys := tApps(tC("CoreGo.SysStep.doneSkip"), p, v("before"), mkNil(thTy()), v("tid"), v("lh"), v("vc"), v("g"))
			return introEnabled(c1, c2, hSys, tApps(tC("P.sys_ne_drop"), v("before"), th1, mkNil(thTy()), v("g"), v("g")))
		}))
	_ = enStep0K; _ = enSkip0K; _ = enStepK; _ = enSkipK
	// 1. P.pre_prog : ∀ k c, PreAt k c -> Enabled progAct c
	preProg := e.def("P.pre_prog",
		tPis([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(preAt, v("k"), v("c")), enabledAt(v("c")))
		}),
		tLams([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLam("hp", tApps(preAt, v("k"), v("c")), func(hp proof.Term) proof.Term {
				gl := enabledAt(v("c"))
				return elimOrNamed(preOrTree, hp, gl, func(i int, hi proof.Term) proof.Term {
					nd := preNodes[i]
					stT := internStmt(nd.stmt)
					lhT := intern("lh", heapTy(), buildLHWithFree10(nd.lh, false, proof.Term{}))
					fsT := internFS(nd.fs)
					csT, naT := emptyCh, nat0
					if nd.hasCh {
						csT = mkCS1(mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())))
						naT = nat1
					}
					ps := andElim([]proof.Term{tEq(natTy(), v("k"), rewriteBVs(mkNat(nd.rank))), tApp(prePreds[i], v("c"))}, hi)
					return tExRec(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEq(sysCfgTy(), v("c"), mkSysRun(mkList(thTy(), mkTh(nat0, stT, mkLocFree(lhT, vc, fsT))), mkGCh(csT, naT))) }), gl,
						tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
							c1 := mkSysRun(mkList(thTy(), mkTh(nat0, stT, mkLocFree(lhT, vc, fsT))), mkGCh(csT, naT))
							return tLam("he", tEq(sysCfgTy(), v("c"), c1), func(he proof.Term) proof.Term {
								var en1 proof.Term
								if i == goIdx {
									fid, args, sp, hgm := mkGoWitness(nd.stmt)
									vcp := tApps(tC("CoreGo.vcTick"), vc, nat0)
									newTid := nat1
									childVC := tApps(tC("CoreGo.vcTick"), vcp, newTid)
									wantVs := mkList(valTy(), tApps(tC("CoreGo.Val.int"), mkBV64(3), mkBool(true)), tApp(tC("CoreGo.Val.chan"), nat0))
									wantNH := intern("lh", heapTy(), tBuildHeap(prodStart.lh))
									parentNext := mkTh(nat0, sp, mkLocFree(lhT, vcp, fsT))
									child := mkTh(newTid, tApp(tC("CoreGo.Func.body"), fnFull[4]), mkLocFree(wantNH, childVC, emptyFS))
									c2 := mkSysRun(mkList(thTy(), parentNext, child), mkGCh(csT, naT))
									hSys := tApps(tC("CoreGo.SysStep.spawn"), p, mkNil(thTy()), mkNil(thTy()), nat0, newTid, fid, args, wantVs,
										fnFull[4], wantNH, stT, sp, lhT, emptyDS, pNone, vc, vcp, childVC, fsT,
										emptyH, emptyMu, csT, emptyAV, emptyPS, emptyPS, naT, emptyObs,
										hgm,
										tApps(tC("CoreGo.FuncLookupEq.mk"), p, fid),
										mkEvalListEq(lhT, args, nd.lh),
										tApps(tC("CoreGo.TidInEq.mk"), newTid, mkList(thTy(), mkTh(nat0, stT, mkLocFree(lhT, vc, fsT)))),
										mkBindParamsEq(emptyH, funcs[4].params, []proof.Term{tApps(tC("CoreGo.Val.int"), mkBV64(3), mkBool(true)), tApp(tC("CoreGo.Val.chan"), nat0)}),
										tApps(tC("CoreGo.VCTickEq.mk"), vc, nat0),
										mkNoExprListGlobalRace(args, vcp, nat0),
										tApps(tC("CoreGo.VCTickEq.mk"), vcp, newTid))
									en1 = introEnabled(c1, c2, hSys, tApps(tC("P.sys_ne_spawn"), mkNil(thTy()), mkTh(nat0, stT, mkLocFree(lhT, vc, fsT)), parentNext, child, mkNil(thTy()), mkGCh(csT, naT), mkGCh(csT, naT)))
								} else {
									_, sp, l2, g2, hSt := mkStepWitness(nd, lhT, vc, fsT, csT, naT, mkBool(false), mkNil(chEntryTy()), mkNil(prodTy(natTy(), natTy())), nat0)
									c2 := mkSysRun(mkList(thTy(), mkTh(nat0, sp, l2)), g2)
									hSys := tApps(tC("CoreGo.SysStep.thread"), p, mkNil(thTy()), mkNil(thTy()), nat0, stT, sp, mkLocFree(lhT, vc, fsT), l2, mkGCh(csT, naT), g2, hSt)
									en1 = introEnabled(c1, c2, hSys, tApps(tC("P.sys_ne_stmt"), mkNil(thTy()), nat0, stT, sp, mkLocFree(lhT, vc, fsT), l2, mkNil(thTy()), mkGCh(csT, naT), g2, mkStmtNe(nd.stmt, sp)))
								}
								return tEqSubst(sysCfgTy(), c1, v("c"), enabledAt, en1, tEqSymm(sysCfgTy(), v("c"), c1, he))
							})
						}), ps[1])
				}, v("k"), v("c"))
			})
		}))
	// 2. P.main_prog : ∀ km r dc cl buf cvc th after, ChanOK 3? -> MainAt -> (cl=false ∧ buf=[]) ∨ Enabled (running (th::after) g)
	mpWrapFix := e.def("P.mpw_fix",
		tPis([]tBnd{{"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"th", thTy()}, {"after", ths},
			{"stT", stmtTy()}, {"lhT", heapTy()}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			gT := mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)
			blocked := tAnd(tEq(boolTy(), v("cl"), mkBool(false)), tEq(bufTy, v("buf"), mkNil(chEntryTy())))
			gl := tOr(blocked, enabledAt(mkSysRun(mkCons(thTy(), v("th"), v("after")), gT)))
			bodyTy := tPi("vc", vcTy(), func(vc proof.Term) proof.Term {
				return tOr(blocked, enabledAt(mkSysRun(mkCons(thTy(), mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT"))), v("after")), gT)))
			})
			return tArrs(tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))) })), bodyTy, gl)
		}),
		tLams([]tBnd{{"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"th", thTy()}, {"after", ths},
			{"stT", stmtTy()}, {"lhT", heapTy()}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			gT := mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)
			blocked := tAnd(tEq(boolTy(), v("cl"), mkBool(false)), tEq(bufTy, v("buf"), mkNil(chEntryTy())))
			gl := tOr(blocked, enabledAt(mkSysRun(mkCons(thTy(), v("th"), v("after")), gT)))
			bodyTy := tPi("vc", vcTy(), func(vc proof.Term) proof.Term {
				return tOr(blocked, enabledAt(mkSysRun(mkCons(thTy(), mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT"))), v("after")), gT)))
			})
			return tLamPrems([]proof.Term{
				tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))) })),
				bodyTy,
			}, func(hp []proof.Term) proof.Term {
				return tExRec(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))) }), gl,
					tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						th1 := mkTh(nat0, v("stT"), mkLocFree(v("lhT"), vc, v("fsT")))
						return tLam("he", tEq(thTy(), v("th"), th1), func(he proof.Term) proof.Term {
							return tEqSubst(thTy(), th1, v("th"), func(z proof.Term) proof.Term { return tOr(blocked, enabledAt(mkSysRun(mkCons(thTy(), z, v("after")), gT))) }, tApp(hp[1], vc), tEqSymm(thTy(), v("th"), th1, he))
						})
					}), hp[0])
			})
		}))
	mpWrapFree := e.def("P.mpw_free",
		tPis([]tBnd{{"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"th", thTy()}, {"after", ths},
			{"stT", stmtTy()}, {"lhf", tArr(valTy(), heapTy())}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			gT := mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)
			blocked := tAnd(tEq(boolTy(), v("cl"), mkBool(false)), tEq(bufTy, v("buf"), mkNil(chEntryTy())))
			gl := tOr(blocked, enabledAt(mkSysRun(mkCons(thTy(), v("th"), v("after")), gT)))
			bodyTy := tPis([]tBnd{{"vc", vcTy()}, {"v10", valTy()}}, func(w func(string) proof.Term) proof.Term {
				return tOr(blocked, enabledAt(mkSysRun(mkCons(thTy(), mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), w("v10")), w("vc"), v("fsT"))), v("after")), gT)))
			})
			return tArrs(tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })) })), bodyTy, gl)
		}),
		tLams([]tBnd{{"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"th", thTy()}, {"after", ths},
			{"stT", stmtTy()}, {"lhf", tArr(valTy(), heapTy())}, {"fsT", listTy(frTy())}}, func(v func(string) proof.Term) proof.Term {
			gT := mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)
			blocked := tAnd(tEq(boolTy(), v("cl"), mkBool(false)), tEq(bufTy, v("buf"), mkNil(chEntryTy())))
			gl := tOr(blocked, enabledAt(mkSysRun(mkCons(thTy(), v("th"), v("after")), gT)))
			bodyTy := tPis([]tBnd{{"vc", vcTy()}, {"v10", valTy()}}, func(w func(string) proof.Term) proof.Term {
				return tOr(blocked, enabledAt(mkSysRun(mkCons(thTy(), mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), w("v10")), w("vc"), v("fsT"))), v("after")), gT)))
			})
			return tLamPrems([]proof.Term{
				tEx(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })) })),
				bodyTy,
			}, func(hp []proof.Term) proof.Term {
				return tExRec(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })) }), gl,
					tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tLam("hv", tEx(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) })), func(hv proof.Term) proof.Term {
							return tExRec(valTy(), tLam("v10", valTy(), func(v10 proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))) }), gl,
								tLam("v10", valTy(), func(v10 proof.Term) proof.Term {
									th1 := mkTh(nat0, v("stT"), mkLocFree(tApp(v("lhf"), v10), vc, v("fsT")))
									return tLam("he", tEq(thTy(), v("th"), th1), func(he proof.Term) proof.Term {
										return tEqSubst(thTy(), th1, v("th"), func(z proof.Term) proof.Term { return tOr(blocked, enabledAt(mkSysRun(mkCons(thTy(), z, v("after")), gT))) }, tApps(hp[1], vc, v10), tEqSymm(thTy(), v("th"), th1, he))
									})
								}), hv)
						})
					}), hp[0])
			})
		}))
	mpRecvOKDef := map[string]proof.Term{}
	mainProgCases := make([]proof.Term, len(mainNodes))
	for i, nd0 := range mainNodes {
		nd := nd0
		stT, fsT := internStmt(nd.stmt), internFS(nd.fs)
		mainProgCases[i] = e.def(fmt.Sprintf("P.main_prog_%d", i),
			tPis([]tBnd{{"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"th", thTy()}, {"after", ths}}, func(v func(string) proof.Term) proof.Term {
				gT := mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)
				return tArr(tApp(mainPreds[i], v("th")),
					tOr(tAnd(tEq(boolTy(), v("cl"), mkBool(false)), tEq(bufTy, v("buf"), mkNil(chEntryTy()))),
						enabledAt(mkSysRun(mkCons(thTy(), v("th"), v("after")), gT))))
			}),
			tLams([]tBnd{{"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"th", thTy()}, {"after", ths}}, func(v func(string) proof.Term) proof.Term {
				gT := mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)
				blocked := tAnd(tEq(boolTy(), v("cl"), mkBool(false)), tEq(bufTy, v("buf"), mkNil(chEntryTy())))
				return tLam("hPred", tApp(mainPreds[i], v("th")), func(hPred proof.Term) proof.Term {
					run := func(vc, v10, he proof.Term) proof.Term {
						lhT := buildLHNode(nd, v10)
						th1 := mkTh(nat0, stT, mkLocFree(lhT, vc, fsT))
						c1 := mkSysRun(mkCons(thTy(), th1, v("after")), gT)
						var enOr proof.Term
						if kind, sp, l2, g2, hSt := mkStepWitness(nd, lhT, vc, fsT, mkCS1(v("cl"), v("buf"), v("cvc")), nat1, v("cl"), v("buf"), v("cvc"), nat0); kind == "step" {
							enOr = tOrInr(blocked, enabledAt(c1), tApps(enStep0K, stT, sp, lhT, vc, fsT, l2, gT, g2, v("after"), hSt, mkStmtNe(nd.stmt, sp)))
						} else if kind == "skip" {
							enOr = tOrInr(blocked, enabledAt(c1), tApps(enSkip0K, lhT, vc, gT, v("after")))
						} else if kind == "recvOk" {
							skey := stT.Name + "|" + fsT.Name
							rokDef, ok := mpRecvOKDef[skey]
							if !ok {
								rokDef = e.def(fmt.Sprintf("P.mp_rok_%d", len(mpRecvOKDef)),
									tPis([]tBnd{{"lhT", heapTy()}, {"vc", vcTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"after", ths}}, func(w func(string) proof.Term) proof.Term {
										gW := mkGCh(mkCS1(w("cl"), w("buf"), w("cvc")), nat1)
										blkW := tAnd(tEq(boolTy(), w("cl"), mkBool(false)), tEq(bufTy, w("buf"), mkNil(chEntryTy())))
										thW := mkTh(nat0, stT, mkLocFree(w("lhT"), w("vc"), fsT))
										_, rLeaf := splitCtx(nd.stmt); _, rAs := tUnfold(rLeaf)
										return tArr(tApps(tC("CoreGo.EvalEq"), w("lhT"), emptyH, rAs[2], mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))), tOr(blkW, enabledAt(mkSysRun(mkCons(thTy(), thW, w("after")), gW))))
									}),
									tLams([]tBnd{{"lhT", heapTy()}, {"vc", vcTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"after", ths}}, func(w func(string) proof.Term) proof.Term {
										lhW, vcW, clW, bufW, cvcW, aftW := w("lhT"), w("vc"), w("cl"), w("buf"), w("cvc"), w("after")
										_, rLeaf := splitCtx(nd.stmt); _, rAs := tUnfold(rLeaf)
										return tLam("hEv", tApps(tC("CoreGo.EvalEq"), lhW, emptyH, rAs[2], mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))), func(hEv proof.Term) proof.Term {
										thW := mkTh(nat0, stT, mkLocFree(lhW, vcW, fsT))
										motB := tLam("b", bufTy, func(b proof.Term) proof.Term {
											gb := mkGCh(mkCS1(clW, b, cvcW), nat1)
											return tOr(tAnd(tEq(boolTy(), clW, mkBool(false)), tEq(bufTy, b, mkNil(chEntryTy()))),
												enabledAt(mkSysRun(mkCons(thTy(), thW, aftW), gb)))
										})
										bNil := tApps(tC("Bool.rec", tL0),
											tLam("cx", boolTy(), func(cx proof.Term) proof.Term {
												gx := mkGCh(mkCS1(cx, mkNil(chEntryTy()), cvcW), nat1)
												return tOr(tAnd(tEq(boolTy(), cx, mkBool(false)), tEq(bufTy, mkNil(chEntryTy()), mkNil(chEntryTy()))),
													enabledAt(mkSysRun(mkCons(thTy(), thW, aftW), gx)))
											}),
											tOrInl(tAnd(tEq(boolTy(), mkBool(false), mkBool(false)), tEq(bufTy, mkNil(chEntryTy()), mkNil(chEntryTy()))),
												enabledAt(mkSysRun(mkCons(thTy(), thW, aftW), mkGCh(mkCS1(mkBool(false), mkNil(chEntryTy()), cvcW), nat1))),
												tAndI(tEq(boolTy(), mkBool(false), mkBool(false)), tEq(bufTy, mkNil(chEntryTy()), mkNil(chEntryTy())), tRefl(boolTy(), mkBool(false)), tRefl(bufTy, mkNil(chEntryTy())))),
											func() proof.Term {
												gCl := mkGCh(mkCS1(mkBool(true), mkNil(chEntryTy()), cvcW), nat1)
												sp, l2, g2, hSt, _ := wrapStepCtx(nd.stmt, lhW, vcW, fsT, mkCS1(mkBool(true), mkNil(chEntryTy()), cvcW), nat1, nat0, func(_ proof.Term, a []proof.Term) (proof.Term, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term) {
													lh1 := tApps(tC("CoreGo.heapWrite"), lhW, a[0], tC("CoreGo.Val.nil"))
													lh2 := tApps(tC("CoreGo.heapWrite"), lh1, a[1], tApp(tC("CoreGo.Val.bool"), mkBool(false)))
													vcJ := tApps(tC("CoreGo.vcJoin"), vcW, cvcW)
													vc2 := tApps(tC("CoreGo.vcTick"), vcJ, nat0)
													csCl := mkCS1(mkBool(true), mkNil(chEntryTy()), cvcW)
													return tC("CoreGo.Stmt.skip"), lh2, vc2, fsT, csCl, nat1,
														tApps(tC("CoreGo.Step.stepChanRecvOkClosed"), p, nat0, a[0], a[1], a[2], nat0, nat2, cvcW,
															lhW, lh1, lh2, emptyDS, pNone, vcW, vcJ, vc2, fsT, emptyH, emptyMu, csCl, emptyAV, emptyPS, nat1, emptyObs,
															hEv,
															tApps(tC("CoreGo.ChanLookupEq.mk"), csCl, nat0),
															tApps(tC("CoreGo.VCJoinEq.mk"), vcW, cvcW),
															tApps(tC("CoreGo.VCTickEq.mk"), vcJ, nat0),
															tApps(tC("CoreGo.HeapWriteEq.mk"), lhW, a[0], tC("CoreGo.Val.nil")),
															tApps(tC("CoreGo.HeapWriteEq.mk"), lh1, a[1], tApp(tC("CoreGo.Val.bool"), mkBool(false))))
												})
												cCl := mkSysRun(mkCons(thTy(), thW, aftW), gCl)
												return tOrInr(tAnd(tEq(boolTy(), mkBool(true), mkBool(false)), tEq(bufTy, mkNil(chEntryTy()), mkNil(chEntryTy()))), enabledAt(cCl),
													tApps(enStep0K, stT, sp, lhW, vcW, fsT, l2, gCl, g2, aftW, hSt, mkStmtNe(nd.stmt, sp)))
											}(),
											clW)
										bCons := tLam("hd", chEntryTy(), func(hd proof.Term) proof.Term {
											return tLam("rest", bufTy, func(rest proof.Term) proof.Term {
												return tLam("_", tApp(motB, rest), func(proof.Term) proof.Term {
													motP := tLam("p", chEntryTy(), func(px proof.Term) proof.Term {
														bP := mkCons(chEntryTy(), px, rest)
														return tOr(tAnd(tEq(boolTy(), clW, mkBool(false)), tEq(bufTy, bP, mkNil(chEntryTy()))),
															enabledAt(mkSysRun(mkCons(thTy(), thW, aftW), mkGCh(mkCS1(clW, bP, cvcW), nat1))))
													})
													return tApps(tC("Prod.rec", tL0), valTy(), vcTy(), motP,
														tLam("val", valTy(), func(val proof.Term) proof.Term {
															return tLam("mvc", vcTy(), func(mvc proof.Term) proof.Term {
																pair := mkPair(valTy(), vcTy(), val, mvc)
																bFull := mkCons(chEntryTy(), pair, rest)
																gFull := mkGCh(mkCS1(clW, bFull, cvcW), nat1)
																sp, l2, g2, hSt, _ := wrapStepCtx(nd.stmt, lhW, vcW, fsT, mkCS1(clW, bFull, cvcW), nat1, nat0, func(_ proof.Term, a []proof.Term) (proof.Term, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term) {
																	lh1 := tApps(tC("CoreGo.heapWrite"), lhW, a[0], val)
																	lh2 := tApps(tC("CoreGo.heapWrite"), lh1, a[1], tApp(tC("CoreGo.Val.bool"), mkBool(true)))
																	vcJ := tApps(tC("CoreGo.vcJoin"), vcW, mvc)
																	vc2 := tApps(tC("CoreGo.vcTick"), vcJ, nat0)
																	csF := mkCS1(clW, bFull, cvcW)
																	cs2 := mkCS1(clW, rest, cvcW)
																	return tC("CoreGo.Stmt.skip"), lh2, vc2, fsT, cs2, nat1,
																		tApps(tC("CoreGo.Step.stepChanRecvOk"), p, nat0, a[0], a[1], a[2], nat0, nat2, clW, val, mvc, rest, cvcW,
																			lhW, lh1, lh2, emptyDS, pNone, vcW, vcJ, vc2, fsT, emptyH, emptyMu, csF, cs2, emptyAV, emptyPS, nat1, emptyObs,
																			hEv,
																			tApps(tC("CoreGo.ChanLookupEq.mk"), csF, nat0),
																			tApps(tC("CoreGo.VCJoinEq.mk"), vcW, mvc),
																			tApps(tC("CoreGo.VCTickEq.mk"), vcJ, nat0),
																			tApps(tC("CoreGo.HeapWriteEq.mk"), lhW, a[0], val),
																			tApps(tC("CoreGo.HeapWriteEq.mk"), lh1, a[1], tApp(tC("CoreGo.Val.bool"), mkBool(true))),
																			tApps(tC("CoreGo.ChanWriteEq.mk"), csF, nat0, tApps(tC("CoreGo.ChanState.mk"), nat2, clW, rest, cvcW)))
																})
																cFull := mkSysRun(mkCons(thTy(), thW, aftW), gFull)
																return tOrInr(tAnd(tEq(boolTy(), clW, mkBool(false)), tEq(bufTy, bFull, mkNil(chEntryTy()))), enabledAt(cFull),
																	tApps(enStep0K, stT, sp, lhW, vcW, fsT, l2, gFull, g2, aftW, hSt, mkStmtNe(nd.stmt, sp)))
															})
														}), hd)
												})
											})
										})
										return tApps(tC("List.rec", tL0), chEntryTy(), motB, bNil, bCons, bufW)
										})
									}))
								mpRecvOKDef[skey] = rokDef
							}
							_, rLeaf := splitCtx(nd.stmt); _, rAs := tUnfold(rLeaf)
							_, hEv := evalEqBuild(lhT, rAs[2], nd.lh)
							enOr = tApps(rokDef, lhT, vc, v("cl"), v("buf"), v("cvc"), v("after"), hEv)
						} else {
							panic("mainProg unexpected kind: " + kind)
						}
						_ = he
						return enOr
					}
					if nd.free10 {
						lhfC, _ := tUnfold(buildLHFree10(nd.lh, nat0))
						return tApps(mpWrapFree, v("cl"), v("buf"), v("cvc"), v("th"), v("after"), stT, lhfC, fsT, hPred,
							tLams([]tBnd{{"vc", vcTy()}, {"v10", valTy()}}, func(w func(string) proof.Term) proof.Term { return run(w("vc"), w("v10"), proof.Term{}) }))
					}
					lhT := buildLHNode(nd, proof.Term{})
					return tApps(mpWrapFix, v("cl"), v("buf"), v("cvc"), v("th"), v("after"), stT, lhT, fsT, hPred,
						tLam("vc", vcTy(), func(vc proof.Term) proof.Term { return run(vc, proof.Term{}, proof.Term{}) }))
				})
			}))
	}
	mainProg := e.def("P.main_prog",
		tPis([]tBnd{{"km", natTy()}, {"r", natTy()}, {"dc", boolTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"th", thTy()}, {"after", ths}}, func(v func(string) proof.Term) proof.Term {
			gT := mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)
			return tArr(tApps(mainAt, v("km"), v("r"), v("dc"), v("th")),
				tOr(tAnd(tEq(boolTy(), v("cl"), mkBool(false)), tEq(bufTy, v("buf"), mkNil(chEntryTy()))),
					enabledAt(mkSysRun(mkCons(thTy(), v("th"), v("after")), gT))))
		}),
		tLams([]tBnd{{"km", natTy()}, {"r", natTy()}, {"dc", boolTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"th", thTy()}, {"after", ths}}, func(v func(string) proof.Term) proof.Term {
			gT := mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)
			blocked := tAnd(tEq(boolTy(), v("cl"), mkBool(false)), tEq(bufTy, v("buf"), mkNil(chEntryTy())))
			gl := tOr(blocked, enabledAt(mkSysRun(mkCons(thTy(), v("th"), v("after")), gT)))
			return tLam("hm", tApps(mainAt, v("km"), v("r"), v("dc"), v("th")), func(hm proof.Term) proof.Term {
				return elimOrNamed(mainOrTree, hm, gl, func(i int, hi proof.Term) proof.Term {
					nd := mainNodes[i]
					ps := andElim([]proof.Term{tEq(natTy(), v("km"), rewriteBVs(mkNat(nd.rank))), tEq(natTy(), v("r"), rewriteBVs(mkNat(nd.recvd))), tEq(boolTy(), v("dc"), mkBool(nd.doneCl)), tApp(mainPreds[i], v("th"))}, hi)
					return tApps(mainProgCases[i], v("cl"), v("buf"), v("cvc"), v("th"), v("after"), ps[3])
				}, v("km"), v("r"), v("dc"), v("th"))
			})
		}))
	// 3. P.prod_prog : ∀ kp s r cl buf cvc th before, ChanOK -> ProdAt -> (∃ e0 e1, buf = [e0, e1]) ∨ Enabled (running (before ++ [th]) g)
	_ = e.def("P.ppw",
		tPis([]tBnd{{"s", natTy()}, {"r", natTy()}, {"cl", boolTy()}, {"clCur", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"th", thTy()}, {"before", ths}, {"stT", stmtTy()}, {"lhT", heapTy()}}, func(v func(string) proof.Term) proof.Term {
			gT := mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)
			full := tEx(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term { return tEx(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, v("buf"), mkList(chEntryTy(), e0, e1)) })) }))
			bodyTy := tPis([]tBnd{{"tx", natTy()}, {"vx", vcTy()}}, func(w func(string) proof.Term) proof.Term {
				th1 := mkTh(w("tx"), v("stT"), mkLocFree(v("lhT"), w("vx"), emptyFS))
				return tOr(full, enabledAt(mkSysRun(lApp(v("before"), mkList(thTy(), th1)), mkGCh(mkCS1(v("clCur"), v("buf"), v("cvc")), nat1))))
			})
			return tArrs(
				tEq(boolTy(), v("cl"), v("clCur")),
				tEx(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) })) })),
				bodyTy,
				tOr(full, enabledAt(mkSysRun(lApp(v("before"), mkList(thTy(), v("th"))), gT))))
		}),
		tLams([]tBnd{{"s", natTy()}, {"r", natTy()}, {"cl", boolTy()}, {"clCur", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"th", thTy()}, {"before", ths}, {"stT", stmtTy()}, {"lhT", heapTy()}}, func(v func(string) proof.Term) proof.Term {
			gT := mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)
			full := tEx(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term { return tEx(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, v("buf"), mkList(chEntryTy(), e0, e1)) })) }))
			gl := tOr(full, enabledAt(mkSysRun(lApp(v("before"), mkList(thTy(), v("th"))), gT)))
			bodyTy := tPis([]tBnd{{"tx", natTy()}, {"vx", vcTy()}}, func(w func(string) proof.Term) proof.Term {
				th1 := mkTh(w("tx"), v("stT"), mkLocFree(v("lhT"), w("vx"), emptyFS))
				return tOr(full, enabledAt(mkSysRun(lApp(v("before"), mkList(thTy(), th1)), mkGCh(mkCS1(v("clCur"), v("buf"), v("cvc")), nat1))))
			})
			return tLamPrems([]proof.Term{
				tEq(boolTy(), v("cl"), v("clCur")),
				tEx(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) })) })),
				bodyTy,
			}, func(hp []proof.Term) proof.Term {
				return tExRec(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) })) }), gl,
					tLam("tx", natTy(), func(tx proof.Term) proof.Term {
						return tLam("ht", tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) })), func(ht proof.Term) proof.Term {
							return tExRec(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))) }), gl,
								tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
									th1 := mkTh(tx, v("stT"), mkLocFree(v("lhT"), vx, emptyFS))
									return tLam("he", tEq(thTy(), v("th"), th1), func(he proof.Term) proof.Term {
										e1 := tEqSubst(boolTy(), v("clCur"), v("cl"), func(z proof.Term) proof.Term { return tOr(full, enabledAt(mkSysRun(lApp(v("before"), mkList(thTy(), th1)), mkGCh(mkCS1(z, v("buf"), v("cvc")), nat1)))) }, tApps(hp[2], tx, vx), tEqSymm(boolTy(), v("cl"), v("clCur"), hp[0]))
										return tEqSubst(thTy(), th1, v("th"), func(z proof.Term) proof.Term { return tOr(full, enabledAt(mkSysRun(lApp(v("before"), mkList(thTy(), z)), gT))) }, e1, tEqSymm(thTy(), v("th"), th1, he))
									})
								}), ht)
						})
					}), hp[1])
			})
		}))
	ppSendDef := map[string]proof.Term{}
	prodProgCases := make([]proof.Term, len(prodNodes))
	for i, nd0 := range prodNodes {
		nd := nd0
		stT := internStmt(nd.stmt)
		lhT := intern("lh", heapTy(), buildLHWithFree10(nd.lh, false, proof.Term{}))
		clCur := mkBool(nd.closed)
		sC := rewriteBVs(mkNat(nd.sent))
		prodProgCases[i] = e.def(fmt.Sprintf("P.prod_prog_%d", i),
			tPis([]tBnd{{"r", natTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"th", thTy()}, {"before", ths}}, func(v func(string) proof.Term) proof.Term {
				gT := mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)
				full := tEx(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term { return tEx(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, v("buf"), mkList(chEntryTy(), e0, e1)) })) }))
				return tArrs(
					tApps(chanOKDef, sC, v("r"), v("cl"), v("buf")),
					tEq(boolTy(), v("cl"), clCur),
					tApp(prodPreds[i], v("th")),
					tOr(full, enabledAt(mkSysRun(lApp(v("before"), mkList(thTy(), v("th"))), gT))))
			}),
			tLams([]tBnd{{"r", natTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"th", thTy()}, {"before", ths}}, func(v func(string) proof.Term) proof.Term {
				gT := mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)
				full := tEx(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term { return tEx(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, v("buf"), mkList(chEntryTy(), e0, e1)) })) }))
				gl := tOr(full, enabledAt(mkSysRun(lApp(v("before"), mkList(thTy(), v("th"))), gT)))
				return tLamPrems([]proof.Term{
					tApps(chanOKDef, sC, v("r"), v("cl"), v("buf")),
					tEq(boolTy(), v("cl"), clCur),
					tApp(prodPreds[i], v("th")),
				}, func(hp []proof.Term) proof.Term {
					return tExRec(natTy(), tLam("tx", natTy(), func(tx proof.Term) proof.Term { return tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(tx, stT, mkLocFree(lhT, vx, emptyFS))) })) }), gl,
						tLam("tx", natTy(), func(tx proof.Term) proof.Term {
							return tLam("ht", tEx(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(tx, stT, mkLocFree(lhT, vx, emptyFS))) })), func(ht proof.Term) proof.Term {
								return tExRec(vcTy(), tLam("vx", vcTy(), func(vx proof.Term) proof.Term { return tEq(thTy(), v("th"), mkTh(tx, stT, mkLocFree(lhT, vx, emptyFS))) }), gl,
									tLam("vx", vcTy(), func(vx proof.Term) proof.Term {
										return tLam("he", tEq(thTy(), v("th"), mkTh(tx, stT, mkLocFree(lhT, vx, emptyFS))), func(he proof.Term) proof.Term {
											th1 := mkTh(tx, stT, mkLocFree(lhT, vx, emptyFS))
											g1 := mkGCh(mkCS1(clCur, v("buf"), v("cvc")), nat1)
											c1 := mkSysRun(lApp(v("before"), mkList(thTy(), th1)), g1)
											var enOr proof.Term
											if kind, sp, l2, g2, hSt := mkStepWitness(nd, lhT, vx, emptyFS, mkCS1(clCur, v("buf"), v("cvc")), nat1, clCur, v("buf"), v("cvc"), tx); kind == "step" {
												enOr = tOrInr(full, enabledAt(c1), tApps(enStepK, v("before"), tx, stT, sp, lhT, vx, emptyFS, l2, g1, g2, hSt, mkStmtNe(nd.stmt, sp)))
											} else if kind == "skip" {
												enOr = tOrInr(full, enabledAt(c1), tApps(enSkipK, v("before"), tx, lhT, vx, g1))
											} else if kind == "send" {
												_, sLeaf := splitCtx(nd.stmt); _, sAs := tUnfold(sLeaf)
												valC := rewriteBVs(tEvalExprGo(nd.lh, nil, sAs[1]))
												skey := stT.Name
												sdDef, ok := ppSendDef[skey]
												if !ok {
													sdDef = e.def(fmt.Sprintf("P.pp_send_%d", len(ppSendDef)),
														tPis([]tBnd{{"sC", natTy()}, {"r", natTy()}, {"lhT", heapTy()}, {"val", valTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"tx", natTy()}, {"vx", vcTy()}, {"before", ths}}, func(w func(string) proof.Term) proof.Term {
															thW := mkTh(w("tx"), stT, mkLocFree(w("lhT"), w("vx"), emptyFS))
															fullW := tEx(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term { return tEx(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, w("buf"), mkList(chEntryTy(), e0, e1)) })) }))
															return tArrs(
																tApps(chanBufDef, w("sC"), w("r"), w("buf")),
																tApps(tC("CoreGo.EvalEq"), w("lhT"), emptyH, sAs[0], mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))),
																tApps(tC("CoreGo.EvalEq"), w("lhT"), emptyH, sAs[1], mkSome(valTy(), w("val"))),
																tOr(fullW, enabledAt(mkSysRun(lApp(w("before"), mkList(thTy(), thW)), mkGCh(mkCS1(mkBool(false), w("buf"), w("cvc")), nat1)))))
														}),
														tLams([]tBnd{{"sC", natTy()}, {"r", natTy()}, {"lhT", heapTy()}, {"val", valTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"tx", natTy()}, {"vx", vcTy()}, {"before", ths}}, func(w func(string) proof.Term) proof.Term {
															sCW, rW, lhW, valW, bufW, cvcW, txW, vxW, befW := w("sC"), w("r"), w("lhT"), w("val"), w("buf"), w("cvc"), w("tx"), w("vx"), w("before")
															thW := mkTh(txW, stT, mkLocFree(lhW, vxW, emptyFS))
															fullW := tEx(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term { return tEx(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, bufW, mkList(chEntryTy(), e0, e1)) })) }))
															cW := mkSysRun(lApp(befW, mkList(thTy(), thW)), mkGCh(mkCS1(mkBool(false), bufW, cvcW), nat1))
															return tLamPrems([]proof.Term{
																tApps(chanBufDef, sCW, rW, bufW),
																tApps(tC("CoreGo.EvalEq"), lhW, emptyH, sAs[0], mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), nat0))),
																tApps(tC("CoreGo.EvalEq"), lhW, emptyH, sAs[1], mkSome(valTy(), valW)),
															}, func(hq []proof.Term) proof.Term {
																mkSendCase := func(b proof.Term) proof.Term {
																	gb := mkGCh(mkCS1(mkBool(false), b, cvcW), nat1)
																	sp, l2, g2, hSt, _ := wrapStepCtx(nd.stmt, lhW, vxW, emptyFS, mkCS1(mkBool(false), b, cvcW), nat1, txW, func(_ proof.Term, a []proof.Term) (proof.Term, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term) {
																		vc2 := tApps(tC("CoreGo.vcTick"), vxW, txW)
																		newBuf := tApps(tC("List.append"), chEntryTy(), b, mkList(chEntryTy(), mkPair(valTy(), vcTy(), valW, vc2)))
																		csF := mkCS1(mkBool(false), b, cvcW)
																		cs2 := mkCS1(mkBool(false), newBuf, cvcW)
																		return tC("CoreGo.Stmt.skip"), lhW, vc2, emptyFS, cs2, nat1,
																			tApps(tC("CoreGo.Step.stepChanSend"), p, txW, a[0], a[1], nat0, valW, nat2, b, cvcW,
																				lhW, emptyDS, pNone, vxW, vc2, emptyFS, emptyH, emptyMu, csF, cs2, emptyAV, emptyPS, nat1, emptyObs,
																				hq[1], hq[2],
																				tApps(tC("CoreGo.ChanLookupEq.mk"), csF, nat0),
																				tApps(tC("CoreGo.LenLtbEq.mk"), b, nat2),
																				tApps(tC("CoreGo.VCTickEq.mk"), vxW, txW),
																				tApps(tC("CoreGo.ChanWriteEq.mk"), csF, nat0, tApps(tC("CoreGo.ChanState.mk"), nat2, mkBool(false), newBuf, cvcW)))
																	})
																	cb := mkSysRun(lApp(befW, mkList(thTy(), thW)), gb)
																	return tOrInr(tEx(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term { return tEx(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, b, mkList(chEntryTy(), e0, e1)) })) })), enabledAt(cb),
																		tApps(enStepK, befW, txW, stT, sp, lhW, vxW, emptyFS, l2, gb, g2, hSt, mkStmtNe(nd.stmt, sp)))
																}
																sr1 := tApp(tC("Nat.succ"), rW)
																sr2 := tApp(tC("Nat.succ"), sr1)
																c0 := tAnd(tEq(natTy(), sCW, rW), buf0P(bufW))
																c1b := tAnd(tEq(natTy(), sCW, sr1), buf1P(bufW))
																c2b := tAnd(tEq(natTy(), sCW, sr2), buf2P(bufW))
																return tOrRec(c0, tOr(c1b, c2b), tOr(fullW, enabledAt(cW)),
																	tLam("h0", c0, func(h0 proof.Term) proof.Term {
																		hb := tAndR(tEq(natTy(), sCW, rW), buf0P(bufW), h0)
																		return tEqSubst(bufTy, mkNil(chEntryTy()), bufW, func(z proof.Term) proof.Term { return tOr(tEx(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term { return tEx(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, z, mkList(chEntryTy(), e0, e1)) })) })), enabledAt(mkSysRun(lApp(befW, mkList(thTy(), thW)), mkGCh(mkCS1(mkBool(false), z, cvcW), nat1)))) }, mkSendCase(mkNil(chEntryTy())), tEqSymm(bufTy, bufW, mkNil(chEntryTy()), hb))
																	}),
																	tLam("h12", tOr(c1b, c2b), func(h12 proof.Term) proof.Term {
																		return tOrRec(c1b, c2b, tOr(fullW, enabledAt(cW)),
																			tLam("h1", c1b, func(h1 proof.Term) proof.Term {
																				hb := tAndR(tEq(natTy(), sCW, sr1), buf1P(bufW), h1)
																				return tExRec(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term { return tEq(bufTy, bufW, mkList(chEntryTy(), e0)) }), tOr(fullW, enabledAt(cW)),
																					tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term {
																						return tLam("he0", tEq(bufTy, bufW, mkList(chEntryTy(), e0)), func(he0 proof.Term) proof.Term {
																							return tEqSubst(bufTy, mkList(chEntryTy(), e0), bufW, func(z proof.Term) proof.Term { return tOr(tEx(chEntryTy(), tLam("e0", chEntryTy(), func(x0 proof.Term) proof.Term { return tEx(chEntryTy(), tLam("e1", chEntryTy(), func(x1 proof.Term) proof.Term { return tEq(bufTy, z, mkList(chEntryTy(), x0, x1)) })) })), enabledAt(mkSysRun(lApp(befW, mkList(thTy(), thW)), mkGCh(mkCS1(mkBool(false), z, cvcW), nat1)))) }, mkSendCase(mkList(chEntryTy(), e0)), tEqSymm(bufTy, bufW, mkList(chEntryTy(), e0), he0))
																						})
																					}), hb)
																			}),
																			tLam("h2", c2b, func(h2 proof.Term) proof.Term {
																				return tOrInl(fullW, enabledAt(cW), tAndR(tEq(natTy(), sCW, sr2), buf2P(bufW), h2))
																			}), h12)
																	}), hq[0])
															})
														}))
													ppSendDef[skey] = sdDef
												}
												hBufS := tAndL(tApps(chanBufDef, sC, v("r"), v("buf")), tAnd(natLe(sC, nat3), tArr(tEq(boolTy(), v("cl"), mkBool(true)), tEq(natTy(), sC, nat3))), hp[0])
												_, hEv0 := evalEqBuild(lhT, sAs[0], nd.lh)
												_, hEv1 := evalEqBuild(lhT, sAs[1], nd.lh)
												enOr = tApps(sdDef, sC, v("r"), lhT, valC, v("buf"), v("cvc"), tx, vx, v("before"), hBufS, hEv0, hEv1)
											} else {
												panic("prodProg unexpected kind: " + kind)
											}
											enOr = tEqSubst(boolTy(), clCur, v("cl"), func(z proof.Term) proof.Term { return tOr(full, enabledAt(mkSysRun(lApp(v("before"), mkList(thTy(), th1)), mkGCh(mkCS1(z, v("buf"), v("cvc")), nat1)))) }, enOr, tEqSymm(boolTy(), v("cl"), clCur, hp[1]))
											return tEqSubst(thTy(), th1, v("th"), func(z proof.Term) proof.Term { return tOr(full, enabledAt(mkSysRun(lApp(v("before"), mkList(thTy(), z)), gT))) }, enOr, tEqSymm(thTy(), v("th"), th1, he))
										})
									}), ht)
							})
						}), hp[2])
				})
			}))
	}
	prodProg := e.def("P.prod_prog",
		tPis([]tBnd{{"kp", natTy()}, {"s", natTy()}, {"r", natTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"th", thTy()}, {"before", ths}}, func(v func(string) proof.Term) proof.Term {
			gT := mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)
			full := tEx(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term { return tEx(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, v("buf"), mkList(chEntryTy(), e0, e1)) })) }))
			return tArr(tApps(chanOKDef, v("s"), v("r"), v("cl"), v("buf")),
				tArr(tApps(prodAt, v("kp"), v("s"), v("cl"), v("th")),
					tOr(full, enabledAt(mkSysRun(lApp(v("before"), mkList(thTy(), v("th"))), gT)))))
		}),
		tLams([]tBnd{{"kp", natTy()}, {"s", natTy()}, {"r", natTy()}, {"cl", boolTy()}, {"buf", bufTy}, {"cvc", vcTy()}, {"th", thTy()}, {"before", ths}}, func(v func(string) proof.Term) proof.Term {
			gT := mkGCh(mkCS1(v("cl"), v("buf"), v("cvc")), nat1)
			full := tEx(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term { return tEx(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, v("buf"), mkList(chEntryTy(), e0, e1)) })) }))
			gl := tOr(full, enabledAt(mkSysRun(lApp(v("before"), mkList(thTy(), v("th"))), gT)))
			return tLamPrems([]proof.Term{tApps(chanOKDef, v("s"), v("r"), v("cl"), v("buf")), tApps(prodAt, v("kp"), v("s"), v("cl"), v("th"))}, func(hp []proof.Term) proof.Term {
				return elimOrNamed(prodOrTree, hp[1], gl, func(i int, hi proof.Term) proof.Term {
					nd := prodNodes[i]
					sC := rewriteBVs(mkNat(nd.sent))
					ps := andElim([]proof.Term{tEq(natTy(), v("kp"), rewriteBVs(mkNat(nd.rank))), tEq(natTy(), v("s"), sC), tEq(boolTy(), v("cl"), mkBool(nd.closed)), tApp(prodPreds[i], v("th"))}, hi)
					hchS := tEqSubst(natTy(), v("s"), sC, func(z proof.Term) proof.Term { return tApps(chanOKDef, z, v("r"), v("cl"), v("buf")) }, hp[0], ps[1])
					return tApps(prodProgCases[i], v("r"), v("cl"), v("buf"), v("cvc"), v("th"), v("before"), hchS, ps[2], ps[3])
				}, v("kp"), v("s"), v("cl"), v("th"))
			})
		}))
	// 4. P.progress : ∀ k c, InvAt k c -> (¬∃ g, c = terminated g) -> Enabled progAct c
	progressDef := e.def("P.progress",
		tPis([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArr(tApps(invAt, v("k"), v("c")),
				tArr(tNot(tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), v("c"), tApp(tC("CoreGo.SysConfig.terminated"), g)) }))),
					enabledAt(v("c"))))
		}),
		tLams([]tBnd{{"k", natTy()}, {"c", sysCfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApps(invAt, v("k"), v("c")),
				tNot(tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), v("c"), tApp(tC("CoreGo.SysConfig.terminated"), g)) }))),
			}, func(hp []proof.Term) proof.Term {
				gl := enabledAt(v("c"))
				return elimOrChain(invParts(v("k"), v("c")), hp[0], gl, func(i int, hi proof.Term) proof.Term {
					switch i {
					case 0: // PreAt
						return tApps(preProg, v("k"), v("c"), hi)
					case 1: // PostAt
						return exElimH(postTys, postNms, func(w []proof.Term) proof.Term { return postBody(v("k"), v("c"), w) }, hi, gl, func(w []proof.Term, hw proof.Term) proof.Term {
							km, kp, s, r, cl, dc, buf, cvc, tm, tp := w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7], w[8], w[9]
							gT := mkGCh(mkCS1(cl, buf, cvc), nat1)
							c1 := mkSysRun(mkList(thTy(), tm, tp), gT)
							ps := andElim([]proof.Term{tEq(natTy(), v("k"), natAdd(km, kp)), tEq(sysCfgTy(), v("c"), c1), tApps(chanOKDef, s, r, cl, buf), tArr(tEq(boolTy(), dc, mkBool(true)), tEq(boolTy(), cl, mkBool(true))), tApps(mainAt, km, r, dc, tm), tApps(prodAt, kp, s, cl, tp)}, hw)
							hmP := tApps(mainProg, km, r, dc, cl, buf, cvc, tm, mkList(thTy(), tp), ps[4])
							blocked := tAnd(tEq(boolTy(), cl, mkBool(false)), tEq(bufTy, buf, mkNil(chEntryTy())))
							full := tEx(chEntryTy(), tLam("e0", chEntryTy(), func(e0 proof.Term) proof.Term { return tEx(chEntryTy(), tLam("e1", chEntryTy(), func(e1 proof.Term) proof.Term { return tEq(bufTy, buf, mkList(chEntryTy(), e0, e1)) })) }))
							en1 := tOrRec(blocked, enabledAt(c1), enabledAt(c1),
								tLam("hb", blocked, func(hb proof.Term) proof.Term {
									hNil := tAndR(tEq(boolTy(), cl, mkBool(false)), tEq(bufTy, buf, mkNil(chEntryTy())), hb)
									hpP := tApps(prodProg, kp, s, r, cl, buf, cvc, tp, mkList(thTy(), tm), ps[2], ps[5])
									return tOrRec(full, enabledAt(c1), enabledAt(c1),
										tLam("hf", full, func(hf proof.Term) proof.Term {
											return exElimH([]proof.Term{chEntryTy(), chEntryTy()}, []string{"e0", "e1"}, func(u []proof.Term) proof.Term { return tEq(bufTy, buf, mkList(chEntryTy(), u[0], u[1])) }, hf, enabledAt(c1), func(u []proof.Term, hu proof.Term) proof.Term {
												bad := tEqTrans(bufTy, mkNil(chEntryTy()), buf, mkList(chEntryTy(), u[0], u[1]), tEqSymm(bufTy, buf, mkNil(chEntryTy()), hNil), hu)
												return tFalseRec(enabledAt(c1), tEqSubst(bufTy, mkNil(chEntryTy()), mkList(chEntryTy(), u[0], u[1]), isNilE, tTrueIntro(), bad))
											})
										}),
										tLam("he", enabledAt(c1), func(he proof.Term) proof.Term { return he }), hpP)
								}),
								tLam("he", enabledAt(c1), func(he proof.Term) proof.Term { return he }), hmP)
							return tEqSubst(sysCfgTy(), c1, v("c"), enabledAt, en1, tEqSymm(sysCfgTy(), v("c"), c1, ps[1]))
						})
					case 2: // OnlyMainAt
						return exElimH(onlyMainTys, onlyMainNms, func(w []proof.Term) proof.Term { return onlyMainBody(v("k"), v("c"), w) }, hi, gl, func(w []proof.Term, hw proof.Term) proof.Term {
							r, dc, buf, cvc, tm := w[0], w[1], w[2], w[3], w[4]
							gT := mkGCh(mkCS1(mkBool(true), buf, cvc), nat1)
							c1 := mkSysRun(mkList(thTy(), tm), gT)
							ps := andElim([]proof.Term{tEq(sysCfgTy(), v("c"), c1), tApps(chanOKDef, nat3, r, mkBool(true), buf), tApps(mainAt, v("k"), r, dc, tm)}, hw)
							hmP := tApps(mainProg, v("k"), r, dc, mkBool(true), buf, cvc, tm, mkNil(thTy()), ps[2])
							blocked := tAnd(tEq(boolTy(), mkBool(true), mkBool(false)), tEq(bufTy, buf, mkNil(chEntryTy())))
							en1 := tOrRec(blocked, enabledAt(c1), enabledAt(c1),
								tLam("hb", blocked, func(hb proof.Term) proof.Term { return tFalseRec(enabledAt(c1), boolFT(tEqSymm(boolTy(), mkBool(true), mkBool(false), tAndL(tEq(boolTy(), mkBool(true), mkBool(false)), tEq(bufTy, buf, mkNil(chEntryTy())), hb)))) }),
								tLam("he", enabledAt(c1), func(he proof.Term) proof.Term { return he }), hmP)
							return tEqSubst(sysCfgTy(), c1, v("c"), enabledAt, en1, tEqSymm(sysCfgTy(), v("c"), c1, ps[0]))
						})
					case 3: // OnlyProdAt
						return exElimH(onlyProdTys, onlyProdNms, func(w []proof.Term) proof.Term { return onlyProdBody(v("k"), v("c"), w) }, hi, gl, func(w []proof.Term, hw proof.Term) proof.Term {
							buf, cvc, tp := w[0], w[1], w[2]
							gT := mkGCh(mkCS1(mkBool(true), buf, cvc), nat1)
							c1 := mkSysRun(mkList(thTy(), tp), gT)
							eqC := tAndL(tEq(sysCfgTy(), v("c"), c1), tApps(prodAt, v("k"), nat3, mkBool(true), tp), hw)
							hpr := tAndR(tEq(sysCfgTy(), v("c"), c1), tApps(prodAt, v("k"), nat3, mkBool(true), tp), hw)
							en1 := elimOrNamed(prodOrTree, hpr, enabledAt(c1), func(j int, hj proof.Term) proof.Term {
								nd := prodNodes[j]
								ps := andElim([]proof.Term{tEq(natTy(), v("k"), rewriteBVs(mkNat(nd.rank))), tEq(natTy(), nat3, rewriteBVs(mkNat(nd.sent))), tEq(boolTy(), mkBool(true), mkBool(nd.closed)), tApp(prodPreds[j], tp)}, hj)
								if !nd.closed {
									return tFalseRec(enabledAt(c1), boolFT(tEqSymm(boolTy(), mkBool(true), mkBool(false), ps[2])))
								}
								lhSk := intern("lh", heapTy(), buildLHWithFree10(nd.lh, false, proof.Term{}))
								return exElimH([]proof.Term{natTy(), vcTy()}, []string{"tx", "vx"}, func(u []proof.Term) proof.Term { return tEq(thTy(), tp, mkTh(u[0], tC("CoreGo.Stmt.skip"), mkLocFree(lhSk, u[1], emptyFS))) }, ps[3], enabledAt(c1), func(u []proof.Term, he proof.Term) proof.Term {
									th1 := mkTh(u[0], tC("CoreGo.Stmt.skip"), mkLocFree(lhSk, u[1], emptyFS))
									cSk := mkSysRun(mkList(thTy(), th1), gT)
									c2 := mkSysRun(mkNil(thTy()), gT)
									hSys := tApps(tC("CoreGo.SysStep.doneSkip"), p, mkNil(thTy()), mkNil(thTy()), u[0], lhSk, u[1], gT)
									return tEqSubst(thTy(), th1, tp, func(z proof.Term) proof.Term { return enabledAt(mkSysRun(mkList(thTy(), z), gT)) }, introEnabled(cSk, c2, hSys, tApps(tC("P.sys_ne_drop"), mkNil(thTy()), th1, mkNil(thTy()), gT, gT)), tEqSymm(thTy(), tp, th1, he))
								})
							}, v("k"), nat3, mkBool(true), tp)
							return tEqSubst(sysCfgTy(), c1, v("c"), enabledAt, en1, tEqSymm(sysCfgTy(), v("c"), c1, eqC))
						})
					case 4: // EmptyAt
						hEx := tAndR(tEq(natTy(), v("k"), nat1), tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), v("c"), mkSysRun(mkNil(thTy()), g)) })), hi)
						return tExRec(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), v("c"), mkSysRun(mkNil(thTy()), g)) }), gl,
							tLam("g", gTy(), func(g proof.Term) proof.Term {
								c1 := mkSysRun(mkNil(thTy()), g)
								c2 := tApp(tC("CoreGo.SysConfig.terminated"), g)
								return tLam("he", tEq(sysCfgTy(), v("c"), c1), func(he proof.Term) proof.Term {
									hNe := tLam("ht", tEq(sysCfgTy(), c1, c2), func(ht proof.Term) proof.Term {
										return sysRunNeTerm(mkNil(thTy()), g, g, ht)
									})
									return tEqSubst(sysCfgTy(), c1, v("c"), enabledAt, introEnabled(c1, c2, tApps(tC("CoreGo.SysStep.terminate"), p, g), hNe), tEqSymm(sysCfgTy(), v("c"), c1, he))
								})
							}), hEx)
					default: // TermAt
						hEx := tAndR(tEq(natTy(), v("k"), nat0), tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), v("c"), tApp(tC("CoreGo.SysConfig.terminated"), g)) })), hi)
						return tFalseRec(gl, tApp(hp[1], hEx))
					}
				})
			})
		}))

	// 5. P.wf_aux + AddTheorem("VerifyPipelineDelivers", prop, prfTerm)
	trTy := tC("CoreGo.InfTrace")
	fairTy := tApps(tC("CoreGo.FairInfTrace"), p, tC("CoreGo.Fairness.weakFair"), progAct)
	doneProp := func(tr proof.Term) proof.Term {
		return tEx(natTy(), tLam("n", natTy(), func(n proof.Term) proof.Term {
			return tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), tApp(tr, n), tApp(tC("CoreGo.SysConfig.terminated"), g)) }))
		}))
	}
	invLe := func(tr, r, i proof.Term) proof.Term {
		return tEx(natTy(), tLam("k", natTy(), func(k proof.Term) proof.Term { return tAnd(natLe(k, r), tApps(invAt, k, tApp(tr, i))) }))
	}
	wfAux := e.def("P.wf_aux",
		tPi("tr", trTy, func(tr proof.Term) proof.Term { return tPi("hf", tApp(fairTy, tr), func(hf proof.Term) proof.Term { return tPi("r", natTy(), func(r proof.Term) proof.Term { return tPi("i", natTy(), func(i proof.Term) proof.Term { return tArr(invLe(tr, r, i), doneProp(tr)) }) }) }) }),
		tLams([]tBnd{{"tr", trTy}}, func(v0 func(string) proof.Term) proof.Term {
			tr := v0("tr")
			return tLam("hf", tApp(fairTy, tr), func(hf proof.Term) proof.Term {
				hValid := tAndL(tApps(tC("CoreGo.ValidInfTrace"), p, tr), tApps(tC("CoreGo.Fair"), tC("CoreGo.Fairness.weakFair"), progAct, tr), hf)
				hWF := tAndR(tApps(tC("CoreGo.ValidInfTrace"), p, tr), tApps(tC("CoreGo.Fair"), tC("CoreGo.Fairness.weakFair"), progAct, tr), hf)
				motR := tLam("r", natTy(), func(r proof.Term) proof.Term {
					return tPi("i", natTy(), func(i proof.Term) proof.Term { return tArr(invLe(tr, r, i), doneProp(tr)) })
				})
				baseR := tLam("i", natTy(), func(i proof.Term) proof.Term {
					return tLam("hi", invLe(tr, nat0, i), func(hi proof.Term) proof.Term {
						return tExRec(natTy(), tLam("k", natTy(), func(k proof.Term) proof.Term { return tAnd(natLe(k, nat0), tApps(invAt, k, tApp(tr, i))) }), doneProp(tr),
							tLam("k", natTy(), func(k proof.Term) proof.Term {
								return tLam("hk", tAnd(natLe(k, nat0), tApps(invAt, k, tApp(tr, i))), func(hk proof.Term) proof.Term {
									hle := tAndL(natLe(k, nat0), tApps(invAt, k, tApp(tr, i)), hk)
									hinv := tAndR(natLe(k, nat0), tApps(invAt, k, tApp(tr, i)), hk)
									hk0 := tApps(natLeZero, k, hle)
									hpt := tApps(invPosOrTerm, k, tApp(tr, i), hinv)
									return tOrRec(tApps(termAt, k, tApp(tr, i)), natLt(nat0, k), doneProp(tr),
										tLam("ht", tApps(termAt, k, tApp(tr, i)), func(ht proof.Term) proof.Term {
											hEx := tAndR(tEq(natTy(), k, nat0), tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), tApp(tr, i), tApp(tC("CoreGo.SysConfig.terminated"), g)) })), ht)
											return tExI(natTy(), tLam("n", natTy(), func(n proof.Term) proof.Term { return tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), tApp(tr, n), tApp(tC("CoreGo.SysConfig.terminated"), g)) })) }), i, hEx)
										}),
										tLam("hpos", natLt(nat0, k), func(hpos proof.Term) proof.Term {
											return tFalseRec(doneProp(tr), tApp(tApp(natNotSuccLe0, nat0), tEqSubst(natTy(), k, nat0, func(z proof.Term) proof.Term { return natLt(nat0, z) }, hpos, hk0)))
										}), hpt)
								})
							}), hi)
					})
				})
				stepR := tLam("r", natTy(), func(r proof.Term) proof.Term {
					sr := tApp(tC("Nat.succ"), r)
					return tLam("ihR", tPi("i", natTy(), func(i proof.Term) proof.Term { return tArr(invLe(tr, r, i), doneProp(tr)) }), func(ihR proof.Term) proof.Term {
						return tLam("i", natTy(), func(i proof.Term) proof.Term {
							return tLam("hi", invLe(tr, sr, i), func(hi proof.Term) proof.Term {
								stayAt := func(z proof.Term) proof.Term {
									return tAnd(invLe(tr, sr, z), tOr(invLe(tr, r, z), tEq(sysCfgTy(), tApp(tr, z), tApp(tr, i))))
								}
								stayP := func(m proof.Term) proof.Term {
									return stayAt(natAdd(i, m))
								}
								baseAtI := tAndI(invLe(tr, sr, i), tOr(invLe(tr, r, i), tEq(sysCfgTy(), tApp(tr, i), tApp(tr, i))), hi, tOrInr(invLe(tr, r, i), tEq(sysCfgTy(), tApp(tr, i), tApp(tr, i)), tRefl(sysCfgTy(), tApp(tr, i))))
								hStayBase := tEqSubst(natTy(), i, natAdd(i, nat0), stayAt, baseAtI, tEqSymm(natTy(), natAdd(i, nat0), i, tApp(natAddZeroR, i)))
								hStay := tApps(tC("Nat.rec", tL0), tLam("m", natTy(), stayP),
									hStayBase,
									tLam("m", natTy(), func(m proof.Term) proof.Term {
										return tLam("ihM", stayP(m), func(ihM proof.Term) proof.Term {
											im := natAdd(i, m)
											im1 := tApp(tC("Nat.succ"), im)
											hInvM := tAndL(invLe(tr, sr, im), tOr(invLe(tr, r, im), tEq(sysCfgTy(), tApp(tr, im), tApp(tr, i))), ihM)
											hsos := tApp(hValid, im)
											stepToIm1 := tOrRec(tApps(tC("CoreGo.SysStep"), p, tApp(tr, im), tApp(tr, im1)), tEq(sysCfgTy(), tApp(tr, im), tApp(tr, im1)), stayAt(im1),
												tLam("hst", tApps(tC("CoreGo.SysStep"), p, tApp(tr, im), tApp(tr, im1)), func(hst proof.Term) proof.Term {
													return tExRec(natTy(), tLam("k", natTy(), func(k proof.Term) proof.Term { return tAnd(natLe(k, sr), tApps(invAt, k, tApp(tr, im))) }), stayAt(im1),
														tLam("k", natTy(), func(k proof.Term) proof.Term {
															return tLam("hk", tAnd(natLe(k, sr), tApps(invAt, k, tApp(tr, im))), func(hk proof.Term) proof.Term {
																hkle := tAndL(natLe(k, sr), tApps(invAt, k, tApp(tr, im)), hk)
																hkinv := tAndR(natLe(k, sr), tApps(invAt, k, tApp(tr, im)), hk)
																hsg := tApps(stepPreserves, k, tApp(tr, im), tApp(tr, im1), hkinv, hst)
																return tExRec(natTy(), tLam("k2", natTy(), func(k2 proof.Term) proof.Term { return tAnd(natLt(k2, k), tApps(invAt, k2, tApp(tr, im1))) }), stayAt(im1),
																	tLam("k2", natTy(), func(k2 proof.Term) proof.Term {
																		return tLam("hk2", tAnd(natLt(k2, k), tApps(invAt, k2, tApp(tr, im1))), func(hk2 proof.Term) proof.Term {
																			hlt := tAndL(natLt(k2, k), tApps(invAt, k2, tApp(tr, im1)), hk2)
																			hinv2 := tAndR(natLt(k2, k), tApps(invAt, k2, tApp(tr, im1)), hk2)
																			hLr := tApps(natLeOfLtLeSucc, k2, k, r, hlt, hkle)
																			hLsr := natLeStep(k2, r, hLr)
																			hInR := tExI(natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tAnd(natLe(x, r), tApps(invAt, x, tApp(tr, im1))) }), k2, tAndI(natLe(k2, r), tApps(invAt, k2, tApp(tr, im1)), hLr, hinv2))
																			hInSR := tExI(natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tAnd(natLe(x, sr), tApps(invAt, x, tApp(tr, im1))) }), k2, tAndI(natLe(k2, sr), tApps(invAt, k2, tApp(tr, im1)), hLsr, hinv2))
																			return tAndI(invLe(tr, sr, im1), tOr(invLe(tr, r, im1), tEq(sysCfgTy(), tApp(tr, im1), tApp(tr, i))), hInSR, tOrInl(invLe(tr, r, im1), tEq(sysCfgTy(), tApp(tr, im1), tApp(tr, i)), hInR))
																		})
																	}), hsg)
															})
														}), hInvM)
												}),
												tLam("heq", tEq(sysCfgTy(), tApp(tr, im), tApp(tr, im1)), func(heq proof.Term) proof.Term {
													return tEqSubst(sysCfgTy(), tApp(tr, im), tApp(tr, im1), func(z proof.Term) proof.Term {
														return tAnd(tEx(natTy(), tLam("k", natTy(), func(k proof.Term) proof.Term { return tAnd(natLe(k, sr), tApps(invAt, k, z)) })),
															tOr(tEx(natTy(), tLam("k", natTy(), func(k proof.Term) proof.Term { return tAnd(natLe(k, r), tApps(invAt, k, z)) })), tEq(sysCfgTy(), z, tApp(tr, i))))
													}, ihM, heq)
												}), hsos)
											return tEqSubst(natTy(), im1, natAdd(i, tApp(tC("Nat.succ"), m)), stayAt, stepToIm1, tEqSymm(natTy(), natAdd(i, tApp(tC("Nat.succ"), m)), im1, tApps(natAddSuccR, i, m)))
										})
									}))
								hitP := tEx(natTy(), tLam("m", natTy(), func(m proof.Term) proof.Term { return invLe(tr, r, natAdd(i, m)) }))
								return tOrRec(hitP, tNot(hitP), doneProp(tr),
									tLam("hh", hitP, func(hh proof.Term) proof.Term {
										return tExRec(natTy(), tLam("m", natTy(), func(m proof.Term) proof.Term { return invLe(tr, r, natAdd(i, m)) }), doneProp(tr),
											tLam("m", natTy(), func(m proof.Term) proof.Term {
												return tLam("hm", invLe(tr, r, natAdd(i, m)), func(hm proof.Term) proof.Term { return tApps(ihR, natAdd(i, m), hm) })
											}), hh)
									}),
									tLam("hnev", tNot(hitP), func(hnev proof.Term) proof.Term {
										allEq := tLam("m", natTy(), func(m proof.Term) proof.Term {
											hO := tAndR(invLe(tr, sr, natAdd(i, m)), tOr(invLe(tr, r, natAdd(i, m)), tEq(sysCfgTy(), tApp(tr, natAdd(i, m)), tApp(tr, i))), tApp(hStay, m))
											return tOrRec(invLe(tr, r, natAdd(i, m)), tEq(sysCfgTy(), tApp(tr, natAdd(i, m)), tApp(tr, i)), tEq(sysCfgTy(), tApp(tr, natAdd(i, m)), tApp(tr, i)),
												tLam("hbad", invLe(tr, r, natAdd(i, m)), func(hbad proof.Term) proof.Term {
													return tFalseRec(tEq(sysCfgTy(), tApp(tr, natAdd(i, m)), tApp(tr, i)), tApp(hnev, tExI(natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return invLe(tr, r, natAdd(i, x)) }), m, hbad)))
												}),
												tLam("heq", tEq(sysCfgTy(), tApp(tr, natAdd(i, m)), tApp(tr, i)), func(heq proof.Term) proof.Term { return heq }), hO)
										})
										notTermI := tLam("ht", tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), tApp(tr, i), tApp(tC("CoreGo.SysConfig.terminated"), g)) })), func(ht proof.Term) proof.Term {
											h0r := tApps(tC("Nat.rec", tL0), tLam("x", natTy(), func(x proof.Term) proof.Term { return natLe(nat0, x) }), natLeRefl(nat0),
												tLam("x", natTy(), func(x proof.Term) proof.Term { return tLam("ih", natLe(nat0, x), func(ih proof.Term) proof.Term { return natLeStep(nat0, x, ih) }) }), r)
											hT0 := tAndI(tEq(natTy(), nat0, nat0), tEx(gTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return tEq(sysCfgTy(), tApp(tr, i), tApp(tC("CoreGo.SysConfig.terminated"), g)) })), tRefl(natTy(), nat0), ht)
											hInvLeI := tExI(natTy(), tLam("k", natTy(), func(k proof.Term) proof.Term { return tAnd(natLe(k, r), tApps(invAt, k, tApp(tr, i))) }), nat0, tAndI(natLe(nat0, r), tApps(invAt, nat0, tApp(tr, i)), h0r, introOrAt(invParts(nat0, tApp(tr, i)), 5, hT0)))
											hInvLeI0 := tEqSubst(natTy(), i, natAdd(i, nat0), func(z proof.Term) proof.Term { return invLe(tr, r, z) }, hInvLeI, tEqSymm(natTy(), natAdd(i, nat0), i, tApp(natAddZeroR, i)))
											return tApp(hnev, tExI(natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return invLe(tr, r, natAdd(i, x)) }), nat0, hInvLeI0))
										})
										hEnI := tExRec(natTy(), tLam("k", natTy(), func(k proof.Term) proof.Term { return tAnd(natLe(k, sr), tApps(invAt, k, tApp(tr, i))) }), enabledAt(tApp(tr, i)),
											tLam("k", natTy(), func(k proof.Term) proof.Term {
												return tLam("hk", tAnd(natLe(k, sr), tApps(invAt, k, tApp(tr, i))), func(hk proof.Term) proof.Term {
													return tApps(progressDef, k, tApp(tr, i), tAndR(natLe(k, sr), tApps(invAt, k, tApp(tr, i)), hk), notTermI)
												})
											}), hi)
										hEA := tExI(natTy(), tLam("a", natTy(), func(a proof.Term) proof.Term {
											return tApps(tC("CoreGo.Always"), tLam("n", natTy(), func(n proof.Term) proof.Term { return enabledAt(tApp(tr, n)) }), a)
										}), i, tLam("j", natTy(), func(j proof.Term) proof.Term {
											return tLam("hij", natLe(i, j), func(hij proof.Term) proof.Term {
												return tExRec(natTy(), tLam("m", natTy(), func(m proof.Term) proof.Term { return tEq(natTy(), j, natAdd(i, m)) }), enabledAt(tApp(tr, j)),
													tLam("m", natTy(), func(m proof.Term) proof.Term {
														return tLam("hm", tEq(natTy(), j, natAdd(i, m)), func(hm proof.Term) proof.Term {
															hjEqI := tEqTrans(sysCfgTy(), tApp(tr, j), tApp(tr, natAdd(i, m)), tApp(tr, i), tCong(natTy(), sysCfgTy(), tr, j, natAdd(i, m), hm), tApp(allEq, m))
															return tEqSubst(sysCfgTy(), tApp(tr, i), tApp(tr, j), enabledAt, hEnI, tEqSymm(sysCfgTy(), tApp(tr, j), tApp(tr, i), hjEqI))
														})
													}), tApps(natLeExistsAdd, i, j, hij))
											})
										}))
										hEv := tApp(tApp(hWF, hEA), i)
										return tExRec(natTy(), tLam("j", natTy(), func(j proof.Term) proof.Term { return tAnd(natLe(i, j), tApps(tC("CoreGo.Taken"), progAct, tr, j)) }), doneProp(tr),
											tLam("j", natTy(), func(j proof.Term) proof.Term {
												return tLam("hj", tAnd(natLe(i, j), tApps(tC("CoreGo.Taken"), progAct, tr, j)), func(hj proof.Term) proof.Term {
													hij := tAndL(natLe(i, j), tApps(tC("CoreGo.Taken"), progAct, tr, j), hj)
													htak := tAndR(natLe(i, j), tApps(tC("CoreGo.Taken"), progAct, tr, j), hj)
													hne := tAndL(tNot(tEq(sysCfgTy(), tApp(tr, j), tApp(tr, tApp(tC("Nat.succ"), j)))), tTrue(), tAndR(tApps(tC("CoreGo.SysStep"), p, tApp(tr, j), tApp(tr, tApp(tC("Nat.succ"), j))), tAnd(tNot(tEq(sysCfgTy(), tApp(tr, j), tApp(tr, tApp(tC("Nat.succ"), j)))), tTrue()), htak))
													return tExRec(natTy(), tLam("m", natTy(), func(m proof.Term) proof.Term { return tEq(natTy(), j, natAdd(i, m)) }), doneProp(tr),
														tLam("m", natTy(), func(m proof.Term) proof.Term {
															return tLam("hm", tEq(natTy(), j, natAdd(i, m)), func(hm proof.Term) proof.Term {
																hjI := tEqTrans(sysCfgTy(), tApp(tr, j), tApp(tr, natAdd(i, m)), tApp(tr, i), tCong(natTy(), sysCfgTy(), tr, j, natAdd(i, m), hm), tApp(allEq, m))
																hSuccJ := tEqTrans(natTy(), tApp(tC("Nat.succ"), j), tApp(tC("Nat.succ"), natAdd(i, m)), natAdd(i, tApp(tC("Nat.succ"), m)), tCong(natTy(), natTy(), tC("Nat.succ"), j, natAdd(i, m), hm), tEqSymm(natTy(), natAdd(i, tApp(tC("Nat.succ"), m)), tApp(tC("Nat.succ"), natAdd(i, m)), tApps(natAddSuccR, i, m)))
																hj1I := tEqTrans(sysCfgTy(), tApp(tr, tApp(tC("Nat.succ"), j)), tApp(tr, natAdd(i, tApp(tC("Nat.succ"), m))), tApp(tr, i), tCong(natTy(), sysCfgTy(), tr, tApp(tC("Nat.succ"), j), natAdd(i, tApp(tC("Nat.succ"), m)), hSuccJ), tApp(allEq, tApp(tC("Nat.succ"), m)))
																return tFalseRec(doneProp(tr), tApp(hne, tEqTrans(sysCfgTy(), tApp(tr, j), tApp(tr, i), tApp(tr, tApp(tC("Nat.succ"), j)), hjI, tEqSymm(sysCfgTy(), tApp(tr, tApp(tC("Nat.succ"), j)), tApp(tr, i), hj1I))))
															})
														}), tApps(natLeExistsAdd, i, j, hij))
												})
											}), hEv)
									}), tApp(tC("Live.EM"), hitP))
							})
						})
					})
				})
				return tApps(tC("Nat.rec", tL0), motR, baseR, stepR)
			})
		}))
	// Final theorem!
	n0 := preNodes[0]
	k0 := rewriteBVs(mkNat(n0.rank))
	st0 := internStmt(n0.stmt)
	lh0 := intern("lh", heapTy(), buildLHWithFree10(n0.lh, false, proof.Term{}))
	fs0 := internFS(n0.fs)
	prfTerm := tLam("tr", trTy, func(tr proof.Term) proof.Term {
		return tLam("hf", tApp(fairTy, tr), func(hf proof.Term) proof.Term {
			return tLam("h0", tEq(sysCfgTy(), tApp(tr, nat0), tApps(tC("CoreGo.InitSysConfig"), p, rewriteBVs(mkNat(entryID)))), func(h0 proof.Term) proof.Term {
				initVC := mkNil(prodTy(natTy(), natTy()))
				hPre0 := tExI(vcTy(), tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
					return tEq(sysCfgTy(), tApp(tr, nat0), mkSysRun(mkList(thTy(), mkTh(nat0, st0, mkLocFree(lh0, vc, fs0))), mkGCh(emptyCh, nat0)))
				}), initVC, tEqTrans(sysCfgTy(), tApp(tr, nat0), tApps(tC("CoreGo.InitSysConfig"), p, rewriteBVs(mkNat(entryID))), mkSysRun(mkList(thTy(), mkTh(nat0, st0, mkLocFree(lh0, initVC, fs0))), mkGCh(emptyCh, nat0)), h0, tRefl(sysCfgTy(), mkSysRun(mkList(thTy(), mkTh(nat0, st0, mkLocFree(lh0, initVC, fs0))), mkGCh(emptyCh, nat0)))))
				hInv0 := introOrAt(invParts(k0, tApp(tr, nat0)), 0, tApps(preAtIntroDefs[0], tApp(tr, nat0), hPre0))
				hLe0 := tExI(natTy(), tLam("k", natTy(), func(k proof.Term) proof.Term { return tAnd(natLe(k, k0), tApps(invAt, k, tApp(tr, nat0))) }), k0, tAndI(natLe(k0, k0), tApps(invAt, k0, tApp(tr, nat0)), natLeRefl(k0), hInv0))
				return tApps(wfAux, tr, hf, k0, nat0, hLe0)
			})
		})
	})
	_ = natAddZeroL; _ = natLeOfLtLeSucc; _ = natAddLeL
	e.b.AddTheorem("VerifyPipelineDelivers", prop, prfTerm)
	return nil
}
