//go:build verify

package ringbuf

import (
	"fmt"

	"github.com/mtaufen/go-verify/proof"
)

// lhFact describes a single symbolic fact about a thread's local heap `lh`.
type lhFact struct {
	id   int
	kind string // "exact", "cnt", "idx", "anyInt"
	val  proof.Term
}

// Cached named definitions per e.b so multiple buildRingBuf runs stay isolated.
type rbLFCache struct {
	defs   map[string]proof.Term
	wrLems map[string]proof.Term
	conj   map[string]proof.Term
}

var rbLFCaches = map[*proof.Builder]*rbLFCache{}

func (c *rbCtx) lfCache() *rbLFCache {
	if lc, ok := rbLFCaches[c.e.b]; ok {
		return lc
	}
	lc := &rbLFCache{
		defs:   map[string]proof.Term{},
		wrLems: map[string]proof.Term{},
		conj:   map[string]proof.Term{},
	}
	rbLFCaches[c.e.b] = lc
	e := c.e
	// 7 generic single-fact predicates
	lc.defs["exact"] = e.def("RB.lf_exact", tArrs(heapTy(), natTy(), valTy(), tProp),
		tLams([]tBnd{{"lh", heapTy()}, {"k", natTy()}, {"v", valTy()}}, func(v func(string) proof.Term) proof.Term {
			return tEq(optTy(valTy()), c.lkH(v("lh"), v("k")), mkSome(valTy(), v("v")))
		}))
	mkBVPred := func(name string, pred proof.Term) proof.Term {
		return e.def(name, tArrs(heapTy(), natTy(), tProp),
			tLams([]tBnd{{"lh", heapTy()}, {"k", natTy()}}, func(v func(string) proof.Term) proof.Term {
				return tEx(bvTy(), tLam("cv", bvTy(), func(cv proof.Term) proof.Term {
					return tAnd(tApp(pred, cv), tEq(optTy(valTy()), c.lkH(v("lh"), v("k")), mkSome(valTy(), c.mkIntV(cv))))
				}))
			}))
	}
	lc.defs["cnt"] = mkBVPred("RB.lf_cnt", c.L.isCnt)
	lc.defs["cntPos"] = mkBVPred("RB.lf_cntPos", c.L.isCntPos)
	lc.defs["cntNot4"] = mkBVPred("RB.lf_cntNot4", c.L.isCntNot4)
	lc.defs["idx"] = mkBVPred("RB.lf_idx", c.L.isIdx)
	lc.defs["anyInt"] = e.def("RB.lf_anyInt", tArrs(heapTy(), natTy(), tProp),
		tLams([]tBnd{{"lh", heapTy()}, {"k", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tEx(bvTy(), tLam("xv", bvTy(), func(xv proof.Term) proof.Term {
				return tEq(optTy(valTy()), c.lkH(v("lh"), v("k")), mkSome(valTy(), c.mkIntV(xv)))
			}))
		}))
	lc.defs["anyVal"] = e.def("RB.lf_anyVal", tArrs(heapTy(), natTy(), tProp),
		tLams([]tBnd{{"lh", heapTy()}, {"k", natTy()}}, func(v func(string) proof.Term) proof.Term {
			return tEx(valTy(), tLam("xv", valTy(), func(xv proof.Term) proof.Term {
				return tEq(optTy(valTy()), c.lkH(v("lh"), v("k")), mkSome(valTy(), xv))
			}))
		}))
	// 7 generic write-preservation lemmas
	lc.wrLems["exact"] = e.def("RB.lf_exact_wr",
		tPis([]tBnd{{"lh", heapTy()}, {"k1", natTy()}, {"k2", natTy()}, {"v1", valTy()}, {"v2", valTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tEq(boolTy(), tApps(tC("Nat.beq"), v("k1"), v("k2")), mkBool(false)),
				tApps(lc.defs["exact"], v("lh"), v("k2"), v("v2")),
				tApps(lc.defs["exact"], c.wrH(v("lh"), v("k1"), v("v1")), v("k2"), v("v2")))
		}),
		tLams([]tBnd{{"lh", heapTy()}, {"k1", natTy()}, {"k2", natTy()}, {"v1", valTy()}, {"v2", valTy()}}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tEq(boolTy(), tApps(tC("Nat.beq"), v("k1"), v("k2")), mkBool(false)),
				tApps(lc.defs["exact"], v("lh"), v("k2"), v("v2")),
			}, func(h []proof.Term) proof.Term {
				eqLk := tApps(c.hlHWNe, v("lh"), v("k1"), v("k2"), v("v1"), h[0])
				return tEqTrans(optTy(valTy()), c.lkH(c.wrH(v("lh"), v("k1"), v("v1")), v("k2")), c.lkH(v("lh"), v("k2")), mkSome(valTy(), v("v2")), eqLk, h[1])
			})
		}))
	mkBVWr := func(kind, name string, pred proof.Term) proof.Term {
		p := lc.defs[kind]
		return e.def(name,
			tPis([]tBnd{{"lh", heapTy()}, {"k1", natTy()}, {"k2", natTy()}, {"v1", valTy()}}, func(v func(string) proof.Term) proof.Term {
				return tArrs(
					tEq(boolTy(), tApps(tC("Nat.beq"), v("k1"), v("k2")), mkBool(false)),
					tApps(p, v("lh"), v("k2")),
					tApps(p, c.wrH(v("lh"), v("k1"), v("v1")), v("k2")))
			}),
			tLams([]tBnd{{"lh", heapTy()}, {"k1", natTy()}, {"k2", natTy()}, {"v1", valTy()}}, func(v func(string) proof.Term) proof.Term {
				lh, k1, k2, v1 := v("lh"), v("k1"), v("k2"), v("v1")
				lh2 := c.wrH(lh, k1, v1)
				goal := tApps(p, lh2, k2)
				return tLamPrems([]proof.Term{
					tEq(boolTy(), tApps(tC("Nat.beq"), k1, k2), mkBool(false)),
					tApps(p, lh, k2),
				}, func(h []proof.Term) proof.Term {
					eqLk := tApps(c.hlHWNe, lh, k1, k2, v1, h[0])
					return tExE(bvTy(), tLam("cv", bvTy(), func(cv proof.Term) proof.Term {
						return tAnd(tApp(pred, cv), tEq(optTy(valTy()), c.lkH(lh, k2), mkSome(valTy(), c.mkIntV(cv))))
					}), goal, h[1], tLam("cv", bvTy(), func(cv proof.Term) proof.Term {
						return tLam("hp", tAnd(tApp(pred, cv), tEq(optTy(valTy()), c.lkH(lh, k2), mkSome(valTy(), c.mkIntV(cv)))), func(hp proof.Term) proof.Term {
							hc := tAndL(tApp(pred, cv), tEq(optTy(valTy()), c.lkH(lh, k2), mkSome(valTy(), c.mkIntV(cv))), hp)
							hl := tAndR(tApp(pred, cv), tEq(optTy(valTy()), c.lkH(lh, k2), mkSome(valTy(), c.mkIntV(cv))), hp)
							hl2 := tEqTrans(optTy(valTy()), c.lkH(lh2, k2), c.lkH(lh, k2), mkSome(valTy(), c.mkIntV(cv)), eqLk, hl)
							return tExI(bvTy(), tLam("cv2", bvTy(), func(cv2 proof.Term) proof.Term {
								return tAnd(tApp(pred, cv2), tEq(optTy(valTy()), c.lkH(lh2, k2), mkSome(valTy(), c.mkIntV(cv2))))
							}), cv, tAndI(tApp(pred, cv), tEq(optTy(valTy()), c.lkH(lh2, k2), mkSome(valTy(), c.mkIntV(cv))), hc, hl2))
						})
					}))
				})
			}))
	}
	lc.wrLems["cnt"] = mkBVWr("cnt", "RB.lf_cnt_wr", c.L.isCnt)
	lc.wrLems["cntPos"] = mkBVWr("cntPos", "RB.lf_cntPos_wr", c.L.isCntPos)
	lc.wrLems["cntNot4"] = mkBVWr("cntNot4", "RB.lf_cntNot4_wr", c.L.isCntNot4)
	lc.wrLems["idx"] = mkBVWr("idx", "RB.lf_idx_wr", c.L.isIdx)
	lc.wrLems["anyInt"] = e.def("RB.lf_anyInt_wr",
		tPis([]tBnd{{"lh", heapTy()}, {"k1", natTy()}, {"k2", natTy()}, {"v1", valTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tEq(boolTy(), tApps(tC("Nat.beq"), v("k1"), v("k2")), mkBool(false)),
				tApps(lc.defs["anyInt"], v("lh"), v("k2")),
				tApps(lc.defs["anyInt"], c.wrH(v("lh"), v("k1"), v("v1")), v("k2")))
		}),
		tLams([]tBnd{{"lh", heapTy()}, {"k1", natTy()}, {"k2", natTy()}, {"v1", valTy()}}, func(v func(string) proof.Term) proof.Term {
			lh, k1, k2, v1 := v("lh"), v("k1"), v("k2"), v("v1")
			lh2 := c.wrH(lh, k1, v1)
			goal := tApps(lc.defs["anyInt"], lh2, k2)
			return tLamPrems([]proof.Term{
				tEq(boolTy(), tApps(tC("Nat.beq"), k1, k2), mkBool(false)),
				tApps(lc.defs["anyInt"], lh, k2),
			}, func(h []proof.Term) proof.Term {
				eqLk := tApps(c.hlHWNe, lh, k1, k2, v1, h[0])
				return tExE(bvTy(), tLam("xv", bvTy(), func(xv proof.Term) proof.Term {
					return tEq(optTy(valTy()), c.lkH(lh, k2), mkSome(valTy(), c.mkIntV(xv)))
				}), goal, h[1], tLam("xv", bvTy(), func(xv proof.Term) proof.Term {
					return tLam("hl", tEq(optTy(valTy()), c.lkH(lh, k2), mkSome(valTy(), c.mkIntV(xv))), func(hl proof.Term) proof.Term {
						hl2 := tEqTrans(optTy(valTy()), c.lkH(lh2, k2), c.lkH(lh, k2), mkSome(valTy(), c.mkIntV(xv)), eqLk, hl)
						return tExI(bvTy(), tLam("xv2", bvTy(), func(xv2 proof.Term) proof.Term {
							return tEq(optTy(valTy()), c.lkH(lh2, k2), mkSome(valTy(), c.mkIntV(xv2)))
						}), xv, hl2)
					})
				}))
			})
		}))
	lc.wrLems["anyVal"] = e.def("RB.lf_anyVal_wr",
		tPis([]tBnd{{"lh", heapTy()}, {"k1", natTy()}, {"k2", natTy()}, {"v1", valTy()}}, func(v func(string) proof.Term) proof.Term {
			return tArrs(
				tEq(boolTy(), tApps(tC("Nat.beq"), v("k1"), v("k2")), mkBool(false)),
				tApps(lc.defs["anyVal"], v("lh"), v("k2")),
				tApps(lc.defs["anyVal"], c.wrH(v("lh"), v("k1"), v("v1")), v("k2")))
		}),
		tLams([]tBnd{{"lh", heapTy()}, {"k1", natTy()}, {"k2", natTy()}, {"v1", valTy()}}, func(v func(string) proof.Term) proof.Term {
			lh, k1, k2, v1 := v("lh"), v("k1"), v("k2"), v("v1")
			lh2 := c.wrH(lh, k1, v1)
			goal := tApps(lc.defs["anyVal"], lh2, k2)
			return tLamPrems([]proof.Term{
				tEq(boolTy(), tApps(tC("Nat.beq"), k1, k2), mkBool(false)),
				tApps(lc.defs["anyVal"], lh, k2),
			}, func(h []proof.Term) proof.Term {
				eqLk := tApps(c.hlHWNe, lh, k1, k2, v1, h[0])
				return tExE(valTy(), tLam("xv", valTy(), func(xv proof.Term) proof.Term {
					return tEq(optTy(valTy()), c.lkH(lh, k2), mkSome(valTy(), xv))
				}), goal, h[1], tLam("xv", valTy(), func(xv proof.Term) proof.Term {
					return tLam("hl", tEq(optTy(valTy()), c.lkH(lh, k2), mkSome(valTy(), xv)), func(hl proof.Term) proof.Term {
						hl2 := tEqTrans(optTy(valTy()), c.lkH(lh2, k2), c.lkH(lh, k2), mkSome(valTy(), xv), eqLk, hl)
						return tExI(valTy(), tLam("xv2", valTy(), func(xv2 proof.Term) proof.Term {
							return tEq(optTy(valTy()), c.lkH(lh2, k2), mkSome(valTy(), xv2))
						}), xv, hl2)
					})
				}))
			})
		}))
	return lc
}

func (c *rbCtx) buildSingleLHProp(lh proof.Term, f lhFact) proof.Term {
	lc := c.lfCache()
	idT := c.nat(f.id)
	p, ok := lc.defs[f.kind]
	if !ok {
		panic("unknown lhFact kind: " + f.kind)
	}
	if f.kind == "exact" {
		return tApps(p, lh, idT, f.val)
	}
	return tApps(p, lh, idT)
}

func (c *rbCtx) lhSliceKey(fs []lhFact) string {
	var b []byte
	for _, f := range fs {
		b = append(b, fmt.Sprintf("%d:%s:", f.id, f.kind)...)
		if f.kind == "exact" {
			tStructKey(f.val, &b)
		}
		b = append(b, ';')
	}
	return string(b)
}

func (c *rbCtx) lhSliceDef(fs []lhFact) proof.Term {
	if len(fs) < 2 {
		panic("lhSliceDef expects len >= 2")
	}
	lc := c.lfCache()
	k := c.lhSliceKey(fs)
	if d, ok := lc.conj[k]; ok {
		return d
	}
	headF := fs[0]
	tail := fs[1:]
	var tailDef proof.Term
	if len(tail) >= 2 {
		tailDef = c.lhSliceDef(tail)
	}
	name := fmt.Sprintf("RB.LHF_%d", len(lc.conj))
	d := c.e.def(name, tArr(heapTy(), tProp),
		tLam("lh", heapTy(), func(lh proof.Term) proof.Term {
			li := c.buildSingleLHProp(lh, headF)
			var ri proof.Term
			if tailDef.Kind != "" {
				ri = tApp(tailDef, lh)
			} else {
				ri = c.buildSingleLHProp(lh, tail[0])
			}
			return tAnd(li, ri)
		}))
	lc.conj[k] = d
	return d
}

// buildLHProp turns a slice of symbolic facts into a compact named predicate over `lh`.
func (c *rbCtx) buildLHProp(lh proof.Term, fs []lhFact) proof.Term {
	if len(fs) == 0 {
		return tTrue()
	}
	if len(fs) == 1 {
		return c.buildSingleLHProp(lh, fs[0])
	}
	return tApp(c.lhSliceDef(fs), lh)
}

// unpackLHProp extracts individual fact proofs from a conjunction built by buildLHProp.
func (c *rbCtx) unpackLHProp(lh proof.Term, fs []lhFact, h proof.Term) []proof.Term {
	if len(fs) == 0 {
		return nil
	}
	out := make([]proof.Term, len(fs))
	cur := h
	for i := 0; i < len(fs); i++ {
		if i == len(fs)-1 {
			out[i] = cur
			break
		}
		li := c.buildSingleLHProp(lh, fs[i])
		ri := c.buildLHProp(lh, fs[i+1:])
		out[i] = tAndL(li, ri, cur)
		cur = tAndR(li, ri, cur)
	}
	return out
}

// packLHProp builds a conjunction matching buildLHProp.
func (c *rbCtx) packLHProp(lh proof.Term, fs []lhFact, hs []proof.Term) proof.Term {
	if len(fs) == 0 {
		return tTrueIntro()
	}
	cur := hs[len(fs)-1]
	for i := len(fs) - 2; i >= 0; i-- {
		li := c.buildSingleLHProp(lh, fs[i])
		ri := c.buildLHProp(lh, fs[i+1:])
		cur = tAndI(li, ri, hs[i], cur)
	}
	return cur
}

// proveHLLookupAfterWrite proves fact `f` on `wrH(lh, wrID, wrVal)` from `hOld` (proof of `f` on `lh`),
// assuming `f.id != wrID`.
func (c *rbCtx) proveHLLookupAfterWrite(lh, wrID proof.Term, wrIDInt int, wrVal proof.Term, f lhFact, hOld proof.Term) proof.Term {
	if f.id == wrIDInt {
		panic(fmt.Sprintf("proveHLLookupAfterWrite called with colliding id %d", wrIDInt))
	}
	lc := c.lfCache()
	idT := c.nat(f.id)
	wlem, ok := lc.wrLems[f.kind]
	if !ok {
		panic("unknown lhFact kind: " + f.kind)
	}
	if f.kind == "exact" {
		return tApps(wlem, lh, wrID, idT, wrVal, f.val, tRefl(boolTy(), mkBool(false)), hOld)
	}
	return tApps(wlem, lh, wrID, idT, wrVal, tRefl(boolTy(), mkBool(false)), hOld)
}

// isDataAddrProof proves RB.isDataAddr (nat(addr)) for addr ∈ {2,3,4,6,7,8,9}.
func (c *rbCtx) isDataAddrProof(addr int) proof.Term {
	ds := []int{2, 3, 4, 6, 7, 8, 9}
	aT := c.nat(addr)
	var b func(i int) proof.Term
	b = func(i int) proof.Term {
		if i == len(ds)-1 {
			return tRefl(natTy(), aT)
		}
		eqs := make([]proof.Term, len(ds)-i-1)
		for m := range eqs {
			eqs[m] = tEq(natTy(), aT, c.nat(ds[i+1+m]))
		}
		rest := eqs[len(eqs)-1]
		for m := len(eqs) - 2; m >= 0; m-- {
			rest = tOr(eqs[m], rest)
		}
		if ds[i] == addr {
			return tOrInl(tEq(natTy(), aT, c.nat(ds[i])), rest, tRefl(natTy(), aT))
		}
		return tOrInr(tEq(natTy(), aT, c.nat(ds[i])), rest, b(i+1))
	}
	return b(0)
}

// isImmAddrProof proves RB.isImmAddr (nat(addr)) for addr ∈ {0,1,5}.
func (c *rbCtx) isImmAddrProof(addr int) proof.Term {
	aT := c.nat(addr)
	p0 := tEq(natTy(), aT, c.L.nat0)
	p1 := tEq(natTy(), aT, c.L.nat1)
	p5 := tEq(natTy(), aT, c.L.nat5)
	switch addr {
	case 0:
		return tOrInl(p0, tOr(p1, p5), tRefl(natTy(), aT))
	case 1:
		return tOrInr(p0, tOr(p1, p5), tOrInl(p1, p5, tRefl(natTy(), aT)))
	case 5:
		return tOrInr(p0, tOr(p1, p5), tOrInr(p1, p5, tRefl(natTy(), aT)))
	}
	panic(fmt.Sprintf("not imm addr: %d", addr))
}

// isPreAddrProof proves addr ∈ {1,2,3,4} for RB.PreAccOK.
func (c *rbCtx) isPreAddrProof(addr int) proof.Term {
	aT := c.nat(addr)
	p1 := tEq(natTy(), aT, c.L.nat1)
	p2 := tEq(natTy(), aT, c.L.nat2)
	p3 := tEq(natTy(), aT, c.L.nat3)
	p4 := tEq(natTy(), aT, c.L.nat4)
	switch addr {
	case 1:
		return tOrInl(p1, tOr(p2, tOr(p3, p4)), tRefl(natTy(), aT))
	case 2:
		return tOrInr(p1, tOr(p2, tOr(p3, p4)), tOrInl(p2, tOr(p3, p4), tRefl(natTy(), aT)))
	case 3:
		return tOrInr(p1, tOr(p2, tOr(p3, p4)), tOrInr(p2, tOr(p3, p4), tOrInl(p3, p4, tRefl(natTy(), aT))))
	case 4:
		return tOrInr(p1, tOr(p2, tOr(p3, p4)), tOrInr(p2, tOr(p3, p4), tOrInr(p3, p4, tRefl(natTy(), aT))))
	}
	panic(fmt.Sprintf("not pre addr: %d", addr))
}

// postPC represents one post-spawn thread PC state predicate and its proof lemmas.
type postPC struct {
	name      string
	pred      proof.Term // (tS : Nat) (muVC : VClock) (owner : Option Nat) (th : ThreadState) -> Prop
	holds     bool
	isGo      bool
	isSkip    bool
	noGo      proof.Term // for non-go PCs: ∀ tS muVC owner th fid args sp, pred -> GoMatch th.stmt fid args sp -> False
	stepLemma proof.Term // ∀ tS muVC owner th g c2, GlobalOK -> pred -> Step -> ∃ s' l' g' muVC' owner', c2 = running s' l' g' ∧ GlobalOK' ∧ pred_next ∧ FrameOK
	// Actually even cleaner: stepLemma concludes:
	//   ∃ s' l' g', c2 = running s' l' g' ∧
	//     ∃ muVC' owner', GlobalOK tS muVC' owner' g' ∧
	//       ThOK tS muVC' owner' (ThreadState th.tid s' l') ∧ FrameOK owner owner' muVC muVC' th.tid
	// (built after ThOK is defined? Even better: target is `c.thPostTarget`, which is `ThOK`, OR
	//  stepLemma returns an index into `allPCs` and we lift into `ThOK` using `orIntro`!)
	stepPost func(tS, muVC, owner, tid, sP, lP, gP proof.Term) proof.Term
	stepRaw  proof.Term // ∀ tS muVC owner th g c2, GlobalOK -> pred -> Step -> mkRunExists c2 (stepPost ...)
}

// ---- Concrete GlobalOK unpacking helper ----
// GlobalOK tS muVC owner g = ∃ h t c b0 b1 b2 b3 buf,
//   isIdx h ∧ isIdx t ∧ isCnt c ∧ AllAccOK tS muVC ps ∧ gh = mkGH h t c b0 b1 b2 b3 ∧ ms = muEntry owner muVC ∧ cs = chEntry buf
func (c *rbCtx) unpackGOKRaw(tS, muVC, owner, gh, ms, cs, av, ps, na, obs, goal, hGOK proof.Term,
	body func(h, t, cnt, b0, b1, b2, b3, buf, gh, ms, cs, av, ps, na, obs,
		hIdxH, hIdxT, hCntC, hAcc, hGH, hMS, hCS proof.Term) proof.Term,
) proof.Term {
	{
		mkBody := func(h, t, cnt, b0, b1, b2, b3, buf proof.Term) proof.Term {
			return tAnd(tApp(c.L.isIdx, h),
				tAnd(tApp(c.L.isIdx, t),
					tAnd(tApp(c.L.isCnt, cnt),
						tAnd(tApps(c.L.allAccOK, tS, muVC, ps),
							tAnd(tEq(heapTy(), gh, tApps(c.L.mkGH, h, t, cnt, b0, b1, b2, b3)),
								tAnd(tEq(muMapTy(), ms, tApps(c.G.muEntry, owner, muVC)),
									tEq(chMapTy(), cs, tApp(c.G.chEntry, buf))))))))
		}
		// Unpack 8 nested existentials
		return tExE(bvTy(), tLam("h", bvTy(), func(h proof.Term) proof.Term {
			return tEx(bvTy(), tLam("t", bvTy(), func(t proof.Term) proof.Term {
				return tEx(bvTy(), tLam("c", bvTy(), func(cnt proof.Term) proof.Term {
					return tEx(valTy(), tLam("b0", valTy(), func(b0 proof.Term) proof.Term {
						return tEx(valTy(), tLam("b1", valTy(), func(b1 proof.Term) proof.Term {
							return tEx(valTy(), tLam("b2", valTy(), func(b2 proof.Term) proof.Term {
								return tEx(valTy(), tLam("b3", valTy(), func(b3 proof.Term) proof.Term {
									return tEx(listTy(chEntryTy()), tLam("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
										return mkBody(h, t, cnt, b0, b1, b2, b3, buf)
									}))
								}))
							}))
						}))
					}))
				}))
			}))
		}), goal, hGOK, tLam("h", bvTy(), func(h proof.Term) proof.Term {
			return tLam("e1", tEx(bvTy(), tLam("t", bvTy(), func(t proof.Term) proof.Term {
				return tEx(bvTy(), tLam("c", bvTy(), func(cnt proof.Term) proof.Term {
					return tEx(valTy(), tLam("b0", valTy(), func(b0 proof.Term) proof.Term {
						return tEx(valTy(), tLam("b1", valTy(), func(b1 proof.Term) proof.Term {
							return tEx(valTy(), tLam("b2", valTy(), func(b2 proof.Term) proof.Term {
								return tEx(valTy(), tLam("b3", valTy(), func(b3 proof.Term) proof.Term {
									return tEx(listTy(chEntryTy()), tLam("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
										return mkBody(h, t, cnt, b0, b1, b2, b3, buf)
									}))
								}))
							}))
						}))
					}))
				}))
			})), func(e1 proof.Term) proof.Term {
				return tExE(bvTy(), tLam("t", bvTy(), func(t proof.Term) proof.Term {
					return tEx(bvTy(), tLam("c", bvTy(), func(cnt proof.Term) proof.Term {
						return tEx(valTy(), tLam("b0", valTy(), func(b0 proof.Term) proof.Term {
							return tEx(valTy(), tLam("b1", valTy(), func(b1 proof.Term) proof.Term {
								return tEx(valTy(), tLam("b2", valTy(), func(b2 proof.Term) proof.Term {
									return tEx(valTy(), tLam("b3", valTy(), func(b3 proof.Term) proof.Term {
										return tEx(listTy(chEntryTy()), tLam("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
											return mkBody(h, t, cnt, b0, b1, b2, b3, buf)
										}))
									}))
								}))
							}))
						}))
					}))
				}), goal, e1, tLam("t", bvTy(), func(t proof.Term) proof.Term {
					return tLam("e2", tEx(bvTy(), tLam("c", bvTy(), func(cnt proof.Term) proof.Term {
						return tEx(valTy(), tLam("b0", valTy(), func(b0 proof.Term) proof.Term {
							return tEx(valTy(), tLam("b1", valTy(), func(b1 proof.Term) proof.Term {
								return tEx(valTy(), tLam("b2", valTy(), func(b2 proof.Term) proof.Term {
									return tEx(valTy(), tLam("b3", valTy(), func(b3 proof.Term) proof.Term {
										return tEx(listTy(chEntryTy()), tLam("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
											return mkBody(h, t, cnt, b0, b1, b2, b3, buf)
										}))
									}))
								}))
							}))
						}))
					})), func(e2 proof.Term) proof.Term {
						return tExE(bvTy(), tLam("c", bvTy(), func(cnt proof.Term) proof.Term {
							return tEx(valTy(), tLam("b0", valTy(), func(b0 proof.Term) proof.Term {
								return tEx(valTy(), tLam("b1", valTy(), func(b1 proof.Term) proof.Term {
									return tEx(valTy(), tLam("b2", valTy(), func(b2 proof.Term) proof.Term {
										return tEx(valTy(), tLam("b3", valTy(), func(b3 proof.Term) proof.Term {
											return tEx(listTy(chEntryTy()), tLam("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
												return mkBody(h, t, cnt, b0, b1, b2, b3, buf)
											}))
										}))
									}))
								}))
							}))
						}), goal, e2, tLam("c", bvTy(), func(cnt proof.Term) proof.Term {
							return tLam("e3", tEx(valTy(), tLam("b0", valTy(), func(b0 proof.Term) proof.Term {
								return tEx(valTy(), tLam("b1", valTy(), func(b1 proof.Term) proof.Term {
									return tEx(valTy(), tLam("b2", valTy(), func(b2 proof.Term) proof.Term {
										return tEx(valTy(), tLam("b3", valTy(), func(b3 proof.Term) proof.Term {
											return tEx(listTy(chEntryTy()), tLam("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
												return mkBody(h, t, cnt, b0, b1, b2, b3, buf)
											}))
										}))
									}))
								}))
							})), func(e3 proof.Term) proof.Term {
								return tExE(valTy(), tLam("b0", valTy(), func(b0 proof.Term) proof.Term {
									return tEx(valTy(), tLam("b1", valTy(), func(b1 proof.Term) proof.Term {
										return tEx(valTy(), tLam("b2", valTy(), func(b2 proof.Term) proof.Term {
											return tEx(valTy(), tLam("b3", valTy(), func(b3 proof.Term) proof.Term {
												return tEx(listTy(chEntryTy()), tLam("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
													return mkBody(h, t, cnt, b0, b1, b2, b3, buf)
												}))
											}))
										}))
									}))
								}), goal, e3, tLam("b0", valTy(), func(b0 proof.Term) proof.Term {
									return tLam("e4", tEx(valTy(), tLam("b1", valTy(), func(b1 proof.Term) proof.Term {
										return tEx(valTy(), tLam("b2", valTy(), func(b2 proof.Term) proof.Term {
											return tEx(valTy(), tLam("b3", valTy(), func(b3 proof.Term) proof.Term {
												return tEx(listTy(chEntryTy()), tLam("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
													return mkBody(h, t, cnt, b0, b1, b2, b3, buf)
												}))
											}))
										}))
									})), func(e4 proof.Term) proof.Term {
										return tExE(valTy(), tLam("b1", valTy(), func(b1 proof.Term) proof.Term {
											return tEx(valTy(), tLam("b2", valTy(), func(b2 proof.Term) proof.Term {
												return tEx(valTy(), tLam("b3", valTy(), func(b3 proof.Term) proof.Term {
													return tEx(listTy(chEntryTy()), tLam("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
														return mkBody(h, t, cnt, b0, b1, b2, b3, buf)
													}))
												}))
											}))
										}), goal, e4, tLam("b1", valTy(), func(b1 proof.Term) proof.Term {
											return tLam("e5", tEx(valTy(), tLam("b2", valTy(), func(b2 proof.Term) proof.Term {
												return tEx(valTy(), tLam("b3", valTy(), func(b3 proof.Term) proof.Term {
													return tEx(listTy(chEntryTy()), tLam("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
														return mkBody(h, t, cnt, b0, b1, b2, b3, buf)
													}))
												}))
											})), func(e5 proof.Term) proof.Term {
												return tExE(valTy(), tLam("b2", valTy(), func(b2 proof.Term) proof.Term {
													return tEx(valTy(), tLam("b3", valTy(), func(b3 proof.Term) proof.Term {
														return tEx(listTy(chEntryTy()), tLam("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
															return mkBody(h, t, cnt, b0, b1, b2, b3, buf)
														}))
													}))
												}), goal, e5, tLam("b2", valTy(), func(b2 proof.Term) proof.Term {
													return tLam("e6", tEx(valTy(), tLam("b3", valTy(), func(b3 proof.Term) proof.Term {
														return tEx(listTy(chEntryTy()), tLam("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
															return mkBody(h, t, cnt, b0, b1, b2, b3, buf)
														}))
													})), func(e6 proof.Term) proof.Term {
														return tExE(valTy(), tLam("b3", valTy(), func(b3 proof.Term) proof.Term {
															return tEx(listTy(chEntryTy()), tLam("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
																return mkBody(h, t, cnt, b0, b1, b2, b3, buf)
															}))
														}), goal, e6, tLam("b3", valTy(), func(b3 proof.Term) proof.Term {
															return tLam("e7", tEx(listTy(chEntryTy()), tLam("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
																return mkBody(h, t, cnt, b0, b1, b2, b3, buf)
															})), func(e7 proof.Term) proof.Term {
																return tExE(listTy(chEntryTy()), tLam("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
																	return mkBody(h, t, cnt, b0, b1, b2, b3, buf)
																}), goal, e7, tLam("buf", listTy(chEntryTy()), func(buf proof.Term) proof.Term {
																	return tLam("hc", mkBody(h, t, cnt, b0, b1, b2, b3, buf), func(hc proof.Term) proof.Term {
																		p0 := tApp(c.L.isIdx, h)
																		p1 := tApp(c.L.isIdx, t)
																		p2 := tApp(c.L.isCnt, cnt)
																		p3 := tApps(c.L.allAccOK, tS, muVC, ps)
																		p4 := tEq(heapTy(), gh, tApps(c.L.mkGH, h, t, cnt, b0, b1, b2, b3))
																		p5 := tEq(muMapTy(), ms, tApps(c.G.muEntry, owner, muVC))
																		p6 := tEq(chMapTy(), cs, tApp(c.G.chEntry, buf))
																		r5 := tAnd(p5, p6)
																		r4 := tAnd(p4, r5)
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
																		h4 := tAndL(p4, r5, c4)
																		c5 := tAndR(p4, r5, c4)
																		h5 := tAndL(p5, p6, c5)
																		h6 := tAndR(p5, p6, c5)
																		return body(h, t, cnt, b0, b1, b2, b3, buf, gh, ms, cs, av, ps, na, obs,
																			h0, h1, h2, h3, h4, h5, h6)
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
					})
				}))
			})
		}))
	}
}

// packGOK constructs a proof of `RB.GlobalOK tS muVC owner (mkG (mkGH h t cnt b0 b1 b2 b3) (muEntry owner muVC) (chEntry buf) av ps na obs)`.
func (c *rbCtx) packGOKRaw(tS, muVC, owner, h, t, cnt, b0, b1, b2, b3, buf, av, ps, na, obs,
	hIdxH, hIdxT, hCntC, hAcc proof.Term,
) proof.Term {
	gh := tApps(c.L.mkGH, h, t, cnt, b0, b1, b2, b3)
	ms := tApps(c.G.muEntry, owner, muVC)
	cs := tApp(c.G.chEntry, buf)
	p0 := tApp(c.L.isIdx, h)
	p1 := tApp(c.L.isIdx, t)
	p2 := tApp(c.L.isCnt, cnt)
	p3 := tApps(c.L.allAccOK, tS, muVC, ps)
	p4 := tEq(heapTy(), gh, gh)
	p5 := tEq(muMapTy(), ms, ms)
	p6 := tEq(chMapTy(), cs, cs)
	hAnd := tAndI(p0, tAnd(p1, tAnd(p2, tAnd(p3, tAnd(p4, tAnd(p5, p6))))), hIdxH,
		tAndI(p1, tAnd(p2, tAnd(p3, tAnd(p4, tAnd(p5, p6)))), hIdxT,
			tAndI(p2, tAnd(p3, tAnd(p4, tAnd(p5, p6))), hCntC,
				tAndI(p3, tAnd(p4, tAnd(p5, p6)), hAcc,
					tAndI(p4, tAnd(p5, p6), tRefl(heapTy(), gh),
						tAndI(p5, p6, tRefl(muMapTy(), ms), tRefl(chMapTy(), cs)))))))
	mkBody := func(hx, tx, cx, b0x, b1x, b2x, b3x, bufx proof.Term) proof.Term {
		return tAnd(tApp(c.L.isIdx, hx),
			tAnd(tApp(c.L.isIdx, tx),
				tAnd(tApp(c.L.isCnt, cx),
					tAnd(tApps(c.L.allAccOK, tS, muVC, ps),
						tAnd(tEq(heapTy(), gh, tApps(c.L.mkGH, hx, tx, cx, b0x, b1x, b2x, b3x)),
							tAnd(tEq(muMapTy(), ms, tApps(c.G.muEntry, owner, muVC)),
								tEq(chMapTy(), cs, tApp(c.G.chEntry, bufx))))))))
	}
	return tExI(bvTy(), tLam("hx", bvTy(), func(hx proof.Term) proof.Term {
		return tEx(bvTy(), tLam("tx", bvTy(), func(tx proof.Term) proof.Term {
			return tEx(bvTy(), tLam("cx", bvTy(), func(cx proof.Term) proof.Term {
				return tEx(valTy(), tLam("b0x", valTy(), func(b0x proof.Term) proof.Term {
					return tEx(valTy(), tLam("b1x", valTy(), func(b1x proof.Term) proof.Term {
						return tEx(valTy(), tLam("b2x", valTy(), func(b2x proof.Term) proof.Term {
							return tEx(valTy(), tLam("b3x", valTy(), func(b3x proof.Term) proof.Term {
								return tEx(listTy(chEntryTy()), tLam("bufx", listTy(chEntryTy()), func(bufx proof.Term) proof.Term {
									return mkBody(hx, tx, cx, b0x, b1x, b2x, b3x, bufx)
								}))
							}))
						}))
					}))
				}))
			}))
		}))
	}), h,
		tExI(bvTy(), tLam("tx", bvTy(), func(tx proof.Term) proof.Term {
			return tEx(bvTy(), tLam("cx", bvTy(), func(cx proof.Term) proof.Term {
				return tEx(valTy(), tLam("b0x", valTy(), func(b0x proof.Term) proof.Term {
					return tEx(valTy(), tLam("b1x", valTy(), func(b1x proof.Term) proof.Term {
						return tEx(valTy(), tLam("b2x", valTy(), func(b2x proof.Term) proof.Term {
							return tEx(valTy(), tLam("b3x", valTy(), func(b3x proof.Term) proof.Term {
								return tEx(listTy(chEntryTy()), tLam("bufx", listTy(chEntryTy()), func(bufx proof.Term) proof.Term {
									return mkBody(h, tx, cx, b0x, b1x, b2x, b3x, bufx)
								}))
							}))
						}))
					}))
				}))
			}))
		}), t,
			tExI(bvTy(), tLam("cx", bvTy(), func(cx proof.Term) proof.Term {
				return tEx(valTy(), tLam("b0x", valTy(), func(b0x proof.Term) proof.Term {
					return tEx(valTy(), tLam("b1x", valTy(), func(b1x proof.Term) proof.Term {
						return tEx(valTy(), tLam("b2x", valTy(), func(b2x proof.Term) proof.Term {
							return tEx(valTy(), tLam("b3x", valTy(), func(b3x proof.Term) proof.Term {
								return tEx(listTy(chEntryTy()), tLam("bufx", listTy(chEntryTy()), func(bufx proof.Term) proof.Term {
									return mkBody(h, t, cx, b0x, b1x, b2x, b3x, bufx)
								}))
							}))
						}))
					}))
				}))
			}), cnt,
				tExI(valTy(), tLam("b0x", valTy(), func(b0x proof.Term) proof.Term {
					return tEx(valTy(), tLam("b1x", valTy(), func(b1x proof.Term) proof.Term {
						return tEx(valTy(), tLam("b2x", valTy(), func(b2x proof.Term) proof.Term {
							return tEx(valTy(), tLam("b3x", valTy(), func(b3x proof.Term) proof.Term {
								return tEx(listTy(chEntryTy()), tLam("bufx", listTy(chEntryTy()), func(bufx proof.Term) proof.Term {
									return mkBody(h, t, cnt, b0x, b1x, b2x, b3x, bufx)
								}))
							}))
						}))
					}))
				}), b0,
					tExI(valTy(), tLam("b1x", valTy(), func(b1x proof.Term) proof.Term {
						return tEx(valTy(), tLam("b2x", valTy(), func(b2x proof.Term) proof.Term {
							return tEx(valTy(), tLam("b3x", valTy(), func(b3x proof.Term) proof.Term {
								return tEx(listTy(chEntryTy()), tLam("bufx", listTy(chEntryTy()), func(bufx proof.Term) proof.Term {
									return mkBody(h, t, cnt, b0, b1x, b2x, b3x, bufx)
								}))
							}))
						}))
					}), b1,
						tExI(valTy(), tLam("b2x", valTy(), func(b2x proof.Term) proof.Term {
							return tEx(valTy(), tLam("b3x", valTy(), func(b3x proof.Term) proof.Term {
								return tEx(listTy(chEntryTy()), tLam("bufx", listTy(chEntryTy()), func(bufx proof.Term) proof.Term {
									return mkBody(h, t, cnt, b0, b1, b2x, b3x, bufx)
								}))
							}))
						}), b2,
							tExI(valTy(), tLam("b3x", valTy(), func(b3x proof.Term) proof.Term {
								return tEx(listTy(chEntryTy()), tLam("bufx", listTy(chEntryTy()), func(bufx proof.Term) proof.Term {
									return mkBody(h, t, cnt, b0, b1, b2, b3x, bufx)
								}))
							}), b3,
								tExI(listTy(chEntryTy()), tLam("bufx", listTy(chEntryTy()), func(bufx proof.Term) proof.Term {
									return mkBody(h, t, cnt, b0, b1, b2, b3, bufx)
								}), buf, hAnd))))))))
}

type rbGOKCache struct {
	elim  proof.Term
	intro proof.Term
}

var rbGOKCaches = map[*proof.Builder]*rbGOKCache{}

func (c *rbCtx) gokCache() *rbGOKCache {
	if gc, ok := rbGOKCaches[c.e.b]; ok {
		return gc
	}
	gc := &rbGOKCache{}
	rbGOKCaches[c.e.b] = gc
	e := c.e
	gc.intro = e.def("RB.GlobalOK_intro",
		tPis([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())},
			{"h", bvTy()}, {"t", bvTy()}, {"cnt", bvTy()},
			{"b0", valTy()}, {"b1", valTy()}, {"b2", valTy()}, {"b3", valTy()},
			{"buf", listTy(chEntryTy())}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())},
		}, func(v func(string) proof.Term) proof.Term {
			gh := tApps(c.L.mkGH, v("h"), v("t"), v("cnt"), v("b0"), v("b1"), v("b2"), v("b3"))
			ms := tApps(c.G.muEntry, v("owner"), v("muVC"))
			cs := tApp(c.G.chEntry, v("buf"))
			return tArrs(
				tApp(c.L.isIdx, v("h")),
				tApp(c.L.isIdx, v("t")),
				tApp(c.L.isCnt, v("cnt")),
				tApps(c.L.allAccOK, v("tS"), v("muVC"), v("ps")),
				tApps(c.G.gOK, v("tS"), v("muVC"), v("owner"), mkG(gh, ms, cs, v("av"), v("ps"), v("na"), v("obs"))))
		}),
		tLams([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())},
			{"h", bvTy()}, {"t", bvTy()}, {"cnt", bvTy()},
			{"b0", valTy()}, {"b1", valTy()}, {"b2", valTy()}, {"b3", valTy()},
			{"buf", listTy(chEntryTy())}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())},
		}, func(v func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApp(c.L.isIdx, v("h")),
				tApp(c.L.isIdx, v("t")),
				tApp(c.L.isCnt, v("cnt")),
				tApps(c.L.allAccOK, v("tS"), v("muVC"), v("ps")),
			}, func(hp []proof.Term) proof.Term {
				return c.packGOKRaw(v("tS"), v("muVC"), v("owner"),
					v("h"), v("t"), v("cnt"), v("b0"), v("b1"), v("b2"), v("b3"),
					v("buf"), v("av"), v("ps"), v("na"), v("obs"),
					hp[0], hp[1], hp[2], hp[3])
			})
		}))
	gc.elim = e.def("RB.GlobalOK_elim",
		tPis([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()},
			{"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())},
			{"goal", tProp},
		}, func(v func(string) proof.Term) proof.Term {
			g := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
			kTy := tPis([]tBnd{
				{"h", bvTy()}, {"t", bvTy()}, {"cnt", bvTy()},
				{"b0", valTy()}, {"b1", valTy()}, {"b2", valTy()}, {"b3", valTy()},
				{"buf", listTy(chEntryTy())},
			}, func(w func(string) proof.Term) proof.Term {
				return tArrs(
					tApp(c.L.isIdx, w("h")),
					tApp(c.L.isIdx, w("t")),
					tApp(c.L.isCnt, w("cnt")),
					tApps(c.L.allAccOK, v("tS"), v("muVC"), v("ps")),
					tEq(heapTy(), v("gh"), tApps(c.L.mkGH, w("h"), w("t"), w("cnt"), w("b0"), w("b1"), w("b2"), w("b3"))),
					tEq(muMapTy(), v("ms"), tApps(c.G.muEntry, v("owner"), v("muVC"))),
					tEq(chMapTy(), v("cs"), tApp(c.G.chEntry, w("buf"))),
					v("goal"))
			})
			return tArrs(tApps(c.G.gOK, v("tS"), v("muVC"), v("owner"), g), kTy, v("goal"))
		}),
		tLams([]tBnd{
			{"tS", natTy()}, {"muVC", vcTy()}, {"owner", optTy(natTy())},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()},
			{"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())},
			{"goal", tProp},
		}, func(v func(string) proof.Term) proof.Term {
			g := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
			kTy := tPis([]tBnd{
				{"h", bvTy()}, {"t", bvTy()}, {"cnt", bvTy()},
				{"b0", valTy()}, {"b1", valTy()}, {"b2", valTy()}, {"b3", valTy()},
				{"buf", listTy(chEntryTy())},
			}, func(w func(string) proof.Term) proof.Term {
				return tArrs(
					tApp(c.L.isIdx, w("h")),
					tApp(c.L.isIdx, w("t")),
					tApp(c.L.isCnt, w("cnt")),
					tApps(c.L.allAccOK, v("tS"), v("muVC"), v("ps")),
					tEq(heapTy(), v("gh"), tApps(c.L.mkGH, w("h"), w("t"), w("cnt"), w("b0"), w("b1"), w("b2"), w("b3"))),
					tEq(muMapTy(), v("ms"), tApps(c.G.muEntry, v("owner"), v("muVC"))),
					tEq(chMapTy(), v("cs"), tApp(c.G.chEntry, w("buf"))),
					v("goal"))
			})
			return tLamPrems([]proof.Term{tApps(c.G.gOK, v("tS"), v("muVC"), v("owner"), g), kTy}, func(hp []proof.Term) proof.Term {
				return c.unpackGOKRaw(v("tS"), v("muVC"), v("owner"), v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"), v("goal"), hp[0],
					func(h, t, cnt, b0, b1, b2, b3, buf, _, _, _, _, _, _, _,
						hIdxH, hIdxT, hCntC, hAcc, hGH, hMS, hCS proof.Term,
					) proof.Term {
						return tApps(hp[1], h, t, cnt, b0, b1, b2, b3, buf, hIdxH, hIdxT, hCntC, hAcc, hGH, hMS, hCS)
					})
			})
		}))
	return gc
}

func (c *rbCtx) unpackGOKMk(tS, muVC, owner, gh, ms, cs, av, ps, na, obs, goal, hGOK proof.Term,
	body func(h, t, cnt, b0, b1, b2, b3, buf, gh, ms, cs, av, ps, na, obs,
		hIdxH, hIdxT, hCntC, hAcc, hGH, hMS, hCS proof.Term) proof.Term,
) proof.Term {
	gc := c.gokCache()
	k := tLams([]tBnd{
		{"h", bvTy()}, {"t", bvTy()}, {"cnt", bvTy()},
		{"b0", valTy()}, {"b1", valTy()}, {"b2", valTy()}, {"b3", valTy()},
		{"buf", listTy(chEntryTy())},
	}, func(w func(string) proof.Term) proof.Term {
		return tLamPrems([]proof.Term{
			tApp(c.L.isIdx, w("h")),
			tApp(c.L.isIdx, w("t")),
			tApp(c.L.isCnt, w("cnt")),
			tApps(c.L.allAccOK, tS, muVC, ps),
			tEq(heapTy(), gh, tApps(c.L.mkGH, w("h"), w("t"), w("cnt"), w("b0"), w("b1"), w("b2"), w("b3"))),
			tEq(muMapTy(), ms, tApps(c.G.muEntry, owner, muVC)),
			tEq(chMapTy(), cs, tApp(c.G.chEntry, w("buf"))),
		}, func(hp []proof.Term) proof.Term {
			return body(w("h"), w("t"), w("cnt"), w("b0"), w("b1"), w("b2"), w("b3"), w("buf"),
				gh, ms, cs, av, ps, na, obs, hp[0], hp[1], hp[2], hp[3], hp[4], hp[5], hp[6])
		})
	})
	return tApps(gc.elim, tS, muVC, owner, gh, ms, cs, av, ps, na, obs, goal, hGOK, k)
}

func (c *rbCtx) unpackGOK(tS, muVC, owner, g, goal, hGOK proof.Term,
	body func(h, t, cnt, b0, b1, b2, b3, buf, gh, ms, cs, av, ps, na, obs,
		hIdxH, hIdxT, hCntC, hAcc, hGH, hMS, hCS proof.Term) proof.Term,
) proof.Term {
	gc := c.gokCache()
	return tGUnpack(g, func(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
		k := tLams([]tBnd{
			{"h", bvTy()}, {"t", bvTy()}, {"cnt", bvTy()},
			{"b0", valTy()}, {"b1", valTy()}, {"b2", valTy()}, {"b3", valTy()},
			{"buf", listTy(chEntryTy())},
		}, func(w func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tApp(c.L.isIdx, w("h")),
				tApp(c.L.isIdx, w("t")),
				tApp(c.L.isCnt, w("cnt")),
				tApps(c.L.allAccOK, tS, muVC, ps),
				tEq(heapTy(), gh, tApps(c.L.mkGH, w("h"), w("t"), w("cnt"), w("b0"), w("b1"), w("b2"), w("b3"))),
				tEq(muMapTy(), ms, tApps(c.G.muEntry, owner, muVC)),
				tEq(chMapTy(), cs, tApp(c.G.chEntry, w("buf"))),
			}, func(hp []proof.Term) proof.Term {
				return body(w("h"), w("t"), w("cnt"), w("b0"), w("b1"), w("b2"), w("b3"), w("buf"),
					gh, ms, cs, av, ps, na, obs, hp[0], hp[1], hp[2], hp[3], hp[4], hp[5], hp[6])
			})
		})
		return tApps(gc.elim, tS, muVC, owner, gh, ms, cs, av, ps, na, obs, goal, hGOK, k)
	})
}

func (c *rbCtx) packGOK(tS, muVC, owner, h, t, cnt, b0, b1, b2, b3, buf, av, ps, na, obs,
	hIdxH, hIdxT, hCntC, hAcc proof.Term,
) proof.Term {
	gc := c.gokCache()
	return tApps(gc.intro, tS, muVC, owner, h, t, cnt, b0, b1, b2, b3, buf, av, ps, na, obs, hIdxH, hIdxT, hCntC, hAcc)
}

// buildRingBufProof is the top-level entry called from ringbuf_proof.go.
func (e *tEnv) buildRingBufProof(
	p proof.Term,
	entryID int,
	prop proof.Term,
	L *rbVCLib,
	I *rbInvLib,
	G *rbGlobalLib,
	fnDef map[int]proof.Term,
	fnBodyRaw map[int]proof.Term,
	fnBodyDef map[int]proof.Term,
	fnParamsDef map[int]proof.Term,
	fnLkDef map[int]proof.Term,
	hlHWEq proof.Term,
	hlHWNe proof.Term,
	ghRead [6]proof.Term,
	ghWrite [5]proof.Term,
	ghReadIdx proof.Term,
	ghWriteIdx proof.Term,
	rewriteBVs func(proof.Term) proof.Term,
) error {
	c := &rbCtx{
		e: e, p: p, L: L, I: I, G: G,
		fnDef: fnDef, fnBodyRaw: fnBodyRaw, fnBodyDef: fnBodyDef,
		fnParamsDef: fnParamsDef, fnLkDef: fnLkDef,
		hlHWEq: hlHWEq, hlHWNe: hlHWNe,
		ghRead: ghRead, ghWrite: ghWrite, ghReadIdx: ghReadIdx, ghWriteIdx: ghWriteIdx,
		rw: rewriteBVs,
	}
	c.initHelpers()
	return c.buildAll(entryID, prop)
}
