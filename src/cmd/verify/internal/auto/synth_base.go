// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package auto

import (
	"fmt"
	"time"

	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/opsem"
)

// execSynth synthesizes zero-DeclAxiom DTT proofs for single-threaded CoreGo
// programs across Safety, k-Safety, Liveness, and Refinement.
type execSynth struct {
	cb        *CertBuilder
	h         *hoasBuilder
	env       *kernel.Env
	prefix    string
	deadline  time.Time
	defs      map[string]kernel.Term
	natCache  map[int]kernel.Term
	bvCache   map[string]kernel.Term
	termCache map[string]kernel.Term
	symCnt    map[string]int
}

func (e *execSynth) checkDeadline() error {
	if !e.deadline.IsZero() && time.Now().After(e.deadline) {
		return fmt.Errorf("synthesis timeout exceeded")
	}
	return nil
}

func newExecSynth(cb *CertBuilder, env *kernel.Env) *execSynth {
	return &execSynth{
		cb:        cb,
		h:         &hoasBuilder{},
		env:       env,
		prefix:    "Auto.Exec.",
		defs:      make(map[string]kernel.Term),
		natCache:  make(map[int]kernel.Term),
		bvCache:   make(map[string]kernel.Term),
		termCache: make(map[string]kernel.Term),
		symCnt:    make(map[string]int),
	}
}

func (e *execSynth) def(name string, ty, val kernel.Term) kernel.Term {
	if c, ok := e.defs[name]; ok {
		return c
	}
	c := e.cb.AddDef(name, ty, val, nil)
	e.defs[name] = c
	return c
}

func (e *execSynth) c(short string) kernel.Term {
	return kernel.Const(e.prefix + short)
}

func (e *execSynth) internNat(n int) kernel.Term {
	if n <= 1 {
		return EncodeNat(n)
	}
	if c, ok := e.natCache[n]; ok {
		return c
	}
	prev := e.internNat(n - 1)
	c := e.def(fmt.Sprintf("%sn_%d", e.prefix, n), cgNatTy(), kernel.App(kernel.Const(opsem.NatSucc), prev))
	e.natCache[n] = c
	return c
}

func (e *execSynth) internBV(width string, val uint64) kernel.Term {
	key := fmt.Sprintf("%s_%d", width, val)
	if c, ok := e.bvCache[key]; ok {
		return c
	}
	raw, err := EncodeBVConst(width, val)
	if err != nil {
		panic(err)
	}
	c := e.def(fmt.Sprintf("%sbv_%s", e.prefix, key), cgBVTy(), raw)
	e.bvCache[key] = c
	return c
}

func (e *execSynth) compactTerm(t kernel.Term) kernel.Term {
	if t == nil {
		return nil
	}
	if w, v, ok := cgDecodeBV(t); ok {
		return e.internBV(w, v)
	}
	if n, ok := cgDecodeNat(t); ok && n >= 2 {
		return e.internNat(n)
	}
	switch t := t.(type) {
	case kernel.AppTerm:
		return kernel.App(e.compactTerm(t.Fn), e.compactTerm(t.Arg))
	case kernel.LamTerm:
		return kernel.Lam(t.Name, e.compactTerm(t.Type), e.compactTerm(t.Body))
	case kernel.PiTerm:
		return kernel.Pi(t.Name, e.compactTerm(t.Type), e.compactTerm(t.Body))
	case kernel.LetTerm:
		return kernel.Let(t.Name, e.compactTerm(t.Type), e.compactTerm(t.Val), e.compactTerm(t.Body))
	default:
		return t
	}
}

func (e *execSynth) intern(tag string, ty, val kernel.Term) kernel.Term {
	if c, ok := val.(kernel.ConstTerm); ok {
		return c
	}
	comp := e.compactTerm(val)
	key := tag + ":" + TermKey(comp)
	if c, ok := e.termCache[key]; ok {
		return c
	}
	e.symCnt[tag]++
	name := fmt.Sprintf("%s%s_%d", e.prefix, tag, e.symCnt[tag])
	c := e.def(name, ty, comp)
	e.termCache[key] = c
	return c
}

// buildBaseLib registers all shared zero-axiom operational semantics lemmas.
func (e *execSynth) buildBaseLib() {
	if _, ok := e.defs[e.prefix+"sysStep_term"]; ok {
		return
	}
	h := e.h

	// 0. Shared O(1) equality & congruence lemmas (prevents exponential term duplication).
	type0 := kernel.Sort(LevelOne)
	e.def(e.prefix+"eq_symm",
		h.pi("A", type0, func(A kernel.Term) kernel.Term {
			return h.pis([]hBnd{{"a", A}, {"b", A}}, func(v func(string) kernel.Term) kernel.Term {
				return h.arr(h.eq(A, v("a"), v("b")), h.eq(A, v("b"), v("a")))
			})
		}),
		h.lam("A", type0, func(A kernel.Term) kernel.Term {
			return h.lams([]hBnd{{"a", A}, {"b", A}}, func(v func(string) kernel.Term) kernel.Term {
				return h.lam("hab", h.eq(A, v("a"), v("b")), func(hab kernel.Term) kernel.Term {
					return h.eqSymm(A, v("a"), v("b"), hab)
				})
			})
		}))
	e.def(e.prefix+"eq_trans",
		h.pi("A", type0, func(A kernel.Term) kernel.Term {
			return h.pis([]hBnd{{"a", A}, {"b", A}, {"c", A}}, func(v func(string) kernel.Term) kernel.Term {
				return h.arrs(h.eq(A, v("a"), v("b")), h.eq(A, v("b"), v("c")), h.eq(A, v("a"), v("c")))
			})
		}),
		h.lam("A", type0, func(A kernel.Term) kernel.Term {
			return h.lams([]hBnd{{"a", A}, {"b", A}, {"c", A}}, func(v func(string) kernel.Term) kernel.Term {
				return h.lam("hab", h.eq(A, v("a"), v("b")), func(hab kernel.Term) kernel.Term {
					return h.lam("hbc", h.eq(A, v("b"), v("c")), func(hbc kernel.Term) kernel.Term {
						return h.eqTrans(A, v("a"), v("b"), v("c"), hab, hbc)
					})
				})
			})
		}))
	e.def(e.prefix+"eq_subst",
		h.pi("A", type0, func(A kernel.Term) kernel.Term {
			return h.pi("P", h.arr(A, PropSort), func(P kernel.Term) kernel.Term {
				return h.pis([]hBnd{{"a", A}, {"b", A}}, func(v func(string) kernel.Term) kernel.Term {
					return h.arrs(h.eq(A, v("a"), v("b")), kernel.App(P, v("a")), kernel.App(P, v("b")))
				})
			})
		}),
		h.lam("A", type0, func(A kernel.Term) kernel.Term {
			return h.lam("P", h.arr(A, PropSort), func(P kernel.Term) kernel.Term {
				return h.lams([]hBnd{{"a", A}, {"b", A}}, func(v func(string) kernel.Term) kernel.Term {
					return h.lam("hab", h.eq(A, v("a"), v("b")), func(hab kernel.Term) kernel.Term {
						return h.lam("pa", kernel.App(P, v("a")), func(pa kernel.Term) kernel.Term {
							return h.eqSubst(A, P, v("a"), v("b"), hab, pa)
						})
					})
				})
			})
		}))
	e.def(e.prefix+"congr_arg",
		h.pi("A", type0, func(A kernel.Term) kernel.Term {
			return h.pi("B", type0, func(B kernel.Term) kernel.Term {
				return h.pi("f", h.arr(A, B), func(f kernel.Term) kernel.Term {
					return h.pis([]hBnd{{"a", A}, {"b", A}}, func(v func(string) kernel.Term) kernel.Term {
						return h.arr(h.eq(A, v("a"), v("b")), h.eq(B, kernel.App(f, v("a")), kernel.App(f, v("b"))))
					})
				})
			})
		}),
		h.lam("A", type0, func(A kernel.Term) kernel.Term {
			return h.lam("B", type0, func(B kernel.Term) kernel.Term {
				return h.lam("f", h.arr(A, B), func(f kernel.Term) kernel.Term {
					return h.lams([]hBnd{{"a", A}, {"b", A}}, func(v func(string) kernel.Term) kernel.Term {
						return h.lam("hab", h.eq(A, v("a"), v("b")), func(hab kernel.Term) kernel.Term {
							return h.congrArg(A, B, f, v("a"), v("b"), hab)
						})
					})
				})
			})
		}))
	// From this point on, all hoasBuilder eqSymm/eqTrans/eqSubst/congrArg calls use the O(1) DeclDefs!
	h.eqPrefix = e.prefix

	// Multi-field congruence helpers for LocalState, GlobalState, and Config.running.
	e.def(e.prefix+"congr_loc",
		h.pis([]hBnd{
			{"lh1", cgHeapTy()}, {"lh2", cgHeapTy()},
			{"ds1", cgListTy(cgDefTy())}, {"ds2", cgListTy(cgDefTy())},
			{"p1", cgPanTy()}, {"p2", cgPanTy()},
			{"vc1", cgVCTy()}, {"vc2", cgVCTy()},
			{"fs1", cgListTy(cgFrTy())}, {"fs2", cgListTy(cgFrTy())},
		}, func(v func(string) kernel.Term) kernel.Term {
			return h.arrs(
				h.eq(cgHeapTy(), v("lh1"), v("lh2")),
				h.eq(cgListTy(cgDefTy()), v("ds1"), v("ds2")),
				h.eq(cgPanTy(), v("p1"), v("p2")),
				h.eq(cgVCTy(), v("vc1"), v("vc2")),
				h.eq(cgListTy(cgFrTy()), v("fs1"), v("fs2")),
				h.eq(cgLocTy(), cgLoc(v("lh1"), v("ds1"), v("p1"), v("vc1"), v("fs1")), cgLoc(v("lh2"), v("ds2"), v("p2"), v("vc2"), v("fs2"))),
			)
		}),
		h.lams([]hBnd{
			{"lh1", cgHeapTy()}, {"lh2", cgHeapTy()},
			{"ds1", cgListTy(cgDefTy())}, {"ds2", cgListTy(cgDefTy())},
			{"p1", cgPanTy()}, {"p2", cgPanTy()},
			{"vc1", cgVCTy()}, {"vc2", cgVCTy()},
			{"fs1", cgListTy(cgFrTy())}, {"fs2", cgListTy(cgFrTy())},
		}, func(v func(string) kernel.Term) kernel.Term {
			return h.lamPrems([]kernel.Term{
				h.eq(cgHeapTy(), v("lh1"), v("lh2")),
				h.eq(cgListTy(cgDefTy()), v("ds1"), v("ds2")),
				h.eq(cgPanTy(), v("p1"), v("p2")),
				h.eq(cgVCTy(), v("vc1"), v("vc2")),
				h.eq(cgListTy(cgFrTy()), v("fs1"), v("fs2")),
			}, func(hs []kernel.Term) kernel.Term {
				t0 := cgLoc(v("lh1"), v("ds1"), v("p1"), v("vc1"), v("fs1"))
				t1 := cgLoc(v("lh2"), v("ds1"), v("p1"), v("vc1"), v("fs1"))
				t2 := cgLoc(v("lh2"), v("ds2"), v("p1"), v("vc1"), v("fs1"))
				t3 := cgLoc(v("lh2"), v("ds2"), v("p2"), v("vc1"), v("fs1"))
				t4 := cgLoc(v("lh2"), v("ds2"), v("p2"), v("vc2"), v("fs1"))
				t5 := cgLoc(v("lh2"), v("ds2"), v("p2"), v("vc2"), v("fs2"))
				s1 := h.congrArg(cgHeapTy(), cgLocTy(), h.lam("x", cgHeapTy(), func(x kernel.Term) kernel.Term { return cgLoc(x, v("ds1"), v("p1"), v("vc1"), v("fs1")) }), v("lh1"), v("lh2"), hs[0])
				s2 := h.congrArg(cgListTy(cgDefTy()), cgLocTy(), h.lam("x", cgListTy(cgDefTy()), func(x kernel.Term) kernel.Term { return cgLoc(v("lh2"), x, v("p1"), v("vc1"), v("fs1")) }), v("ds1"), v("ds2"), hs[1])
				s3 := h.congrArg(cgPanTy(), cgLocTy(), h.lam("x", cgPanTy(), func(x kernel.Term) kernel.Term { return cgLoc(v("lh2"), v("ds2"), x, v("vc1"), v("fs1")) }), v("p1"), v("p2"), hs[2])
				s4 := h.congrArg(cgVCTy(), cgLocTy(), h.lam("x", cgVCTy(), func(x kernel.Term) kernel.Term { return cgLoc(v("lh2"), v("ds2"), v("p2"), x, v("fs1")) }), v("vc1"), v("vc2"), hs[3])
				s5 := h.congrArg(cgListTy(cgFrTy()), cgLocTy(), h.lam("x", cgListTy(cgFrTy()), func(x kernel.Term) kernel.Term { return cgLoc(v("lh2"), v("ds2"), v("p2"), v("vc2"), x) }), v("fs1"), v("fs2"), hs[4])
				acc := h.eqTrans(cgLocTy(), t0, t1, t2, s1, s2)
				acc = h.eqTrans(cgLocTy(), t0, t2, t3, acc, s3)
				acc = h.eqTrans(cgLocTy(), t0, t3, t4, acc, s4)
				return h.eqTrans(cgLocTy(), t0, t4, t5, acc, s5)
			})
		}))

	e.def(e.prefix+"congr_glob",
		h.pis([]hBnd{
			{"gh1", cgHeapTy()}, {"gh2", cgHeapTy()},
			{"ms1", cgMuMapTy()}, {"ms2", cgMuMapTy()},
			{"cs1", cgChMapTy()}, {"cs2", cgChMapTy()},
			{"av1", cgVCMapTy()}, {"av2", cgVCMapTy()},
			{"ps1", cgListTy(cgAccTy())}, {"ps2", cgListTy(cgAccTy())},
			{"na1", cgNatTy()}, {"na2", cgNatTy()},
			{"o1", cgListTy(cgValTy())}, {"o2", cgListTy(cgValTy())},
		}, func(v func(string) kernel.Term) kernel.Term {
			return h.arrs(
				h.eq(cgHeapTy(), v("gh1"), v("gh2")),
				h.eq(cgMuMapTy(), v("ms1"), v("ms2")),
				h.eq(cgChMapTy(), v("cs1"), v("cs2")),
				h.eq(cgVCMapTy(), v("av1"), v("av2")),
				h.eq(cgListTy(cgAccTy()), v("ps1"), v("ps2")),
				h.eq(cgNatTy(), v("na1"), v("na2")),
				h.eq(cgListTy(cgValTy()), v("o1"), v("o2")),
				h.eq(cgGTy(), cgGlob(v("gh1"), v("ms1"), v("cs1"), v("av1"), v("ps1"), v("na1"), v("o1")), cgGlob(v("gh2"), v("ms2"), v("cs2"), v("av2"), v("ps2"), v("na2"), v("o2"))),
			)
		}),
		h.lams([]hBnd{
			{"gh1", cgHeapTy()}, {"gh2", cgHeapTy()},
			{"ms1", cgMuMapTy()}, {"ms2", cgMuMapTy()},
			{"cs1", cgChMapTy()}, {"cs2", cgChMapTy()},
			{"av1", cgVCMapTy()}, {"av2", cgVCMapTy()},
			{"ps1", cgListTy(cgAccTy())}, {"ps2", cgListTy(cgAccTy())},
			{"na1", cgNatTy()}, {"na2", cgNatTy()},
			{"o1", cgListTy(cgValTy())}, {"o2", cgListTy(cgValTy())},
		}, func(v func(string) kernel.Term) kernel.Term {
			return h.lamPrems([]kernel.Term{
				h.eq(cgHeapTy(), v("gh1"), v("gh2")),
				h.eq(cgMuMapTy(), v("ms1"), v("ms2")),
				h.eq(cgChMapTy(), v("cs1"), v("cs2")),
				h.eq(cgVCMapTy(), v("av1"), v("av2")),
				h.eq(cgListTy(cgAccTy()), v("ps1"), v("ps2")),
				h.eq(cgNatTy(), v("na1"), v("na2")),
				h.eq(cgListTy(cgValTy()), v("o1"), v("o2")),
			}, func(hs []kernel.Term) kernel.Term {
				t0 := cgGlob(v("gh1"), v("ms1"), v("cs1"), v("av1"), v("ps1"), v("na1"), v("o1"))
				t1 := cgGlob(v("gh2"), v("ms1"), v("cs1"), v("av1"), v("ps1"), v("na1"), v("o1"))
				t2 := cgGlob(v("gh2"), v("ms2"), v("cs1"), v("av1"), v("ps1"), v("na1"), v("o1"))
				t3 := cgGlob(v("gh2"), v("ms2"), v("cs2"), v("av1"), v("ps1"), v("na1"), v("o1"))
				t4 := cgGlob(v("gh2"), v("ms2"), v("cs2"), v("av2"), v("ps1"), v("na1"), v("o1"))
				t5 := cgGlob(v("gh2"), v("ms2"), v("cs2"), v("av2"), v("ps2"), v("na1"), v("o1"))
				t6 := cgGlob(v("gh2"), v("ms2"), v("cs2"), v("av2"), v("ps2"), v("na2"), v("o1"))
				t7 := cgGlob(v("gh2"), v("ms2"), v("cs2"), v("av2"), v("ps2"), v("na2"), v("o2"))
				s1 := h.congrArg(cgHeapTy(), cgGTy(), h.lam("x", cgHeapTy(), func(x kernel.Term) kernel.Term { return cgGlob(x, v("ms1"), v("cs1"), v("av1"), v("ps1"), v("na1"), v("o1")) }), v("gh1"), v("gh2"), hs[0])
				s2 := h.congrArg(cgMuMapTy(), cgGTy(), h.lam("x", cgMuMapTy(), func(x kernel.Term) kernel.Term { return cgGlob(v("gh2"), x, v("cs1"), v("av1"), v("ps1"), v("na1"), v("o1")) }), v("ms1"), v("ms2"), hs[1])
				s3 := h.congrArg(cgChMapTy(), cgGTy(), h.lam("x", cgChMapTy(), func(x kernel.Term) kernel.Term { return cgGlob(v("gh2"), v("ms2"), x, v("av1"), v("ps1"), v("na1"), v("o1")) }), v("cs1"), v("cs2"), hs[2])
				s4 := h.congrArg(cgVCMapTy(), cgGTy(), h.lam("x", cgVCMapTy(), func(x kernel.Term) kernel.Term { return cgGlob(v("gh2"), v("ms2"), v("cs2"), x, v("ps1"), v("na1"), v("o1")) }), v("av1"), v("av2"), hs[3])
				s5 := h.congrArg(cgListTy(cgAccTy()), cgGTy(), h.lam("x", cgListTy(cgAccTy()), func(x kernel.Term) kernel.Term { return cgGlob(v("gh2"), v("ms2"), v("cs2"), v("av2"), x, v("na1"), v("o1")) }), v("ps1"), v("ps2"), hs[4])
				s6 := h.congrArg(cgNatTy(), cgGTy(), h.lam("x", cgNatTy(), func(x kernel.Term) kernel.Term { return cgGlob(v("gh2"), v("ms2"), v("cs2"), v("av2"), v("ps2"), x, v("o1")) }), v("na1"), v("na2"), hs[5])
				s7 := h.congrArg(cgListTy(cgValTy()), cgGTy(), h.lam("x", cgListTy(cgValTy()), func(x kernel.Term) kernel.Term { return cgGlob(v("gh2"), v("ms2"), v("cs2"), v("av2"), v("ps2"), v("na2"), x) }), v("o1"), v("o2"), hs[6])
				acc := h.eqTrans(cgGTy(), t0, t1, t2, s1, s2)
				acc = h.eqTrans(cgGTy(), t0, t2, t3, acc, s3)
				acc = h.eqTrans(cgGTy(), t0, t3, t4, acc, s4)
				acc = h.eqTrans(cgGTy(), t0, t4, t5, acc, s5)
				acc = h.eqTrans(cgGTy(), t0, t5, t6, acc, s6)
				return h.eqTrans(cgGTy(), t0, t6, t7, acc, s7)
			})
		}))

	e.def(e.prefix+"congr_cfg_run",
		h.pis([]hBnd{{"s1", cgStmtTy()}, {"s2", cgStmtTy()}, {"l1", cgLocTy()}, {"l2", cgLocTy()}, {"g1", cgGTy()}, {"g2", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arrs(
				h.eq(cgStmtTy(), v("s1"), v("s2")),
				h.eq(cgLocTy(), v("l1"), v("l2")),
				h.eq(cgGTy(), v("g1"), v("g2")),
				h.eq(cgCfgTy(), cgRunCfg(v("s1"), v("l1"), v("g1")), cgRunCfg(v("s2"), v("l2"), v("g2"))),
			)
		}),
		h.lams([]hBnd{{"s1", cgStmtTy()}, {"s2", cgStmtTy()}, {"l1", cgLocTy()}, {"l2", cgLocTy()}, {"g1", cgGTy()}, {"g2", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lamPrems([]kernel.Term{
				h.eq(cgStmtTy(), v("s1"), v("s2")),
				h.eq(cgLocTy(), v("l1"), v("l2")),
				h.eq(cgGTy(), v("g1"), v("g2")),
			}, func(hs []kernel.Term) kernel.Term {
				t0 := cgRunCfg(v("s1"), v("l1"), v("g1"))
				t1 := cgRunCfg(v("s2"), v("l1"), v("g1"))
				t2 := cgRunCfg(v("s2"), v("l2"), v("g1"))
				t3 := cgRunCfg(v("s2"), v("l2"), v("g2"))
				s1 := h.congrArg(cgStmtTy(), cgCfgTy(), h.lam("x", cgStmtTy(), func(x kernel.Term) kernel.Term { return cgRunCfg(x, v("l1"), v("g1")) }), v("s1"), v("s2"), hs[0])
				s2 := h.congrArg(cgLocTy(), cgCfgTy(), h.lam("x", cgLocTy(), func(x kernel.Term) kernel.Term { return cgRunCfg(v("s2"), x, v("g1")) }), v("l1"), v("l2"), hs[1])
				s3 := h.congrArg(cgGTy(), cgCfgTy(), h.lam("x", cgGTy(), func(x kernel.Term) kernel.Term { return cgRunCfg(v("s2"), v("l2"), x) }), v("g1"), v("g2"), hs[2])
				return h.eqTrans(cgCfgTy(), t0, t2, t3, h.eqTrans(cgCfgTy(), t0, t1, t2, s1, s2), s3)
			})
		}))

	// 1. Bool discriminators
	e.def(e.prefix+"true_ne_false",
		h.arr(h.eq(cgBoolTy(), cgBool(true), cgBool(false)), MkFalse()),
		h.lam("heq", h.eq(cgBoolTy(), cgBool(true), cgBool(false)), func(heq kernel.Term) kernel.Term {
			mot := h.lam("b", cgBoolTy(), func(b kernel.Term) kernel.Term {
				return h.lam("_", h.eq(cgBoolTy(), cgBool(true), b), func(kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.BoolRec, LevelOne),
						h.lam("_", cgBoolTy(), func(kernel.Term) kernel.Term { return PropSort }),
						MkFalse(), MkTrue(), b)
				})
			})
			return h.eqRec(cgBoolTy(), cgBool(true), mot, MkTrueIntro(), cgBool(false), heq)
		}))

	e.def(e.prefix+"false_ne_true",
		h.arr(h.eq(cgBoolTy(), cgBool(false), cgBool(true)), MkFalse()),
		h.lam("heq", h.eq(cgBoolTy(), cgBool(false), cgBool(true)), func(heq kernel.Term) kernel.Term {
			return kernel.App(e.c("true_ne_false"), h.eqSymm(cgBoolTy(), cgBool(false), cgBool(true), heq))
		}))

	// 2. Option / List / Val / SysConfig / Config / ThreadState / SysState discriminators & projections
	e.def(e.prefix+"opt_val_some_inj",
		h.pis([]hBnd{{"a", cgValTy()}, {"b", cgValTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(h.eq(cgOptTy(cgValTy()), cgSome(cgValTy(), v("a")), cgSome(cgValTy(), v("b"))), h.eq(cgValTy(), v("a"), v("b")))
		}),
		h.lams([]hBnd{{"a", cgValTy()}, {"b", cgValTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("heq", h.eq(cgOptTy(cgValTy()), cgSome(cgValTy(), v("a")), cgSome(cgValTy(), v("b"))), func(heq kernel.Term) kernel.Term {
				proj := h.lam("o", cgOptTy(cgValTy()), func(o kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.OptionRec, LevelOne), cgValTy(),
						h.lam("_", cgOptTy(cgValTy()), func(kernel.Term) kernel.Term { return cgValTy() }),
						v("a"),
						h.lam("x", cgValTy(), func(x kernel.Term) kernel.Term { return x }),
						o)
				})
				return h.congrArg(cgOptTy(cgValTy()), cgValTy(), proj, cgSome(cgValTy(), v("a")), cgSome(cgValTy(), v("b")), heq)
			})
		}))

	e.def(e.prefix+"opt_func_some_inj",
		h.pis([]hBnd{{"a", cgFuncTy()}, {"b", cgFuncTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(h.eq(cgOptTy(cgFuncTy()), cgSome(cgFuncTy(), v("a")), cgSome(cgFuncTy(), v("b"))), h.eq(cgFuncTy(), v("a"), v("b")))
		}),
		h.lams([]hBnd{{"a", cgFuncTy()}, {"b", cgFuncTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("heq", h.eq(cgOptTy(cgFuncTy()), cgSome(cgFuncTy(), v("a")), cgSome(cgFuncTy(), v("b"))), func(heq kernel.Term) kernel.Term {
				proj := h.lam("o", cgOptTy(cgFuncTy()), func(o kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.OptionRec, LevelOne), cgFuncTy(),
						h.lam("_", cgOptTy(cgFuncTy()), func(kernel.Term) kernel.Term { return cgFuncTy() }),
						v("a"),
						h.lam("x", cgFuncTy(), func(x kernel.Term) kernel.Term { return x }),
						o)
				})
				return h.congrArg(cgOptTy(cgFuncTy()), cgFuncTy(), proj, cgSome(cgFuncTy(), v("a")), cgSome(cgFuncTy(), v("b")), heq)
			})
		}))

	e.def(e.prefix+"opt_vlist_some_inj",
		h.pis([]hBnd{{"a", cgListTy(cgValTy())}, {"b", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) kernel.Term {
			lt := cgListTy(cgValTy())
			return h.arr(h.eq(cgOptTy(lt), cgSome(lt, v("a")), cgSome(lt, v("b"))), h.eq(lt, v("a"), v("b")))
		}),
		h.lams([]hBnd{{"a", cgListTy(cgValTy())}, {"b", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) kernel.Term {
			lt := cgListTy(cgValTy())
			return h.lam("heq", h.eq(cgOptTy(lt), cgSome(lt, v("a")), cgSome(lt, v("b"))), func(heq kernel.Term) kernel.Term {
				proj := h.lam("o", cgOptTy(lt), func(o kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.OptionRec, LevelOne), lt,
						h.lam("_", cgOptTy(lt), func(kernel.Term) kernel.Term { return lt }),
						v("a"),
						h.lam("x", lt, func(x kernel.Term) kernel.Term { return x }),
						o)
				})
				return h.congrArg(cgOptTy(lt), lt, proj, cgSome(lt, v("a")), cgSome(lt, v("b")), heq)
			})
		}))

	e.def(e.prefix+"val_bool_inj",
		h.pis([]hBnd{{"a", cgBoolTy()}, {"b", cgBoolTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(h.eq(cgValTy(), kernel.App(kernel.Const(opsem.ValBool), v("a")), kernel.App(kernel.Const(opsem.ValBool), v("b"))), h.eq(cgBoolTy(), v("a"), v("b")))
		}),
		h.lams([]hBnd{{"a", cgBoolTy()}, {"b", cgBoolTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("heq", h.eq(cgValTy(), kernel.App(kernel.Const(opsem.ValBool), v("a")), kernel.App(kernel.Const(opsem.ValBool), v("b"))), func(heq kernel.Term) kernel.Term {
				proj := h.lam("x", cgValTy(), func(x kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.ValType+".rec", LevelOne),
						h.lam("_", cgValTy(), func(kernel.Term) kernel.Term { return cgBoolTy() }),
						v("a"), // unit
						h.lam("b", cgBoolTy(), func(b kernel.Term) kernel.Term { return b }), // bool
						h.lam("_", cgBVTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgBoolTy(), func(kernel.Term) kernel.Term { return v("a") }) }), // int
						h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term { return v("a") }), // string
						h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term { return v("a") }), // ptr
						v("a"), // nil
						h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term { return v("a") }), // chan
						h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term { return v("a") }), // mutex
						h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term { return v("a") }), // closure
						x)
				})
				return h.congrArg(cgValTy(), cgBoolTy(), proj, kernel.App(kernel.Const(opsem.ValBool), v("a")), kernel.App(kernel.Const(opsem.ValBool), v("b")), heq)
			})
		}))

	// SysConfig discriminators & injectivity
	sysTag := e.def(e.prefix+"sysTag", h.arr(cgSysCfgTy(), cgNatTy()),
		h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term {
			return Apps(kernel.Const(opsem.SysConfigRec, LevelOne),
				h.lam("_", cgSysCfgTy(), func(kernel.Term) kernel.Term { return cgNatTy() }),
				h.lam("_", cgSysStTy(), func(kernel.Term) kernel.Term { return EncodeNat(0) }),
				EncodeNat(1),
				h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return EncodeNat(2) }),
				h.lam("_", cgValTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return EncodeNat(3) }) }),
				c)
		}))

	natNe := func(name string, a, b int) {
		e.def(e.prefix+name, h.arr(h.eq(cgNatTy(), EncodeNat(a), EncodeNat(b)), MkFalse()),
			h.lam("heq", h.eq(cgNatTy(), EncodeNat(a), EncodeNat(b)), func(heq kernel.Term) kernel.Term {
				p := h.lam("x", cgNatTy(), func(x kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.NatBeq), EncodeNat(a), x)
				})
				return kernel.App(e.c("true_ne_false"), h.congrArg(cgNatTy(), cgBoolTy(), p, EncodeNat(a), EncodeNat(b), heq))
			}))
	}
	natNe("n0_ne_n1", 0, 1)
	natNe("n0_ne_n2", 0, 2)
	natNe("n0_ne_n3", 0, 3)
	natNe("n2_ne_n1", 2, 1)
	natNe("n2_ne_n3", 2, 3)

	mkSysNe := func(name string, lhsBnds []hBnd, lhsFn func(func(string) kernel.Term) kernel.Term, rhsBnds []hBnd, rhsFn func(func(string) kernel.Term) kernel.Term, neLemma string) {
		allBnds := append(append([]hBnd(nil), lhsBnds...), rhsBnds...)
		e.def(e.prefix+name,
			h.pis(allBnds, func(v func(string) kernel.Term) kernel.Term {
				return h.arr(h.eq(cgSysCfgTy(), lhsFn(v), rhsFn(v)), MkFalse())
			}),
			h.lams(allBnds, func(v func(string) kernel.Term) kernel.Term {
				lhs, rhs := lhsFn(v), rhsFn(v)
				return h.lam("heq", h.eq(cgSysCfgTy(), lhs, rhs), func(heq kernel.Term) kernel.Term {
					return kernel.App(e.c(neLemma), h.congrArg(cgSysCfgTy(), cgNatTy(), sysTag, lhs, rhs, heq))
				})
			}))
	}
	mkSysNe("sys_run_ne_ub",
		[]hBnd{{"s", cgSysStTy()}}, func(v func(string) kernel.Term) kernel.Term { return kernel.App(kernel.Const(opsem.SysConfigRunning), v("s")) },
		nil, func(func(string) kernel.Term) kernel.Term { return kernel.Const(opsem.SysConfigUB) }, "n0_ne_n1")
	mkSysNe("sys_run_ne_term",
		[]hBnd{{"s", cgSysStTy()}}, func(v func(string) kernel.Term) kernel.Term { return kernel.App(kernel.Const(opsem.SysConfigRunning), v("s")) },
		[]hBnd{{"g", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term { return kernel.App(kernel.Const(opsem.SysConfigTerminated), v("g")) }, "n0_ne_n2")
	mkSysNe("sys_run_ne_pan",
		[]hBnd{{"s", cgSysStTy()}}, func(v func(string) kernel.Term) kernel.Term { return kernel.App(kernel.Const(opsem.SysConfigRunning), v("s")) },
		[]hBnd{{"pv", cgValTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.SysConfigPanicked), v("pv"), v("g")) }, "n0_ne_n3")
	mkSysNe("sys_term_ne_ub",
		[]hBnd{{"g", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term { return kernel.App(kernel.Const(opsem.SysConfigTerminated), v("g")) },
		nil, func(func(string) kernel.Term) kernel.Term { return kernel.Const(opsem.SysConfigUB) }, "n2_ne_n1")
	mkSysNe("sys_term_ne_pan",
		[]hBnd{{"g1", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term { return kernel.App(kernel.Const(opsem.SysConfigTerminated), v("g1")) },
		[]hBnd{{"pv", cgValTy()}, {"g2", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.SysConfigPanicked), v("pv"), v("g2")) }, "n2_ne_n3")

	e.def(e.prefix+"sys_term_inj",
		h.pis([]hBnd{{"g1", cgGTy()}, {"g2", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(h.eq(cgSysCfgTy(), kernel.App(kernel.Const(opsem.SysConfigTerminated), v("g1")), kernel.App(kernel.Const(opsem.SysConfigTerminated), v("g2"))),
				h.eq(cgGTy(), v("g1"), v("g2")))
		}),
		h.lams([]hBnd{{"g1", cgGTy()}, {"g2", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("heq", h.eq(cgSysCfgTy(), kernel.App(kernel.Const(opsem.SysConfigTerminated), v("g1")), kernel.App(kernel.Const(opsem.SysConfigTerminated), v("g2"))), func(heq kernel.Term) kernel.Term {
				proj := h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.SysConfigRec, LevelOne),
						h.lam("_", cgSysCfgTy(), func(kernel.Term) kernel.Term { return cgGTy() }),
						h.lam("_", cgSysStTy(), func(kernel.Term) kernel.Term { return v("g1") }),
						v("g1"),
						h.lam("g", cgGTy(), func(g kernel.Term) kernel.Term { return g }),
						h.lam("_", cgValTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return v("g1") }) }),
						c)
				})
				return h.congrArg(cgSysCfgTy(), cgGTy(), proj, kernel.App(kernel.Const(opsem.SysConfigTerminated), v("g1")), kernel.App(kernel.Const(opsem.SysConfigTerminated), v("g2")), heq)
			})
		}))

	// 3. AllTid0, NoGlobalExpr, NoGlobalExprList, NoGoStmt
	accTid := e.def(e.prefix+"accTid", h.arr(cgAccTy(), cgNatTy()),
		h.lam("a", cgAccTy(), func(a kernel.Term) kernel.Term {
			return Apps(kernel.Const(opsem.AccessRec, LevelOne),
				h.lam("_", cgAccTy(), func(kernel.Term) kernel.Term { return cgNatTy() }),
				h.lam("tid", cgNatTy(), func(tid kernel.Term) kernel.Term {
					return h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term {
						return h.lam("_", kernel.Const(opsem.AccessKindType), func(kernel.Term) kernel.Term {
							return h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term { return tid })
						})
					})
				}), a)
		}))

	allTid0 := e.def(e.prefix+"AllTid0", h.arr(cgListTy(cgAccTy()), PropSort),
		h.lam("ps", cgListTy(cgAccTy()), func(ps kernel.Term) kernel.Term {
			return Apps(kernel.Const(opsem.ListRec, LevelOne), cgAccTy(),
				h.lam("_", cgListTy(cgAccTy()), func(kernel.Term) kernel.Term { return PropSort }),
				MkTrue(),
				h.lam("a", cgAccTy(), func(a kernel.Term) kernel.Term {
					return h.lam("_", cgListTy(cgAccTy()), func(kernel.Term) kernel.Term {
						return h.lam("ih", PropSort, func(ih kernel.Term) kernel.Term {
							return MkAnd(h.eq(cgNatTy(), kernel.App(accTid, a), EncodeNat(0)), ih)
						})
					})
				}), ps)
		}))

	// noRace_tid0 : ∀ ps vc addr kind tm b, AllTid0 ps -> HasRaceEq ps vc (Access.mk 0 addr kind tm) b -> b = false
	e.def(e.prefix+"noRace_tid0",
		h.pis([]hBnd{{"ps", cgListTy(cgAccTy())}, {"vc", cgVCTy()}, {"addr", cgNatTy()}, {"kind", kernel.Const(opsem.AccessKindType)}, {"tm", cgNatTy()}, {"b", cgBoolTy()}},
			func(v func(string) kernel.Term) kernel.Term {
				return h.arrs(
					kernel.App(allTid0, v("ps")),
					cgRaceW(v("ps"), v("vc"), cgAcc(EncodeNat(0), v("addr"), v("kind"), v("tm")), v("b")),
					h.eq(cgBoolTy(), v("b"), cgBool(false)),
				)
			}),
		h.lams([]hBnd{{"ps", cgListTy(cgAccTy())}, {"vc", cgVCTy()}, {"addr", cgNatTy()}, {"kind", kernel.Const(opsem.AccessKindType)}, {"tm", cgNatTy()}, {"b", cgBoolTy()}},
			func(v func(string) kernel.Term) kernel.Term {
				return h.lam("hall", kernel.App(allTid0, v("ps")), func(hall kernel.Term) kernel.Term {
					return h.lam("hr", cgRaceW(v("ps"), v("vc"), cgAcc(EncodeNat(0), v("addr"), v("kind"), v("tm")), v("b")), func(hr kernel.Term) kernel.Term {
						mot := h.lams([]hBnd{{"ps'", cgListTy(cgAccTy())}, {"vc'", cgVCTy()}, {"acc'", cgAccTy()}, {"b'", cgBoolTy()}}, func(w func(string) kernel.Term) kernel.Term {
							return h.lam("_", cgRaceW(w("ps'"), w("vc'"), w("acc'"), w("b'")), func(kernel.Term) kernel.Term {
								return h.arrs(
									kernel.App(allTid0, w("ps'")),
									h.eq(cgNatTy(), kernel.App(accTid, w("acc'")), EncodeNat(0)),
									h.eq(cgBoolTy(), w("b'"), cgBool(false)),
								)
							})
						})
						mNil := h.lams([]hBnd{{"vc'", cgVCTy()}, {"acc'", cgAccTy()}}, func(w func(string) kernel.Term) kernel.Term {
							return h.lam("_", MkTrue(), func(kernel.Term) kernel.Term {
								return h.lam("_", h.eq(cgNatTy(), kernel.App(accTid, w("acc'")), EncodeNat(0)), func(kernel.Term) kernel.Term {
									return h.refl(cgBoolTy(), cgBool(false))
								})
							})
						})
						mCons := h.lams([]hBnd{{"p", cgAccTy()}, {"rest", cgListTy(cgAccTy())}, {"vc'", cgVCTy()}, {"acc'", cgAccTy()}, {"c1", cgBoolTy()}, {"c2", cgBoolTy()}},
							func(w func(string) kernel.Term) kernel.Term {
								return h.lamPrems([]kernel.Term{
									Apps(kernel.Const(opsem.ConflictEq), w("vc'"), w("p"), w("acc'"), w("c1")),
									cgRaceW(w("rest"), w("vc'"), w("acc'"), w("c2")),
									h.arrs(kernel.App(allTid0, w("rest")), h.eq(cgNatTy(), kernel.App(accTid, w("acc'")), EncodeNat(0)), h.eq(cgBoolTy(), w("c2"), cgBool(false))),
								}, func(hs []kernel.Term) kernel.Term {
									return h.lam("ha", MkAnd(h.eq(cgNatTy(), kernel.App(accTid, w("p")), EncodeNat(0)), kernel.App(allTid0, w("rest"))), func(ha kernel.Term) kernel.Term {
										return h.lam("ht", h.eq(cgNatTy(), kernel.App(accTid, w("acc'")), EncodeNat(0)), func(ht kernel.Term) kernel.Term {
											hPt := h.andL(h.eq(cgNatTy(), kernel.App(accTid, w("p")), EncodeNat(0)), kernel.App(allTid0, w("rest")), ha)
											hRest := h.andR(h.eq(cgNatTy(), kernel.App(accTid, w("p")), EncodeNat(0)), kernel.App(allTid0, w("rest")), ha)
											hc2 := Apps(hs[2], hRest, ht) // c2 = false
											boolAndFalseR := func(x kernel.Term) kernel.Term {
												return Apps(kernel.Const(opsem.BoolRec, LevelZero),
													h.lam("bx", cgBoolTy(), func(bx kernel.Term) kernel.Term {
														return h.eq(cgBoolTy(), Apps(kernel.Const(opsem.BoolAnd), bx, cgBool(false)), cgBool(false))
													}),
													h.refl(cgBoolTy(), cgBool(false)),
													h.refl(cgBoolTy(), cgBool(false)),
													x)
											}
											// Extract c1 = false directly via ConflictEq.rec!
											hc1 := Apps(kernel.Const(opsem.ConflictEq+".rec"),
												h.lams([]hBnd{{"v0", cgVCTy()}, {"p0", cgAccTy()}, {"a0", cgAccTy()}, {"r0", cgBoolTy()}}, func(cw func(string) kernel.Term) kernel.Term {
													return h.lam("_", Apps(kernel.Const(opsem.ConflictEq), cw("v0"), cw("p0"), cw("a0"), cw("r0")), func(kernel.Term) kernel.Term {
														return h.arrs(
															h.eq(cgNatTy(), kernel.App(accTid, cw("p0")), EncodeNat(0)),
															h.eq(cgNatTy(), kernel.App(accTid, cw("a0")), EncodeNat(0)),
															h.eq(cgBoolTy(), cw("r0"), cgBool(false)),
														)
													})
												}),
												h.lams([]hBnd{
													{"vc", cgVCTy()}, {"t1", cgNatTy()}, {"a1", cgNatTy()}, {"k1", kernel.Const(opsem.AccessKindType)}, {"tm1", cgNatTy()},
													{"t2", cgNatTy()}, {"a2", cgNatTy()}, {"k2", kernel.Const(opsem.AccessKindType)}, {"tm2", cgNatTy()},
													{"sameA", cgBoolTy()}, {"sameT", cgBoolTy()}, {"seen", cgNatTy()}, {"lt", cgBoolTy()},
												}, func(cw func(string) kernel.Term) kernel.Term {
													return h.lamPrems([]kernel.Term{
														Apps(kernel.Const("CoreGo.NatBeqEq"), cw("a1"), cw("a2"), cw("sameA")),
														Apps(kernel.Const("CoreGo.NatBeqEq"), cw("t1"), cw("t2"), cw("sameT")),
														Apps(kernel.Const(opsem.VCGetEq), cw("vc"), cw("t1"), cw("seen")),
														Apps(kernel.Const("CoreGo.NatLtbEq"), cw("seen"), cw("tm1"), cw("lt")),
													}, func(chs []kernel.Term) kernel.Term {
														return h.lam("ht1", h.eq(cgNatTy(), cw("t1"), EncodeNat(0)), func(ht1 kernel.Term) kernel.Term {
															return h.lam("ht2", h.eq(cgNatTy(), cw("t2"), EncodeNat(0)), func(ht2 kernel.Term) kernel.Term {
																// sameT = Nat.beq t1 t2 = Nat.beq 0 0 = true
																hSameT1 := Apps(kernel.Const("CoreGo.NatBeqEq.rec", LevelZero),
																	h.lams([]hBnd{{"x", cgNatTy()}, {"y", cgNatTy()}, {"b", cgBoolTy()}}, func(bw func(string) kernel.Term) kernel.Term {
																		return h.lam("_", Apps(kernel.Const("CoreGo.NatBeqEq"), bw("x"), bw("y"), bw("b")), func(kernel.Term) kernel.Term {
																			return h.eq(cgBoolTy(), bw("b"), Apps(kernel.Const(opsem.NatBeq), bw("x"), bw("y")))
																		})
																	}),
																	h.lams([]hBnd{{"x", cgNatTy()}, {"y", cgNatTy()}}, func(bw func(string) kernel.Term) kernel.Term {
																		return h.refl(cgBoolTy(), Apps(kernel.Const(opsem.NatBeq), bw("x"), bw("y")))
																	}),
																	cw("t1"), cw("t2"), cw("sameT"), chs[1])
																hBeq1 := h.congrArg(cgNatTy(), cgBoolTy(),
																	h.lam("x", cgNatTy(), func(x kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.NatBeq), x, cw("t2")) }),
																	cw("t1"), EncodeNat(0), ht1)
																hBeq2 := h.congrArg(cgNatTy(), cgBoolTy(),
																	h.lam("x", cgNatTy(), func(x kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.NatBeq), EncodeNat(0), x) }),
																	cw("t2"), EncodeNat(0), ht2)
																hSameTTrue := h.eqTrans(cgBoolTy(), cw("sameT"), Apps(kernel.Const(opsem.NatBeq), EncodeNat(0), cw("t2")), cgBool(true),
																	h.eqTrans(cgBoolTy(), cw("sameT"), Apps(kernel.Const(opsem.NatBeq), cw("t1"), cw("t2")), Apps(kernel.Const(opsem.NatBeq), EncodeNat(0), cw("t2")), hSameT1, hBeq1),
																	hBeq2)
																tail := Apps(kernel.Const(opsem.BoolAnd),
																	kernel.App(kernel.Const(opsem.BoolNot), Apps(kernel.Const(opsem.BoolAnd), kernel.App(kernel.Const("CoreGo.AccessKind.isAtomic"), cw("k1")), kernel.App(kernel.Const("CoreGo.AccessKind.isAtomic"), cw("k2")))),
																	Apps(kernel.Const(opsem.BoolAnd), Apps(kernel.Const(opsem.BoolOr), kernel.App(kernel.Const("CoreGo.AccessKind.isWrite"), cw("k1")), kernel.App(kernel.Const("CoreGo.AccessKind.isWrite"), cw("k2"))), cw("lt")))
																f := h.lam("st", cgBoolTy(), func(st kernel.Term) kernel.Term {
																	return Apps(kernel.Const(opsem.BoolAnd), cw("sameA"), Apps(kernel.Const(opsem.BoolAnd), kernel.App(kernel.Const(opsem.BoolNot), st), tail))
																})
																s1 := h.congrArg(cgBoolTy(), cgBoolTy(), f, cw("sameT"), cgBool(true), hSameTTrue)
																return h.eqTrans(cgBoolTy(), kernel.App(f, cw("sameT")), Apps(kernel.Const(opsem.BoolAnd), cw("sameA"), cgBool(false)), cgBool(false),
																	s1, boolAndFalseR(cw("sameA")))
															})
														})
													})
												}),
												w("vc'"), w("p"), w("acc'"), w("c1"), hs[0], hPt, ht)
											o1 := h.congrArg(cgBoolTy(), cgBoolTy(),
												h.lam("x", cgBoolTy(), func(x kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.BoolOr), x, w("c2")) }),
												w("c1"), cgBool(false), hc1)
											return h.eqTrans(cgBoolTy(), Apps(kernel.Const(opsem.BoolOr), w("c1"), w("c2")), w("c2"), cgBool(false), o1, hc2)
										})
									})
								})
							})
						return Apps(kernel.Const(opsem.HasRaceEq+".rec"), mot, mNil, mCons,
							v("ps"), v("vc"), cgAcc(EncodeNat(0), v("addr"), v("kind"), v("tm")), v("b"), hr,
							hall, h.refl(cgNatTy(), EncodeNat(0)))
					})
				})
			}))

	// NoGlobalExpr : Expr -> Prop
	noGlobalExpr := e.def(e.prefix+"NoGlobalExpr", h.arr(cgExprTy(), PropSort),
		h.lam("ex", cgExprTy(), func(ex kernel.Term) kernel.Term {
			return Apps(kernel.Const(opsem.ExprRec, LevelOne),
				h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term { return PropSort }),
				MkTrue(), // 0 invalid
				h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgTyTy(), func(kernel.Term) kernel.Term { return MkTrue() }) }),
				h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgTyTy(), func(kernel.Term) kernel.Term { return MkFalse() }) }), // 2 global
				h.lam("_", cgLitTy(), func(kernel.Term) kernel.Term { return MkTrue() }),
				h.lam("_", cgTyTy(), func(kernel.Term) kernel.Term { return MkTrue() }),
				h.lam("_", cgBopTy(), func(kernel.Term) kernel.Term {
					return h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term {
						return h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term {
							return h.lam("ih1", PropSort, func(ih1 kernel.Term) kernel.Term {
								return h.lam("ih2", PropSort, func(ih2 kernel.Term) kernel.Term { return MkAnd(ih1, ih2) })
							})
						})
					})
				}),
				h.lam("_", cgUopTy(), func(kernel.Term) kernel.Term {
					return h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term {
						return h.lam("ih", PropSort, func(ih kernel.Term) kernel.Term { return ih })
					})
				}),
				h.lam("_", cgCkTy(), func(kernel.Term) kernel.Term {
					return h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term {
						return h.lam("_", cgAoTy(), func(kernel.Term) kernel.Term {
							return h.lam("_", cgListTy(cgExprTy()), func(kernel.Term) kernel.Term { return MkTrue() })
						})
					})
				}),
				h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term {
					return h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term {
						return h.lam("ih", PropSort, func(ih kernel.Term) kernel.Term { return ih })
					})
				}),
				h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term {
					return h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term {
						return h.lam("ih1", PropSort, func(ih1 kernel.Term) kernel.Term {
							return h.lam("ih2", PropSort, func(ih2 kernel.Term) kernel.Term { return MkAnd(ih1, ih2) })
						})
					})
				}),
				h.lam("_", cgTyTy(), func(kernel.Term) kernel.Term {
					return h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term {
						return h.lam("ih", PropSort, func(ih kernel.Term) kernel.Term { return ih })
					})
				}),
				h.lam("_", cgTyTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term { return MkTrue() }) }),
				h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term { return MkTrue() }),
				h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term { return h.lam("ih", PropSort, func(ih kernel.Term) kernel.Term { return ih }) }),
				MkTrue(),
				h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term { return h.lam("ih", PropSort, func(ih kernel.Term) kernel.Term { return ih }) }),
				h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term { return h.lam("ih", PropSort, func(ih kernel.Term) kernel.Term { return ih }) }),
				h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term { return MkTrue() }),
				ex)
		}))

	noGlobalExprList := e.def(e.prefix+"NoGlobalExprList", h.arr(cgListTy(cgExprTy()), PropSort),
		h.lam("es", cgListTy(cgExprTy()), func(es kernel.Term) kernel.Term {
			return Apps(kernel.Const(opsem.ListRec, LevelOne), cgExprTy(),
				h.lam("_", cgListTy(cgExprTy()), func(kernel.Term) kernel.Term { return PropSort }),
				MkTrue(),
				h.lam("x", cgExprTy(), func(x kernel.Term) kernel.Term {
					return h.lam("_", cgListTy(cgExprTy()), func(kernel.Term) kernel.Term {
						return h.lam("ih", PropSort, func(ih kernel.Term) kernel.Term {
							return MkAnd(kernel.App(noGlobalExpr, x), ih)
						})
					})
				}), es)
		}))

	// noExprRace_det : ∀ ps vc tid ex ps', NoExprGlobalRace ps vc tid ex ps' -> NoGlobalExpr ex -> ps' = ps
	e.def(e.prefix+"noExprRace_det",
		h.pis([]hBnd{{"ps", cgListTy(cgAccTy())}, {"vc", cgVCTy()}, {"tid", cgNatTy()}, {"ex", cgExprTy()}, {"ps'", cgListTy(cgAccTy())}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arrs(
				Apps(kernel.Const(opsem.NoExprGlobalRace), v("ps"), v("vc"), v("tid"), v("ex"), v("ps'")),
				kernel.App(noGlobalExpr, v("ex")),
				h.eq(cgListTy(cgAccTy()), v("ps'"), v("ps")),
			)
		}),
		h.lams([]hBnd{{"ps", cgListTy(cgAccTy())}, {"vc", cgVCTy()}, {"tid", cgNatTy()}, {"ex", cgExprTy()}, {"ps'", cgListTy(cgAccTy())}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("hn", Apps(kernel.Const(opsem.NoExprGlobalRace), v("ps"), v("vc"), v("tid"), v("ex"), v("ps'")), func(hn kernel.Term) kernel.Term {
				mot := h.lams([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"ex0", cgExprTy()}, {"ps1", cgListTy(cgAccTy())}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("_", Apps(kernel.Const(opsem.NoExprGlobalRace), w("ps0"), w("vc0"), w("tid0"), w("ex0"), w("ps1")), func(kernel.Term) kernel.Term {
						return h.arr(kernel.App(noGlobalExpr, w("ex0")), h.eq(cgListTy(cgAccTy()), w("ps1"), w("ps0")))
					})
				})
				reflLeaf := func(bnds []hBnd) kernel.Term {
					return h.lams(bnds, func(w func(string) kernel.Term) kernel.Term {
						return h.lam("_", MkTrue(), func(kernel.Term) kernel.Term { return h.refl(cgListTy(cgAccTy()), w("ps0")) })
					})
				}
				mIdent := reflLeaf([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"id", cgNatTy()}, {"ty", cgTyTy()}})
				mGlob := h.lams([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"addr", cgNatTy()}, {"ty", cgTyTy()}, {"tm", cgNatTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lamPrems([]kernel.Term{
						Apps(kernel.Const(opsem.VCGetEq), w("vc0"), w("tid0"), w("tm")),
						cgRaceW(w("ps0"), w("vc0"), cgAcc(w("tid0"), w("addr"), kernel.Const(opsem.AccRead), w("tm")), cgBool(false)),
					}, func([]kernel.Term) kernel.Term {
						return h.lam("hf", MkFalse(), func(hf kernel.Term) kernel.Term {
							return h.falseRec(h.eq(cgListTy(cgAccTy()), cgCons(cgAccTy(), cgAcc(w("tid0"), w("addr"), kernel.Const(opsem.AccRead), w("tm")), w("ps0")), w("ps0")), hf)
						})
					})
				})
				mLit := reflLeaf([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"lit", cgLitTy()}})
				mNil := reflLeaf([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"ty", cgTyTy()}})
				mClos := reflLeaf([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"fid", cgNatTy()}})
				mConv := h.lams([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"ps1", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"ty", cgTyTy()}, {"x", cgExprTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lamPrems([]kernel.Term{
						Apps(kernel.Const(opsem.NoExprGlobalRace), w("ps0"), w("vc0"), w("tid0"), w("x"), w("ps1")),
						h.arr(kernel.App(noGlobalExpr, w("x")), h.eq(cgListTy(cgAccTy()), w("ps1"), w("ps0"))),
					}, func(hs []kernel.Term) kernel.Term { return hs[1] })
				})
				mBin := h.lams([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"ps1", cgListTy(cgAccTy())}, {"ps2", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"op", cgBopTy()}, {"l", cgExprTy()}, {"r", cgExprTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lamPrems([]kernel.Term{
						Apps(kernel.Const(opsem.NoExprGlobalRace), w("ps0"), w("vc0"), w("tid0"), w("l"), w("ps1")),
						Apps(kernel.Const(opsem.NoExprGlobalRace), w("ps1"), w("vc0"), w("tid0"), w("r"), w("ps2")),
						h.arr(kernel.App(noGlobalExpr, w("l")), h.eq(cgListTy(cgAccTy()), w("ps1"), w("ps0"))),
						h.arr(kernel.App(noGlobalExpr, w("r")), h.eq(cgListTy(cgAccTy()), w("ps2"), w("ps1"))),
					}, func(hs []kernel.Term) kernel.Term {
						return h.lam("hng", MkAnd(kernel.App(noGlobalExpr, w("l")), kernel.App(noGlobalExpr, w("r"))), func(hng kernel.Term) kernel.Term {
							e1 := kernel.App(hs[2], h.andL(kernel.App(noGlobalExpr, w("l")), kernel.App(noGlobalExpr, w("r")), hng))
							e2 := kernel.App(hs[3], h.andR(kernel.App(noGlobalExpr, w("l")), kernel.App(noGlobalExpr, w("r")), hng))
							return h.eqTrans(cgListTy(cgAccTy()), w("ps2"), w("ps1"), w("ps0"), e2, e1)
						})
					})
				})
				mUn := h.lams([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"ps1", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"op", cgUopTy()}, {"x", cgExprTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lamPrems([]kernel.Term{
						Apps(kernel.Const(opsem.NoExprGlobalRace), w("ps0"), w("vc0"), w("tid0"), w("x"), w("ps1")),
						h.arr(kernel.App(noGlobalExpr, w("x")), h.eq(cgListTy(cgAccTy()), w("ps1"), w("ps0"))),
					}, func(hs []kernel.Term) kernel.Term { return hs[1] })
				})
				return Apps(kernel.Const(opsem.NoExprGlobalRace+".rec"), mot, mIdent, mGlob, mLit, mNil, mClos, mConv, mBin, mUn,
					v("ps"), v("vc"), v("tid"), v("ex"), v("ps'"), hn)
			})
		}))

	// hasExprRace_false : ∀ ps vc tid ex, HasExprGlobalRace ps vc tid ex -> NoGlobalExpr ex -> False
	e.def(e.prefix+"hasExprRace_false",
		h.pis([]hBnd{{"ps", cgListTy(cgAccTy())}, {"vc", cgVCTy()}, {"tid", cgNatTy()}, {"ex", cgExprTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arrs(
				Apps(kernel.Const(opsem.HasExprGlobalRace), v("ps"), v("vc"), v("tid"), v("ex")),
				kernel.App(noGlobalExpr, v("ex")),
				MkFalse(),
			)
		}),
		h.lams([]hBnd{{"ps", cgListTy(cgAccTy())}, {"vc", cgVCTy()}, {"tid", cgNatTy()}, {"ex", cgExprTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("hr", Apps(kernel.Const(opsem.HasExprGlobalRace), v("ps"), v("vc"), v("tid"), v("ex")), func(hr kernel.Term) kernel.Term {
				mot := h.lams([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"ex0", cgExprTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("_", Apps(kernel.Const(opsem.HasExprGlobalRace), w("ps0"), w("vc0"), w("tid0"), w("ex0")), func(kernel.Term) kernel.Term {
						return h.arr(kernel.App(noGlobalExpr, w("ex0")), MkFalse())
					})
				})
				mGlob := h.lams([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"addr", cgNatTy()}, {"ty", cgTyTy()}, {"tm", cgNatTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lamPrems([]kernel.Term{
						Apps(kernel.Const(opsem.VCGetEq), w("vc0"), w("tid0"), w("tm")),
						cgRaceW(w("ps0"), w("vc0"), cgAcc(w("tid0"), w("addr"), kernel.Const(opsem.AccRead), w("tm")), cgBool(true)),
					}, func([]kernel.Term) kernel.Term {
						return h.lam("hf", MkFalse(), func(hf kernel.Term) kernel.Term { return hf })
					})
				})
				mConv := h.lams([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"ty", cgTyTy()}, {"x", cgExprTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lamPrems([]kernel.Term{
						Apps(kernel.Const(opsem.HasExprGlobalRace), w("ps0"), w("vc0"), w("tid0"), w("x")),
						h.arr(kernel.App(noGlobalExpr, w("x")), MkFalse()),
					}, func(hs []kernel.Term) kernel.Term { return hs[1] })
				})
				mBinL := h.lams([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"op", cgBopTy()}, {"l", cgExprTy()}, {"r", cgExprTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lamPrems([]kernel.Term{
						Apps(kernel.Const(opsem.HasExprGlobalRace), w("ps0"), w("vc0"), w("tid0"), w("l")),
						h.arr(kernel.App(noGlobalExpr, w("l")), MkFalse()),
					}, func(hs []kernel.Term) kernel.Term {
						return h.lam("hng", MkAnd(kernel.App(noGlobalExpr, w("l")), kernel.App(noGlobalExpr, w("r"))), func(hng kernel.Term) kernel.Term {
							return kernel.App(hs[1], h.andL(kernel.App(noGlobalExpr, w("l")), kernel.App(noGlobalExpr, w("r")), hng))
						})
					})
				})
				mBinR := h.lams([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"op", cgBopTy()}, {"l", cgExprTy()}, {"r", cgExprTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lamPrems([]kernel.Term{
						Apps(kernel.Const(opsem.HasExprGlobalRace), w("ps0"), w("vc0"), w("tid0"), w("r")),
						h.arr(kernel.App(noGlobalExpr, w("r")), MkFalse()),
					}, func(hs []kernel.Term) kernel.Term {
						return h.lam("hng", MkAnd(kernel.App(noGlobalExpr, w("l")), kernel.App(noGlobalExpr, w("r"))), func(hng kernel.Term) kernel.Term {
							return kernel.App(hs[1], h.andR(kernel.App(noGlobalExpr, w("l")), kernel.App(noGlobalExpr, w("r")), hng))
						})
					})
				})
				mUn := h.lams([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"op", cgUopTy()}, {"x", cgExprTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lamPrems([]kernel.Term{
						Apps(kernel.Const(opsem.HasExprGlobalRace), w("ps0"), w("vc0"), w("tid0"), w("x")),
						h.arr(kernel.App(noGlobalExpr, w("x")), MkFalse()),
					}, func(hs []kernel.Term) kernel.Term { return hs[1] })
				})
				return Apps(kernel.Const(opsem.HasExprGlobalRace+".rec"), mot, mGlob, mConv, mBinL, mBinR, mUn,
					v("ps"), v("vc"), v("tid"), v("ex"), hr)
			})
		}))

	// noExprListRace_det & hasExprListRace_false
	e.def(e.prefix+"noExprListRace_det",
		h.pis([]hBnd{{"ps", cgListTy(cgAccTy())}, {"vc", cgVCTy()}, {"tid", cgNatTy()}, {"es", cgListTy(cgExprTy())}, {"ps'", cgListTy(cgAccTy())}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arrs(
				Apps(kernel.Const(opsem.NoExprListGlobalRace), v("ps"), v("vc"), v("tid"), v("es"), v("ps'")),
				kernel.App(noGlobalExprList, v("es")),
				h.eq(cgListTy(cgAccTy()), v("ps'"), v("ps")),
			)
		}),
		h.lams([]hBnd{{"ps", cgListTy(cgAccTy())}, {"vc", cgVCTy()}, {"tid", cgNatTy()}, {"es", cgListTy(cgExprTy())}, {"ps'", cgListTy(cgAccTy())}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("hn", Apps(kernel.Const(opsem.NoExprListGlobalRace), v("ps"), v("vc"), v("tid"), v("es"), v("ps'")), func(hn kernel.Term) kernel.Term {
				mot := h.lams([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"es0", cgListTy(cgExprTy())}, {"ps1", cgListTy(cgAccTy())}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("_", Apps(kernel.Const(opsem.NoExprListGlobalRace), w("ps0"), w("vc0"), w("tid0"), w("es0"), w("ps1")), func(kernel.Term) kernel.Term {
						return h.arr(kernel.App(noGlobalExprList, w("es0")), h.eq(cgListTy(cgAccTy()), w("ps1"), w("ps0")))
					})
				})
				mNil := h.lams([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("_", MkTrue(), func(kernel.Term) kernel.Term { return h.refl(cgListTy(cgAccTy()), w("ps0")) })
				})
				mCons := h.lams([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"ps1", cgListTy(cgAccTy())}, {"ps2", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"x", cgExprTy()}, {"xs", cgListTy(cgExprTy())}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lamPrems([]kernel.Term{
						Apps(kernel.Const(opsem.NoExprGlobalRace), w("ps0"), w("vc0"), w("tid0"), w("x"), w("ps1")),
						Apps(kernel.Const(opsem.NoExprListGlobalRace), w("ps1"), w("vc0"), w("tid0"), w("xs"), w("ps2")),
						h.arr(kernel.App(noGlobalExprList, w("xs")), h.eq(cgListTy(cgAccTy()), w("ps2"), w("ps1"))),
					}, func(hs []kernel.Term) kernel.Term {
						return h.lam("hng", MkAnd(kernel.App(noGlobalExpr, w("x")), kernel.App(noGlobalExprList, w("xs"))), func(hng kernel.Term) kernel.Term {
							e1 := Apps(e.c("noExprRace_det"), w("ps0"), w("vc0"), w("tid0"), w("x"), w("ps1"), hs[0], h.andL(kernel.App(noGlobalExpr, w("x")), kernel.App(noGlobalExprList, w("xs")), hng))
							e2 := kernel.App(hs[2], h.andR(kernel.App(noGlobalExpr, w("x")), kernel.App(noGlobalExprList, w("xs")), hng))
							return h.eqTrans(cgListTy(cgAccTy()), w("ps2"), w("ps1"), w("ps0"), e2, e1)
						})
					})
				})
				return Apps(kernel.Const(opsem.NoExprListGlobalRace+".rec"), mot, mNil, mCons,
					v("ps"), v("vc"), v("tid"), v("es"), v("ps'"), hn)
			})
		}))

	e.def(e.prefix+"hasExprListRace_false",
		h.pis([]hBnd{{"ps", cgListTy(cgAccTy())}, {"vc", cgVCTy()}, {"tid", cgNatTy()}, {"es", cgListTy(cgExprTy())}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arrs(
				Apps(kernel.Const(opsem.HasExprListGlobalRace), v("ps"), v("vc"), v("tid"), v("es")),
				kernel.App(noGlobalExprList, v("es")),
				MkFalse(),
			)
		}),
		h.lams([]hBnd{{"ps", cgListTy(cgAccTy())}, {"vc", cgVCTy()}, {"tid", cgNatTy()}, {"es", cgListTy(cgExprTy())}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("hr", Apps(kernel.Const(opsem.HasExprListGlobalRace), v("ps"), v("vc"), v("tid"), v("es")), func(hr kernel.Term) kernel.Term {
				mot := h.lams([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"es0", cgListTy(cgExprTy())}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("_", Apps(kernel.Const(opsem.HasExprListGlobalRace), w("ps0"), w("vc0"), w("tid0"), w("es0")), func(kernel.Term) kernel.Term {
						return h.arr(kernel.App(noGlobalExprList, w("es0")), MkFalse())
					})
				})
				mHead := h.lams([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"x", cgExprTy()}, {"xs", cgListTy(cgExprTy())}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("h1", Apps(kernel.Const(opsem.HasExprGlobalRace), w("ps0"), w("vc0"), w("tid0"), w("x")), func(h1 kernel.Term) kernel.Term {
						return h.lam("hng", MkAnd(kernel.App(noGlobalExpr, w("x")), kernel.App(noGlobalExprList, w("xs"))), func(hng kernel.Term) kernel.Term {
							return Apps(e.c("hasExprRace_false"), w("ps0"), w("vc0"), w("tid0"), w("x"), h1,
								h.andL(kernel.App(noGlobalExpr, w("x")), kernel.App(noGlobalExprList, w("xs")), hng))
						})
					})
				})
				mTail := h.lams([]hBnd{{"ps0", cgListTy(cgAccTy())}, {"vc0", cgVCTy()}, {"tid0", cgNatTy()}, {"x", cgExprTy()}, {"xs", cgListTy(cgExprTy())}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lamPrems([]kernel.Term{
						Apps(kernel.Const(opsem.HasExprListGlobalRace), w("ps0"), w("vc0"), w("tid0"), w("xs")),
						h.arr(kernel.App(noGlobalExprList, w("xs")), MkFalse()),
					}, func(hs []kernel.Term) kernel.Term {
						return h.lam("hng", MkAnd(kernel.App(noGlobalExpr, w("x")), kernel.App(noGlobalExprList, w("xs"))), func(hng kernel.Term) kernel.Term {
							return kernel.App(hs[1], h.andR(kernel.App(noGlobalExpr, w("x")), kernel.App(noGlobalExprList, w("xs")), hng))
						})
					})
				})
				return Apps(kernel.Const(opsem.HasExprListGlobalRace+".rec"), mot, mHead, mTail,
					v("ps"), v("vc"), v("tid"), v("es"), hr)
			})
		}))

	// 4. Witness soundness: BitsAddRel, EvalBinOpEq, EvalUnOpEq, EvalEq, EvalListEq, BindParamsEq, and addEqWitnesses
	bitListTy := cgListTy(cgBoolTy())
	e.def(e.prefix+"bitsAddRel_det",
		h.pis([]hBnd{{"c", cgBoolTy()}, {"a", bitListTy}, {"b", bitListTy}, {"r", bitListTy}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(Apps(kernel.Const(opsem.BitsAddRel), v("c"), v("a"), v("b"), v("r")),
				h.eq(bitListTy, v("r"), Apps(kernel.Const(opsem.BitsAddCarry), v("a"), v("c"), v("b"))))
		}),
		h.lams([]hBnd{{"c", cgBoolTy()}, {"a", bitListTy}, {"b", bitListTy}, {"r", bitListTy}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("hb", Apps(kernel.Const(opsem.BitsAddRel), v("c"), v("a"), v("b"), v("r")), func(hb kernel.Term) kernel.Term {
				mot := h.lams([]hBnd{{"c0", cgBoolTy()}, {"a0", bitListTy}, {"b0", bitListTy}, {"r0", bitListTy}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("_", Apps(kernel.Const(opsem.BitsAddRel), w("c0"), w("a0"), w("b0"), w("r0")), func(kernel.Term) kernel.Term {
						return h.eq(bitListTy, w("r0"), Apps(kernel.Const(opsem.BitsAddCarry), w("a0"), w("c0"), w("b0")))
					})
				})
				bitSum := func(x, y, c kernel.Term) kernel.Term {
					bMot := h.lam("_", cgBoolTy(), func(kernel.Term) kernel.Term { return cgBoolTy() })
					notC := Apps(kernel.Const(opsem.BoolRec, LevelOne), bMot, cgBool(true), cgBool(false), c)
					return Apps(kernel.Const(opsem.BoolRec, LevelOne), bMot,
						Apps(kernel.Const(opsem.BoolRec, LevelOne), bMot, c, notC, y),
						Apps(kernel.Const(opsem.BoolRec, LevelOne), bMot, notC, c, y),
						x)
				}
				bitCarry := func(x, y, c kernel.Term) kernel.Term {
					bMot := h.lam("_", cgBoolTy(), func(kernel.Term) kernel.Term { return cgBoolTy() })
					return Apps(kernel.Const(opsem.BoolRec, LevelOne), bMot,
						Apps(kernel.Const(opsem.BoolRec, LevelOne), bMot, cgBool(false), c, y),
						Apps(kernel.Const(opsem.BoolRec, LevelOne), bMot, c, cgBool(true), y),
						x)
				}
				fullSum := func(x, y, c kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.BoolXor), Apps(kernel.Const(opsem.BoolXor), x, y), c)
				}
				fullCarry := func(x, y, c kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.BoolOr),
						Apps(kernel.Const(opsem.BoolAnd), x, y),
						Apps(kernel.Const(opsem.BoolAnd), c, Apps(kernel.Const(opsem.BoolXor), x, y)))
				}
				// 3-bool case split proving any Bool equality that holds on all 8 concrete triples.
				prove3Bool := func(x, y, c kernel.Term, eqFn func(a, b, d kernel.Term) kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.BoolRec, LevelZero),
						h.lam("a", cgBoolTy(), func(a kernel.Term) kernel.Term { return eqFn(a, y, c) }),
						Apps(kernel.Const(opsem.BoolRec, LevelZero),
							h.lam("b", cgBoolTy(), func(b kernel.Term) kernel.Term { return eqFn(cgBool(false), b, c) }),
							Apps(kernel.Const(opsem.BoolRec, LevelZero),
								h.lam("d", cgBoolTy(), func(d kernel.Term) kernel.Term { return eqFn(cgBool(false), cgBool(false), d) }),
								h.refl(cgBoolTy(), cgBool(false)), h.refl(cgBoolTy(), cgBool(true)), c),
							Apps(kernel.Const(opsem.BoolRec, LevelZero),
								h.lam("d", cgBoolTy(), func(d kernel.Term) kernel.Term { return eqFn(cgBool(false), cgBool(true), d) }),
								h.refl(cgBoolTy(), cgBool(true)), h.refl(cgBoolTy(), cgBool(false)), c),
							y),
						Apps(kernel.Const(opsem.BoolRec, LevelZero),
							h.lam("b", cgBoolTy(), func(b kernel.Term) kernel.Term { return eqFn(cgBool(true), b, c) }),
							Apps(kernel.Const(opsem.BoolRec, LevelZero),
								h.lam("d", cgBoolTy(), func(d kernel.Term) kernel.Term { return eqFn(cgBool(true), cgBool(false), d) }),
								h.refl(cgBoolTy(), cgBool(true)), h.refl(cgBoolTy(), cgBool(false)), c),
							Apps(kernel.Const(opsem.BoolRec, LevelZero),
								h.lam("d", cgBoolTy(), func(d kernel.Term) kernel.Term { return eqFn(cgBool(true), cgBool(true), d) }),
								h.refl(cgBoolTy(), cgBool(false)), h.refl(cgBoolTy(), cgBool(true)), c),
							y),
						x)
				}
				prove3BoolCarry := func(x, y, c kernel.Term, eqFn func(a, b, d kernel.Term) kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.BoolRec, LevelZero),
						h.lam("a", cgBoolTy(), func(a kernel.Term) kernel.Term { return eqFn(a, y, c) }),
						Apps(kernel.Const(opsem.BoolRec, LevelZero),
							h.lam("b", cgBoolTy(), func(b kernel.Term) kernel.Term { return eqFn(cgBool(false), b, c) }),
							Apps(kernel.Const(opsem.BoolRec, LevelZero),
								h.lam("d", cgBoolTy(), func(d kernel.Term) kernel.Term { return eqFn(cgBool(false), cgBool(false), d) }),
								h.refl(cgBoolTy(), cgBool(false)), h.refl(cgBoolTy(), cgBool(false)), c),
							Apps(kernel.Const(opsem.BoolRec, LevelZero),
								h.lam("d", cgBoolTy(), func(d kernel.Term) kernel.Term { return eqFn(cgBool(false), cgBool(true), d) }),
								h.refl(cgBoolTy(), cgBool(false)), h.refl(cgBoolTy(), cgBool(true)), c),
							y),
						Apps(kernel.Const(opsem.BoolRec, LevelZero),
							h.lam("b", cgBoolTy(), func(b kernel.Term) kernel.Term { return eqFn(cgBool(true), b, c) }),
							Apps(kernel.Const(opsem.BoolRec, LevelZero),
								h.lam("d", cgBoolTy(), func(d kernel.Term) kernel.Term { return eqFn(cgBool(true), cgBool(false), d) }),
								h.refl(cgBoolTy(), cgBool(false)), h.refl(cgBoolTy(), cgBool(true)), c),
							Apps(kernel.Const(opsem.BoolRec, LevelZero),
								h.lam("d", cgBoolTy(), func(d kernel.Term) kernel.Term { return eqFn(cgBool(true), cgBool(true), d) }),
								h.refl(cgBoolTy(), cgBool(true)), h.refl(cgBoolTy(), cgBool(true)), c),
							y),
						x)
				}
				mNil := h.lams([]hBnd{{"c0", cgBoolTy()}, {"b0", bitListTy}}, func(w func(string) kernel.Term) kernel.Term {
					return h.refl(bitListTy, cgNil(cgBoolTy()))
				})
				mCons0 := h.lams([]hBnd{{"c0", cgBoolTy()}, {"x", cgBoolTy()}, {"xs", bitListTy}, {"rs", bitListTy}}, func(w func(string) kernel.Term) kernel.Term {
					nc := bitCarry(w("x"), cgBool(false), w("c0"))
					s := bitSum(w("x"), cgBool(false), w("c0"))
					fnc := fullCarry(w("x"), cgBool(false), w("c0"))
					fs := fullSum(w("x"), cgBool(false), w("c0"))
					return h.lamPrems([]kernel.Term{
						Apps(kernel.Const(opsem.BitsAddRel), nc, w("xs"), cgNil(cgBoolTy()), w("rs")),
						h.eq(bitListTy, w("rs"), Apps(kernel.Const(opsem.BitsAddCarry), w("xs"), nc, cgNil(cgBoolTy()))),
					}, func(hs []kernel.Term) kernel.Term {
						hS := prove3Bool(w("x"), cgBool(false), w("c0"), func(a, b, d kernel.Term) kernel.Term {
							return h.eq(cgBoolTy(), bitSum(a, b, d), fullSum(a, b, d))
						})
						hC := prove3BoolCarry(w("x"), cgBool(false), w("c0"), func(a, b, d kernel.Term) kernel.Term {
							return h.eq(cgBoolTy(), bitCarry(a, b, d), fullCarry(a, b, d))
						})
						hTl := h.eqTrans(bitListTy, w("rs"), Apps(kernel.Const(opsem.BitsAddCarry), w("xs"), nc, cgNil(cgBoolTy())), Apps(kernel.Const(opsem.BitsAddCarry), w("xs"), fnc, cgNil(cgBoolTy())),
							hs[1],
							h.congrArg(cgBoolTy(), bitListTy,
								h.lam("cc", cgBoolTy(), func(cc kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.BitsAddCarry), w("xs"), cc, cgNil(cgBoolTy())) }),
								nc, fnc, hC))
						p1 := h.congrArg(cgBoolTy(), bitListTy,
							h.lam("hd", cgBoolTy(), func(hd kernel.Term) kernel.Term { return cgCons(cgBoolTy(), hd, w("rs")) }),
							s, fs, hS)
						p2 := h.congrArg(bitListTy, bitListTy,
							h.lam("tl", bitListTy, func(tl kernel.Term) kernel.Term { return cgCons(cgBoolTy(), fs, tl) }),
							w("rs"), Apps(kernel.Const(opsem.BitsAddCarry), w("xs"), fnc, cgNil(cgBoolTy())), hTl)
						return h.eqTrans(bitListTy, cgCons(cgBoolTy(), s, w("rs")), cgCons(cgBoolTy(), fs, w("rs")), cgCons(cgBoolTy(), fs, Apps(kernel.Const(opsem.BitsAddCarry), w("xs"), fnc, cgNil(cgBoolTy()))), p1, p2)
					})
				})
				mCons1 := h.lams([]hBnd{{"c0", cgBoolTy()}, {"x", cgBoolTy()}, {"y", cgBoolTy()}, {"xs", bitListTy}, {"ys", bitListTy}, {"rs", bitListTy}}, func(w func(string) kernel.Term) kernel.Term {
					nc := bitCarry(w("x"), w("y"), w("c0"))
					s := bitSum(w("x"), w("y"), w("c0"))
					fnc := fullCarry(w("x"), w("y"), w("c0"))
					fs := fullSum(w("x"), w("y"), w("c0"))
					return h.lamPrems([]kernel.Term{
						Apps(kernel.Const(opsem.BitsAddRel), nc, w("xs"), w("ys"), w("rs")),
						h.eq(bitListTy, w("rs"), Apps(kernel.Const(opsem.BitsAddCarry), w("xs"), nc, w("ys"))),
					}, func(hs []kernel.Term) kernel.Term {
						hS := prove3Bool(w("x"), w("y"), w("c0"), func(a, b, d kernel.Term) kernel.Term {
							return h.eq(cgBoolTy(), bitSum(a, b, d), fullSum(a, b, d))
						})
						hC := prove3BoolCarry(w("x"), w("y"), w("c0"), func(a, b, d kernel.Term) kernel.Term {
							return h.eq(cgBoolTy(), bitCarry(a, b, d), fullCarry(a, b, d))
						})
						hTl := h.eqTrans(bitListTy, w("rs"), Apps(kernel.Const(opsem.BitsAddCarry), w("xs"), nc, w("ys")), Apps(kernel.Const(opsem.BitsAddCarry), w("xs"), fnc, w("ys")),
							hs[1],
							h.congrArg(cgBoolTy(), bitListTy,
								h.lam("cc", cgBoolTy(), func(cc kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.BitsAddCarry), w("xs"), cc, w("ys")) }),
								nc, fnc, hC))
						p1 := h.congrArg(cgBoolTy(), bitListTy,
							h.lam("hd", cgBoolTy(), func(hd kernel.Term) kernel.Term { return cgCons(cgBoolTy(), hd, w("rs")) }),
							s, fs, hS)
						p2 := h.congrArg(bitListTy, bitListTy,
							h.lam("tl", bitListTy, func(tl kernel.Term) kernel.Term { return cgCons(cgBoolTy(), fs, tl) }),
							w("rs"), Apps(kernel.Const(opsem.BitsAddCarry), w("xs"), fnc, w("ys")), hTl)
						return h.eqTrans(bitListTy, cgCons(cgBoolTy(), s, w("rs")), cgCons(cgBoolTy(), fs, w("rs")), cgCons(cgBoolTy(), fs, Apps(kernel.Const(opsem.BitsAddCarry), w("xs"), fnc, w("ys"))), p1, p2)
					})
				})
				return Apps(kernel.Const(opsem.BitsAddRel+".rec"), mot, mNil, mCons0, mCons1, v("c"), v("a"), v("b"), v("r"), hb)
			})
		}))

	// evalBinOpEq_det : ∀ op v1 v2 r, EvalBinOpEq op v1 v2 r -> r = evalBinOp op v1 v2
	optValTy := cgOptTy(cgValTy())
	e.def(e.prefix+"evalBinOpEq_det",
		h.pis([]hBnd{{"op", cgBopTy()}, {"v1", cgValTy()}, {"v2", cgValTy()}, {"r", optValTy}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(Apps(kernel.Const(opsem.EvalBinOpEq), v("op"), v("v1"), v("v2"), v("r")),
				h.eq(optValTy, v("r"), Apps(kernel.Const(opsem.EvalBinOp), v("op"), v("v1"), v("v2"))))
		}),
		h.lams([]hBnd{{"op", cgBopTy()}, {"v1", cgValTy()}, {"v2", cgValTy()}, {"r", optValTy}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("he", Apps(kernel.Const(opsem.EvalBinOpEq), v("op"), v("v1"), v("v2"), v("r")), func(he kernel.Term) kernel.Term {
				mot := h.lams([]hBnd{{"op0", cgBopTy()}, {"v10", cgValTy()}, {"v20", cgValTy()}, {"r0", optValTy}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("_", Apps(kernel.Const(opsem.EvalBinOpEq), w("op0"), w("v10"), w("v20"), w("r0")), func(kernel.Term) kernel.Term {
						return h.eq(optValTy, w("r0"), Apps(kernel.Const(opsem.EvalBinOp), w("op0"), w("v10"), w("v20")))
					})
				})
				bwTy := kernel.Const(opsem.BitWidthType)
				mAdd := h.lams([]hBnd{{"w", bwTy}, {"s1", cgBoolTy()}, {"s2", cgBoolTy()}, {"bs1", bitListTy}, {"bs2", bitListTy}, {"bs3", bitListTy}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("hb", Apps(kernel.Const(opsem.BitsAddRel), cgBool(false), w("bs1"), w("bs2"), w("bs3")), func(hb kernel.Term) kernel.Term {
						hEq := Apps(e.c("bitsAddRel_det"), cgBool(false), w("bs1"), w("bs2"), w("bs3"), hb)
						mkCase := func(bw kernel.Term) kernel.Term {
							return h.congrArg(bitListTy, optValTy,
								h.lam("bs", bitListTy, func(bs kernel.Term) kernel.Term {
									return cgSome(cgValTy(), Apps(kernel.Const(opsem.ValInt), Apps(kernel.Const(opsem.BitVecMk), bw, bs), w("s1")))
								}),
								w("bs3"), Apps(kernel.Const(opsem.BitsAddCarry), w("bs1"), cgBool(false), w("bs2")), hEq)
						}
						return Apps(kernel.Const("CoreGo.BitWidth.rec", LevelZero),
							h.lam("bw", bwTy, func(bw kernel.Term) kernel.Term {
								return h.eq(optValTy,
									cgSome(cgValTy(), Apps(kernel.Const(opsem.ValInt), Apps(kernel.Const(opsem.BitVecMk), bw, w("bs3")), w("s1"))),
									Apps(kernel.Const(opsem.EvalBinOp), kernel.Const(opsem.BinOpAdd),
										Apps(kernel.Const(opsem.ValInt), Apps(kernel.Const(opsem.BitVecMk), bw, w("bs1")), w("s1")),
										Apps(kernel.Const(opsem.ValInt), Apps(kernel.Const(opsem.BitVecMk), bw, w("bs2")), w("s2"))))
							}),
							mkCase(kernel.Const("CoreGo.BitWidth.w8")),
							mkCase(kernel.Const("CoreGo.BitWidth.w16")),
							mkCase(kernel.Const("CoreGo.BitWidth.w32")),
							mkCase(kernel.Const("CoreGo.BitWidth.w64")),
							w("w"))
					})
				})
				mEq := h.lams([]hBnd{{"a", cgValTy()}, {"b", cgValTy()}, {"r0", cgBoolTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("hq", h.eq(cgBoolTy(), Apps(kernel.Const(opsem.ValEqb), w("a"), w("b")), w("r0")), func(hq kernel.Term) kernel.Term {
						return h.congrArg(cgBoolTy(), optValTy,
							h.lam("x", cgBoolTy(), func(x kernel.Term) kernel.Term { return cgSome(cgValTy(), kernel.App(kernel.Const(opsem.ValBool), x)) }),
							w("r0"), Apps(kernel.Const(opsem.ValEqb), w("a"), w("b")),
							h.eqSymm(cgBoolTy(), Apps(kernel.Const(opsem.ValEqb), w("a"), w("b")), w("r0"), hq))
					})
				})
				mNe := h.lams([]hBnd{{"a", cgValTy()}, {"b", cgValTy()}, {"r0", cgBoolTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("hq", h.eq(cgBoolTy(), Apps(kernel.Const(opsem.ValEqb), w("a"), w("b")), w("r0")), func(hq kernel.Term) kernel.Term {
						return h.congrArg(cgBoolTy(), optValTy,
							h.lam("x", cgBoolTy(), func(x kernel.Term) kernel.Term {
								return cgSome(cgValTy(), kernel.App(kernel.Const(opsem.ValBool), kernel.App(kernel.Const(opsem.BoolNot), x)))
							}),
							w("r0"), Apps(kernel.Const(opsem.ValEqb), w("a"), w("b")),
							h.eqSymm(cgBoolTy(), Apps(kernel.Const(opsem.ValEqb), w("a"), w("b")), w("r0"), hq))
					})
				})
				mkCmpMinor := func(binOp, bvCmp string) kernel.Term {
					return h.lams([]hBnd{{"w", bwTy}, {"s1", cgBoolTy()}, {"s2", cgBoolTy()}, {"bs1", bitListTy}, {"bs2", bitListTy}, {"r0", cgBoolTy()}}, func(w func(string) kernel.Term) kernel.Term {
						bv1 := Apps(kernel.Const(opsem.BitVecMk), w("w"), w("bs1"))
						bv2 := Apps(kernel.Const(opsem.BitVecMk), w("w"), w("bs2"))
						cmp := Apps(kernel.Const(bvCmp), w("s1"), bv1, bv2)
						return h.lam("hq", h.eq(cgBoolTy(), cmp, w("r0")), func(hq kernel.Term) kernel.Term {
							mkCase := func(bw kernel.Term) kernel.Term {
								c := Apps(kernel.Const(bvCmp), w("s1"), Apps(kernel.Const(opsem.BitVecMk), bw, w("bs1")), Apps(kernel.Const(opsem.BitVecMk), bw, w("bs2")))
								return h.lam("hq0", h.eq(cgBoolTy(), c, w("r0")), func(hq0 kernel.Term) kernel.Term {
									return h.congrArg(cgBoolTy(), optValTy,
										h.lam("x", cgBoolTy(), func(x kernel.Term) kernel.Term { return cgSome(cgValTy(), kernel.App(kernel.Const(opsem.ValBool), x)) }),
										w("r0"), c, h.eqSymm(cgBoolTy(), c, w("r0"), hq0))
								})
							}
							return kernel.App(Apps(kernel.Const("CoreGo.BitWidth.rec", LevelZero),
								h.lam("bw", bwTy, func(bw kernel.Term) kernel.Term {
									c := Apps(kernel.Const(bvCmp), w("s1"), Apps(kernel.Const(opsem.BitVecMk), bw, w("bs1")), Apps(kernel.Const(opsem.BitVecMk), bw, w("bs2")))
									return h.arr(h.eq(cgBoolTy(), c, w("r0")),
										h.eq(optValTy, cgSome(cgValTy(), kernel.App(kernel.Const(opsem.ValBool), w("r0"))),
											Apps(kernel.Const(opsem.EvalBinOp), kernel.Const(binOp),
												Apps(kernel.Const(opsem.ValInt), Apps(kernel.Const(opsem.BitVecMk), bw, w("bs1")), w("s1")),
												Apps(kernel.Const(opsem.ValInt), Apps(kernel.Const(opsem.BitVecMk), bw, w("bs2")), w("s2")))))
								}),
								mkCase(kernel.Const("CoreGo.BitWidth.w8")),
								mkCase(kernel.Const("CoreGo.BitWidth.w16")),
								mkCase(kernel.Const("CoreGo.BitWidth.w32")),
								mkCase(kernel.Const("CoreGo.BitWidth.w64")),
								w("w")), hq)
						})
					})
				}
				mLt := mkCmpMinor(opsem.BinOpLt, opsem.BVLt)
				mLe := mkCmpMinor(opsem.BinOpLe, opsem.BVLe)
				mLogAnd := h.lams([]hBnd{{"b1", cgBoolTy()}, {"b2", cgBoolTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.refl(optValTy, cgSome(cgValTy(), kernel.App(kernel.Const(opsem.ValBool), Apps(kernel.Const(opsem.BoolAnd), w("b1"), w("b2")))))
				})
				mSub := h.lams([]hBnd{{"a", cgValTy()}, {"b", cgValTy()}, {"r0", optValTy}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("hq", h.eq(optValTy, Apps(kernel.Const(opsem.EvalBinOp), kernel.Const(opsem.BinOpSub), w("a"), w("b")), w("r0")), func(hq kernel.Term) kernel.Term {
						return h.eqSymm(optValTy, Apps(kernel.Const(opsem.EvalBinOp), kernel.Const(opsem.BinOpSub), w("a"), w("b")), w("r0"), hq)
					})
				})
				mMod := h.lams([]hBnd{{"a", cgValTy()}, {"b", cgValTy()}, {"r0", optValTy}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("hq", h.eq(optValTy, Apps(kernel.Const(opsem.EvalBinOp), kernel.Const(opsem.BinOpMod), w("a"), w("b")), w("r0")), func(hq kernel.Term) kernel.Term {
						return h.eqSymm(optValTy, Apps(kernel.Const(opsem.EvalBinOp), kernel.Const(opsem.BinOpMod), w("a"), w("b")), w("r0"), hq)
					})
				})
				mLogOr := h.lams([]hBnd{{"b1", cgBoolTy()}, {"b2", cgBoolTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.refl(optValTy, cgSome(cgValTy(), kernel.App(kernel.Const(opsem.ValBool), Apps(kernel.Const(opsem.BoolOr), w("b1"), w("b2")))))
				})
				return Apps(kernel.Const(opsem.EvalBinOpEq+".rec"), mot, mAdd, mEq, mNe, mLt, mLe, mLogAnd, mSub, mMod, mLogOr,
					v("op"), v("v1"), v("v2"), v("r"), he)
			})
		}))

	// evalUnOpEq_det : ∀ op v r, EvalUnOpEq op v r -> r = evalUnOp op v
	e.def(e.prefix+"evalUnOpEq_det",
		h.pis([]hBnd{{"op", cgUopTy()}, {"val", cgValTy()}, {"r", optValTy}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(Apps(kernel.Const(opsem.EvalUnOpEq), v("op"), v("val"), v("r")),
				h.eq(optValTy, v("r"), Apps(kernel.Const(opsem.EvalUnOp), v("op"), v("val"))))
		}),
		h.lams([]hBnd{{"op", cgUopTy()}, {"val", cgValTy()}, {"r", optValTy}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("he", Apps(kernel.Const(opsem.EvalUnOpEq), v("op"), v("val"), v("r")), func(he kernel.Term) kernel.Term {
				mot := h.lams([]hBnd{{"op0", cgUopTy()}, {"v0", cgValTy()}, {"r0", optValTy}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("_", Apps(kernel.Const(opsem.EvalUnOpEq), w("op0"), w("v0"), w("r0")), func(kernel.Term) kernel.Term {
						return h.eq(optValTy, w("r0"), Apps(kernel.Const(opsem.EvalUnOp), w("op0"), w("v0")))
					})
				})
				mMk := h.lams([]hBnd{{"op0", cgUopTy()}, {"v0", cgValTy()}, {"r0", optValTy}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("hq", h.eq(optValTy, Apps(kernel.Const(opsem.EvalUnOp), w("op0"), w("v0")), w("r0")), func(hq kernel.Term) kernel.Term {
						return h.eqSymm(optValTy, Apps(kernel.Const(opsem.EvalUnOp), w("op0"), w("v0")), w("r0"), hq)
					})
				})
				return Apps(kernel.Const(opsem.EvalUnOpEq+".rec", LevelZero), mot, mMk, v("op"), v("val"), v("r"), he)
			})
		}))

	// evalEq_det : ∀ lh gh ex r, EvalEq lh gh ex r -> r = evalExpr lh gh ex
	e.def(e.prefix+"evalEq_det",
		h.pis([]hBnd{{"lh", cgHeapTy()}, {"gh", cgHeapTy()}, {"ex", cgExprTy()}, {"r", optValTy}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(cgEvalW(v("lh"), v("gh"), v("ex"), v("r")),
				h.eq(optValTy, v("r"), Apps(kernel.Const(opsem.EvalExpr), v("lh"), v("gh"), v("ex"))))
		}),
		h.lams([]hBnd{{"lh", cgHeapTy()}, {"gh", cgHeapTy()}, {"ex", cgExprTy()}, {"r", optValTy}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("he", cgEvalW(v("lh"), v("gh"), v("ex"), v("r")), func(he kernel.Term) kernel.Term {
				mot := h.lams([]hBnd{{"lh0", cgHeapTy()}, {"gh0", cgHeapTy()}, {"ex0", cgExprTy()}, {"r0", optValTy}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("_", cgEvalW(w("lh0"), w("gh0"), w("ex0"), w("r0")), func(kernel.Term) kernel.Term {
						return h.eq(optValTy, w("r0"), Apps(kernel.Const(opsem.EvalExpr), w("lh0"), w("gh0"), w("ex0")))
					})
				})
				mIdent := h.lams([]hBnd{{"lh0", cgHeapTy()}, {"gh0", cgHeapTy()}, {"id", cgNatTy()}, {"ty", cgTyTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.refl(optValTy, Apps(kernel.Const(opsem.HeapLookup), w("lh0"), w("id")))
				})
				mGlob := h.lams([]hBnd{{"lh0", cgHeapTy()}, {"gh0", cgHeapTy()}, {"addr", cgNatTy()}, {"ty", cgTyTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.refl(optValTy, Apps(kernel.Const(opsem.HeapLookup), w("gh0"), w("addr")))
				})
				mLitBool := h.lams([]hBnd{{"lh0", cgHeapTy()}, {"gh0", cgHeapTy()}, {"b", cgBoolTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.refl(optValTy, cgSome(cgValTy(), kernel.App(kernel.Const(opsem.ValBool), w("b"))))
				})
				mLitInt := h.lams([]hBnd{{"lh0", cgHeapTy()}, {"gh0", cgHeapTy()}, {"bv", cgBVTy()}, {"s", cgBoolTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.refl(optValTy, cgSome(cgValTy(), Apps(kernel.Const(opsem.ValInt), w("bv"), w("s"))))
				})
				mLitStr := h.lams([]hBnd{{"lh0", cgHeapTy()}, {"gh0", cgHeapTy()}, {"id", cgNatTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.refl(optValTy, cgSome(cgValTy(), kernel.App(kernel.Const(opsem.ValString), w("id"))))
				})
				mNil := h.lams([]hBnd{{"lh0", cgHeapTy()}, {"gh0", cgHeapTy()}, {"ty", cgTyTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.refl(optValTy, cgSome(cgValTy(), kernel.Const(opsem.ValNil)))
				})
				mClos := h.lams([]hBnd{{"lh0", cgHeapTy()}, {"gh0", cgHeapTy()}, {"fid", cgNatTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.refl(optValTy, cgSome(cgValTy(), kernel.App(kernel.Const(opsem.ValClosure), w("fid"))))
				})
				mConv := h.lams([]hBnd{{"lh0", cgHeapTy()}, {"gh0", cgHeapTy()}, {"ty", cgTyTy()}, {"x", cgExprTy()}, {"r0", optValTy}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lamPrems([]kernel.Term{
						cgEvalW(w("lh0"), w("gh0"), w("x"), w("r0")),
						h.eq(optValTy, w("r0"), Apps(kernel.Const(opsem.EvalExpr), w("lh0"), w("gh0"), w("x"))),
					}, func(hs []kernel.Term) kernel.Term { return hs[1] })
				})
				mBin := h.lams([]hBnd{{"lh0", cgHeapTy()}, {"gh0", cgHeapTy()}, {"op", cgBopTy()}, {"l", cgExprTy()}, {"r", cgExprTy()}, {"v1", cgValTy()}, {"v2", cgValTy()}, {"res", optValTy}}, func(w func(string) kernel.Term) kernel.Term {
					evL := Apps(kernel.Const(opsem.EvalExpr), w("lh0"), w("gh0"), w("l"))
					evR := Apps(kernel.Const(opsem.EvalExpr), w("lh0"), w("gh0"), w("r"))
					return h.lamPrems([]kernel.Term{
						cgEvalW(w("lh0"), w("gh0"), w("l"), cgSome(cgValTy(), w("v1"))),
						cgEvalW(w("lh0"), w("gh0"), w("r"), cgSome(cgValTy(), w("v2"))),
						Apps(kernel.Const(opsem.EvalBinOpEq), w("op"), w("v1"), w("v2"), w("res")),
						h.eq(optValTy, cgSome(cgValTy(), w("v1")), evL),
						h.eq(optValTy, cgSome(cgValTy(), w("v2")), evR),
					}, func(hs []kernel.Term) kernel.Term {
						hOp := Apps(e.c("evalBinOpEq_det"), w("op"), w("v1"), w("v2"), w("res"), hs[2])
						// evalExpr (binary op l r) = Option.rec None (fun x1 => Option.rec None (fun x2 => evalBinOp op x1 x2) evR) evL
						fL := h.lam("o1", optValTy, func(o1 kernel.Term) kernel.Term {
							return Apps(kernel.Const(opsem.OptionRec, LevelOne), cgValTy(),
								h.lam("_", optValTy, func(kernel.Term) kernel.Term { return optValTy }),
								cgNone(cgValTy()),
								h.lam("x1", cgValTy(), func(x1 kernel.Term) kernel.Term {
									return Apps(kernel.Const(opsem.OptionRec, LevelOne), cgValTy(),
										h.lam("_", optValTy, func(kernel.Term) kernel.Term { return optValTy }),
										cgNone(cgValTy()),
										h.lam("x2", cgValTy(), func(x2 kernel.Term) kernel.Term {
											return Apps(kernel.Const(opsem.EvalBinOp), w("op"), x1, x2)
										}),
										evR)
								}),
								o1)
						})
						fR := h.lam("o2", optValTy, func(o2 kernel.Term) kernel.Term {
							return Apps(kernel.Const(opsem.OptionRec, LevelOne), cgValTy(),
								h.lam("_", optValTy, func(kernel.Term) kernel.Term { return optValTy }),
								cgNone(cgValTy()),
								h.lam("x2", cgValTy(), func(x2 kernel.Term) kernel.Term {
									return Apps(kernel.Const(opsem.EvalBinOp), w("op"), w("v1"), x2)
								}),
								o2)
						})
						s1 := h.congrArg(optValTy, optValTy, fR, cgSome(cgValTy(), w("v2")), evR, hs[4])
						s2 := h.congrArg(optValTy, optValTy, fL, cgSome(cgValTy(), w("v1")), evL, hs[3])
						return h.eqTrans(optValTy, w("res"), Apps(kernel.Const(opsem.EvalBinOp), w("op"), w("v1"), w("v2")), kernel.App(fL, evL),
							hOp,
							h.eqTrans(optValTy, kernel.App(fR, cgSome(cgValTy(), w("v2"))), kernel.App(fR, evR), kernel.App(fL, evL), s1, s2))
					})
				})
				mUn := h.lams([]hBnd{{"lh0", cgHeapTy()}, {"gh0", cgHeapTy()}, {"op", cgUopTy()}, {"x", cgExprTy()}, {"val", cgValTy()}, {"res", optValTy}}, func(w func(string) kernel.Term) kernel.Term {
					evX := Apps(kernel.Const(opsem.EvalExpr), w("lh0"), w("gh0"), w("x"))
					return h.lamPrems([]kernel.Term{
						cgEvalW(w("lh0"), w("gh0"), w("x"), cgSome(cgValTy(), w("val"))),
						Apps(kernel.Const(opsem.EvalUnOpEq), w("op"), w("val"), w("res")),
						h.eq(optValTy, cgSome(cgValTy(), w("val")), evX),
					}, func(hs []kernel.Term) kernel.Term {
						hOp := Apps(e.c("evalUnOpEq_det"), w("op"), w("val"), w("res"), hs[1])
						fX := h.lam("o1", optValTy, func(o1 kernel.Term) kernel.Term {
							return Apps(kernel.Const(opsem.OptionRec, LevelOne), cgValTy(),
								h.lam("_", optValTy, func(kernel.Term) kernel.Term { return optValTy }),
								cgNone(cgValTy()),
								h.lam("x1", cgValTy(), func(x1 kernel.Term) kernel.Term {
									return Apps(kernel.Const(opsem.EvalUnOp), w("op"), x1)
								}),
								o1)
						})
						s1 := h.congrArg(optValTy, optValTy, fX, cgSome(cgValTy(), w("val")), evX, hs[2])
						return h.eqTrans(optValTy, w("res"), Apps(kernel.Const(opsem.EvalUnOp), w("op"), w("val")), kernel.App(fX, evX), hOp, s1)
					})
				})
				return Apps(kernel.Const(opsem.EvalEq+".rec"), mot, mIdent, mGlob, mLitBool, mLitInt, mLitStr, mNil, mClos, mConv, mBin, mUn,
					v("lh"), v("gh"), v("ex"), v("r"), he)
			})
		}))

	// evalListEq_det : ∀ lh gh es r, EvalListEq lh gh es r -> r = evalExprList lh gh es
	optValListTy := cgOptTy(cgListTy(cgValTy()))
	e.def(e.prefix+"evalListEq_det",
		h.pis([]hBnd{{"lh", cgHeapTy()}, {"gh", cgHeapTy()}, {"es", cgListTy(cgExprTy())}, {"r", optValListTy}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(cgEvalLW(v("lh"), v("gh"), v("es"), v("r")),
				h.eq(optValListTy, v("r"), Apps(kernel.Const(opsem.EvalExprList), v("lh"), v("gh"), v("es"))))
		}),
		h.lams([]hBnd{{"lh", cgHeapTy()}, {"gh", cgHeapTy()}, {"es", cgListTy(cgExprTy())}, {"r", optValListTy}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("he", cgEvalLW(v("lh"), v("gh"), v("es"), v("r")), func(he kernel.Term) kernel.Term {
				mot := h.lams([]hBnd{{"lh0", cgHeapTy()}, {"gh0", cgHeapTy()}, {"es0", cgListTy(cgExprTy())}, {"r0", optValListTy}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("_", cgEvalLW(w("lh0"), w("gh0"), w("es0"), w("r0")), func(kernel.Term) kernel.Term {
						return h.eq(optValListTy, w("r0"), Apps(kernel.Const(opsem.EvalExprList), w("lh0"), w("gh0"), w("es0")))
					})
				})
				mNil := h.lams([]hBnd{{"lh0", cgHeapTy()}, {"gh0", cgHeapTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.refl(optValListTy, cgSome(cgListTy(cgValTy()), cgNil(cgValTy())))
				})
				mCons := h.lams([]hBnd{{"lh0", cgHeapTy()}, {"gh0", cgHeapTy()}, {"x", cgExprTy()}, {"xs", cgListTy(cgExprTy())}, {"v1", cgValTy()}, {"vs", cgListTy(cgValTy())}}, func(w func(string) kernel.Term) kernel.Term {
					evX := Apps(kernel.Const(opsem.EvalExpr), w("lh0"), w("gh0"), w("x"))
					evXs := Apps(kernel.Const(opsem.EvalExprList), w("lh0"), w("gh0"), w("xs"))
					return h.lamPrems([]kernel.Term{
						cgEvalW(w("lh0"), w("gh0"), w("x"), cgSome(cgValTy(), w("v1"))),
						cgEvalLW(w("lh0"), w("gh0"), w("xs"), cgSome(cgListTy(cgValTy()), w("vs"))),
						h.eq(optValListTy, cgSome(cgListTy(cgValTy()), w("vs")), evXs),
					}, func(hs []kernel.Term) kernel.Term {
						hX := Apps(e.c("evalEq_det"), w("lh0"), w("gh0"), w("x"), cgSome(cgValTy(), w("v1")), hs[0])
						fL := h.lam("o1", optValTy, func(o1 kernel.Term) kernel.Term {
							return Apps(kernel.Const(opsem.OptionRec, LevelOne), cgValTy(),
								h.lam("_", optValTy, func(kernel.Term) kernel.Term { return optValListTy }),
								cgNone(cgListTy(cgValTy())),
								h.lam("v0", cgValTy(), func(v0 kernel.Term) kernel.Term {
									return Apps(kernel.Const(opsem.OptionRec, LevelOne), cgListTy(cgValTy()),
										h.lam("_", optValListTy, func(kernel.Term) kernel.Term { return optValListTy }),
										cgNone(cgListTy(cgValTy())),
										h.lam("vs0", cgListTy(cgValTy()), func(vs0 kernel.Term) kernel.Term {
											return cgSome(cgListTy(cgValTy()), cgCons(cgValTy(), v0, vs0))
										}),
										evXs)
								}),
								o1)
						})
						fR := h.lam("o2", optValListTy, func(o2 kernel.Term) kernel.Term {
							return Apps(kernel.Const(opsem.OptionRec, LevelOne), cgListTy(cgValTy()),
								h.lam("_", optValListTy, func(kernel.Term) kernel.Term { return optValListTy }),
								cgNone(cgListTy(cgValTy())),
								h.lam("vs0", cgListTy(cgValTy()), func(vs0 kernel.Term) kernel.Term {
									return cgSome(cgListTy(cgValTy()), cgCons(cgValTy(), w("v1"), vs0))
								}),
								o2)
						})
						s1 := h.congrArg(optValListTy, optValListTy, fR, cgSome(cgListTy(cgValTy()), w("vs")), evXs, hs[2])
						s2 := h.congrArg(optValTy, optValListTy, fL, cgSome(cgValTy(), w("v1")), evX, hX)
						return h.eqTrans(optValListTy, kernel.App(fR, cgSome(cgListTy(cgValTy()), w("vs"))), kernel.App(fR, evXs), kernel.App(fL, evX), s1, s2)
					})
				})
				return Apps(kernel.Const(opsem.EvalListEq+".rec"), mot, mNil, mCons, v("lh"), v("gh"), v("es"), v("r"), he)
			})
		}))

	// 1-constructor addEqWitness eliminators: all extract Eq res (fn args...) -> res = fn args...
	addWitnessDet := func(short, indName string, argTys []kernel.Term, resTy kernel.Term, fn func([]kernel.Term) kernel.Term) {
		var bnds []hBnd
		for i, ty := range argTys {
			bnds = append(bnds, hBnd{fmt.Sprintf("a%d", i), ty})
		}
		bnds = append(bnds, hBnd{"r", resTy})
		e.def(e.prefix+short,
			h.pis(bnds, func(v func(string) kernel.Term) kernel.Term {
				args := make([]kernel.Term, len(argTys))
				for i := range argTys {
					args[i] = v(fmt.Sprintf("a%d", i))
				}
				return h.arr(Apps(kernel.Const(indName), append(args, v("r"))...), h.eq(resTy, v("r"), fn(args)))
			}),
			h.lams(bnds, func(v func(string) kernel.Term) kernel.Term {
				args := make([]kernel.Term, len(argTys))
				for i := range argTys {
					args[i] = v(fmt.Sprintf("a%d", i))
				}
				return h.lam("hw", Apps(kernel.Const(indName), append(args, v("r"))...), func(hw kernel.Term) kernel.Term {
					mot := h.lams(bnds, func(w func(string) kernel.Term) kernel.Term {
						wargs := make([]kernel.Term, len(argTys))
						for i := range argTys {
							wargs[i] = w(fmt.Sprintf("a%d", i))
						}
						return h.lam("_", Apps(kernel.Const(indName), append(wargs, w("r"))...), func(kernel.Term) kernel.Term {
							return h.eq(resTy, w("r"), fn(wargs))
						})
					})
					argBnds := bnds[:len(argTys)]
					minor := h.lams(argBnds, func(w func(string) kernel.Term) kernel.Term {
						wargs := make([]kernel.Term, len(argTys))
						for i := range argTys {
							wargs[i] = w(fmt.Sprintf("a%d", i))
						}
						return h.refl(resTy, fn(wargs))
					})
					callArgs := []kernel.Term{mot, minor}
					callArgs = append(callArgs, args...)
					callArgs = append(callArgs, v("r"), hw)
					return Apps(kernel.Const(indName+".rec", LevelZero), callArgs...)
				})
			}))
	}

	addWitnessDet("heapLookup_det", opsem.HeapLookupEq, []kernel.Term{cgHeapTy(), cgNatTy()}, optValTy,
		func(a []kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.HeapLookup), a[0], a[1]) })
	addWitnessDet("heapWrite_det", opsem.HeapWriteEq, []kernel.Term{cgHeapTy(), cgNatTy(), cgValTy()}, cgHeapTy(),
		func(a []kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.HeapWrite), a[0], a[1], a[2]) })
	addWitnessDet("writeOptLocal_det", opsem.WriteOptLocalEq, []kernel.Term{cgHeapTy(), cgOptTy(cgNatTy()), cgValTy()}, cgHeapTy(),
		func(a []kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.WriteOptLocal), a[0], a[1], a[2]) })
	addWitnessDet("vcTick_det", opsem.VCTickEq, []kernel.Term{cgVCTy(), cgNatTy()}, cgVCTy(),
		func(a []kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.VCTick), a[0], a[1]) })
	addWitnessDet("vcGet_det", opsem.VCGetEq, []kernel.Term{cgVCTy(), cgNatTy()}, cgNatTy(),
		func(a []kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.VCGet), a[0], a[1]) })
	addWitnessDet("funcLookup_det", opsem.FuncLookupEq, []kernel.Term{cgProgTy(), cgNatTy()}, cgOptTy(cgFuncTy()),
		func(a []kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.LookupFunc), a[0], a[1]) })
	addWitnessDet("natAdd_det", opsem.NatAddEq, []kernel.Term{cgNatTy(), cgNatTy()}, cgNatTy(),
		func(a []kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.NatAdd), a[0], a[1]) })
	addWitnessDet("natMin_det", opsem.NatMinEq, []kernel.Term{cgNatTy(), cgNatTy()}, cgNatTy(),
		func(a []kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.NatMin), a[0], a[1]) })
	addWitnessDet("bvToNat_det", opsem.BVToNatEq, []kernel.Term{cgBVTy()}, cgNatTy(),
		func(a []kernel.Term) kernel.Term { return kernel.App(kernel.Const(opsem.BVToNat), a[0]) })
	addWitnessDet("initSliceHeap_det", opsem.InitSliceHeapEq, []kernel.Term{cgHeapTy(), cgNatTy(), cgNatTy(), cgValTy()}, cgHeapTy(),
		func(a []kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.InitSliceHeap), a[0], a[1], a[2], a[3]) })
	addWitnessDet("copySliceHeap_det", opsem.CopySliceHeapEq, []kernel.Term{cgHeapTy(), cgNatTy(), cgNatTy(), cgNatTy()}, cgHeapTy(),
		func(a []kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.CopySliceHeap), a[0], a[1], a[2], a[3]) })
	addWitnessDet("natBeq_det", "CoreGo.NatBeqEq", []kernel.Term{cgNatTy(), cgNatTy()}, cgBoolTy(),
		func(a []kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.NatBeq), a[0], a[1]) })
	addWitnessDet("natLtb_det", "CoreGo.NatLtbEq", []kernel.Term{cgNatTy(), cgNatTy()}, cgBoolTy(),
		func(a []kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.NatLtb), a[0], a[1]) })
	// zeroVal_det : ∀ t v, ZeroValEq t v -> v = zeroVal t
	e.def(e.prefix+"zeroVal_det",
		h.pis([]hBnd{{"t", cgTyTy()}, {"v", cgValTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(Apps(kernel.Const(opsem.ZeroValEq), v("t"), v("v")), h.eq(cgValTy(), v("v"), kernel.App(kernel.Const(opsem.ZeroVal), v("t"))))
		}),
		h.lams([]hBnd{{"t", cgTyTy()}, {"v", cgValTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("hz", Apps(kernel.Const(opsem.ZeroValEq), v("t"), v("v")), func(hz kernel.Term) kernel.Term {
				mot := h.lams([]hBnd{{"t0", cgTyTy()}, {"v0", cgValTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("_", Apps(kernel.Const(opsem.ZeroValEq), w("t0"), w("v0")), func(kernel.Term) kernel.Term {
						return h.eq(cgValTy(), w("v0"), kernel.App(kernel.Const(opsem.ZeroVal), w("t0")))
					})
				})
				minor := h.lams([]hBnd{{"t0", cgTyTy()}, {"v0", cgValTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("heq", h.eq(cgValTy(), kernel.App(kernel.Const(opsem.ZeroVal), w("t0")), w("v0")), func(heq kernel.Term) kernel.Term {
						return h.eqSymm(cgValTy(), kernel.App(kernel.Const(opsem.ZeroVal), w("t0")), w("v0"), heq)
					})
				})
				return Apps(kernel.Const(opsem.ZeroValEq+".rec", LevelZero), mot, minor, v("t"), v("v"), hz)
			})
		}))

	// bindParamsEq_det : ∀ base ps vs r, BindParamsEq base ps vs r -> r = bindParams base ps vs
	e.def(e.prefix+"bindParamsEq_det",
		h.pis([]hBnd{{"base", cgHeapTy()}, {"ps", cgListTy(cgNatTy())}, {"vs", cgListTy(cgValTy())}, {"r", cgHeapTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(Apps(kernel.Const(opsem.BindParamsEq), v("base"), v("ps"), v("vs"), v("r")),
				h.eq(cgHeapTy(), v("r"), Apps(kernel.Const(opsem.BindParams), v("base"), v("ps"), v("vs"))))
		}),
		h.lams([]hBnd{{"base", cgHeapTy()}, {"ps", cgListTy(cgNatTy())}, {"vs", cgListTy(cgValTy())}, {"r", cgHeapTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("hb", Apps(kernel.Const(opsem.BindParamsEq), v("base"), v("ps"), v("vs"), v("r")), func(hb kernel.Term) kernel.Term {
				mot := h.lams([]hBnd{{"b0", cgHeapTy()}, {"p0", cgListTy(cgNatTy())}, {"v0", cgListTy(cgValTy())}, {"r0", cgHeapTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("_", Apps(kernel.Const(opsem.BindParamsEq), w("b0"), w("p0"), w("v0"), w("r0")), func(kernel.Term) kernel.Term {
						return h.eq(cgHeapTy(), w("r0"), Apps(kernel.Const(opsem.BindParams), w("b0"), w("p0"), w("v0")))
					})
				})
				mNilL := h.lams([]hBnd{{"b0", cgHeapTy()}, {"v0", cgListTy(cgValTy())}}, func(w func(string) kernel.Term) kernel.Term {
					return h.refl(cgHeapTy(), w("b0"))
				})
				mNilR := h.lams([]hBnd{{"b0", cgHeapTy()}, {"p", cgNatTy()}, {"ps", cgListTy(cgNatTy())}}, func(w func(string) kernel.Term) kernel.Term {
					return h.refl(cgHeapTy(), w("b0"))
				})
				mCons := h.lams([]hBnd{{"b0", cgHeapTy()}, {"h1", cgHeapTy()}, {"h2", cgHeapTy()}, {"p", cgNatTy()}, {"ps", cgListTy(cgNatTy())}, {"val", cgValTy()}, {"vs", cgListTy(cgValTy())}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lamPrems([]kernel.Term{
						Apps(kernel.Const(opsem.BindParamsEq), w("b0"), w("ps"), w("vs"), w("h1")),
						Apps(kernel.Const(opsem.HeapWriteEq), w("h1"), w("p"), w("val"), w("h2")),
						h.eq(cgHeapTy(), w("h1"), Apps(kernel.Const(opsem.BindParams), w("b0"), w("ps"), w("vs"))),
					}, func(hs []kernel.Term) kernel.Term {
						hW := Apps(e.c("heapWrite_det"), w("h1"), w("p"), w("val"), w("h2"), hs[1])
						return h.eqTrans(cgHeapTy(), w("h2"), Apps(kernel.Const(opsem.HeapWrite), w("h1"), w("p"), w("val")),
							Apps(kernel.Const(opsem.HeapWrite), Apps(kernel.Const(opsem.BindParams), w("b0"), w("ps"), w("vs")), w("p"), w("val")),
							hW,
							h.congrArg(cgHeapTy(), cgHeapTy(),
								h.lam("hh", cgHeapTy(), func(hh kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.HeapWrite), hh, w("p"), w("val")) }),
								w("h1"), Apps(kernel.Const(opsem.BindParams), w("b0"), w("ps"), w("vs")), hs[2]))
					})
				})
				return Apps(kernel.Const(opsem.BindParamsEq+".rec"), mot, mNilL, mNilR, mCons, v("base"), v("ps"), v("vs"), v("r"), hb)
			})
		}))

	// 5. NoGoStmt & goMatch_false
	noGoStmt := e.def(e.prefix+"NoGoStmt", h.arr(cgStmtTy(), PropSort),
		h.lam("s", cgStmtTy(), func(s kernel.Term) kernel.Term {
			return e.stmtMatchProp(MkTrue(), map[int]func([]kernel.Term) kernel.Term{
				4:  func(a []kernel.Term) kernel.Term { return a[2] }, // seq s1 s2: ih1
				12: func([]kernel.Term) kernel.Term { return MkFalse() },
				27: func(a []kernel.Term) kernel.Term { return a[2] }, // callRun dsts b: ihB
				28: func(a []kernel.Term) kernel.Term { return a[4] }, // forRun c b cur: ihCur
			}, s)
		}))

	e.def(e.prefix+"goMatch_false",
		h.pis([]hBnd{{"s", cgStmtTy()}, {"fid", cgNatTy()}, {"args", cgListTy(cgExprTy())}, {"s'", cgStmtTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arrs(
				Apps(kernel.Const(opsem.GoMatch), v("s"), v("fid"), v("args"), v("s'")),
				kernel.App(noGoStmt, v("s")),
				MkFalse(),
			)
		}),
		h.lams([]hBnd{{"s", cgStmtTy()}, {"fid", cgNatTy()}, {"args", cgListTy(cgExprTy())}, {"s'", cgStmtTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("hg", Apps(kernel.Const(opsem.GoMatch), v("s"), v("fid"), v("args"), v("s'")), func(hg kernel.Term) kernel.Term {
				mot := h.lams([]hBnd{{"s0", cgStmtTy()}, {"f0", cgNatTy()}, {"a0", cgListTy(cgExprTy())}, {"s1", cgStmtTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("_", Apps(kernel.Const(opsem.GoMatch), w("s0"), w("f0"), w("a0"), w("s1")), func(kernel.Term) kernel.Term {
						return h.arr(kernel.App(noGoStmt, w("s0")), MkFalse())
					})
				})
				mStmt := h.lams([]hBnd{{"f0", cgNatTy()}, {"a0", cgListTy(cgExprTy())}}, func(func(string) kernel.Term) kernel.Term {
					return h.lam("hf", MkFalse(), func(hf kernel.Term) kernel.Term { return hf })
				})
				mSeq := h.lams([]hBnd{{"s1", cgStmtTy()}, {"s1'", cgStmtTy()}, {"s2", cgStmtTy()}, {"f0", cgNatTy()}, {"a0", cgListTy(cgExprTy())}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lamPrems([]kernel.Term{
						Apps(kernel.Const(opsem.GoMatch), w("s1"), w("f0"), w("a0"), w("s1'")),
						h.arr(kernel.App(noGoStmt, w("s1")), MkFalse()),
					}, func(hs []kernel.Term) kernel.Term { return hs[1] })
				})
				mCall := h.lams([]hBnd{{"dsts", cgListTy(cgNatTy())}, {"b", cgStmtTy()}, {"b'", cgStmtTy()}, {"f0", cgNatTy()}, {"a0", cgListTy(cgExprTy())}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lamPrems([]kernel.Term{
						Apps(kernel.Const(opsem.GoMatch), w("b"), w("f0"), w("a0"), w("b'")),
						h.arr(kernel.App(noGoStmt, w("b")), MkFalse()),
					}, func(hs []kernel.Term) kernel.Term { return hs[1] })
				})
				mFor := h.lams([]hBnd{{"c", cgOptTy(cgExprTy())}, {"b", cgStmtTy()}, {"cur", cgStmtTy()}, {"cur'", cgStmtTy()}, {"f0", cgNatTy()}, {"a0", cgListTy(cgExprTy())}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lamPrems([]kernel.Term{
						Apps(kernel.Const(opsem.GoMatch), w("cur"), w("f0"), w("a0"), w("cur'")),
						h.arr(kernel.App(noGoStmt, w("cur")), MkFalse()),
					}, func(hs []kernel.Term) kernel.Term { return hs[1] })
				})
				return Apps(kernel.Const(opsem.GoMatch+".rec"), mot, mStmt, mSeq, mCall, mFor, v("s"), v("fid"), v("args"), v("s'"), hg)
			})
		}))

	// 6. List split helpers for single-thread SysStep inversion:
	// list_len_ne_two: ∀ a b rest c, List.cons a (List.cons b rest) = List.cons c [] -> False
	thListTy := cgListTy(cgThTy())
	e.def(e.prefix+"thList_two_ne_one",
		h.pis([]hBnd{{"a", cgThTy()}, {"b", cgThTy()}, {"rest", thListTy}, {"c", cgThTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(h.eq(thListTy, cgCons(cgThTy(), v("a"), cgCons(cgThTy(), v("b"), v("rest"))), cgList(cgThTy(), v("c"))), MkFalse())
		}),
		h.lams([]hBnd{{"a", cgThTy()}, {"b", cgThTy()}, {"rest", thListTy}, {"c", cgThTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("heq", h.eq(thListTy, cgCons(cgThTy(), v("a"), cgCons(cgThTy(), v("b"), v("rest"))), cgList(cgThTy(), v("c"))), func(heq kernel.Term) kernel.Term {
				has2 := h.lam("xs", thListTy, func(xs kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.ListRec, LevelOne), cgThTy(),
						h.lam("_", thListTy, func(kernel.Term) kernel.Term { return cgBoolTy() }),
						cgBool(false),
						h.lam("_", cgThTy(), func(kernel.Term) kernel.Term {
							return h.lam("tl", thListTy, func(tl kernel.Term) kernel.Term {
								return h.lam("_", cgBoolTy(), func(kernel.Term) kernel.Term {
									return Apps(kernel.Const(opsem.ListRec, LevelOne), cgThTy(),
										h.lam("_", thListTy, func(kernel.Term) kernel.Term { return cgBoolTy() }),
										cgBool(false),
										h.lam("_", cgThTy(), func(kernel.Term) kernel.Term {
											return h.lam("_", thListTy, func(kernel.Term) kernel.Term {
												return h.lam("_", cgBoolTy(), func(kernel.Term) kernel.Term { return cgBool(true) })
											})
										}), tl)
								})
							})
						}), xs)
				})
				return kernel.App(e.c("true_ne_false"),
					h.congrArg(thListTy, cgBoolTy(), has2, cgCons(cgThTy(), v("a"), cgCons(cgThTy(), v("b"), v("rest"))), cgList(cgThTy(), v("c")), heq))
			})
		}))

	// split_single : ∀ before x after y, List.append before (cons x after) = [y] -> before = [] ∧ x = y ∧ after = []
	e.def(e.prefix+"split_single",
		h.pis([]hBnd{{"before", thListTy}, {"x", cgThTy()}, {"after", thListTy}, {"y", cgThTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(
				h.eq(thListTy, Apps(kernel.Const(opsem.ListAppend), cgThTy(), v("before"), cgCons(cgThTy(), v("x"), v("after"))), cgList(cgThTy(), v("y"))),
				MkAnd(h.eq(thListTy, v("before"), cgNil(cgThTy())), MkAnd(h.eq(cgThTy(), v("x"), v("y")), h.eq(thListTy, v("after"), cgNil(cgThTy())))),
			)
		}),
		h.lams([]hBnd{{"before", thListTy}, {"x", cgThTy()}, {"after", thListTy}, {"y", cgThTy()}}, func(v func(string) kernel.Term) kernel.Term {
			mot := h.lam("b", thListTy, func(b kernel.Term) kernel.Term {
				return h.arr(
					h.eq(thListTy, Apps(kernel.Const(opsem.ListAppend), cgThTy(), b, cgCons(cgThTy(), v("x"), v("after"))), cgList(cgThTy(), v("y"))),
					MkAnd(h.eq(thListTy, b, cgNil(cgThTy())), MkAnd(h.eq(cgThTy(), v("x"), v("y")), h.eq(thListTy, v("after"), cgNil(cgThTy())))),
				)
			})
			mNil := h.lam("heq", h.eq(thListTy, cgCons(cgThTy(), v("x"), v("after")), cgList(cgThTy(), v("y"))), func(heq kernel.Term) kernel.Term {
				hdProj := h.lam("xs", thListTy, func(xs kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.ListRec, LevelOne), cgThTy(),
						h.lam("_", thListTy, func(kernel.Term) kernel.Term { return cgThTy() }),
						v("x"),
						h.lam("h0", cgThTy(), func(h0 kernel.Term) kernel.Term {
							return h.lam("_", thListTy, func(kernel.Term) kernel.Term {
								return h.lam("_", cgThTy(), func(kernel.Term) kernel.Term { return h0 })
							})
						}), xs)
				})
				tlProj := h.lam("xs", thListTy, func(xs kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.ListRec, LevelOne), cgThTy(),
						h.lam("_", thListTy, func(kernel.Term) kernel.Term { return thListTy }),
						cgNil(cgThTy()),
						h.lam("_", cgThTy(), func(kernel.Term) kernel.Term {
							return h.lam("t0", thListTy, func(t0 kernel.Term) kernel.Term {
								return h.lam("_", thListTy, func(kernel.Term) kernel.Term { return t0 })
							})
						}), xs)
				})
				hxy := h.congrArg(thListTy, cgThTy(), hdProj, cgCons(cgThTy(), v("x"), v("after")), cgList(cgThTy(), v("y")), heq)
				haf := h.congrArg(thListTy, thListTy, tlProj, cgCons(cgThTy(), v("x"), v("after")), cgList(cgThTy(), v("y")), heq)
				return MkAndIntro(
					h.eq(thListTy, cgNil(cgThTy()), cgNil(cgThTy())),
					MkAnd(h.eq(cgThTy(), v("x"), v("y")), h.eq(thListTy, v("after"), cgNil(cgThTy()))),
					h.refl(thListTy, cgNil(cgThTy())),
					MkAndIntro(h.eq(cgThTy(), v("x"), v("y")), h.eq(thListTy, v("after"), cgNil(cgThTy())), hxy, haf),
				)
			})
			mCons := h.lams([]hBnd{{"h0", cgThTy()}, {"t0", thListTy}}, func(w func(string) kernel.Term) kernel.Term {
				return h.lam("_", kernel.App(mot, w("t0")), func(kernel.Term) kernel.Term {
					appT0 := Apps(kernel.Const(opsem.ListAppend), cgThTy(), w("t0"), cgCons(cgThTy(), v("x"), v("after")))
					return h.lam("heq", h.eq(thListTy, cgCons(cgThTy(), w("h0"), appT0), cgList(cgThTy(), v("y"))), func(heq kernel.Term) kernel.Term {
						// t0 ++ (x :: after) is always non-empty; case-split t0 to apply thList_two_ne_one!
						hf := Apps(kernel.Const(opsem.ListRec, LevelZero), cgThTy(),
							h.lam("u", thListTy, func(u kernel.Term) kernel.Term {
								return h.arr(h.eq(thListTy, cgCons(cgThTy(), w("h0"), Apps(kernel.Const(opsem.ListAppend), cgThTy(), u, cgCons(cgThTy(), v("x"), v("after")))), cgList(cgThTy(), v("y"))), MkFalse())
							}),
							h.lam("hq", h.eq(thListTy, cgCons(cgThTy(), w("h0"), cgCons(cgThTy(), v("x"), v("after"))), cgList(cgThTy(), v("y"))), func(hq kernel.Term) kernel.Term {
								return Apps(e.c("thList_two_ne_one"), w("h0"), v("x"), v("after"), v("y"), hq)
							}),
							h.lams([]hBnd{{"u0", cgThTy()}, {"us", thListTy}}, func(uw func(string) kernel.Term) kernel.Term {
								return h.lam("_", h.arr(h.eq(thListTy, cgCons(cgThTy(), w("h0"), Apps(kernel.Const(opsem.ListAppend), cgThTy(), uw("us"), cgCons(cgThTy(), v("x"), v("after")))), cgList(cgThTy(), v("y"))), MkFalse()), func(kernel.Term) kernel.Term {
									return h.lam("hq", h.eq(thListTy, cgCons(cgThTy(), w("h0"), cgCons(cgThTy(), uw("u0"), Apps(kernel.Const(opsem.ListAppend), cgThTy(), uw("us"), cgCons(cgThTy(), v("x"), v("after"))))), cgList(cgThTy(), v("y"))), func(hq kernel.Term) kernel.Term {
										return Apps(e.c("thList_two_ne_one"), w("h0"), uw("u0"), Apps(kernel.Const(opsem.ListAppend), cgThTy(), uw("us"), cgCons(cgThTy(), v("x"), v("after"))), v("y"), hq)
									})
								})
							}),
							w("t0"), heq)
						return h.falseRec(MkAnd(h.eq(thListTy, cgCons(cgThTy(), w("h0"), w("t0")), cgNil(cgThTy())), MkAnd(h.eq(cgThTy(), v("x"), v("y")), h.eq(thListTy, v("after"), cgNil(cgThTy())))), hf)
					})
				})
			})
			return Apps(kernel.Const(opsem.ListRec, LevelZero), cgThTy(), mot, mNil, mCons, v("before"))
		}))

	// split_empty : ∀ before x after, List.append before (cons x after) = [] -> False
	e.def(e.prefix+"split_empty",
		h.pis([]hBnd{{"before", thListTy}, {"x", cgThTy()}, {"after", thListTy}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(h.eq(thListTy, Apps(kernel.Const(opsem.ListAppend), cgThTy(), v("before"), cgCons(cgThTy(), v("x"), v("after"))), cgNil(cgThTy())), MkFalse())
		}),
		h.lams([]hBnd{{"before", thListTy}, {"x", cgThTy()}, {"after", thListTy}}, func(v func(string) kernel.Term) kernel.Term {
			isNonEmpty := h.lam("xs", thListTy, func(xs kernel.Term) kernel.Term {
				return Apps(kernel.Const(opsem.ListRec, LevelOne), cgThTy(),
					h.lam("_", thListTy, func(kernel.Term) kernel.Term { return cgBoolTy() }),
					cgBool(false),
					h.lam("_", cgThTy(), func(kernel.Term) kernel.Term {
						return h.lam("_", thListTy, func(kernel.Term) kernel.Term {
							return h.lam("_", cgBoolTy(), func(kernel.Term) kernel.Term { return cgBool(true) })
						})
					}), xs)
			})
			return Apps(kernel.Const(opsem.ListRec, LevelZero), cgThTy(),
				h.lam("b", thListTy, func(b kernel.Term) kernel.Term {
					return h.arr(h.eq(thListTy, Apps(kernel.Const(opsem.ListAppend), cgThTy(), b, cgCons(cgThTy(), v("x"), v("after"))), cgNil(cgThTy())), MkFalse())
				}),
				h.lam("heq", h.eq(thListTy, cgCons(cgThTy(), v("x"), v("after")), cgNil(cgThTy())), func(heq kernel.Term) kernel.Term {
					return kernel.App(e.c("true_ne_false"), h.congrArg(thListTy, cgBoolTy(), isNonEmpty, cgCons(cgThTy(), v("x"), v("after")), cgNil(cgThTy()), heq))
				}),
				h.lams([]hBnd{{"h0", cgThTy()}, {"t0", thListTy}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("_", h.arr(h.eq(thListTy, Apps(kernel.Const(opsem.ListAppend), cgThTy(), w("t0"), cgCons(cgThTy(), v("x"), v("after"))), cgNil(cgThTy())), MkFalse()), func(kernel.Term) kernel.Term {
						lhs := cgCons(cgThTy(), w("h0"), Apps(kernel.Const(opsem.ListAppend), cgThTy(), w("t0"), cgCons(cgThTy(), v("x"), v("after"))))
						return h.lam("heq", h.eq(thListTy, lhs, cgNil(cgThTy())), func(heq kernel.Term) kernel.Term {
							return kernel.App(e.c("true_ne_false"), h.congrArg(thListTy, cgBoolTy(), isNonEmpty, lhs, cgNil(cgThTy()), heq))
						})
					})
				}),
				v("before"))
		}))

	// 7. SysStep inversions: sysStep_term, sysStep_empty, sysStep_single
	e.buildSysStepInvs()

	// 8. Nat.le helpers for Liveness:
	// nat_le_add : ∀ m k, Nat.le m k -> ∃ d, Nat.add d m = k
	e.def(e.prefix+"nat_le_add",
		h.pis([]hBnd{{"m", cgNatTy()}, {"k", cgNatTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(Apps(kernel.Const(opsem.NatLe), v("m"), v("k")),
				h.ex(cgNatTy(), h.lam("d", cgNatTy(), func(d kernel.Term) kernel.Term {
					return h.eq(cgNatTy(), Apps(kernel.Const(opsem.NatAdd), d, v("m")), v("k"))
				})))
		}),
		h.lams([]hBnd{{"m", cgNatTy()}, {"k", cgNatTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("hle", Apps(kernel.Const(opsem.NatLe), v("m"), v("k")), func(hle kernel.Term) kernel.Term {
				mot := h.lam("k0", cgNatTy(), func(k0 kernel.Term) kernel.Term {
					return h.lam("_", Apps(kernel.Const(opsem.NatLe), v("m"), k0), func(kernel.Term) kernel.Term {
						return h.ex(cgNatTy(), h.lam("d", cgNatTy(), func(d kernel.Term) kernel.Term {
							return h.eq(cgNatTy(), Apps(kernel.Const(opsem.NatAdd), d, v("m")), k0)
						}))
					})
				})
				mRefl := h.exI(cgNatTy(),
					h.lam("d", cgNatTy(), func(d kernel.Term) kernel.Term { return h.eq(cgNatTy(), Apps(kernel.Const(opsem.NatAdd), d, v("m")), v("m")) }),
					EncodeNat(0), h.refl(cgNatTy(), v("m")))
				mStep := h.lam("k0", cgNatTy(), func(k0 kernel.Term) kernel.Term {
					return h.lam("_", Apps(kernel.Const(opsem.NatLe), v("m"), k0), func(kernel.Term) kernel.Term {
						return h.lam("ih", h.ex(cgNatTy(), h.lam("d", cgNatTy(), func(d kernel.Term) kernel.Term {
							return h.eq(cgNatTy(), Apps(kernel.Const(opsem.NatAdd), d, v("m")), k0)
						})), func(ih kernel.Term) kernel.Term {
							goal := h.ex(cgNatTy(), h.lam("d", cgNatTy(), func(d kernel.Term) kernel.Term {
								return h.eq(cgNatTy(), Apps(kernel.Const(opsem.NatAdd), d, v("m")), kernel.App(kernel.Const(opsem.NatSucc), k0))
							}))
							return h.exRec(cgNatTy(),
								h.lam("d", cgNatTy(), func(d kernel.Term) kernel.Term { return h.eq(cgNatTy(), Apps(kernel.Const(opsem.NatAdd), d, v("m")), k0) }),
								goal,
								h.lam("d", cgNatTy(), func(d kernel.Term) kernel.Term {
									return h.lam("hd", h.eq(cgNatTy(), Apps(kernel.Const(opsem.NatAdd), d, v("m")), k0), func(hd kernel.Term) kernel.Term {
										return h.exI(cgNatTy(),
											h.lam("d'", cgNatTy(), func(d1 kernel.Term) kernel.Term {
												return h.eq(cgNatTy(), Apps(kernel.Const(opsem.NatAdd), d1, v("m")), kernel.App(kernel.Const(opsem.NatSucc), k0))
											}),
											kernel.App(kernel.Const(opsem.NatSucc), d),
											h.congrArg(cgNatTy(), cgNatTy(), kernel.Const(opsem.NatSucc), Apps(kernel.Const(opsem.NatAdd), d, v("m")), k0, hd))
									})
								}),
								ih)
						})
					})
				})
				return Apps(kernel.Const(opsem.NatLeRec), v("m"), mot, mRefl, mStep, v("k"), hle)
			})
		}))

	// nat_le_add_r : ∀ d m, Nat.le m (Nat.add d m)
	e.def(e.prefix+"nat_le_add_r",
		h.pis([]hBnd{{"d", cgNatTy()}, {"m", cgNatTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return Apps(kernel.Const(opsem.NatLe), v("m"), Apps(kernel.Const(opsem.NatAdd), v("d"), v("m")))
		}),
		h.lams([]hBnd{{"d", cgNatTy()}, {"m", cgNatTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return Apps(kernel.Const(opsem.NatRec, LevelZero),
				h.lam("d0", cgNatTy(), func(d0 kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.NatLe), v("m"), Apps(kernel.Const(opsem.NatAdd), d0, v("m")))
				}),
				kernel.App(kernel.Const(opsem.NatLeRefl), v("m")),
				h.lam("d0", cgNatTy(), func(d0 kernel.Term) kernel.Term {
					return h.lam("ih", Apps(kernel.Const(opsem.NatLe), v("m"), Apps(kernel.Const(opsem.NatAdd), d0, v("m"))), func(ih kernel.Term) kernel.Term {
						return Apps(kernel.Const(opsem.NatLeStep), v("m"), Apps(kernel.Const(opsem.NatAdd), d0, v("m")), ih)
					})
				}),
				v("d"))
		}))
}

func (e *execSynth) buildSysStepInvs() {
	h := e.h
	thListTy := cgListTy(cgThTy())

	// Helper to invoke CoreGo.SysStep.rec with 9 minor handlers.
	sysStepRec := func(mot, mThread, mUB, mRend, mSpawn, mSpawnRace, mDoneSkip, mDoneRet, mPan, mTerm, p, c1, c2, hss kernel.Term) kernel.Term {
		return Apps(kernel.Const(opsem.SysStep+".rec"), mot, mThread, mUB, mRend, mSpawn, mSpawnRace, mDoneSkip, mDoneRet, mPan, mTerm, p, c1, c2, hss)
	}

	// Standard binders for the 9 SysStep constructors matching opsem.go lines 5123-5250.
	mkAllMinors := func(mot func(p, c1, c2 kernel.Term) kernel.Term, handlers [9]func(v func(string) kernel.Term, hs []kernel.Term) kernel.Term) [9]kernel.Term {
		split := func(before, x, after kernel.Term) kernel.Term {
			return Apps(kernel.Const(opsem.ListAppend), cgThTy(), before, cgCons(cgThTy(), x, after))
		}
		var out [9]kernel.Term
		// 0: SysStepThread
		out[0] = h.lams([]hBnd{{"p", cgProgTy()}, {"before", thListTy}, {"after", thListTy}, {"tid", cgNatTy()}, {"s", cgStmtTy()}, {"s'", cgStmtTy()}, {"l", cgLocTy()}, {"l'", cgLocTy()}, {"g", cgGTy()}, {"g'", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lamPrems([]kernel.Term{cgStep(v("p"), v("tid"), cgRunCfg(v("s"), v("l"), v("g")), cgRunCfg(v("s'"), v("l'"), v("g'")))}, func(hs []kernel.Term) kernel.Term {
				return handlers[0](v, hs)
			})
		})
		// 1: SysStepUB
		out[1] = h.lams([]hBnd{{"p", cgProgTy()}, {"before", thListTy}, {"after", thListTy}, {"tid", cgNatTy()}, {"s", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lamPrems([]kernel.Term{cgStep(v("p"), v("tid"), cgRunCfg(v("s"), v("l"), v("g")), kernel.Const(opsem.ConfigUB))}, func(hs []kernel.Term) kernel.Term {
				return handlers[1](v, hs)
			})
		})
		// 2: SysStepRendezvous
		out[2] = h.lams([]hBnd{
			{"p", cgProgTy()}, {"t1", cgNatTy()}, {"s1", cgStmtTy()}, {"s1'", cgStmtTy()}, {"chE1", cgExprTy()}, {"vE", cgExprTy()},
			{"lh1", cgHeapTy()}, {"ds1", cgListTy(cgDefTy())}, {"pan1", cgPanTy()}, {"vc1", cgVCTy()}, {"fs1", cgListTy(cgFrTy())},
			{"t2", cgNatTy()}, {"s2", cgStmtTy()}, {"s2'", cgStmtTy()}, {"chE2", cgExprTy()}, {"dst", cgNatTy()},
			{"lh2", cgHeapTy()}, {"lh2'", cgHeapTy()}, {"ds2", cgListTy(cgDefTy())}, {"pan2", cgPanTy()}, {"vc2", cgVCTy()}, {"fs2", cgListTy(cgFrTy())},
			{"addr", cgNatTy()}, {"val", cgValTy()}, {"closeVC", cgVCTy()}, {"rest", thListTy}, {"g", cgGTy()},
			{"vc1t", cgVCTy()}, {"vc2t", cgVCTy()}, {"syncVC", cgVCTy()},
		}, func(v func(string) kernel.Term) kernel.Term {
			return h.lamPrems([]kernel.Term{
				Apps(kernel.Const(opsem.SendMatch), v("s1"), v("chE1"), v("vE"), v("s1'")),
				Apps(kernel.Const(opsem.RecvMatch), v("s2"), v("chE2"), v("dst"), v("s2'")),
				Apps(kernel.Const(opsem.NotTidEq), v("t1"), v("t2"), cgBool(true)),
				cgEvalW(v("lh1"), kernel.App(kernel.Const(opsem.GlobalHeap), v("g")), v("chE1"), cgSome(cgValTy(), kernel.App(kernel.Const(opsem.ValChan), v("addr")))),
				cgEvalW(v("lh2"), kernel.App(kernel.Const(opsem.GlobalHeap), v("g")), v("chE2"), cgSome(cgValTy(), kernel.App(kernel.Const(opsem.ValChan), v("addr")))),
				cgEvalW(v("lh1"), kernel.App(kernel.Const(opsem.GlobalHeap), v("g")), v("vE"), cgSome(cgValTy(), v("val"))),
				Apps(kernel.Const(opsem.ChanLookupEq), kernel.App(kernel.Const(opsem.GlobalChans), v("g")), v("addr"),
					cgSome(cgChTy(), Apps(kernel.Const(opsem.ChanStateMk), EncodeNat(0), cgBool(false), cgNil(cgChEntryTy()), v("closeVC")))),
				Apps(kernel.Const(opsem.HeapWriteEq), v("lh2"), v("dst"), v("val"), v("lh2'")),
				Apps(kernel.Const(opsem.VCTickEq), v("vc1"), v("t1"), v("vc1t")),
				Apps(kernel.Const(opsem.VCTickEq), v("vc2"), v("t2"), v("vc2t")),
				Apps(kernel.Const(opsem.VCJoinEq), v("vc1t"), v("vc2t"), v("syncVC")),
			}, func(hs []kernel.Term) kernel.Term {
				return handlers[2](v, hs)
			})
		})
		// 3: SysStepSpawn
		out[3] = h.lams([]hBnd{
			{"p", cgProgTy()}, {"before", thListTy}, {"after", thListTy},
			{"tid", cgNatTy()}, {"newTid", cgNatTy()}, {"funcId", cgNatTy()}, {"argEs", cgListTy(cgExprTy())}, {"argVs", cgListTy(cgValTy())},
			{"fn", cgFuncTy()}, {"newH", cgHeapTy()},
			{"s", cgStmtTy()}, {"s'", cgStmtTy()},
			{"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"childVC", cgVCTy()}, {"fs", cgListTy(cgFrTy())},
			{"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"ps'", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())},
		}, func(v func(string) kernel.Term) kernel.Term {
			parent := cgTh(v("tid"), v("s"), cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")))
			allBefore := split(v("before"), parent, v("after"))
			return h.lamPrems([]kernel.Term{
				Apps(kernel.Const(opsem.GoMatch), v("s"), v("funcId"), v("argEs"), v("s'")),
				Apps(kernel.Const(opsem.FuncLookupEq), v("p"), v("funcId"), cgSome(cgFuncTy(), v("fn"))),
				cgEvalLW(v("lh"), v("gh"), v("argEs"), cgSome(cgListTy(cgValTy()), v("argVs"))),
				Apps(kernel.Const(opsem.TidInEq), v("newTid"), allBefore, cgBool(false)),
				Apps(kernel.Const(opsem.BindParamsEq), cgNil(cgProdTy(cgNatTy(), cgValTy())), kernel.App(kernel.Const(opsem.FuncParams), v("fn")), v("argVs"), v("newH")),
				Apps(kernel.Const(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				Apps(kernel.Const(opsem.NoExprListGlobalRace), v("ps"), v("vc'"), v("tid"), v("argEs"), v("ps'")),
				Apps(kernel.Const(opsem.VCTickEq), v("vc'"), v("newTid"), v("childVC")),
			}, func(hs []kernel.Term) kernel.Term {
				return handlers[3](v, hs)
			})
		})
		// 4: SysStepSpawnRace
		out[4] = h.lams([]hBnd{
			{"p", cgProgTy()}, {"before", thListTy}, {"after", thListTy},
			{"tid", cgNatTy()}, {"s", cgStmtTy()}, {"s'", cgStmtTy()}, {"funcId", cgNatTy()}, {"argEs", cgListTy(cgExprTy())},
			{"l", cgLocTy()}, {"g", cgGTy()},
		}, func(v func(string) kernel.Term) kernel.Term {
			return h.lamPrems([]kernel.Term{
				Apps(kernel.Const(opsem.GoMatch), v("s"), v("funcId"), v("argEs"), v("s'")),
				Apps(kernel.Const(opsem.HasExprListGlobalRace), kernel.App(kernel.Const(opsem.GlobalPending), v("g")), kernel.App(kernel.Const(opsem.LocalVC), v("l")), v("tid"), v("argEs")),
			}, func(hs []kernel.Term) kernel.Term {
				return handlers[4](v, hs)
			})
		})
		// 5: SysStepDoneSkip
		out[5] = h.lams([]hBnd{{"p", cgProgTy()}, {"before", thListTy}, {"after", thListTy}, {"tid", cgNatTy()}, {"lh", cgHeapTy()}, {"vc", cgVCTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return handlers[5](v, nil)
		})
		// 6: SysStepDoneReturned
		out[6] = h.lams([]hBnd{{"p", cgProgTy()}, {"before", thListTy}, {"after", thListTy}, {"tid", cgNatTy()}, {"s", cgStmtTy()}, {"l", cgLocTy()}, {"rv", cgValTy()}, {"g", cgGTy()}, {"g'", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lamPrems([]kernel.Term{cgStep(v("p"), v("tid"), cgRunCfg(v("s"), v("l"), v("g")), Apps(kernel.Const(opsem.ConfigReturned), v("rv"), v("g'")))}, func(hs []kernel.Term) kernel.Term {
				return handlers[6](v, hs)
			})
		})
		// 7: SysStepPanicked
		out[7] = h.lams([]hBnd{{"p", cgProgTy()}, {"before", thListTy}, {"after", thListTy}, {"tid", cgNatTy()}, {"s", cgStmtTy()}, {"l", cgLocTy()}, {"pv", cgValTy()}, {"g", cgGTy()}, {"g'", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lamPrems([]kernel.Term{cgStep(v("p"), v("tid"), cgRunCfg(v("s"), v("l"), v("g")), Apps(kernel.Const(opsem.ConfigPanicked), v("pv"), v("g'")))}, func(hs []kernel.Term) kernel.Term {
				return handlers[7](v, hs)
			})
		})
		// 8: SysStepTerminate
		out[8] = h.lams([]hBnd{{"p", cgProgTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return handlers[8](v, nil)
		})
		_ = mot
		return out
	}

	// sysStep_term : ∀ p g c2, SysStep p (terminated g) c2 -> False
	e.def(e.prefix+"sysStep_term",
		h.pis([]hBnd{{"p", cgProgTy()}, {"g", cgGTy()}, {"c2", cgSysCfgTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(cgSysStep(v("p"), kernel.App(kernel.Const(opsem.SysConfigTerminated), v("g")), v("c2")), MkFalse())
		}),
		h.lams([]hBnd{{"p", cgProgTy()}, {"g", cgGTy()}, {"c2", cgSysCfgTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("hss", cgSysStep(v("p"), kernel.App(kernel.Const(opsem.SysConfigTerminated), v("g")), v("c2")), func(hss kernel.Term) kernel.Term {
				isRun := func(c1 kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.SysConfigRec, LevelOne),
						h.lam("_", cgSysCfgTy(), func(kernel.Term) kernel.Term { return PropSort }),
						h.lam("_", cgSysStTy(), func(kernel.Term) kernel.Term { return MkTrue() }),
						MkFalse(),
						h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return MkFalse() }),
						h.lam("_", cgValTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return MkFalse() }) }),
						c1)
				}
				mot := h.lams([]hBnd{{"p0", cgProgTy()}, {"c1", cgSysCfgTy()}, {"c20", cgSysCfgTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("_", cgSysStep(w("p0"), w("c1"), w("c20")), func(kernel.Term) kernel.Term { return isRun(w("c1")) })
				})
				ti := func(func(string) kernel.Term, []kernel.Term) kernel.Term { return MkTrueIntro() }
				ms := mkAllMinors(nil, [9]func(func(string) kernel.Term, []kernel.Term) kernel.Term{ti, ti, ti, ti, ti, ti, ti, ti, ti})
				return sysStepRec(mot, ms[0], ms[1], ms[2], ms[3], ms[4], ms[5], ms[6], ms[7], ms[8],
					v("p"), kernel.App(kernel.Const(opsem.SysConfigTerminated), v("g")), v("c2"), hss)
			})
		}))

	// sysStep_empty : ∀ p g c2, SysStep p (running (mk [] g)) c2 -> c2 = terminated g
	e.def(e.prefix+"sysStep_empty",
		h.pis([]hBnd{{"p", cgProgTy()}, {"g", cgGTy()}, {"c2", cgSysCfgTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(cgSysStep(v("p"), cgSysRun(cgNil(cgThTy()), v("g")), v("c2")),
				h.eq(cgSysCfgTy(), v("c2"), kernel.App(kernel.Const(opsem.SysConfigTerminated), v("g"))))
		}),
		h.lams([]hBnd{{"p", cgProgTy()}, {"g", cgGTy()}, {"c2", cgSysCfgTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("hss", cgSysStep(v("p"), cgSysRun(cgNil(cgThTy()), v("g")), v("c2")), func(hss kernel.Term) kernel.Term {
				motFn := func(c1, c2 kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.SysConfigRec, LevelOne),
						h.lam("_", cgSysCfgTy(), func(kernel.Term) kernel.Term { return PropSort }),
						h.lam("st", cgSysStTy(), func(st kernel.Term) kernel.Term {
							return Apps(kernel.Const(opsem.SysStateRec, LevelOne),
								h.lam("_", cgSysStTy(), func(kernel.Term) kernel.Term { return PropSort }),
								h.lam("ths", thListTy, func(ths kernel.Term) kernel.Term {
									return h.lam("gg", cgGTy(), func(gg kernel.Term) kernel.Term {
										return h.arr(h.eq(thListTy, ths, cgNil(cgThTy())), h.eq(cgSysCfgTy(), c2, kernel.App(kernel.Const(opsem.SysConfigTerminated), gg)))
									})
								}), st)
						}),
						MkTrue(),
						h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return MkTrue() }),
						h.lam("_", cgValTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return MkTrue() }) }),
						c1)
				}
				mot := h.lams([]hBnd{{"p0", cgProgTy()}, {"c1", cgSysCfgTy()}, {"c20", cgSysCfgTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("_", cgSysStep(w("p0"), w("c1"), w("c20")), func(kernel.Term) kernel.Term { return motFn(w("c1"), w("c20")) })
				})
				splitFail := func(thFn func(func(string) kernel.Term) kernel.Term, c2Fn func(func(string) kernel.Term) kernel.Term, gFn func(func(string) kernel.Term) kernel.Term) func(func(string) kernel.Term, []kernel.Term) kernel.Term {
					return func(w func(string) kernel.Term, _ []kernel.Term) kernel.Term {
						th := thFn(w)
						lhs := Apps(kernel.Const(opsem.ListAppend), cgThTy(), w("before"), cgCons(cgThTy(), th, w("after")))
						return h.lam("hq", h.eq(thListTy, lhs, cgNil(cgThTy())), func(hq kernel.Term) kernel.Term {
							return h.falseRec(h.eq(cgSysCfgTy(), c2Fn(w), kernel.App(kernel.Const(opsem.SysConfigTerminated), gFn(w))),
								Apps(e.c("split_empty"), w("before"), th, w("after"), hq))
						})
					}
				}
				ms := mkAllMinors(nil, [9]func(func(string) kernel.Term, []kernel.Term) kernel.Term{
					splitFail(
						func(w func(string) kernel.Term) kernel.Term { return cgTh(w("tid"), w("s"), w("l")) },
						func(w func(string) kernel.Term) kernel.Term {
							return cgSysRun(Apps(kernel.Const(opsem.ListAppend), cgThTy(), w("before"), cgCons(cgThTy(), cgTh(w("tid"), w("s'"), w("l'")), w("after"))), w("g'"))
						},
						func(w func(string) kernel.Term) kernel.Term { return w("g") }),
					splitFail(
						func(w func(string) kernel.Term) kernel.Term { return cgTh(w("tid"), w("s"), w("l")) },
						func(func(string) kernel.Term) kernel.Term { return kernel.Const(opsem.SysConfigUB) },
						func(w func(string) kernel.Term) kernel.Term { return w("g") }),
					func(w func(string) kernel.Term, _ []kernel.Term) kernel.Term {
						th1 := cgTh(w("t1"), w("s1"), cgLoc(w("lh1"), w("ds1"), w("pan1"), w("vc1"), w("fs1")))
						th2 := cgTh(w("t2"), w("s2"), cgLoc(w("lh2"), w("ds2"), w("pan2"), w("vc2"), w("fs2")))
						th1n := cgTh(w("t1"), w("s1'"), cgLoc(w("lh1"), w("ds1"), w("pan1"), w("syncVC"), w("fs1")))
						th2n := cgTh(w("t2"), w("s2'"), cgLoc(w("lh2'"), w("ds2"), w("pan2"), w("syncVC"), w("fs2")))
						return h.lam("hq", h.eq(thListTy, cgCons(cgThTy(), th1, cgCons(cgThTy(), th2, w("rest"))), cgNil(cgThTy())), func(hq kernel.Term) kernel.Term {
							return h.falseRec(h.eq(cgSysCfgTy(), cgSysRun(cgCons(cgThTy(), th1n, cgCons(cgThTy(), th2n, w("rest"))), w("g")), kernel.App(kernel.Const(opsem.SysConfigTerminated), w("g"))),
								Apps(e.c("split_empty"), cgNil(cgThTy()), th1, cgCons(cgThTy(), th2, w("rest")), hq))
						})
					},
					splitFail(
						func(w func(string) kernel.Term) kernel.Term {
							return cgTh(w("tid"), w("s"), cgLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs")))
						},
						func(w func(string) kernel.Term) kernel.Term {
							parentN := cgTh(w("tid"), w("s'"), cgLoc(w("lh"), w("ds"), w("pan"), w("vc'"), w("fs")))
							child := cgTh(w("newTid"), kernel.App(kernel.Const(opsem.FuncBody), w("fn")), cgLoc(w("newH"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), w("childVC"), cgNil(cgFrTy())))
							return cgSysRun(Apps(kernel.Const(opsem.ListAppend), cgThTy(), w("before"), cgCons(cgThTy(), parentN, cgCons(cgThTy(), child, w("after")))),
								cgGlob(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs")))
						},
						func(w func(string) kernel.Term) kernel.Term {
							return cgGlob(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs"))
						}),
					splitFail(
						func(w func(string) kernel.Term) kernel.Term { return cgTh(w("tid"), w("s"), w("l")) },
						func(func(string) kernel.Term) kernel.Term { return kernel.Const(opsem.SysConfigUB) },
						func(w func(string) kernel.Term) kernel.Term { return w("g") }),
					splitFail(
						func(w func(string) kernel.Term) kernel.Term {
							return cgTh(w("tid"), kernel.Const(opsem.StmtSkip), cgLoc(w("lh"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), w("vc"), cgNil(cgFrTy())))
						},
						func(w func(string) kernel.Term) kernel.Term {
							return cgSysRun(Apps(kernel.Const(opsem.ListAppend), cgThTy(), w("before"), w("after")), w("g"))
						},
						func(w func(string) kernel.Term) kernel.Term { return w("g") }),
					splitFail(
						func(w func(string) kernel.Term) kernel.Term { return cgTh(w("tid"), w("s"), w("l")) },
						func(w func(string) kernel.Term) kernel.Term {
							return cgSysRun(Apps(kernel.Const(opsem.ListAppend), cgThTy(), w("before"), w("after")), w("g'"))
						},
						func(w func(string) kernel.Term) kernel.Term { return w("g") }),
					splitFail(
						func(w func(string) kernel.Term) kernel.Term { return cgTh(w("tid"), w("s"), w("l")) },
						func(w func(string) kernel.Term) kernel.Term {
							return Apps(kernel.Const(opsem.SysConfigPanicked), w("pv"), w("g'"))
						},
						func(w func(string) kernel.Term) kernel.Term { return w("g") }),
					func(w func(string) kernel.Term, _ []kernel.Term) kernel.Term {
						return h.lam("_", h.eq(thListTy, cgNil(cgThTy()), cgNil(cgThTy())), func(kernel.Term) kernel.Term {
							return h.refl(cgSysCfgTy(), kernel.App(kernel.Const(opsem.SysConfigTerminated), w("g")))
						})
					},
				})
				return kernel.App(
					sysStepRec(mot, ms[0], ms[1], ms[2], ms[3], ms[4], ms[5], ms[6], ms[7], ms[8],
						v("p"), cgSysRun(cgNil(cgThTy()), v("g")), v("c2"), hss),
					h.refl(thListTy, cgNil(cgThTy())))
			})
		}))

	// sysStep_single :
	//   ∀ p tid s l g c2 (R : SysConfig -> Prop),
	//     NoGoStmt s ->
	//     (∀ s' l' g', Step p tid (running s l g) (running s' l' g') -> R (SysConfig.running (mk [th tid s' l'] g'))) ->
	//     (Step p tid (running s l g) Config.ub -> R SysConfig.ub) ->
	//     (s = skip -> l = mk (LocalState.locals l) [] panicNone (LocalState.vc l) [] -> R (SysConfig.running (mk [] g))) ->
	//     (∀ rv g', Step p tid (running s l g) (returned rv g') -> R (SysConfig.running (mk [] g'))) ->
	//     (∀ pv g', Step p tid (running s l g) (panicked pv g') -> R (SysConfig.panicked pv g')) ->
	//     SysStep p (SysConfig.running (mk [th tid s l] g)) c2 -> R c2
	sysPredTy := h.arr(cgSysCfgTy(), PropSort)
	e.def(e.prefix+"sysStep_single",
		h.pis([]hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"s", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}, {"c2", cgSysCfgTy()}, {"R", sysPredTy}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arrs(
				kernel.App(e.c("NoGoStmt"), v("s")),
				h.pis([]hBnd{{"s'", cgStmtTy()}, {"l'", cgLocTy()}, {"g'", cgGTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.arr(cgStep(v("p"), v("tid"), cgRunCfg(v("s"), v("l"), v("g")), cgRunCfg(w("s'"), w("l'"), w("g'"))),
						kernel.App(v("R"), cgSysRun(cgList(cgThTy(), cgTh(v("tid"), w("s'"), w("l'"))), w("g'"))))
				}),
				h.arr(cgStep(v("p"), v("tid"), cgRunCfg(v("s"), v("l"), v("g")), kernel.Const(opsem.ConfigUB)),
					kernel.App(v("R"), kernel.Const(opsem.SysConfigUB))),
				h.pis([]hBnd{{"lh", cgHeapTy()}, {"vc", cgVCTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.arr(h.eq(cgThTy(), cgTh(v("tid"), kernel.Const(opsem.StmtSkip), cgLoc(w("lh"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), w("vc"), cgNil(cgFrTy()))), cgTh(v("tid"), v("s"), v("l"))),
						kernel.App(v("R"), cgSysRun(cgNil(cgThTy()), v("g"))))
				}),
				h.pis([]hBnd{{"rv", cgValTy()}, {"g'", cgGTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.arr(cgStep(v("p"), v("tid"), cgRunCfg(v("s"), v("l"), v("g")), Apps(kernel.Const(opsem.ConfigReturned), w("rv"), w("g'"))),
						kernel.App(v("R"), cgSysRun(cgNil(cgThTy()), w("g'"))))
				}),
				h.pis([]hBnd{{"pv", cgValTy()}, {"g'", cgGTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.arr(cgStep(v("p"), v("tid"), cgRunCfg(v("s"), v("l"), v("g")), Apps(kernel.Const(opsem.ConfigPanicked), w("pv"), w("g'"))),
						kernel.App(v("R"), Apps(kernel.Const(opsem.SysConfigPanicked), w("pv"), w("g'"))))
				}),
				cgSysStep(v("p"), cgSysRun(cgList(cgThTy(), cgTh(v("tid"), v("s"), v("l"))), v("g")), v("c2")),
				kernel.App(v("R"), v("c2")),
			)
		}),
		h.lams([]hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"s", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}, {"c2", cgSysCfgTy()}, {"R", sysPredTy}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lamPrems([]kernel.Term{
				kernel.App(e.c("NoGoStmt"), v("s")),
				h.pis([]hBnd{{"s'", cgStmtTy()}, {"l'", cgLocTy()}, {"g'", cgGTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.arr(cgStep(v("p"), v("tid"), cgRunCfg(v("s"), v("l"), v("g")), cgRunCfg(w("s'"), w("l'"), w("g'"))),
						kernel.App(v("R"), cgSysRun(cgList(cgThTy(), cgTh(v("tid"), w("s'"), w("l'"))), w("g'"))))
				}),
				h.arr(cgStep(v("p"), v("tid"), cgRunCfg(v("s"), v("l"), v("g")), kernel.Const(opsem.ConfigUB)),
					kernel.App(v("R"), kernel.Const(opsem.SysConfigUB))),
				h.pis([]hBnd{{"lh", cgHeapTy()}, {"vc", cgVCTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.arr(h.eq(cgThTy(), cgTh(v("tid"), kernel.Const(opsem.StmtSkip), cgLoc(w("lh"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), w("vc"), cgNil(cgFrTy()))), cgTh(v("tid"), v("s"), v("l"))),
						kernel.App(v("R"), cgSysRun(cgNil(cgThTy()), v("g"))))
				}),
				h.pis([]hBnd{{"rv", cgValTy()}, {"g'", cgGTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.arr(cgStep(v("p"), v("tid"), cgRunCfg(v("s"), v("l"), v("g")), Apps(kernel.Const(opsem.ConfigReturned), w("rv"), w("g'"))),
						kernel.App(v("R"), cgSysRun(cgNil(cgThTy()), w("g'"))))
				}),
				h.pis([]hBnd{{"pv", cgValTy()}, {"g'", cgGTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.arr(cgStep(v("p"), v("tid"), cgRunCfg(v("s"), v("l"), v("g")), Apps(kernel.Const(opsem.ConfigPanicked), w("pv"), w("g'"))),
						kernel.App(v("R"), Apps(kernel.Const(opsem.SysConfigPanicked), w("pv"), w("g'"))))
				}),
				cgSysStep(v("p"), cgSysRun(cgList(cgThTy(), cgTh(v("tid"), v("s"), v("l"))), v("g")), v("c2")),
			}, func(topH []kernel.Term) kernel.Term {
				hNoGo, hTh, hUB, hSkip, hRet, hPan, hss := topH[0], topH[1], topH[2], topH[3], topH[4], topH[5], topH[6]
				targetTh := cgTh(v("tid"), v("s"), v("l"))
				// Motive: if c1 = running (mk ths gg), then p0 = p -> ths = [targetTh] -> gg = g -> R c20
				motFn := func(p0, c1, c20 kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.SysConfigRec, LevelOne),
						h.lam("_", cgSysCfgTy(), func(kernel.Term) kernel.Term { return PropSort }),
						h.lam("st", cgSysStTy(), func(st kernel.Term) kernel.Term {
							return Apps(kernel.Const(opsem.SysStateRec, LevelOne),
								h.lam("_", cgSysStTy(), func(kernel.Term) kernel.Term { return PropSort }),
								h.lam("ths", thListTy, func(ths kernel.Term) kernel.Term {
									return h.lam("gg", cgGTy(), func(gg kernel.Term) kernel.Term {
										return h.arrs(h.eq(cgProgTy(), p0, v("p")), h.eq(thListTy, ths, cgList(cgThTy(), targetTh)), h.eq(cgGTy(), gg, v("g")), kernel.App(v("R"), c20))
									})
								}), st)
						}),
						MkTrue(),
						h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return MkTrue() }),
						h.lam("_", cgValTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return MkTrue() }) }),
						c1)
				}
				mot := h.lams([]hBnd{{"p0", cgProgTy()}, {"c1", cgSysCfgTy()}, {"c20", cgSysCfgTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.lam("_", cgSysStep(w("p0"), w("c1"), w("c20")), func(kernel.Term) kernel.Term { return motFn(w("p0"), w("c1"), w("c20")) })
				})

				// Thread projections for rewriting tid/s/l from eq (th tid0 s0 l0) (th tid s l)
				thTid := h.lam("t", cgThTy(), func(t kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.ThreadStateRec, LevelOne),
						h.lam("_", cgThTy(), func(kernel.Term) kernel.Term { return cgNatTy() }),
						h.lam("a", cgNatTy(), func(a kernel.Term) kernel.Term {
							return h.lam("_", cgStmtTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgLocTy(), func(kernel.Term) kernel.Term { return a }) })
						}), t)
				})
				thStmt := h.lam("t", cgThTy(), func(t kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.ThreadStateRec, LevelOne),
						h.lam("_", cgThTy(), func(kernel.Term) kernel.Term { return cgStmtTy() }),
						h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term {
							return h.lam("a", cgStmtTy(), func(a kernel.Term) kernel.Term { return h.lam("_", cgLocTy(), func(kernel.Term) kernel.Term { return a }) })
						}), t)
				})
				thLoc := h.lam("t", cgThTy(), func(t kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.ThreadStateRec, LevelOne),
						h.lam("_", cgThTy(), func(kernel.Term) kernel.Term { return cgLocTy() }),
						h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term {
							return h.lam("_", cgStmtTy(), func(kernel.Term) kernel.Term { return h.lam("a", cgLocTy(), func(a kernel.Term) kernel.Term { return a }) })
						}), t)
				})

				rewriteStep := func(p0, tid0, s0, l0, g0, c2Step, hst, hp, hthEq, hg kernel.Term) kernel.Term {
					hTid := h.congrArg(cgThTy(), cgNatTy(), thTid, cgTh(tid0, s0, l0), targetTh, hthEq)
					hS := h.congrArg(cgThTy(), cgStmtTy(), thStmt, cgTh(tid0, s0, l0), targetTh, hthEq)
					hL := h.congrArg(cgThTy(), cgLocTy(), thLoc, cgTh(tid0, s0, l0), targetTh, hthEq)
					st1 := h.eqSubst(cgProgTy(), h.lam("x", cgProgTy(), func(x kernel.Term) kernel.Term { return cgStep(x, tid0, cgRunCfg(s0, l0, g0), c2Step) }), p0, v("p"), hp, hst)
					st2 := h.eqSubst(cgNatTy(), h.lam("x", cgNatTy(), func(x kernel.Term) kernel.Term { return cgStep(v("p"), x, cgRunCfg(s0, l0, g0), c2Step) }), tid0, v("tid"), hTid, st1)
					st3 := h.eqSubst(cgStmtTy(), h.lam("x", cgStmtTy(), func(x kernel.Term) kernel.Term { return cgStep(v("p"), v("tid"), cgRunCfg(x, l0, g0), c2Step) }), s0, v("s"), hS, st2)
					st4 := h.eqSubst(cgLocTy(), h.lam("x", cgLocTy(), func(x kernel.Term) kernel.Term { return cgStep(v("p"), v("tid"), cgRunCfg(v("s"), x, g0), c2Step) }), l0, v("l"), hL, st3)
					return h.eqSubst(cgGTy(), h.lam("x", cgGTy(), func(x kernel.Term) kernel.Term { return cgStep(v("p"), v("tid"), cgRunCfg(v("s"), v("l"), x), c2Step) }), g0, v("g"), hg, st4)
				}

				unpackSplit := func(before, x, after, hths kernel.Term) (hBef, hThEq, hAft kernel.Term) {
					sp := Apps(e.c("split_single"), before, x, after, targetTh, hths)
					ty1 := h.eq(thListTy, before, cgNil(cgThTy()))
					ty2 := h.eq(cgThTy(), x, targetTh)
					ty3 := h.eq(thListTy, after, cgNil(cgThTy()))
					hBef = h.andL(ty1, MkAnd(ty2, ty3), sp)
					rest := h.andR(ty1, MkAnd(ty2, ty3), sp)
					hThEq = h.andL(ty2, ty3, rest)
					hAft = h.andR(ty2, ty3, rest)
					return
				}

				ms := mkAllMinors(nil, [9]func(func(string) kernel.Term, []kernel.Term) kernel.Term{
					// 0: SysStepThread
					func(w func(string) kernel.Term, hs []kernel.Term) kernel.Term {
						th0 := cgTh(w("tid"), w("s"), w("l"))
						ths0 := Apps(kernel.Const(opsem.ListAppend), cgThTy(), w("before"), cgCons(cgThTy(), th0, w("after")))
						return h.lamPrems([]kernel.Term{h.eq(cgProgTy(), w("p"), v("p")), h.eq(thListTy, ths0, cgList(cgThTy(), targetTh)), h.eq(cgGTy(), w("g"), v("g"))}, func(eqs []kernel.Term) kernel.Term {
							hBef, hThEq, hAft := unpackSplit(w("before"), th0, w("after"), eqs[1])
							hTid := h.congrArg(cgThTy(), cgNatTy(), thTid, th0, targetTh, hThEq)
							stRew := rewriteStep(w("p"), w("tid"), w("s"), w("l"), w("g"), cgRunCfg(w("s'"), w("l'"), w("g'")), hs[0], eqs[0], hThEq, eqs[2])
							res := Apps(hTh, w("s'"), w("l'"), w("g'"), stRew)
							// Rewrite tid -> w("tid"), [] -> before, [] -> after
							r1 := h.eqSubst(cgNatTy(), h.lam("x", cgNatTy(), func(x kernel.Term) kernel.Term {
								return kernel.App(v("R"), cgSysRun(cgList(cgThTy(), cgTh(x, w("s'"), w("l'"))), w("g'")))
							}), v("tid"), w("tid"), h.eqSymm(cgNatTy(), w("tid"), v("tid"), hTid), res)
							r2 := h.eqSubst(thListTy, h.lam("b", thListTy, func(b kernel.Term) kernel.Term {
								return kernel.App(v("R"), cgSysRun(Apps(kernel.Const(opsem.ListAppend), cgThTy(), b, cgList(cgThTy(), cgTh(w("tid"), w("s'"), w("l'")))), w("g'")))
							}), cgNil(cgThTy()), w("before"), h.eqSymm(thListTy, w("before"), cgNil(cgThTy()), hBef), r1)
							return h.eqSubst(thListTy, h.lam("a", thListTy, func(a kernel.Term) kernel.Term {
								return kernel.App(v("R"), cgSysRun(Apps(kernel.Const(opsem.ListAppend), cgThTy(), w("before"), cgCons(cgThTy(), cgTh(w("tid"), w("s'"), w("l'")), a)), w("g'")))
							}), cgNil(cgThTy()), w("after"), h.eqSymm(thListTy, w("after"), cgNil(cgThTy()), hAft), r2)
						})
					},
					// 1: SysStepUB
					func(w func(string) kernel.Term, hs []kernel.Term) kernel.Term {
						th0 := cgTh(w("tid"), w("s"), w("l"))
						ths0 := Apps(kernel.Const(opsem.ListAppend), cgThTy(), w("before"), cgCons(cgThTy(), th0, w("after")))
						return h.lamPrems([]kernel.Term{h.eq(cgProgTy(), w("p"), v("p")), h.eq(thListTy, ths0, cgList(cgThTy(), targetTh)), h.eq(cgGTy(), w("g"), v("g"))}, func(eqs []kernel.Term) kernel.Term {
							_, hThEq, _ := unpackSplit(w("before"), th0, w("after"), eqs[1])
							stRew := rewriteStep(w("p"), w("tid"), w("s"), w("l"), w("g"), kernel.Const(opsem.ConfigUB), hs[0], eqs[0], hThEq, eqs[2])
							return kernel.App(hUB, stRew)
						})
					},
					// 2: SysStepRendezvous (impossible: 2 threads != 1 thread)
					func(w func(string) kernel.Term, _ []kernel.Term) kernel.Term {
						th1 := cgTh(w("t1"), w("s1"), cgLoc(w("lh1"), w("ds1"), w("pan1"), w("vc1"), w("fs1")))
						th2 := cgTh(w("t2"), w("s2"), cgLoc(w("lh2"), w("ds2"), w("pan2"), w("vc2"), w("fs2")))
						th1n := cgTh(w("t1"), w("s1'"), cgLoc(w("lh1"), w("ds1"), w("pan1"), w("syncVC"), w("fs1")))
						th2n := cgTh(w("t2"), w("s2'"), cgLoc(w("lh2'"), w("ds2"), w("pan2"), w("syncVC"), w("fs2")))
						return h.lamPrems([]kernel.Term{h.eq(cgProgTy(), w("p"), v("p")), h.eq(thListTy, cgCons(cgThTy(), th1, cgCons(cgThTy(), th2, w("rest"))), cgList(cgThTy(), targetTh)), h.eq(cgGTy(), w("g"), v("g"))}, func(eqs []kernel.Term) kernel.Term {
							return h.falseRec(kernel.App(v("R"), cgSysRun(cgCons(cgThTy(), th1n, cgCons(cgThTy(), th2n, w("rest"))), w("g"))),
								Apps(e.c("thList_two_ne_one"), th1, th2, w("rest"), targetTh, eqs[1]))
						})
					},
					// 3: SysStepSpawn (impossible: NoGoStmt s)
					func(w func(string) kernel.Term, hs []kernel.Term) kernel.Term {
						th0 := cgTh(w("tid"), w("s"), cgLoc(w("lh"), w("ds"), w("pan"), w("vc"), w("fs")))
						ths0 := Apps(kernel.Const(opsem.ListAppend), cgThTy(), w("before"), cgCons(cgThTy(), th0, w("after")))
						g0 := cgGlob(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs"))
						parentN := cgTh(w("tid"), w("s'"), cgLoc(w("lh"), w("ds"), w("pan"), w("vc'"), w("fs")))
						child := cgTh(w("newTid"), kernel.App(kernel.Const(opsem.FuncBody), w("fn")), cgLoc(w("newH"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), w("childVC"), cgNil(cgFrTy())))
						c2Sp := cgSysRun(Apps(kernel.Const(opsem.ListAppend), cgThTy(), w("before"), cgCons(cgThTy(), parentN, cgCons(cgThTy(), child, w("after")))),
							cgGlob(w("gh"), w("ms"), w("cs"), w("av"), w("ps'"), w("na"), w("obs")))
						return h.lamPrems([]kernel.Term{h.eq(cgProgTy(), w("p"), v("p")), h.eq(thListTy, ths0, cgList(cgThTy(), targetTh)), h.eq(cgGTy(), g0, v("g"))}, func(eqs []kernel.Term) kernel.Term {
							_, hThEq, _ := unpackSplit(w("before"), th0, w("after"), eqs[1])
							hS := h.congrArg(cgThTy(), cgStmtTy(), thStmt, th0, targetTh, hThEq)
							hNoGo0 := h.eqSubst(cgStmtTy(), e.c("NoGoStmt"), v("s"), w("s"), h.eqSymm(cgStmtTy(), w("s"), v("s"), hS), hNoGo)
							return h.falseRec(kernel.App(v("R"), c2Sp), Apps(e.c("goMatch_false"), w("s"), w("funcId"), w("argEs"), w("s'"), hs[0], hNoGo0))
						})
					},
					// 4: SysStepSpawnRace (impossible: NoGoStmt s)
					func(w func(string) kernel.Term, hs []kernel.Term) kernel.Term {
						th0 := cgTh(w("tid"), w("s"), w("l"))
						ths0 := Apps(kernel.Const(opsem.ListAppend), cgThTy(), w("before"), cgCons(cgThTy(), th0, w("after")))
						return h.lamPrems([]kernel.Term{h.eq(cgProgTy(), w("p"), v("p")), h.eq(thListTy, ths0, cgList(cgThTy(), targetTh)), h.eq(cgGTy(), w("g"), v("g"))}, func(eqs []kernel.Term) kernel.Term {
							_, hThEq, _ := unpackSplit(w("before"), th0, w("after"), eqs[1])
							hS := h.congrArg(cgThTy(), cgStmtTy(), thStmt, th0, targetTh, hThEq)
							hNoGo0 := h.eqSubst(cgStmtTy(), e.c("NoGoStmt"), v("s"), w("s"), h.eqSymm(cgStmtTy(), w("s"), v("s"), hS), hNoGo)
							return h.falseRec(kernel.App(v("R"), kernel.Const(opsem.SysConfigUB)), Apps(e.c("goMatch_false"), w("s"), w("funcId"), w("argEs"), w("s'"), hs[0], hNoGo0))
						})
					},
					// 5: SysStepDoneSkip
					func(w func(string) kernel.Term, _ []kernel.Term) kernel.Term {
						th0 := cgTh(w("tid"), kernel.Const(opsem.StmtSkip), cgLoc(w("lh"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), w("vc"), cgNil(cgFrTy())))
						ths0 := Apps(kernel.Const(opsem.ListAppend), cgThTy(), w("before"), cgCons(cgThTy(), th0, w("after")))
						return h.lamPrems([]kernel.Term{h.eq(cgProgTy(), w("p"), v("p")), h.eq(thListTy, ths0, cgList(cgThTy(), targetTh)), h.eq(cgGTy(), w("g"), v("g"))}, func(eqs []kernel.Term) kernel.Term {
							hBef, hThEq, hAft := unpackSplit(w("before"), th0, w("after"), eqs[1])
							hTid := h.congrArg(cgThTy(), cgNatTy(), thTid, th0, targetTh, hThEq)
							hThEq2 := h.eqSubst(cgNatTy(), h.lam("x", cgNatTy(), func(x kernel.Term) kernel.Term {
								return h.eq(cgThTy(), cgTh(x, kernel.Const(opsem.StmtSkip), cgLoc(w("lh"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), w("vc"), cgNil(cgFrTy()))), targetTh)
							}), w("tid"), v("tid"), hTid, hThEq)
							res := Apps(hSkip, w("lh"), w("vc"), hThEq2)
							r1 := h.eqSubst(cgGTy(), h.lam("gg", cgGTy(), func(gg kernel.Term) kernel.Term { return kernel.App(v("R"), cgSysRun(cgNil(cgThTy()), gg)) }), v("g"), w("g"), h.eqSymm(cgGTy(), w("g"), v("g"), eqs[2]), res)
							r2 := h.eqSubst(thListTy, h.lam("b", thListTy, func(b kernel.Term) kernel.Term {
								return kernel.App(v("R"), cgSysRun(Apps(kernel.Const(opsem.ListAppend), cgThTy(), b, cgNil(cgThTy())), w("g")))
							}), cgNil(cgThTy()), w("before"), h.eqSymm(thListTy, w("before"), cgNil(cgThTy()), hBef), r1)
							return h.eqSubst(thListTy, h.lam("a", thListTy, func(a kernel.Term) kernel.Term {
								return kernel.App(v("R"), cgSysRun(Apps(kernel.Const(opsem.ListAppend), cgThTy(), w("before"), a), w("g")))
							}), cgNil(cgThTy()), w("after"), h.eqSymm(thListTy, w("after"), cgNil(cgThTy()), hAft), r2)
						})
					},
					// 6: SysStepDoneReturned
					func(w func(string) kernel.Term, hs []kernel.Term) kernel.Term {
						th0 := cgTh(w("tid"), w("s"), w("l"))
						ths0 := Apps(kernel.Const(opsem.ListAppend), cgThTy(), w("before"), cgCons(cgThTy(), th0, w("after")))
						return h.lamPrems([]kernel.Term{h.eq(cgProgTy(), w("p"), v("p")), h.eq(thListTy, ths0, cgList(cgThTy(), targetTh)), h.eq(cgGTy(), w("g"), v("g"))}, func(eqs []kernel.Term) kernel.Term {
							hBef, hThEq, hAft := unpackSplit(w("before"), th0, w("after"), eqs[1])
							stRew := rewriteStep(w("p"), w("tid"), w("s"), w("l"), w("g"), Apps(kernel.Const(opsem.ConfigReturned), w("rv"), w("g'")), hs[0], eqs[0], hThEq, eqs[2])
							res := Apps(hRet, w("rv"), w("g'"), stRew)
							r1 := h.eqSubst(thListTy, h.lam("b", thListTy, func(b kernel.Term) kernel.Term {
								return kernel.App(v("R"), cgSysRun(Apps(kernel.Const(opsem.ListAppend), cgThTy(), b, cgNil(cgThTy())), w("g'")))
							}), cgNil(cgThTy()), w("before"), h.eqSymm(thListTy, w("before"), cgNil(cgThTy()), hBef), res)
							return h.eqSubst(thListTy, h.lam("a", thListTy, func(a kernel.Term) kernel.Term {
								return kernel.App(v("R"), cgSysRun(Apps(kernel.Const(opsem.ListAppend), cgThTy(), w("before"), a), w("g'")))
							}), cgNil(cgThTy()), w("after"), h.eqSymm(thListTy, w("after"), cgNil(cgThTy()), hAft), r1)
						})
					},
					// 7: SysStepPanicked
					func(w func(string) kernel.Term, hs []kernel.Term) kernel.Term {
						th0 := cgTh(w("tid"), w("s"), w("l"))
						ths0 := Apps(kernel.Const(opsem.ListAppend), cgThTy(), w("before"), cgCons(cgThTy(), th0, w("after")))
						return h.lamPrems([]kernel.Term{h.eq(cgProgTy(), w("p"), v("p")), h.eq(thListTy, ths0, cgList(cgThTy(), targetTh)), h.eq(cgGTy(), w("g"), v("g"))}, func(eqs []kernel.Term) kernel.Term {
							_, hThEq, _ := unpackSplit(w("before"), th0, w("after"), eqs[1])
							stRew := rewriteStep(w("p"), w("tid"), w("s"), w("l"), w("g"), Apps(kernel.Const(opsem.ConfigPanicked), w("pv"), w("g'")), hs[0], eqs[0], hThEq, eqs[2])
							return Apps(hPan, w("pv"), w("g'"), stRew)
						})
					},
					// 8: SysStepTerminate (impossible: [] != [targetTh])
					func(w func(string) kernel.Term, _ []kernel.Term) kernel.Term {
						return h.lamPrems([]kernel.Term{h.eq(cgProgTy(), w("p"), v("p")), h.eq(thListTy, cgNil(cgThTy()), cgList(cgThTy(), targetTh)), h.eq(cgGTy(), w("g"), v("g"))}, func(eqs []kernel.Term) kernel.Term {
							return h.falseRec(kernel.App(v("R"), kernel.App(kernel.Const(opsem.SysConfigTerminated), w("g"))),
								Apps(e.c("split_empty"), cgNil(cgThTy()), targetTh, cgNil(cgThTy()), h.eqSymm(thListTy, cgNil(cgThTy()), cgList(cgThTy(), targetTh), eqs[1])))
						})
					},
				})
				return Apps(
					sysStepRec(mot, ms[0], ms[1], ms[2], ms[3], ms[4], ms[5], ms[6], ms[7], ms[8],
						v("p"), cgSysRun(cgList(cgThTy(), targetTh), v("g")), v("c2"), hss),
					h.refl(cgProgTy(), v("p")), h.refl(thListTy, cgList(cgThTy(), targetTh)), h.refl(cgGTy(), v("g")))
			})
		}))
}
