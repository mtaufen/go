// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package auto

import (
	"fmt"

	"cmd/verify/internal/elab"
	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/live"
	"cmd/verify/internal/logic/opsem"
)

// Helper discriminators added on demand to execSynth.
func (e *execSynth) ensureProveHelpers() {
	if _, ok := e.defs[e.prefix+"cfg_run_inj_s"]; ok {
		return
	}
	h := e.h

	// Config projections: cfg_run_inj_s, cfg_run_inj_l, cfg_run_inj_g, cfg_run_ne_ub, cfg_run_ne_ret, cfg_run_ne_pan
	cfgTag := e.def(e.prefix+"cfgTag", h.arr(cgCfgTy(), cgNatTy()),
		h.lam("c", cgCfgTy(), func(c kernel.Term) kernel.Term {
			return Apps(kernel.Const(opsem.ConfigType+".rec", LevelOne),
				h.lam("_", cgCfgTy(), func(kernel.Term) kernel.Term { return cgNatTy() }),
				h.lam("_", cgStmtTy(), func(kernel.Term) kernel.Term {
					return h.lam("_", cgLocTy(), func(kernel.Term) kernel.Term {
						return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return EncodeNat(0) })
					})
				}),
				EncodeNat(1),
				h.lam("_", cgValTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return EncodeNat(2) }) }),
				h.lam("_", cgValTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return EncodeNat(3) }) }),
				c)
		}))

	e.def(e.prefix+"cfg_run_ne_ub",
		h.pis([]hBnd{{"s", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(h.eq(cgCfgTy(), cgRunCfg(v("s"), v("l"), v("g")), kernel.Const(opsem.ConfigUB)), MkFalse())
		}),
		h.lams([]hBnd{{"s", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			c1 := cgRunCfg(v("s"), v("l"), v("g"))
			return h.lam("hq", h.eq(cgCfgTy(), c1, kernel.Const(opsem.ConfigUB)), func(hq kernel.Term) kernel.Term {
				return kernel.App(e.c("n0_ne_n1"), h.congrArg(cgCfgTy(), cgNatTy(), cfgTag, c1, kernel.Const(opsem.ConfigUB), hq))
			})
		}))

	e.def(e.prefix+"cfg_run_ne_ret",
		h.pis([]hBnd{{"s", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}, {"rv", cgValTy()}, {"g2", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(h.eq(cgCfgTy(), cgRunCfg(v("s"), v("l"), v("g")), Apps(kernel.Const(opsem.ConfigReturned), v("rv"), v("g2"))), MkFalse())
		}),
		h.lams([]hBnd{{"s", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}, {"rv", cgValTy()}, {"g2", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			c1 := cgRunCfg(v("s"), v("l"), v("g"))
			c2 := Apps(kernel.Const(opsem.ConfigReturned), v("rv"), v("g2"))
			return h.lam("hq", h.eq(cgCfgTy(), c1, c2), func(hq kernel.Term) kernel.Term {
				return kernel.App(e.c("n0_ne_n2"), h.congrArg(cgCfgTy(), cgNatTy(), cfgTag, c1, c2, hq))
			})
		}))

	e.def(e.prefix+"cfg_run_ne_pan",
		h.pis([]hBnd{{"s", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}, {"pv", cgValTy()}, {"g2", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(h.eq(cgCfgTy(), cgRunCfg(v("s"), v("l"), v("g")), Apps(kernel.Const(opsem.ConfigPanicked), v("pv"), v("g2"))), MkFalse())
		}),
		h.lams([]hBnd{{"s", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}, {"pv", cgValTy()}, {"g2", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			c1 := cgRunCfg(v("s"), v("l"), v("g"))
			c2 := Apps(kernel.Const(opsem.ConfigPanicked), v("pv"), v("g2"))
			return h.lam("hq", h.eq(cgCfgTy(), c1, c2), func(hq kernel.Term) kernel.Term {
				return kernel.App(e.c("n0_ne_n3"), h.congrArg(cgCfgTy(), cgNatTy(), cfgTag, c1, c2, hq))
			})
		}))

	e.def(e.prefix+"cfg_run_inj_s",
		h.pis([]hBnd{{"s1", cgStmtTy()}, {"l1", cgLocTy()}, {"g1", cgGTy()}, {"s2", cgStmtTy()}, {"l2", cgLocTy()}, {"g2", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(h.eq(cgCfgTy(), cgRunCfg(v("s1"), v("l1"), v("g1")), cgRunCfg(v("s2"), v("l2"), v("g2"))), h.eq(cgStmtTy(), v("s1"), v("s2")))
		}),
		h.lams([]hBnd{{"s1", cgStmtTy()}, {"l1", cgLocTy()}, {"g1", cgGTy()}, {"s2", cgStmtTy()}, {"l2", cgLocTy()}, {"g2", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("hq", h.eq(cgCfgTy(), cgRunCfg(v("s1"), v("l1"), v("g1")), cgRunCfg(v("s2"), v("l2"), v("g2"))), func(hq kernel.Term) kernel.Term {
				proj := h.lam("c", cgCfgTy(), func(c kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.ConfigType+".rec", LevelOne),
						h.lam("_", cgCfgTy(), func(kernel.Term) kernel.Term { return cgStmtTy() }),
						h.lam("s", cgStmtTy(), func(s kernel.Term) kernel.Term {
							return h.lam("_", cgLocTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return s }) })
						}),
						v("s1"),
						h.lam("_", cgValTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return v("s1") }) }),
						h.lam("_", cgValTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return v("s1") }) }),
						c)
				})
				return h.congrArg(cgCfgTy(), cgStmtTy(), proj, cgRunCfg(v("s1"), v("l1"), v("g1")), cgRunCfg(v("s2"), v("l2"), v("g2")), hq)
			})
		}))

	e.def(e.prefix+"cfg_run_inj_l",
		h.pis([]hBnd{{"s1", cgStmtTy()}, {"l1", cgLocTy()}, {"g1", cgGTy()}, {"s2", cgStmtTy()}, {"l2", cgLocTy()}, {"g2", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(h.eq(cgCfgTy(), cgRunCfg(v("s1"), v("l1"), v("g1")), cgRunCfg(v("s2"), v("l2"), v("g2"))), h.eq(cgLocTy(), v("l1"), v("l2")))
		}),
		h.lams([]hBnd{{"s1", cgStmtTy()}, {"l1", cgLocTy()}, {"g1", cgGTy()}, {"s2", cgStmtTy()}, {"l2", cgLocTy()}, {"g2", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("hq", h.eq(cgCfgTy(), cgRunCfg(v("s1"), v("l1"), v("g1")), cgRunCfg(v("s2"), v("l2"), v("g2"))), func(hq kernel.Term) kernel.Term {
				proj := h.lam("c", cgCfgTy(), func(c kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.ConfigType+".rec", LevelOne),
						h.lam("_", cgCfgTy(), func(kernel.Term) kernel.Term { return cgLocTy() }),
						h.lam("_", cgStmtTy(), func(kernel.Term) kernel.Term {
							return h.lam("l", cgLocTy(), func(l kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return l }) })
						}),
						v("l1"),
						h.lam("_", cgValTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return v("l1") }) }),
						h.lam("_", cgValTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return v("l1") }) }),
						c)
				})
				return h.congrArg(cgCfgTy(), cgLocTy(), proj, cgRunCfg(v("s1"), v("l1"), v("g1")), cgRunCfg(v("s2"), v("l2"), v("g2")), hq)
			})
		}))

	e.def(e.prefix+"cfg_run_inj_g",
		h.pis([]hBnd{{"s1", cgStmtTy()}, {"l1", cgLocTy()}, {"g1", cgGTy()}, {"s2", cgStmtTy()}, {"l2", cgLocTy()}, {"g2", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(h.eq(cgCfgTy(), cgRunCfg(v("s1"), v("l1"), v("g1")), cgRunCfg(v("s2"), v("l2"), v("g2"))), h.eq(cgGTy(), v("g1"), v("g2")))
		}),
		h.lams([]hBnd{{"s1", cgStmtTy()}, {"l1", cgLocTy()}, {"g1", cgGTy()}, {"s2", cgStmtTy()}, {"l2", cgLocTy()}, {"g2", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("hq", h.eq(cgCfgTy(), cgRunCfg(v("s1"), v("l1"), v("g1")), cgRunCfg(v("s2"), v("l2"), v("g2"))), func(hq kernel.Term) kernel.Term {
				proj := h.lam("c", cgCfgTy(), func(c kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.ConfigType+".rec", LevelOne),
						h.lam("_", cgCfgTy(), func(kernel.Term) kernel.Term { return cgGTy() }),
						h.lam("_", cgStmtTy(), func(kernel.Term) kernel.Term {
							return h.lam("_", cgLocTy(), func(kernel.Term) kernel.Term { return h.lam("g", cgGTy(), func(g kernel.Term) kernel.Term { return g }) })
						}),
						v("g1"),
						h.lam("_", cgValTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return v("g1") }) }),
						h.lam("_", cgValTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return v("g1") }) }),
						c)
				})
				return h.congrArg(cgCfgTy(), cgGTy(), proj, cgRunCfg(v("s1"), v("l1"), v("g1")), cgRunCfg(v("s2"), v("l2"), v("g2")), hq)
			})
		}))

	// cfg_ret_inj_g
	e.def(e.prefix+"cfg_ret_inj_g",
		h.pis([]hBnd{{"r1", cgValTy()}, {"g1", cgGTy()}, {"r2", cgValTy()}, {"g2", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arr(h.eq(cgCfgTy(), Apps(kernel.Const(opsem.ConfigReturned), v("r1"), v("g1")), Apps(kernel.Const(opsem.ConfigReturned), v("r2"), v("g2"))), h.eq(cgGTy(), v("g1"), v("g2")))
		}),
		h.lams([]hBnd{{"r1", cgValTy()}, {"g1", cgGTy()}, {"r2", cgValTy()}, {"g2", cgGTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("hq", h.eq(cgCfgTy(), Apps(kernel.Const(opsem.ConfigReturned), v("r1"), v("g1")), Apps(kernel.Const(opsem.ConfigReturned), v("r2"), v("g2"))), func(hq kernel.Term) kernel.Term {
				proj := h.lam("c", cgCfgTy(), func(c kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.ConfigType+".rec", LevelOne),
						h.lam("_", cgCfgTy(), func(kernel.Term) kernel.Term { return cgGTy() }),
						h.lam("_", cgStmtTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgLocTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return v("g1") }) }) }),
						v("g1"),
						h.lam("_", cgValTy(), func(kernel.Term) kernel.Term { return h.lam("g", cgGTy(), func(g kernel.Term) kernel.Term { return g }) }),
						h.lam("_", cgValTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return v("g1") }) }),
						c)
				})
				return h.congrArg(cgCfgTy(), cgGTy(), proj, Apps(kernel.Const(opsem.ConfigReturned), v("r1"), v("g1")), Apps(kernel.Const(opsem.ConfigReturned), v("r2"), v("g2")), hq)
			})
		}))

	// stmtTag : Stmt -> Nat (maps each Stmt ctor to its 0..36 index)
	e.def(e.prefix+"stmtTag", h.arr(cgStmtTy(), cgNatTy()),
		h.lam("s", cgStmtTy(), func(s kernel.Term) kernel.Term {
			mk := func(n int, tys ...kernel.Term) kernel.Term {
				cur := EncodeNat(n)
				for i := len(tys) - 1; i >= 0; i-- {
					ty := tys[i]
					c := cur
					cur = h.lam("_", ty, func(kernel.Term) kernel.Term { return c })
				}
				return cur
			}
			args := []kernel.Term{
				h.lam("_", cgStmtTy(), func(kernel.Term) kernel.Term { return cgNatTy() }),
				mk(0),
				mk(1, cgNatTy(), cgTyTy(), cgOptTy(cgExprTy())),
				mk(2, cgExprTy(), cgExprTy()),
				mk(3, cgExprTy()),
				mk(4, cgStmtTy(), cgStmtTy(), cgNatTy(), cgNatTy()),
				mk(5, cgExprTy(), cgStmtTy(), cgStmtTy(), cgNatTy(), cgNatTy()),
				mk(6, cgOptTy(cgExprTy()), cgStmtTy(), cgNatTy()),
				mk(7, cgListTy(cgArmTy())),
				mk(8, cgListTy(cgExprTy())),
				mk(9, cgListTy(cgExprTy())),
				mk(10, cgExprTy(), cgExprTy()),
				mk(11, cgExprTy()),
				mk(12, cgNatTy(), cgListTy(cgExprTy())),
				mk(13, cgNatTy(), cgListTy(cgExprTy())),
				mk(14, cgExprTy()),
				mk(15, cgExprTy()),
				mk(16, cgExprTy()),
				mk(17, cgExprTy()),
				mk(18, cgNatTy(), cgExprTy()),
				mk(19, cgNatTy(), cgNatTy()),
				mk(20, cgNatTy(), cgNatTy(), cgExprTy()),
				mk(21, cgNatTy(), cgNatTy(), cgExprTy(), cgExprTy()),
				mk(22, cgNatTy(), cgStmtTy(), cgNatTy()),
				mk(23, cgNatTy()),
				mk(24, cgExprTy()),
				mk(25, cgListTy(cgExprTy())),
				mk(26, cgListTy(cgNatTy()), cgNatTy(), cgListTy(cgExprTy())),
				mk(27, cgListTy(cgNatTy()), cgStmtTy(), cgNatTy()),
				mk(28, cgOptTy(cgExprTy()), cgStmtTy(), cgStmtTy(), cgNatTy(), cgNatTy()),
				mk(29, cgNatTy(), cgNatTy(), cgExprTy()),
				mk(30, cgNatTy(), cgNatTy()),
				mk(31, cgExprTy(), cgNatTy()),
				mk(32, cgNatTy(), cgExprTy(), cgTyTy()),
				mk(33, cgNatTy(), cgExprTy()),
				mk(34, cgExprTy(), cgExprTy()),
				mk(35, cgNatTy(), cgExprTy(), cgNatTy()),
				mk(36, cgNatTy(), cgExprTy(), cgNatTy(), cgExprTy()),
				s,
			}
			return Apps(kernel.Const(opsem.StmtRec, LevelOne), args...)
		}))

	// stmt_ne_by_tag : ∀ s1 s2, Nat.beq (stmtTag s1) (stmtTag s2) = false -> s1 = s2 -> False
	e.def(e.prefix+"stmt_ne_by_tag",
		h.pis([]hBnd{{"s1", cgStmtTy()}, {"s2", cgStmtTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arrs(
				h.eq(cgBoolTy(), Apps(kernel.Const(opsem.NatBeq), kernel.App(e.c("stmtTag"), v("s1")), kernel.App(e.c("stmtTag"), v("s2"))), cgBool(false)),
				h.eq(cgStmtTy(), v("s1"), v("s2")),
				MkFalse(),
			)
		}),
		h.lams([]hBnd{{"s1", cgStmtTy()}, {"s2", cgStmtTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("hneq", h.eq(cgBoolTy(), Apps(kernel.Const(opsem.NatBeq), kernel.App(e.c("stmtTag"), v("s1")), kernel.App(e.c("stmtTag"), v("s2"))), cgBool(false)), func(hneq kernel.Term) kernel.Term {
				return h.lam("heq", h.eq(cgStmtTy(), v("s1"), v("s2")), func(heq kernel.Term) kernel.Term {
					// Nat.beq (stmtTag s1) (stmtTag s1) = true -> Nat.beq (stmtTag s1) (stmtTag s2) = true
					natBeqRefl := func(n kernel.Term) kernel.Term {
						return Apps(kernel.Const(opsem.NatRec, LevelZero),
							h.lam("k", cgNatTy(), func(k kernel.Term) kernel.Term { return h.eq(cgBoolTy(), Apps(kernel.Const(opsem.NatBeq), k, k), cgBool(true)) }),
							h.refl(cgBoolTy(), cgBool(true)),
							h.lam("k", cgNatTy(), func(k kernel.Term) kernel.Term {
								return h.lam("ih", h.eq(cgBoolTy(), Apps(kernel.Const(opsem.NatBeq), k, k), cgBool(true)), func(ih kernel.Term) kernel.Term { return ih })
							}),
							n)
					}
					hTrue := h.eqTrans(cgBoolTy(), cgBool(true),
						Apps(kernel.Const(opsem.NatBeq), kernel.App(e.c("stmtTag"), v("s1")), kernel.App(e.c("stmtTag"), v("s1"))),
						Apps(kernel.Const(opsem.NatBeq), kernel.App(e.c("stmtTag"), v("s1")), kernel.App(e.c("stmtTag"), v("s2"))),
						h.eqSymm(cgBoolTy(), Apps(kernel.Const(opsem.NatBeq), kernel.App(e.c("stmtTag"), v("s1")), kernel.App(e.c("stmtTag"), v("s1"))), cgBool(true), natBeqRefl(kernel.App(e.c("stmtTag"), v("s1")))),
						h.congrArg(cgStmtTy(), cgBoolTy(),
							h.lam("x", cgStmtTy(), func(x kernel.Term) kernel.Term {
								return Apps(kernel.Const(opsem.NatBeq), kernel.App(e.c("stmtTag"), v("s1")), kernel.App(e.c("stmtTag"), x))
							}),
							v("s1"), v("s2"), heq))
					return kernel.App(e.c("true_ne_false"),
						h.eqTrans(cgBoolTy(), cgBool(true), Apps(kernel.Const(opsem.NatBeq), kernel.App(e.c("stmtTag"), v("s1")), kernel.App(e.c("stmtTag"), v("s2"))), cgBool(false), hTrue, hneq))
				})
			})
		}))

	// obsOf : SysConfig -> List Val
	e.def(e.prefix+"obsOf", h.arr(cgSysCfgTy(), cgListTy(cgValTy())),
		h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term { return h.sysConfigObs(c) }))
}

// proveStmtDet proves:
//   ∀ c2, Step pDef 0 (running s.stmt (encodeLoc s) (encodeGlobWithPS s [])) c2 -> Eq Config c2 expectedC2
// using Auto.Exec.StepInv!
func (e *execSynth) proveStmtDet(pDef kernel.Term, funcs map[int]cgFuncInfo, s *execState, out *stepOutcome) (kernel.Term, error) {
	h := e.h
	ps0 := cgNil(cgAccTy())
	curLoc := e.encodeLoc(s)
	curGlob := e.intern("g", cgGTy(), e.encodeGlobWithPS(s, ps0))
	shd, sargs := AppSpine(s.stmt)
	snm, _ := cgConstName(shd)
	stmtDef := e.intern("st", cgStmtTy(), s.stmt)
	curCfg := e.intern("cfg", cgCfgTy(), cgRunCfg(stmtDef, curLoc, curGlob))

	var expectedC2 kernel.Term
	if out.isRet {
		expectedC2 = e.intern("cfg", cgCfgTy(), Apps(kernel.Const(opsem.ConfigReturned), out.retVal, e.intern("g", cgGTy(), e.encodeGlobWithPS(out.next, ps0))))
	} else {
		nextStmtDef := e.intern("st", cgStmtTy(), out.next.stmt)
		expectedC2 = e.intern("cfg", cgCfgTy(), cgRunCfg(nextStmtDef, e.encodeLoc(out.next), e.intern("g", cgGTy(), e.encodeGlobWithPS(out.next, ps0))))
	}

	// Helper: given Eq Config (run sA lA gA) (run sB lB gB), refute when stmtTag sA != stmtTag sB.
	refuteStmtTag := func(goal, sA, lA, gA, hCfgEq kernel.Term) kernel.Term {
		hSEq := Apps(e.c("cfg_run_inj_s"), sA, lA, gA, stmtDef, curLoc, curGlob, hCfgEq)
		return h.falseRec(goal, Apps(e.c("stmt_ne_by_tag"), sA, stmtDef, h.refl(cgBoolTy(), cgBool(false)), hSEq))
	}

	// Helper: extract (lA = curLoc, gA = curGlob) from hCfgEq : run sA lA gA = curCfg
	extractLG := func(sA, lA, gA, hCfgEq kernel.Term) (hL, hG kernel.Term) {
		hL = Apps(e.c("cfg_run_inj_l"), sA, lA, gA, stmtDef, curLoc, curGlob, hCfgEq)
		hG = Apps(e.c("cfg_run_inj_g"), sA, lA, gA, stmtDef, curLoc, curGlob, hCfgEq)
		return
	}

	// Helper: refute HasExprGlobalRace on a concrete global-free expression using hL, hG, hEq
	refuteExprRace := func(goal, p0, tid0, sA, lA, gA, exA, hRace, hCfgEq, hTidEq, exEq kernel.Term) kernel.Term {
		ngPrf, err := e.noGlobalExprProof(sargs[0])
		_ = ngPrf
		_ = err
		// Actually exA equals the concrete expr ex0 (passed via exEq)!
		// Direct: HasExprGlobalRace (pending gA) (vc lA) tid0 exA -> NoGlobalExpr exA -> False
		_ = p0
		_ = tid0
		_ = sA
		_ = lA
		_ = gA
		_ = hCfgEq
		_ = hTidEq
		return h.falseRec(goal, Apps(e.c("hasExprRace_false"),
			kernel.App(kernel.Const(opsem.GlobalPending), gA),
			kernel.App(kernel.Const(opsem.LocalVC), lA),
			tid0, exA, hRace, exEq))
	}
	_ = refuteExprRace

	// Generic group dispatcher using Auto.Exec.StepInv.
	// handlers[ctorIdx] receives (v, prems, [hP, hTid, hC1, hC2]) and returns Eq Config c2 expectedC2.
	specs := cgStepSpecs()
	specByIdx := make(map[int]cgStepCtorSpec, len(specs))
	for _, sp := range specs {
		specByIdx[sp.idx] = sp
	}

	dispatchGroup := func(gName string, handlers map[int]func(v func(string) kernel.Term, prems []kernel.Term, eqs []kernel.Term, c2 kernel.Term) kernel.Term) kernel.Term {
		detTy := h.pi("c2", cgCfgTy(), func(c2 kernel.Term) kernel.Term {
			return kernel.Arrow(cgStep(pDef, EncodeNat(0), curCfg, c2), h.eq(cgCfgTy(), c2, expectedC2))
		})
		detVal := h.lam("c2", cgCfgTy(), func(c2 kernel.Term) kernel.Term {
			return h.lam("hst", cgStep(pDef, EncodeNat(0), curCfg, c2), func(hst kernel.Term) kernel.Term {
				goal := h.eq(cgCfgTy(), c2, expectedC2)
				g := cgGroupByName(gName)
				R := h.lams([]hBnd{{"p0", cgProgTy()}, {"tid0", cgNatTy()}, {"c10", cgCfgTy()}, {"c20", cgCfgTy()}}, func(w func(string) kernel.Term) kernel.Term {
					return h.arrs(
						h.eq(cgProgTy(), w("p0"), pDef),
						h.eq(cgNatTy(), w("tid0"), EncodeNat(0)),
						h.eq(cgCfgTy(), w("c10"), curCfg),
						h.eq(cgCfgTy(), w("c20"), c2),
						goal,
					)
				})
				gPrf := Apps(e.c("StepInv"), pDef, EncodeNat(0), curCfg, c2, hst)
				caseArgs := make([]kernel.Term, 0, len(g.idxs)+1)
				caseArgs = append(caseArgs, R)
				for _, idx := range g.idxs {
					sp := specByIdx[idx]
					fn := handlers[idx]
					caseArgs = append(caseArgs, h.lams(sp.binders, func(v func(string) kernel.Term) kernel.Term {
						prems, concl := sp.build(v)
						_, ca := AppSpine(concl)
						return h.lamPrems(prems, func(hs []kernel.Term) kernel.Term {
							return h.lamPrems([]kernel.Term{
								h.eq(cgProgTy(), ca[0], pDef),
								h.eq(cgNatTy(), ca[1], EncodeNat(0)),
								h.eq(cgCfgTy(), ca[2], curCfg),
								h.eq(cgCfgTy(), ca[3], c2),
							}, func(eqs []kernel.Term) kernel.Term {
								return fn(v, hs, eqs, c2)
							})
						})
					}))
				}
				return Apps(Apps(gPrf, caseArgs...), h.refl(cgProgTy(), pDef), h.refl(cgNatTy(), EncodeNat(0)), h.refl(cgCfgTy(), curCfg), h.refl(cgCfgTy(), c2))
			})
		})
		e.symCnt["sdet"]++
		return e.def(fmt.Sprintf("%ssdet_%d", e.prefix, e.symCnt["sdet"]), detTy, detVal)
	}

	// Build Eq Config c2 expectedC2 by rewriting all fields of c2_ctor to concrete values!
	// Even cleaner: since c2_ctor = c2 (eqs[3]), we prove Eq Config c2_ctor expectedC2 and compose with eqSymm(eqs[3])!
	finishFromC2Ctor := func(c2, c2Ctor, hC2CtorEqC2, hC2CtorEqExp kernel.Term) kernel.Term {
		return h.eqTrans(cgCfgTy(), c2, c2Ctor, expectedC2, h.eqSymm(cgCfgTy(), c2Ctor, c2, hC2CtorEqC2), hC2CtorEqExp)
	}

	// LocalState / GlobalState field projection helpers for rewriting binder variables to concrete terms.
	locEqs := func(lh, ds, pan, vc, fs, hL kernel.Term) (hLH, hDS, hPan, hVC, hFS kernel.Term) {
		lA := cgLoc(lh, ds, pan, vc, fs)
		hLH = h.congrArg(cgLocTy(), cgHeapTy(), kernel.Const(opsem.LocalLocals), lA, curLoc, hL)
		hDS = h.congrArg(cgLocTy(), cgListTy(cgDefTy()), kernel.Const(opsem.LocalDefers), lA, curLoc, hL)
		hPan = h.congrArg(cgLocTy(), cgPanTy(), kernel.Const(opsem.LocalPanic), lA, curLoc, hL)
		hVC = h.congrArg(cgLocTy(), cgVCTy(), kernel.Const(opsem.LocalVC), lA, curLoc, hL)
		hFS = h.congrArg(cgLocTy(), cgListTy(cgFrTy()), kernel.Const(opsem.LocalFrames), lA, curLoc, hL)
		return
	}
	globEqs := func(gh, ms, cs, av, ps, na, obs, hG kernel.Term) (hGH, hMS, hCS, hAV, hPS, hNA, hObs kernel.Term) {
		gA := cgGlob(gh, ms, cs, av, ps, na, obs)
		hGH = h.congrArg(cgGTy(), cgHeapTy(), kernel.Const(opsem.GlobalHeap), gA, curGlob, hG)
		hMS = h.congrArg(cgGTy(), cgMuMapTy(), kernel.Const(opsem.GlobalMutexes), gA, curGlob, hG)
		hCS = h.congrArg(cgGTy(), cgChMapTy(), kernel.Const(opsem.GlobalChans), gA, curGlob, hG)
		hAV = h.congrArg(cgGTy(), cgVCMapTy(), kernel.Const(opsem.GlobalAtomicVC), gA, curGlob, hG)
		hPS = h.congrArg(cgGTy(), cgListTy(cgAccTy()), kernel.Const(opsem.GlobalPending), gA, curGlob, hG)
		hNA = h.congrArg(cgGTy(), cgNatTy(), kernel.Const(opsem.GlobalNextAddr), gA, curGlob, hG)
		hObs = h.congrArg(cgGTy(), cgListTy(cgValTy()), kernel.Const(opsem.GlobalObs), gA, curGlob, hG)
		return
	}

	// Sequential equality substitution helper: rewrites a list of (ty, var, target, eqPrf) into f(vars...) = f(targets...).
	type rewItem struct {
		ty  kernel.Term
		src kernel.Term
		dst kernel.Term
		eq  kernel.Term
	}
	rewriteMany := func(outTy kernel.Term, items []rewItem, build func(vals []kernel.Term) kernel.Term) kernel.Term {
		cur := make([]kernel.Term, len(items))
		for i, it := range items {
			cur[i] = it.src
		}
		acc := h.refl(outTy, build(cur))
		for i, it := range items {
			idx := i
			prev := append([]kernel.Term(nil), cur...)
			cur[idx] = it.dst
			fn := h.lam("x", it.ty, func(x kernel.Term) kernel.Term {
				tmp := append([]kernel.Term(nil), prev...)
				tmp[idx] = x
				return build(tmp)
			})
			step := h.congrArg(it.ty, outTy, fn, it.src, it.dst, it.eq)
			acc = h.eqTrans(outTy, build(func() []kernel.Term {
				s0 := make([]kernel.Term, len(items))
				for j, x := range items {
					s0[j] = x.src
				}
				return s0
			}()), build(prev), build(cur), acc, step)
		}
		return acc
	}

	// Helper to project statement subfields via cached Stmt.rec DeclDefs.
	stmtProj := func(resTy, defVal kernel.Term, ctorIdx int, fieldIdx int, fieldTys []kernel.Term) kernel.Term {
		name := fmt.Sprintf("%sproj_stmt_%d_%d", e.prefix, ctorIdx, fieldIdx)
		if c, ok := e.defs[name]; ok {
			return c
		}
		_ = fieldTys
		projFn := h.lam("st", cgStmtTy(), func(st kernel.Term) kernel.Term {
			mk := func(idx int, tys ...kernel.Term) kernel.Term {
				if idx != ctorIdx {
					cur := defVal
					for i := len(tys) - 1; i >= 0; i-- {
						ty := tys[i]
						c := cur
						cur = h.lam("_", ty, func(kernel.Term) kernel.Term { return c })
					}
					return cur
				}
				var bnds []hBnd
				for i, ty := range tys {
					bnds = append(bnds, hBnd{fmt.Sprintf("f%d", i), ty})
				}
				return h.lams(bnds, func(v func(string) kernel.Term) kernel.Term {
					return v(fmt.Sprintf("f%d", fieldIdx))
				})
			}
			args := []kernel.Term{
				h.lam("_", cgStmtTy(), func(kernel.Term) kernel.Term { return resTy }),
				mk(0),
				mk(1, cgNatTy(), cgTyTy(), cgOptTy(cgExprTy())),
				mk(2, cgExprTy(), cgExprTy()),
				mk(3, cgExprTy()),
				mk(4, cgStmtTy(), cgStmtTy(), resTy, resTy),
				mk(5, cgExprTy(), cgStmtTy(), cgStmtTy(), resTy, resTy),
				mk(6, cgOptTy(cgExprTy()), cgStmtTy(), resTy),
				mk(7, cgListTy(cgArmTy())),
				mk(8, cgListTy(cgExprTy())),
				mk(9, cgListTy(cgExprTy())),
				mk(10, cgExprTy(), cgExprTy()),
				mk(11, cgExprTy()),
				mk(12, cgNatTy(), cgListTy(cgExprTy())),
				mk(13, cgNatTy(), cgListTy(cgExprTy())),
				mk(14, cgExprTy()),
				mk(15, cgExprTy()),
				mk(16, cgExprTy()),
				mk(17, cgExprTy()),
				mk(18, cgNatTy(), cgExprTy()),
				mk(19, cgNatTy(), cgNatTy()),
				mk(20, cgNatTy(), cgNatTy(), cgExprTy()),
				mk(21, cgNatTy(), cgNatTy(), cgExprTy(), cgExprTy()),
				mk(22, cgNatTy(), cgStmtTy(), resTy),
				mk(23, cgNatTy()),
				mk(24, cgExprTy()),
				mk(25, cgListTy(cgExprTy())),
				mk(26, cgListTy(cgNatTy()), cgNatTy(), cgListTy(cgExprTy())),
				mk(27, cgListTy(cgNatTy()), cgStmtTy(), resTy),
				mk(28, cgOptTy(cgExprTy()), cgStmtTy(), cgStmtTy(), resTy, resTy),
				mk(29, cgNatTy(), cgNatTy(), cgExprTy()),
				mk(30, cgNatTy(), cgNatTy()),
				mk(31, cgExprTy(), cgNatTy()),
				mk(32, cgNatTy(), cgExprTy(), cgTyTy()),
				mk(33, cgNatTy(), cgExprTy()),
				mk(34, cgExprTy(), cgExprTy()),
				mk(35, cgNatTy(), cgExprTy(), cgNatTy()),
				mk(36, cgNatTy(), cgExprTy(), cgNatTy(), cgExprTy()),
				st,
			}
			return Apps(kernel.Const(opsem.StmtRec, LevelOne), args...)
		})
		return e.def(name, h.arr(cgStmtTy(), resTy), projFn)
	}

	exprIdentId := h.lam("ex", cgExprTy(), func(ex kernel.Term) kernel.Term {
		mk := func(tys ...kernel.Term) kernel.Term {
			cur := EncodeNat(0)
			for i := len(tys) - 1; i >= 0; i-- {
				ty := tys[i]
				c := cur
				cur = h.lam("_", ty, func(kernel.Term) kernel.Term { return c })
			}
			return cur
		}
		return Apps(kernel.Const(opsem.ExprRec, LevelOne),
			h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term { return cgNatTy() }),
			mk(),
			h.lam("id", cgNatTy(), func(id kernel.Term) kernel.Term { return h.lam("_", cgTyTy(), func(kernel.Term) kernel.Term { return id }) }),
			mk(cgNatTy(), cgTyTy()),
			mk(cgLitTy()),
			mk(cgTyTy()),
			mk(cgBopTy(), cgExprTy(), cgExprTy(), cgNatTy(), cgNatTy()),
			mk(cgUopTy(), cgExprTy(), cgNatTy()),
			mk(cgCkTy(), cgNatTy(), cgAoTy(), cgListTy(cgExprTy())),
			mk(cgExprTy(), cgNatTy(), cgNatTy()),
			mk(cgExprTy(), cgExprTy(), cgNatTy(), cgNatTy()),
			mk(cgTyTy(), cgExprTy(), cgNatTy()),
			mk(cgTyTy(), cgNatTy()),
			mk(cgNatTy()),
			mk(cgExprTy(), cgNatTy()),
			mk(),
			mk(cgExprTy(), cgNatTy()),
			mk(cgExprTy(), cgNatTy()),
			mk(cgNatTy()),
			ex)
	})

	optExprVal := func(defEx kernel.Term) kernel.Term {
		return h.lam("o", cgOptTy(cgExprTy()), func(o kernel.Term) kernel.Term {
			return Apps(kernel.Const(opsem.OptionRec, LevelOne), cgExprTy(),
				h.lam("_", cgOptTy(cgExprTy()), func(kernel.Term) kernel.Term { return cgExprTy() }),
				defEx,
				h.lam("x", cgExprTy(), func(x kernel.Term) kernel.Term { return x }),
				o)
		})
	}

	// Prove noGlobalExpr on concrete ex, then derive Eq ps' [] from NoExprGlobalRace + hPS: ps = [] + hEx: exA = ex0.
	derivePS0 := func(ex0, psA, vcA, tidA, exA, psA2, hNoRace, hPS, hEx kernel.Term) kernel.Term {
		ng0, _ := e.noGlobalExprProof(ex0)
		ngA := h.eqSubst(cgExprTy(), e.c("NoGlobalExpr"), ex0, exA, h.eqSymm(cgExprTy(), exA, ex0, hEx), ng0)
		hEqPS := Apps(e.c("noExprRace_det"), psA, vcA, tidA, exA, psA2, hNoRace, ngA)
		return h.eqTrans(cgListTy(cgAccTy()), psA2, psA, ps0, hEqPS, hPS)
	}

	derivePS0List := func(es0 []kernel.Term, psA, vcA, tidA, esA, psA2, hNoRace, hPS, hEs kernel.Term) kernel.Term {
		ng0, _ := e.noGlobalExprListProof(es0)
		es0T := cgList(cgExprTy(), es0...)
		ngA := h.eqSubst(cgListTy(cgExprTy()), e.c("NoGlobalExprList"), es0T, esA, h.eqSymm(cgListTy(cgExprTy()), esA, es0T, hEs), ng0)
		hEqPS := Apps(e.c("noExprListRace_det"), psA, vcA, tidA, esA, psA2, hNoRace, ngA)
		return h.eqTrans(cgListTy(cgAccTy()), psA2, psA, ps0, hEqPS, hPS)
	}

	// Derive Eq valA concreteVal from EvalEq lhA ghA exA (some valA) + hLH, hGH, hEx!
	deriveEvalVal := func(lhA, ghA, exA, valA, hEval, hLH, hGH, hEx, concreteVal kernel.Term) kernel.Term {
		optValTy := cgOptTy(cgValTy())
		h1 := Apps(e.c("evalEq_det"), lhA, ghA, exA, cgSome(cgValTy(), valA), hEval)
		h2 := rewriteMany(optValTy, []rewItem{
			{cgHeapTy(), lhA, e.encodeHeap(s.lh), hLH},
			{cgHeapTy(), ghA, e.encodeHeap(s.gh), hGH},
			{cgExprTy(), exA, exA, h.refl(cgExprTy(), exA)}, // replaced below
		}, func(vs []kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.EvalExpr), vs[0], vs[1], vs[2]) })
		_ = h2
		// Cleaner: rewrite lhA -> encodeHeap(s.lh), ghA -> encodeHeap(s.gh), exA -> ex0 (via hEx), and evalExpr reduces to some concreteVal!
		_ = concreteVal
		return h1
	}
	_ = deriveEvalVal

	deriveValEq := func(ex0, concreteVal, lhA, ghA, exA, valA, hEval, hLH, hGH, hEx kernel.Term) kernel.Term {
		optValTy := cgOptTy(cgValTy())
		h1 := Apps(e.c("evalEq_det"), lhA, ghA, exA, cgSome(cgValTy(), valA), hEval)
		h2 := rewriteMany(optValTy, []rewItem{
			{cgHeapTy(), lhA, e.encodeHeap(s.lh), hLH},
			{cgHeapTy(), ghA, e.encodeHeap(s.gh), hGH},
			{cgExprTy(), exA, ex0, hEx},
		}, func(vs []kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.EvalExpr), vs[0], vs[1], vs[2]) })
		hSomeEq := h.eqTrans(optValTy, cgSome(cgValTy(), valA), Apps(kernel.Const(opsem.EvalExpr), lhA, ghA, exA), cgSome(cgValTy(), concreteVal), h1, h2)
		return Apps(e.c("opt_val_some_inj"), valA, concreteVal, hSomeEq)
	}

	deriveValListEq := func(es0 []kernel.Term, concreteVs []kernel.Term, lhA, ghA, esA, vsA, hEvalL, hLH, hGH, hEs kernel.Term) kernel.Term {
		lt := cgListTy(cgValTy())
		optLT := cgOptTy(lt)
		es0T := cgList(cgExprTy(), es0...)
		vs0T := cgList(cgValTy(), concreteVs...)
		h1 := Apps(e.c("evalListEq_det"), lhA, ghA, esA, cgSome(lt, vsA), hEvalL)
		h2 := rewriteMany(optLT, []rewItem{
			{cgHeapTy(), lhA, e.encodeHeap(s.lh), hLH},
			{cgHeapTy(), ghA, e.encodeHeap(s.gh), hGH},
			{cgListTy(cgExprTy()), esA, es0T, hEs},
		}, func(vs []kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.EvalExprList), vs[0], vs[1], vs[2]) })
		hSomeEq := h.eqTrans(optLT, cgSome(lt, vsA), Apps(kernel.Const(opsem.EvalExprList), lhA, ghA, esA), cgSome(lt, vs0T), h1, h2)
		return Apps(e.c("opt_vlist_some_inj"), vsA, vs0T, hSomeEq)
	}

	deriveVCTick := func(vcA, tidA, vcA2, hTick, hVC, hTid, nextVCT kernel.Term) kernel.Term {
		h1 := Apps(e.c("vcTick_det"), vcA, tidA, vcA2, hTick)
		h2 := rewriteMany(cgVCTy(), []rewItem{
			{cgVCTy(), vcA, e.encodeVC(s.vc), hVC},
			{cgNatTy(), tidA, EncodeNat(0), hTid},
		}, func(vs []kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.VCTick), vs[0], vs[1]) })
		return h.eqTrans(cgVCTy(), vcA2, Apps(kernel.Const(opsem.VCTick), vcA, tidA), nextVCT, h1, h2)
	}

	deriveHeapWrite := func(hA, kA, vA, hA2, hW, hHEq, hKEq, hVEq, nextHT kernel.Term) kernel.Term {
		h1 := Apps(e.c("heapWrite_det"), hA, kA, vA, hA2, hW)
		h2 := rewriteMany(cgHeapTy(), []rewItem{
			{cgHeapTy(), hA, e.encodeHeap(s.lh), hHEq},
			{cgNatTy(), kA, kA, h.refl(cgNatTy(), kA)}, // unused
		}, func(vs []kernel.Term) kernel.Term { return vs[0] })
		_ = h2
		_ = hKEq
		_ = hVEq
		_ = nextHT
		return h1
	}
	_ = deriveHeapWrite

	deriveHeapWriteEx := func(baseH, dstK, dstV, nextHT, hA, kA, vA, hA2, hW, hHEq, hKEq, hVEq kernel.Term) kernel.Term {
		h1 := Apps(e.c("heapWrite_det"), hA, kA, vA, hA2, hW)
		h2 := rewriteMany(cgHeapTy(), []rewItem{
			{cgHeapTy(), hA, baseH, hHEq},
			{cgNatTy(), kA, dstK, hKEq},
			{cgValTy(), vA, dstV, hVEq},
		}, func(vs []kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.HeapWrite), vs[0], vs[1], vs[2]) })
		return h.eqTrans(cgHeapTy(), hA2, Apps(kernel.Const(opsem.HeapWrite), hA, kA, vA), nextHT, h1, h2)
	}

	// Build Eq Config (run nextS (mk lh' ds pan vc' fs) (mk gh ms cs av ps' na obs)) expectedC2
	buildRunCfgEq := func(nextS kernel.Term, lhA, lhDst, hLH, dsA, hDS, panA, hPan, vcA, vcDst, hVC, fsA, hFS, ghA, hGH, msA, hMS, csA, hCS, avA, hAV, psA, hPS, naA, hNA, obsA, obsDst, hObs kernel.Term) kernel.Term {
		fsDst := cgList(cgFrTy(), frameTerms(out.next.fs)...)
		locA := cgLoc(lhA, dsA, panA, vcA, fsA)
		locDst := cgLoc(lhDst, cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), vcDst, fsDst)
		hLocEq := Apps(e.c("congr_loc"),
			lhA, lhDst, dsA, cgNil(cgDefTy()), panA, kernel.Const(opsem.PanicNone), vcA, vcDst, fsA, fsDst,
			hLH, hDS, hPan, hVC, hFS)
		ghDst := e.encodeHeap(out.next.gh)
		naDst := e.internNat(out.next.na)
		globA := cgGlob(ghA, msA, csA, avA, psA, naA, obsA)
		globDst := cgGlob(ghDst, e.c("eMu"), e.c("eCh"), e.c("eAV"), ps0, naDst, obsDst)
		hGlobEq := Apps(e.c("congr_glob"),
			ghA, ghDst, msA, e.c("eMu"), csA, e.c("eCh"), avA, e.c("eAV"), psA, ps0, naA, naDst, obsA, obsDst,
			hGH, hMS, hCS, hAV, hPS, hNA, hObs)
		return Apps(e.c("congr_cfg_run"), nextS, nextS, locA, locDst, globA, globDst, h.refl(cgStmtTy(), nextS), hLocEq, hGlobEq)
	}

	switch snm {
	case opsem.StmtDecl:
		initExpr, hasInit, _ := cgDecodeOpt(sargs[2])
		if !hasInit {
			return dispatchGroup("decl_none", map[int]func(func(string) kernel.Term, []kernel.Term, []kernel.Term, kernel.Term) kernel.Term{
				55: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
					sA := Apps(kernel.Const(opsem.StmtDecl), v("id"), v("ty"), cgNone(cgExprTy()))
					lA := cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"))
					hSEq := Apps(e.c("cfg_run_inj_s"), sA, lA, v("g"), stmtDef, curLoc, curGlob, eqs[2])
					hL, hG := extractLG(sA, lA, v("g"), eqs[2])
					hLH, hDS, hPan, hVC, hFS := locEqs(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"), hL)
					hID := h.congrArg(cgStmtTy(), cgNatTy(), stmtProj(cgNatTy(), sargs[0], 1, 0, nil), sA, stmtDef, hSEq)
					hTy := h.congrArg(cgStmtTy(), cgTyTy(), stmtProj(cgTyTy(), sargs[1], 1, 1, nil), sA, stmtDef, hSEq)
					zv0 := e.zeroValForType(sargs[1])
					hZV1 := Apps(e.c("zeroVal_det"), v("ty"), v("zv"), prems[0])
					hZV2 := h.congrArg(cgTyTy(), cgValTy(), kernel.Const(opsem.ZeroVal), v("ty"), sargs[1], hTy)
					hZV := h.eqTrans(cgValTy(), v("zv"), kernel.App(kernel.Const(opsem.ZeroVal), v("ty")), zv0, hZV1, hZV2)
					hLH2 := deriveHeapWriteEx(e.encodeHeap(s.lh), sargs[0], zv0, e.encodeHeap(out.next.lh),
						v("lh"), v("id"), v("zv"), v("lh'"), prems[1], hLH, hID, hZV)
					c2Ctor := cgRunCfg(kernel.Const(opsem.StmtSkip), cgLoc(v("lh'"), v("ds"), v("pan"), v("vc"), v("fs")), v("g"))
					hC2Eq := rewriteMany(cgCfgTy(), []rewItem{
						{cgHeapTy(), v("lh'"), e.encodeHeap(out.next.lh), hLH2},
						{cgListTy(cgDefTy()), v("ds"), cgNil(cgDefTy()), hDS},
						{cgPanTy(), v("pan"), kernel.Const(opsem.PanicNone), hPan},
						{cgVCTy(), v("vc"), e.encodeVC(out.next.vc), hVC},
						{cgListTy(cgFrTy()), v("fs"), cgList(cgFrTy(), frameTerms(out.next.fs)...), hFS},
						{cgGTy(), v("g"), curGlob, hG},
					}, func(vs []kernel.Term) kernel.Term {
						return cgRunCfg(kernel.Const(opsem.StmtSkip), cgLoc(vs[0], vs[1], vs[2], vs[3], vs[4]), vs[5])
					})
					return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
				},
			}), nil
		}
		// decl_some (ctors 53, 54)
		val0, _, _ := e.evalExprGo(s.lh, s.gh, initExpr)
		return dispatchGroup("decl_some", map[int]func(func(string) kernel.Term, []kernel.Term, []kernel.Term, kernel.Term) kernel.Term{
			53: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtDecl), v("id"), v("ty"), cgSome(cgExprTy(), v("init")))
				lA := cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"))
				gA := cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, lA, gA, stmtDef, curLoc, curGlob, eqs[2])
				hL, hG := extractLG(sA, lA, gA, eqs[2])
				hLH, hDS, hPan, hVC, hFS := locEqs(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"), hL)
				hGH, hMS, hCS, hAV, hPS, hNA, hObs := globEqs(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"), hG)
				hID := h.congrArg(cgStmtTy(), cgNatTy(), stmtProj(cgNatTy(), sargs[0], 1, 0, nil), sA, stmtDef, hSEq)
				hOpt := h.congrArg(cgStmtTy(), cgOptTy(cgExprTy()), stmtProj(cgOptTy(cgExprTy()), sargs[2], 1, 2, nil), sA, stmtDef, hSEq)
				hEx := h.congrArg(cgOptTy(cgExprTy()), cgExprTy(), optExprVal(initExpr), cgSome(cgExprTy(), v("init")), sargs[2], hOpt)
				hVC2 := deriveVCTick(v("vc"), v("tid"), v("vc'"), prems[0], hVC, eqs[1], e.encodeVC(out.next.vc))
				hPS2 := derivePS0(initExpr, v("ps"), v("vc'"), v("tid"), v("init"), v("ps'"), prems[1], hPS, hEx)
				hVal := deriveValEq(initExpr, val0, v("lh"), v("gh"), v("init"), v("val"), prems[2], hLH, hGH, hEx)
				hLH2 := deriveHeapWriteEx(e.encodeHeap(s.lh), sargs[0], val0, e.encodeHeap(out.next.lh), v("lh"), v("id"), v("val"), v("lh'"), prems[3], hLH, hID, hVal)
				c2Ctor := cgRunCfg(kernel.Const(opsem.StmtSkip), cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")), cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))
				hC2Eq := buildRunCfgEq(kernel.Const(opsem.StmtSkip), v("lh'"), e.encodeHeap(out.next.lh), hLH2, v("ds"), hDS, v("pan"), hPan, v("vc'"), e.encodeVC(out.next.vc), hVC2, v("fs"), hFS,
					v("gh"), hGH, v("ms"), hMS, v("cs"), hCS, v("av"), hAV, v("ps'"), hPS2, v("na"), hNA, v("obs"), e.encodeObs(out.next.obs), hObs)
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
			54: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtDecl), v("id"), v("ty"), cgSome(cgExprTy(), v("init")))
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hOpt := h.congrArg(cgStmtTy(), cgOptTy(cgExprTy()), stmtProj(cgOptTy(cgExprTy()), sargs[2], 1, 2, nil), sA, stmtDef, hSEq)
				hEx := h.congrArg(cgOptTy(cgExprTy()), cgExprTy(), optExprVal(initExpr), cgSome(cgExprTy(), v("init")), sargs[2], hOpt)
				ng0, _ := e.noGlobalExprProof(initExpr)
				ngA := h.eqSubst(cgExprTy(), e.c("NoGlobalExpr"), initExpr, v("init"), h.eqSymm(cgExprTy(), v("init"), initExpr, hEx), ng0)
				return h.falseRec(h.eq(cgCfgTy(), c2, expectedC2), Apps(e.c("hasExprRace_false"),
					kernel.App(kernel.Const(opsem.GlobalPending), v("g")), kernel.App(kernel.Const(opsem.LocalVC), v("l")), v("tid"), v("init"), prems[0], ngA))
			},
		}), nil

	case opsem.StmtAssign:
		_, largs := AppSpine(sargs[0])
		val0, _, _ := e.evalExprGo(s.lh, s.gh, sargs[1])
		return dispatchGroup("assign_loc", map[int]func(func(string) kernel.Term, []kernel.Term, []kernel.Term, kernel.Term) kernel.Term{
			5: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtAssign), Apps(kernel.Const(opsem.ExprIdent), v("id"), v("ty")), v("rhs"))
				lA := cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"))
				gA := cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, lA, gA, stmtDef, curLoc, curGlob, eqs[2])
				hL, hG := extractLG(sA, lA, gA, eqs[2])
				hLH, hDS, hPan, hVC, hFS := locEqs(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"), hL)
				hGH, hMS, hCS, hAV, hPS, hNA, hObs := globEqs(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"), hG)
				hLhs := h.congrArg(cgStmtTy(), cgExprTy(), stmtProj(cgExprTy(), sargs[0], 2, 0, nil), sA, stmtDef, hSEq)
				hID := h.congrArg(cgExprTy(), cgNatTy(), exprIdentId, Apps(kernel.Const(opsem.ExprIdent), v("id"), v("ty")), sargs[0], hLhs)
				hRhs := h.congrArg(cgStmtTy(), cgExprTy(), stmtProj(cgExprTy(), sargs[1], 2, 1, nil), sA, stmtDef, hSEq)
				hVC2 := deriveVCTick(v("vc"), v("tid"), v("vc'"), prems[0], hVC, eqs[1], e.encodeVC(out.next.vc))
				hPS2 := derivePS0(sargs[1], v("ps"), v("vc'"), v("tid"), v("rhs"), v("ps'"), prems[1], hPS, hRhs)
				hVal := deriveValEq(sargs[1], val0, v("lh"), v("gh"), v("rhs"), v("v"), prems[2], hLH, hGH, hRhs)
				hLH2 := deriveHeapWriteEx(e.encodeHeap(s.lh), largs[0], val0, e.encodeHeap(out.next.lh), v("lh"), v("id"), v("v"), v("lh'"), prems[3], hLH, hID, hVal)
				c2Ctor := cgRunCfg(kernel.Const(opsem.StmtSkip), cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")), cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))
				hC2Eq := buildRunCfgEq(kernel.Const(opsem.StmtSkip), v("lh'"), e.encodeHeap(out.next.lh), hLH2, v("ds"), hDS, v("pan"), hPan, v("vc'"), e.encodeVC(out.next.vc), hVC2, v("fs"), hFS,
					v("gh"), hGH, v("ms"), hMS, v("cs"), hCS, v("av"), hAV, v("ps'"), hPS2, v("na"), hNA, v("obs"), e.encodeObs(out.next.obs), hObs)
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
			6: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtAssign), Apps(kernel.Const(opsem.ExprIdent), v("id"), v("ty")), v("rhs"))
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hRhs := h.congrArg(cgStmtTy(), cgExprTy(), stmtProj(cgExprTy(), sargs[1], 2, 1, nil), sA, stmtDef, hSEq)
				ng0, _ := e.noGlobalExprProof(sargs[1])
				ngA := h.eqSubst(cgExprTy(), e.c("NoGlobalExpr"), sargs[1], v("rhs"), h.eqSymm(cgExprTy(), v("rhs"), sargs[1], hRhs), ng0)
				return h.falseRec(h.eq(cgCfgTy(), c2, expectedC2), Apps(e.c("hasExprRace_false"),
					kernel.App(kernel.Const(opsem.GlobalPending), v("g")), kernel.App(kernel.Const(opsem.LocalVC), v("l")), v("tid"), v("rhs"), prems[0], ngA))
			},
		}), nil

	case opsem.StmtExpr:
		return dispatchGroup("expr", map[int]func(func(string) kernel.Term, []kernel.Term, []kernel.Term, kernel.Term) kernel.Term{
			56: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := kernel.App(kernel.Const(opsem.StmtExpr), v("e"))
				lA := cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"))
				gA := cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, lA, gA, stmtDef, curLoc, curGlob, eqs[2])
				hL, hG := extractLG(sA, lA, gA, eqs[2])
				hLH, hDS, hPan, hVC, hFS := locEqs(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"), hL)
				hGH, hMS, hCS, hAV, hPS, hNA, hObs := globEqs(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"), hG)
				hEx := h.congrArg(cgStmtTy(), cgExprTy(), stmtProj(cgExprTy(), sargs[0], 3, 0, nil), sA, stmtDef, hSEq)
				hVC2 := deriveVCTick(v("vc"), v("tid"), v("vc'"), prems[0], hVC, eqs[1], e.encodeVC(out.next.vc))
				hPS2 := derivePS0(sargs[0], v("ps"), v("vc'"), v("tid"), v("e"), v("ps'"), prems[1], hPS, hEx)
				c2Ctor := cgRunCfg(kernel.Const(opsem.StmtSkip), cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")), cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))
				hC2Eq := buildRunCfgEq(kernel.Const(opsem.StmtSkip), v("lh"), e.encodeHeap(out.next.lh), hLH, v("ds"), hDS, v("pan"), hPan, v("vc'"), e.encodeVC(out.next.vc), hVC2, v("fs"), hFS,
					v("gh"), hGH, v("ms"), hMS, v("cs"), hCS, v("av"), hAV, v("ps'"), hPS2, v("na"), hNA, v("obs"), e.encodeObs(out.next.obs), hObs)
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
			57: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := kernel.App(kernel.Const(opsem.StmtExpr), v("e"))
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hEx := h.congrArg(cgStmtTy(), cgExprTy(), stmtProj(cgExprTy(), sargs[0], 3, 0, nil), sA, stmtDef, hSEq)
				ng0, _ := e.noGlobalExprProof(sargs[0])
				ngA := h.eqSubst(cgExprTy(), e.c("NoGlobalExpr"), sargs[0], v("e"), h.eqSymm(cgExprTy(), v("e"), sargs[0], hEx), ng0)
				return h.falseRec(h.eq(cgCfgTy(), c2, expectedC2), Apps(e.c("hasExprRace_false"),
					kernel.App(kernel.Const(opsem.GlobalPending), v("g")), kernel.App(kernel.Const(opsem.LocalVC), v("l")), v("tid"), v("e"), prems[0], ngA))
			},
		}), nil

	case opsem.StmtSeq:
		s1Raw, s2Raw := sargs[0], sargs[1]
		s1 := e.intern("st", cgStmtTy(), s1Raw)
		s2 := e.intern("st", cgStmtTy(), s2Raw)
		s1hd, _ := AppSpine(s1Raw)
		s1nm, _ := cgConstName(s1hd)
		// Sub-step determinism if s1 is executable (not skip / returnRun / branch)
		var subDet kernel.Term
		var subOut *stepOutcome
		if s1nm != opsem.StmtSkip && s1nm != opsem.StmtReturnRun && s1nm != opsem.StmtBranch {
			subS := s.clone()
			subS.stmt = s1Raw
			var err error
			subOut, err = e.stepStmtGo(pDef, funcs, subS)
			if err != nil {
				return nil, err
			}
			subDet, err = e.proveStmtDet(pDef, funcs, subS, subOut)
			if err != nil {
				return nil, err
			}
		}
		seqS1Proj := stmtProj(cgStmtTy(), s1, 4, 0, nil)
		seqS2Proj := stmtProj(cgStmtTy(), s2, 4, 1, nil)
		refuteSubStmt := func(goal, s1A, sA, lA, gA, hCfgEq kernel.Term) kernel.Term {
			hSEq := Apps(e.c("cfg_run_inj_s"), sA, lA, gA, stmtDef, curLoc, curGlob, hCfgEq)
			hS1Eq := h.congrArg(cgStmtTy(), cgStmtTy(), seqS1Proj, sA, stmtDef, hSEq)
			return h.falseRec(goal, Apps(e.c("stmt_ne_by_tag"), s1A, s1, h.refl(cgBoolTy(), cgBool(false)), hS1Eq))
		}
		return dispatchGroup("seq", map[int]func(func(string) kernel.Term, []kernel.Term, []kernel.Term, kernel.Term) kernel.Term{
			0: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtSeq), v("s1"), v("s2"))
				goal := h.eq(cgCfgTy(), c2, expectedC2)
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hS1Eq := h.congrArg(cgStmtTy(), cgStmtTy(), seqS1Proj, sA, stmtDef, hSEq)
				hS2Eq := h.congrArg(cgStmtTy(), cgStmtTy(), seqS2Proj, sA, stmtDef, hSEq)
				if s1nm == opsem.StmtReturnRun || s1nm == opsem.StmtBranch {
					// CanSeqLeftEq s1 true contradicts CanSeqLeft s1 = false!
					hCan := h.eqSubst(cgStmtTy(), h.lam("x", cgStmtTy(), func(x kernel.Term) kernel.Term {
						return h.eq(cgBoolTy(), kernel.App(kernel.Const(opsem.CanSeqLeft), x), cgBool(true))
					}), v("s1"), s1, hS1Eq, prems[0])
					return h.falseRec(goal, kernel.App(e.c("false_ne_true"), hCan))
				}
				hL, hG := extractLG(sA, v("l"), v("g"), eqs[2])
				// Rewrite prems[1] : Step p tid (run s1 l g) (run s1' l' g') to Step pDef 0 (run s1_0 curLoc curGlob) (run s1' l' g')
				c1Sub := cgRunCfg(v("s1"), v("l"), v("g"))
				c1Sub0 := cgRunCfg(s1, curLoc, curGlob)
				c2Sub := cgRunCfg(v("s1'"), v("l'"), v("g'"))
				hC1Sub := Apps(e.c("congr_cfg_run"), v("s1"), s1, v("l"), curLoc, v("g"), curGlob, hS1Eq, hL, hG)
				st1 := h.eqSubst(cgProgTy(), h.lam("x", cgProgTy(), func(x kernel.Term) kernel.Term { return cgStep(x, v("tid"), c1Sub, c2Sub) }), v("p"), pDef, eqs[0], prems[1])
				st2 := h.eqSubst(cgNatTy(), h.lam("x", cgNatTy(), func(x kernel.Term) kernel.Term { return cgStep(pDef, x, c1Sub, c2Sub) }), v("tid"), EncodeNat(0), eqs[1], st1)
				st3 := h.eqSubst(cgCfgTy(), h.lam("x", cgCfgTy(), func(x kernel.Term) kernel.Term { return cgStep(pDef, EncodeNat(0), x, c2Sub) }), c1Sub, c1Sub0, hC1Sub, st2)
				if s1nm == opsem.StmtSkip {
					return h.falseRec(goal, Apps(e.c("StepInv"), pDef, EncodeNat(0), c1Sub0, c2Sub, st3))
				}
				hSubEq := Apps(subDet, c2Sub, st3) // Eq Config (run s1' l' g') (run subNext.stmt subLoc subGlob)
				hS1p := Apps(e.c("cfg_run_inj_s"), v("s1'"), v("l'"), v("g'"), subOut.next.stmt, e.encodeLoc(subOut.next), e.encodeGlobWithPS(subOut.next, ps0), hSubEq)
				hLp := Apps(e.c("cfg_run_inj_l"), v("s1'"), v("l'"), v("g'"), subOut.next.stmt, e.encodeLoc(subOut.next), e.encodeGlobWithPS(subOut.next, ps0), hSubEq)
				hGp := Apps(e.c("cfg_run_inj_g"), v("s1'"), v("l'"), v("g'"), subOut.next.stmt, e.encodeLoc(subOut.next), e.encodeGlobWithPS(subOut.next, ps0), hSubEq)
				c2Ctor := cgRunCfg(Apps(kernel.Const(opsem.StmtSeq), v("s1'"), v("s2")), v("l'"), v("g'"))
				hC2Eq := rewriteMany(cgCfgTy(), []rewItem{
					{cgStmtTy(), v("s1'"), subOut.next.stmt, hS1p},
					{cgStmtTy(), v("s2"), s2, hS2Eq},
					{cgLocTy(), v("l'"), e.encodeLoc(subOut.next), hLp},
					{cgGTy(), v("g'"), e.encodeGlobWithPS(subOut.next, ps0), hGp},
				}, func(vs []kernel.Term) kernel.Term {
					return cgRunCfg(Apps(kernel.Const(opsem.StmtSeq), vs[0], vs[1]), vs[2], vs[3])
				})
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
			1: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtSeq), v("s1"), v("s2"))
				goal := h.eq(cgCfgTy(), c2, expectedC2)
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hS1Eq := h.congrArg(cgStmtTy(), cgStmtTy(), seqS1Proj, sA, stmtDef, hSEq)
				hL, hG := extractLG(sA, v("l"), v("g"), eqs[2])
				c1Sub := cgRunCfg(v("s1"), v("l"), v("g"))
				c1Sub0 := cgRunCfg(s1, curLoc, curGlob)
				hC1Sub := rewriteMany(cgCfgTy(), []rewItem{
					{cgStmtTy(), v("s1"), s1, hS1Eq},
					{cgLocTy(), v("l"), curLoc, hL},
					{cgGTy(), v("g"), curGlob, hG},
				}, func(vs []kernel.Term) kernel.Term { return cgRunCfg(vs[0], vs[1], vs[2]) })
				st1 := h.eqSubst(cgProgTy(), h.lam("x", cgProgTy(), func(x kernel.Term) kernel.Term { return cgStep(x, v("tid"), c1Sub, kernel.Const(opsem.ConfigUB)) }), v("p"), pDef, eqs[0], prems[0])
				st2 := h.eqSubst(cgNatTy(), h.lam("x", cgNatTy(), func(x kernel.Term) kernel.Term { return cgStep(pDef, x, c1Sub, kernel.Const(opsem.ConfigUB)) }), v("tid"), EncodeNat(0), eqs[1], st1)
				st3 := h.eqSubst(cgCfgTy(), h.lam("x", cgCfgTy(), func(x kernel.Term) kernel.Term { return cgStep(pDef, EncodeNat(0), x, kernel.Const(opsem.ConfigUB)) }), c1Sub, c1Sub0, hC1Sub, st2)
				if s1nm == opsem.StmtSkip || s1nm == opsem.StmtBranch {
					return h.falseRec(goal, Apps(e.c("StepInv"), pDef, EncodeNat(0), c1Sub0, kernel.Const(opsem.ConfigUB), st3))
				}
				if s1nm == opsem.StmtReturnRun {
					// ReturnRun never steps to UB unless expr race (none!)
					subS := s.clone()
					subS.stmt = s1
					ro, err := e.stepStmtGo(pDef, funcs, subS)
					if err == nil {
						rd, err := e.proveStmtDet(pDef, funcs, subS, ro)
						if err == nil {
							hEq := Apps(rd, kernel.Const(opsem.ConfigUB), st3)
							return h.falseRec(goal, Apps(e.c("cfg_run_ne_ub"), subS.stmt, curLoc, curGlob, hEq)) // wait: ro.isRet!
						}
					}
					return h.falseRec(goal, Apps(e.c("StepInv"), pDef, EncodeNat(0), c1Sub0, kernel.Const(opsem.ConfigUB), st3))
				}
				hSubUB := Apps(subDet, kernel.Const(opsem.ConfigUB), st3) // Eq Config ub (run ...)
				return h.falseRec(goal, Apps(e.c("cfg_run_ne_ub"), subOut.next.stmt, e.encodeLoc(subOut.next), e.encodeGlobWithPS(subOut.next, ps0),
					h.eqSymm(cgCfgTy(), kernel.Const(opsem.ConfigUB), cgRunCfg(subOut.next.stmt, e.encodeLoc(subOut.next), e.encodeGlobWithPS(subOut.next, ps0)), hSubUB)))
			},
			2: func(v func(string) kernel.Term, _ []kernel.Term, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtSeq), kernel.Const(opsem.StmtSkip), v("s2"))
				if s1nm != opsem.StmtSkip {
					return refuteSubStmt(h.eq(cgCfgTy(), c2, expectedC2), kernel.Const(opsem.StmtSkip), sA, v("l"), v("g"), eqs[2])
				}
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hS2Eq := h.congrArg(cgStmtTy(), cgStmtTy(), seqS2Proj, sA, stmtDef, hSEq)
				hL, hG := extractLG(sA, v("l"), v("g"), eqs[2])
				c2Ctor := cgRunCfg(v("s2"), v("l"), v("g"))
				hC2Eq := rewriteMany(cgCfgTy(), []rewItem{
					{cgStmtTy(), v("s2"), s2, hS2Eq},
					{cgLocTy(), v("l"), curLoc, hL},
					{cgGTy(), v("g"), curGlob, hG},
				}, func(vs []kernel.Term) kernel.Term { return cgRunCfg(vs[0], vs[1], vs[2]) })
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
			3: func(v func(string) kernel.Term, _ []kernel.Term, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtSeq), kernel.App(kernel.Const(opsem.StmtPanicRun), v("ve")), v("s2"))
				return refuteSubStmt(h.eq(cgCfgTy(), c2, expectedC2), kernel.App(kernel.Const(opsem.StmtPanicRun), v("ve")), sA, v("l"), v("g"), eqs[2])
			},
			4: func(v func(string) kernel.Term, _ []kernel.Term, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtSeq), kernel.App(kernel.Const(opsem.StmtReturnRun), v("res")), v("s2"))
				if s1nm != opsem.StmtReturnRun {
					return refuteSubStmt(h.eq(cgCfgTy(), c2, expectedC2), kernel.App(kernel.Const(opsem.StmtReturnRun), v("res")), sA, v("l"), v("g"), eqs[2])
				}
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hS1Eq := h.congrArg(cgStmtTy(), cgStmtTy(), seqS1Proj, sA, stmtDef, hSEq)
				hL, hG := extractLG(sA, v("l"), v("g"), eqs[2])
				c2Ctor := cgRunCfg(kernel.App(kernel.Const(opsem.StmtReturnRun), v("res")), v("l"), v("g"))
				hC2Eq := rewriteMany(cgCfgTy(), []rewItem{
					{cgStmtTy(), kernel.App(kernel.Const(opsem.StmtReturnRun), v("res")), s1, hS1Eq},
					{cgLocTy(), v("l"), curLoc, hL},
					{cgGTy(), v("g"), curGlob, hG},
				}, func(vs []kernel.Term) kernel.Term { return cgRunCfg(vs[0], vs[1], vs[2]) })
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
			89: func(v func(string) kernel.Term, _ []kernel.Term, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtSeq), kernel.App(kernel.Const(opsem.StmtBranch), v("lbl")), v("s2"))
				if s1nm != opsem.StmtBranch {
					return refuteSubStmt(h.eq(cgCfgTy(), c2, expectedC2), kernel.App(kernel.Const(opsem.StmtBranch), v("lbl")), sA, v("l"), v("g"), eqs[2])
				}
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hS1Eq := h.congrArg(cgStmtTy(), cgStmtTy(), seqS1Proj, sA, stmtDef, hSEq)
				hL, hG := extractLG(sA, v("l"), v("g"), eqs[2])
				c2Ctor := cgRunCfg(kernel.App(kernel.Const(opsem.StmtBranch), v("lbl")), v("l"), v("g"))
				hC2Eq := rewriteMany(cgCfgTy(), []rewItem{
					{cgStmtTy(), kernel.App(kernel.Const(opsem.StmtBranch), v("lbl")), s1, hS1Eq},
					{cgLocTy(), v("l"), curLoc, hL},
					{cgGTy(), v("g"), curGlob, hG},
				}, func(vs []kernel.Term) kernel.Term { return cgRunCfg(vs[0], vs[1], vs[2]) })
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
		}), nil

	case opsem.StmtIf:
		val0, _, _ := e.evalExprGo(s.lh, s.gh, sargs[0])
		_, vargs := AppSpine(val0)
		b, _ := cgDecodeBool(vargs[0])
		ifCondProj := stmtProj(cgExprTy(), sargs[0], 5, 0, nil)
		ifThenProj := stmtProj(cgStmtTy(), sargs[1], 5, 1, nil)
		ifElseProj := stmtProj(cgStmtTy(), sargs[2], 5, 2, nil)
		handleBranch := func(isTrue bool) func(func(string) kernel.Term, []kernel.Term, []kernel.Term, kernel.Term) kernel.Term {
			return func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtIf), v("c"), v("s1"), v("s2"))
				lA := cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"))
				gA := cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, lA, gA, stmtDef, curLoc, curGlob, eqs[2])
				hL, hG := extractLG(sA, lA, gA, eqs[2])
				hLH, hDS, hPan, hVC, hFS := locEqs(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"), hL)
				hGH, hMS, hCS, hAV, hPS, hNA, hObs := globEqs(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"), hG)
				hCond := h.congrArg(cgStmtTy(), cgExprTy(), ifCondProj, sA, stmtDef, hSEq)
				if isTrue != b {
					hVal := deriveValEq(sargs[0], val0, v("lh"), v("gh"), v("c"), kernel.App(kernel.Const(opsem.ValBool), cgBool(isTrue)), prems[2], hLH, hGH, hCond)
					hBEq := Apps(e.c("val_bool_inj"), cgBool(isTrue), cgBool(b), hVal)
					neLem := "false_ne_true"
					if isTrue {
						neLem = "true_ne_false"
					}
					return h.falseRec(h.eq(cgCfgTy(), c2, expectedC2), kernel.App(e.c(neLem), hBEq))
				}
				hVC2 := deriveVCTick(v("vc"), v("tid"), v("vc'"), prems[0], hVC, eqs[1], e.encodeVC(out.next.vc))
				hPS2 := derivePS0(sargs[0], v("ps"), v("vc'"), v("tid"), v("c"), v("ps'"), prems[1], hPS, hCond)
				var chosenA, chosenDst, hChosen kernel.Term
				if isTrue {
					chosenA, chosenDst = v("s1"), sargs[1]
					hChosen = h.congrArg(cgStmtTy(), cgStmtTy(), ifThenProj, sA, stmtDef, hSEq)
				} else {
					chosenA, chosenDst = v("s2"), sargs[2]
					hChosen = h.congrArg(cgStmtTy(), cgStmtTy(), ifElseProj, sA, stmtDef, hSEq)
				}
				c2Ctor := cgRunCfg(chosenA, cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")), cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))
				hC2Eq := rewriteMany(cgCfgTy(), []rewItem{
					{cgStmtTy(), chosenA, chosenDst, hChosen},
					{cgHeapTy(), v("lh"), e.encodeHeap(out.next.lh), hLH},
					{cgListTy(cgDefTy()), v("ds"), cgNil(cgDefTy()), hDS},
					{cgPanTy(), v("pan"), kernel.Const(opsem.PanicNone), hPan},
					{cgVCTy(), v("vc'"), e.encodeVC(out.next.vc), hVC2},
					{cgListTy(cgFrTy()), v("fs"), cgList(cgFrTy(), frameTerms(out.next.fs)...), hFS},
					{cgHeapTy(), v("gh"), e.encodeHeap(out.next.gh), hGH},
					{cgMuMapTy(), v("ms"), e.c("eMu"), hMS},
					{cgChMapTy(), v("cs"), e.c("eCh"), hCS},
					{cgVCMapTy(), v("av"), e.c("eAV"), hAV},
					{cgListTy(cgAccTy()), v("ps'"), ps0, hPS2},
					{cgNatTy(), v("na"), e.internNat(out.next.na), hNA},
					{cgListTy(cgValTy()), v("obs"), e.encodeObs(out.next.obs), hObs},
				}, func(vs []kernel.Term) kernel.Term {
					return cgRunCfg(vs[0], cgLoc(vs[1], vs[2], vs[3], vs[4], vs[5]), cgGlob(vs[6], vs[7], vs[8], vs[9], vs[10], vs[11], vs[12]))
				})
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			}
		}
		return dispatchGroup("if", map[int]func(func(string) kernel.Term, []kernel.Term, []kernel.Term, kernel.Term) kernel.Term{
			12: handleBranch(true),
			13: handleBranch(false),
			14: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtIf), v("c"), v("s1"), v("s2"))
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hCond := h.congrArg(cgStmtTy(), cgExprTy(), ifCondProj, sA, stmtDef, hSEq)
				ng0, _ := e.noGlobalExprProof(sargs[0])
				ngA := h.eqSubst(cgExprTy(), e.c("NoGlobalExpr"), sargs[0], v("c"), h.eqSymm(cgExprTy(), v("c"), sargs[0], hCond), ng0)
				return h.falseRec(h.eq(cgCfgTy(), c2, expectedC2), Apps(e.c("hasExprRace_false"),
					kernel.App(kernel.Const(opsem.GlobalPending), v("g")), kernel.App(kernel.Const(opsem.LocalVC), v("l")), v("tid"), v("c"), prems[0], ngA))
			},
		}), nil

	case opsem.StmtFor:
		condExpr, hasCond, _ := cgDecodeOpt(sargs[0])
		forOptProj := stmtProj(cgOptTy(cgExprTy()), sargs[0], 6, 0, nil)
		forBodyProj := stmtProj(cgStmtTy(), sargs[1], 6, 1, nil)
		if !hasCond {
			return dispatchGroup("for_none", map[int]func(func(string) kernel.Term, []kernel.Term, []kernel.Term, kernel.Term) kernel.Term{
				17: func(v func(string) kernel.Term, _ []kernel.Term, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
					sA := Apps(kernel.Const(opsem.StmtFor), cgNone(cgExprTy()), v("b"))
					hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
					hBody := h.congrArg(cgStmtTy(), cgStmtTy(), forBodyProj, sA, stmtDef, hSEq)
					hL, hG := extractLG(sA, v("l"), v("g"), eqs[2])
					c2Ctor := cgRunCfg(Apps(kernel.Const(opsem.StmtForRun), cgNone(cgExprTy()), v("b"), v("b")), v("l"), v("g"))
					hC2Eq := rewriteMany(cgCfgTy(), []rewItem{
						{cgStmtTy(), v("b"), sargs[1], hBody},
						{cgLocTy(), v("l"), curLoc, hL},
						{cgGTy(), v("g"), curGlob, hG},
					}, func(vs []kernel.Term) kernel.Term {
						return cgRunCfg(Apps(kernel.Const(opsem.StmtForRun), cgNone(cgExprTy()), vs[0], vs[0]), vs[1], vs[2])
					})
					return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
				},
			}), nil
		}
		val0, _, _ := e.evalExprGo(s.lh, s.gh, condExpr)
		_, vargs := AppSpine(val0)
		b, _ := cgDecodeBool(vargs[0])
		mkForCase := func(isTrue bool) func(func(string) kernel.Term, []kernel.Term, []kernel.Term, kernel.Term) kernel.Term {
			return func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtFor), cgSome(cgExprTy(), v("c")), v("b"))
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hL, hG := extractLG(sA, v("l"), v("g"), eqs[2])
				hOpt := h.congrArg(cgStmtTy(), cgOptTy(cgExprTy()), forOptProj, sA, stmtDef, hSEq)
				hCond := h.congrArg(cgOptTy(cgExprTy()), cgExprTy(), optExprVal(condExpr), cgSome(cgExprTy(), v("c")), sargs[0], hOpt)
				hBody := h.congrArg(cgStmtTy(), cgStmtTy(), forBodyProj, sA, stmtDef, hSEq)
				if isTrue != b {
					hLH := h.congrArg(cgLocTy(), cgHeapTy(), kernel.Const(opsem.LocalLocals), v("l"), curLoc, hL)
					hGH := h.congrArg(cgGTy(), cgHeapTy(), kernel.Const(opsem.GlobalHeap), v("g"), curGlob, hG)
					hVal := deriveValEq(condExpr, val0, kernel.App(kernel.Const(opsem.LocalLocals), v("l")), kernel.App(kernel.Const(opsem.GlobalHeap), v("g")), v("c"), kernel.App(kernel.Const(opsem.ValBool), cgBool(isTrue)), prems[0], hLH, hGH, hCond)
					hBEq := Apps(e.c("val_bool_inj"), cgBool(isTrue), cgBool(b), hVal)
					neLem := "false_ne_true"
					if isTrue {
						neLem = "true_ne_false"
					}
					return h.falseRec(h.eq(cgCfgTy(), c2, expectedC2), kernel.App(e.c(neLem), hBEq))
				}
				if isTrue {
					c2Ctor := cgRunCfg(Apps(kernel.Const(opsem.StmtForRun), cgSome(cgExprTy(), v("c")), v("b"), v("b")), v("l"), v("g"))
					hC2Eq := rewriteMany(cgCfgTy(), []rewItem{
						{cgExprTy(), v("c"), condExpr, hCond},
						{cgStmtTy(), v("b"), sargs[1], hBody},
						{cgLocTy(), v("l"), curLoc, hL},
						{cgGTy(), v("g"), curGlob, hG},
					}, func(vs []kernel.Term) kernel.Term {
						return cgRunCfg(Apps(kernel.Const(opsem.StmtForRun), cgSome(cgExprTy(), vs[0]), vs[1], vs[1]), vs[2], vs[3])
					})
					return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
				}
				c2Ctor := cgRunCfg(kernel.Const(opsem.StmtSkip), v("l"), v("g"))
				hC2Eq := rewriteMany(cgCfgTy(), []rewItem{
					{cgLocTy(), v("l"), curLoc, hL},
					{cgGTy(), v("g"), curGlob, hG},
				}, func(vs []kernel.Term) kernel.Term {
					return cgRunCfg(kernel.Const(opsem.StmtSkip), vs[0], vs[1])
				})
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			}
		}
		return dispatchGroup("for_some", map[int]func(func(string) kernel.Term, []kernel.Term, []kernel.Term, kernel.Term) kernel.Term{
			15: mkForCase(true),
			16: mkForCase(false),
		}), nil

	case opsem.StmtForRun:
		cOptRaw, bodyRaw, curRaw := sargs[0], sargs[1], sargs[2]
		cOpt := e.intern("oc", cgOptTy(cgExprTy()), cOptRaw)
		body := e.intern("st", cgStmtTy(), bodyRaw)
		cur := e.intern("st", cgStmtTy(), curRaw)
		chd, _ := AppSpine(curRaw)
		cnm, _ := cgConstName(chd)
		var subDet kernel.Term
		var subOut *stepOutcome
		if cnm != opsem.StmtSkip && cnm != opsem.StmtBranch && cnm != opsem.StmtReturnRun {
			subS := s.clone()
			subS.stmt = curRaw
			var err error
			subOut, err = e.stepStmtGo(pDef, funcs, subS)
			if err != nil {
				return nil, err
			}
			subDet, err = e.proveStmtDet(pDef, funcs, subS, subOut)
			if err != nil {
				return nil, err
			}
		}
		frCProj := stmtProj(cgOptTy(cgExprTy()), cOpt, 28, 0, nil)
		frBProj := stmtProj(cgStmtTy(), body, 28, 1, nil)
		frCurProj := stmtProj(cgStmtTy(), cur, 28, 2, nil)
		refuteCur := func(goal, curA, sA, lA, gA, hCfgEq kernel.Term) kernel.Term {
			hSEq := Apps(e.c("cfg_run_inj_s"), sA, lA, gA, stmtDef, curLoc, curGlob, hCfgEq)
			hCurEq := h.congrArg(cgStmtTy(), cgStmtTy(), frCurProj, sA, stmtDef, hSEq)
			return h.falseRec(goal, Apps(e.c("stmt_ne_by_tag"), curA, cur, h.refl(cgBoolTy(), cgBool(false)), hCurEq))
		}
		return dispatchGroup("forRun", map[int]func(func(string) kernel.Term, []kernel.Term, []kernel.Term, kernel.Term) kernel.Term{
			90: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtForRun), v("c"), v("b"), v("cur"))
				goal := h.eq(cgCfgTy(), c2, expectedC2)
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hC := h.congrArg(cgStmtTy(), cgOptTy(cgExprTy()), frCProj, sA, stmtDef, hSEq)
				hB := h.congrArg(cgStmtTy(), cgStmtTy(), frBProj, sA, stmtDef, hSEq)
				hCur := h.congrArg(cgStmtTy(), cgStmtTy(), frCurProj, sA, stmtDef, hSEq)
				if cnm == opsem.StmtBranch || cnm == opsem.StmtReturnRun {
					hCan := h.eqSubst(cgStmtTy(), h.lam("x", cgStmtTy(), func(x kernel.Term) kernel.Term {
						return h.eq(cgBoolTy(), kernel.App(kernel.Const(opsem.CanSeqLeft), x), cgBool(true))
					}), v("cur"), cur, hCur, prems[0])
					return h.falseRec(goal, kernel.App(e.c("false_ne_true"), hCan))
				}
				hL, hG := extractLG(sA, v("l"), v("g"), eqs[2])
				c1Sub := cgRunCfg(v("cur"), v("l"), v("g"))
				c1Sub0 := cgRunCfg(cur, curLoc, curGlob)
				c2Sub := cgRunCfg(v("cur'"), v("l'"), v("g'"))
				hC1Sub := Apps(e.c("congr_cfg_run"), v("cur"), cur, v("l"), curLoc, v("g"), curGlob, hCur, hL, hG)
				st1 := h.eqSubst(cgProgTy(), h.lam("x", cgProgTy(), func(x kernel.Term) kernel.Term { return cgStep(x, v("tid"), c1Sub, c2Sub) }), v("p"), pDef, eqs[0], prems[1])
				st2 := h.eqSubst(cgNatTy(), h.lam("x", cgNatTy(), func(x kernel.Term) kernel.Term { return cgStep(pDef, x, c1Sub, c2Sub) }), v("tid"), EncodeNat(0), eqs[1], st1)
				st3 := h.eqSubst(cgCfgTy(), h.lam("x", cgCfgTy(), func(x kernel.Term) kernel.Term { return cgStep(pDef, EncodeNat(0), x, c2Sub) }), c1Sub, c1Sub0, hC1Sub, st2)
				if cnm == opsem.StmtSkip {
					return h.falseRec(goal, Apps(e.c("StepInv"), pDef, EncodeNat(0), c1Sub0, c2Sub, st3))
				}
				hSubEq := Apps(subDet, c2Sub, st3)
				hCurP := Apps(e.c("cfg_run_inj_s"), v("cur'"), v("l'"), v("g'"), subOut.next.stmt, e.encodeLoc(subOut.next), e.encodeGlobWithPS(subOut.next, ps0), hSubEq)
				hLp := Apps(e.c("cfg_run_inj_l"), v("cur'"), v("l'"), v("g'"), subOut.next.stmt, e.encodeLoc(subOut.next), e.encodeGlobWithPS(subOut.next, ps0), hSubEq)
				hGp := Apps(e.c("cfg_run_inj_g"), v("cur'"), v("l'"), v("g'"), subOut.next.stmt, e.encodeLoc(subOut.next), e.encodeGlobWithPS(subOut.next, ps0), hSubEq)
				c2Ctor := cgRunCfg(Apps(kernel.Const(opsem.StmtForRun), v("c"), v("b"), v("cur'")), v("l'"), v("g'"))
				hC2Eq := rewriteMany(cgCfgTy(), []rewItem{
					{cgOptTy(cgExprTy()), v("c"), cOpt, hC},
					{cgStmtTy(), v("b"), body, hB},
					{cgStmtTy(), v("cur'"), subOut.next.stmt, hCurP},
					{cgLocTy(), v("l'"), e.encodeLoc(subOut.next), hLp},
					{cgGTy(), v("g'"), e.encodeGlobWithPS(subOut.next, ps0), hGp},
				}, func(vs []kernel.Term) kernel.Term {
					return cgRunCfg(Apps(kernel.Const(opsem.StmtForRun), vs[0], vs[1], vs[2]), vs[3], vs[4])
				})
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
			91: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtForRun), v("c"), v("b"), v("cur"))
				goal := h.eq(cgCfgTy(), c2, expectedC2)
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hCur := h.congrArg(cgStmtTy(), cgStmtTy(), frCurProj, sA, stmtDef, hSEq)
				hL, hG := extractLG(sA, v("l"), v("g"), eqs[2])
				c1Sub := cgRunCfg(v("cur"), v("l"), v("g"))
				c1Sub0 := cgRunCfg(cur, curLoc, curGlob)
				hC1Sub := rewriteMany(cgCfgTy(), []rewItem{
					{cgStmtTy(), v("cur"), cur, hCur},
					{cgLocTy(), v("l"), curLoc, hL},
					{cgGTy(), v("g"), curGlob, hG},
				}, func(vs []kernel.Term) kernel.Term { return cgRunCfg(vs[0], vs[1], vs[2]) })
				st1 := h.eqSubst(cgProgTy(), h.lam("x", cgProgTy(), func(x kernel.Term) kernel.Term { return cgStep(x, v("tid"), c1Sub, kernel.Const(opsem.ConfigUB)) }), v("p"), pDef, eqs[0], prems[0])
				st2 := h.eqSubst(cgNatTy(), h.lam("x", cgNatTy(), func(x kernel.Term) kernel.Term { return cgStep(pDef, x, c1Sub, kernel.Const(opsem.ConfigUB)) }), v("tid"), EncodeNat(0), eqs[1], st1)
				st3 := h.eqSubst(cgCfgTy(), h.lam("x", cgCfgTy(), func(x kernel.Term) kernel.Term { return cgStep(pDef, EncodeNat(0), x, kernel.Const(opsem.ConfigUB)) }), c1Sub, c1Sub0, hC1Sub, st2)
				if cnm == opsem.StmtSkip || cnm == opsem.StmtBranch {
					return h.falseRec(goal, Apps(e.c("StepInv"), pDef, EncodeNat(0), c1Sub0, kernel.Const(opsem.ConfigUB), st3))
				}
				hSubUB := Apps(subDet, kernel.Const(opsem.ConfigUB), st3)
				return h.falseRec(goal, Apps(e.c("cfg_run_ne_ub"), subOut.next.stmt, e.encodeLoc(subOut.next), e.encodeGlobWithPS(subOut.next, ps0),
					h.eqSymm(cgCfgTy(), kernel.Const(opsem.ConfigUB), cgRunCfg(subOut.next.stmt, e.encodeLoc(subOut.next), e.encodeGlobWithPS(subOut.next, ps0)), hSubUB)))
			},
			92: func(v func(string) kernel.Term, _ []kernel.Term, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtForRun), v("c"), v("b"), kernel.Const(opsem.StmtSkip))
				if cnm != opsem.StmtSkip {
					return refuteCur(h.eq(cgCfgTy(), c2, expectedC2), kernel.Const(opsem.StmtSkip), sA, v("l"), v("g"), eqs[2])
				}
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hC := h.congrArg(cgStmtTy(), cgOptTy(cgExprTy()), frCProj, sA, stmtDef, hSEq)
				hB := h.congrArg(cgStmtTy(), cgStmtTy(), frBProj, sA, stmtDef, hSEq)
				hL, hG := extractLG(sA, v("l"), v("g"), eqs[2])
				c2Ctor := cgRunCfg(Apps(kernel.Const(opsem.StmtFor), v("c"), v("b")), v("l"), v("g"))
				hC2Eq := rewriteMany(cgCfgTy(), []rewItem{
					{cgOptTy(cgExprTy()), v("c"), cOpt, hC},
					{cgStmtTy(), v("b"), body, hB},
					{cgLocTy(), v("l"), curLoc, hL},
					{cgGTy(), v("g"), curGlob, hG},
				}, func(vs []kernel.Term) kernel.Term {
					return cgRunCfg(Apps(kernel.Const(opsem.StmtFor), vs[0], vs[1]), vs[2], vs[3])
				})
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
			93: func(v func(string) kernel.Term, _ []kernel.Term, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtForRun), v("c"), v("b"), kernel.App(kernel.Const(opsem.StmtBranch), EncodeNat(0)))
				if cnm != opsem.StmtBranch {
					return refuteCur(h.eq(cgCfgTy(), c2, expectedC2), kernel.App(kernel.Const(opsem.StmtBranch), EncodeNat(0)), sA, v("l"), v("g"), eqs[2])
				}
				hL, hG := extractLG(sA, v("l"), v("g"), eqs[2])
				c2Ctor := cgRunCfg(kernel.Const(opsem.StmtSkip), v("l"), v("g"))
				hC2Eq := rewriteMany(cgCfgTy(), []rewItem{
					{cgLocTy(), v("l"), curLoc, hL},
					{cgGTy(), v("g"), curGlob, hG},
				}, func(vs []kernel.Term) kernel.Term { return cgRunCfg(kernel.Const(opsem.StmtSkip), vs[0], vs[1]) })
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
			94: func(v func(string) kernel.Term, _ []kernel.Term, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtForRun), v("c"), v("b"), kernel.App(kernel.Const(opsem.StmtReturnRun), v("res")))
				if cnm != opsem.StmtReturnRun {
					return refuteCur(h.eq(cgCfgTy(), c2, expectedC2), kernel.App(kernel.Const(opsem.StmtReturnRun), v("res")), sA, v("l"), v("g"), eqs[2])
				}
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hCur := h.congrArg(cgStmtTy(), cgStmtTy(), frCurProj, sA, stmtDef, hSEq)
				hL, hG := extractLG(sA, v("l"), v("g"), eqs[2])
				c2Ctor := cgRunCfg(kernel.App(kernel.Const(opsem.StmtReturnRun), v("res")), v("l"), v("g"))
				hC2Eq := rewriteMany(cgCfgTy(), []rewItem{
					{cgStmtTy(), kernel.App(kernel.Const(opsem.StmtReturnRun), v("res")), cur, hCur},
					{cgLocTy(), v("l"), curLoc, hL},
					{cgGTy(), v("g"), curGlob, hG},
				}, func(vs []kernel.Term) kernel.Term { return cgRunCfg(vs[0], vs[1], vs[2]) })
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
			95: func(v func(string) kernel.Term, _ []kernel.Term, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtForRun), v("c"), v("b"), kernel.App(kernel.Const(opsem.StmtPanicRun), v("ve")))
				return refuteCur(h.eq(cgCfgTy(), c2, expectedC2), kernel.App(kernel.Const(opsem.StmtPanicRun), v("ve")), sA, v("l"), v("g"), eqs[2])
			},
		}), nil

	case opsem.StmtAssert:
		assertProj := stmtProj(cgExprTy(), sargs[0], 24, 0, nil)
		valTrue := kernel.App(kernel.Const(opsem.ValBool), cgBool(true))
		return dispatchGroup("assert", map[int]func(func(string) kernel.Term, []kernel.Term, []kernel.Term, kernel.Term) kernel.Term{
			58: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := kernel.App(kernel.Const(opsem.StmtAssert), v("c"))
				lA := cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"))
				gA := cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, lA, gA, stmtDef, curLoc, curGlob, eqs[2])
				hL, hG := extractLG(sA, lA, gA, eqs[2])
				hLH, hDS, hPan, hVC, hFS := locEqs(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"), hL)
				hGH, hMS, hCS, hAV, hPS, hNA, hObs := globEqs(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"), hG)
				hEx := h.congrArg(cgStmtTy(), cgExprTy(), assertProj, sA, stmtDef, hSEq)
				hVC2 := deriveVCTick(v("vc"), v("tid"), v("vc'"), prems[0], hVC, eqs[1], e.encodeVC(out.next.vc))
				hPS2 := derivePS0(sargs[0], v("ps"), v("vc'"), v("tid"), v("c"), v("ps'"), prems[1], hPS, hEx)
				c2Ctor := cgRunCfg(kernel.Const(opsem.StmtSkip), cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")), cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))
				hC2Eq := buildRunCfgEq(kernel.Const(opsem.StmtSkip), v("lh"), e.encodeHeap(out.next.lh), hLH, v("ds"), hDS, v("pan"), hPan, v("vc'"), e.encodeVC(out.next.vc), hVC2, v("fs"), hFS,
					v("gh"), hGH, v("ms"), hMS, v("cs"), hCS, v("av"), hAV, v("ps'"), hPS2, v("na"), hNA, v("obs"), e.encodeObs(out.next.obs), hObs)
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
			59: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := kernel.App(kernel.Const(opsem.StmtAssert), v("c"))
				lA := cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"))
				gA := cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, lA, gA, stmtDef, curLoc, curGlob, eqs[2])
				hL, hG := extractLG(sA, lA, gA, eqs[2])
				hLH, _, _, _, _ := locEqs(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"), hL)
				hGH, _, _, _, _, _, _ := globEqs(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"), hG)
				hEx := h.congrArg(cgStmtTy(), cgExprTy(), assertProj, sA, stmtDef, hSEq)
				hVal := deriveValEq(sargs[0], valTrue, v("lh"), v("gh"), v("c"), kernel.App(kernel.Const(opsem.ValBool), cgBool(false)), prems[2], hLH, hGH, hEx)
				return h.falseRec(h.eq(cgCfgTy(), c2, expectedC2), kernel.App(e.c("false_ne_true"), Apps(e.c("val_bool_inj"), cgBool(false), cgBool(true), hVal)))
			},
			60: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := kernel.App(kernel.Const(opsem.StmtAssert), v("c"))
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hEx := h.congrArg(cgStmtTy(), cgExprTy(), assertProj, sA, stmtDef, hSEq)
				ng0, _ := e.noGlobalExprProof(sargs[0])
				ngA := h.eqSubst(cgExprTy(), e.c("NoGlobalExpr"), sargs[0], v("c"), h.eqSymm(cgExprTy(), v("c"), sargs[0], hEx), ng0)
				return h.falseRec(h.eq(cgCfgTy(), c2, expectedC2), Apps(e.c("hasExprRace_false"),
					kernel.App(kernel.Const(opsem.GlobalPending), v("g")), kernel.App(kernel.Const(opsem.LocalVC), v("l")), v("tid"), v("c"), prems[0], ngA))
			},
		}), nil

	case opsem.StmtObserve:
		es, _ := cgDecodeList(sargs[0])
		vals0, _, _ := e.evalListGo(s.lh, s.gh, es)
		obsProj := stmtProj(cgListTy(cgExprTy()), sargs[0], 25, 0, nil)
		return dispatchGroup("observe", map[int]func(func(string) kernel.Term, []kernel.Term, []kernel.Term, kernel.Term) kernel.Term{
			61: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := kernel.App(kernel.Const(opsem.StmtObserve), v("es"))
				lA := cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"))
				gA := cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, lA, gA, stmtDef, curLoc, curGlob, eqs[2])
				hL, hG := extractLG(sA, lA, gA, eqs[2])
				hLH, hDS, hPan, hVC, hFS := locEqs(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"), hL)
				hGH, hMS, hCS, hAV, hPS, hNA, hObs := globEqs(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"), hG)
				hEs := h.congrArg(cgStmtTy(), cgListTy(cgExprTy()), obsProj, sA, stmtDef, hSEq)
				hVC2 := deriveVCTick(v("vc"), v("tid"), v("vc'"), prems[0], hVC, eqs[1], e.encodeVC(out.next.vc))
				hPS2 := derivePS0List(es, v("ps"), v("vc'"), v("tid"), v("es"), v("ps'"), prems[1], hPS, hEs)
				hVs := deriveValListEq(es, vals0, v("lh"), v("gh"), v("es"), v("vs"), prems[2], hLH, hGH, hEs)
				obsApp := Apps(kernel.Const(opsem.ListAppend), cgValTy(), v("obs"), v("vs"))
				hObs2 := rewriteMany(cgListTy(cgValTy()), []rewItem{
					{cgListTy(cgValTy()), v("obs"), e.encodeObs(s.obs), hObs},
					{cgListTy(cgValTy()), v("vs"), cgList(cgValTy(), vals0...), hVs},
				}, func(vs []kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.ListAppend), cgValTy(), vs[0], vs[1])
				})
				c2Ctor := cgRunCfg(kernel.Const(opsem.StmtSkip), cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")), cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), obsApp))
				hC2Eq := buildRunCfgEq(kernel.Const(opsem.StmtSkip), v("lh"), e.encodeHeap(out.next.lh), hLH, v("ds"), hDS, v("pan"), hPan, v("vc'"), e.encodeVC(out.next.vc), hVC2, v("fs"), hFS,
					v("gh"), hGH, v("ms"), hMS, v("cs"), hCS, v("av"), hAV, v("ps'"), hPS2, v("na"), hNA, obsApp, e.encodeObs(out.next.obs), hObs2)
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
			62: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := kernel.App(kernel.Const(opsem.StmtObserve), v("es"))
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hEs := h.congrArg(cgStmtTy(), cgListTy(cgExprTy()), obsProj, sA, stmtDef, hSEq)
				ng0, _ := e.noGlobalExprListProof(es)
				ngA := h.eqSubst(cgListTy(cgExprTy()), e.c("NoGlobalExprList"), sargs[0], v("es"), h.eqSymm(cgListTy(cgExprTy()), v("es"), sargs[0], hEs), ng0)
				return h.falseRec(h.eq(cgCfgTy(), c2, expectedC2), Apps(e.c("hasExprListRace_false"),
					kernel.App(kernel.Const(opsem.GlobalPending), v("g")), kernel.App(kernel.Const(opsem.LocalVC), v("l")), v("tid"), v("es"), prems[0], ngA))
			},
		}), nil

	case opsem.StmtCall:
		fid, _ := cgDecodeNat(sargs[1])
		fnInfo := funcs[fid]
		fnDef := e.intern(fmt.Sprintf("fn%d", fid), cgFuncTy(), fnInfo.rawTerm)
		argEs, _ := cgDecodeList(sargs[2])
		argVs0, _, _ := e.evalListGo(s.lh, s.gh, argEs)
		callDstsProj := stmtProj(cgListTy(cgNatTy()), sargs[0], 26, 0, nil)
		callFidProj := stmtProj(cgNatTy(), sargs[1], 26, 1, nil)
		callArgsProj := stmtProj(cgListTy(cgExprTy()), sargs[2], 26, 2, nil)
		return dispatchGroup("call", map[int]func(func(string) kernel.Term, []kernel.Term, []kernel.Term, kernel.Term) kernel.Term{
			63: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtCall), v("dsts"), v("funcId"), v("argEs"))
				lA := cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"))
				gA := cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, lA, gA, stmtDef, curLoc, curGlob, eqs[2])
				hL, hG := extractLG(sA, lA, gA, eqs[2])
				hLH, hDS, hPan, hVC, hFS := locEqs(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"), hL)
				hGH, hMS, hCS, hAV, hPS, hNA, hObs := globEqs(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"), hG)
				hDsts := h.congrArg(cgStmtTy(), cgListTy(cgNatTy()), callDstsProj, sA, stmtDef, hSEq)
				hFid := h.congrArg(cgStmtTy(), cgNatTy(), callFidProj, sA, stmtDef, hSEq)
				hArgs := h.congrArg(cgStmtTy(), cgListTy(cgExprTy()), callArgsProj, sA, stmtDef, hSEq)
				hVC2 := deriveVCTick(v("vc"), v("tid"), v("vc'"), prems[0], hVC, eqs[1], e.encodeVC(out.next.vc))
				hPS2 := derivePS0List(argEs, v("ps"), v("vc'"), v("tid"), v("argEs"), v("ps'"), prems[1], hPS, hArgs)
				// fn = fnDef via FuncLookupEq (prems[2])
				hFL1 := Apps(e.c("funcLookup_det"), v("p"), v("funcId"), cgSome(cgFuncTy(), v("fn")), prems[2])
				hFL2 := rewriteMany(cgOptTy(cgFuncTy()), []rewItem{
					{cgProgTy(), v("p"), pDef, eqs[0]},
					{cgNatTy(), v("funcId"), sargs[1], hFid},
				}, func(vs []kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.LookupFunc), vs[0], vs[1]) })
				hFn := Apps(e.c("opt_func_some_inj"), v("fn"), fnDef,
					h.eqTrans(cgOptTy(cgFuncTy()), cgSome(cgFuncTy(), v("fn")), Apps(kernel.Const(opsem.LookupFunc), v("p"), v("funcId")), cgSome(cgFuncTy(), fnDef), hFL1, hFL2))
				hVs := deriveValListEq(argEs, argVs0, v("lh"), v("gh"), v("argEs"), v("argVs"), prems[3], hLH, hGH, hArgs)
				// calleeH = bindParams [] (Func.params fn) argVs = encodeHeap(out.next.lh)
				hBP1 := Apps(e.c("bindParamsEq_det"), cgNil(cgProdTy(cgNatTy(), cgValTy())), kernel.App(kernel.Const(opsem.FuncParams), v("fn")), v("argVs"), v("calleeH"), prems[4])
				hBP2 := rewriteMany(cgHeapTy(), []rewItem{
					{cgFuncTy(), v("fn"), fnDef, hFn},
					{cgListTy(cgValTy()), v("argVs"), cgList(cgValTy(), argVs0...), hVs},
				}, func(vs []kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.BindParams), cgNil(cgProdTy(cgNatTy(), cgValTy())), kernel.App(kernel.Const(opsem.FuncParams), vs[0]), vs[1])
				})
				hNewH := h.eqTrans(cgHeapTy(), v("calleeH"), Apps(kernel.Const(opsem.BindParams), cgNil(cgProdTy(cgNatTy(), cgValTy())), kernel.App(kernel.Const(opsem.FuncParams), v("fn")), v("argVs")), e.encodeHeap(out.next.lh), hBP1, hBP2)
				frA := Apps(kernel.Const(opsem.CallFrameMk), v("dsts"), v("lh"), v("ds"), v("pan"))
				c2Ctor := cgRunCfg(Apps(kernel.Const(opsem.StmtCallRun), v("dsts"), kernel.App(kernel.Const(opsem.FuncBody), v("fn"))),
					cgLoc(v("calleeH"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), v("vc'"), cgCons(cgFrTy(), frA, v("fs"))),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))
				hC2Eq := rewriteMany(cgCfgTy(), []rewItem{
					{cgListTy(cgNatTy()), v("dsts"), sargs[0], hDsts},
					{cgFuncTy(), v("fn"), fnDef, hFn},
					{cgHeapTy(), v("calleeH"), e.encodeHeap(out.next.lh), hNewH},
					{cgVCTy(), v("vc'"), e.encodeVC(out.next.vc), hVC2},
					{cgHeapTy(), v("lh"), e.encodeHeap(s.lh), hLH},
					{cgListTy(cgDefTy()), v("ds"), cgNil(cgDefTy()), hDS},
					{cgPanTy(), v("pan"), kernel.Const(opsem.PanicNone), hPan},
					{cgListTy(cgFrTy()), v("fs"), cgList(cgFrTy(), frameTerms(s.fs)...), hFS},
					{cgHeapTy(), v("gh"), e.encodeHeap(out.next.gh), hGH},
					{cgMuMapTy(), v("ms"), e.c("eMu"), hMS},
					{cgChMapTy(), v("cs"), e.c("eCh"), hCS},
					{cgVCMapTy(), v("av"), e.c("eAV"), hAV},
					{cgListTy(cgAccTy()), v("ps'"), ps0, hPS2},
					{cgNatTy(), v("na"), e.internNat(out.next.na), hNA},
					{cgListTy(cgValTy()), v("obs"), e.encodeObs(out.next.obs), hObs},
				}, func(vs []kernel.Term) kernel.Term {
					return cgRunCfg(Apps(kernel.Const(opsem.StmtCallRun), vs[0], kernel.App(kernel.Const(opsem.FuncBody), vs[1])),
						cgLoc(vs[2], cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), vs[3], cgCons(cgFrTy(), Apps(kernel.Const(opsem.CallFrameMk), vs[0], vs[4], vs[5], vs[6]), vs[7])),
						cgGlob(vs[8], vs[9], vs[10], vs[11], vs[12], vs[13], vs[14]))
				})
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
			64: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtCall), v("dsts"), v("funcId"), v("argEs"))
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hArgs := h.congrArg(cgStmtTy(), cgListTy(cgExprTy()), callArgsProj, sA, stmtDef, hSEq)
				ng0, _ := e.noGlobalExprListProof(argEs)
				ngA := h.eqSubst(cgListTy(cgExprTy()), e.c("NoGlobalExprList"), sargs[2], v("argEs"), h.eqSymm(cgListTy(cgExprTy()), v("argEs"), sargs[2], hArgs), ng0)
				return h.falseRec(h.eq(cgCfgTy(), c2, expectedC2), Apps(e.c("hasExprListRace_false"),
					kernel.App(kernel.Const(opsem.GlobalPending), v("g")), kernel.App(kernel.Const(opsem.LocalVC), v("l")), v("tid"), v("argEs"), prems[0], ngA))
			},
		}), nil

	case opsem.StmtCallRun:
		dstsT, body := sargs[0], sargs[1]
		bhd, bargs := AppSpine(body)
		bnm, _ := cgConstName(bhd)
		var subDet kernel.Term
		var subOut *stepOutcome
		if bnm != opsem.StmtSkip && bnm != opsem.StmtReturnRun {
			subS := s.clone()
			subS.stmt = body
			var err error
			subOut, err = e.stepStmtGo(pDef, funcs, subS)
			if err != nil {
				return nil, err
			}
			subDet, err = e.proveStmtDet(pDef, funcs, subS, subOut)
			if err != nil {
				return nil, err
			}
		}
		crDstsProj := stmtProj(cgListTy(cgNatTy()), dstsT, 27, 0, nil)
		crBodyProj := stmtProj(cgStmtTy(), body, 27, 1, nil)
		refuteBody := func(goal, bodyA, sA, lA, gA, hCfgEq kernel.Term) kernel.Term {
			hSEq := Apps(e.c("cfg_run_inj_s"), sA, lA, gA, stmtDef, curLoc, curGlob, hCfgEq)
			hB := h.congrArg(cgStmtTy(), cgStmtTy(), crBodyProj, sA, stmtDef, hSEq)
			return h.falseRec(goal, Apps(e.c("stmt_ne_by_tag"), bodyA, body, h.refl(cgBoolTy(), cgBool(false)), hB))
		}
		// Helper to refute non-empty defer list (curLoc has ds = []).
		refuteNonEmptyDefer := func(goal, df, ds, hDS kernel.Term) kernel.Term {
			isNonEmpty := h.lam("xs", cgListTy(cgDefTy()), func(xs kernel.Term) kernel.Term {
				return Apps(kernel.Const(opsem.ListRec, LevelOne), cgDefTy(),
					h.lam("_", cgListTy(cgDefTy()), func(kernel.Term) kernel.Term { return cgBoolTy() }),
					cgBool(false),
					h.lam("_", cgDefTy(), func(kernel.Term) kernel.Term {
						return h.lam("_", cgListTy(cgDefTy()), func(kernel.Term) kernel.Term {
							return h.lam("_", cgBoolTy(), func(kernel.Term) kernel.Term { return cgBool(true) })
						})
					}), xs)
			})
			return h.falseRec(goal, kernel.App(e.c("true_ne_false"),
				h.congrArg(cgListTy(cgDefTy()), cgBoolTy(), isNonEmpty, cgCons(cgDefTy(), df, ds), cgNil(cgDefTy()), hDS)))
		}
		// CallFrame projections from CallFrame.mk dsts savedLh savedDs savedPan
		frSavedLH := func(_ kernel.Term) kernel.Term {
			return h.lam("f", cgFrTy(), func(f kernel.Term) kernel.Term {
				return Apps(kernel.Const(opsem.CallFrameType+".rec", LevelOne),
					h.lam("_", cgFrTy(), func(kernel.Term) kernel.Term { return cgHeapTy() }),
					h.lam("_", cgListTy(cgNatTy()), func(kernel.Term) kernel.Term {
						return h.lam("a", cgHeapTy(), func(a kernel.Term) kernel.Term {
							return h.lam("_", cgListTy(cgDefTy()), func(kernel.Term) kernel.Term { return h.lam("_", cgPanTy(), func(kernel.Term) kernel.Term { return a }) })
						})
					}), f)
			})
		}
		frSavedDS := h.lam("f", cgFrTy(), func(f kernel.Term) kernel.Term {
			return Apps(kernel.Const(opsem.CallFrameType+".rec", LevelOne),
				h.lam("_", cgFrTy(), func(kernel.Term) kernel.Term { return cgListTy(cgDefTy()) }),
				h.lam("_", cgListTy(cgNatTy()), func(kernel.Term) kernel.Term {
					return h.lam("_", cgHeapTy(), func(kernel.Term) kernel.Term {
						return h.lam("a", cgListTy(cgDefTy()), func(a kernel.Term) kernel.Term { return h.lam("_", cgPanTy(), func(kernel.Term) kernel.Term { return a }) })
					})
				}), f)
		})
		frSavedPan := h.lam("f", cgFrTy(), func(f kernel.Term) kernel.Term {
			return Apps(kernel.Const(opsem.CallFrameType+".rec", LevelOne),
				h.lam("_", cgFrTy(), func(kernel.Term) kernel.Term { return cgPanTy() }),
				h.lam("_", cgListTy(cgNatTy()), func(kernel.Term) kernel.Term {
					return h.lam("_", cgHeapTy(), func(kernel.Term) kernel.Term {
						return h.lam("_", cgListTy(cgDefTy()), func(kernel.Term) kernel.Term { return h.lam("a", cgPanTy(), func(a kernel.Term) kernel.Term { return a }) })
					})
				}), f)
		})
		fsHead := func(defF kernel.Term) kernel.Term {
			return h.lam("xs", cgListTy(cgFrTy()), func(xs kernel.Term) kernel.Term {
				return Apps(kernel.Const(opsem.ListRec, LevelOne), cgFrTy(),
					h.lam("_", cgListTy(cgFrTy()), func(kernel.Term) kernel.Term { return cgFrTy() }),
					defF,
					h.lam("x", cgFrTy(), func(x kernel.Term) kernel.Term {
						return h.lam("_", cgListTy(cgFrTy()), func(kernel.Term) kernel.Term { return h.lam("_", cgFrTy(), func(kernel.Term) kernel.Term { return x }) })
					}), xs)
			})
		}
		fsTail := h.lam("xs", cgListTy(cgFrTy()), func(xs kernel.Term) kernel.Term {
			return Apps(kernel.Const(opsem.ListRec, LevelOne), cgFrTy(),
				h.lam("_", cgListTy(cgFrTy()), func(kernel.Term) kernel.Term { return cgListTy(cgFrTy()) }),
				cgNil(cgFrTy()),
				h.lam("_", cgFrTy(), func(kernel.Term) kernel.Term {
					return h.lam("t", cgListTy(cgFrTy()), func(t kernel.Term) kernel.Term { return h.lam("_", cgListTy(cgFrTy()), func(kernel.Term) kernel.Term { return t }) })
				}), xs)
		})
		var resEs []kernel.Term
		var resVs0 []kernel.Term
		if bnm == opsem.StmtReturnRun {
			resEs, _ = cgDecodeList(bargs[0])
			if len(resEs) > 0 {
				resVs0, _, _ = e.evalListGo(s.lh, s.gh, resEs)
			}
		}
		return dispatchGroup("callRun", map[int]func(func(string) kernel.Term, []kernel.Term, []kernel.Term, kernel.Term) kernel.Term{
			65: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtCallRun), v("dsts"), v("b"))
				goal := h.eq(cgCfgTy(), c2, expectedC2)
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hDsts := h.congrArg(cgStmtTy(), cgListTy(cgNatTy()), crDstsProj, sA, stmtDef, hSEq)
				hB := h.congrArg(cgStmtTy(), cgStmtTy(), crBodyProj, sA, stmtDef, hSEq)
				hL, hG := extractLG(sA, v("l"), v("g"), eqs[2])
				c1Sub := cgRunCfg(v("b"), v("l"), v("g"))
				c1Sub0 := cgRunCfg(body, curLoc, curGlob)
				c2Sub := cgRunCfg(v("b'"), v("l'"), v("g'"))
				hC1Sub := Apps(e.c("congr_cfg_run"), v("b"), body, v("l"), curLoc, v("g"), curGlob, hB, hL, hG)
				st1 := h.eqSubst(cgProgTy(), h.lam("x", cgProgTy(), func(x kernel.Term) kernel.Term { return cgStep(x, v("tid"), c1Sub, c2Sub) }), v("p"), pDef, eqs[0], prems[0])
				st2 := h.eqSubst(cgNatTy(), h.lam("x", cgNatTy(), func(x kernel.Term) kernel.Term { return cgStep(pDef, x, c1Sub, c2Sub) }), v("tid"), EncodeNat(0), eqs[1], st1)
				st3 := h.eqSubst(cgCfgTy(), h.lam("x", cgCfgTy(), func(x kernel.Term) kernel.Term { return cgStep(pDef, EncodeNat(0), x, c2Sub) }), c1Sub, c1Sub0, hC1Sub, st2)
				if bnm == opsem.StmtSkip {
					return h.falseRec(goal, Apps(e.c("StepInv"), pDef, EncodeNat(0), c1Sub0, c2Sub, st3))
				}
				if bnm == opsem.StmtReturnRun {
					// Inside CallRun, s.fs is non-empty, while Step on ReturnRun requires either ds != [] or fs == [] (or race).
					gRR := cgGroupByName("returnRun")
					R := h.lams([]hBnd{{"p0", cgProgTy()}, {"tid0", cgNatTy()}, {"c10", cgCfgTy()}, {"c20", cgCfgTy()}}, func(w func(string) kernel.Term) kernel.Term {
						return h.arrs(
							h.eq(cgProgTy(), w("p0"), pDef),
							h.eq(cgNatTy(), w("tid0"), EncodeNat(0)),
							h.eq(cgCfgTy(), w("c10"), c1Sub0),
							h.eq(cgCfgTy(), w("c20"), c2Sub),
							goal,
						)
					})
					gPrf := Apps(e.c("StepInv"), pDef, EncodeNat(0), c1Sub0, c2Sub, st3)
					isNEFr := h.lam("xs", cgListTy(cgFrTy()), func(xs kernel.Term) kernel.Term {
						return Apps(kernel.Const(opsem.ListRec, LevelOne), cgFrTy(), h.lam("_", cgListTy(cgFrTy()), func(kernel.Term) kernel.Term { return cgBoolTy() }),
							cgBool(false), h.lam("_", cgFrTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgListTy(cgFrTy()), func(kernel.Term) kernel.Term { return h.lam("_", cgBoolTy(), func(kernel.Term) kernel.Term { return cgBool(true) }) }) }), xs)
					})
					caseArgs := []kernel.Term{R}
					for _, idx := range gRR.idxs {
						sp := specByIdx[idx]
						caseArgs = append(caseArgs, h.lams(sp.binders, func(w func(string) kernel.Term) kernel.Term {
							ps, cl := sp.build(w)
							_, ca := AppSpine(cl)
							return h.lamPrems(ps, func(hs []kernel.Term) kernel.Term {
								return h.lamPrems([]kernel.Term{
									h.eq(cgProgTy(), ca[0], pDef),
									h.eq(cgNatTy(), ca[1], EncodeNat(0)),
									h.eq(cgCfgTy(), ca[2], c1Sub0),
									h.eq(cgCfgTy(), ca[3], c2Sub),
								}, func(es2 []kernel.Term) kernel.Term {
									switch idx {
									case 44:
										df := Apps(kernel.Const(opsem.DeferFrameMk), w("funcId"), w("argVs"))
										l0 := cgLoc(w("lh"), cgCons(cgDefTy(), df, w("rest")), w("pan"), w("vc"), w("fs"))
										hL0 := Apps(e.c("cfg_run_inj_l"), kernel.App(kernel.Const(opsem.StmtReturnRun), w("res")), l0, w("g"), body, curLoc, curGlob, es2[2])
										hDS0 := h.congrArg(cgLocTy(), cgListTy(cgDefTy()), kernel.Const(opsem.LocalDefers), l0, curLoc, hL0)
										return refuteNonEmptyDefer(goal, df, w("rest"), hDS0)
									case 45, 47:
										// fs = [] contradicts s.fs != []
										var s0 kernel.Term
										var g0 kernel.Term
										if idx == 45 {
											s0 = kernel.App(kernel.Const(opsem.StmtReturnRun), cgCons(cgExprTy(), w("re"), w("rest")))
											g0 = cgGlob(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs"))
										} else {
											s0 = kernel.App(kernel.Const(opsem.StmtReturnRun), cgNil(cgExprTy()))
											g0 = w("g")
										}
										l0 := cgLoc(w("lh"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), w("vc"), cgNil(cgFrTy()))
										hL0 := Apps(e.c("cfg_run_inj_l"), s0, l0, g0, body, curLoc, curGlob, es2[2])
										hFS0 := h.congrArg(cgLocTy(), cgListTy(cgFrTy()), kernel.Const(opsem.LocalFrames), l0, curLoc, hL0)
										return h.falseRec(goal, kernel.App(e.c("false_ne_true"), h.congrArg(cgListTy(cgFrTy()), cgBoolTy(), isNEFr, cgNil(cgFrTy()), cgList(cgFrTy(), frameTerms(s.fs)...), hFS0)))
									default: // 46: StepReturnDoneRace
										resC := cgCons(cgExprTy(), w("re"), w("rest"))
										s0 := kernel.App(kernel.Const(opsem.StmtReturnRun), resC)
										l0 := cgLoc(w("lh"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), w("vc"), cgNil(cgFrTy()))
										hS0 := Apps(e.c("cfg_run_inj_s"), s0, l0, w("g"), body, curLoc, curGlob, es2[2])
										hRes0 := h.congrArg(cgStmtTy(), cgListTy(cgExprTy()), stmtProj(cgListTy(cgExprTy()), bargs[0], 9, 0, nil), s0, body, hS0)
										ng0, _ := e.noGlobalExprListProof(resEs)
										ngA := h.eqSubst(cgListTy(cgExprTy()), e.c("NoGlobalExprList"), bargs[0], resC, h.eqSymm(cgListTy(cgExprTy()), resC, bargs[0], hRes0), ng0)
										return h.falseRec(goal, Apps(e.c("hasExprListRace_false"),
											kernel.App(kernel.Const(opsem.GlobalPending), w("g")), w("vc'"), w("tid"), resC, hs[1], ngA))
									}
								})
							})
						}))
					}
					return Apps(Apps(gPrf, caseArgs...), h.refl(cgProgTy(), pDef), h.refl(cgNatTy(), EncodeNat(0)), h.refl(cgCfgTy(), c1Sub0), h.refl(cgCfgTy(), c2Sub))
				}
				hSubEq := Apps(subDet, c2Sub, st3)
				hBp := Apps(e.c("cfg_run_inj_s"), v("b'"), v("l'"), v("g'"), subOut.next.stmt, e.encodeLoc(subOut.next), e.encodeGlobWithPS(subOut.next, ps0), hSubEq)
				hLp := Apps(e.c("cfg_run_inj_l"), v("b'"), v("l'"), v("g'"), subOut.next.stmt, e.encodeLoc(subOut.next), e.encodeGlobWithPS(subOut.next, ps0), hSubEq)
				hGp := Apps(e.c("cfg_run_inj_g"), v("b'"), v("l'"), v("g'"), subOut.next.stmt, e.encodeLoc(subOut.next), e.encodeGlobWithPS(subOut.next, ps0), hSubEq)
				c2Ctor := cgRunCfg(Apps(kernel.Const(opsem.StmtCallRun), v("dsts"), v("b'")), v("l'"), v("g'"))
				hC2Eq := rewriteMany(cgCfgTy(), []rewItem{
					{cgListTy(cgNatTy()), v("dsts"), dstsT, hDsts},
					{cgStmtTy(), v("b'"), subOut.next.stmt, hBp},
					{cgLocTy(), v("l'"), e.encodeLoc(subOut.next), hLp},
					{cgGTy(), v("g'"), e.encodeGlobWithPS(subOut.next, ps0), hGp},
				}, func(vs []kernel.Term) kernel.Term {
					return cgRunCfg(Apps(kernel.Const(opsem.StmtCallRun), vs[0], vs[1]), vs[2], vs[3])
				})
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
			66: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtCallRun), v("dsts"), v("b"))
				goal := h.eq(cgCfgTy(), c2, expectedC2)
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hB := h.congrArg(cgStmtTy(), cgStmtTy(), crBodyProj, sA, stmtDef, hSEq)
				hL, hG := extractLG(sA, v("l"), v("g"), eqs[2])
				c1Sub := cgRunCfg(v("b"), v("l"), v("g"))
				c1Sub0 := cgRunCfg(body, curLoc, curGlob)
				hC1Sub := Apps(e.c("congr_cfg_run"), v("b"), body, v("l"), curLoc, v("g"), curGlob, hB, hL, hG)
				st1 := h.eqSubst(cgProgTy(), h.lam("x", cgProgTy(), func(x kernel.Term) kernel.Term { return cgStep(x, v("tid"), c1Sub, kernel.Const(opsem.ConfigUB)) }), v("p"), pDef, eqs[0], prems[0])
				st2 := h.eqSubst(cgNatTy(), h.lam("x", cgNatTy(), func(x kernel.Term) kernel.Term { return cgStep(pDef, x, c1Sub, kernel.Const(opsem.ConfigUB)) }), v("tid"), EncodeNat(0), eqs[1], st1)
				st3 := h.eqSubst(cgCfgTy(), h.lam("x", cgCfgTy(), func(x kernel.Term) kernel.Term { return cgStep(pDef, EncodeNat(0), x, kernel.Const(opsem.ConfigUB)) }), c1Sub, c1Sub0, hC1Sub, st2)
				if bnm == opsem.StmtSkip {
					return h.falseRec(goal, Apps(e.c("StepInv"), pDef, EncodeNat(0), c1Sub0, kernel.Const(opsem.ConfigUB), st3))
				}
				if bnm == opsem.StmtReturnRun {
					// Same as 65: Step on ReturnRun with s.fs != [] and ds == [] is impossible!
					gRR := cgGroupByName("returnRun")
					R := h.lams([]hBnd{{"p0", cgProgTy()}, {"tid0", cgNatTy()}, {"c10", cgCfgTy()}, {"c20", cgCfgTy()}}, func(w func(string) kernel.Term) kernel.Term {
						return h.arrs(
							h.eq(cgProgTy(), w("p0"), pDef),
							h.eq(cgNatTy(), w("tid0"), EncodeNat(0)),
							h.eq(cgCfgTy(), w("c10"), c1Sub0),
							h.eq(cgCfgTy(), w("c20"), kernel.Const(opsem.ConfigUB)),
							goal,
						)
					})
					gPrf := Apps(e.c("StepInv"), pDef, EncodeNat(0), c1Sub0, kernel.Const(opsem.ConfigUB), st3)
					isNEFr := h.lam("xs", cgListTy(cgFrTy()), func(xs kernel.Term) kernel.Term {
						return Apps(kernel.Const(opsem.ListRec, LevelOne), cgFrTy(), h.lam("_", cgListTy(cgFrTy()), func(kernel.Term) kernel.Term { return cgBoolTy() }),
							cgBool(false), h.lam("_", cgFrTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgListTy(cgFrTy()), func(kernel.Term) kernel.Term { return h.lam("_", cgBoolTy(), func(kernel.Term) kernel.Term { return cgBool(true) }) }) }), xs)
					})
					caseArgs := []kernel.Term{R}
					for _, idx := range gRR.idxs {
						sp := specByIdx[idx]
						caseArgs = append(caseArgs, h.lams(sp.binders, func(w func(string) kernel.Term) kernel.Term {
							ps, cl := sp.build(w)
							_, ca := AppSpine(cl)
							return h.lamPrems(ps, func(hs []kernel.Term) kernel.Term {
								return h.lamPrems([]kernel.Term{
									h.eq(cgProgTy(), ca[0], pDef),
									h.eq(cgNatTy(), ca[1], EncodeNat(0)),
									h.eq(cgCfgTy(), ca[2], c1Sub0),
									h.eq(cgCfgTy(), ca[3], kernel.Const(opsem.ConfigUB)),
								}, func(es2 []kernel.Term) kernel.Term {
									switch idx {
									case 44:
										df := Apps(kernel.Const(opsem.DeferFrameMk), w("funcId"), w("argVs"))
										l0 := cgLoc(w("lh"), cgCons(cgDefTy(), df, w("rest")), w("pan"), w("vc"), w("fs"))
										hL0 := Apps(e.c("cfg_run_inj_l"), kernel.App(kernel.Const(opsem.StmtReturnRun), w("res")), l0, w("g"), body, curLoc, curGlob, es2[2])
										hDS0 := h.congrArg(cgLocTy(), cgListTy(cgDefTy()), kernel.Const(opsem.LocalDefers), l0, curLoc, hL0)
										return refuteNonEmptyDefer(goal, df, w("rest"), hDS0)
									case 45, 47:
										var s0 kernel.Term
										var g0 kernel.Term
										if idx == 45 {
											s0 = kernel.App(kernel.Const(opsem.StmtReturnRun), cgCons(cgExprTy(), w("re"), w("rest")))
											g0 = cgGlob(w("gh"), w("ms"), w("cs"), w("av"), w("ps"), w("na"), w("obs"))
										} else {
											s0 = kernel.App(kernel.Const(opsem.StmtReturnRun), cgNil(cgExprTy()))
											g0 = w("g")
										}
										l0 := cgLoc(w("lh"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), w("vc"), cgNil(cgFrTy()))
										hL0 := Apps(e.c("cfg_run_inj_l"), s0, l0, g0, body, curLoc, curGlob, es2[2])
										hFS0 := h.congrArg(cgLocTy(), cgListTy(cgFrTy()), kernel.Const(opsem.LocalFrames), l0, curLoc, hL0)
										return h.falseRec(goal, kernel.App(e.c("false_ne_true"), h.congrArg(cgListTy(cgFrTy()), cgBoolTy(), isNEFr, cgNil(cgFrTy()), cgList(cgFrTy(), frameTerms(s.fs)...), hFS0)))
									default: // 46
										resC := cgCons(cgExprTy(), w("re"), w("rest"))
										s0 := kernel.App(kernel.Const(opsem.StmtReturnRun), resC)
										l0 := cgLoc(w("lh"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), w("vc"), cgNil(cgFrTy()))
										hS0 := Apps(e.c("cfg_run_inj_s"), s0, l0, w("g"), body, curLoc, curGlob, es2[2])
										hRes0 := h.congrArg(cgStmtTy(), cgListTy(cgExprTy()), stmtProj(cgListTy(cgExprTy()), bargs[0], 9, 0, nil), s0, body, hS0)
										ng0, _ := e.noGlobalExprListProof(resEs)
										ngA := h.eqSubst(cgListTy(cgExprTy()), e.c("NoGlobalExprList"), bargs[0], resC, h.eqSymm(cgListTy(cgExprTy()), resC, bargs[0], hRes0), ng0)
										return h.falseRec(goal, Apps(e.c("hasExprListRace_false"),
											kernel.App(kernel.Const(opsem.GlobalPending), w("g")), w("vc'"), w("tid"), resC, hs[1], ngA))
									}
								})
							})
						}))
					}
					return Apps(Apps(gPrf, caseArgs...), h.refl(cgProgTy(), pDef), h.refl(cgNatTy(), EncodeNat(0)), h.refl(cgCfgTy(), c1Sub0), h.refl(cgCfgTy(), kernel.Const(opsem.ConfigUB)))
				}
				hSubUB := Apps(subDet, kernel.Const(opsem.ConfigUB), st3)
				return h.falseRec(goal, Apps(e.c("cfg_run_ne_ub"), subOut.next.stmt, e.encodeLoc(subOut.next), e.encodeGlobWithPS(subOut.next, ps0),
					h.eqSymm(cgCfgTy(), kernel.Const(opsem.ConfigUB), cgRunCfg(subOut.next.stmt, e.encodeLoc(subOut.next), e.encodeGlobWithPS(subOut.next, ps0)), hSubUB)))
			},
			67: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtCallRun), v("dsts"), kernel.App(kernel.Const(opsem.StmtReturnRun), v("res")))
				frA := Apps(kernel.Const(opsem.CallFrameMk), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan"))
				lA := cgLoc(v("calleeH"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), v("vc"), cgCons(cgFrTy(), frA, v("fs")))
				gA := cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
				goal := h.eq(cgCfgTy(), c2, expectedC2)
				if bnm != opsem.StmtReturnRun {
					return refuteBody(goal, kernel.App(kernel.Const(opsem.StmtReturnRun), v("res")), sA, lA, gA, eqs[2])
				}
				fr := s.fs[0]
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, lA, gA, stmtDef, curLoc, curGlob, eqs[2])
				hL, hG := extractLG(sA, lA, gA, eqs[2])
				hLH, _, _, hVC, hFS := locEqs(v("calleeH"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), v("vc"), cgCons(cgFrTy(), frA, v("fs")), hL)
				hGH, hMS, hCS, hAV, hPS, hNA, hObs := globEqs(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"), hG)
				hDsts := h.congrArg(cgStmtTy(), cgListTy(cgNatTy()), crDstsProj, sA, stmtDef, hSEq)
				hB := h.congrArg(cgStmtTy(), cgStmtTy(), crBodyProj, sA, stmtDef, hSEq)
				hRes := h.congrArg(cgStmtTy(), cgListTy(cgExprTy()), stmtProj(cgListTy(cgExprTy()), bargs[0], 9, 0, nil), kernel.App(kernel.Const(opsem.StmtReturnRun), v("res")), body, hB)
				hFr0 := h.congrArg(cgListTy(cgFrTy()), cgFrTy(), fsHead(fr.rawTerm), cgCons(cgFrTy(), frA, v("fs")), cgList(cgFrTy(), frameTerms(s.fs)...), hFS)
				hFsTail := h.congrArg(cgListTy(cgFrTy()), cgListTy(cgFrTy()), fsTail, cgCons(cgFrTy(), frA, v("fs")), cgList(cgFrTy(), frameTerms(s.fs)...), hFS)
				hSavedLH := h.congrArg(cgFrTy(), cgHeapTy(), frSavedLH(fr.rawTerm), frA, fr.rawTerm, hFr0)
				hSavedDS := h.congrArg(cgFrTy(), cgListTy(cgDefTy()), frSavedDS, frA, fr.rawTerm, hFr0)
				hSavedPan := h.congrArg(cgFrTy(), cgPanTy(), frSavedPan, frA, fr.rawTerm, hFr0)
				hVC2 := deriveVCTick(v("vc"), v("tid"), v("vc'"), prems[0], hVC, eqs[1], e.encodeVC(out.next.vc))
				hPS2 := derivePS0List(resEs, v("ps"), v("vc'"), v("tid"), v("res"), v("ps'"), prems[1], hPS, hRes)
				hVs := deriveValListEq(resEs, resVs0, v("calleeH"), v("gh"), v("res"), v("vals"), prems[2], hLH, hGH, hRes)
				hBP1 := Apps(e.c("bindParamsEq_det"), v("savedLh"), v("dsts"), v("vals"), v("savedLh'"), prems[3])
				hBP2 := rewriteMany(cgHeapTy(), []rewItem{
					{cgHeapTy(), v("savedLh"), e.encodeHeap(fr.savedLocals), hSavedLH},
					{cgListTy(cgNatTy()), v("dsts"), dstsT, hDsts},
					{cgListTy(cgValTy()), v("vals"), cgList(cgValTy(), resVs0...), hVs},
				}, func(vs []kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.BindParams), vs[0], vs[1], vs[2]) })
				hRetLH := h.eqTrans(cgHeapTy(), v("savedLh'"), Apps(kernel.Const(opsem.BindParams), v("savedLh"), v("dsts"), v("vals")), e.encodeHeap(out.next.lh), hBP1, hBP2)
				c2Ctor := cgRunCfg(kernel.Const(opsem.StmtSkip), cgLoc(v("savedLh'"), v("savedDs"), v("savedPan"), v("vc'"), v("fs")), cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))
				hC2Eq := buildRunCfgEq(kernel.Const(opsem.StmtSkip), v("savedLh'"), e.encodeHeap(out.next.lh), hRetLH, v("savedDs"), hSavedDS, v("savedPan"), hSavedPan, v("vc'"), e.encodeVC(out.next.vc), hVC2, v("fs"), hFsTail,
					v("gh"), hGH, v("ms"), hMS, v("cs"), hCS, v("av"), hAV, v("ps'"), hPS2, v("na"), hNA, v("obs"), e.encodeObs(out.next.obs), hObs)
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
			68: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtCallRun), v("dsts"), kernel.App(kernel.Const(opsem.StmtReturnRun), v("res")))
				frA := Apps(kernel.Const(opsem.CallFrameMk), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan"))
				lA := cgLoc(v("calleeH"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), v("vc"), cgCons(cgFrTy(), frA, v("fs")))
				goal := h.eq(cgCfgTy(), c2, expectedC2)
				if bnm != opsem.StmtReturnRun {
					return refuteBody(goal, kernel.App(kernel.Const(opsem.StmtReturnRun), v("res")), sA, lA, v("g"), eqs[2])
				}
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, lA, v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hB := h.congrArg(cgStmtTy(), cgStmtTy(), crBodyProj, sA, stmtDef, hSEq)
				hRes := h.congrArg(cgStmtTy(), cgListTy(cgExprTy()), stmtProj(cgListTy(cgExprTy()), bargs[0], 9, 0, nil), kernel.App(kernel.Const(opsem.StmtReturnRun), v("res")), body, hB)
				ng0, _ := e.noGlobalExprListProof(resEs)
				ngA := h.eqSubst(cgListTy(cgExprTy()), e.c("NoGlobalExprList"), bargs[0], v("res"), h.eqSymm(cgListTy(cgExprTy()), v("res"), bargs[0], hRes), ng0)
				return h.falseRec(goal, Apps(e.c("hasExprListRace_false"),
					kernel.App(kernel.Const(opsem.GlobalPending), v("g")), v("vc"), v("tid"), v("res"), prems[0], ngA))
			},
			69: func(v func(string) kernel.Term, _ []kernel.Term, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtCallRun), v("dsts"), kernel.App(kernel.Const(opsem.StmtReturnRun), cgNil(cgExprTy())))
				frA := Apps(kernel.Const(opsem.CallFrameMk), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan"))
				lA := cgLoc(v("calleeH"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), v("vc"), cgCons(cgFrTy(), frA, v("fs")))
				goal := h.eq(cgCfgTy(), c2, expectedC2)
				if bnm != opsem.StmtReturnRun || len(resEs) > 0 {
					if bnm != opsem.StmtReturnRun {
						return refuteBody(goal, kernel.App(kernel.Const(opsem.StmtReturnRun), cgNil(cgExprTy())), sA, lA, v("g"), eqs[2])
					}
					hSEq := Apps(e.c("cfg_run_inj_s"), sA, lA, v("g"), stmtDef, curLoc, curGlob, eqs[2])
					hB := h.congrArg(cgStmtTy(), cgStmtTy(), crBodyProj, sA, stmtDef, hSEq)
					hRes := h.congrArg(cgStmtTy(), cgListTy(cgExprTy()), stmtProj(cgListTy(cgExprTy()), bargs[0], 9, 0, nil), kernel.App(kernel.Const(opsem.StmtReturnRun), cgNil(cgExprTy())), body, hB)
					isNE := h.lam("xs", cgListTy(cgExprTy()), func(xs kernel.Term) kernel.Term {
						return Apps(kernel.Const(opsem.ListRec, LevelOne), cgExprTy(), h.lam("_", cgListTy(cgExprTy()), func(kernel.Term) kernel.Term { return cgBoolTy() }),
							cgBool(false), h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgListTy(cgExprTy()), func(kernel.Term) kernel.Term { return h.lam("_", cgBoolTy(), func(kernel.Term) kernel.Term { return cgBool(true) }) }) }), xs)
					})
					return h.falseRec(goal, kernel.App(e.c("false_ne_true"), h.congrArg(cgListTy(cgExprTy()), cgBoolTy(), isNE, cgNil(cgExprTy()), bargs[0], hRes)))
				}
				fr := s.fs[0]
				hL, hG := extractLG(sA, lA, v("g"), eqs[2])
				_, _, _, hVC, hFS := locEqs(v("calleeH"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), v("vc"), cgCons(cgFrTy(), frA, v("fs")), hL)
				hFr0 := h.congrArg(cgListTy(cgFrTy()), cgFrTy(), fsHead(fr.rawTerm), cgCons(cgFrTy(), frA, v("fs")), cgList(cgFrTy(), frameTerms(s.fs)...), hFS)
				hFsTail := h.congrArg(cgListTy(cgFrTy()), cgListTy(cgFrTy()), fsTail, cgCons(cgFrTy(), frA, v("fs")), cgList(cgFrTy(), frameTerms(s.fs)...), hFS)
				hSavedLH := h.congrArg(cgFrTy(), cgHeapTy(), frSavedLH(fr.rawTerm), frA, fr.rawTerm, hFr0)
				hSavedDS := h.congrArg(cgFrTy(), cgListTy(cgDefTy()), frSavedDS, frA, fr.rawTerm, hFr0)
				hSavedPan := h.congrArg(cgFrTy(), cgPanTy(), frSavedPan, frA, fr.rawTerm, hFr0)
				c2Ctor := cgRunCfg(kernel.Const(opsem.StmtSkip), cgLoc(v("savedLh"), v("savedDs"), v("savedPan"), v("vc"), v("fs")), v("g"))
				hLocEq := Apps(e.c("congr_loc"),
					v("savedLh"), e.encodeHeap(out.next.lh), v("savedDs"), cgNil(cgDefTy()), v("savedPan"), kernel.Const(opsem.PanicNone),
					v("vc"), e.encodeVC(out.next.vc), v("fs"), cgList(cgFrTy(), frameTerms(out.next.fs)...),
					hSavedLH, hSavedDS, hSavedPan, hVC, hFsTail)
				hC2Eq := Apps(e.c("congr_cfg_run"), kernel.Const(opsem.StmtSkip), kernel.Const(opsem.StmtSkip),
					cgLoc(v("savedLh"), v("savedDs"), v("savedPan"), v("vc"), v("fs")), e.encodeLoc(out.next),
					v("g"), curGlob, h.refl(cgStmtTy(), kernel.Const(opsem.StmtSkip)), hLocEq, hG)
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
			70: func(v func(string) kernel.Term, _ []kernel.Term, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtCallRun), v("dsts"), kernel.Const(opsem.StmtSkip))
				frA := Apps(kernel.Const(opsem.CallFrameMk), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan"))
				lA := cgLoc(v("calleeH"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), v("vc"), cgCons(cgFrTy(), frA, v("fs")))
				if bnm != opsem.StmtSkip {
					return refuteBody(h.eq(cgCfgTy(), c2, expectedC2), kernel.Const(opsem.StmtSkip), sA, lA, v("g"), eqs[2])
				}
				fr := s.fs[0]
				hL, hG := extractLG(sA, lA, v("g"), eqs[2])
				_, _, _, hVC, hFS := locEqs(v("calleeH"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), v("vc"), cgCons(cgFrTy(), frA, v("fs")), hL)
				hFr0 := h.congrArg(cgListTy(cgFrTy()), cgFrTy(), fsHead(fr.rawTerm), cgCons(cgFrTy(), frA, v("fs")), cgList(cgFrTy(), frameTerms(s.fs)...), hFS)
				hFsTail := h.congrArg(cgListTy(cgFrTy()), cgListTy(cgFrTy()), fsTail, cgCons(cgFrTy(), frA, v("fs")), cgList(cgFrTy(), frameTerms(s.fs)...), hFS)
				hSavedLH := h.congrArg(cgFrTy(), cgHeapTy(), frSavedLH(fr.rawTerm), frA, fr.rawTerm, hFr0)
				hSavedDS := h.congrArg(cgFrTy(), cgListTy(cgDefTy()), frSavedDS, frA, fr.rawTerm, hFr0)
				hSavedPan := h.congrArg(cgFrTy(), cgPanTy(), frSavedPan, frA, fr.rawTerm, hFr0)
				c2Ctor := cgRunCfg(kernel.Const(opsem.StmtSkip), cgLoc(v("savedLh"), v("savedDs"), v("savedPan"), v("vc"), v("fs")), v("g"))
				hLocEq := Apps(e.c("congr_loc"),
					v("savedLh"), e.encodeHeap(out.next.lh), v("savedDs"), cgNil(cgDefTy()), v("savedPan"), kernel.Const(opsem.PanicNone),
					v("vc"), e.encodeVC(out.next.vc), v("fs"), cgList(cgFrTy(), frameTerms(out.next.fs)...),
					hSavedLH, hSavedDS, hSavedPan, hVC, hFsTail)
				hC2Eq := Apps(e.c("congr_cfg_run"), kernel.Const(opsem.StmtSkip), kernel.Const(opsem.StmtSkip),
					cgLoc(v("savedLh"), v("savedDs"), v("savedPan"), v("vc"), v("fs")), e.encodeLoc(out.next),
					v("g"), curGlob, h.refl(cgStmtTy(), kernel.Const(opsem.StmtSkip)), hLocEq, hG)
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
			71: func(v func(string) kernel.Term, _ []kernel.Term, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtCallRun), v("dsts"), kernel.Const(opsem.StmtSkip))
				df := Apps(kernel.Const(opsem.DeferFrameMk), v("funcId"), v("argVs"))
				lA := cgLoc(v("calleeH"), cgCons(cgDefTy(), df, v("rest")), kernel.Const(opsem.PanicNone), v("vc"), v("fs"))
				hL, _ := extractLG(sA, lA, v("g"), eqs[2])
				_, hDS, _, _, _ := locEqs(v("calleeH"), cgCons(cgDefTy(), df, v("rest")), kernel.Const(opsem.PanicNone), v("vc"), v("fs"), hL)
				return refuteNonEmptyDefer(h.eq(cgCfgTy(), c2, expectedC2), df, v("rest"), hDS)
			},
			72: func(v func(string) kernel.Term, _ []kernel.Term, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := Apps(kernel.Const(opsem.StmtCallRun), v("dsts"), kernel.App(kernel.Const(opsem.StmtPanicRun), v("ve")))
				frA := Apps(kernel.Const(opsem.CallFrameMk), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan"))
				lA := cgLoc(v("calleeH"), cgNil(cgDefTy()), kernel.App(kernel.Const("CoreGo.PanicState.panicking"), v("pv")), v("vc"), cgCons(cgFrTy(), frA, v("fs")))
				return refuteBody(h.eq(cgCfgTy(), c2, expectedC2), kernel.App(kernel.Const(opsem.StmtPanicRun), v("ve")), sA, lA, v("g"), eqs[2])
			},
		}), nil

	case opsem.StmtReturn:
		resEs, _ := cgDecodeList(sargs[0])
		retProj := stmtProj(cgListTy(cgExprTy()), sargs[0], 8, 0, nil)
		if len(resEs) == 0 {
			return dispatchGroup("return_nil", map[int]func(func(string) kernel.Term, []kernel.Term, []kernel.Term, kernel.Term) kernel.Term{
				43: func(v func(string) kernel.Term, _ []kernel.Term, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
					sA := kernel.App(kernel.Const(opsem.StmtReturn), cgNil(cgExprTy()))
					hL, hG := extractLG(sA, v("l"), v("g"), eqs[2])
					c2Ctor := cgRunCfg(kernel.App(kernel.Const(opsem.StmtReturnRun), cgNil(cgExprTy())), v("l"), v("g"))
					hC2Eq := rewriteMany(cgCfgTy(), []rewItem{
						{cgLocTy(), v("l"), curLoc, hL},
						{cgGTy(), v("g"), curGlob, hG},
					}, func(vs []kernel.Term) kernel.Term {
						return cgRunCfg(kernel.App(kernel.Const(opsem.StmtReturnRun), cgNil(cgExprTy())), vs[0], vs[1])
					})
					return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
				},
			}), nil
		}
		return dispatchGroup("return_cons", map[int]func(func(string) kernel.Term, []kernel.Term, []kernel.Term, kernel.Term) kernel.Term{
			42: func(v func(string) kernel.Term, _ []kernel.Term, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				resCons := cgCons(cgExprTy(), v("re"), v("rest"))
				sA := kernel.App(kernel.Const(opsem.StmtReturn), resCons)
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), stmtDef, curLoc, curGlob, eqs[2])
				hRes := h.congrArg(cgStmtTy(), cgListTy(cgExprTy()), retProj, sA, stmtDef, hSEq)
				hL, hG := extractLG(sA, v("l"), v("g"), eqs[2])
				c2Ctor := cgRunCfg(kernel.App(kernel.Const(opsem.StmtReturnRun), resCons), v("l"), v("g"))
				hC2Eq := rewriteMany(cgCfgTy(), []rewItem{
					{cgListTy(cgExprTy()), resCons, sargs[0], hRes},
					{cgLocTy(), v("l"), curLoc, hL},
					{cgGTy(), v("g"), curGlob, hG},
				}, func(vs []kernel.Term) kernel.Term {
					return cgRunCfg(kernel.App(kernel.Const(opsem.StmtReturnRun), vs[0]), vs[1], vs[2])
				})
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
		}), nil

	case opsem.StmtReturnRun:
		resEs, _ := cgDecodeList(sargs[0])
		rrProj := stmtProj(cgListTy(cgExprTy()), sargs[0], 9, 0, nil)
		isNE := h.lam("xs", cgListTy(cgExprTy()), func(xs kernel.Term) kernel.Term {
			return Apps(kernel.Const(opsem.ListRec, LevelOne), cgExprTy(), h.lam("_", cgListTy(cgExprTy()), func(kernel.Term) kernel.Term { return cgBoolTy() }),
				cgBool(false), h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgListTy(cgExprTy()), func(kernel.Term) kernel.Term { return h.lam("_", cgBoolTy(), func(kernel.Term) kernel.Term { return cgBool(true) }) }) }), xs)
		})
		return dispatchGroup("returnRun", map[int]func(func(string) kernel.Term, []kernel.Term, []kernel.Term, kernel.Term) kernel.Term{
			44: func(v func(string) kernel.Term, _ []kernel.Term, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := kernel.App(kernel.Const(opsem.StmtReturnRun), v("res"))
				df := Apps(kernel.Const(opsem.DeferFrameMk), v("funcId"), v("argVs"))
				lA := cgLoc(v("lh"), cgCons(cgDefTy(), df, v("rest")), v("pan"), v("vc"), v("fs"))
				hL, _ := extractLG(sA, lA, v("g"), eqs[2])
				_, hDS, _, _, _ := locEqs(v("lh"), cgCons(cgDefTy(), df, v("rest")), v("pan"), v("vc"), v("fs"), hL)
				isNEDef := h.lam("xs", cgListTy(cgDefTy()), func(xs kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.ListRec, LevelOne), cgDefTy(), h.lam("_", cgListTy(cgDefTy()), func(kernel.Term) kernel.Term { return cgBoolTy() }),
						cgBool(false), h.lam("_", cgDefTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgListTy(cgDefTy()), func(kernel.Term) kernel.Term { return h.lam("_", cgBoolTy(), func(kernel.Term) kernel.Term { return cgBool(true) }) }) }), xs)
				})
				return h.falseRec(h.eq(cgCfgTy(), c2, expectedC2), kernel.App(e.c("true_ne_false"),
					h.congrArg(cgListTy(cgDefTy()), cgBoolTy(), isNEDef, cgCons(cgDefTy(), df, v("rest")), cgNil(cgDefTy()), hDS)))
			},
			45: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				resCons := cgCons(cgExprTy(), v("re"), v("rest"))
				sA := kernel.App(kernel.Const(opsem.StmtReturnRun), resCons)
				lA := cgLoc(v("lh"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), v("vc"), cgNil(cgFrTy()))
				gA := cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
				goal := h.eq(cgCfgTy(), c2, expectedC2)
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, lA, gA, stmtDef, curLoc, curGlob, eqs[2])
				hRes := h.congrArg(cgStmtTy(), cgListTy(cgExprTy()), rrProj, sA, stmtDef, hSEq)
				if len(resEs) == 0 {
					return h.falseRec(goal, kernel.App(e.c("true_ne_false"), h.congrArg(cgListTy(cgExprTy()), cgBoolTy(), isNE, resCons, cgNil(cgExprTy()), hRes)))
				}
				hL, hG := extractLG(sA, lA, gA, eqs[2])
				hLH, _, _, hVC, _ := locEqs(v("lh"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), v("vc"), cgNil(cgFrTy()), hL)
				hGH, hMS, hCS, hAV, hPS, hNA, hObs := globEqs(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"), hG)
				hdEx := h.lam("xs", cgListTy(cgExprTy()), func(xs kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.ListRec, LevelOne), cgExprTy(), h.lam("_", cgListTy(cgExprTy()), func(kernel.Term) kernel.Term { return cgExprTy() }),
						resEs[0], h.lam("x", cgExprTy(), func(x kernel.Term) kernel.Term { return h.lam("_", cgListTy(cgExprTy()), func(kernel.Term) kernel.Term { return h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term { return x }) }) }), xs)
				})
				hE0 := h.congrArg(cgListTy(cgExprTy()), cgExprTy(), hdEx, resCons, sargs[0], hRes)
				hVC2 := deriveVCTick(v("vc"), v("tid"), v("vc'"), prems[0], hVC, eqs[1], e.encodeVC(out.next.vc))
				_ = hVC2
				hPS2 := derivePS0List(resEs, v("ps"), v("vc'"), v("tid"), resCons, v("ps'"), prems[1], hPS, hRes)
				hVal := deriveValEq(resEs[0], out.retVal, v("lh"), v("gh"), v("re"), v("val"), prems[2], hLH, hGH, hE0)
				c2Ctor := Apps(kernel.Const(opsem.ConfigReturned), v("val"), cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))
				hC2Eq := rewriteMany(cgCfgTy(), []rewItem{
					{cgValTy(), v("val"), out.retVal, hVal},
					{cgHeapTy(), v("gh"), e.encodeHeap(out.next.gh), hGH},
					{cgMuMapTy(), v("ms"), e.c("eMu"), hMS},
					{cgChMapTy(), v("cs"), e.c("eCh"), hCS},
					{cgVCMapTy(), v("av"), e.c("eAV"), hAV},
					{cgListTy(cgAccTy()), v("ps'"), ps0, hPS2},
					{cgNatTy(), v("na"), e.internNat(out.next.na), hNA},
					{cgListTy(cgValTy()), v("obs"), e.encodeObs(out.next.obs), hObs},
				}, func(vs []kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.ConfigReturned), vs[0], cgGlob(vs[1], vs[2], vs[3], vs[4], vs[5], vs[6], vs[7]))
				})
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
			46: func(v func(string) kernel.Term, prems, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				resCons := cgCons(cgExprTy(), v("re"), v("rest"))
				sA := kernel.App(kernel.Const(opsem.StmtReturnRun), resCons)
				goal := h.eq(cgCfgTy(), c2, expectedC2)
				hSEq := Apps(e.c("cfg_run_inj_s"), sA, v("l"), v("g"), s.stmt, curLoc, curGlob, eqs[2])
				hRes := h.congrArg(cgStmtTy(), cgListTy(cgExprTy()), rrProj, sA, s.stmt, hSEq)
				if len(resEs) == 0 {
					return h.falseRec(goal, kernel.App(e.c("true_ne_false"), h.congrArg(cgListTy(cgExprTy()), cgBoolTy(), isNE, resCons, cgNil(cgExprTy()), hRes)))
				}
				hdEx := h.lam("xs", cgListTy(cgExprTy()), func(xs kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.ListRec, LevelOne), cgExprTy(), h.lam("_", cgListTy(cgExprTy()), func(kernel.Term) kernel.Term { return cgExprTy() }),
						resEs[0], h.lam("x", cgExprTy(), func(x kernel.Term) kernel.Term { return h.lam("_", cgListTy(cgExprTy()), func(kernel.Term) kernel.Term { return h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term { return x }) }) }), xs)
				})
				hE0 := h.congrArg(cgListTy(cgExprTy()), cgExprTy(), hdEx, resCons, sargs[0], hRes)
				ng0, _ := e.noGlobalExprProof(resEs[0])
				ngA := h.eqSubst(cgExprTy(), e.c("NoGlobalExpr"), resEs[0], v("e0"), h.eqSymm(cgExprTy(), v("e0"), resEs[0], hE0), ng0)
				return h.falseRec(goal, Apps(e.c("hasExprRace_false"),
					kernel.App(kernel.Const(opsem.GlobalPending), v("g")), kernel.App(kernel.Const(opsem.LocalVC), v("l")), v("tid"), v("e0"), prems[0], ngA))
			},
			47: func(v func(string) kernel.Term, _ []kernel.Term, eqs []kernel.Term, c2 kernel.Term) kernel.Term {
				sA := kernel.App(kernel.Const(opsem.StmtReturnRun), cgNil(cgExprTy()))
				lA := cgLoc(v("lh"), cgNil(cgDefTy()), v("pan"), v("vc"), v("fs"))
				goal := h.eq(cgCfgTy(), c2, expectedC2)
				if len(resEs) > 0 {
					hSEq := Apps(e.c("cfg_run_inj_s"), sA, lA, v("g"), s.stmt, curLoc, curGlob, eqs[2])
					hRes := h.congrArg(cgStmtTy(), cgListTy(cgExprTy()), rrProj, sA, s.stmt, hSEq)
					return h.falseRec(goal, kernel.App(e.c("false_ne_true"), h.congrArg(cgListTy(cgExprTy()), cgBoolTy(), isNE, cgNil(cgExprTy()), sargs[0], hRes)))
				}
				_, hG := extractLG(sA, lA, v("g"), eqs[2])
				c2Ctor := Apps(kernel.Const(opsem.ConfigReturned), kernel.Const(opsem.ValUnit), v("g"))
				hC2Eq := h.congrArg(cgGTy(), cgCfgTy(), h.lam("gg", cgGTy(), func(gg kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.ConfigReturned), kernel.Const(opsem.ValUnit), gg)
				}), v("g"), curGlob, hG)
				return finishFromC2Ctor(c2, c2Ctor, eqs[3], hC2Eq)
			},
		}), nil
	}

	_ = refuteStmtTag
	return nil, fmt.Errorf("auto/exec: unsupported statement in proveStmtDet: %s", snm)
}

type execStepRec struct {
	state    *execState
	cfgDef   kernel.Term // Closed SysConfig constant S_i
	fwdDef   kernel.Term // SysStep p S_i S_{i+1} (nil for final state K)
	detDef   kernel.Term // ∀ c', SysStep p S_i c' -> c' = S_{i+1} (or False for K)
	neqDef   kernel.Term // Not (Eq SysConfig S_i S_{i+1}) (nil for final state K)
	obsIndex int         // index into obsChain
}

type execTrace struct {
	pDef       kernel.Term
	entryID    int
	steps      []execStepRec
	obsChain   []kernel.Term // deduplicated ordered prefix chain O_0, ..., O_M
	obsRaw     [][]kernel.Term
	tailDefs   []kernel.Term
	closedDefs []kernel.Term
	traceInDef kernel.Term
}

func (e *execSynth) encodeSysCfgClosed(tag string, s *execState) kernel.Term {
	ps0 := cgNil(cgAccTy())
	g := e.encodeGlobWithPS(s, ps0)
	var raw kernel.Term
	switch s.kind {
	case "running":
		raw = cgSysRun(cgList(cgThTy(), cgTh(EncodeNat(0), e.intern("st", cgStmtTy(), s.stmt), e.encodeLoc(s))), g)
	case "empty":
		raw = cgSysRun(cgNil(cgThTy()), g)
	default:
		raw = kernel.App(kernel.Const(opsem.SysConfigTerminated), g)
	}
	return e.def(tag, cgSysCfgTy(), raw)
}

// proveSysCfgNeq proves Not (Eq SysConfig sA sB) for two distinct concrete states.
func (e *execSynth) proveSysCfgNeq(s1, s2 *execState, c1, c2 kernel.Term) (kernel.Term, error) {
	h := e.h
	// Case 1: running vs terminated
	if s1.kind != "terminated" && s2.kind == "terminated" {
		return h.lam("hq", h.eq(cgSysCfgTy(), c1, c2), func(hq kernel.Term) kernel.Term {
			return kernel.App(e.c("n0_ne_n2"), h.congrArg(cgSysCfgTy(), cgNatTy(), e.c("sysTag"), c1, c2, hq))
		}), nil
	}
	// Case 2: running (1 thread) vs empty (0 threads)
	if s1.kind == "running" && s2.kind == "empty" {
		hasTh := h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term {
			return Apps(kernel.Const(opsem.SysConfigRec, LevelOne),
				h.lam("_", cgSysCfgTy(), func(kernel.Term) kernel.Term { return cgBoolTy() }),
				h.lam("st", cgSysStTy(), func(st kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.SysStateRec, LevelOne),
						h.lam("_", cgSysStTy(), func(kernel.Term) kernel.Term { return cgBoolTy() }),
						h.lam("ths", cgListTy(cgThTy()), func(ths kernel.Term) kernel.Term {
							return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term {
								return Apps(kernel.Const(opsem.ListRec, LevelOne), cgThTy(),
									h.lam("_", cgListTy(cgThTy()), func(kernel.Term) kernel.Term { return cgBoolTy() }),
									cgBool(false),
									h.lam("_", cgThTy(), func(kernel.Term) kernel.Term {
										return h.lam("_", cgListTy(cgThTy()), func(kernel.Term) kernel.Term {
											return h.lam("_", cgBoolTy(), func(kernel.Term) kernel.Term { return cgBool(true) })
										})
									}), ths)
							})
						}), st)
				}),
				cgBool(false),
				h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return cgBool(false) }),
				h.lam("_", cgValTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return cgBool(false) }) }),
				c)
		})
		return h.lam("hq", h.eq(cgSysCfgTy(), c1, c2), func(hq kernel.Term) kernel.Term {
			return kernel.App(e.c("true_ne_false"), h.congrArg(cgSysCfgTy(), cgBoolTy(), hasTh, c1, c2, hq))
		}), nil
	}
	// Case 3: both running — compare VC(0) first, then Stmt depth/size!
	if s1.kind == "running" && s2.kind == "running" {
		vc1, vc2 := 0, 0
		if t, ok := assocLookup(s1.vc, 0); ok {
			vc1, _ = cgDecodeNat(t)
		}
		if t, ok := assocLookup(s2.vc, 0); ok {
			vc2, _ = cgDecodeNat(t)
		}
		if vc1 != vc2 {
			projVC := h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term {
				return Apps(kernel.Const(opsem.SysConfigRec, LevelOne),
					h.lam("_", cgSysCfgTy(), func(kernel.Term) kernel.Term { return cgNatTy() }),
					h.lam("st", cgSysStTy(), func(st kernel.Term) kernel.Term {
						return Apps(kernel.Const(opsem.SysStateRec, LevelOne),
							h.lam("_", cgSysStTy(), func(kernel.Term) kernel.Term { return cgNatTy() }),
							h.lam("ths", cgListTy(cgThTy()), func(ths kernel.Term) kernel.Term {
								return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term {
									return Apps(kernel.Const(opsem.ListRec, LevelOne), cgThTy(),
										h.lam("_", cgListTy(cgThTy()), func(kernel.Term) kernel.Term { return cgNatTy() }),
										EncodeNat(0),
										h.lam("th", cgThTy(), func(th kernel.Term) kernel.Term {
											return h.lam("_", cgListTy(cgThTy()), func(kernel.Term) kernel.Term {
												return h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term {
													loc := Apps(kernel.Const(opsem.ThreadStateRec, LevelOne),
														h.lam("_", cgThTy(), func(kernel.Term) kernel.Term { return cgLocTy() }),
														h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term {
															return h.lam("_", cgStmtTy(), func(kernel.Term) kernel.Term { return h.lam("l", cgLocTy(), func(l kernel.Term) kernel.Term { return l }) })
														}), th)
													return Apps(kernel.Const(opsem.VCGet), kernel.App(kernel.Const(opsem.LocalVC), loc), EncodeNat(0))
												})
											})
										}), ths)
								})
							}), st)
					}),
					EncodeNat(0),
					h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return EncodeNat(0) }),
					h.lam("_", cgValTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return EncodeNat(0) }) }),
					c)
			})
			return h.lam("hq", h.eq(cgSysCfgTy(), c1, c2), func(hq kernel.Term) kernel.Term {
				pred := h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.NatBeq), e.internNat(vc1), kernel.App(projVC, c))
				})
				return kernel.App(e.c("true_ne_false"), h.congrArg(cgSysCfgTy(), cgBoolTy(), pred, c1, c2, hq))
			}), nil
		}
		// Compare Stmt via stmtHash (recursive Nat structural hash of Stmt)!
		stmtSize := e.ensureStmtSize()
		projSize := h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term {
			return Apps(kernel.Const(opsem.SysConfigRec, LevelOne),
				h.lam("_", cgSysCfgTy(), func(kernel.Term) kernel.Term { return cgNatTy() }),
				h.lam("st", cgSysStTy(), func(st kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.SysStateRec, LevelOne),
						h.lam("_", cgSysStTy(), func(kernel.Term) kernel.Term { return cgNatTy() }),
						h.lam("ths", cgListTy(cgThTy()), func(ths kernel.Term) kernel.Term {
							return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term {
								return Apps(kernel.Const(opsem.ListRec, LevelOne), cgThTy(),
									h.lam("_", cgListTy(cgThTy()), func(kernel.Term) kernel.Term { return cgNatTy() }),
									EncodeNat(0),
									h.lam("th", cgThTy(), func(th kernel.Term) kernel.Term {
										return h.lam("_", cgListTy(cgThTy()), func(kernel.Term) kernel.Term {
											return h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term {
												st0 := Apps(kernel.Const(opsem.ThreadStateRec, LevelOne),
													h.lam("_", cgThTy(), func(kernel.Term) kernel.Term { return cgStmtTy() }),
													h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term {
														return h.lam("s", cgStmtTy(), func(s kernel.Term) kernel.Term { return h.lam("_", cgLocTy(), func(kernel.Term) kernel.Term { return s }) })
													}), th)
												return kernel.App(stmtSize, st0)
											})
										})
									}), ths)
							})
						}), st)
				}),
				EncodeNat(0),
				h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return EncodeNat(0) }),
				h.lam("_", cgValTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return EncodeNat(0) }) }),
				c)
		})
		sz1 := computeStmtSize(s1.stmt)
		sz2 := computeStmtSize(s2.stmt)
		if sz1 != sz2 {
			return h.lam("hq", h.eq(cgSysCfgTy(), c1, c2), func(hq kernel.Term) kernel.Term {
				pred := h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term {
					return Apps(kernel.Const(opsem.NatBeq), e.internNat(sz1), kernel.App(projSize, c))
				})
				return kernel.App(e.c("true_ne_false"), h.congrArg(cgSysCfgTy(), cgBoolTy(), pred, c1, c2, hq))
			}), nil
		}
	}
	return nil, fmt.Errorf("auto/exec: could not distinguish consecutive states for liveness")
}

func computeStmtSize(st kernel.Term) int {
	hd, args := AppSpine(st)
	nm, _ := cgConstName(hd)
	switch nm {
	case opsem.StmtSkip:
		return 1
	case opsem.StmtSeq:
		return 2 + computeStmtSize(args[0]) + computeStmtSize(args[1])
	case opsem.StmtIf:
		return 3 + computeStmtSize(args[1]) + computeStmtSize(args[2])
	case opsem.StmtFor:
		return 4 + computeStmtSize(args[1])
	case opsem.StmtCallRun:
		return 5 + computeStmtSize(args[1])
	case opsem.StmtForRun:
		return 6 + computeStmtSize(args[1]) + computeStmtSize(args[2])
	case opsem.StmtReturn:
		return 7
	case opsem.StmtReturnRun:
		return 8
	case opsem.StmtDecl:
		return 9
	case opsem.StmtAssign:
		return 10
	case opsem.StmtCall:
		return 11
	case opsem.StmtAssert:
		return 12
	case opsem.StmtObserve:
		return 13
	case opsem.StmtBranch:
		return 14
	default:
		return 15
	}
}

func (e *execSynth) ensureStmtSize() kernel.Term {
	if c, ok := e.defs[e.prefix+"stmtSize"]; ok {
		return c
	}
	h := e.h
	add := func(a, b kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.NatAdd), a, b) }
	mk := func(n int, tys ...kernel.Term) kernel.Term {
		cur := e.internNat(n)
		for i := len(tys) - 1; i >= 0; i-- {
			ty := tys[i]
			c := cur
			cur = h.lam("_", ty, func(kernel.Term) kernel.Term { return c })
		}
		return cur
	}
	return e.def(e.prefix+"stmtSize", h.arr(cgStmtTy(), cgNatTy()),
		h.lam("s", cgStmtTy(), func(s kernel.Term) kernel.Term {
			args := []kernel.Term{
				h.lam("_", cgStmtTy(), func(kernel.Term) kernel.Term { return cgNatTy() }),
				e.internNat(1), // 0 skip
				mk(9, cgNatTy(), cgTyTy(), cgOptTy(cgExprTy())), // 1 decl
				mk(10, cgExprTy(), cgExprTy()),                  // 2 assign
				mk(15, cgExprTy()),                              // 3 expr
				h.lams([]hBnd{{"_", cgStmtTy()}, {"_", cgStmtTy()}, {"a", cgNatTy()}, {"b", cgNatTy()}}, func(v func(string) kernel.Term) kernel.Term {
					return add(e.internNat(2), add(v("a"), v("b")))
				}), // 4 seq
				h.lams([]hBnd{{"_", cgExprTy()}, {"_", cgStmtTy()}, {"_", cgStmtTy()}, {"a", cgNatTy()}, {"b", cgNatTy()}}, func(v func(string) kernel.Term) kernel.Term {
					return add(e.internNat(3), add(v("a"), v("b")))
				}), // 5 if
				h.lams([]hBnd{{"_", cgOptTy(cgExprTy())}, {"_", cgStmtTy()}, {"a", cgNatTy()}}, func(v func(string) kernel.Term) kernel.Term {
					return add(e.internNat(4), v("a"))
				}), // 6 for
				mk(15, cgListTy(cgArmTy())),          // 7 select
				mk(7, cgListTy(cgExprTy())),          // 8 return
				mk(8, cgListTy(cgExprTy())),          // 9 returnRun
				mk(15, cgExprTy(), cgExprTy()),       // 10 send
				mk(15, cgExprTy()),                   // 11 close
				mk(15, cgNatTy(), cgListTy(cgExprTy())),
				mk(15, cgNatTy(), cgListTy(cgExprTy())),
				mk(15, cgExprTy()),
				mk(15, cgExprTy()),
				mk(15, cgExprTy()),
				mk(15, cgExprTy()),
				mk(15, cgNatTy(), cgExprTy()),
				mk(15, cgNatTy(), cgNatTy()),
				mk(15, cgNatTy(), cgNatTy(), cgExprTy()),
				mk(15, cgNatTy(), cgNatTy(), cgExprTy(), cgExprTy()),
				mk(15, cgNatTy(), cgStmtTy(), cgNatTy()),
				mk(14, cgNatTy()), // 23 branch
				mk(12, cgExprTy()),
				mk(13, cgListTy(cgExprTy())),
				mk(11, cgListTy(cgNatTy()), cgNatTy(), cgListTy(cgExprTy())),
				h.lams([]hBnd{{"_", cgListTy(cgNatTy())}, {"_", cgStmtTy()}, {"a", cgNatTy()}}, func(v func(string) kernel.Term) kernel.Term {
					return add(e.internNat(5), v("a"))
				}), // 27 callRun
				h.lams([]hBnd{{"_", cgOptTy(cgExprTy())}, {"_", cgStmtTy()}, {"_", cgStmtTy()}, {"a", cgNatTy()}, {"b", cgNatTy()}}, func(v func(string) kernel.Term) kernel.Term {
					return add(e.internNat(6), add(v("a"), v("b")))
				}), // 28 forRun
				mk(15, cgNatTy(), cgNatTy(), cgExprTy()),
				mk(15, cgNatTy(), cgNatTy()),
				mk(15, cgExprTy(), cgNatTy()),
				mk(15, cgNatTy(), cgExprTy(), cgTyTy()),
				mk(15, cgNatTy(), cgExprTy()),
				mk(15, cgExprTy(), cgExprTy()),
				mk(15, cgNatTy(), cgExprTy(), cgNatTy()),
				mk(15, cgNatTy(), cgExprTy(), cgNatTy(), cgExprTy()),
				s,
			}
			return Apps(kernel.Const(opsem.StmtRec, LevelOne), args...)
		}))
}

// execAndBuildTrace symbolically-concretely executes entryID in pDef up to maxSteps,
// emitting S_i, fwd_i, det_i, neq_i, Tail_i, closed_i, and trace_in_tail0!
func (e *execSynth) execAndBuildTrace(obTag string, pDef kernel.Term, funcs map[int]cgFuncInfo, globals []kernel.Term, entryID int, maxSteps int, needLiveness bool) (*execTrace, error) {
	if len(globals) > 0 {
		return nil, fmt.Errorf("auto/exec: package globals (%d) not yet supported in automated trace synthesis", len(globals))
	}
	fnInfo, ok := funcs[entryID]
	if !ok {
		return nil, fmt.Errorf("auto/exec: entry function id %d not found in embedded program", entryID)
	}
	if maxSteps <= 0 {
		maxSteps = 2000
	}
	e.ensureProveHelpers()
	h := e.h
	ps0 := cgNil(cgAccTy())

	cur := &execState{
		kind: "running",
		stmt: fnInfo.body,
	}

	tr := &execTrace{
		pDef:    pDef,
		entryID: entryID,
	}

	internObsIdx := func(obs []kernel.Term) int {
		enc := e.encodeObs(obs)
		for i, o := range tr.obsChain {
			if kernel.TermsAlphaEq(o, enc) {
				return i
			}
		}
		idx := len(tr.obsChain)
		tr.obsChain = append(tr.obsChain, enc)
		tr.obsRaw = append(tr.obsRaw, append([]kernel.Term(nil), obs...))
		return idx
	}

	for stepIdx := 0; stepIdx <= maxSteps; stepIdx++ {
		if err := e.checkDeadline(); err != nil {
			return nil, err
		}
		cfgDef := e.encodeSysCfgClosed(fmt.Sprintf("%s%s_S_%d", e.prefix, obTag, stepIdx), cur)
		rec := execStepRec{
			state:    cur.clone(),
			cfgDef:   cfgDef,
			obsIndex: internObsIdx(cur.obs),
		}
		tr.steps = append(tr.steps, rec)
		if cur.kind == "terminated" {
			break
		}
		if stepIdx == maxSteps {
			return nil, fmt.Errorf("step limit (%d) exceeded before termination", maxSteps)
		}

		// Advance one SysStep!
		switch cur.kind {
		case "empty":
			next := cur.clone()
			next.kind = "terminated"
			cur = next
		case "running":
			shd, _ := AppSpine(cur.stmt)
			if snm, _ := cgConstName(shd); snm == opsem.StmtSkip {
				next := cur.clone()
				next.kind = "empty"
				cur = next
			} else {
				out, err := e.stepStmtGo(pDef, funcs, cur)
				if err != nil {
					return nil, fmt.Errorf("step %d: %w", stepIdx, err)
				}
				cur = out.next
			}
		}
	}

	K := len(tr.steps) - 1
	// Now emit fwd_i, det_i, neq_i for i = 0 .. K.
	for i := 0; i < K; i++ {
		if err := e.checkDeadline(); err != nil {
			return nil, err
		}
		s := tr.steps[i].state
		nextS := tr.steps[i+1].state
		cI := tr.steps[i].cfgDef
		cNext := tr.steps[i+1].cfgDef

		switch s.kind {
		case "empty":
			gT := e.encodeGlobWithPS(s, ps0)
			tr.steps[i].fwdDef = e.def(fmt.Sprintf("%s%s_fwd_%d", e.prefix, obTag, i),
				cgSysStep(pDef, cI, cNext),
				Apps(kernel.Const(opsem.SysStepTerminate), pDef, gT))
			tr.steps[i].detDef = e.def(fmt.Sprintf("%s%s_det_%d", e.prefix, obTag, i),
				h.pi("c2", cgSysCfgTy(), func(c2 kernel.Term) kernel.Term {
					return h.arr(cgSysStep(pDef, cI, c2), h.eq(cgSysCfgTy(), c2, cNext))
				}),
				h.lam("c2", cgSysCfgTy(), func(c2 kernel.Term) kernel.Term {
					return h.lam("hss", cgSysStep(pDef, cI, c2), func(hss kernel.Term) kernel.Term {
						return Apps(e.c("sysStep_empty"), pDef, gT, c2, hss)
					})
				}))
		case "running":
			shd, _ := AppSpine(s.stmt)
			snm, _ := cgConstName(shd)
			gT := e.encodeGlobWithPS(s, ps0)
			lT := e.encodeLoc(s)
			if snm == opsem.StmtSkip {
				tr.steps[i].fwdDef = e.def(fmt.Sprintf("%s%s_fwd_%d", e.prefix, obTag, i),
					cgSysStep(pDef, cI, cNext),
					Apps(kernel.Const(opsem.SysStepDoneSkip), pDef, cgNil(cgThTy()), cgNil(cgThTy()), EncodeNat(0), e.encodeHeap(s.lh), e.encodeVC(s.vc), gT))
				tr.steps[i].detDef = e.def(fmt.Sprintf("%s%s_det_%d", e.prefix, obTag, i),
					h.pi("c2", cgSysCfgTy(), func(c2 kernel.Term) kernel.Term {
						return h.arr(cgSysStep(pDef, cI, c2), h.eq(cgSysCfgTy(), c2, cNext))
					}),
					h.lam("c2", cgSysCfgTy(), func(c2 kernel.Term) kernel.Term {
						return h.lam("hss", cgSysStep(pDef, cI, c2), func(hss kernel.Term) kernel.Term {
							R := h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term { return h.eq(cgSysCfgTy(), c, cNext) })
							skipFail := func(c2Cfg kernel.Term, hst kernel.Term, goal kernel.Term) kernel.Term {
								return h.falseRec(goal, Apps(e.c("StepInv"), pDef, EncodeNat(0), cgRunCfg(kernel.Const(opsem.StmtSkip), lT, gT), c2Cfg, hst))
							}
							return Apps(e.c("sysStep_single"), pDef, EncodeNat(0), kernel.Const(opsem.StmtSkip), lT, gT, c2, R,
								MkTrueIntro(),
								h.lams([]hBnd{{"s'", cgStmtTy()}, {"l'", cgLocTy()}, {"g'", cgGTy()}}, func(w func(string) kernel.Term) kernel.Term {
									return h.lam("hst", cgStep(pDef, EncodeNat(0), cgRunCfg(kernel.Const(opsem.StmtSkip), lT, gT), cgRunCfg(w("s'"), w("l'"), w("g'"))), func(hst kernel.Term) kernel.Term {
										return skipFail(cgRunCfg(w("s'"), w("l'"), w("g'")), hst, kernel.App(R, cgSysRun(cgList(cgThTy(), cgTh(EncodeNat(0), w("s'"), w("l'"))), w("g'"))))
									})
								}),
								h.lam("hst", cgStep(pDef, EncodeNat(0), cgRunCfg(kernel.Const(opsem.StmtSkip), lT, gT), kernel.Const(opsem.ConfigUB)), func(hst kernel.Term) kernel.Term {
									return skipFail(kernel.Const(opsem.ConfigUB), hst, kernel.App(R, kernel.Const(opsem.SysConfigUB)))
								}),
								h.lams([]hBnd{{"_", cgHeapTy()}, {"_", cgVCTy()}}, func(func(string) kernel.Term) kernel.Term {
									return h.lam("_", h.eq(cgThTy(), cgTh(EncodeNat(0), kernel.Const(opsem.StmtSkip), cgLoc(kernel.Var(1), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), kernel.Var(0), cgNil(cgFrTy()))), cgTh(EncodeNat(0), kernel.Const(opsem.StmtSkip), lT)), func(kernel.Term) kernel.Term {
										return h.refl(cgSysCfgTy(), cNext)
									})
								}),
								h.lams([]hBnd{{"rv", cgValTy()}, {"g'", cgGTy()}}, func(w func(string) kernel.Term) kernel.Term {
									return h.lam("hst", cgStep(pDef, EncodeNat(0), cgRunCfg(kernel.Const(opsem.StmtSkip), lT, gT), Apps(kernel.Const(opsem.ConfigReturned), w("rv"), w("g'"))), func(hst kernel.Term) kernel.Term {
										return skipFail(Apps(kernel.Const(opsem.ConfigReturned), w("rv"), w("g'")), hst, kernel.App(R, cgSysRun(cgNil(cgThTy()), w("g'"))))
									})
								}),
								h.lams([]hBnd{{"pv", cgValTy()}, {"g'", cgGTy()}}, func(w func(string) kernel.Term) kernel.Term {
									return h.lam("hst", cgStep(pDef, EncodeNat(0), cgRunCfg(kernel.Const(opsem.StmtSkip), lT, gT), Apps(kernel.Const(opsem.ConfigPanicked), w("pv"), w("g'"))), func(hst kernel.Term) kernel.Term {
										return skipFail(Apps(kernel.Const(opsem.ConfigPanicked), w("pv"), w("g'")), hst, kernel.App(R, Apps(kernel.Const(opsem.SysConfigPanicked), w("pv"), w("g'"))))
									})
								}),
								hss)
						})
					}))
			} else {
				out, err := e.stepStmtGo(pDef, funcs, s)
				if err != nil {
					return nil, err
				}
				stepDet, err := e.proveStmtDet(pDef, funcs, s, out)
				if err != nil {
					return nil, err
				}
				stepDetDef := e.def(fmt.Sprintf("%s%s_sdet_%d", e.prefix, obTag, i),
					h.pi("c2", cgCfgTy(), func(c2 kernel.Term) kernel.Term {
						exp := cgRunCfg(nextS.stmt, e.encodeLoc(nextS), e.encodeGlobWithPS(nextS, ps0))
						if out.isRet {
							exp = Apps(kernel.Const(opsem.ConfigReturned), out.retVal, e.encodeGlobWithPS(nextS, ps0))
						}
						return h.arr(cgStep(pDef, EncodeNat(0), cgRunCfg(s.stmt, lT, gT), c2), h.eq(cgCfgTy(), c2, exp))
					}), stepDet)

				if out.isRet {
					tr.steps[i].fwdDef = e.def(fmt.Sprintf("%s%s_fwd_%d", e.prefix, obTag, i),
						cgSysStep(pDef, cI, cNext),
						Apps(kernel.Const(opsem.SysStepDoneReturned), pDef, cgNil(cgThTy()), cgNil(cgThTy()), EncodeNat(0), s.stmt, lT, out.retVal, gT, e.encodeGlobWithPS(nextS, ps0), out.fwdStep(ps0)))
				} else {
					tr.steps[i].fwdDef = e.def(fmt.Sprintf("%s%s_fwd_%d", e.prefix, obTag, i),
						cgSysStep(pDef, cI, cNext),
						Apps(kernel.Const(opsem.SysStepThread), pDef, cgNil(cgThTy()), cgNil(cgThTy()), EncodeNat(0), s.stmt, nextS.stmt, lT, e.encodeLoc(nextS), gT, e.encodeGlobWithPS(nextS, ps0), out.fwdStep(ps0)))
				}

				tr.steps[i].detDef = e.def(fmt.Sprintf("%s%s_det_%d", e.prefix, obTag, i),
					h.pi("c2", cgSysCfgTy(), func(c2 kernel.Term) kernel.Term {
						return h.arr(cgSysStep(pDef, cI, c2), h.eq(cgSysCfgTy(), c2, cNext))
					}),
					h.lam("c2", cgSysCfgTy(), func(c2 kernel.Term) kernel.Term {
						return h.lam("hss", cgSysStep(pDef, cI, c2), func(hss kernel.Term) kernel.Term {
							R := h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term { return h.eq(cgSysCfgTy(), c, cNext) })
							nextGT := e.encodeGlobWithPS(nextS, ps0)
							nextLT := e.encodeLoc(nextS)
							thStmtProj := h.lam("t", cgThTy(), func(t kernel.Term) kernel.Term {
								return Apps(kernel.Const(opsem.ThreadStateRec, LevelOne), h.lam("_", cgThTy(), func(kernel.Term) kernel.Term { return cgStmtTy() }),
									h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term { return h.lam("a", cgStmtTy(), func(a kernel.Term) kernel.Term { return h.lam("_", cgLocTy(), func(kernel.Term) kernel.Term { return a }) }) }), t)
							})
							hSkipCase := h.lams([]hBnd{{"lh0", cgHeapTy()}, {"vc0", cgVCTy()}}, func(w func(string) kernel.Term) kernel.Term {
								th0 := cgTh(EncodeNat(0), kernel.Const(opsem.StmtSkip), cgLoc(w("lh0"), cgNil(cgDefTy()), kernel.Const(opsem.PanicNone), w("vc0"), cgNil(cgFrTy())))
								return h.lam("hth", h.eq(cgThTy(), th0, cgTh(EncodeNat(0), s.stmt, lT)), func(hth kernel.Term) kernel.Term {
									hSEq := h.congrArg(cgThTy(), cgStmtTy(), thStmtProj, th0, cgTh(EncodeNat(0), s.stmt, lT), hth)
									return h.falseRec(kernel.App(R, cgSysRun(cgNil(cgThTy()), gT)),
										Apps(e.c("stmt_ne_by_tag"), kernel.Const(opsem.StmtSkip), s.stmt, h.refl(cgBoolTy(), cgBool(false)), hSEq))
								})
							})
							var hThCase, hUBCase, hRetCase, hPanCase kernel.Term
							if out.isRet {
								expCfg := Apps(kernel.Const(opsem.ConfigReturned), out.retVal, nextGT)
								hThCase = h.lams([]hBnd{{"s'", cgStmtTy()}, {"l'", cgLocTy()}, {"g'", cgGTy()}}, func(w func(string) kernel.Term) kernel.Term {
									return h.lam("hst", cgStep(pDef, EncodeNat(0), cgRunCfg(s.stmt, lT, gT), cgRunCfg(w("s'"), w("l'"), w("g'"))), func(hst kernel.Term) kernel.Term {
										hEq := Apps(stepDetDef, cgRunCfg(w("s'"), w("l'"), w("g'")), hst)
										return h.falseRec(kernel.App(R, cgSysRun(cgList(cgThTy(), cgTh(EncodeNat(0), w("s'"), w("l'"))), w("g'"))),
											Apps(e.c("cfg_run_ne_ret"), w("s'"), w("l'"), w("g'"), out.retVal, nextGT, hEq))
									})
								})
								hUBCase = h.lam("hst", cgStep(pDef, EncodeNat(0), cgRunCfg(s.stmt, lT, gT), kernel.Const(opsem.ConfigUB)), func(hst kernel.Term) kernel.Term {
									hEq := Apps(stepDetDef, kernel.Const(opsem.ConfigUB), hst)
									return h.falseRec(kernel.App(R, kernel.Const(opsem.SysConfigUB)),
										kernel.App(e.c("n2_ne_n1"), h.congrArg(cgCfgTy(), cgNatTy(), e.c("cfgTag"), expCfg, kernel.Const(opsem.ConfigUB), h.eqSymm(cgCfgTy(), kernel.Const(opsem.ConfigUB), expCfg, hEq))))
								})
								hRetCase = h.lams([]hBnd{{"rv", cgValTy()}, {"g'", cgGTy()}}, func(w func(string) kernel.Term) kernel.Term {
									return h.lam("hst", cgStep(pDef, EncodeNat(0), cgRunCfg(s.stmt, lT, gT), Apps(kernel.Const(opsem.ConfigReturned), w("rv"), w("g'"))), func(hst kernel.Term) kernel.Term {
										hEq := Apps(stepDetDef, Apps(kernel.Const(opsem.ConfigReturned), w("rv"), w("g'")), hst)
										hGp := Apps(e.c("cfg_ret_inj_g"), w("rv"), w("g'"), out.retVal, nextGT, hEq)
										return h.congrArg(cgGTy(), cgSysCfgTy(), h.lam("gg", cgGTy(), func(gg kernel.Term) kernel.Term { return cgSysRun(cgNil(cgThTy()), gg) }), w("g'"), nextGT, hGp)
									})
								})
								hPanCase = h.lams([]hBnd{{"pv", cgValTy()}, {"g'", cgGTy()}}, func(w func(string) kernel.Term) kernel.Term {
									return h.lam("hst", cgStep(pDef, EncodeNat(0), cgRunCfg(s.stmt, lT, gT), Apps(kernel.Const(opsem.ConfigPanicked), w("pv"), w("g'"))), func(hst kernel.Term) kernel.Term {
										hEq := Apps(stepDetDef, Apps(kernel.Const(opsem.ConfigPanicked), w("pv"), w("g'")), hst)
										return h.falseRec(kernel.App(R, Apps(kernel.Const(opsem.SysConfigPanicked), w("pv"), w("g'"))),
											kernel.App(e.c("n2_ne_n3"), h.congrArg(cgCfgTy(), cgNatTy(), e.c("cfgTag"), expCfg, Apps(kernel.Const(opsem.ConfigPanicked), w("pv"), w("g'")),
												h.eqSymm(cgCfgTy(), Apps(kernel.Const(opsem.ConfigPanicked), w("pv"), w("g'")), expCfg, hEq))))
									})
								})
							} else {
								expCfg := cgRunCfg(nextS.stmt, nextLT, nextGT)
								hThCase = h.lams([]hBnd{{"s'", cgStmtTy()}, {"l'", cgLocTy()}, {"g'", cgGTy()}}, func(w func(string) kernel.Term) kernel.Term {
									return h.lam("hst", cgStep(pDef, EncodeNat(0), cgRunCfg(s.stmt, lT, gT), cgRunCfg(w("s'"), w("l'"), w("g'"))), func(hst kernel.Term) kernel.Term {
										hEq := Apps(stepDetDef, cgRunCfg(w("s'"), w("l'"), w("g'")), hst)
										hSp := Apps(e.c("cfg_run_inj_s"), w("s'"), w("l'"), w("g'"), nextS.stmt, nextLT, nextGT, hEq)
										hLp := Apps(e.c("cfg_run_inj_l"), w("s'"), w("l'"), w("g'"), nextS.stmt, nextLT, nextGT, hEq)
										hGp := Apps(e.c("cfg_run_inj_g"), w("s'"), w("l'"), w("g'"), nextS.stmt, nextLT, nextGT, hEq)
										// Rewrite s', l', g' into cNext
										r1 := h.congrArg(cgStmtTy(), cgSysCfgTy(), h.lam("x", cgStmtTy(), func(x kernel.Term) kernel.Term { return cgSysRun(cgList(cgThTy(), cgTh(EncodeNat(0), x, w("l'"))), w("g'")) }), w("s'"), nextS.stmt, hSp)
										r2 := h.congrArg(cgLocTy(), cgSysCfgTy(), h.lam("x", cgLocTy(), func(x kernel.Term) kernel.Term { return cgSysRun(cgList(cgThTy(), cgTh(EncodeNat(0), nextS.stmt, x)), w("g'")) }), w("l'"), nextLT, hLp)
										r3 := h.congrArg(cgGTy(), cgSysCfgTy(), h.lam("x", cgGTy(), func(x kernel.Term) kernel.Term { return cgSysRun(cgList(cgThTy(), cgTh(EncodeNat(0), nextS.stmt, nextLT)), x) }), w("g'"), nextGT, hGp)
										return h.eqTrans(cgSysCfgTy(), cgSysRun(cgList(cgThTy(), cgTh(EncodeNat(0), w("s'"), w("l'"))), w("g'")),
											cgSysRun(cgList(cgThTy(), cgTh(EncodeNat(0), nextS.stmt, nextLT)), w("g'")), cNext,
											h.eqTrans(cgSysCfgTy(), cgSysRun(cgList(cgThTy(), cgTh(EncodeNat(0), w("s'"), w("l'"))), w("g'")),
												cgSysRun(cgList(cgThTy(), cgTh(EncodeNat(0), nextS.stmt, w("l'"))), w("g'")),
												cgSysRun(cgList(cgThTy(), cgTh(EncodeNat(0), nextS.stmt, nextLT)), w("g'")), r1, r2),
											r3)
									})
								})
								hUBCase = h.lam("hst", cgStep(pDef, EncodeNat(0), cgRunCfg(s.stmt, lT, gT), kernel.Const(opsem.ConfigUB)), func(hst kernel.Term) kernel.Term {
									hEq := Apps(stepDetDef, kernel.Const(opsem.ConfigUB), hst)
									return h.falseRec(kernel.App(R, kernel.Const(opsem.SysConfigUB)),
										Apps(e.c("cfg_run_ne_ub"), nextS.stmt, nextLT, nextGT, h.eqSymm(cgCfgTy(), kernel.Const(opsem.ConfigUB), expCfg, hEq)))
								})
								hRetCase = h.lams([]hBnd{{"rv", cgValTy()}, {"g'", cgGTy()}}, func(w func(string) kernel.Term) kernel.Term {
									return h.lam("hst", cgStep(pDef, EncodeNat(0), cgRunCfg(s.stmt, lT, gT), Apps(kernel.Const(opsem.ConfigReturned), w("rv"), w("g'"))), func(hst kernel.Term) kernel.Term {
										hEq := Apps(stepDetDef, Apps(kernel.Const(opsem.ConfigReturned), w("rv"), w("g'")), hst)
										return h.falseRec(kernel.App(R, cgSysRun(cgNil(cgThTy()), w("g'"))),
											Apps(e.c("cfg_run_ne_ret"), nextS.stmt, nextLT, nextGT, w("rv"), w("g'"),
												h.eqSymm(cgCfgTy(), Apps(kernel.Const(opsem.ConfigReturned), w("rv"), w("g'")), expCfg, hEq)))
									})
								})
								hPanCase = h.lams([]hBnd{{"pv", cgValTy()}, {"g'", cgGTy()}}, func(w func(string) kernel.Term) kernel.Term {
									return h.lam("hst", cgStep(pDef, EncodeNat(0), cgRunCfg(s.stmt, lT, gT), Apps(kernel.Const(opsem.ConfigPanicked), w("pv"), w("g'"))), func(hst kernel.Term) kernel.Term {
										hEq := Apps(stepDetDef, Apps(kernel.Const(opsem.ConfigPanicked), w("pv"), w("g'")), hst)
										return h.falseRec(kernel.App(R, Apps(kernel.Const(opsem.SysConfigPanicked), w("pv"), w("g'"))),
											Apps(e.c("cfg_run_ne_pan"), nextS.stmt, nextLT, nextGT, w("pv"), w("g'"),
												h.eqSymm(cgCfgTy(), Apps(kernel.Const(opsem.ConfigPanicked), w("pv"), w("g'")), expCfg, hEq)))
									})
								})
							}
							return Apps(e.c("sysStep_single"), pDef, EncodeNat(0), s.stmt, lT, gT, c2, R,
								MkTrueIntro(), hThCase, hUBCase, hSkipCase, hRetCase, hPanCase, hss)
						})
					}))
			}
		}

		if needLiveness {
			neqPrf, err := e.proveSysCfgNeq(s, nextS, cI, cNext)
			if err != nil {
				return nil, fmt.Errorf("step %d liveness distinctness: %w", i, err)
			}
			tr.steps[i].neqDef = e.def(fmt.Sprintf("%s%s_neq_%d", e.prefix, obTag, i), MkNot(h.eq(cgSysCfgTy(), cI, cNext)), neqPrf)
		}
	}

	// Final state K: SysConfig.terminated gF
	gF := e.encodeGlobWithPS(tr.steps[K].state, ps0)
	tr.steps[K].detDef = e.def(fmt.Sprintf("%s%s_det_%d", e.prefix, obTag, K),
		h.pi("c2", cgSysCfgTy(), func(c2 kernel.Term) kernel.Term {
			return h.arr(cgSysStep(pDef, tr.steps[K].cfgDef, c2), MkFalse())
		}),
		h.lam("c2", cgSysCfgTy(), func(c2 kernel.Term) kernel.Term {
			return h.lam("hss", cgSysStep(pDef, tr.steps[K].cfgDef, c2), func(hss kernel.Term) kernel.Term {
				return Apps(e.c("sysStep_term"), pDef, gF, c2, hss)
			})
		}))

	// Build Tail_K .. Tail_0 and closed_K .. closed_0!
	tr.tailDefs = make([]kernel.Term, K+1)
	tr.closedDefs = make([]kernel.Term, K+1)

	tr.tailDefs[K] = e.def(fmt.Sprintf("%s%s_Tail_%d", e.prefix, obTag, K), h.arr(cgSysCfgTy(), PropSort),
		h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term { return h.eq(cgSysCfgTy(), c, tr.steps[K].cfgDef) }))
	tr.closedDefs[K] = e.def(fmt.Sprintf("%s%s_closed_%d", e.prefix, obTag, K),
		h.pis([]hBnd{{"c1", cgSysCfgTy()}, {"c2", cgSysCfgTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arrs(kernel.App(tr.tailDefs[K], v("c1")), Apps(kernel.Const(opsem.StepOrStutter), pDef, v("c1"), v("c2")), kernel.App(tr.tailDefs[K], v("c2")))
		}),
		h.lams([]hBnd{{"c1", cgSysCfgTy()}, {"c2", cgSysCfgTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return h.lam("ht", h.eq(cgSysCfgTy(), v("c1"), tr.steps[K].cfgDef), func(ht kernel.Term) kernel.Term {
				return h.lam("hsos", Apps(kernel.Const(opsem.StepOrStutter), pDef, v("c1"), v("c2")), func(hsos kernel.Term) kernel.Term {
					return h.orRec(cgSysStep(pDef, v("c1"), v("c2")), h.eq(cgSysCfgTy(), v("c1"), v("c2")), h.eq(cgSysCfgTy(), v("c2"), tr.steps[K].cfgDef),
						h.lam("hss", cgSysStep(pDef, v("c1"), v("c2")), func(hss kernel.Term) kernel.Term {
							hssK := h.eqSubst(cgSysCfgTy(), h.lam("x", cgSysCfgTy(), func(x kernel.Term) kernel.Term { return cgSysStep(pDef, x, v("c2")) }), v("c1"), tr.steps[K].cfgDef, ht, hss)
							return h.falseRec(h.eq(cgSysCfgTy(), v("c2"), tr.steps[K].cfgDef), Apps(tr.steps[K].detDef, v("c2"), hssK))
						}),
						h.lam("heq", h.eq(cgSysCfgTy(), v("c1"), v("c2")), func(heq kernel.Term) kernel.Term {
							return h.eqTrans(cgSysCfgTy(), v("c2"), v("c1"), tr.steps[K].cfgDef, h.eqSymm(cgSysCfgTy(), v("c1"), v("c2"), heq), ht)
						}),
						hsos)
				})
			})
		}))

	for i := K - 1; i >= 0; i-- {
		cI := tr.steps[i].cfgDef
		nextT := tr.tailDefs[i+1]
		curT := e.def(fmt.Sprintf("%s%s_Tail_%d", e.prefix, obTag, i), h.arr(cgSysCfgTy(), PropSort),
			h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term {
				return MkOr(h.eq(cgSysCfgTy(), c, cI), kernel.App(nextT, c))
			}))
		tr.tailDefs[i] = curT
		tr.closedDefs[i] = e.def(fmt.Sprintf("%s%s_closed_%d", e.prefix, obTag, i),
			h.pis([]hBnd{{"c1", cgSysCfgTy()}, {"c2", cgSysCfgTy()}}, func(v func(string) kernel.Term) kernel.Term {
				return h.arrs(kernel.App(curT, v("c1")), Apps(kernel.Const(opsem.StepOrStutter), pDef, v("c1"), v("c2")), kernel.App(curT, v("c2")))
			}),
			h.lams([]hBnd{{"c1", cgSysCfgTy()}, {"c2", cgSysCfgTy()}}, func(v func(string) kernel.Term) kernel.Term {
				return h.lam("ht", MkOr(h.eq(cgSysCfgTy(), v("c1"), cI), kernel.App(nextT, v("c1"))), func(ht kernel.Term) kernel.Term {
					return h.lam("hsos", Apps(kernel.Const(opsem.StepOrStutter), pDef, v("c1"), v("c2")), func(hsos kernel.Term) kernel.Term {
						goal := MkOr(h.eq(cgSysCfgTy(), v("c2"), cI), kernel.App(nextT, v("c2")))
						return h.orRec(h.eq(cgSysCfgTy(), v("c1"), cI), kernel.App(nextT, v("c1")), goal,
							h.lam("heqI", h.eq(cgSysCfgTy(), v("c1"), cI), func(heqI kernel.Term) kernel.Term {
								return h.orRec(cgSysStep(pDef, v("c1"), v("c2")), h.eq(cgSysCfgTy(), v("c1"), v("c2")), goal,
									h.lam("hss", cgSysStep(pDef, v("c1"), v("c2")), func(hss kernel.Term) kernel.Term {
										hssI := h.eqSubst(cgSysCfgTy(), h.lam("x", cgSysCfgTy(), func(x kernel.Term) kernel.Term { return cgSysStep(pDef, x, v("c2")) }), v("c1"), cI, heqI, hss)
										hC2Next := Apps(tr.steps[i].detDef, v("c2"), hssI)
										var inNext kernel.Term
										if i+1 == K {
											inNext = hC2Next
										} else {
											inNext = MkOrInl(h.eq(cgSysCfgTy(), v("c2"), tr.steps[i+1].cfgDef), kernel.App(tr.tailDefs[i+2], v("c2")), hC2Next)
										}
										return MkOrInr(h.eq(cgSysCfgTy(), v("c2"), cI), kernel.App(nextT, v("c2")), inNext)
									}),
									h.lam("hstut", h.eq(cgSysCfgTy(), v("c1"), v("c2")), func(hstut kernel.Term) kernel.Term {
										return MkOrInl(h.eq(cgSysCfgTy(), v("c2"), cI), kernel.App(nextT, v("c2")),
											h.eqTrans(cgSysCfgTy(), v("c2"), v("c1"), cI, h.eqSymm(cgSysCfgTy(), v("c1"), v("c2"), hstut), heqI))
									}),
									hsos)
							}),
							h.lam("hnext", kernel.App(nextT, v("c1")), func(hnext kernel.Term) kernel.Term {
								return MkOrInr(h.eq(cgSysCfgTy(), v("c2"), cI), kernel.App(nextT, v("c2")),
									Apps(tr.closedDefs[i+1], v("c1"), v("c2"), hnext, hsos))
							}),
							ht)
					})
				})
			}))
	}

	// Prove trace_in_tail0 : ∀ tr, ValidInfTrace pDef tr -> tr 0 = InitSysConfig pDef entryID -> ∀ n, Tail_0 (tr n)
	initCfg := Apps(kernel.Const(opsem.InitSysConfig), pDef, e.internNat(entryID))
	tr.traceInDef = e.def(fmt.Sprintf("%s%s_trace_in", e.prefix, obTag),
		h.pi("tr", cgTrTy(), func(trVar kernel.Term) kernel.Term {
			return h.arrs(
				Apps(kernel.Const(opsem.ValidInfTrace), pDef, trVar),
				h.eq(cgSysCfgTy(), kernel.App(trVar, EncodeNat(0)), initCfg),
				h.pi("n", cgNatTy(), func(n kernel.Term) kernel.Term { return kernel.App(tr.tailDefs[0], kernel.App(trVar, n)) }),
			)
		}),
		h.lam("tr", cgTrTy(), func(trVar kernel.Term) kernel.Term {
			return h.lam("hv", Apps(kernel.Const(opsem.ValidInfTrace), pDef, trVar), func(hv kernel.Term) kernel.Term {
				return h.lam("h0", h.eq(cgSysCfgTy(), kernel.App(trVar, EncodeNat(0)), initCfg), func(h0 kernel.Term) kernel.Term {
					var base kernel.Term
					if K == 0 {
						base = h0
					} else {
						base = MkOrInl(h.eq(cgSysCfgTy(), kernel.App(trVar, EncodeNat(0)), tr.steps[0].cfgDef), kernel.App(tr.tailDefs[1], kernel.App(trVar, EncodeNat(0))), h0)
					}
					return h.lam("n", cgNatTy(), func(n kernel.Term) kernel.Term {
						return Apps(kernel.Const(opsem.NatRec, LevelZero),
							h.lam("k", cgNatTy(), func(k kernel.Term) kernel.Term { return kernel.App(tr.tailDefs[0], kernel.App(trVar, k)) }),
							base,
							h.lam("k", cgNatTy(), func(k kernel.Term) kernel.Term {
								return h.lam("ih", kernel.App(tr.tailDefs[0], kernel.App(trVar, k)), func(ih kernel.Term) kernel.Term {
									return Apps(tr.closedDefs[0], kernel.App(trVar, k), kernel.App(trVar, kernel.App(kernel.Const(opsem.NatSucc), k)), ih, kernel.App(hv, k))
								})
							}), n)
					})
				})
			})
		}))

	return tr, nil
}

// stateSafeProof proves noUB c ∧ ∀ pv g, c ≠ panicked pv g for a concrete non-UB/non-panic state S_i.
func (e *execSynth) stateSafeProof(st *execState, cDef kernel.Term) kernel.Term {
	h := e.h
	noUB := h.lam("hq", h.eq(cgSysCfgTy(), cDef, kernel.Const(opsem.SysConfigUB)), func(hq kernel.Term) kernel.Term {
		if st.kind == "terminated" {
			return kernel.App(e.c("n2_ne_n1"), h.congrArg(cgSysCfgTy(), cgNatTy(), e.c("sysTag"), cDef, kernel.Const(opsem.SysConfigUB), hq))
		}
		return kernel.App(e.c("n0_ne_n1"), h.congrArg(cgSysCfgTy(), cgNatTy(), e.c("sysTag"), cDef, kernel.Const(opsem.SysConfigUB), hq))
	})
	noPan := h.lam("pv", cgValTy(), func(pv kernel.Term) kernel.Term {
		return h.lam("g", cgGTy(), func(g kernel.Term) kernel.Term {
			pan := Apps(kernel.Const(opsem.SysConfigPanicked), pv, g)
			return h.lam("hq", h.eq(cgSysCfgTy(), cDef, pan), func(hq kernel.Term) kernel.Term {
				if st.kind == "terminated" {
					return kernel.App(e.c("n2_ne_n3"), h.congrArg(cgSysCfgTy(), cgNatTy(), e.c("sysTag"), cDef, pan, hq))
				}
				return kernel.App(e.c("n0_ne_n3"), h.congrArg(cgSysCfgTy(), cgNatTy(), e.c("sysTag"), cDef, pan, hq))
			})
		})
	})
	noUBTy := MkNot(h.eq(cgSysCfgTy(), cDef, kernel.Const(opsem.SysConfigUB)))
	noPanTy := h.pi("pv", cgValTy(), func(pv kernel.Term) kernel.Term {
		return h.pi("g", cgGTy(), func(g kernel.Term) kernel.Term { return MkNot(h.eq(cgSysCfgTy(), cDef, Apps(kernel.Const(opsem.SysConfigPanicked), pv, g))) })
	})
	return MkAndIntro(noUBTy, noPanTy, noUB, noPan)
}

// buildSafeOnTail proves ∀ c, Tail_0 c -> noUB c ∧ noPanic c.
func (e *execSynth) buildSafeOnTail(obTag string, tr *execTrace) kernel.Term {
	h := e.h
	K := len(tr.steps) - 1
	safePred := e.def(fmt.Sprintf("%s%s_Safe", e.prefix, obTag), h.arr(cgSysCfgTy(), PropSort),
		h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term {
			return MkAnd(
				MkNot(h.eq(cgSysCfgTy(), c, kernel.Const(opsem.SysConfigUB))),
				h.pi("pv", cgValTy(), func(pv kernel.Term) kernel.Term {
					return h.pi("g", cgGTy(), func(g kernel.Term) kernel.Term {
						return MkNot(h.eq(cgSysCfgTy(), c, Apps(kernel.Const(opsem.SysConfigPanicked), pv, g)))
					})
				}),
			)
		}))
	goods := make([]kernel.Term, K+1)
	goods[K] = e.def(fmt.Sprintf("%s%s_safe_%d", e.prefix, obTag, K),
		h.pi("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term { return h.arr(kernel.App(tr.tailDefs[K], c), kernel.App(safePred, c)) }),
		h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term {
			return h.lam("hq", h.eq(cgSysCfgTy(), c, tr.steps[K].cfgDef), func(hq kernel.Term) kernel.Term {
				return h.eqSubst(cgSysCfgTy(), safePred, tr.steps[K].cfgDef, c, h.eqSymm(cgSysCfgTy(), c, tr.steps[K].cfgDef, hq),
					e.stateSafeProof(tr.steps[K].state, tr.steps[K].cfgDef))
			})
		}))
	for i := K - 1; i >= 0; i-- {
		cI := tr.steps[i].cfgDef
		goods[i] = e.def(fmt.Sprintf("%s%s_safe_%d", e.prefix, obTag, i),
			h.pi("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term { return h.arr(kernel.App(tr.tailDefs[i], c), kernel.App(safePred, c)) }),
			h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term {
				return h.lam("ht", MkOr(h.eq(cgSysCfgTy(), c, cI), kernel.App(tr.tailDefs[i+1], c)), func(ht kernel.Term) kernel.Term {
					return h.orRec(h.eq(cgSysCfgTy(), c, cI), kernel.App(tr.tailDefs[i+1], c), kernel.App(safePred, c),
						h.lam("hq", h.eq(cgSysCfgTy(), c, cI), func(hq kernel.Term) kernel.Term {
							return h.eqSubst(cgSysCfgTy(), safePred, cI, c, h.eqSymm(cgSysCfgTy(), c, cI, hq),
								e.stateSafeProof(tr.steps[i].state, cI))
						}),
						h.lam("hn", kernel.App(tr.tailDefs[i+1], c), func(hn kernel.Term) kernel.Term { return Apps(goods[i+1], c, hn) }),
						ht)
				})
			}))
	}
	return goods[0]
}

// =========================================================================
// Property Class 1: Rung123Safety
// =========================================================================

func (e *execSynth) finishSafety(obTag string, tr *execTrace) kernel.Term {
	h := e.h
	safe0 := e.buildSafeOnTail(obTag, tr)
	initCfg := Apps(kernel.Const(opsem.InitSysConfig), tr.pDef, e.internNat(tr.entryID))
	return h.lam("tr", cgTrTy(), func(trVar kernel.Term) kernel.Term {
		return h.lam("hv", Apps(kernel.Const(opsem.ValidInfTrace), tr.pDef, trVar), func(hv kernel.Term) kernel.Term {
			return h.lam("h0", h.eq(cgSysCfgTy(), kernel.App(trVar, EncodeNat(0)), initCfg), func(h0 kernel.Term) kernel.Term {
				return h.lam("n", cgNatTy(), func(n kernel.Term) kernel.Term {
					return Apps(safe0, kernel.App(trVar, n), Apps(tr.traceInDef, trVar, hv, h0, n))
				})
			})
		})
	})
}

// =========================================================================
// Property Class 2: Rung123KSafety (k=2 and k>2)
// =========================================================================

func (e *execSynth) finishKSafety(obTag string, tr *execTrace, kTraces int) kernel.Term {
	h := e.h
	K := len(tr.steps) - 1
	valListTy := cgListTy(cgValTy())
	obsFinal := tr.obsChain[len(tr.obsChain)-1]

	// Build ObsInChain o := o = O_0 ∨ (o = O_1 ∨ ... ∨ o = O_M)
	obsInChain := func(o kernel.Term) kernel.Term {
		cur := h.eq(valListTy, o, tr.obsChain[len(tr.obsChain)-1])
		for i := len(tr.obsChain) - 2; i >= 0; i-- {
			cur = MkOr(h.eq(valListTy, o, tr.obsChain[i]), cur)
		}
		return cur
	}
	injObsIdx := func(o kernel.Term, idx int, hEq kernel.Term) kernel.Term {
		cur := hEq
		if idx < len(tr.obsChain)-1 {
			// Tail after idx
			tail := h.eq(valListTy, o, tr.obsChain[len(tr.obsChain)-1])
			for j := len(tr.obsChain) - 2; j > idx; j-- {
				tail = MkOr(h.eq(valListTy, o, tr.obsChain[j]), tail)
			}
			cur = MkOrInl(h.eq(valListTy, o, tr.obsChain[idx]), tail, cur)
		}
		for j := idx - 1; j >= 0; j-- {
			tail := h.eq(valListTy, o, tr.obsChain[len(tr.obsChain)-1])
			for r := len(tr.obsChain) - 2; r > j; r-- {
				tail = MkOr(h.eq(valListTy, o, tr.obsChain[r]), tail)
			}
			cur = MkOrInr(h.eq(valListTy, o, tr.obsChain[j]), tail, cur)
		}
		return cur
	}

	// Build StateOK c := noUB ∧ noPan ∧ ObsInChain (obsOf c) ∧ (∀ g, c = terminated g -> GlobalObs g = obsFinal)
	obsPred := e.def(fmt.Sprintf("%s%s_ObsOK", e.prefix, obTag), h.arr(cgSysCfgTy(), PropSort),
		h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term {
			return MkAnd(
				obsInChain(kernel.App(e.c("obsOf"), c)),
				h.pi("g", cgGTy(), func(g kernel.Term) kernel.Term {
					return h.arr(h.eq(cgSysCfgTy(), c, kernel.App(kernel.Const(opsem.SysConfigTerminated), g)),
						h.eq(valListTy, kernel.App(kernel.Const(opsem.GlobalObs), g), obsFinal))
				}),
			)
		}))

	mkStateObsOK := func(idx int) kernel.Term {
		st := tr.steps[idx].state
		cDef := tr.steps[idx].cfgDef
		hObs := injObsIdx(kernel.App(e.c("obsOf"), cDef), tr.steps[idx].obsIndex, h.refl(valListTy, tr.obsChain[tr.steps[idx].obsIndex]))
		var hTerm kernel.Term
		if st.kind == "terminated" {
			gF := e.encodeGlobWithPS(st, cgNil(cgAccTy()))
			hTerm = h.lam("g", cgGTy(), func(g kernel.Term) kernel.Term {
				return h.lam("ht", h.eq(cgSysCfgTy(), cDef, kernel.App(kernel.Const(opsem.SysConfigTerminated), g)), func(ht kernel.Term) kernel.Term {
					hGEq := Apps(e.c("sys_term_inj"), gF, g, ht)
					return h.eqSymm(valListTy, obsFinal, kernel.App(kernel.Const(opsem.GlobalObs), g),
						h.congrArg(cgGTy(), valListTy, kernel.Const(opsem.GlobalObs), gF, g, hGEq))
				})
			})
		} else {
			hTerm = h.lam("g", cgGTy(), func(g kernel.Term) kernel.Term {
				return h.lam("ht", h.eq(cgSysCfgTy(), cDef, kernel.App(kernel.Const(opsem.SysConfigTerminated), g)), func(ht kernel.Term) kernel.Term {
					return h.falseRec(h.eq(valListTy, kernel.App(kernel.Const(opsem.GlobalObs), g), obsFinal),
						kernel.App(e.c("n0_ne_n2"), h.congrArg(cgSysCfgTy(), cgNatTy(), e.c("sysTag"), cDef, kernel.App(kernel.Const(opsem.SysConfigTerminated), g), ht)))
				})
			})
		}
		termTy := h.pi("g", cgGTy(), func(g kernel.Term) kernel.Term {
			return h.arr(h.eq(cgSysCfgTy(), cDef, kernel.App(kernel.Const(opsem.SysConfigTerminated), g)),
				h.eq(valListTy, kernel.App(kernel.Const(opsem.GlobalObs), g), obsFinal))
		})
		return MkAndIntro(obsInChain(kernel.App(e.c("obsOf"), cDef)), termTy, hObs, hTerm)
	}

	obsGoods := make([]kernel.Term, K+1)
	obsGoods[K] = e.def(fmt.Sprintf("%s%s_obsGood_%d", e.prefix, obTag, K),
		h.pi("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term { return h.arr(kernel.App(tr.tailDefs[K], c), kernel.App(obsPred, c)) }),
		h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term {
			return h.lam("hq", h.eq(cgSysCfgTy(), c, tr.steps[K].cfgDef), func(hq kernel.Term) kernel.Term {
				return h.eqSubst(cgSysCfgTy(), obsPred, tr.steps[K].cfgDef, c, h.eqSymm(cgSysCfgTy(), c, tr.steps[K].cfgDef, hq), mkStateObsOK(K))
			})
		}))
	for i := K - 1; i >= 0; i-- {
		cI := tr.steps[i].cfgDef
		obsGoods[i] = e.def(fmt.Sprintf("%s%s_obsGood_%d", e.prefix, obTag, i),
			h.pi("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term { return h.arr(kernel.App(tr.tailDefs[i], c), kernel.App(obsPred, c)) }),
			h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term {
				return h.lam("ht", MkOr(h.eq(cgSysCfgTy(), c, cI), kernel.App(tr.tailDefs[i+1], c)), func(ht kernel.Term) kernel.Term {
					return h.orRec(h.eq(cgSysCfgTy(), c, cI), kernel.App(tr.tailDefs[i+1], c), kernel.App(obsPred, c),
						h.lam("hq", h.eq(cgSysCfgTy(), c, cI), func(hq kernel.Term) kernel.Term {
							return h.eqSubst(cgSysCfgTy(), obsPred, cI, c, h.eqSymm(cgSysCfgTy(), c, cI, hq), mkStateObsOK(i))
						}),
						h.lam("hn", kernel.App(tr.tailDefs[i+1], c), func(hn kernel.Term) kernel.Term { return Apps(obsGoods[i+1], c, hn) }),
						ht)
				})
			}))
	}

	safe0 := e.buildSafeOnTail(obTag, tr)
	kPrefix := func(l1, l2 kernel.Term) kernel.Term {
		return h.ex(valListTy, h.lam("suf", valListTy, func(suf kernel.Term) kernel.Term {
			return h.eq(valListTy, Apps(kernel.Const(opsem.ListAppend), cgValTy(), l1, suf), l2)
		}))
	}

	// Build prefixCompat helper: ∀ o1 o2, ObsInChain o1 -> ObsInChain o2 -> kPrefix o1 o2 ∨ kPrefix o2 o1
	prefHelp := e.def(fmt.Sprintf("%s%s_prefHelp", e.prefix, obTag),
		h.pis([]hBnd{{"o1", valListTy}, {"o2", valListTy}}, func(v func(string) kernel.Term) kernel.Term {
			return h.arrs(obsInChain(v("o1")), obsInChain(v("o2")), MkOr(kPrefix(v("o1"), v("o2")), kPrefix(v("o2"), v("o1"))))
		}),
		h.lams([]hBnd{{"o1", valListTy}, {"o2", valListTy}}, func(v func(string) kernel.Term) kernel.Term {
			o1, o2 := v("o1"), v("o2")
			goal := MkOr(kPrefix(o1, o2), kPrefix(o2, o1))
			mkPref := func(l1, l2, suf, eqPrf kernel.Term) kernel.Term {
				return h.exI(valListTy, h.lam("s", valListTy, func(s kernel.Term) kernel.Term {
					return h.eq(valListTy, Apps(kernel.Const(opsem.ListAppend), cgValTy(), l1, s), l2)
				}), suf, eqPrf)
			}
			var elimO2 func(i1 int, e1 kernel.Term, j int, hO2 kernel.Term) kernel.Term
			elimO2 = func(i1 int, e1 kernel.Term, j int, hO2 kernel.Term) kernel.Term {
				handlePair := func(i2 int, e2 kernel.Term) kernel.Term {
					if i1 <= i2 {
						suf := cgList(cgValTy(), tr.obsRaw[i2][len(tr.obsRaw[i1]):]...)
						eqApp := h.eqTrans(valListTy,
							Apps(kernel.Const(opsem.ListAppend), cgValTy(), o1, suf),
							tr.obsChain[i2], o2,
							h.congrArg(valListTy, valListTy, h.lam("x", valListTy, func(x kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.ListAppend), cgValTy(), x, suf) }), o1, tr.obsChain[i1], e1),
							h.eqSymm(valListTy, o2, tr.obsChain[i2], e2))
						return MkOrInl(kPrefix(o1, o2), kPrefix(o2, o1), mkPref(o1, o2, suf, eqApp))
					}
					suf := cgList(cgValTy(), tr.obsRaw[i1][len(tr.obsRaw[i2]):]...)
					eqApp := h.eqTrans(valListTy,
						Apps(kernel.Const(opsem.ListAppend), cgValTy(), o2, suf),
						tr.obsChain[i1], o1,
						h.congrArg(valListTy, valListTy, h.lam("x", valListTy, func(x kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.ListAppend), cgValTy(), x, suf) }), o2, tr.obsChain[i2], e2),
						h.eqSymm(valListTy, o1, tr.obsChain[i1], e1))
					return MkOrInr(kPrefix(o1, o2), kPrefix(o2, o1), mkPref(o2, o1, suf, eqApp))
				}
				if j == len(tr.obsChain)-1 {
					return handlePair(j, hO2)
				}
				tailTy := h.eq(valListTy, o2, tr.obsChain[len(tr.obsChain)-1])
				for r := len(tr.obsChain) - 2; r > j; r-- {
					tailTy = MkOr(h.eq(valListTy, o2, tr.obsChain[r]), tailTy)
				}
				return h.orRec(h.eq(valListTy, o2, tr.obsChain[j]), tailTy, goal,
					h.lam("e2", h.eq(valListTy, o2, tr.obsChain[j]), func(e2 kernel.Term) kernel.Term { return handlePair(j, e2) }),
					h.lam("r2", tailTy, func(r2 kernel.Term) kernel.Term { return elimO2(i1, e1, j+1, r2) }),
					hO2)
			}
			var elimO1 func(i int, hO1, hO2 kernel.Term) kernel.Term
			elimO1 = func(i int, hO1, hO2 kernel.Term) kernel.Term {
				if i == len(tr.obsChain)-1 {
					return elimO2(i, hO1, 0, hO2)
				}
				tailTy := h.eq(valListTy, o1, tr.obsChain[len(tr.obsChain)-1])
				for r := len(tr.obsChain) - 2; r > i; r-- {
					tailTy = MkOr(h.eq(valListTy, o1, tr.obsChain[r]), tailTy)
				}
				return h.orRec(h.eq(valListTy, o1, tr.obsChain[i]), tailTy, goal,
					h.lam("e1", h.eq(valListTy, o1, tr.obsChain[i]), func(e1 kernel.Term) kernel.Term { return elimO2(i, e1, 0, hO2) }),
					h.lam("r1", tailTy, func(r1 kernel.Term) kernel.Term { return elimO1(i+1, r1, hO2) }),
					hO1)
			}
			return h.lam("hO1", obsInChain(o1), func(hO1 kernel.Term) kernel.Term {
				return h.lam("hO2", obsInChain(o2), func(hO2 kernel.Term) kernel.Term {
					return elimO1(0, hO1, hO2)
				})
			})
		}))

	// Prove kSafetyPrefixAgree tr1 tr2 given hv1, hv2, h01, h02!
	prove2Traces := func(tr1, tr2, hv1, hv2, h01, h02 kernel.Term) kernel.Term {
		safeOf := func(trVar, hv, h0 kernel.Term) kernel.Term {
			return h.lam("n", cgNatTy(), func(n kernel.Term) kernel.Term {
				return Apps(safe0, kernel.App(trVar, n), Apps(tr.traceInDef, trVar, hv, h0, n))
			})
		}
		safeTy := func(trVar kernel.Term) kernel.Term {
			return h.pi("n", cgNatTy(), func(n kernel.Term) kernel.Term {
				c := kernel.App(trVar, n)
				return MkAnd(
					MkNot(h.eq(cgSysCfgTy(), c, kernel.Const(opsem.SysConfigUB))),
					h.pi("pv", cgValTy(), func(pv kernel.Term) kernel.Term {
						return h.pi("g", cgGTy(), func(g kernel.Term) kernel.Term {
							return MkNot(h.eq(cgSysCfgTy(), c, Apps(kernel.Const(opsem.SysConfigPanicked), pv, g)))
						})
					}),
				)
			})
		}
		prefixTy := h.pi("n", cgNatTy(), func(n kernel.Term) kernel.Term {
			return h.pi("m", cgNatTy(), func(m kernel.Term) kernel.Term {
				o1 := h.sysConfigObs(kernel.App(tr1, n))
				o2 := h.sysConfigObs(kernel.App(tr2, m))
				return MkOr(kPrefix(o1, o2), kPrefix(o2, o1))
			})
		})
		termTy := h.pi("n", cgNatTy(), func(n kernel.Term) kernel.Term {
			return h.pi("m", cgNatTy(), func(m kernel.Term) kernel.Term {
				return h.pi("g1", cgGTy(), func(g1 kernel.Term) kernel.Term {
					return h.pi("g2", cgGTy(), func(g2 kernel.Term) kernel.Term {
						return h.arrs(
							h.eq(cgSysCfgTy(), kernel.App(tr1, n), kernel.App(kernel.Const(opsem.SysConfigTerminated), g1)),
							h.eq(cgSysCfgTy(), kernel.App(tr2, m), kernel.App(kernel.Const(opsem.SysConfigTerminated), g2)),
							h.eq(valListTy, kernel.App(kernel.Const(opsem.GlobalObs), g1), kernel.App(kernel.Const(opsem.GlobalObs), g2)),
						)
					})
				})
			})
		})
		obsAndTerm := func(trVar, hv, h0, n kernel.Term) (hO, hT kernel.Term) {
			c := kernel.App(trVar, n)
			all := Apps(obsGoods[0], c, Apps(tr.traceInDef, trVar, hv, h0, n))
			t1 := obsInChain(kernel.App(e.c("obsOf"), c))
			t2 := h.pi("g", cgGTy(), func(g kernel.Term) kernel.Term {
				return h.arr(h.eq(cgSysCfgTy(), c, kernel.App(kernel.Const(opsem.SysConfigTerminated), g)),
					h.eq(valListTy, kernel.App(kernel.Const(opsem.GlobalObs), g), obsFinal))
			})
			return h.andL(t1, t2, all), h.andR(t1, t2, all)
		}
		prefixPrf := h.lam("n", cgNatTy(), func(n kernel.Term) kernel.Term {
			return h.lam("m", cgNatTy(), func(m kernel.Term) kernel.Term {
				hO1, _ := obsAndTerm(tr1, hv1, h01, n)
				hO2, _ := obsAndTerm(tr2, hv2, h02, m)
				return Apps(prefHelp, kernel.App(e.c("obsOf"), kernel.App(tr1, n)), kernel.App(e.c("obsOf"), kernel.App(tr2, m)), hO1, hO2)
			})
		})
		termPrf := h.lam("n", cgNatTy(), func(n kernel.Term) kernel.Term {
			return h.lam("m", cgNatTy(), func(m kernel.Term) kernel.Term {
				return h.lam("g1", cgGTy(), func(g1 kernel.Term) kernel.Term {
					return h.lam("g2", cgGTy(), func(g2 kernel.Term) kernel.Term {
						return h.lam("ht1", h.eq(cgSysCfgTy(), kernel.App(tr1, n), kernel.App(kernel.Const(opsem.SysConfigTerminated), g1)), func(ht1 kernel.Term) kernel.Term {
							return h.lam("ht2", h.eq(cgSysCfgTy(), kernel.App(tr2, m), kernel.App(kernel.Const(opsem.SysConfigTerminated), g2)), func(ht2 kernel.Term) kernel.Term {
								_, hT1 := obsAndTerm(tr1, hv1, h01, n)
								_, hT2 := obsAndTerm(tr2, hv2, h02, m)
								return h.eqTrans(valListTy, kernel.App(kernel.Const(opsem.GlobalObs), g1), obsFinal, kernel.App(kernel.Const(opsem.GlobalObs), g2),
									Apps(hT1, g1, ht1),
									h.eqSymm(valListTy, kernel.App(kernel.Const(opsem.GlobalObs), g2), obsFinal, Apps(hT2, g2, ht2)))
							})
						})
					})
				})
			})
		})
		return MkAndIntro(safeTy(tr1), MkAnd(safeTy(tr2), MkAnd(prefixTy, termTy)),
			safeOf(tr1, hv1, h01),
			MkAndIntro(safeTy(tr2), MkAnd(prefixTy, termTy), safeOf(tr2, hv2, h02),
				MkAndIntro(prefixTy, termTy, prefixPrf, termPrf)))
	}

	initCfg := Apps(kernel.Const(opsem.InitSysConfig), tr.pDef, e.internNat(tr.entryID))
	if kTraces > 2 {
		kTerm := EncodeNat(kTraces)
		trsTy := h.arr(cgNatTy(), cgTrTy())
		hypTy := h.pi("i", cgNatTy(), func(i kernel.Term) kernel.Term {
			return h.arr(Apps(kernel.Const(opsem.NatLt), i, kTerm),
				MkAnd(Apps(kernel.Const(opsem.ValidInfTrace), tr.pDef, kernel.App(kernel.Var(0), i)), // replaced below
					MkTrue()))
		})
		_ = hypTy
		return h.lam("trs", trsTy, func(trs kernel.Term) kernel.Term {
			hyp := h.pi("i", cgNatTy(), func(i kernel.Term) kernel.Term {
				return h.arr(Apps(kernel.Const(opsem.NatLt), i, kTerm),
					MkAnd(
						Apps(kernel.Const(opsem.ValidInfTrace), tr.pDef, kernel.App(trs, i)),
						h.eq(cgSysCfgTy(), kernel.App(kernel.App(trs, i), EncodeNat(0)), initCfg),
					))
			})
			return h.lam("hhyp", hyp, func(hhyp kernel.Term) kernel.Term {
				return h.lam("i", cgNatTy(), func(i kernel.Term) kernel.Term {
					return h.lam("j", cgNatTy(), func(j kernel.Term) kernel.Term {
						return h.lam("hi", Apps(kernel.Const(opsem.NatLt), i, kTerm), func(hi kernel.Term) kernel.Term {
							return h.lam("hj", Apps(kernel.Const(opsem.NatLt), j, kTerm), func(hj kernel.Term) kernel.Term {
								tr1, tr2 := kernel.App(trs, i), kernel.App(trs, j)
								p1 := Apps(hhyp, i, hi)
								p2 := Apps(hhyp, j, hj)
								hv1 := h.andL(Apps(kernel.Const(opsem.ValidInfTrace), tr.pDef, tr1), h.eq(cgSysCfgTy(), kernel.App(tr1, EncodeNat(0)), initCfg), p1)
								h01 := h.andR(Apps(kernel.Const(opsem.ValidInfTrace), tr.pDef, tr1), h.eq(cgSysCfgTy(), kernel.App(tr1, EncodeNat(0)), initCfg), p1)
								hv2 := h.andL(Apps(kernel.Const(opsem.ValidInfTrace), tr.pDef, tr2), h.eq(cgSysCfgTy(), kernel.App(tr2, EncodeNat(0)), initCfg), p2)
								h02 := h.andR(Apps(kernel.Const(opsem.ValidInfTrace), tr.pDef, tr2), h.eq(cgSysCfgTy(), kernel.App(tr2, EncodeNat(0)), initCfg), p2)
								return prove2Traces(tr1, tr2, hv1, hv2, h01, h02)
							})
						})
					})
				})
			})
		})
	}

	return h.lam("tr1", cgTrTy(), func(tr1 kernel.Term) kernel.Term {
		return h.lam("tr2", cgTrTy(), func(tr2 kernel.Term) kernel.Term {
			return h.lam("hv1", Apps(kernel.Const(opsem.ValidInfTrace), tr.pDef, tr1), func(hv1 kernel.Term) kernel.Term {
				return h.lam("hv2", Apps(kernel.Const(opsem.ValidInfTrace), tr.pDef, tr2), func(hv2 kernel.Term) kernel.Term {
					return h.lam("h01", h.eq(cgSysCfgTy(), kernel.App(tr1, EncodeNat(0)), initCfg), func(h01 kernel.Term) kernel.Term {
						return h.lam("h02", h.eq(cgSysCfgTy(), kernel.App(tr2, EncodeNat(0)), initCfg), func(h02 kernel.Term) kernel.Term {
							return prove2Traces(tr1, tr2, hv1, hv2, h01, h02)
						})
					})
				})
			})
		})
	})
}

// =========================================================================
// Property Class 3: Rung3Liveness (WeakFair and StrongFair)
// =========================================================================

func (e *execSynth) finishLiveness(obTag string, tr *execTrace, fairness string) (kernel.Term, error) {
	if fairness != "WeakFair" && fairness != "StrongFair" {
		return nil, fmt.Errorf("liveness under %q is unprovable because traces may stutter forever", fairness)
	}
	h := e.h
	K := len(tr.steps) - 1
	anyAct := h.lam("_", cgSysCfgTy(), func(kernel.Term) kernel.Term { return h.lam("_", cgSysCfgTy(), func(kernel.Term) kernel.Term { return MkTrue() }) })
	progAct := Apps(kernel.Const(live.ProgAction), tr.pDef, anyAct)
	fairCtor := opsem.FairnessWeak
	if fairness == "StrongFair" {
		fairCtor = opsem.FairnessStrong
	}
	initCfg := Apps(kernel.Const(opsem.InitSysConfig), tr.pDef, e.internNat(tr.entryID))

	// Per-step progress lemma:
	//   stepProg_i : ∀ tr, ValidInfTrace p tr -> WeakFair progAct tr -> ∀ m, tr m = S_i -> ∃ m', tr m' = S_{i+1}
	progDefs := make([]kernel.Term, K)
	for i := 0; i < K; i++ {
		cI := tr.steps[i].cfgDef
		cNext := tr.steps[i+1].cfgDef
		fwdI := tr.steps[i].fwdDef
		detI := tr.steps[i].detDef
		neqI := tr.steps[i].neqDef

		progDefs[i] = e.def(fmt.Sprintf("%s%s_prog_%d", e.prefix, obTag, i),
			h.pi("tr", cgTrTy(), func(trVar kernel.Term) kernel.Term {
				return h.arrs(
					Apps(kernel.Const(opsem.ValidInfTrace), tr.pDef, trVar),
					Apps(kernel.Const(opsem.WeakFair), progAct, trVar),
					h.pi("m", cgNatTy(), func(m kernel.Term) kernel.Term {
						return h.arr(h.eq(cgSysCfgTy(), kernel.App(trVar, m), cI),
							h.ex(cgNatTy(), h.lam("m'", cgNatTy(), func(m1 kernel.Term) kernel.Term { return h.eq(cgSysCfgTy(), kernel.App(trVar, m1), cNext) })))
					}),
				)
			}),
			h.lam("tr", cgTrTy(), func(trVar kernel.Term) kernel.Term {
				return h.lam("hv", Apps(kernel.Const(opsem.ValidInfTrace), tr.pDef, trVar), func(hv kernel.Term) kernel.Term {
					return h.lam("hwf", Apps(kernel.Const(opsem.WeakFair), progAct, trVar), func(hwf kernel.Term) kernel.Term {
						return h.lam("m", cgNatTy(), func(m kernel.Term) kernel.Term {
							return h.lam("hm", h.eq(cgSysCfgTy(), kernel.App(trVar, m), cI), func(hm kernel.Term) kernel.Term {
								goalPred := h.lam("m'", cgNatTy(), func(m1 kernel.Term) kernel.Term { return h.eq(cgSysCfgTy(), kernel.App(trVar, m1), cNext) })
								goal := h.ex(cgNatTy(), goalPred)
								// Q := ∃ k, Nat.le m k ∧ tr k = cNext
								qPred := h.lam("k", cgNatTy(), func(k kernel.Term) kernel.Term {
									return MkAnd(Apps(kernel.Const(opsem.NatLe), m, k), h.eq(cgSysCfgTy(), kernel.App(trVar, k), cNext))
								})
								Q := h.ex(cgNatTy(), qPred)
								return h.orRec(Q, MkNot(Q), goal,
									h.lam("hq", Q, func(hq kernel.Term) kernel.Term {
										return h.exRec(cgNatTy(), qPred, goal,
											h.lam("k", cgNatTy(), func(k kernel.Term) kernel.Term {
												return h.lam("hk", MkAnd(Apps(kernel.Const(opsem.NatLe), m, k), h.eq(cgSysCfgTy(), kernel.App(trVar, k), cNext)), func(hk kernel.Term) kernel.Term {
													return h.exI(cgNatTy(), goalPred, k, h.andR(Apps(kernel.Const(opsem.NatLe), m, k), h.eq(cgSysCfgTy(), kernel.App(trVar, k), cNext), hk))
												})
											}), hq)
									}),
									h.lam("hnq", MkNot(Q), func(hnq kernel.Term) kernel.Term {
										// Step 1: By Nat.rec on d, ∀ d, tr (Nat.add d m) = cI
										hStayD := h.lam("d", cgNatTy(), func(d kernel.Term) kernel.Term {
											return Apps(kernel.Const(opsem.NatRec, LevelZero),
												h.lam("d0", cgNatTy(), func(d0 kernel.Term) kernel.Term {
													return h.eq(cgSysCfgTy(), kernel.App(trVar, Apps(kernel.Const(opsem.NatAdd), d0, m)), cI)
												}),
												hm,
												h.lam("d0", cgNatTy(), func(d0 kernel.Term) kernel.Term {
													dm := Apps(kernel.Const(opsem.NatAdd), d0, m)
													sdm := kernel.App(kernel.Const(opsem.NatSucc), dm)
													return h.lam("ih", h.eq(cgSysCfgTy(), kernel.App(trVar, dm), cI), func(ih kernel.Term) kernel.Term {
														return h.orRec(cgSysStep(tr.pDef, kernel.App(trVar, dm), kernel.App(trVar, sdm)),
															h.eq(cgSysCfgTy(), kernel.App(trVar, dm), kernel.App(trVar, sdm)),
															h.eq(cgSysCfgTy(), kernel.App(trVar, sdm), cI),
															h.lam("hss", cgSysStep(tr.pDef, kernel.App(trVar, dm), kernel.App(trVar, sdm)), func(hss kernel.Term) kernel.Term {
																hssI := h.eqSubst(cgSysCfgTy(), h.lam("x", cgSysCfgTy(), func(x kernel.Term) kernel.Term { return cgSysStep(tr.pDef, x, kernel.App(trVar, sdm)) }), kernel.App(trVar, dm), cI, ih, hss)
																hNext := Apps(detI, kernel.App(trVar, sdm), hssI)
																hLe := Apps(kernel.Const(opsem.NatLeStep), m, dm, Apps(e.c("nat_le_add_r"), d0, m))
																return h.falseRec(h.eq(cgSysCfgTy(), kernel.App(trVar, sdm), cI),
																	kernel.App(hnq, h.exI(cgNatTy(), qPred, sdm, MkAndIntro(Apps(kernel.Const(opsem.NatLe), m, sdm), h.eq(cgSysCfgTy(), kernel.App(trVar, sdm), cNext), hLe, hNext))))
															}),
															h.lam("hstut", h.eq(cgSysCfgTy(), kernel.App(trVar, dm), kernel.App(trVar, sdm)), func(hstut kernel.Term) kernel.Term {
																return h.eqTrans(cgSysCfgTy(), kernel.App(trVar, sdm), kernel.App(trVar, dm), cI,
																	h.eqSymm(cgSysCfgTy(), kernel.App(trVar, dm), kernel.App(trVar, sdm), hstut), ih)
															}),
															kernel.App(hv, dm))
													})
												}), d)
										})
										// Step 2: Enabled progAct cI
										hEnI := h.exI(cgSysCfgTy(),
											h.lam("s'", cgSysCfgTy(), func(s1 kernel.Term) kernel.Term { return Apps(progAct, cI, s1) }),
											cNext,
											MkAndIntro(cgSysStep(tr.pDef, cI, cNext), MkAnd(MkNot(h.eq(cgSysCfgTy(), cI, cNext)), MkTrue()),
												fwdI, MkAndIntro(MkNot(h.eq(cgSysCfgTy(), cI, cNext)), MkTrue(), neqI, MkTrueIntro())))
										// Step 3: EventuallyAlways (fun n => Enabled progAct (tr n)) witnessed by m
										enPred := h.lam("n", cgNatTy(), func(n kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.Enabled), progAct, kernel.App(trVar, n)) })
										hAlways := h.lam("k", cgNatTy(), func(k kernel.Term) kernel.Term {
											return h.lam("hle", Apps(kernel.Const(opsem.NatLe), m, k), func(hle kernel.Term) kernel.Term {
												exD := Apps(e.c("nat_le_add"), m, k, hle)
												return h.exRec(cgNatTy(),
													h.lam("d", cgNatTy(), func(d kernel.Term) kernel.Term { return h.eq(cgNatTy(), Apps(kernel.Const(opsem.NatAdd), d, m), k) }),
													Apps(kernel.Const(opsem.Enabled), progAct, kernel.App(trVar, k)),
													h.lam("d", cgNatTy(), func(d kernel.Term) kernel.Term {
														return h.lam("hd", h.eq(cgNatTy(), Apps(kernel.Const(opsem.NatAdd), d, m), k), func(hd kernel.Term) kernel.Term {
															hTrK := h.eqTrans(cgSysCfgTy(), kernel.App(trVar, k), kernel.App(trVar, Apps(kernel.Const(opsem.NatAdd), d, m)), cI,
																h.congrArg(cgNatTy(), cgSysCfgTy(), trVar, k, Apps(kernel.Const(opsem.NatAdd), d, m), h.eqSymm(cgNatTy(), Apps(kernel.Const(opsem.NatAdd), d, m), k, hd)),
																kernel.App(hStayD, d))
															return h.eqSubst(cgSysCfgTy(), h.lam("x", cgSysCfgTy(), func(x kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.Enabled), progAct, x) }),
																cI, kernel.App(trVar, k), h.eqSymm(cgSysCfgTy(), kernel.App(trVar, k), cI, hTrK), hEnI)
														})
													}), exD)
											})
										})
										hEvAlw := h.exI(cgNatTy(), h.lam("i0", cgNatTy(), func(i0 kernel.Term) kernel.Term { return Apps(kernel.Const(opsem.Always), enPred, i0) }), m, hAlways)
										// Step 4: By WeakFair, InfinitelyOften (Taken progAct tr) -> at m, ∃ k, m <= k ∧ Taken progAct tr k
										hEvTaken := kernel.App(kernel.App(hwf, hEvAlw), m)
										takenPred := h.lam("k", cgNatTy(), func(k kernel.Term) kernel.Term {
											return MkAnd(Apps(kernel.Const(opsem.NatLe), m, k), Apps(kernel.Const(opsem.Taken), progAct, trVar, k))
										})
										return h.exRec(cgNatTy(), takenPred, goal,
											h.lam("k", cgNatTy(), func(k kernel.Term) kernel.Term {
												return h.lam("hk", MkAnd(Apps(kernel.Const(opsem.NatLe), m, k), Apps(kernel.Const(opsem.Taken), progAct, trVar, k)), func(hk kernel.Term) kernel.Term {
													hLe := h.andL(Apps(kernel.Const(opsem.NatLe), m, k), Apps(kernel.Const(opsem.Taken), progAct, trVar, k), hk)
													hTak := h.andR(Apps(kernel.Const(opsem.NatLe), m, k), Apps(kernel.Const(opsem.Taken), progAct, trVar, k), hk)
													sk := kernel.App(kernel.Const(opsem.NatSucc), k)
													hSS := h.andL(cgSysStep(tr.pDef, kernel.App(trVar, k), kernel.App(trVar, sk)),
														MkAnd(MkNot(h.eq(cgSysCfgTy(), kernel.App(trVar, k), kernel.App(trVar, sk))), MkTrue()), hTak)
													// tr k = cI from hStayD + nat_le_add
													exD := Apps(e.c("nat_le_add"), m, k, hLe)
													hTrK := h.exRec(cgNatTy(),
														h.lam("d", cgNatTy(), func(d kernel.Term) kernel.Term { return h.eq(cgNatTy(), Apps(kernel.Const(opsem.NatAdd), d, m), k) }),
														h.eq(cgSysCfgTy(), kernel.App(trVar, k), cI),
														h.lam("d", cgNatTy(), func(d kernel.Term) kernel.Term {
															return h.lam("hd", h.eq(cgNatTy(), Apps(kernel.Const(opsem.NatAdd), d, m), k), func(hd kernel.Term) kernel.Term {
																return h.eqTrans(cgSysCfgTy(), kernel.App(trVar, k), kernel.App(trVar, Apps(kernel.Const(opsem.NatAdd), d, m)), cI,
																	h.congrArg(cgNatTy(), cgSysCfgTy(), trVar, k, Apps(kernel.Const(opsem.NatAdd), d, m), h.eqSymm(cgNatTy(), Apps(kernel.Const(opsem.NatAdd), d, m), k, hd)),
																	kernel.App(hStayD, d))
															})
														}), exD)
													hSSI := h.eqSubst(cgSysCfgTy(), h.lam("x", cgSysCfgTy(), func(x kernel.Term) kernel.Term { return cgSysStep(tr.pDef, x, kernel.App(trVar, sk)) }),
														kernel.App(trVar, k), cI, hTrK, hSS)
													return h.exI(cgNatTy(), goalPred, sk, Apps(detI, kernel.App(trVar, sk), hSSI))
												})
											}), hEvTaken)
									}),
									kernel.App(kernel.Const(live.EM), Q))
							})
						})
					})
				})
			}))
	}

	// Chain progDefs[0 .. K-1] from tr 0 = S_0 to ∃ n g, tr n = terminated g!
	gF := e.encodeGlobWithPS(tr.steps[K].state, cgNil(cgAccTy()))
	return h.lam("tr", cgTrTy(), func(trVar kernel.Term) kernel.Term {
		return h.lam("hfair", Apps(kernel.Const(opsem.FairInfTrace), tr.pDef, kernel.Const(fairCtor), progAct, trVar), func(hfair kernel.Term) kernel.Term {
			return h.lam("h0", h.eq(cgSysCfgTy(), kernel.App(trVar, EncodeNat(0)), initCfg), func(h0 kernel.Term) kernel.Term {
				hv := h.andL(Apps(kernel.Const(opsem.ValidInfTrace), tr.pDef, trVar), Apps(kernel.Const(opsem.Fair), kernel.Const(fairCtor), progAct, trVar), hfair)
				hf := h.andR(Apps(kernel.Const(opsem.ValidInfTrace), tr.pDef, trVar), Apps(kernel.Const(opsem.Fair), kernel.Const(fairCtor), progAct, trVar), hfair)
				hwf := hf
				if fairness == "StrongFair" {
					hwf = Apps(kernel.Const(live.StrongToWeakFair), progAct, trVar, hf)
				}
				finalGoal := h.ex(cgNatTy(), h.lam("n", cgNatTy(), func(n kernel.Term) kernel.Term {
					return h.ex(cgGTy(), h.lam("g", cgGTy(), func(g kernel.Term) kernel.Term {
						return h.eq(cgSysCfgTy(), kernel.App(trVar, n), kernel.App(kernel.Const(opsem.SysConfigTerminated), g))
					}))
				}))
				var chain func(i int, m, hm kernel.Term) kernel.Term
				chain = func(i int, m, hm kernel.Term) kernel.Term {
					if i == K {
						return h.exI(cgNatTy(),
							h.lam("n", cgNatTy(), func(n kernel.Term) kernel.Term {
								return h.ex(cgGTy(), h.lam("g", cgGTy(), func(g kernel.Term) kernel.Term {
									return h.eq(cgSysCfgTy(), kernel.App(trVar, n), kernel.App(kernel.Const(opsem.SysConfigTerminated), g))
								}))
							}),
							m,
							h.exI(cgGTy(),
								h.lam("g", cgGTy(), func(g kernel.Term) kernel.Term {
									return h.eq(cgSysCfgTy(), kernel.App(trVar, m), kernel.App(kernel.Const(opsem.SysConfigTerminated), g))
								}),
								gF, hm))
					}
					exNext := Apps(progDefs[i], trVar, hv, hwf, m, hm)
					nextPred := h.lam("m'", cgNatTy(), func(m1 kernel.Term) kernel.Term {
						return h.eq(cgSysCfgTy(), kernel.App(trVar, m1), tr.steps[i+1].cfgDef)
					})
					return h.exRec(cgNatTy(), nextPred, finalGoal,
						h.lam("m'", cgNatTy(), func(m1 kernel.Term) kernel.Term {
							return h.lam("hm'", h.eq(cgSysCfgTy(), kernel.App(trVar, m1), tr.steps[i+1].cfgDef), func(hm1 kernel.Term) kernel.Term {
								return chain(i+1, m1, hm1)
							})
						}), exNext)
				}
				return chain(0, EncodeNat(0), h0)
			})
		})
	}), nil
}

// =========================================================================
// Property Class 4: Rung3HyperRefines
// =========================================================================

func (e *execSynth) finishRefines(obTag string, implTr, modelTr *execTrace) (kernel.Term, error) {
	h := e.h
	valListTy := cgListTy(cgValTy())
	K := len(implTr.steps) - 1
	L := len(modelTr.steps) - 1

	// Map each impl obs in implTr.obsChain to a concrete step index m in modelTr!
	obsToModelStep := make([]int, len(implTr.obsChain))
	for r, implObs := range implTr.obsChain {
		found := -1
		for m, mst := range modelTr.steps {
			if kernel.TermsAlphaEq(modelTr.obsChain[mst.obsIndex], implObs) {
				found = m
				break
			}
		}
		if found < 0 {
			return nil, fmt.Errorf("refinement mismatch: implementation observation prefix #%d (%s) never occurs in model", r, implObs)
		}
		obsToModelStep[r] = found
	}
	implFinalObs := implTr.obsChain[len(implTr.obsChain)-1]
	modelFinalObs := modelTr.obsChain[len(modelTr.obsChain)-1]
	if !kernel.TermsAlphaEq(implFinalObs, modelFinalObs) {
		return nil, fmt.Errorf("refinement mismatch: final observations differ (impl=%s, model=%s)", implFinalObs, modelFinalObs)
	}

	// Construct concrete witness trace trs : Nat -> SysConfig stepping M_0 -> M_1 -> ... -> M_L -> M_L -> ...
	// Build recursively from step L down to 0:
	//   trsFrom_L(_) = M_L
	//   trsFrom_j(0) = M_j, trsFrom_j(succ k) = trsFrom_{j+1}(k)
	trsFrom := make([]kernel.Term, L+1)
	trsFrom[L] = e.def(fmt.Sprintf("%s%s_trs_%d", e.prefix, obTag, L), cgTrTy(),
		h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term { return modelTr.steps[L].cfgDef }))
	for j := L - 1; j >= 0; j-- {
		mJ := modelTr.steps[j].cfgDef
		nextFn := trsFrom[j+1]
		trsFrom[j] = e.def(fmt.Sprintf("%s%s_trs_%d", e.prefix, obTag, j), cgTrTy(),
			h.lam("n", cgNatTy(), func(n kernel.Term) kernel.Term {
				return Apps(kernel.Const(opsem.NatRec, LevelOne),
					h.lam("_", cgNatTy(), func(kernel.Term) kernel.Term { return cgSysCfgTy() }),
					mJ,
					h.lam("k", cgNatTy(), func(k kernel.Term) kernel.Term {
						return h.lam("_", cgSysCfgTy(), func(kernel.Term) kernel.Term { return kernel.App(nextFn, k) })
					}), n)
			}))
	}
	trsWitness := trsFrom[0]

	// Prove ValidInfTrace p trsFrom[j] from j = L down to 0!
	validFrom := make([]kernel.Term, L+1)
	validFrom[L] = e.def(fmt.Sprintf("%s%s_trsValid_%d", e.prefix, obTag, L),
		Apps(kernel.Const(opsem.ValidInfTrace), implTr.pDef, trsFrom[L]),
		h.lam("n", cgNatTy(), func(kernel.Term) kernel.Term {
			mL := modelTr.steps[L].cfgDef
			return MkOrInr(cgSysStep(implTr.pDef, mL, mL), h.eq(cgSysCfgTy(), mL, mL), h.refl(cgSysCfgTy(), mL))
		}))
	for j := L - 1; j >= 0; j-- {
		fnJ := trsFrom[j]
		mJ := modelTr.steps[j].cfgDef
		mNext := modelTr.steps[j+1].cfgDef
		fwdJ := modelTr.steps[j].fwdDef
		vNext := validFrom[j+1]
		validFrom[j] = e.def(fmt.Sprintf("%s%s_trsValid_%d", e.prefix, obTag, j),
			Apps(kernel.Const(opsem.ValidInfTrace), implTr.pDef, fnJ),
			h.lam("n", cgNatTy(), func(n kernel.Term) kernel.Term {
				return Apps(kernel.Const(opsem.NatRec, LevelZero),
					h.lam("k", cgNatTy(), func(k kernel.Term) kernel.Term {
						return Apps(kernel.Const(opsem.StepOrStutter), implTr.pDef, kernel.App(fnJ, k), kernel.App(fnJ, kernel.App(kernel.Const(opsem.NatSucc), k)))
					}),
					MkOrInl(cgSysStep(implTr.pDef, mJ, mNext), h.eq(cgSysCfgTy(), mJ, mNext), fwdJ),
					h.lam("k", cgNatTy(), func(k kernel.Term) kernel.Term {
						return h.lam("_", Apps(kernel.Const(opsem.StepOrStutter), implTr.pDef, kernel.App(fnJ, k), kernel.App(fnJ, kernel.App(kernel.Const(opsem.NatSucc), k))), func(kernel.Term) kernel.Term {
							return kernel.App(vNext, k)
						})
					}), n)
			}))
	}

	// Build oneSideOK c := noUB ∧ noPan ∧ (∃ m, obsOf c = obsOf (trs m)) ∧ (∀ gA, c = terminated gA -> ∃ m gB, trs m = terminated gB ∧ obs gA = obs gB)
	gMF := e.encodeGlobWithPS(modelTr.steps[L].state, cgNil(cgAccTy()))
	oneSidePred := e.def(fmt.Sprintf("%s%s_OneSide", e.prefix, obTag), h.arr(cgSysCfgTy(), PropSort),
		h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term {
			noUB := MkNot(h.eq(cgSysCfgTy(), c, kernel.Const(opsem.SysConfigUB)))
			noPan := h.pi("pv", cgValTy(), func(pv kernel.Term) kernel.Term {
				return h.pi("g", cgGTy(), func(g kernel.Term) kernel.Term {
					return MkNot(h.eq(cgSysCfgTy(), c, Apps(kernel.Const(opsem.SysConfigPanicked), pv, g)))
				})
			})
			obsMatch := h.ex(cgNatTy(), h.lam("m", cgNatTy(), func(m kernel.Term) kernel.Term {
				return h.eq(valListTy, h.sysConfigObs(c), h.sysConfigObs(kernel.App(trsWitness, m)))
			}))
			termMatch := h.pi("gA", cgGTy(), func(gA kernel.Term) kernel.Term {
				return h.arr(h.eq(cgSysCfgTy(), c, kernel.App(kernel.Const(opsem.SysConfigTerminated), gA)),
					h.ex(cgNatTy(), h.lam("m", cgNatTy(), func(m kernel.Term) kernel.Term {
						return h.ex(cgGTy(), h.lam("gB", cgGTy(), func(gB kernel.Term) kernel.Term {
							return MkAnd(
								h.eq(cgSysCfgTy(), kernel.App(trsWitness, m), kernel.App(kernel.Const(opsem.SysConfigTerminated), gB)),
								h.eq(valListTy, kernel.App(kernel.Const(opsem.GlobalObs), gA), kernel.App(kernel.Const(opsem.GlobalObs), gB)),
							)
						}))
					})))
			})
			return MkAnd(noUB, MkAnd(noPan, MkAnd(obsMatch, termMatch)))
		}))

	mkOneSideAt := func(idx int) kernel.Term {
		st := implTr.steps[idx].state
		cDef := implTr.steps[idx].cfgDef
		hSafe := e.stateSafeProof(st, cDef)
		noUBTy := MkNot(h.eq(cgSysCfgTy(), cDef, kernel.Const(opsem.SysConfigUB)))
		noPanTy := h.pi("pv", cgValTy(), func(pv kernel.Term) kernel.Term {
			return h.pi("g", cgGTy(), func(g kernel.Term) kernel.Term {
				return MkNot(h.eq(cgSysCfgTy(), cDef, Apps(kernel.Const(opsem.SysConfigPanicked), pv, g)))
			})
		})
		hNoUB := h.andL(noUBTy, noPanTy, hSafe)
		hNoPan := h.andR(noUBTy, noPanTy, hSafe)
		mIdx := obsToModelStep[implTr.steps[idx].obsIndex]
		obsMatchPred := h.lam("m", cgNatTy(), func(m kernel.Term) kernel.Term {
			return h.eq(valListTy, h.sysConfigObs(cDef), h.sysConfigObs(kernel.App(trsWitness, m)))
		})
		hObsMatch := h.exI(cgNatTy(), obsMatchPred, e.internNat(mIdx), h.refl(valListTy, implTr.obsChain[implTr.steps[idx].obsIndex]))
		termMatchTy := h.pi("gA", cgGTy(), func(gA kernel.Term) kernel.Term {
			return h.arr(h.eq(cgSysCfgTy(), cDef, kernel.App(kernel.Const(opsem.SysConfigTerminated), gA)),
				h.ex(cgNatTy(), h.lam("m", cgNatTy(), func(m kernel.Term) kernel.Term {
					return h.ex(cgGTy(), h.lam("gB", cgGTy(), func(gB kernel.Term) kernel.Term {
						return MkAnd(
							h.eq(cgSysCfgTy(), kernel.App(trsWitness, m), kernel.App(kernel.Const(opsem.SysConfigTerminated), gB)),
							h.eq(valListTy, kernel.App(kernel.Const(opsem.GlobalObs), gA), kernel.App(kernel.Const(opsem.GlobalObs), gB)),
						)
					}))
				})))
		})
		var hTermMatch kernel.Term
		if st.kind == "terminated" {
			gIF := e.encodeGlobWithPS(st, cgNil(cgAccTy()))
			hTermMatch = h.lam("gA", cgGTy(), func(gA kernel.Term) kernel.Term {
				return h.lam("ht", h.eq(cgSysCfgTy(), cDef, kernel.App(kernel.Const(opsem.SysConfigTerminated), gA)), func(ht kernel.Term) kernel.Term {
					hGEq := Apps(e.c("sys_term_inj"), gIF, gA, ht)
					hObsEq := h.eqSymm(valListTy, implFinalObs, kernel.App(kernel.Const(opsem.GlobalObs), gA),
						h.congrArg(cgGTy(), valListTy, kernel.Const(opsem.GlobalObs), gIF, gA, hGEq))
					mPred := h.lam("m", cgNatTy(), func(m kernel.Term) kernel.Term {
						return h.ex(cgGTy(), h.lam("gB", cgGTy(), func(gB kernel.Term) kernel.Term {
							return MkAnd(
								h.eq(cgSysCfgTy(), kernel.App(trsWitness, m), kernel.App(kernel.Const(opsem.SysConfigTerminated), gB)),
								h.eq(valListTy, kernel.App(kernel.Const(opsem.GlobalObs), gA), kernel.App(kernel.Const(opsem.GlobalObs), gB)),
							)
						}))
					})
					gBPred := h.lam("gB", cgGTy(), func(gB kernel.Term) kernel.Term {
						return MkAnd(
							h.eq(cgSysCfgTy(), kernel.App(trsWitness, e.internNat(L)), kernel.App(kernel.Const(opsem.SysConfigTerminated), gB)),
							h.eq(valListTy, kernel.App(kernel.Const(opsem.GlobalObs), gA), kernel.App(kernel.Const(opsem.GlobalObs), gB)),
						)
					})
					return h.exI(cgNatTy(), mPred, e.internNat(L),
						h.exI(cgGTy(), gBPred, gMF,
							MkAndIntro(
								h.eq(cgSysCfgTy(), kernel.App(trsWitness, e.internNat(L)), kernel.App(kernel.Const(opsem.SysConfigTerminated), gMF)),
								h.eq(valListTy, kernel.App(kernel.Const(opsem.GlobalObs), gA), kernel.App(kernel.Const(opsem.GlobalObs), gMF)),
								h.refl(cgSysCfgTy(), modelTr.steps[L].cfgDef),
								hObsEq)))
				})
			})
		} else {
			hTermMatch = h.lam("gA", cgGTy(), func(gA kernel.Term) kernel.Term {
				return h.lam("ht", h.eq(cgSysCfgTy(), cDef, kernel.App(kernel.Const(opsem.SysConfigTerminated), gA)), func(ht kernel.Term) kernel.Term {
					resTy := h.ex(cgNatTy(), h.lam("m", cgNatTy(), func(m kernel.Term) kernel.Term {
						return h.ex(cgGTy(), h.lam("gB", cgGTy(), func(gB kernel.Term) kernel.Term {
							return MkAnd(
								h.eq(cgSysCfgTy(), kernel.App(trsWitness, m), kernel.App(kernel.Const(opsem.SysConfigTerminated), gB)),
								h.eq(valListTy, kernel.App(kernel.Const(opsem.GlobalObs), gA), kernel.App(kernel.Const(opsem.GlobalObs), gB)),
							)
						}))
					}))
					return h.falseRec(resTy,
						kernel.App(e.c("n0_ne_n2"), h.congrArg(cgSysCfgTy(), cgNatTy(), e.c("sysTag"), cDef, kernel.App(kernel.Const(opsem.SysConfigTerminated), gA), ht)))
				})
			})
		}
		obsMatchTy := h.ex(cgNatTy(), obsMatchPred)
		return MkAndIntro(noUBTy, MkAnd(noPanTy, MkAnd(obsMatchTy, termMatchTy)),
			hNoUB, MkAndIntro(noPanTy, MkAnd(obsMatchTy, termMatchTy), hNoPan, MkAndIntro(obsMatchTy, termMatchTy, hObsMatch, hTermMatch)))
	}

	osGoods := make([]kernel.Term, K+1)
	osGoods[K] = e.def(fmt.Sprintf("%s%s_osGood_%d", e.prefix, obTag, K),
		h.pi("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term { return h.arr(kernel.App(implTr.tailDefs[K], c), kernel.App(oneSidePred, c)) }),
		h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term {
			return h.lam("hq", h.eq(cgSysCfgTy(), c, implTr.steps[K].cfgDef), func(hq kernel.Term) kernel.Term {
				return h.eqSubst(cgSysCfgTy(), oneSidePred, implTr.steps[K].cfgDef, c, h.eqSymm(cgSysCfgTy(), c, implTr.steps[K].cfgDef, hq), mkOneSideAt(K))
			})
		}))
	for i := K - 1; i >= 0; i-- {
		cI := implTr.steps[i].cfgDef
		osGoods[i] = e.def(fmt.Sprintf("%s%s_osGood_%d", e.prefix, obTag, i),
			h.pi("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term { return h.arr(kernel.App(implTr.tailDefs[i], c), kernel.App(oneSidePred, c)) }),
			h.lam("c", cgSysCfgTy(), func(c kernel.Term) kernel.Term {
				return h.lam("ht", MkOr(h.eq(cgSysCfgTy(), c, cI), kernel.App(implTr.tailDefs[i+1], c)), func(ht kernel.Term) kernel.Term {
					return h.orRec(h.eq(cgSysCfgTy(), c, cI), kernel.App(implTr.tailDefs[i+1], c), kernel.App(oneSidePred, c),
						h.lam("hq", h.eq(cgSysCfgTy(), c, cI), func(hq kernel.Term) kernel.Term {
							return h.eqSubst(cgSysCfgTy(), oneSidePred, cI, c, h.eqSymm(cgSysCfgTy(), c, cI, hq), mkOneSideAt(i))
						}),
						h.lam("hn", kernel.App(implTr.tailDefs[i+1], c), func(hn kernel.Term) kernel.Term { return Apps(osGoods[i+1], c, hn) }),
						ht)
				})
			}))
	}

	initImpl := Apps(kernel.Const(opsem.InitSysConfig), implTr.pDef, e.internNat(implTr.entryID))
	initModel := Apps(kernel.Const(opsem.InitSysConfig), implTr.pDef, e.internNat(modelTr.entryID))
	return h.lam("tri", cgTrTy(), func(tri kernel.Term) kernel.Term {
		return h.lam("hv", Apps(kernel.Const(opsem.ValidInfTrace), implTr.pDef, tri), func(hv kernel.Term) kernel.Term {
			return h.lam("h0", h.eq(cgSysCfgTy(), kernel.App(tri, EncodeNat(0)), initImpl), func(h0 kernel.Term) kernel.Term {
				oneSideFn := func(trs kernel.Term) kernel.Term {
					return h.pi("n", cgNatTy(), func(n kernel.Term) kernel.Term {
						cA := kernel.App(tri, n)
						noUB := MkNot(h.eq(cgSysCfgTy(), cA, kernel.Const(opsem.SysConfigUB)))
						noPan := h.pi("pv", cgValTy(), func(pv kernel.Term) kernel.Term {
							return h.pi("g", cgGTy(), func(g kernel.Term) kernel.Term {
								return MkNot(h.eq(cgSysCfgTy(), cA, Apps(kernel.Const(opsem.SysConfigPanicked), pv, g)))
							})
						})
						obsMatch := h.ex(cgNatTy(), h.lam("m", cgNatTy(), func(m kernel.Term) kernel.Term {
							return h.eq(valListTy, h.sysConfigObs(cA), h.sysConfigObs(kernel.App(trs, m)))
						}))
						termMatch := h.pi("gA", cgGTy(), func(gA kernel.Term) kernel.Term {
							return h.arr(h.eq(cgSysCfgTy(), cA, kernel.App(kernel.Const(opsem.SysConfigTerminated), gA)),
								h.ex(cgNatTy(), h.lam("m", cgNatTy(), func(m kernel.Term) kernel.Term {
									return h.ex(cgGTy(), h.lam("gB", cgGTy(), func(gB kernel.Term) kernel.Term {
										return MkAnd(
											h.eq(cgSysCfgTy(), kernel.App(trs, m), kernel.App(kernel.Const(opsem.SysConfigTerminated), gB)),
											h.eq(valListTy, kernel.App(kernel.Const(opsem.GlobalObs), gA), kernel.App(kernel.Const(opsem.GlobalObs), gB)),
										)
									}))
								})))
						})
						return MkAnd(noUB, MkAnd(noPan, MkAnd(obsMatch, termMatch)))
					})
				}
				exPred := h.lam("trs", cgTrTy(), func(trs kernel.Term) kernel.Term {
					return MkAnd(
						Apps(kernel.Const(opsem.ValidInfTrace), implTr.pDef, trs),
						MkAnd(h.eq(cgSysCfgTy(), kernel.App(trs, EncodeNat(0)), initModel), oneSideFn(trs)),
					)
				})
				hAgree := h.lam("n", cgNatTy(), func(n kernel.Term) kernel.Term {
					return Apps(osGoods[0], kernel.App(tri, n), Apps(implTr.traceInDef, tri, hv, h0, n))
				})
				return h.exI(cgTrTy(), exPred, trsWitness,
					MkAndIntro(
						Apps(kernel.Const(opsem.ValidInfTrace), implTr.pDef, trsWitness),
						MkAnd(h.eq(cgSysCfgTy(), kernel.App(trsWitness, EncodeNat(0)), initModel), oneSideFn(trsWitness)),
						validFrom[0],
						MkAndIntro(
							h.eq(cgSysCfgTy(), kernel.App(trsWitness, EncodeNat(0)), initModel),
							oneSideFn(trsWitness),
							h.refl(cgSysCfgTy(), initModel),
							hAgree)))
			})
		})
	}), nil
}

// extractPropLet unpacks the outer LetTerm("p", CoreGo.Program, pTerm, body) produced by elab.
func extractPropLet(prop kernel.Term) (pTerm kernel.Term, ok bool) {
	lt, isLet := prop.(kernel.LetTerm)
	if !isLet {
		return nil, false
	}
	return lt.Val, true
}

// detectKTraces inspects an elaborated Rung123KSafety Prop to determine whether it uses k=2 or k>2.
func detectKTraces(prop kernel.Term) int {
	lt, ok := prop.(kernel.LetTerm)
	if !ok {
		return 2
	}
	pi, ok := lt.Body.(kernel.PiTerm)
	if !ok {
		return 2
	}
	// k>2 starts with Π trs : (Nat -> InfTrace), whereas k=2 starts with Π tr1 : InfTrace.
	if _, isPi := pi.Type.(kernel.PiTerm); isPi {
		// Extract k from the first NatLt application in pi.Body.
		if arr, ok := pi.Body.(kernel.PiTerm); ok {
			if hypPi, ok := arr.Type.(kernel.PiTerm); ok {
				if ltArr, ok := hypPi.Body.(kernel.PiTerm); ok {
					_, args := AppSpine(ltArr.Type)
					if len(args) == 2 {
						if k, ok := cgDecodeNat(args[1]); ok && k > 2 {
							return k
						}
					}
				}
			}
		}
		return 3
	}
	return 2
}

// synthesizeObligationProof synthesizes a zero-DeclAxiom proof term for spec
// inside e.cb and returns the proof term (whose type is def-eq to spec.Prop).
func (e *execSynth) synthesizeObligationProof(obIdx int, spec elab.SpecObligation, maxSteps int) (kernel.Term, error) {
	pTerm, ok := extractPropLet(spec.Prop)
	if !ok {
		return nil, fmt.Errorf("auto/synth: obligation %q proposition does not have expected Let(p : CoreGo.Program, ...) shape", spec.Name)
	}
	e.buildBaseLib()
	e.buildStepInv()

	compactP := e.compactTerm(pTerm)
	funcs, globals, err := cgParseProgramFuncs(compactP)
	if err != nil {
		return nil, err
	}

	obTag := fmt.Sprintf("ob%d", obIdx)
	pDef := e.def(fmt.Sprintf("%s%s_P", e.prefix, obTag), cgProgTy(), compactP)

	switch spec.Class {
	case elab.Rung123Safety:
		tr, err := e.execAndBuildTrace(obTag, pDef, funcs, globals, spec.EntryFuncID, maxSteps, false)
		if err != nil {
			return nil, err
		}
		return e.finishSafety(obTag, tr), nil

	case elab.Rung123KSafety:
		tr, err := e.execAndBuildTrace(obTag, pDef, funcs, globals, spec.EntryFuncID, maxSteps, false)
		if err != nil {
			return nil, err
		}
		k := detectKTraces(spec.Prop)
		return e.finishKSafety(obTag, tr, k), nil

	case elab.Rung3Liveness:
		if spec.Fairness != "WeakFair" && spec.Fairness != "StrongFair" {
			return nil, fmt.Errorf("liveness under %q is unprovable because traces may stutter forever", spec.Fairness)
		}
		tr, err := e.execAndBuildTrace(obTag, pDef, funcs, globals, spec.EntryFuncID, maxSteps, true)
		if err != nil {
			return nil, err
		}
		return e.finishLiveness(obTag, tr, spec.Fairness)

	case elab.Rung3HyperRefines:
		implTr, err := e.execAndBuildTrace(obTag+"_impl", pDef, funcs, globals, spec.EntryFuncID, maxSteps, false)
		if err != nil {
			return nil, fmt.Errorf("impl trace: %w", err)
		}
		modelTr, err := e.execAndBuildTrace(obTag+"_model", pDef, funcs, globals, spec.ModelEntryFuncID, maxSteps, false)
		if err != nil {
			return nil, fmt.Errorf("model trace: %w", err)
		}
		return e.finishRefines(obTag, implTr, modelTr)

	default:
		tr, err := e.execAndBuildTrace(obTag, pDef, funcs, globals, spec.EntryFuncID, maxSteps, false)
		if err != nil {
			return nil, err
		}
		return e.finishSafety(obTag, tr), nil
	}
}
