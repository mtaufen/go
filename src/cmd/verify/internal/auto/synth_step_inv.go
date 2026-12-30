// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package auto

import (
	"fmt"

	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/opsem"
)

type cgStepGroupSpec struct {
	name string
	idxs []int
}

var cgAutoStepGroups = []cgStepGroupSpec{
	{"skip", nil}, // False
	{"decl_none", []int{55}},
	{"decl_some", []int{53, 54}},
	{"assign_loc", []int{5, 6}},
	{"assign_sel", []int{5, 6, 73, 74, 75}},
	{"assign_idx", []int{5, 6, 80, 81, 82, 83}},
	{"write_sel", []int{76, 77, 78, 79}},
	{"write_idx", []int{84, 85, 86, 87, 88}},
	{"expr", []int{56, 57}},
	{"seq", []int{0, 1, 2, 3, 4, 89}},
	{"if", []int{12, 13, 14}},
	{"for_some", []int{15, 16}},
	{"for_none", []int{17}},
	{"forRun", []int{90, 91, 92, 93, 94, 95}},
	{"return_cons", []int{42}},
	{"return_nil", []int{43}},
	{"returnRun", []int{44, 45, 46, 47}},
	{"assert", []int{58, 59, 60}},
	{"observe", []int{61, 62}},
	{"call", []int{63, 64}},
	{"callRun", []int{65, 66, 67, 68, 69, 70, 71, 72}},
	{"allocStruct", []int{99}},
	{"makeSlice", []int{101, 113, 114}},
	{"len", []int{102, 103, 115}},
	{"copy", []int{104, 116, 117, 118, 119, 120}},
	{"branch", nil}, // False
}

func (e *execSynth) stepMotTy() kernel.Term {
	return e.h.arrs(cgProgTy(), cgNatTy(), cgCfgTy(), cgCfgTy(), PropSort)
}

func cgGroupByName(name string) cgStepGroupSpec {
	for _, g := range cgAutoStepGroups {
		if g.name == name {
			return g
		}
	}
	panic("auto/exec: unknown step group: " + name)
}

func cgClassifyStepC1(c1 kernel.Term) string {
	hd, args := AppSpine(c1)
	if nm, _ := cgConstName(hd); nm != opsem.ConfigRunning || len(args) != 3 {
		return ""
	}
	shd, sargs := AppSpine(args[0])
	snm, _ := cgConstName(shd)
	switch snm {
	case opsem.StmtSkip:
		return "skip"
	case opsem.StmtDecl:
		if len(sargs) == 3 {
			ohd, _ := AppSpine(sargs[2])
			onm, _ := cgConstName(ohd)
			if onm == opsem.OptionNone {
				return "decl_none"
			}
			if onm == opsem.OptionSome {
				return "decl_some"
			}
		}
	case opsem.StmtAssign:
		if len(sargs) == 2 {
			lhd, _ := AppSpine(sargs[0])
			lnm, _ := cgConstName(lhd)
			rhd, _ := AppSpine(sargs[1])
			rnm, _ := cgConstName(rhd)
			switch lnm {
			case opsem.ExprIdent:
				switch rnm {
				case opsem.ExprSelector:
					return "assign_sel"
				case opsem.ExprGlobal, opsem.ExprMakeChan, opsem.ExprRecv, opsem.ExprRecover:
					return ""
				case opsem.ExprIndex:
					return "assign_idx"
				default:
					return "assign_loc"
				}
			case opsem.ExprSelector:
				return "write_sel"
			case opsem.ExprIndex:
				return "write_idx"
			}
		}
	case opsem.StmtExpr:
		return "expr"
	case opsem.StmtSeq:
		return "seq"
	case opsem.StmtIf:
		return "if"
	case opsem.StmtFor:
		if len(sargs) == 2 {
			ohd, _ := AppSpine(sargs[0])
			onm, _ := cgConstName(ohd)
			if onm == opsem.OptionSome {
				return "for_some"
			}
			if onm == opsem.OptionNone {
				return "for_none"
			}
		}
	case opsem.StmtForRun:
		return "forRun"
	case opsem.StmtReturn:
		if len(sargs) == 1 {
			lhd, _ := AppSpine(sargs[0])
			lnm, _ := cgConstName(lhd)
			if lnm == opsem.ListCons {
				return "return_cons"
			}
			if lnm == opsem.ListNil {
				return "return_nil"
			}
		}
	case opsem.StmtReturnRun:
		return "returnRun"
	case opsem.StmtAssert:
		return "assert"
	case opsem.StmtObserve:
		return "observe"
	case opsem.StmtCall:
		return "call"
	case opsem.StmtCallRun:
		return "callRun"
	case opsem.StmtAllocStruct:
		return "allocStruct"
	case opsem.StmtMakeSlice:
		return "makeSlice"
	case opsem.StmtLen:
		return "len"
	case opsem.StmtCopy:
		return "copy"
	case opsem.StmtBranch:
		return "branch"
	}
	return ""
}

func (e *execSynth) cfgMatchRunProp(defRes kernel.Term, onRun func(s, l, g kernel.Term) kernel.Term, c kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.ConfigType+".rec", LevelOne),
		e.h.lam("_", cgCfgTy(), func(kernel.Term) kernel.Term { return PropSort }),
		e.h.lam("s", cgStmtTy(), func(s kernel.Term) kernel.Term {
			return e.h.lam("l", cgLocTy(), func(l kernel.Term) kernel.Term {
				return e.h.lam("g", cgGTy(), func(g kernel.Term) kernel.Term {
					return onRun(s, l, g)
				})
			})
		}),
		defRes,
		e.h.lam("_", cgValTy(), func(kernel.Term) kernel.Term {
			return e.h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return defRes })
		}),
		e.h.lam("_", cgValTy(), func(kernel.Term) kernel.Term {
			return e.h.lam("_", cgGTy(), func(kernel.Term) kernel.Term { return defRes })
		}),
		c,
	)
}

func (e *execSynth) exprMatchProp(defRes kernel.Term, handlers map[int]func() kernel.Term, ex kernel.Term) kernel.Term {
	mk := func(idx int, tys ...kernel.Term) kernel.Term {
		body := defRes
		if fn, ok := handlers[idx]; ok {
			body = fn()
		}
		cur := body
		for i := len(tys) - 1; i >= 0; i-- {
			ty := tys[i]
			c := cur
			cur = e.h.lam("_", ty, func(kernel.Term) kernel.Term { return c })
		}
		return cur
	}
	args := []kernel.Term{
		e.h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term { return PropSort }),
		mk(0),                                                             // invalid
		mk(1, cgNatTy(), cgTyTy()),                                        // ident
		mk(2, cgNatTy(), cgTyTy()),                                        // global
		mk(3, cgLitTy()),                                                  // lit
		mk(4, cgTyTy()),                                                   // nil
		mk(5, cgBopTy(), cgExprTy(), cgExprTy(), PropSort, PropSort),      // binary
		mk(6, cgUopTy(), cgExprTy(), PropSort),                            // unary
		mk(7, cgCkTy(), cgNatTy(), cgAoTy(), cgListTy(cgExprTy())),        // call
		mk(8, cgExprTy(), cgNatTy(), PropSort),                            // selector
		mk(9, cgExprTy(), cgExprTy(), PropSort, PropSort),                 // index
		mk(10, cgTyTy(), cgExprTy(), PropSort),                            // conv
		mk(11, cgTyTy(), cgNatTy()),                                       // makeChan
		mk(12, cgNatTy()),                                                 // closure
		mk(13, cgExprTy(), PropSort),                                      // recv
		mk(14),                                                            // recover
		mk(15, cgExprTy(), PropSort),                                      // panic
		mk(16, cgExprTy(), PropSort),                                      // close
		mk(17, cgNatTy()),                                                 // other
		ex,
	}
	return Apps(kernel.Const(opsem.ExprRec, LevelOne), args...)
}

func (e *execSynth) stmtMatchProp(defRes kernel.Term, handlers map[int]func([]kernel.Term) kernel.Term, st kernel.Term) kernel.Term {
	mk := func(idx int, tys ...kernel.Term) kernel.Term {
		fn, ok := handlers[idx]
		if !ok {
			cur := defRes
			for i := len(tys) - 1; i >= 0; i-- {
				ty := tys[i]
				c := cur
				cur = e.h.lam("_", ty, func(kernel.Term) kernel.Term { return c })
			}
			return cur
		}
		var bnds []hBnd
		for i, ty := range tys {
			bnds = append(bnds, hBnd{fmt.Sprintf("a%d", i), ty})
		}
		return e.h.lams(bnds, func(v func(string) kernel.Term) kernel.Term {
			vs := make([]kernel.Term, len(bnds))
			for i, b := range bnds {
				vs[i] = v(b.n)
			}
			return fn(vs)
		})
	}
	args := []kernel.Term{
		e.h.lam("_", cgStmtTy(), func(kernel.Term) kernel.Term { return PropSort }),
		mk(0),                                                                          // 0 skip
		mk(1, cgNatTy(), cgTyTy(), cgOptTy(cgExprTy())),                                // 1 decl
		mk(2, cgExprTy(), cgExprTy()),                                                  // 2 assign
		mk(3, cgExprTy()),                                                              // 3 expr
		mk(4, cgStmtTy(), cgStmtTy(), PropSort, PropSort),                              // 4 seq
		mk(5, cgExprTy(), cgStmtTy(), cgStmtTy(), PropSort, PropSort),                  // 5 if
		mk(6, cgOptTy(cgExprTy()), cgStmtTy(), PropSort),                               // 6 for
		mk(7, cgListTy(cgArmTy())),                                                     // 7 select
		mk(8, cgListTy(cgExprTy())),                                                    // 8 return
		mk(9, cgListTy(cgExprTy())),                                                    // 9 returnRun
		mk(10, cgExprTy(), cgExprTy()),                                                 // 10 send
		mk(11, cgExprTy()),                                                             // 11 close
		mk(12, cgNatTy(), cgListTy(cgExprTy())),                                        // 12 go
		mk(13, cgNatTy(), cgListTy(cgExprTy())),                                        // 13 defer
		mk(14, cgExprTy()),                                                             // 14 panic
		mk(15, cgExprTy()),                                                             // 15 panicRun
		mk(16, cgExprTy()),                                                             // 16 lock
		mk(17, cgExprTy()),                                                             // 17 unlock
		mk(18, cgNatTy(), cgExprTy()),                                                  // 18 atomicStore
		mk(19, cgNatTy(), cgNatTy()),                                                   // 19 atomicLoad
		mk(20, cgNatTy(), cgNatTy(), cgExprTy()),                                       // 20 atomicAdd
		mk(21, cgNatTy(), cgNatTy(), cgExprTy(), cgExprTy()),                           // 21 atomicCAS
		mk(22, cgNatTy(), cgStmtTy(), PropSort),                                        // 22 label
		mk(23, cgNatTy()),                                                              // 23 branch
		mk(24, cgExprTy()),                                                             // 24 assert
		mk(25, cgListTy(cgExprTy())),                                                   // 25 observe
		mk(26, cgListTy(cgNatTy()), cgNatTy(), cgListTy(cgExprTy())),                   // 26 call
		mk(27, cgListTy(cgNatTy()), cgStmtTy(), PropSort),                              // 27 callRun
		mk(28, cgOptTy(cgExprTy()), cgStmtTy(), cgStmtTy(), PropSort, PropSort),        // 28 forRun
		mk(29, cgNatTy(), cgNatTy(), cgExprTy()),                                       // 29 recvOk
		mk(30, cgNatTy(), cgNatTy()),                                                   // 30 allocStruct
		mk(31, cgExprTy(), cgNatTy()),                                                  // 31 initMutex
		mk(32, cgNatTy(), cgExprTy(), cgTyTy()),                                        // 32 makeSlice
		mk(33, cgNatTy(), cgExprTy()),                                                  // 33 len
		mk(34, cgExprTy(), cgExprTy()),                                                 // 34 copy
		mk(35, cgNatTy(), cgExprTy(), cgNatTy()),                                       // 35 atomicLoadPtr
		mk(36, cgNatTy(), cgExprTy(), cgNatTy(), cgExprTy()),                           // 36 atomicAddPtr
		st,
	}
	return Apps(kernel.Const(opsem.StmtRec, LevelOne), args...)
}

func (e *execSynth) buildStepRes(p, tid, c1, c2 kernel.Term) kernel.Term {
	gApp := func(name string) kernel.Term {
		return Apps(kernel.Const(e.prefix+"G_"+name), p, tid, c1, c2)
	}
	return e.cfgMatchRunProp(MkTrue(), func(s, _, _ kernel.Term) kernel.Term {
		return e.stmtMatchProp(MkTrue(), map[int]func([]kernel.Term) kernel.Term{
			0: func([]kernel.Term) kernel.Term { return MkFalse() },
			1: func(sa []kernel.Term) kernel.Term {
				return Apps(kernel.Const(opsem.OptionRec, LevelOne), cgExprTy(),
					e.h.lam("_", cgOptTy(cgExprTy()), func(kernel.Term) kernel.Term { return PropSort }),
					gApp("decl_none"),
					e.h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term { return gApp("decl_some") }),
					sa[2])
			},
			2: func(sa []kernel.Term) kernel.Term {
				rhsIdent := e.exprMatchProp(gApp("assign_loc"), map[int]func() kernel.Term{
					2:  func() kernel.Term { return MkTrue() },
					11: func() kernel.Term { return MkTrue() },
					13: func() kernel.Term { return MkTrue() },
					14: func() kernel.Term { return MkTrue() },
					8:  func() kernel.Term { return gApp("assign_sel") },
					9:  func() kernel.Term { return gApp("assign_idx") },
				}, sa[1])
				return e.exprMatchProp(MkTrue(), map[int]func() kernel.Term{
					1: func() kernel.Term { return rhsIdent },
					8: func() kernel.Term { return gApp("write_sel") },
					9: func() kernel.Term { return gApp("write_idx") },
				}, sa[0])
			},
			3: func([]kernel.Term) kernel.Term { return gApp("expr") },
			4: func([]kernel.Term) kernel.Term { return gApp("seq") },
			5: func([]kernel.Term) kernel.Term { return gApp("if") },
			6: func(sa []kernel.Term) kernel.Term {
				return Apps(kernel.Const(opsem.OptionRec, LevelOne), cgExprTy(),
					e.h.lam("_", cgOptTy(cgExprTy()), func(kernel.Term) kernel.Term { return PropSort }),
					gApp("for_none"),
					e.h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term { return gApp("for_some") }),
					sa[0])
			},
			8: func(sa []kernel.Term) kernel.Term {
				return Apps(kernel.Const(opsem.ListRec, LevelOne), cgExprTy(),
					e.h.lam("_", cgListTy(cgExprTy()), func(kernel.Term) kernel.Term { return PropSort }),
					gApp("return_nil"),
					e.h.lam("_", cgExprTy(), func(kernel.Term) kernel.Term {
						return e.h.lam("_", cgListTy(cgExprTy()), func(kernel.Term) kernel.Term {
							return e.h.lam("_", PropSort, func(kernel.Term) kernel.Term { return gApp("return_cons") })
						})
					}), sa[0])
			},
			9:  func([]kernel.Term) kernel.Term { return gApp("returnRun") },
			23: func([]kernel.Term) kernel.Term { return MkFalse() },
			24: func([]kernel.Term) kernel.Term { return gApp("assert") },
			25: func([]kernel.Term) kernel.Term { return gApp("observe") },
			26: func([]kernel.Term) kernel.Term { return gApp("call") },
			27: func([]kernel.Term) kernel.Term { return gApp("callRun") },
			28: func([]kernel.Term) kernel.Term { return gApp("forRun") },
			30: func([]kernel.Term) kernel.Term { return gApp("allocStruct") },
			32: func([]kernel.Term) kernel.Term { return gApp("makeSlice") },
			33: func([]kernel.Term) kernel.Term { return gApp("len") },
			34: func([]kernel.Term) kernel.Term { return gApp("copy") },
		}, s)
	}, c1)
}

func (e *execSynth) buildStepInv() {
	if _, ok := e.defs[e.prefix+"StepInv"]; ok {
		return
	}
	specs := cgStepSpecs()
	specByIdx := make(map[int]cgStepCtorSpec, len(specs))
	for _, sp := range specs {
		specByIdx[sp.idx] = sp
	}
	motTy := e.stepMotTy()

	// 1. Define Auto.Exec.Case_<idx> (R : Prog -> Nat -> Cfg -> Cfg -> Prop) : Prop
	seen := make(map[int]bool)
	for _, g := range cgAutoStepGroups {
		for _, idx := range g.idxs {
			if seen[idx] {
				continue
			}
			seen[idx] = true
			sp := specByIdx[idx]
			ty := e.h.arr(motTy, PropSort)
			val := e.h.lam("R", motTy, func(R kernel.Term) kernel.Term {
				return e.h.pis(sp.binders, func(v func(string) kernel.Term) kernel.Term {
					prems, concl := sp.build(v)
					_, ca := AppSpine(concl)
					return e.h.arrs(append(prems, Apps(R, ca[0], ca[1], ca[2], ca[3]))...)
				})
			})
			e.def(fmt.Sprintf("%sCase_%d", e.prefix, idx), ty, val)
		}
	}

	// 2. Define Auto.Exec.G_<name> : Prog -> Nat -> Cfg -> Cfg -> Prop
	for _, g := range cgAutoStepGroups {
		if len(g.idxs) == 0 {
			continue
		}
		idxs := g.idxs
		val := e.h.lams([]hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"c1", cgCfgTy()}, {"c2", cgCfgTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return e.h.pi("R", motTy, func(R kernel.Term) kernel.Term {
				var cs []kernel.Term
				for _, idx := range idxs {
					cs = append(cs, kernel.App(kernel.Const(fmt.Sprintf("%sCase_%d", e.prefix, idx)), R))
				}
				return e.h.arrs(append(cs, Apps(R, v("p"), v("tid"), v("c1"), v("c2")))...)
			})
		})
		e.def(e.prefix+"G_"+g.name, motTy, val)
	}

	// 3. Define Auto.Exec.StepInv with a SINGLE CoreGo.Step.rec!
	mkPick := func(idxs []int, pickIdx int, vv func(string) kernel.Term, ps []kernel.Term) kernel.Term {
		sp := specByIdx[pickIdx]
		pos := -1
		for i, ix := range idxs {
			if ix == pickIdx {
				pos = i
				break
			}
		}
		if pos < 0 {
			panic("auto/exec: pickIdx not in group")
		}
		return e.h.lam("R", motTy, func(R kernel.Term) kernel.Term {
			var cs []kernel.Term
			for _, ix := range idxs {
				cs = append(cs, kernel.App(kernel.Const(fmt.Sprintf("%sCase_%d", e.prefix, ix)), R))
			}
			return e.h.lamPrems(cs, func(hs []kernel.Term) kernel.Term {
				callArgs := make([]kernel.Term, 0, len(sp.binders)+len(ps))
				for _, b := range sp.binders {
					callArgs = append(callArgs, vv(b.n))
				}
				callArgs = append(callArgs, ps...)
				return Apps(hs[pos], callArgs...)
			})
		})
	}

	stepResDef := e.def(e.prefix+"StepRes", motTy,
		e.h.lams([]hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"c1", cgCfgTy()}, {"c2", cgCfgTy()}}, func(v func(string) kernel.Term) kernel.Term {
			return e.buildStepRes(v("p"), v("tid"), v("c1"), v("c2"))
		}))

	// Motive for CoreGo.Step.rec: fun p tid c1 c2 _ => StepRes p tid c1 c2
	motive := e.h.lams([]hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"c1", cgCfgTy()}, {"c2", cgCfgTy()}}, func(v func(string) kernel.Term) kernel.Term {
		return e.h.lam("_", cgStep(v("p"), v("tid"), v("c1"), v("c2")), func(kernel.Term) kernel.Term {
			return Apps(stepResDef, v("p"), v("tid"), v("c1"), v("c2"))
		})
	})

	// Hoist pickers for ctors 5 & 6 into compact DeclDefs so Expr.rec does not duplicate terms.
	assignPickDef := make(map[string]kernel.Term)
	for _, aIdx := range []int{5, 6} {
		sp := specByIdx[aIdx]
		for _, gName := range []string{"assign_loc", "assign_sel", "assign_idx"} {
			g := cgGroupByName(gName)
			key := fmt.Sprintf("%s_%d", gName, aIdx)
			ty := e.h.pis(sp.binders, func(v func(string) kernel.Term) kernel.Term {
				prems, concl := sp.build(v)
				_, ca := AppSpine(concl)
				return e.h.arrs(append(prems, Apps(kernel.Const(e.prefix+"G_"+gName), ca[0], ca[1], ca[2], ca[3]))...)
			})
			val := e.h.lams(sp.binders, func(v func(string) kernel.Term) kernel.Term {
				prems, _ := sp.build(v)
				return e.h.lamPrems(prems, func(hs []kernel.Term) kernel.Term {
					return mkPick(g.idxs, aIdx, v, hs)
				})
			})
			assignPickDef[key] = e.def(fmt.Sprintf("%sPick_%s", e.prefix, key), ty, val)
		}
	}

	minors := make([]kernel.Term, len(specs))
	for i, sp := range specs {
		sp := sp
		minorTy := e.h.pis(sp.binders, func(v func(string) kernel.Term) kernel.Term {
			prems, concl := sp.build(v)
			_, ca := AppSpine(concl)
			var allPrems []kernel.Term
			allPrems = append(allPrems, prems...)
			for _, rp := range sp.recPrems {
				_, ra := AppSpine(prems[rp])
				allPrems = append(allPrems, Apps(stepResDef, ra[0], ra[1], ra[2], ra[3]))
			}
			return e.h.arrs(append(allPrems, Apps(stepResDef, ca[0], ca[1], ca[2], ca[3]))...)
		})
		minorVal := e.h.lams(sp.binders, func(v func(string) kernel.Term) kernel.Term {
			prems, concl := sp.build(v)
			_, ca := AppSpine(concl)
			var allPrems []kernel.Term
			allPrems = append(allPrems, prems...)
			for _, rp := range sp.recPrems {
				_, ra := AppSpine(prems[rp])
				allPrems = append(allPrems, Apps(stepResDef, ra[0], ra[1], ra[2], ra[3]))
			}
			return e.h.lamPrems(allPrems, func(hs []kernel.Term) kernel.Term {
				origPrems := hs[:len(prems)]
				if sp.idx == 5 || sp.idx == 6 {
					callPick := func(gName string) kernel.Term {
						key := fmt.Sprintf("%s_%d", gName, sp.idx)
						callArgs := make([]kernel.Term, 0, len(sp.binders)+len(origPrems))
						for _, b := range sp.binders {
							callArgs = append(callArgs, v(b.n))
						}
						callArgs = append(callArgs, origPrems...)
						return Apps(assignPickDef[key], callArgs...)
					}
					rhs := v("rhs")
					return e.exprMatchPropDep(
						callPick("assign_loc"),
						map[int]func() kernel.Term{
							2:  func() kernel.Term { return MkTrueIntro() },
							11: func() kernel.Term { return MkTrueIntro() },
							13: func() kernel.Term { return MkTrueIntro() },
							14: func() kernel.Term { return MkTrueIntro() },
							8:  func() kernel.Term { return callPick("assign_sel") },
							9:  func() kernel.Term { return callPick("assign_idx") },
						},
						rhs,
						e.h.lam("re", cgExprTy(), func(re kernel.Term) kernel.Term {
							return e.exprMatchProp(Apps(kernel.Const(e.prefix+"G_assign_loc"), ca[0], ca[1], ca[2], ca[3]), map[int]func() kernel.Term{
								2:  func() kernel.Term { return MkTrue() },
								11: func() kernel.Term { return MkTrue() },
								13: func() kernel.Term { return MkTrue() },
								14: func() kernel.Term { return MkTrue() },
								8:  func() kernel.Term { return Apps(kernel.Const(e.prefix+"G_assign_sel"), ca[0], ca[1], ca[2], ca[3]) },
								9:  func() kernel.Term { return Apps(kernel.Const(e.prefix+"G_assign_idx"), ca[0], ca[1], ca[2], ca[3]) },
							}, re)
						}),
					)
				}
				gName := cgClassifyStepC1(ca[2])
				if gName == "" {
					return MkTrueIntro()
				}
				g := cgGroupByName(gName)
				return mkPick(g.idxs, sp.idx, v, origPrems)
			})
		})
		minors[i] = e.def(fmt.Sprintf("%ssm_%d", e.prefix, sp.idx), minorTy, minorVal)
	}

	stepInvTy := e.h.pis([]hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"c1", cgCfgTy()}, {"c2", cgCfgTy()}}, func(v func(string) kernel.Term) kernel.Term {
		return e.h.arr(cgStep(v("p"), v("tid"), v("c1"), v("c2")), Apps(stepResDef, v("p"), v("tid"), v("c1"), v("c2")))
	})
	stepInvVal := e.h.lams([]hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"c1", cgCfgTy()}, {"c2", cgCfgTy()}}, func(v func(string) kernel.Term) kernel.Term {
		return e.h.lam("hs", cgStep(v("p"), v("tid"), v("c1"), v("c2")), func(hs kernel.Term) kernel.Term {
			args := make([]kernel.Term, 0, len(minors)+6)
			args = append(args, motive)
			args = append(args, minors...)
			args = append(args, v("p"), v("tid"), v("c1"), v("c2"), hs)
			return Apps(kernel.Const(opsem.Step+".rec"), args...)
		})
	})
	e.def(e.prefix+"StepInv", stepInvTy, stepInvVal)
}

func (e *execSynth) exprMatchPropDep(defRes kernel.Term, handlers map[int]func() kernel.Term, ex, motive kernel.Term) kernel.Term {
	mk := func(idx int, tys ...kernel.Term) kernel.Term {
		body := defRes
		if fn, ok := handlers[idx]; ok {
			body = fn()
		}
		cur := body
		for i := len(tys) - 1; i >= 0; i-- {
			ty := tys[i]
			c := cur
			cur = e.h.lam("_", ty, func(kernel.Term) kernel.Term { return c })
		}
		return cur
	}
	// Dependent Expr.rec at LevelZero (Prop elimination).
	mkRec := func(idx int, preTys []kernel.Term, ihArgs []int) kernel.Term {
		body := defRes
		if fn, ok := handlers[idx]; ok {
			body = fn()
		}
		var bnds []hBnd
		for i, ty := range preTys {
			bnds = append(bnds, hBnd{fmt.Sprintf("x%d", i), ty})
		}
		return e.h.lams(bnds, func(v func(string) kernel.Term) kernel.Term {
			var ihTys []kernel.Term
			for _, a := range ihArgs {
				ihTys = append(ihTys, kernel.App(motive, v(fmt.Sprintf("x%d", a))))
			}
			return e.h.lamPrems(ihTys, func([]kernel.Term) kernel.Term { return body })
		})
	}
	args := []kernel.Term{
		motive,
		mk(0),
		mk(1, cgNatTy(), cgTyTy()),
		mk(2, cgNatTy(), cgTyTy()),
		mk(3, cgLitTy()),
		mk(4, cgTyTy()),
		mkRec(5, []kernel.Term{cgBopTy(), cgExprTy(), cgExprTy()}, []int{1, 2}),
		mkRec(6, []kernel.Term{cgUopTy(), cgExprTy()}, []int{1}),
		mk(7, cgCkTy(), cgNatTy(), cgAoTy(), cgListTy(cgExprTy())),
		mkRec(8, []kernel.Term{cgExprTy(), cgNatTy()}, []int{0}),
		mkRec(9, []kernel.Term{cgExprTy(), cgExprTy()}, []int{0, 1}),
		mkRec(10, []kernel.Term{cgTyTy(), cgExprTy()}, []int{1}),
		mk(11, cgTyTy(), cgNatTy()),
		mk(12, cgNatTy()),
		mkRec(13, []kernel.Term{cgExprTy()}, []int{0}),
		mk(14),
		mkRec(15, []kernel.Term{cgExprTy()}, []int{0}),
		mkRec(16, []kernel.Term{cgExprTy()}, []int{0}),
		mk(17, cgNatTy()),
		ex,
	}
	return Apps(kernel.Const(opsem.ExprRec, LevelZero), args...)
}
