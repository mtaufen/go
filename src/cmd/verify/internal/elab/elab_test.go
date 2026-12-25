// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package elab

import (
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"cmd/verify/internal/coreir"
	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/csl"
	"cmd/verify/internal/logic/live"
	"cmd/verify/internal/logic/opsem"
	"cmd/verify/internal/logic/rel"
	"cmd/verify/internal/tcb"
)

func vCall(method string, args ...coreir.Expr) coreir.Expr {
	return coreir.Expr{
		Kind:      coreir.ExprCall,
		CallKind:  coreir.CallDirect,
		CalleeSym: "github.com/mtaufen/go-verify.(*V)." + method,
		Fun: &coreir.Expr{
			Kind: coreir.ExprSelector,
			X:    &coreir.Expr{Kind: coreir.ExprIdent, Name: "v"},
			Sel:  method,
		},
		Args: args,
	}
}

func pkgCall(sym string, args ...coreir.Expr) coreir.Expr {
	return coreir.Expr{
		Kind:      coreir.ExprCall,
		CallKind:  coreir.CallDirect,
		CalleeSym: "github.com/mtaufen/go-verify." + sym,
		Args:      args,
	}
}

func closureExpr(sym string) coreir.Expr {
	return coreir.Expr{
		Kind:    coreir.ExprClosure,
		FuncSym: sym,
	}
}

func verifyVParams() []coreir.Var {
	return []coreir.Var{
		{Name: "v", Type: coreir.Type{Kind: coreir.TypePtr, Elem: &coreir.Type{Kind: coreir.TypeNamed, Sym: "github.com/mtaufen/go-verify.V"}}},
	}
}

func TestElaborateSpecsHelpersAndRungs(t *testing.T) {
	prog := &coreir.Program{
		PkgPath: "example.com/demo",
		PtrSize: 8,
		Funcs: map[string]*coreir.Func{
			"example.com/demo.target": {
				Sym:  "example.com/demo.target",
				Name: "target",
				Body: []coreir.Stmt{
					{Kind: coreir.StmtFor, Path: "loop[0]"},
				},
			},
			"example.com/demo.VerifySafety": {
				Sym:    "example.com/demo.VerifySafety",
				Name:   "VerifySafety",
				Params: verifyVParams(),
				Body: []coreir.Stmt{
					// Unrelated db.Exists(ctx, key) must NOT be misclassified as a spec obligation.
					{
						Kind: coreir.StmtExpr,
						Expr: &coreir.Expr{
							Kind:      coreir.ExprCall,
							CallKind:  coreir.CallDirect,
							CalleeSym: "example.com/db.(*DB).Exists",
							Fun: &coreir.Expr{
								Kind: coreir.ExprSelector,
								X: &coreir.Expr{
									Kind: coreir.ExprIdent,
									Name: "db",
									Type: coreir.Type{Kind: coreir.TypePtr, Elem: &coreir.Type{Kind: coreir.TypeNamed, Sym: "example.com/db.DB"}},
								},
								Sel: "Exists",
							},
						},
					},
					{
						Kind: coreir.StmtExpr,
						Expr: func() *coreir.Expr {
							c := vCall("Safety",
								pkgCall("Concurrent", coreir.Expr{Kind: coreir.ExprIdent, Name: "NoFairness", Sym: "github.com/mtaufen/go-verify.NoFairness"}),
								closureExpr("example.com/demo.VerifySafety.func1"),
							)
							return &c
						}(),
					},
				},
			},
			"example.com/demo.VerifySafety.func1": {
				Sym:       "example.com/demo.VerifySafety.func1",
				Name:      "func1",
				IsClosure: true,
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtExpr,
						Expr: func() *coreir.Expr {
							c := pkgCall("Assume", coreir.Expr{Kind: coreir.ExprLit, Lit: &coreir.LitVal{Kind: coreir.LitBool, Bool: true}})
							return &c
						}(),
					},
				},
			},
			"example.com/demo.VerifyNI": {
				Sym:    "example.com/demo.VerifyNI",
				Name:   "VerifyNI",
				Params: verifyVParams(),
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtExpr,
						Expr: func() *coreir.Expr {
							c := vCall("NonInterference",
								pkgCall("Sequential"),
								closureExpr("example.com/demo.VerifyNI.func1"),
							)
							return &c
						}(),
					},
				},
			},
			"example.com/demo.VerifyNI.func1": {
				Sym:       "example.com/demo.VerifyNI.func1",
				Name:      "func1",
				IsClosure: true,
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtExpr,
						Expr: func() *coreir.Expr {
							c := pkgCall("Declassify", coreir.Expr{Kind: coreir.ExprIdent, Name: "publicLen"})
							return &c
						}(),
					},
				},
			},
			"example.com/demo.VerifyEventually": {
				Sym:    "example.com/demo.VerifyEventually",
				Name:   "VerifyEventually",
				Params: verifyVParams(),
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtExpr,
						Expr: func() *coreir.Expr {
							c := vCall("Eventually",
								pkgCall("Concurrent", coreir.Expr{Kind: coreir.ExprIdent, Name: "WeakFair", Sym: "github.com/mtaufen/go-verify.WeakFair"}),
								closureExpr("example.com/demo.VerifyEventually.func1"),
								pkgCall("Always", coreir.Expr{Kind: coreir.ExprIdent, Name: "done"}),
							)
							return &c
						}(),
					},
				},
			},
			"example.com/demo.VerifyEventually.func1": {
				Sym:       "example.com/demo.VerifyEventually.func1",
				Name:      "func1",
				IsClosure: true,
			},
			"example.com/demo.impl": {
				Sym:  "example.com/demo.impl",
				Name: "impl",
			},
			"example.com/demo.model": {
				Sym:  "example.com/demo.model",
				Name: "model",
			},
			"example.com/demo.VerifyRefines": {
				Sym:    "example.com/demo.VerifyRefines",
				Name:   "VerifyRefines",
				Params: verifyVParams(),
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtExpr,
						Expr: func() *coreir.Expr {
							c := vCall("Refines",
								pkgCall("Crashable", coreir.Expr{Kind: coreir.ExprIdent, Name: "disk"}),
								closureExpr("example.com/demo.impl"),
								closureExpr("example.com/demo.model"),
							)
							return &c
						}(),
					},
				},
			},
			"example.com/demo.myForAll2Helper": {
				Sym:  "example.com/demo.myForAll2Helper",
				Name: "myForAll2Helper",
				Params: []coreir.Var{
					{Name: "v"},
					{Name: "env"},
					{Name: "fn"},
				},
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtExpr,
						Expr: func() *coreir.Expr {
							c := vCall("ForAll2",
								coreir.Expr{Kind: coreir.ExprIdent, Name: "env"},
								coreir.Expr{Kind: coreir.ExprIdent, Name: "fn"},
							)
							return &c
						}(),
					},
				},
			},
			"example.com/demo.VerifyCustomHelper": {
				Sym:    "example.com/demo.VerifyCustomHelper",
				Name:   "VerifyCustomHelper",
				Params: verifyVParams(),
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtExpr,
						Expr: &coreir.Expr{
							Kind:      coreir.ExprCall,
							CallKind:  coreir.CallDirect,
							CalleeSym: "example.com/demo.myForAll2Helper",
							Args: []coreir.Expr{
								{Kind: coreir.ExprIdent, Name: "v"},
								pkgCall("Concurrent", coreir.Expr{Kind: coreir.ExprIdent, Name: "StrongFair", Sym: "github.com/mtaufen/go-verify.StrongFair"}),
								closureExpr("example.com/demo.VerifyNI.func1"),
							},
						},
					},
				},
			},
			"example.com/demo.VerifyMixedNeverDowngrades": {
				Sym:    "example.com/demo.VerifyMixedNeverDowngrades",
				Name:   "VerifyMixedNeverDowngrades",
				Params: verifyVParams(),
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtExpr,
						Expr: func() *coreir.Expr {
							c := vCall("Safety",
								pkgCall("Sequential"),
								closureExpr("example.com/demo.VerifyMixedNeverDowngrades.func1"),
							)
							return &c
						}(),
					},
				},
			},
			"example.com/demo.VerifyMixedNeverDowngrades.func1": {
				Sym:       "example.com/demo.VerifyMixedNeverDowngrades.func1",
				Name:      "func1",
				IsClosure: true,
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtExpr,
						Expr: func() *coreir.Expr {
							c := pkgCall("Eventually", coreir.Expr{Kind: coreir.ExprIdent, Name: "ok"})
							return &c
						}(),
					},
				},
			},
			"example.com/demo.VerifyRefinesNoDowngrade": {
				Sym:    "example.com/demo.VerifyRefinesNoDowngrade",
				Name:   "VerifyRefinesNoDowngrade",
				Params: verifyVParams(),
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtExpr,
						Expr: func() *coreir.Expr {
							c := vCall("Safety", pkgCall("Sequential"), closureExpr("example.com/demo.VerifySafety.func1"))
							return &c
						}(),
					},
					{
						Kind: coreir.StmtExpr,
						Expr: func() *coreir.Expr {
							c := vCall("Refines", pkgCall("Sequential"), closureExpr("example.com/demo.impl"), closureExpr("example.com/demo.model"))
							return &c
						}(),
					},
				},
			},
		},
	}

	specs, err := ElaborateSpecs(prog, nil)
	if err != nil {
		t.Fatalf("ElaborateSpecs: %v", err)
	}

	byName := make(map[string]SpecObligation, len(specs))
	for _, s := range specs {
		byName[s.Name] = s
	}

	// Verify db.Exists did NOT create an extra obligation under VerifySafety.
	if _, ok := byName["VerifySafety"]; !ok {
		t.Fatalf("missing VerifySafety (db.Exists may have been misclassified): %+v", specs)
	} else {
		s := byName["VerifySafety"]
		if s.Class != Rung123Safety {
			t.Errorf("VerifySafety.Class = %q, want %q", s.Class, Rung123Safety)
		}
		if s.Prop == nil {
			t.Errorf("VerifySafety.Prop is nil")
		}
		hasAssume := false
		hasNoOOM := false
		for _, a := range s.Assumptions {
			if a.Kind == tcb.KindAssume {
				hasAssume = true
			}
			if a.Kind == tcb.KindNoOOM {
				hasNoOOM = true
			}
		}
		if !hasAssume {
			t.Errorf("VerifySafety missing Assume entry from unfolded closure: %+v", s.Assumptions)
		}
		if !hasNoOOM {
			t.Errorf("VerifySafety missing NoOOM entry for non-crashable env: %+v", s.Assumptions)
		}
	}

	if s, ok := byName["VerifyNI"]; !ok {
		t.Fatalf("missing VerifyNI in %+v", specs)
	} else {
		if s.Class != Rung123KSafety {
			t.Errorf("VerifyNI.Class = %q, want %q", s.Class, Rung123KSafety)
		}
		if !slices.Contains(s.Declassifications, "publicLen") {
			t.Errorf("VerifyNI.Declassifications = %v, want publicLen", s.Declassifications)
		}
	}

	if s, ok := byName["VerifyEventually"]; !ok {
		t.Fatalf("missing VerifyEventually in %+v", specs)
	} else {
		if s.Class != Rung3Liveness {
			t.Errorf("VerifyEventually.Class = %q, want %q", s.Class, Rung3Liveness)
		}
		if s.Fairness != "WeakFair" {
			t.Errorf("VerifyEventually.Fairness = %q, want WeakFair", s.Fairness)
		}
	}

	if s, ok := byName["VerifyRefines"]; !ok {
		t.Fatalf("missing VerifyRefines in %+v", specs)
	} else {
		if s.Class != Rung3HyperRefines {
			t.Errorf("VerifyRefines.Class = %q, want %q", s.Class, Rung3HyperRefines)
		}
		for _, a := range s.Assumptions {
			if a.Kind == tcb.KindNoOOM {
				t.Errorf("VerifyRefines in Crashable env should not record NoOOM: %+v", s.Assumptions)
			}
		}
	}

	if s, ok := byName["VerifyCustomHelper"]; !ok {
		t.Fatalf("missing VerifyCustomHelper in %+v", specs)
	} else {
		if s.Class != Rung123KSafety {
			t.Errorf("VerifyCustomHelper.Class = %q, want %q", s.Class, Rung123KSafety)
		}
		if s.Fairness != "StrongFair" {
			t.Errorf("VerifyCustomHelper.Fairness = %q, want StrongFair", s.Fairness)
		}
		if !slices.Contains(s.Declassifications, "publicLen") {
			t.Errorf("VerifyCustomHelper.Declassifications = %v, want publicLen", s.Declassifications)
		}
	}

	if s, ok := byName["VerifyMixedNeverDowngrades"]; !ok {
		t.Fatalf("missing VerifyMixedNeverDowngrades in %+v", specs)
	} else if s.Class != Rung3Liveness {
		t.Errorf("VerifyMixedNeverDowngrades.Class = %q, want %q (must never downgrade Eventually)", s.Class, Rung3Liveness)
	}

	foundRefines := false
	for _, s := range specs {
		if strings.HasPrefix(s.Name, "VerifyRefinesNoDowngrade") && s.Class == Rung3HyperRefines {
			foundRefines = true
		}
	}
	if !foundRefines {
		t.Errorf("VerifyRefinesNoDowngrade must preserve Rung3HyperRefines obligation, got %+v", specs)
	}

	// Verify every elaborated SpecObligation.Prop strictly type-checks as Prop in the kernel
	// and contains NO outer unproved hypotheses (InvHolds, AssumeRelContract, AssumeRelKContract, Simulates).
	env, err := DefaultLogicEnv()
	if err != nil {
		t.Fatalf("DefaultLogicEnv: %v", err)
	}
	emb, embSpecs, err := ElaborateProgram(prog, nil)
	if err != nil {
		t.Fatalf("ElaborateProgram: %v", err)
	}
	if len(embSpecs) != len(specs) {
		t.Fatalf("ElaborateProgram returned %d specs, ElaborateSpecs returned %d", len(embSpecs), len(specs))
	}
	if emb == nil || emb.Term == nil {
		t.Fatal("ElaborateProgram returned nil embedded program")
	}
	for i, s := range embSpecs {
		name := strings.ReplaceAll(strings.ReplaceAll(s.Name, "/", "_"), "[", "_")
		name = strings.ReplaceAll(name, "]", "")
		if err := env.AddDef("_check_"+name+"_"+string(rune('a'+i)), kernel.Prop(), s.Prop, nil); err != nil {
			t.Errorf("SpecObligation %q (%s) Prop failed kernel type-check: %v\nProp: %s", s.Name, s.Class, err, s.Prop)
		}
		if s.EntryFuncID <= 0 {
			t.Errorf("SpecObligation %q (%s) has invalid EntryFuncID=%d (want > 0)", s.Name, s.Class, s.EntryFuncID)
		}
		if s.Class == Rung3HyperRefines && s.ModelEntryFuncID <= 0 {
			t.Errorf("SpecObligation %q (%s) has invalid ModelEntryFuncID=%d (want > 0)", s.Name, s.Class, s.ModelEntryFuncID)
		}
		propStr := s.Prop.String()
		for _, forbidden := range []string{csl.InvHolds, rel.AssumeRelContract, rel.AssumeRelKContract, rel.Simulates, rel.RelHoare, rel.RelHoareK} {
			if strings.Contains(propStr, forbidden) {
				t.Errorf("SpecObligation %q (%s) Prop must be hypothesis-free, but contains %q:\n%s", s.Name, s.Class, forbidden, propStr)
			}
		}
	}

	pTerm := emb.Term
	// Verify k-trace (>2) Rung123KSafety Prop is concrete and hypothesis-free (no AssumeRelKContract).
	kProp := buildObligationProp(SpecObligation{Name: "k3", Class: Rung123KSafety, EntryFuncID: 1}, 3, pTerm)
	if err := env.AddDef("_check_k3", kernel.Prop(), kProp, nil); err != nil {
		t.Errorf("k3 Rung123KSafety Prop failed kernel type-check: %v", err)
	}
	if strings.Contains(kProp.String(), rel.AssumeRelKContract) {
		t.Errorf("k3 Rung123KSafety Prop must not contain AssumeRelKContract:\n%s", kProp)
	}

	// Verify bare library theorem applications do NOT discharge concrete hypothesis-free props.
	if _, err := env.Prove("_reject_safety_lib", byName["VerifySafety"].Prop, kernel.App(kernel.Const(csl.AdequacyInfTrace), pTerm)); err == nil {
		t.Errorf("bare (CSL.AdequacyInfTrace pTerm) must NOT discharge concrete VerifySafety Prop")
	}
	if _, err := env.Prove("_reject_ni_lib", byName["VerifyNI"].Prop, kernel.App(kernel.Const(rel.ApplyRelContract), pTerm)); err == nil {
		t.Errorf("bare (Rel.ApplyRelContract pTerm) must NOT discharge concrete VerifyNI Prop")
	}
	if _, err := env.Prove("_reject_live_wf_lib", byName["VerifyEventually"].Prop, kernel.App(kernel.Const(live.LeadsToWFWeak), pTerm)); err == nil {
		t.Errorf("bare (Live.LeadsToWFWeak pTerm) must NOT discharge concrete VerifyEventually Prop")
	}
	liveSF := buildObligationProp(SpecObligation{Name: "liveSF", Class: Rung3Liveness, Fairness: "StrongFair", EntryFuncID: byName["VerifyEventually"].EntryFuncID}, 0, pTerm)
	if err := env.AddDef("_check_live_sf", kernel.Prop(), liveSF, nil); err != nil {
		t.Errorf("StrongFair liveness Prop failed kernel type-check: %v", err)
	}
	if _, err := env.Prove("_reject_live_sf_lib", liveSF, kernel.App(kernel.Const(live.LeadsToWFStrong), pTerm)); err == nil {
		t.Errorf("bare (Live.LeadsToWFStrong pTerm) must NOT discharge concrete StrongFair liveness Prop")
	}
	if _, err := env.Prove("_reject_refines_lib", byName["VerifyRefines"].Prop, kernel.App(kernel.Const(rel.RefinesSim), pTerm)); err == nil {
		t.Errorf("bare (Rel.RefinesSim pTerm) must NOT discharge concrete VerifyRefines Prop")
	}
	// Verify WeakFair, StrongFair, and NoFairness liveness props are distinct and NoFairness is provably FALSE.
	liveWF := byName["VerifyEventually"].Prop
	liveNF := buildObligationProp(SpecObligation{Name: "liveNF", Class: Rung3Liveness, Fairness: "NoFairness", EntryFuncID: byName["VerifyEventually"].EntryFuncID}, 0, pTerm)
	if err := env.AddDef("_check_live_nf", kernel.Prop(), liveNF, nil); err != nil {
		t.Errorf("NoFairness liveness Prop failed kernel type-check: %v", err)
	}
	if kernel.TermsAlphaEq(liveWF, liveSF) || kernel.TermsAlphaEq(liveWF, liveNF) || kernel.TermsAlphaEq(liveSF, liveNF) {
		t.Errorf("WeakFair, StrongFair, and NoFairness liveness props must be distinct")
	}
	if _, err := env.Prove("_reject_live_nf_lib", liveNF, kernel.App(kernel.Const(live.LeadsToWFWeak), pTerm)); err == nil {
		t.Errorf("NoFairness liveness Prop must NOT be provable by (Live.LeadsToWFWeak pTerm)")
	}
	// Disprove liveNF directly in the kernel via constant stuttering trace tr _ := InitSysConfig pTerm entryId!
	{
		natTy := kernel.Const(opsem.NatType)
		sysCfgTy := kernel.Const(opsem.SysConfigType)
		gTy := kernel.Const(opsem.GlobalStateType)
		anyAct := kernel.Lam("_", sysCfgTy, kernel.Lam("_", sysCfgTy, kernel.Const(opsem.TrueType)))
		initCfg := kApps(kernel.Const(opsem.InitSysConfig), pTerm, kNatLit(byName["VerifyEventually"].EntryFuncID))
		stutterTr := kernel.Lam("_", natTy, initCfg)
		hValid := kernel.Lam("n", natTy,
			kApps(kernel.Const(opsem.OrInr),
				kApps(kernel.Const(opsem.SysStep), pTerm, initCfg, initCfg),
				kEq(sysCfgTy, initCfg, initCfg),
				kApps(kernel.Const("Eq.refl", kernel.Succ(kernel.Zero())), sysCfgTy, initCfg),
			),
		)
		hFair := kApps(kernel.Const(opsem.AndIntro),
			kApps(kernel.Const(opsem.ValidInfTrace), pTerm, stutterTr),
			kApps(kernel.Const(opsem.Fair), kernel.Const(opsem.FairnessNo), kApps(kernel.Const(live.ProgAction), pTerm, anyAct), stutterTr),
			hValid,
			kernel.Const(opsem.TrueIntro),
		)
		hInit := kApps(kernel.Const("Eq.refl", kernel.Succ(kernel.Zero())), sysCfgTy, initCfg)
		// From h : liveNF, extract ∃ n g, initCfg = SysConfig.terminated g, discriminate running != terminated -> False.
		discMotive := kernel.Lam("c", sysCfgTy,
			kApps(kernel.Const(opsem.SysConfigRec, kernel.Succ(kernel.Zero())),
				kernel.Lam("_", sysCfgTy, kernel.Prop()),
				kernel.Lam("_", kernel.Const(opsem.SysStateType), kernel.Const(opsem.TrueType)),
				kernel.Const(opsem.FalseType),
				kernel.Lam("_", gTy, kernel.Const(opsem.FalseType)),
				kernel.Lam("_", kernel.Const(opsem.ValType), kernel.Lam("_", gTy, kernel.Const(opsem.FalseType))),
				kernel.Var(0),
			),
		)
		termPred := kernel.Lam("n", natTy, kExists(gTy, kernel.Lam("g", gTy, kEq(sysCfgTy, initCfg, kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(0))))))
		disproof := kernel.Lam("h", liveNF,
			kApps(kernel.Const(opsem.ExistsRec, kernel.Succ(kernel.Zero())),
				natTy,
				termPred,
				kernel.Lam("_", kExists(natTy, termPred), kernel.Const(opsem.FalseType)),
				kernel.Lam("n", natTy, kernel.Lam("hex", kernel.App(termPred, kernel.Var(0)),
					kApps(kernel.Const(opsem.ExistsRec, kernel.Succ(kernel.Zero())),
						gTy,
						kernel.Lam("g", gTy, kEq(sysCfgTy, initCfg, kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(0)))),
						kernel.Lam("_", kExists(gTy, kernel.Lam("g", gTy, kEq(sysCfgTy, initCfg, kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(0))))), kernel.Const(opsem.FalseType)),
						kernel.Lam("g", gTy, kernel.Lam("heq", kEq(sysCfgTy, initCfg, kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(0))),
							kApps(kernel.Const("Eq.rec", kernel.Succ(kernel.Zero()), kernel.Zero()),
								sysCfgTy,
								initCfg,
								kernel.Lam("c", sysCfgTy, kernel.Lam("_", kEq(sysCfgTy, initCfg, kernel.Var(0)), kernel.App(discMotive, kernel.Var(1)))),
								kernel.Const(opsem.TrueIntro),
								kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(1)),
								kernel.Var(0),
							),
						)),
						kernel.Var(0),
					),
				)),
				kApps(kernel.Var(0), stutterTr, hFair, hInit),
			),
		)
		if _, err := env.Prove("_disprove_live_nf", kernel.Arrow(liveNF, kernel.Const(opsem.FalseType)), disproof); err != nil {
			t.Errorf("NoFairness liveness Prop should be disprovable via stuttering trace, got: %v", err)
		}
	}


	// Opaque dependency 1-trace AssumeContract propagated via depVSums must be recorded.
	depProg := &coreir.Program{
		PkgPath: "example.com/client",
		Funcs: map[string]*coreir.Func{
			"example.com/client.VerifyDepNI": {
				Sym:    "example.com/client.VerifyDepNI",
				Name:   "VerifyDepNI",
				Params: verifyVParams(),
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtExpr,
						Expr: func() *coreir.Expr {
							c := vCall("NonInterference", pkgCall("Sequential"), closureExpr("example.com/client.VerifyDepNI.func1"))
							return &c
						}(),
					},
				},
			},
			"example.com/client.VerifyDepNI.func1": {
				Sym:       "example.com/client.VerifyDepNI.func1",
				Name:      "func1",
				IsClosure: true,
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtExpr,
						Expr: &coreir.Expr{Kind: coreir.ExprCall, CallKind: coreir.CallDirect, CalleeSym: "example.com/opaque.SecretFn"},
					},
				},
			},
		},
	}
	depVSums := map[string]*tcb.VSum{
		"example.com/opaque": {
			PkgPath: "example.com/opaque",
			Contracts: map[string]tcb.ContractSummary{
				"example.com/opaque.SecretFn": {Symbol: "example.com/opaque.SecretFn", Kind: tcb.KindAssumeContract, Detail: "1-trace"},
			},
		},
	}
	depSpecs, err := ElaborateSpecs(depProg, depVSums)
	if err != nil {
		t.Fatalf("ElaborateSpecs with depVSums: %v", err)
	}
	if _, err := CheckCertificates(env, depSpecs, nil); err == nil {
		t.Fatal("expected Trap #8 rejection when depVSum contributes 1-trace AssumeContract to NonInterference")
	}
}

func TestMultiObligationSiblingTrap8AndTCB(t *testing.T) {
	prog := &coreir.Program{
		PkgPath: "example.com/multi",
		Funcs: map[string]*coreir.Func{
			"example.com/multi.VerifyBoth": {
				Sym:    "example.com/multi.VerifyBoth",
				Name:   "VerifyBoth",
				Params: verifyVParams(),
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtExpr,
						Expr: func() *coreir.Expr {
							c := pkgCall("AssumeContract", coreir.Expr{Kind: coreir.ExprIdent, Name: "ext.OneTrace", Sym: "ext.OneTrace"})
							return &c
						}(),
					},
					{
						Kind: coreir.StmtExpr,
						Expr: func() *coreir.Expr {
							c := vCall("Safety", pkgCall("Sequential"), closureExpr("example.com/multi.s"))
							return &c
						}(),
					},
					{
						Kind: coreir.StmtExpr,
						Expr: func() *coreir.Expr {
							c := vCall("NonInterference", pkgCall("Sequential"), closureExpr("example.com/multi.ni"))
							return &c
						}(),
					},
				},
			},
			"example.com/multi.s": {
				Sym:  "example.com/multi.s",
				Name: "s",
			},
			"example.com/multi.ni": {
				Sym:  "example.com/multi.ni",
				Name: "ni",
			},
		},
	}
	specs, err := ElaborateSpecs(prog, nil)
	if err != nil {
		t.Fatalf("ElaborateSpecs: %v", err)
	}
	if len(specs) != 2 {
		t.Fatalf("expected 2 obligations, got %d: %+v", len(specs), specs)
	}
	for _, s := range specs {
		found := false
		for _, a := range s.Assumptions {
			if a.Kind == tcb.KindAssumeContract && a.Symbol == "ext.OneTrace" {
				found = true
			}
		}
		if !found {
			t.Errorf("obligation %q (%s) missing sibling AssumeContract ext.OneTrace: %+v", s.Name, s.Class, s.Assumptions)
		}
	}
	env, err := DefaultLogicEnv()
	if err != nil {
		t.Fatalf("DefaultLogicEnv: %v", err)
	}
	_, err = CheckCertificates(env, specs, nil)
	var rpErr *RefinementParadoxError
	if !errors.As(err, &rpErr) {
		t.Fatalf("expected *RefinementParadoxError on second obligation NonInterference, got %T: %v", err, err)
	}
}

func TestDBExistsNotMisclassified(t *testing.T) {
	prog := &coreir.Program{
		PkgPath: "example.com/app",
		Funcs: map[string]*coreir.Func{
			"example.com/app.VerifyApp": {
				Sym:    "example.com/app.VerifyApp",
				Name:   "VerifyApp",
				Params: verifyVParams(),
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtExpr,
						Expr: &coreir.Expr{
							Kind: coreir.ExprCall,
							Fun: &coreir.Expr{
								Kind: coreir.ExprSelector,
								X: &coreir.Expr{
									Kind: coreir.ExprIdent,
									Name: "db",
									Type: coreir.Type{Kind: coreir.TypePtr, Elem: &coreir.Type{Kind: coreir.TypeNamed, Sym: "example.com/db.DB"}},
								},
								Sel: "Exists",
							},
						},
					},
				},
			},
		},
	}
	specs, err := ElaborateSpecs(prog, nil)
	if err != nil {
		t.Fatalf("ElaborateSpecs: %v", err)
	}
	if len(specs) != 1 || specs[0].Class != Rung123Safety {
		t.Fatalf("db.Exists must not promote VerifyApp to Rung3Liveness; got %+v", specs)
	}
}

func writeCertFile(t *testing.T, cert kernel.Certificate) string {
	t.Helper()
	b, err := kernel.EncodeCert(cert)
	if err != nil {
		t.Fatalf("EncodeCert: %v", err)
	}
	p := filepath.Join(t.TempDir(), "cert.vcert")
	if err := os.WriteFile(p, b, 0o644); err != nil {
		t.Fatalf("WriteFile cert: %v", err)
	}
	return p
}

func TestCheckCertificatesAndTrap8(t *testing.T) {
	env, err := DefaultLogicEnv()
	if err != nil {
		t.Fatalf("DefaultLogicEnv: %v", err)
	}

	progA := &coreir.Program{
		PkgPath: "example.com/a",
		PtrSize: 8,
		Funcs: map[string]*coreir.Func{
			"example.com/a.Work": {Sym: "example.com/a.Work", Name: "Work"},
		},
	}
	progB := &coreir.Program{
		PkgPath: "example.com/b",
		PtrSize: 8,
		Funcs: map[string]*coreir.Func{
			"example.com/b.Other": {Sym: "example.com/b.Other", Name: "Other"},
			"example.com/b.Extra": {Sym: "example.com/b.Extra", Name: "Extra"},
		},
	}
	pTermA, err := EmbedTargetProgram(progA)
	if err != nil {
		t.Fatalf("EmbedTargetProgram progA: %v", err)
	}
	pTermB, err := EmbedTargetProgram(progB)
	if err != nil {
		t.Fatalf("EmbedTargetProgram progB: %v", err)
	}

	safetySpec := SpecObligation{Name: "VerifySafety", Class: Rung123Safety, EntryFuncID: 1}
	safetySpec.Prop = buildObligationProp(safetySpec, 0, pTermA)
	safetySpecB := SpecObligation{Name: "VerifySafety", Class: Rung123Safety, EntryFuncID: 1}
	safetySpecB.Prop = buildObligationProp(safetySpecB, 0, pTermB)
	if kernel.TermsAlphaEq(safetySpec.Prop, safetySpecB.Prop) {
		t.Fatal("distinct target programs progA and progB must produce distinct SpecObligation.Prop terms")
	}

	niSpec := SpecObligation{Name: "VerifyNI", Class: Rung123KSafety, EntryFuncID: 1}
	niSpec.Prop = buildObligationProp(niSpec, 2, pTermA)

	liveSpec := SpecObligation{Name: "VerifyEventually", Class: Rung3Liveness, Fairness: "WeakFair", EntryFuncID: 1}
	liveSpec.Prop = buildObligationProp(liveSpec, 0, pTermA)

	refinesSpec := SpecObligation{Name: "VerifyRefines", Class: Rung3HyperRefines, EntryFuncID: 1, ModelEntryFuncID: 2}
	refinesSpec.Prop = buildObligationProp(refinesSpec, 0, pTermA)

	// Review Focus #3: CheckCertificates MUST reject bare CSL.AdequacyInfTrace,
	// Rel.ApplyRelContract, Live.LeadsToWFWeak, and Rel.RefinesSim with
	// proposition-mismatch errors.
	oldSafetyLibProp := func(pTerm kernel.Term) kernel.Term {
		sysCfgTy := kernel.Const(opsem.SysConfigType)
		gTy := kernel.Const(opsem.GlobalStateType)
		gPredTy := kernel.Arrow(gTy, kernel.Prop())
		sysPredTy := kernel.Arrow(sysCfgTy, kernel.Prop())
		infTrTy := kernel.Const(opsem.InfTraceType)
		natTy := kernel.Const(opsem.NatType)
		valTy := kernel.Const(opsem.ValType)
		return kernel.Pi("I", gPredTy, kernel.Pi("Inv", sysPredTy, kernel.Pi("tr", infTrTy,
			kArrows(
				kApps(kernel.Const(opsem.ValidInfTrace), pTerm, kernel.Var(0)),
				kernel.App(kernel.Var(1), kernel.App(kernel.Var(0), kernel.Const(opsem.NatZero))),
				kernel.Pi("c", sysCfgTy, kernel.Arrow(kernel.App(kernel.Var(2), kernel.Var(0)), kApps(kernel.Const(csl.InvHolds), kernel.Var(3), kernel.Var(0)))),
				kernel.Pi("c", sysCfgTy, kernel.Pi("c'", sysCfgTy, kArrows(
					kernel.App(kernel.Var(3), kernel.Var(1)),
					kApps(kernel.Const(opsem.SysStep), pTerm, kernel.Var(1), kernel.Var(0)),
					kernel.App(kernel.Var(3), kernel.Var(0)),
				))),
				kernel.Pi("n", natTy,
					kAnd(
						kNot(kEq(sysCfgTy, kernel.App(kernel.Var(1), kernel.Var(0)), kernel.Const(opsem.SysConfigUB))),
						kAnd(
							kernel.Pi("pv", valTy, kernel.Pi("g", gTy, kNot(kEq(sysCfgTy, kernel.App(kernel.Var(3), kernel.Var(2)), kApps(kernel.Const(opsem.SysConfigPanicked), kernel.Var(1), kernel.Var(0)))))),
							kApps(kernel.Const(csl.InvHolds), kernel.Var(3), kernel.App(kernel.Var(1), kernel.Var(0))),
						),
					),
				),
			),
		)))
	}
	oldNILibProp := func(pTerm kernel.Term) kernel.Term {
		relTy := kernel.Const(rel.RelPredType)
		return kernel.Pi("P", relTy, kernel.Pi("Q", relTy,
			kernel.Arrow(
				kApps(kernel.Const(rel.AssumeRelContract), pTerm, kernel.Var(1), kernel.Var(0)),
				kApps(kernel.Const(rel.RelHoare), pTerm, kernel.Var(1), kernel.Var(0)),
			),
		))
	}
	oldLiveLibProp := func(pTerm kernel.Term) kernel.Term {
		actTy := kernel.Const(opsem.ActionType)
		infTrTy := kernel.Const(opsem.InfTraceType)
		sysCfgTy := kernel.Const(opsem.SysConfigType)
		natTy := kernel.Const(opsem.NatType)
		statePredTy := kernel.Arrow(sysCfgTy, kernel.Prop())
		succN := kernel.App(kernel.Const(opsem.NatSucc), kernel.Var(0))
		kOr := func(a, b kernel.Term) kernel.Term { return kApps(kernel.Const(opsem.Or), a, b) }
		enabledPrem := func(A, tr, P, Q kernel.Term) kernel.Term {
			return kernel.Pi("n", natTy, kArrows(
				kernel.App(kShift(P, 1), kernel.App(kShift(tr, 1), kernel.Var(0))),
				kNot(kernel.App(kShift(Q, 1), kernel.App(kShift(tr, 1), kernel.Var(0)))),
				kApps(kernel.Const(opsem.Enabled), kApps(kernel.Const(live.ProgAction), pTerm, kShift(A, 1)), kernel.App(kShift(tr, 1), kernel.Var(0))),
			))
		}
		nonIncPrem := func(tr, P, Q, rank kernel.Term) kernel.Term {
			return kernel.Pi("n", natTy, kArrows(
				kernel.App(kShift(P, 1), kernel.App(kShift(tr, 1), kernel.Var(0))),
				kNot(kernel.App(kShift(Q, 1), kernel.App(kShift(tr, 1), kernel.Var(0)))),
				kOr(
					kernel.App(kShift(Q, 1), kernel.App(kShift(tr, 1), succN)),
					kAnd(
						kernel.App(kShift(P, 1), kernel.App(kShift(tr, 1), succN)),
						kApps(kernel.Const(opsem.NatLe),
							kernel.App(kShift(rank, 1), kernel.App(kShift(tr, 1), succN)),
							kernel.App(kShift(rank, 1), kernel.App(kShift(tr, 1), kernel.Var(0)))),
					),
				),
			))
		}
		decPrem := func(A, tr, P, Q, rank kernel.Term) kernel.Term {
			return kernel.Pi("n", natTy, kArrows(
				kernel.App(kShift(P, 1), kernel.App(kShift(tr, 1), kernel.Var(0))),
				kNot(kernel.App(kShift(Q, 1), kernel.App(kShift(tr, 1), kernel.Var(0)))),
				kApps(kernel.Const(opsem.Taken), kApps(kernel.Const(live.ProgAction), pTerm, kShift(A, 1)), kShift(tr, 1), kernel.Var(0)),
				kOr(
					kernel.App(kShift(Q, 1), kernel.App(kShift(tr, 1), succN)),
					kAnd(
						kernel.App(kShift(P, 1), kernel.App(kShift(tr, 1), succN)),
						kApps(kernel.Const(opsem.NatLt),
							kernel.App(kShift(rank, 1), kernel.App(kShift(tr, 1), succN)),
							kernel.App(kShift(rank, 1), kernel.App(kShift(tr, 1), kernel.Var(0)))),
					),
				),
			))
		}
		return kernel.Pi("A", actTy, kernel.Pi("tr", infTrTy,
			kernel.Pi("P", statePredTy, kernel.Pi("Q", statePredTy, kernel.Pi("rank", kernel.Arrow(sysCfgTy, natTy),
				kArrows(
					kApps(kernel.Const(opsem.FairInfTrace), pTerm, kernel.Const(opsem.FairnessWeak), kApps(kernel.Const(live.ProgAction), pTerm, kernel.Var(4)), kernel.Var(3)),
					enabledPrem(kernel.Var(4), kernel.Var(3), kernel.Var(2), kernel.Var(1)),
					nonIncPrem(kernel.Var(3), kernel.Var(2), kernel.Var(1), kernel.Var(0)),
					decPrem(kernel.Var(4), kernel.Var(3), kernel.Var(2), kernel.Var(1), kernel.Var(0)),
					kApps(kernel.Const(live.LeadsTo), kernel.Var(3), kernel.Var(2), kernel.Var(1)),
				),
			))),
		))
	}
	oldRefinesLibProp := func(pTerm kernel.Term) kernel.Term {
		progTy := kernel.Const(opsem.ProgramType)
		sysCfgTy := kernel.Const(opsem.SysConfigType)
		infTrTy := kernel.Const(opsem.InfTraceType)
		natTy := kernel.Const(opsem.NatType)
		simRelTy := kArrows(sysCfgTy, sysCfgTy, kernel.Prop())
		return kernel.Pi("pS", progTy, kernel.Pi("R", simRelTy,
			kernel.Pi("c0i", sysCfgTy, kernel.Pi("c0s", sysCfgTy,
				kArrows(
					kApps(kernel.Const(rel.Simulates), pTerm, kernel.Var(3), kernel.Var(2)),
					kApps(kernel.Var(2), kernel.Var(1), kernel.Var(0)),
					kernel.Pi("tri", infTrTy,
						kArrows(
							kApps(kernel.Const(opsem.ValidInfTrace), pTerm, kernel.Var(0)),
							kEq(sysCfgTy, kernel.App(kernel.Var(0), kernel.Const(opsem.NatZero)), kernel.Var(2)),
							kExists(infTrTy, kernel.Lam("trs", infTrTy,
								kAnd(
									kApps(kernel.Const(opsem.ValidInfTrace), kernel.Var(5), kernel.Var(0)),
									kAnd(
										kEq(sysCfgTy, kernel.App(kernel.Var(0), kernel.Const(opsem.NatZero)), kernel.Var(2)),
										kernel.Pi("n", natTy, kApps(kernel.Var(5), kernel.App(kernel.Var(2), kernel.Var(0)), kernel.App(kernel.Var(1), kernel.Var(0)))),
									),
								),
							)),
						),
					),
				),
			)),
		))
	}
	rejectLibCases := []struct {
		name    string
		spec    SpecObligation
		libProp kernel.Term
		proof   kernel.Term
	}{
		{"AdequacyInfTrace", safetySpec, oldSafetyLibProp(pTermA), kernel.App(kernel.Const(csl.AdequacyInfTrace), pTermA)},
		{"ApplyRelContract", niSpec, oldNILibProp(pTermA), kernel.App(kernel.Const(rel.ApplyRelContract), pTermA)},
		{"LeadsToWFWeak", liveSpec, oldLiveLibProp(pTermA), kernel.App(kernel.Const(live.LeadsToWFWeak), pTermA)},
		{"RefinesSim", refinesSpec, oldRefinesLibProp(pTermA), kernel.App(kernel.Const(rel.RefinesSim), pTermA)},
	}
	for _, tc := range rejectLibCases {
		libCert := kernel.Certificate{
			Version:    kernel.CertVersion,
			KernelHash: kernel.KernelHash(),
			Theorems: []kernel.TheoremCert{
				{
					Name:  tc.spec.Name,
					Prop:  tc.libProp,
					Proof: tc.proof,
				},
			},
		}
		libPath := writeCertFile(t, libCert)
		if _, err := CheckCertificates(env, []SpecObligation{tc.spec}, []string{libPath}); err == nil {
			t.Fatalf("Review Focus #3: CheckCertificates must reject bare %s for %q", tc.name, tc.spec.Name)
		} else if !strings.Contains(err.Error(), "proposition mismatch") {
			t.Fatalf("Review Focus #3: expected proposition mismatch for bare %s, got: %v", tc.name, err)
		}
	}

	// Certificate matching safetySpec.Prop discharged by an explicitly declared assumption
	// verifies CheckCertificates' plumbing (cross-program, completeness, axiom checks).
	safetySpecWithAssume := safetySpec
	safetySpecWithAssume.Assumptions = []tcb.Entry{{Kind: tcb.KindAssume, Symbol: "test.SafetyAx", Detail: "test"}}
	safetyCert := kernel.Certificate{
		Version:    kernel.CertVersion,
		KernelHash: kernel.KernelHash(),
		Decls: []kernel.Decl{
			{Kind: kernel.DeclAxiom, Name: "test.SafetyAx", Type: safetySpec.Prop},
		},
		Theorems: []kernel.TheoremCert{
			{
				Name:  "VerifySafety",
				Prop:  safetySpec.Prop,
				Proof: kernel.Const("test.SafetyAx"),
			},
		},
	}
	safetyPath := writeCertFile(t, safetyCert)

	thms, err := CheckCertificates(env, []SpecObligation{safetySpecWithAssume}, []string{safetyPath})
	if err != nil {
		t.Fatalf("CheckCertificates valid safety cert failed: %v", err)
	}
	if len(thms) != 1 || thms[0].Name() != "VerifySafety" {
		t.Fatalf("unexpected theorems: %+v", thms)
	}

	// Cross-program negative: certificate for progA MUST be rejected for progB.
	safetySpecBWithAssume := safetySpecB
	safetySpecBWithAssume.Assumptions = safetySpecWithAssume.Assumptions
	if _, err := CheckCertificates(env, []SpecObligation{safetySpecBWithAssume}, []string{safetyPath}); err == nil {
		t.Fatal("expected proposition mismatch when submitting progA cert for progB, got nil")
	} else if !strings.Contains(err.Error(), "proposition mismatch") {
		t.Fatalf("unexpected error for cross-program cert: %v", err)
	}

	// Negative: obligation with nil Prop must fail explicitly (no silent skip).
	if _, err := CheckCertificates(env, []SpecObligation{{Name: "VerifySafety", Class: Rung123Safety, Assumptions: safetySpecWithAssume.Assumptions}}, []string{safetyPath}); err == nil {
		t.Fatal("expected error for nil spec.Prop, got nil")
	} else if !strings.Contains(err.Error(), "nil proposition") {
		t.Fatalf("unexpected error for nil spec.Prop: %v", err)
	}

	// Negative: empty certPaths with non-empty specs must fail (completeness).
	if _, err := CheckCertificates(env, []SpecObligation{safetySpec}, nil); err == nil {
		t.Fatal("expected error for missing theorem / empty certPaths, got nil")
	} else if !strings.Contains(err.Error(), "missing verified theorem") {
		t.Fatalf("unexpected error for empty certPaths: %v", err)
	}

	// Negative: wrong proposition (∀ P, P -> P) submitted for VerifySafety must fail.
	wrongPropCert := kernel.Certificate{
		Version:    kernel.CertVersion,
		KernelHash: kernel.KernelHash(),
		Theorems: []kernel.TheoremCert{
			{
				Name:  "VerifySafety",
				Prop:  kernel.Pi("P", kernel.Prop(), kernel.Arrow(kernel.Var(0), kernel.Var(0))),
				Proof: kernel.Lam("P", kernel.Prop(), kernel.Lam("h", kernel.Var(0), kernel.Var(0))),
			},
		},
	}
	wrongPropPath := writeCertFile(t, wrongPropCert)
	if _, err := CheckCertificates(env, []SpecObligation{safetySpec}, []string{wrongPropPath}); err == nil {
		t.Fatal("expected error for wrong proposition, got nil")
	} else if !strings.Contains(err.Error(), "proposition mismatch") {
		t.Fatalf("unexpected error for wrong proposition: %v", err)
	}

	// Negative: certificate smuggling a DeclAxiom{Name: "unsound"} must fail.
	unsoundCert := kernel.Certificate{
		Version:    kernel.CertVersion,
		KernelHash: kernel.KernelHash(),
		Decls: []kernel.Decl{
			{
				Kind: kernel.DeclAxiom,
				Name: "unsound",
				Type: safetySpec.Prop,
			},
		},
		Theorems: []kernel.TheoremCert{
			{
				Name:  "VerifySafety",
				Prop:  safetySpec.Prop,
				Proof: kernel.Const("unsound"),
			},
		},
	}
	unsoundPath := writeCertFile(t, unsoundCert)
	if _, err := CheckCertificates(env, []SpecObligation{safetySpec}, []string{unsoundPath}); err == nil {
		t.Fatal("expected error for smuggled DeclAxiom 'unsound', got nil")
	} else if !strings.Contains(err.Error(), "unaccounted user axiom") || !strings.Contains(err.Error(), "unsound") {
		t.Fatalf("unexpected error for smuggled DeclAxiom: %v", err)
	}

	// Draft JSON from proof.Builder (lacking kernel proof terms) must be rejected.
	draftPath := filepath.Join(t.TempDir(), "draft.vcert")
	draftJSON := `{"version":1,"pkg_path":"example.com/demo","invariants":[],"theorems":[{"name":"VerifySafety","steps":[]}]}`
	if err := os.WriteFile(draftPath, []byte(draftJSON), 0o644); err != nil {
		t.Fatalf("WriteFile draft: %v", err)
	}
	if _, err := CheckCertificates(env, []SpecObligation{safetySpec}, []string{draftPath}); err == nil {
		t.Fatal("expected rejection for unverified proof.Builder draft JSON, got nil")
	} else if !strings.Contains(err.Error(), "draft JSON") {
		t.Fatalf("expected draft JSON error message, got: %v", err)
	}

	// Valid NI certificate with AssumeRelContract succeeds when axiom is declared.
	niCert := kernel.Certificate{
		Version:    kernel.CertVersion,
		KernelHash: kernel.KernelHash(),
		Decls: []kernel.Decl{
			{Kind: kernel.DeclAxiom, Name: "ext.Op", Type: niSpec.Prop},
		},
		Theorems: []kernel.TheoremCert{
			{
				Name:  "VerifyNI",
				Prop:  niSpec.Prop,
				Proof: kernel.Const("ext.Op"),
			},
		},
	}
	niPath := writeCertFile(t, niCert)
	niWithRel := niSpec
	niWithRel.Assumptions = []tcb.Entry{{Kind: tcb.KindAssumeRelContract, Symbol: "ext.Op", Detail: "2-trace"}}
	if _, err := CheckCertificates(env, []SpecObligation{niWithRel}, []string{niPath}); err != nil {
		t.Fatalf("AssumeRelContract should be allowed in Rung123KSafety, got: %v", err)
	}

	// Trap #8: 1-trace AssumeContract in Rung123KSafety / Rung3HyperRefines must be rejected.
	_, err = CheckCertificates(env, []SpecObligation{
		{
			Name:        "VerifyNI",
			Class:       Rung123KSafety,
			Prop:        niSpec.Prop,
			Assumptions: []tcb.Entry{{Kind: tcb.KindAssumeContract, Symbol: "ext.Op", Detail: "1-trace"}},
		},
	}, []string{niPath})
	var rpErr *RefinementParadoxError
	if !errors.As(err, &rpErr) {
		t.Fatalf("expected *RefinementParadoxError for AssumeContract in Rung123KSafety, got %T: %v", err, err)
	}
	_, err = CheckCertificates(env, []SpecObligation{
		{
			Name:        "VerifyRefines",
			Class:       Rung3HyperRefines,
			Assumptions: []tcb.Entry{{Kind: tcb.KindAssumeContract, Symbol: "ext.Op", Detail: "1-trace"}},
		},
	}, []string{niPath})
	if !errors.As(err, &rpErr) {
		t.Fatalf("expected *RefinementParadoxError for AssumeContract in Rung3HyperRefines, got %T: %v", err, err)
	}

	// Trap #8: DeclDef alias (Val), DeclDef.Type, DeclAxiom.Type, and DeclInductive hiding Rel.Assume1Contract.
	oneCPredTy := kernel.Arrow(kernel.Const(opsem.ProgramType),
		kernel.Arrow(kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
			kernel.Arrow(kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()), kernel.Prop())))
	mkRelIdCert := func(decls []kernel.Decl, head kernel.Term) kernel.Certificate {
		body := kernel.App(kernel.App(kernel.App(head, kernel.Var(2)), kernel.Var(1)), kernel.Var(0))
		return kernel.Certificate{
			Version:    kernel.CertVersion,
			KernelHash: kernel.KernelHash(),
			Decls:      decls,
			Theorems: []kernel.TheoremCert{
				{
					Name: "VerifyNI",
					Prop: kernel.Pi("p", kernel.Const(opsem.ProgramType),
						kernel.Pi("P", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
							kernel.Pi("Q", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
								kernel.Arrow(body, body),
							),
						),
					),
					Proof: kernel.Lam("p", kernel.Const(opsem.ProgramType),
						kernel.Lam("P", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
							kernel.Lam("Q", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
								kernel.Lam("h", body, kernel.Var(0)),
							),
						),
					),
				},
			},
		}
	}

	t.Run("trap8 direct Assume1Contract", func(t *testing.T) {
		p := writeCertFile(t, mkRelIdCert(nil, kernel.Const(rel.Assume1Contract)))
		_, err := CheckCertificates(env, []SpecObligation{niSpec}, []string{p})
		if !errors.As(err, &rpErr) {
			t.Fatalf("expected *RefinementParadoxError, got %T: %v", err, err)
		}
	})

	t.Run("trap8 DeclDef Val alias", func(t *testing.T) {
		p := writeCertFile(t, mkRelIdCert([]kernel.Decl{
			{Kind: kernel.DeclDef, Name: "Hidden1C", Type: oneCPredTy, Val: kernel.Const(rel.Assume1Contract)},
		}, kernel.Const("Hidden1C")))
		_, err := CheckCertificates(env, []SpecObligation{niSpec}, []string{p})
		if !errors.As(err, &rpErr) {
			t.Fatalf("expected *RefinementParadoxError, got %T: %v", err, err)
		}
	})

	t.Run("trap8 DeclAxiom Type reference", func(t *testing.T) {
		axProp := kernel.Pi("p", kernel.Const(opsem.ProgramType),
			kernel.Pi("P", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
				kernel.Pi("Q", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
					kernel.Arrow(
						kernel.App(kernel.App(kernel.App(kernel.Const(rel.Assume1Contract), kernel.Var(2)), kernel.Var(1)), kernel.Var(0)),
						kernel.App(kernel.App(kernel.App(kernel.Const(rel.Assume1Contract), kernel.Var(2)), kernel.Var(1)), kernel.Var(0)),
					),
				),
			),
		)
		cert := kernel.Certificate{
			Version:    kernel.CertVersion,
			KernelHash: kernel.KernelHash(),
			Decls:      []kernel.Decl{{Kind: kernel.DeclAxiom, Name: "Ax1C", Type: axProp}},
			Theorems:   []kernel.TheoremCert{{Name: "VerifyNI", Prop: axProp, Proof: kernel.Const("Ax1C")}},
		}
		p := writeCertFile(t, cert)
		_, err := CheckCertificates(env, []SpecObligation{niSpec}, []string{p})
		if !errors.As(err, &rpErr) {
			t.Fatalf("expected *RefinementParadoxError for DeclAxiom.Type, got %T: %v", err, err)
		}
	})

	t.Run("trap8 DeclDef Type reference", func(t *testing.T) {
		tyRef := kernel.Pi("p", kernel.Const(opsem.ProgramType),
			kernel.Pi("P", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
				kernel.Pi("Q", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
					kernel.Arrow(
						kernel.App(kernel.App(kernel.App(kernel.Const(rel.Assume1Contract), kernel.Var(2)), kernel.Var(1)), kernel.Var(0)),
						kernel.Prop(),
					),
				),
			),
		)
		cert := kernel.Certificate{
			Version:    kernel.CertVersion,
			KernelHash: kernel.KernelHash(),
			Decls: []kernel.Decl{
				{
					Kind: kernel.DeclDef,
					Name: "DefWithType1C",
					Type: tyRef,
					Val: kernel.Lam("p", kernel.Const(opsem.ProgramType),
						kernel.Lam("P", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
							kernel.Lam("Q", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
								kernel.Lam("h", kernel.App(kernel.App(kernel.App(kernel.Const(rel.Assume1Contract), kernel.Var(2)), kernel.Var(1)), kernel.Var(0)),
									kernel.Const(opsem.TrueType),
								),
							),
						),
					),
				},
			},
			Theorems: []kernel.TheoremCert{
				{
					Name:  "VerifyNI",
					Prop:  kernel.Pi("h", kernel.Const("DefWithType1C"), kernel.Const("DefWithType1C")),
					Proof: kernel.Const("DefWithType1C"),
				},
			},
		}
		p := writeCertFile(t, cert)
		_, err := CheckCertificates(env, []SpecObligation{niSpec}, []string{p})
		if !errors.As(err, &rpErr) {
			t.Fatalf("expected *RefinementParadoxError for DeclDef.Type, got %T: %v", err, err)
		}
	})

	t.Run("trap8 DeclInductive ctor reference", func(t *testing.T) {
		cert := kernel.Certificate{
			Version:    kernel.CertVersion,
			KernelHash: kernel.KernelHash(),
			Decls: []kernel.Decl{
				{
					Kind: kernel.DeclInductive,
					Name: "Wrap1C",
					Inductive: &kernel.InductiveDecl{
						Name:      "Wrap1C",
						NumParams: 0,
						Type:      kernel.Prop(),
						Ctors: []kernel.CtorDecl{
							{
								Name: "Wrap1C.mk",
								Type: kernel.Arrow(
									kernel.Pi("p", kernel.Const(opsem.ProgramType),
										kernel.Pi("P", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
											kernel.Pi("Q", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
												kernel.App(kernel.App(kernel.App(kernel.Const(rel.Assume1Contract), kernel.Var(2)), kernel.Var(1)), kernel.Var(0)),
											),
										),
									),
									kernel.Const("Wrap1C"),
								),
							},
						},
					},
				},
			},
			Theorems: []kernel.TheoremCert{
				{
					Name:  "VerifyNI",
					Prop:  kernel.Arrow(kernel.Const("Wrap1C"), kernel.Const("Wrap1C")),
					Proof: kernel.Lam("w", kernel.Const("Wrap1C"), kernel.Var(0)),
				},
			},
		}
		p := writeCertFile(t, cert)
		_, err := CheckCertificates(env, []SpecObligation{niSpec}, []string{p})
		if !errors.As(err, &rpErr) {
			t.Fatalf("expected *RefinementParadoxError for DeclInductive, got %T: %v", err, err)
		}
	})
}

func TestAnchorMismatchStructuredJSON(t *testing.T) {
	prog := &coreir.Program{
		PkgPath: "example.com/demo",
		Funcs: map[string]*coreir.Func{
			"example.com/demo.F": {
				Sym:  "example.com/demo.F",
				Name: "F",
				Anchors: map[string]coreir.AnchorTarget{
					"loop[0]": {Path: "loop[0]", NodeKind: "for"},
				},
			},
		},
	}
	specs := []SpecObligation{
		{
			Name:  "VerifyF",
			Class: Rung123Safety,
			Anchors: []coreir.AnchorKey{
				{PkgPath: "example.com/demo", FuncSym: "example.com/demo.F", Kind: "loop", Index: 3},
			},
		},
	}
	err := ValidateAnchors(prog, specs)
	if err == nil {
		t.Fatal("expected anchor mismatch error, got nil")
	}
	var amErr *coreir.AnchorMismatchError
	if !errors.As(err, &amErr) {
		t.Fatalf("expected *coreir.AnchorMismatchError, got %T: %v", err, err)
	}
	diag := DiagnosticFromError(err)
	raw, mErr := json.Marshal(diag)
	if mErr != nil {
		t.Fatalf("json.Marshal diagnostic: %v", mErr)
	}
	if !strings.Contains(string(raw), `"anchor_mismatch"`) || !strings.Contains(string(raw), `"missingIndex":3`) {
		t.Fatalf("unexpected diagnostic JSON: %s", raw)
	}
}

func TestNonSpecVerifyFuncPreserved(t *testing.T) {
	sigFunc := &coreir.Func{
		Sym:  "example.com/auth.VerifySignature",
		Name: "VerifySignature",
		Params: []coreir.Var{
			{Name: "sig", Type: coreir.Type{Kind: coreir.TypeString}},
		},
		Results: []coreir.Var{
			{Type: coreir.Type{Kind: coreir.TypeBool}},
		},
		Body: []coreir.Stmt{
			{Kind: coreir.StmtReturn, Results: []coreir.Expr{{Kind: coreir.ExprLit, Lit: &coreir.LitVal{Kind: coreir.LitBool, Bool: true}}}},
		},
	}
	specFunc := &coreir.Func{
		Sym:    "example.com/auth.VerifyPkg",
		Name:   "VerifyPkg",
		Params: verifyVParams(),
		Body: []coreir.Stmt{
			{
				Kind: coreir.StmtExpr,
				Expr: func() *coreir.Expr {
					c := vCall("Safety", pkgCall("Sequential"), closureExpr("example.com/auth.VerifyPkg.func1"))
					return &c
				}(),
			},
		},
	}
	specClosure := &coreir.Func{
		Sym:       "example.com/auth.VerifyPkg.func1",
		Name:      "func1",
		IsClosure: true,
	}

	prog := &coreir.Program{
		PkgPath: "example.com/auth",
		PtrSize: 8,
		Funcs: map[string]*coreir.Func{
			sigFunc.Sym:     sigFunc,
			specFunc.Sym:    specFunc,
			specClosure.Sym: specClosure,
		},
	}

	specs, err := ElaborateSpecs(prog, nil)
	if err != nil {
		t.Fatalf("ElaborateSpecs: %v", err)
	}
	if len(specs) != 1 || specs[0].Name != "VerifyPkg" {
		t.Fatalf("expected only [VerifyPkg], got %+v", specs)
	}

	gotTerm, err := EmbedTargetProgram(prog)
	if err != nil {
		t.Fatalf("EmbedTargetProgram(prog): %v", err)
	}
	env, err := opsemEmbedEnv()
	if err != nil {
		t.Fatalf("opsemEmbedEnv: %v", err)
	}
	wantTerm, err := opsem.EmbedProgram(env, &coreir.Program{
		PkgPath: prog.PkgPath,
		PtrSize: prog.PtrSize,
		Funcs:   map[string]*coreir.Func{sigFunc.Sym: sigFunc},
	})
	if err != nil {
		t.Fatalf("EmbedProgram(expected): %v", err)
	}
	if gotTerm.String() != wantTerm.String() {
		t.Fatalf("EmbedTargetProgram did not preserve VerifySignature while stripping VerifyPkg:\n got: %s\nwant: %s", gotTerm, wantTerm)
	}
	emptyTerm, err := opsem.EmbedProgram(env, &coreir.Program{
		PkgPath: prog.PkgPath,
		PtrSize: prog.PtrSize,
	})
	if err != nil {
		t.Fatalf("EmbedProgram(empty): %v", err)
	}
	if gotTerm.String() == emptyTerm.String() {
		t.Fatal("EmbedTargetProgram erroneously stripped VerifySignature (matches empty program)")
	}
}

func runCall(method string, args ...coreir.Expr) coreir.Expr {
	return coreir.Expr{
		Kind:      coreir.ExprCall,
		CallKind:  coreir.CallDirect,
		CalleeSym: "github.com/mtaufen/go-verify.(*Run)." + method,
		Fun: &coreir.Expr{
			Kind: coreir.ExprSelector,
			X: &coreir.Expr{
				Kind: coreir.ExprIdent,
				Name: "r",
				Type: coreir.Type{Kind: coreir.TypePtr, Elem: &coreir.Type{Kind: coreir.TypeNamed, Sym: "github.com/mtaufen/go-verify.Run"}},
			},
			Sel: method,
		},
		Args: args,
	}
}

func verifyRunParams() []coreir.Var {
	return []coreir.Var{
		{Name: "r", Type: coreir.Type{Kind: coreir.TypePtr, Elem: &coreir.Type{Kind: coreir.TypeNamed, Sym: "github.com/mtaufen/go-verify.Run"}}},
	}
}

func TestWorkloadEmbeddingAssertObserveDeclassify(t *testing.T) {
	assertCall := runCall("Assert", coreir.Expr{Kind: coreir.ExprLit, Lit: &coreir.LitVal{Kind: coreir.LitBool, Bool: true}, Type: coreir.Type{Kind: coreir.TypeBool}})
	declassCall := pkgCall("Declassify[int]", coreir.Expr{Kind: coreir.ExprIdent, Name: "pub", Type: coreir.Type{Kind: coreir.TypeInt64}})
	observeCall := runCall("Observe",
		coreir.Expr{Kind: coreir.ExprIdent, Name: "x", Type: coreir.Type{Kind: coreir.TypeInt64}},
		declassCall,
	)
	reqCall := runCall("Requires", pkgCall("RaceFree"))

	prog := &coreir.Program{
		PkgPath: "example.com/wl",
		PtrSize: 8,
		Funcs: map[string]*coreir.Func{
			"example.com/wl.Helper": {
				Sym:  "example.com/wl.Helper",
				Name: "Helper",
				Body: []coreir.Stmt{{Kind: coreir.StmtReturn}},
			},
			"example.com/wl.VerifySafety": {
				Sym:    "example.com/wl.VerifySafety",
				Name:   "VerifySafety",
				Params: verifyVParams(),
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtExpr,
						Expr: func() *coreir.Expr {
							c := vCall("Safety", pkgCall("Concurrent", coreir.Expr{Kind: coreir.ExprIdent, Name: "NoFairness", Sym: "github.com/mtaufen/go-verify.NoFairness"}), closureExpr("example.com/wl.VerifySafety.func1"))
							return &c
						}(),
					},
				},
			},
			"example.com/wl.VerifySafety.func1": {
				Sym:       "example.com/wl.VerifySafety.func1",
				Name:      "func1",
				IsClosure: true,
				Params:    verifyRunParams(),
				Locals: []coreir.Var{
					{Name: "x", Type: coreir.Type{Kind: coreir.TypeInt64}},
					{Name: "pub", Type: coreir.Type{Kind: coreir.TypeInt64}},
				},
				Body: []coreir.Stmt{
					{Kind: coreir.StmtExpr, Expr: &reqCall},
					{Kind: coreir.StmtGo, Call: &coreir.Expr{Kind: coreir.ExprCall, CallKind: coreir.CallDirect, CalleeSym: "example.com/wl.VerifySafety.func1.func1"}},
					{Kind: coreir.StmtExpr, Expr: &observeCall},
					{Kind: coreir.StmtExpr, Expr: &assertCall},
				},
			},
			"example.com/wl.VerifySafety.func1.func1": {
				Sym:       "example.com/wl.VerifySafety.func1.func1",
				Name:      "func1",
				IsClosure: true,
				Body: []coreir.Stmt{
					{Kind: coreir.StmtExpr, Expr: &coreir.Expr{Kind: coreir.ExprCall, CallKind: coreir.CallDirect, CalleeSym: "example.com/wl.Helper"}},
				},
			},
			"example.com/wl.VerifyRefines": {
				Sym:    "example.com/wl.VerifyRefines",
				Name:   "VerifyRefines",
				Params: verifyVParams(),
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtExpr,
						Expr: func() *coreir.Expr {
							c := vCall("Refines", pkgCall("Sequential"), closureExpr("example.com/wl.VerifyRefines.func1"), closureExpr("example.com/wl.VerifyRefines.func2"))
							return &c
						}(),
					},
				},
			},
			"example.com/wl.VerifyRefines.func1": {
				Sym:       "example.com/wl.VerifyRefines.func1",
				Name:      "func1",
				IsClosure: true,
				Params:    verifyRunParams(),
				Body:      []coreir.Stmt{{Kind: coreir.StmtExpr, Expr: &observeCall}},
			},
			"example.com/wl.VerifyRefines.func2": {
				Sym:       "example.com/wl.VerifyRefines.func2",
				Name:      "func2",
				IsClosure: true,
				Params:    verifyRunParams(),
				Body:      []coreir.Stmt{{Kind: coreir.StmtExpr, Expr: &assertCall}},
			},
		},
	}

	emb, specs, err := ElaborateProgram(prog, nil)
	if err != nil {
		t.Fatalf("ElaborateProgram: %v", err)
	}
	byName := make(map[string]SpecObligation, len(specs))
	for _, s := range specs {
		byName[s.Name] = s
	}

	safety := byName["VerifySafety"]
	if safety.EntryFuncID <= 0 {
		t.Fatalf("VerifySafety EntryFuncID = %d, want > 0", safety.EntryFuncID)
	}
	if !slices.Contains(safety.Declassifications, "pub") {
		t.Errorf("VerifySafety.Declassifications = %v, want to preserve pub", safety.Declassifications)
	}
	termStr := emb.Term.String()
	if !strings.Contains(termStr, opsem.StmtAssert) {
		t.Errorf("embedded program missing %s:\n%s", opsem.StmtAssert, termStr)
	}
	if !strings.Contains(termStr, opsem.StmtObserve) {
		t.Errorf("embedded program missing %s:\n%s", opsem.StmtObserve, termStr)
	}
	if strings.Contains(termStr, "__elab_marker_") {
		t.Errorf("embedded program leaked temporary marker functions:\n%s", termStr)
	}
	// Verify nested go func() closure body was preserved (calls Helper -> ProgramFuncs has >= 6 funcs: Helper, nested closure, VerifySafety entry, VerifyRefines impl, VerifyRefines model).
	env, err := DefaultLogicEnv()
	if err != nil {
		t.Fatalf("DefaultLogicEnv: %v", err)
	}
	if err := env.AddDef("_check_wl_prog", kernel.Const(opsem.ProgramType), emb.Term, nil); err != nil {
		t.Fatalf("embedded workload program failed kernel type-check: %v", err)
	}
	if err := env.AddDef("_check_wl_safety_prop", kernel.Prop(), safety.Prop, nil); err != nil {
		t.Fatalf("VerifySafety prop failed kernel type-check: %v", err)
	}
	refines := byName["VerifyRefines"]
	if refines.EntryFuncID <= 0 || refines.ModelEntryFuncID <= 0 || refines.EntryFuncID == refines.ModelEntryFuncID {
		t.Fatalf("VerifyRefines entry IDs invalid: impl=%d model=%d", refines.EntryFuncID, refines.ModelEntryFuncID)
	}
	if err := env.AddDef("_check_wl_refines_prop", kernel.Prop(), refines.Prop, nil); err != nil {
		t.Fatalf("VerifyRefines prop failed kernel type-check: %v", err)
	}
}

func TestTask13ReviewRound1Fixes(t *testing.T) {
	env, err := DefaultLogicEnv()
	if err != nil {
		t.Fatalf("DefaultLogicEnv: %v", err)
	}

	// 1. Unresolved impl workload and unresolved Refines model workload MUST error (never silent StmtSkip).
	t.Run("unresolved impl workload errors", func(t *testing.T) {
		prog := &coreir.Program{
			PkgPath: "example.com/unres",
			PtrSize: 8,
			Funcs: map[string]*coreir.Func{
				"example.com/unres.VerifyMissing": {
					Sym:    "example.com/unres.VerifyMissing",
					Name:   "VerifyMissing",
					Params: verifyVParams(),
					Body: []coreir.Stmt{
						{
							Kind: coreir.StmtExpr,
							Expr: func() *coreir.Expr {
								c := vCall("Safety", pkgCall("Sequential"), closureExpr("example.com/unres.doesNotExist"))
								return &c
							}(),
						},
					},
				},
			},
		}
		if _, _, err := ElaborateProgram(prog, nil); err == nil || !strings.Contains(err.Error(), "unresolved workload") {
			t.Fatalf("expected unresolved workload error, got: %v", err)
		}
	})

	t.Run("unresolved model workload errors", func(t *testing.T) {
		prog := &coreir.Program{
			PkgPath: "example.com/unresm",
			PtrSize: 8,
			Funcs: map[string]*coreir.Func{
				"example.com/unresm.impl": {Sym: "example.com/unresm.impl", Name: "impl"},
				"example.com/unresm.VerifyRefMissing": {
					Sym:    "example.com/unresm.VerifyRefMissing",
					Name:   "VerifyRefMissing",
					Params: verifyVParams(),
					Body: []coreir.Stmt{
						{
							Kind: coreir.StmtExpr,
							Expr: func() *coreir.Expr {
								c := vCall("Refines", pkgCall("Sequential"), closureExpr("example.com/unresm.impl"), closureExpr("example.com/unresm.missingModel"))
								return &c
							}(),
						},
					},
				},
			},
		}
		if _, _, err := ElaborateProgram(prog, nil); err == nil || !strings.Contains(err.Error(), "unresolved workload") {
			t.Fatalf("expected unresolved model workload error, got: %v", err)
		}
	})

	// 2. Non-vacuous Rung3HyperRefines / Rung123KSafety:
	//    When tri emits obs=[Val.bool true] and diverges (never terminates),
	//    a constant stuttering model trace trs _ := InitSysConfig pTerm modelId (obs=[])
	//    MUST NOT satisfy kOneSideAgree tri trs (disprovable in the kernel!).
	//    Also, a panicking or UB tri MUST NOT satisfy kOneSideAgree tri trs!
	t.Run("stuttering model trace cannot match diverging impl observation", func(t *testing.T) {
		natTy := kernel.Const(opsem.NatType)
		valTy := kernel.Const(opsem.ValType)
		valListTy := kernel.App(kernel.Const(opsem.ListType), valTy)
		gTy := kernel.Const(opsem.GlobalStateType)
		sysCfgTy := kernel.Const(opsem.SysConfigType)
		lOne := kernel.Succ(kernel.Zero())

		nilVal := kernel.App(kernel.Const(opsem.ListNil), valTy)
		oneObs := kApps(kernel.Const(opsem.ListCons), valTy, kernel.App(kernel.Const(opsem.ValBool), kernel.Const(opsem.BoolTrue)), nilVal)
		mkG := func(obs kernel.Term) kernel.Term {
			return kApps(kernel.Const(opsem.GlobalStateMk),
				kernel.App(kernel.Const(opsem.ListNil), kApps(kernel.Const(opsem.ProdType), natTy, valTy)),
				kernel.App(kernel.Const(opsem.ListNil), kApps(kernel.Const(opsem.ProdType), natTy, kernel.Const(opsem.MutexStateType))),
				kernel.App(kernel.Const(opsem.ListNil), kApps(kernel.Const(opsem.ProdType), natTy, kernel.Const(opsem.ChanStateType))),
				kernel.App(kernel.Const(opsem.ListNil), kApps(kernel.Const(opsem.ProdType), natTy, kernel.Const(opsem.VClockType))),
				kernel.App(kernel.Const(opsem.ListNil), kernel.Const(opsem.AccessType)),
				kernel.Const(opsem.NatZero),
				obs,
			)
		}
		mkRun := func(obs kernel.Term) kernel.Term {
			return kernel.App(kernel.Const(opsem.SysConfigRunning),
				kApps(kernel.Const(opsem.SysStateMk),
					kernel.App(kernel.Const(opsem.ListNil), kernel.Const(opsem.ThreadStateType)),
					mkG(obs),
				),
			)
		}
		tri := kernel.Lam("_", natTy, mkRun(oneObs))
		trs := kernel.Lam("_", natTy, mkRun(nilVal))
		agree := kOneSideAgree(tri, trs)

		// Extract obsMatch at n=0: ∃ m, [true] = []. Discriminate List.cons vs List.nil -> False!
		listDiscMotive := kernel.Lam("xs", valListTy,
			kApps(kernel.Const(opsem.ListRec, lOne),
				valTy,
				kernel.Lam("_", valListTy, kernel.Prop()),
				kernel.Const(opsem.FalseType),
				kernel.Lam("_", valTy, kernel.Lam("_", valListTy, kernel.Lam("_", kernel.Prop(), kernel.Const(opsem.TrueType)))),
				kernel.Var(0),
			),
		)
		andRight := func(a, b, p kernel.Term) kernel.Term {
			return kApps(kernel.Const(opsem.AndRec, kernel.Zero()), a, b, kernel.Lam("_", kAnd(a, b), b), kernel.Lam("_", a, kernel.Lam("hb", b, kernel.Var(0))), p)
		}
		andLeft := func(a, b, p kernel.Term) kernel.Term {
			return kApps(kernel.Const(opsem.AndRec, kernel.Zero()), a, b, kernel.Lam("_", kAnd(a, b), a), kernel.Lam("ha", a, kernel.Lam("_", b, kernel.Var(1))), p)
		}

		noUBTy := kNot(kEq(sysCfgTy, mkRun(oneObs), kernel.Const(opsem.SysConfigUB)))
		noPanTy := kernel.Pi("pv", valTy, kernel.Pi("g", gTy, kNot(kEq(sysCfgTy, mkRun(oneObs), kApps(kernel.Const(opsem.SysConfigPanicked), kernel.Var(1), kernel.Var(0))))))
		obsMTy := kExists(natTy, kernel.Lam("m", natTy, kEq(valListTy, kSysConfigObs(mkRun(oneObs)), kSysConfigObs(mkRun(nilVal)))))
		termMTy := kernel.Pi("gA", gTy, kernel.Arrow(
			kEq(sysCfgTy, mkRun(oneObs), kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(0))),
			kExists(natTy, kernel.Lam("m", natTy, kExists(gTy, kernel.Lam("gB", gTy,
				kAnd(
					kEq(sysCfgTy, mkRun(nilVal), kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(0))),
					kEq(valListTy, kernel.App(kernel.Const(opsem.GlobalObs), kernel.Var(2)), kernel.App(kernel.Const(opsem.GlobalObs), kernel.Var(0))),
				),
			)))),
		))

		hAt0 := kernel.Lam("h", agree, kernel.App(kernel.Var(0), kernel.Const(opsem.NatZero)))
		step1 := kernel.Lam("h", agree, andRight(noUBTy, kAnd(noPanTy, kAnd(obsMTy, termMTy)), kernel.App(hAt0, kernel.Var(0))))
		step2 := kernel.Lam("h", agree, andRight(noPanTy, kAnd(obsMTy, termMTy), kernel.App(step1, kernel.Var(0))))
		obsH := kernel.Lam("h", agree, andLeft(obsMTy, termMTy, kernel.App(step2, kernel.Var(0))))

		disproof := kernel.Lam("h", agree,
			kApps(kernel.Const(opsem.ExistsRec, lOne),
				natTy,
				kernel.Lam("m", natTy, kEq(valListTy, kSysConfigObs(mkRun(oneObs)), kSysConfigObs(mkRun(nilVal)))),
				kernel.Lam("_", obsMTy, kernel.Const(opsem.FalseType)),
				kernel.Lam("m", natTy, kernel.Lam("heq", kEq(valListTy, kSysConfigObs(mkRun(oneObs)), kSysConfigObs(mkRun(nilVal))),
					kApps(kernel.Const("Eq.rec", lOne, kernel.Zero()),
						valListTy,
						oneObs,
						kernel.Lam("xs", valListTy, kernel.Lam("_", kEq(valListTy, oneObs, kernel.Var(0)), kernel.App(listDiscMotive, kernel.Var(1)))),
						kernel.Const(opsem.TrueIntro),
						nilVal,
						kernel.Var(0),
					),
				)),
				kernel.App(obsH, kernel.Var(0)),
			),
		)
		if _, err := env.Prove("_disprove_vacuous_refines", kernel.Arrow(agree, kernel.Const(opsem.FalseType)), disproof); err != nil {
			t.Fatalf("stuttering model trace must NOT satisfy kOneSideAgree for diverging obs=[true], got: %v", err)
		}

		// Also verify a panicking trace cannot satisfy kOneSideAgree.
		panicCfg := kApps(kernel.Const(opsem.SysConfigPanicked), kernel.App(kernel.Const(opsem.ValBool), kernel.Const(opsem.BoolFalse)), mkG(nilVal))
		triPanic := kernel.Lam("_", natTy, panicCfg)
		agreePanic := kOneSideAgree(triPanic, trs)
		pNoUBTy := kNot(kEq(sysCfgTy, panicCfg, kernel.Const(opsem.SysConfigUB)))
		pNoPanTy := kernel.Pi("pv", valTy, kernel.Pi("g", gTy, kNot(kEq(sysCfgTy, panicCfg, kApps(kernel.Const(opsem.SysConfigPanicked), kernel.Var(1), kernel.Var(0))))))
		pRestTy := kAnd(
			kExists(natTy, kernel.Lam("m", natTy, kEq(valListTy, kSysConfigObs(panicCfg), kSysConfigObs(mkRun(nilVal))))),
			kernel.Pi("gA", gTy, kernel.Arrow(
				kEq(sysCfgTy, panicCfg, kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(0))),
				kExists(natTy, kernel.Lam("m", natTy, kExists(gTy, kernel.Lam("gB", gTy,
					kAnd(
						kEq(sysCfgTy, mkRun(nilVal), kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(0))),
						kEq(valListTy, kernel.App(kernel.Const(opsem.GlobalObs), kernel.Var(2)), kernel.App(kernel.Const(opsem.GlobalObs), kernel.Var(0))),
					),
				)))),
			)),
		)
		disproofPanic := kernel.Lam("h", agreePanic,
			kApps(
				andLeft(pNoPanTy, pRestTy, andRight(pNoUBTy, kAnd(pNoPanTy, pRestTy), kernel.App(kernel.Var(0), kernel.Const(opsem.NatZero)))),
				kernel.App(kernel.Const(opsem.ValBool), kernel.Const(opsem.BoolFalse)),
				mkG(nilVal),
				kApps(kernel.Const("Eq.refl", lOne), sysCfgTy, panicCfg),
			),
		)
		if _, err := env.Prove("_disprove_panic_refines", kernel.Arrow(agreePanic, kernel.Const(opsem.FalseType)), disproofPanic); err != nil {
			t.Fatalf("panicking impl trace must NOT satisfy kOneSideAgree, got: %v", err)
		}

		// And verify a UB trace cannot satisfy kOneSideAgree (or kTraceObsAgree).
		triUB := kernel.Lam("_", natTy, kernel.Const(opsem.SysConfigUB))
		agreeUB := kOneSideAgree(triUB, trs)
		uNoUBTy := kNot(kEq(sysCfgTy, kernel.Const(opsem.SysConfigUB), kernel.Const(opsem.SysConfigUB)))
		uRestTy := kAnd(
			kernel.Pi("pv", valTy, kernel.Pi("g", gTy, kNot(kEq(sysCfgTy, kernel.Const(opsem.SysConfigUB), kApps(kernel.Const(opsem.SysConfigPanicked), kernel.Var(1), kernel.Var(0)))))),
			kAnd(
				kExists(natTy, kernel.Lam("m", natTy, kEq(valListTy, kSysConfigObs(kernel.Const(opsem.SysConfigUB)), kSysConfigObs(mkRun(nilVal))))),
				kernel.Pi("gA", gTy, kernel.Arrow(
					kEq(sysCfgTy, kernel.Const(opsem.SysConfigUB), kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(0))),
					kExists(natTy, kernel.Lam("m", natTy, kExists(gTy, kernel.Lam("gB", gTy,
						kAnd(
							kEq(sysCfgTy, mkRun(nilVal), kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(0))),
							kEq(valListTy, kernel.App(kernel.Const(opsem.GlobalObs), kernel.Var(2)), kernel.App(kernel.Const(opsem.GlobalObs), kernel.Var(0))),
						),
					)))),
				)),
			),
		)
		disproofUB := kernel.Lam("h", agreeUB,
			kernel.App(
				andLeft(uNoUBTy, uRestTy, kernel.App(kernel.Var(0), kernel.Const(opsem.NatZero))),
				kApps(kernel.Const("Eq.refl", lOne), sysCfgTy, kernel.Const(opsem.SysConfigUB)),
			),
		)
		if _, err := env.Prove("_disprove_ub_refines", kernel.Arrow(agreeUB, kernel.Const(opsem.FalseType)), disproofUB); err != nil {
			t.Fatalf("UB impl trace must NOT satisfy kOneSideAgree, got: %v", err)
		}

		// Verify kSafetyPrefixAgree (Task 13C stuttering-safe TINI for Rung123KSafety):
		//  (a) Prove stuttering [] vs [true] IS accepted.
		//  (b) Disprove divergent obs [true] vs [false].
		//  (c) Disprove unequal terminated obs [true] vs [true, false].
		//  (d) Disprove panic and ub on either trace.
		falseObs := kApps(kernel.Const(opsem.ListCons), valTy, kernel.App(kernel.Const(opsem.ValBool), kernel.Const(opsem.BoolFalse)), nilVal)
		twoObs := kApps(kernel.Const(opsem.ListCons), valTy, kernel.App(kernel.Const(opsem.ValBool), kernel.Const(opsem.BoolTrue)), falseObs)
		mkTerm := func(obs kernel.Term) kernel.Term {
			return kernel.App(kernel.Const(opsem.SysConfigTerminated), mkG(obs))
		}
		mkSafeProof := func(tr, cfg kernel.Term) kernel.Term {
			noUB := kernel.Lam("h", kEq(sysCfgTy, cfg, kernel.Const(opsem.SysConfigUB)),
				kApps(kernel.Const("Eq.rec", lOne, kernel.Zero()),
					sysCfgTy, cfg,
					kernel.Lam("c", sysCfgTy, kernel.Lam("_", kEq(sysCfgTy, cfg, kernel.Var(0)),
						kApps(kernel.Const(opsem.SysConfigRec, lOne),
							kernel.Lam("_", sysCfgTy, kernel.Prop()),
							kernel.Lam("_", kernel.Const(opsem.SysStateType), kernel.Const(opsem.TrueType)),
							kernel.Const(opsem.FalseType),
							kernel.Lam("_", gTy, kernel.Const(opsem.TrueType)),
							kernel.Lam("_", valTy, kernel.Lam("_", gTy, kernel.Const(opsem.FalseType))),
							kernel.Var(1),
						),
					)),
					kernel.Const(opsem.TrueIntro),
					kernel.Const(opsem.SysConfigUB),
					kernel.Var(0),
				),
			)
			noPan := kernel.Lam("pv", valTy, kernel.Lam("g", gTy,
				kernel.Lam("h", kEq(sysCfgTy, cfg, kApps(kernel.Const(opsem.SysConfigPanicked), kernel.Var(1), kernel.Var(0))),
					kApps(kernel.Const("Eq.rec", lOne, kernel.Zero()),
						sysCfgTy, cfg,
						kernel.Lam("c", sysCfgTy, kernel.Lam("_", kEq(sysCfgTy, cfg, kernel.Var(0)),
							kApps(kernel.Const(opsem.SysConfigRec, lOne),
								kernel.Lam("_", sysCfgTy, kernel.Prop()),
								kernel.Lam("_", kernel.Const(opsem.SysStateType), kernel.Const(opsem.TrueType)),
								kernel.Const(opsem.FalseType),
								kernel.Lam("_", gTy, kernel.Const(opsem.TrueType)),
								kernel.Lam("_", valTy, kernel.Lam("_", gTy, kernel.Const(opsem.FalseType))),
								kernel.Var(1),
							),
						)),
						kernel.Const(opsem.TrueIntro),
						kApps(kernel.Const(opsem.SysConfigPanicked), kernel.Var(2), kernel.Var(1)),
						kernel.Var(0),
					),
				),
			))
			noUBTy := kNot(kEq(sysCfgTy, cfg, kernel.Const(opsem.SysConfigUB)))
			noPanTy := kernel.Pi("pv", valTy, kernel.Pi("g", gTy, kNot(kEq(sysCfgTy, cfg, kApps(kernel.Const(opsem.SysConfigPanicked), kernel.Var(1), kernel.Var(0))))))
			_ = tr
			return kernel.Lam("_n", natTy, kApps(kernel.Const(opsem.AndIntro), noUBTy, noPanTy, noUB, noPan))
		}
		mkSafeTy := func(tr kernel.Term) kernel.Term {
			c := kernel.App(kShift(tr, 1), kernel.Var(0))
			return kernel.Pi("n", natTy, kAnd(
				kNot(kEq(sysCfgTy, c, kernel.Const(opsem.SysConfigUB))),
				kernel.Pi("pv", valTy, kernel.Pi("g", gTy, kNot(kEq(sysCfgTy, kShift(c, 2), kApps(kernel.Const(opsem.SysConfigPanicked), kernel.Var(1), kernel.Var(0)))))),
			))
		}
		mkPrefTy := func(tr1, tr2 kernel.Term) kernel.Term {
			return kernel.Pi("n", natTy, kernel.Pi("m", natTy, kOr(
				kListPrefix(kSysConfigObs(kernel.App(kShift(tr1, 2), kernel.Var(1))), kSysConfigObs(kernel.App(kShift(tr2, 2), kernel.Var(0)))),
				kListPrefix(kSysConfigObs(kernel.App(kShift(tr2, 2), kernel.Var(0))), kSysConfigObs(kernel.App(kShift(tr1, 2), kernel.Var(1)))),
			)))
		}
		mkTermAgreeTy := func(tr1, tr2 kernel.Term) kernel.Term {
			return kernel.Pi("n", natTy, kernel.Pi("m", natTy, kernel.Pi("g1", gTy, kernel.Pi("g2", gTy, kArrows(
				kEq(sysCfgTy, kernel.App(kShift(tr1, 4), kernel.Var(3)), kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(1))),
				kEq(sysCfgTy, kernel.App(kShift(tr2, 4), kernel.Var(2)), kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(0))),
				kEq(valListTy, kernel.App(kernel.Const(opsem.GlobalObs), kernel.Var(1)), kernel.App(kernel.Const(opsem.GlobalObs), kernel.Var(0))),
			)))))
		}
		// Helper discriminating Val.bool true vs Val.bool false.
		valBoolDisc := kernel.Lam("v", valTy,
			kApps(kernel.Const(opsem.ValRec, lOne),
				kernel.Lam("_", valTy, kernel.Prop()),
				kernel.Const(opsem.FalseType),
				kernel.Lam("b", kernel.Const(opsem.BoolType),
					kApps(kernel.Const(opsem.BoolRec, lOne),
						kernel.Lam("_", kernel.Const(opsem.BoolType), kernel.Prop()),
						kernel.Const(opsem.FalseType),
						kernel.Const(opsem.TrueType),
						kernel.Var(0),
					),
				),
				kernel.Lam("_", kernel.Const(opsem.BitVecType), kernel.Lam("_", kernel.Const(opsem.BoolType), kernel.Const(opsem.FalseType))),
				kernel.Lam("_", natTy, kernel.Const(opsem.FalseType)),
				kernel.Lam("_", natTy, kernel.Const(opsem.FalseType)),
				kernel.Const(opsem.FalseType),
				kernel.Lam("_", natTy, kernel.Const(opsem.FalseType)),
				kernel.Lam("_", natTy, kernel.Const(opsem.FalseType)),
				kernel.Lam("_", natTy, kernel.Const(opsem.FalseType)),
				kernel.Var(0),
			),
		)
		listHeadIsTrue := kernel.Lam("xs", valListTy,
			kApps(kernel.Const(opsem.ListRec, lOne),
				valTy,
				kernel.Lam("_", valListTy, kernel.Prop()),
				kernel.Const(opsem.FalseType),
				kernel.Lam("h", valTy, kernel.Lam("_t", valListTy, kernel.Lam("_ih", kernel.Prop(), kernel.App(valBoolDisc, kernel.Var(2))))),
				kernel.Var(0),
			),
		)
		listTailIsNil := kernel.Lam("xs", valListTy,
			kApps(kernel.Const(opsem.ListRec, lOne),
				valTy,
				kernel.Lam("_", valListTy, kernel.Prop()),
				kernel.Const(opsem.TrueType),
				kernel.Lam("_h", valTy, kernel.Lam("t", valListTy, kernel.Lam("_ih", kernel.Prop(),
					kApps(kernel.Const(opsem.ListRec, lOne),
						valTy,
						kernel.Lam("_", valListTy, kernel.Prop()),
						kernel.Const(opsem.TrueType),
						kernel.Lam("_", valTy, kernel.Lam("_", valListTy, kernel.Lam("_", kernel.Prop(), kernel.Const(opsem.FalseType)))),
						kernel.Var(1),
					),
				))),
				kernel.Var(0),
			),
		)

		// (a) Stuttering [] vs [true] MUST satisfy kSafetyPrefixAgree!
		stutterAgree := kSafetyPrefixAgree(trs, tri)
		s1 := mkSafeTy(trs)
		s2 := mkSafeTy(tri)
		pT := mkPrefTy(trs, tri)
		tT := mkTermAgreeTy(trs, tri)
		prefPf := kernel.Lam("_n", natTy, kernel.Lam("_m", natTy,
			kApps(kernel.Const(opsem.OrInl),
				kListPrefix(nilVal, oneObs),
				kListPrefix(oneObs, nilVal),
				kApps(kernel.Const(opsem.ExistsMk, lOne),
					valListTy,
					kernel.Lam("suf", valListTy, kEq(valListTy, kApps(kernel.Const(opsem.ListAppend), valTy, nilVal, kernel.Var(0)), oneObs)),
					oneObs,
					kApps(kernel.Const("Eq.refl", lOne), valListTy, oneObs),
				),
			),
		))
		termPf := kernel.Lam("_n", natTy, kernel.Lam("_m", natTy, kernel.Lam("g1", gTy, kernel.Lam("g2", gTy,
			kernel.Lam("h1", kEq(sysCfgTy, mkRun(nilVal), kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(1))),
				kernel.Lam("_h2", kEq(sysCfgTy, mkRun(oneObs), kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(1))),
					kApps(kernel.Const("False.rec", kernel.Zero()),
						kernel.Lam("_", kernel.Const(opsem.FalseType),
							kEq(valListTy, kernel.App(kernel.Const(opsem.GlobalObs), kernel.Var(4)), kernel.App(kernel.Const(opsem.GlobalObs), kernel.Var(3))),
						),
						kApps(kernel.Const("Eq.rec", lOne, kernel.Zero()),
							sysCfgTy, mkRun(nilVal),
							kernel.Lam("c", sysCfgTy, kernel.Lam("_", kEq(sysCfgTy, mkRun(nilVal), kernel.Var(0)),
								kApps(kernel.Const(opsem.SysConfigRec, lOne),
									kernel.Lam("_", sysCfgTy, kernel.Prop()),
									kernel.Lam("_", kernel.Const(opsem.SysStateType), kernel.Const(opsem.TrueType)),
									kernel.Const(opsem.FalseType),
									kernel.Lam("_", gTy, kernel.Const(opsem.FalseType)),
									kernel.Lam("_", valTy, kernel.Lam("_", gTy, kernel.Const(opsem.FalseType))),
									kernel.Var(1),
								),
							)),
							kernel.Const(opsem.TrueIntro),
							kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(3)),
							kernel.Var(1),
						),
					),
				),
			),
		))))
		stutterProof := kApps(kernel.Const(opsem.AndIntro), s1, kAnd(s2, kAnd(pT, tT)),
			mkSafeProof(trs, mkRun(nilVal)),
			kApps(kernel.Const(opsem.AndIntro), s2, kAnd(pT, tT),
				mkSafeProof(tri, mkRun(oneObs)),
				kApps(kernel.Const(opsem.AndIntro), pT, tT, prefPf, termPf),
			),
		)
		if _, err := env.Prove("_prove_stutter_ksafety", stutterAgree, stutterProof); err != nil {
			t.Fatalf("stuttering [] vs [true] MUST satisfy kSafetyPrefixAgree, got: %v", err)
		}

		// (b) Divergent obs [true] vs [false] MUST NOT satisfy kSafetyPrefixAgree!
		trFalse := kernel.Lam("_", natTy, mkRun(falseObs))
		divAgree := kSafetyPrefixAgree(tri, trFalse)
		divNoHead := func(lhs, rhs, discPf kernel.Term) kernel.Term {
			return kApps(kernel.Const(opsem.ExistsRec, lOne),
				valListTy,
				kernel.Lam("suf", valListTy, kEq(valListTy, kApps(kernel.Const(opsem.ListAppend), valTy, lhs, kernel.Var(0)), rhs)),
				kernel.Lam("_", kListPrefix(lhs, rhs), kernel.Const(opsem.FalseType)),
				kernel.Lam("suf", valListTy, kernel.Lam("heq", kEq(valListTy, kApps(kernel.Const(opsem.ListAppend), valTy, lhs, kernel.Var(0)), rhs),
					kApps(kernel.Const("Eq.rec", lOne, kernel.Zero()),
						valListTy,
						kApps(kernel.Const(opsem.ListAppend), valTy, lhs, kernel.Var(1)),
						kernel.Lam("xs", valListTy, kernel.Lam("_", kEq(valListTy, kApps(kernel.Const(opsem.ListAppend), valTy, lhs, kernel.Var(2)), kernel.Var(0)), kernel.App(listHeadIsTrue, kernel.Var(1)))),
						discPf,
						rhs,
						kernel.Var(0),
					),
				)),
				kernel.Var(0),
			)
		}
		divS1 := mkSafeTy(tri)
		divS2 := mkSafeTy(trFalse)
		divPT := mkPrefTy(tri, trFalse)
		divTT := mkTermAgreeTy(tri, trFalse)
		divPref := kernel.Lam("h", divAgree,
			kernel.App(
				kernel.App(
					andLeft(divPT, divTT, andRight(divS2, kAnd(divPT, divTT), andRight(divS1, kAnd(divS2, kAnd(divPT, divTT)), kernel.Var(0)))),
					kernel.Const(opsem.NatZero),
				),
				kernel.Const(opsem.NatZero),
			),
		)
		divDisproof := kernel.Lam("h", divAgree,
			kApps(kernel.Const(opsem.OrRec),
				kListPrefix(oneObs, falseObs),
				kListPrefix(falseObs, oneObs),
				kernel.Lam("_", kOr(kListPrefix(oneObs, falseObs), kListPrefix(falseObs, oneObs)), kernel.Const(opsem.FalseType)),
				kernel.Lam("_hl", kListPrefix(oneObs, falseObs),
					divNoHead(oneObs, falseObs, kernel.Const(opsem.TrueIntro)),
				),
				kernel.Lam("_hr", kListPrefix(falseObs, oneObs),
					kApps(kernel.Const(opsem.ExistsRec, lOne),
						valListTy,
						kernel.Lam("suf", valListTy, kEq(valListTy, kApps(kernel.Const(opsem.ListAppend), valTy, falseObs, kernel.Var(0)), oneObs)),
						kernel.Lam("_", kListPrefix(falseObs, oneObs), kernel.Const(opsem.FalseType)),
						kernel.Lam("suf", valListTy, kernel.Lam("heq", kEq(valListTy, kApps(kernel.Const(opsem.ListAppend), valTy, falseObs, kernel.Var(0)), oneObs),
							kApps(kernel.Const("Eq.rec", lOne, kernel.Zero()),
								valListTy,
								oneObs,
								kernel.Lam("xs", valListTy, kernel.Lam("_", kEq(valListTy, oneObs, kernel.Var(0)), kernel.App(listHeadIsTrue, kernel.Var(1)))),
								kernel.Const(opsem.TrueIntro),
								kApps(kernel.Const(opsem.ListAppend), valTy, falseObs, kernel.Var(1)),
								// symmetric rewrite: flip heq via Eq.rec
								kApps(kernel.Const("Eq.rec", lOne, kernel.Zero()),
									valListTy,
									kApps(kernel.Const(opsem.ListAppend), valTy, falseObs, kernel.Var(1)),
									kernel.Lam("y", valListTy, kernel.Lam("_", kEq(valListTy, kApps(kernel.Const(opsem.ListAppend), valTy, falseObs, kernel.Var(2)), kernel.Var(0)),
										kEq(valListTy, kernel.Var(1), kApps(kernel.Const(opsem.ListAppend), valTy, falseObs, kernel.Var(3))))),
									kApps(kernel.Const("Eq.refl", lOne), valListTy, kApps(kernel.Const(opsem.ListAppend), valTy, falseObs, kernel.Var(1))),
									oneObs,
									kernel.Var(0),
								),
							),
						)),
						kernel.Var(0),
					),
				),
				kernel.App(divPref, kernel.Var(0)),
			),
		)
		if _, err := env.Prove("_disprove_div_ksafety", kernel.Arrow(divAgree, kernel.Const(opsem.FalseType)), divDisproof); err != nil {
			t.Fatalf("divergent [true] vs [false] must NOT satisfy kSafetyPrefixAgree, got: %v", err)
		}

		// (c) Unequal terminated obs [true] vs [true, false] MUST NOT satisfy kSafetyPrefixAgree!
		trTerm1 := kernel.Lam("_", natTy, mkTerm(oneObs))
		trTerm2 := kernel.Lam("_", natTy, mkTerm(twoObs))
		termAgree := kSafetyPrefixAgree(trTerm1, trTerm2)
		tS1 := mkSafeTy(trTerm1)
		tS2 := mkSafeTy(trTerm2)
		tPT := mkPrefTy(trTerm1, trTerm2)
		tTT := mkTermAgreeTy(trTerm1, trTerm2)
		termDisproof := kernel.Lam("h", termAgree,
			kApps(kernel.Const("Eq.rec", lOne, kernel.Zero()),
				valListTy, oneObs,
				kernel.Lam("xs", valListTy, kernel.Lam("_", kEq(valListTy, oneObs, kernel.Var(0)), kernel.App(listTailIsNil, kernel.Var(1)))),
				kernel.Const(opsem.TrueIntro),
				twoObs,
				kApps(
					andRight(tPT, tTT, andRight(tS2, kAnd(tPT, tTT), andRight(tS1, kAnd(tS2, kAnd(tPT, tTT)), kernel.Var(0)))),
					kernel.Const(opsem.NatZero),
					kernel.Const(opsem.NatZero),
					mkG(oneObs),
					mkG(twoObs),
					kApps(kernel.Const("Eq.refl", lOne), sysCfgTy, mkTerm(oneObs)),
					kApps(kernel.Const("Eq.refl", lOne), sysCfgTy, mkTerm(twoObs)),
				),
			),
		)
		if _, err := env.Prove("_disprove_term_mismatch_ksafety", kernel.Arrow(termAgree, kernel.Const(opsem.FalseType)), termDisproof); err != nil {
			t.Fatalf("unequal terminated [true] vs [true, false] must NOT satisfy kSafetyPrefixAgree, got: %v", err)
		}

		// (d) Panic and UB on EITHER trace MUST NOT satisfy kSafetyPrefixAgree!
		disprovePanic1 := func(name string, t1, t2 kernel.Term, isSecond bool) {
			ag := kSafetyPrefixAgree(t1, t2)
			sa1 := mkSafeTy(t1)
			sa2 := mkSafeTy(t2)
			pa := mkPrefTy(t1, t2)
			ta := mkTermAgreeTy(t1, t2)
			var pickSafe kernel.Term
			if !isSecond {
				pickSafe = andLeft(sa1, kAnd(sa2, kAnd(pa, ta)), kernel.Var(0))
			} else {
				pickSafe = andLeft(sa2, kAnd(pa, ta), andRight(sa1, kAnd(sa2, kAnd(pa, ta)), kernel.Var(0)))
			}
			pNoUBTy := kNot(kEq(sysCfgTy, panicCfg, kernel.Const(opsem.SysConfigUB)))
			pNoPanTy := kernel.Pi("pv", valTy, kernel.Pi("g", gTy, kNot(kEq(sysCfgTy, panicCfg, kApps(kernel.Const(opsem.SysConfigPanicked), kernel.Var(1), kernel.Var(0))))))
			pf := kernel.Lam("h", ag,
				kApps(
					andRight(pNoUBTy, pNoPanTy, kernel.App(pickSafe, kernel.Const(opsem.NatZero))),
					kernel.App(kernel.Const(opsem.ValBool), kernel.Const(opsem.BoolFalse)),
					mkG(nilVal),
					kApps(kernel.Const("Eq.refl", lOne), sysCfgTy, panicCfg),
				),
			)
			if _, err := env.Prove(name, kernel.Arrow(ag, kernel.Const(opsem.FalseType)), pf); err != nil {
				t.Fatalf("%s: panicking trace must NOT satisfy kSafetyPrefixAgree, got: %v", name, err)
			}
		}
		disproveUB1 := func(name string, t1, t2 kernel.Term, isSecond bool) {
			ag := kSafetyPrefixAgree(t1, t2)
			sa1 := mkSafeTy(t1)
			sa2 := mkSafeTy(t2)
			pa := mkPrefTy(t1, t2)
			ta := mkTermAgreeTy(t1, t2)
			var pickSafe kernel.Term
			if !isSecond {
				pickSafe = andLeft(sa1, kAnd(sa2, kAnd(pa, ta)), kernel.Var(0))
			} else {
				pickSafe = andLeft(sa2, kAnd(pa, ta), andRight(sa1, kAnd(sa2, kAnd(pa, ta)), kernel.Var(0)))
			}
			uNoUBTy := kNot(kEq(sysCfgTy, kernel.Const(opsem.SysConfigUB), kernel.Const(opsem.SysConfigUB)))
			uNoPanTy := kernel.Pi("pv", valTy, kernel.Pi("g", gTy, kNot(kEq(sysCfgTy, kernel.Const(opsem.SysConfigUB), kApps(kernel.Const(opsem.SysConfigPanicked), kernel.Var(1), kernel.Var(0))))))
			pf := kernel.Lam("h", ag,
				kernel.App(
					andLeft(uNoUBTy, uNoPanTy, kernel.App(pickSafe, kernel.Const(opsem.NatZero))),
					kApps(kernel.Const("Eq.refl", lOne), sysCfgTy, kernel.Const(opsem.SysConfigUB)),
				),
			)
			if _, err := env.Prove(name, kernel.Arrow(ag, kernel.Const(opsem.FalseType)), pf); err != nil {
				t.Fatalf("%s: UB trace must NOT satisfy kSafetyPrefixAgree, got: %v", name, err)
			}
		}
		disprovePanic1("_disprove_panic_tr1_ksafety", triPanic, trs, false)
		disprovePanic1("_disprove_panic_tr2_ksafety", trs, triPanic, true)
		disproveUB1("_disprove_ub_tr1_ksafety", triUB, trs, false)
		disproveUB1("_disprove_ub_tr2_ksafety", trs, triUB, true)
	})

	// 3. Rung3Liveness Sequential defaults to WeakFair; explicit Concurrent(NoFairness) stays NoFairness.
	t.Run("Sequential liveness defaults to WeakFair", func(t *testing.T) {
		prog := &coreir.Program{
			PkgPath: "example.com/seq",
			PtrSize: 8,
			Funcs: map[string]*coreir.Func{
				"example.com/seq.VerifySeqLive": {
					Sym:    "example.com/seq.VerifySeqLive",
					Name:   "VerifySeqLive",
					Params: verifyVParams(),
					Body: []coreir.Stmt{
						{
							Kind: coreir.StmtExpr,
							Expr: func() *coreir.Expr {
								c := vCall("Eventually", pkgCall("Sequential"), closureExpr("example.com/seq.wl"))
								return &c
							}(),
						},
					},
				},
				"example.com/seq.wl": {Sym: "example.com/seq.wl", Name: "wl"},
			},
		}
		_, specs, err := ElaborateProgram(prog, nil)
		if err != nil {
			t.Fatalf("ElaborateProgram: %v", err)
		}
		if len(specs) != 1 || specs[0].Fairness != "WeakFair" {
			t.Fatalf("Sequential liveness Fairness = %+v, want WeakFair", specs)
		}
		if !strings.Contains(specs[0].Prop.String(), opsem.FairnessWeak) {
			t.Fatalf("Sequential liveness Prop must use %s, got: %s", opsem.FairnessWeak, specs[0].Prop)
		}
	})

	// 4. Non-closure helper containing r.Assert/r.Observe is rewritten cleanly with zero dangling markers.
	t.Run("non-closure helper Run calls rewritten", func(t *testing.T) {
		aCall := runCall("Assert", coreir.Expr{Kind: coreir.ExprLit, Lit: &coreir.LitVal{Kind: coreir.LitBool, Bool: true}, Type: coreir.Type{Kind: coreir.TypeBool}})
		oCall := runCall("Observe", coreir.Expr{Kind: coreir.ExprLit, Lit: &coreir.LitVal{Kind: coreir.LitBool, Bool: false}, Type: coreir.Type{Kind: coreir.TypeBool}})
		prog := &coreir.Program{
			PkgPath: "example.com/hlp",
			PtrSize: 8,
			Funcs: map[string]*coreir.Func{
				"example.com/hlp.checkHelper": {
					Sym:    "example.com/hlp.checkHelper",
					Name:   "checkHelper",
					Params: verifyRunParams(),
					Body: []coreir.Stmt{
						{Kind: coreir.StmtExpr, Expr: &oCall},
						{Kind: coreir.StmtExpr, Expr: &aCall},
					},
				},
				"example.com/hlp.VerifyHelper": {
					Sym:    "example.com/hlp.VerifyHelper",
					Name:   "VerifyHelper",
					Params: verifyVParams(),
					Body: []coreir.Stmt{
						{
							Kind: coreir.StmtExpr,
							Expr: func() *coreir.Expr {
								c := vCall("Safety", pkgCall("Sequential"), closureExpr("example.com/hlp.wl"))
								return &c
							}(),
						},
					},
				},
				"example.com/hlp.wl": {
					Sym:    "example.com/hlp.wl",
					Name:   "wl",
					Params: verifyRunParams(),
					Body: []coreir.Stmt{
						{Kind: coreir.StmtExpr, Expr: &coreir.Expr{Kind: coreir.ExprCall, CallKind: coreir.CallDirect, CalleeSym: "example.com/hlp.checkHelper"}},
					},
				},
			},
		}
		emb, _, err := ElaborateProgram(prog, nil)
		if err != nil {
			t.Fatalf("ElaborateProgram: %v", err)
		}
		s := emb.Term.String()
		if !strings.Contains(s, opsem.StmtAssert) || !strings.Contains(s, opsem.StmtObserve) {
			t.Fatalf("expected non-closure helper to be rewritten to StmtAssert/StmtObserve:\n%s", s)
		}
		if strings.Contains(s, "__elab_marker_") {
			t.Fatalf("dangling marker leaked into embedded term:\n%s", s)
		}
	})
}



