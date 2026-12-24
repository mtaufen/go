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

	// Verify every elaborated SpecObligation.Prop strictly type-checks as Prop in the kernel.
	env, err := DefaultLogicEnv()
	if err != nil {
		t.Fatalf("DefaultLogicEnv: %v", err)
	}
	for i, s := range specs {
		name := strings.ReplaceAll(strings.ReplaceAll(s.Name, "/", "_"), "[", "_")
		name = strings.ReplaceAll(name, "]", "")
		if err := env.AddDef("_check_"+name+"_"+string(rune('a'+i)), kernel.Prop(), s.Prop, nil); err != nil {
			t.Errorf("SpecObligation %q (%s) Prop failed kernel type-check: %v\nProp: %s", s.Name, s.Class, err, s.Prop)
		}
	}
	pTerm, err := EmbedTargetProgram(prog)
	if err != nil {
		t.Fatalf("EmbedTargetProgram: %v", err)
	}
	// Verify k-trace (>2) Rung123KSafety Prop matches (λ k, Rel.ApplyRelKContract k pTerm).
	kProp := buildObligationProp(SpecObligation{Name: "k3", Class: Rung123KSafety}, 3, pTerm)
	kProof := kernel.Lam("k", kernel.Const(opsem.NatType),
		kernel.App(kernel.App(kernel.Const(rel.ApplyRelKContract), kernel.Var(0)), pTerm),
	)
	if _, err := env.Prove("_prove_k3", kProp, kProof); err != nil {
		t.Errorf("k3 Rung123KSafety Prop not provable by (λ k, Rel.ApplyRelKContract k pTerm): %v", err)
	}
	// Verify WeakFair / StrongFair liveness, safety, k=2, and refines Props are specialized to pTerm
	// and provable by applying each logic theorem to pTerm (never bare library constants).
	if _, err := env.Prove("_prove_safety", byName["VerifySafety"].Prop, kernel.App(kernel.Const(csl.AdequacyInfTrace), pTerm)); err != nil {
		t.Errorf("VerifySafety Prop not provable by (CSL.AdequacyInfTrace pTerm): %v", err)
	}
	if _, err := env.Prove("_prove_ni", byName["VerifyNI"].Prop, kernel.App(kernel.Const(rel.ApplyRelContract), pTerm)); err != nil {
		t.Errorf("VerifyNI Prop not provable by (Rel.ApplyRelContract pTerm): %v", err)
	}
	if _, err := env.Prove("_prove_live_wf", byName["VerifyEventually"].Prop, kernel.App(kernel.Const(live.LeadsToWFWeak), pTerm)); err != nil {
		t.Errorf("VerifyEventually Prop not provable by (Live.LeadsToWFWeak pTerm): %v", err)
	}
	liveSF := buildObligationProp(SpecObligation{Name: "liveSF", Class: Rung3Liveness, Fairness: "StrongFair"}, 0, pTerm)
	if _, err := env.Prove("_prove_live_sf", liveSF, kernel.App(kernel.Const(live.LeadsToWFStrong), pTerm)); err != nil {
		t.Errorf("StrongFair liveness Prop not provable by (Live.LeadsToWFStrong pTerm): %v", err)
	}
	if _, err := env.Prove("_prove_refines", byName["VerifyRefines"].Prop, kernel.App(kernel.Const(rel.RefinesSim), pTerm)); err != nil {
		t.Errorf("VerifyRefines Prop not provable by (Rel.RefinesSim pTerm): %v", err)
	}
	// Bare unspecialized library constant must NOT discharge a program-specialized obligation.
	if _, err := env.Prove("_prove_safety_bare", byName["VerifySafety"].Prop, kernel.Const(csl.AdequacyInfTrace)); err == nil {
		t.Errorf("bare CSL.AdequacyInfTrace must NOT satisfy target-specialized VerifySafety Prop")
	}
	// Verify NoFairness liveness Prop cannot be discharged with LeadsToWFWeak.
	liveNF := buildObligationProp(SpecObligation{Name: "liveNF", Class: Rung3Liveness, Fairness: "NoFairness"}, 0, pTerm)
	if _, err := env.Prove("_prove_live_nf", liveNF, kernel.App(kernel.Const(live.LeadsToWFWeak), pTerm)); err == nil {
		t.Errorf("NoFairness liveness Prop must NOT be provable by (Live.LeadsToWFWeak pTerm)")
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

	safetySpec := SpecObligation{Name: "VerifySafety", Class: Rung123Safety}
	safetySpec.Prop = buildObligationProp(safetySpec, 0, pTermA)
	safetySpecB := SpecObligation{Name: "VerifySafety", Class: Rung123Safety}
	safetySpecB.Prop = buildObligationProp(safetySpecB, 0, pTermB)
	if kernel.TermsAlphaEq(safetySpec.Prop, safetySpecB.Prop) {
		t.Fatal("distinct target programs progA and progB must produce distinct SpecObligation.Prop terms")
	}

	niSpec := SpecObligation{Name: "VerifyNI", Class: Rung123KSafety}
	niSpec.Prop = buildObligationProp(niSpec, 2, pTermA)

	// Real kernel-valid certificate proving actual specialized SpecObligation.Prop for progA.
	safetyCert := kernel.Certificate{
		Version:    kernel.CertVersion,
		KernelHash: kernel.KernelHash(),
		Theorems: []kernel.TheoremCert{
			{
				Name:  "VerifySafety",
				Prop:  safetySpec.Prop,
				Proof: kernel.App(kernel.Const(csl.AdequacyInfTrace), pTermA),
			},
		},
	}
	safetyPath := writeCertFile(t, safetyCert)

	thms, err := CheckCertificates(env, []SpecObligation{safetySpec}, []string{safetyPath})
	if err != nil {
		t.Fatalf("CheckCertificates valid safety cert failed: %v", err)
	}
	if len(thms) != 1 || thms[0].Name() != "VerifySafety" {
		t.Fatalf("unexpected theorems: %+v", thms)
	}

	// Cross-program negative: certificate for progA MUST be rejected for progB.
	if _, err := CheckCertificates(env, []SpecObligation{safetySpecB}, []string{safetyPath}); err == nil {
		t.Fatal("expected proposition mismatch when submitting progA cert for progB, got nil")
	} else if !strings.Contains(err.Error(), "proposition mismatch") {
		t.Fatalf("unexpected error for cross-program cert: %v", err)
	}

	// Negative: obligation with nil Prop must fail explicitly (no silent skip).
	if _, err := CheckCertificates(env, []SpecObligation{{Name: "VerifySafety", Class: Rung123Safety}}, []string{safetyPath}); err == nil {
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

	// Valid NI certificate using (Rel.ApplyRelContract pTermA) and AssumeRelContract succeeds.
	niCert := kernel.Certificate{
		Version:    kernel.CertVersion,
		KernelHash: kernel.KernelHash(),
		Theorems: []kernel.TheoremCert{
			{
				Name:  "VerifyNI",
				Prop:  niSpec.Prop,
				Proof: kernel.App(kernel.Const(rel.ApplyRelContract), pTermA),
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

