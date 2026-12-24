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
				Sym:  "example.com/demo.VerifySafety",
				Name: "VerifySafety",
				Params: []coreir.Var{
					{Name: "v", Type: coreir.Type{Kind: coreir.TypePtr, Elem: &coreir.Type{Kind: coreir.TypeNamed, Sym: "github.com/mtaufen/go-verify.V"}}},
				},
				Body: []coreir.Stmt{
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
				Sym:  "example.com/demo.VerifyNI",
				Name: "VerifyNI",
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
				Sym:  "example.com/demo.VerifyEventually",
				Name: "VerifyEventually",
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
				Sym:  "example.com/demo.VerifyRefines",
				Name: "VerifyRefines",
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
				Sym:  "example.com/demo.VerifyCustomHelper",
				Name: "VerifyCustomHelper",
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
				Sym:  "example.com/demo.VerifyMixedNeverDowngrades",
				Name: "VerifyMixedNeverDowngrades",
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
				Sym:  "example.com/demo.VerifyRefinesNoDowngrade",
				Name: "VerifyRefinesNoDowngrade",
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

	if s, ok := byName["VerifySafety"]; !ok {
		t.Fatalf("missing VerifySafety in %+v", specs)
	} else {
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
	// Also verify k-trace (>2) Rung123KSafety Prop type-checks as Prop.
	kProp := buildObligationProp(SpecObligation{Name: "k3", Class: Rung123KSafety}, 3)
	if err := env.AddDef("_check_k3", kernel.Prop(), kProp, nil); err != nil {
		t.Errorf("k3 Rung123KSafety Prop failed kernel type-check: %v\nProp: %s", err, kProp)
	}

	// Opaque dependency 1-trace AssumeContract propagated via depVSums must be recorded.
	depProg := &coreir.Program{
		PkgPath: "example.com/client",
		Funcs: map[string]*coreir.Func{
			"example.com/client.VerifyDepNI": {
				Sym:  "example.com/client.VerifyDepNI",
				Name: "VerifyDepNI",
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

func TestCheckCertificatesAndTrap8(t *testing.T) {
	env, err := DefaultLogicEnv()
	if err != nil {
		t.Fatalf("DefaultLogicEnv: %v", err)
	}

	// Build a valid trivial kernel.Certificate.
	cert := kernel.Certificate{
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
	certBytes, err := kernel.EncodeCert(cert)
	if err != nil {
		t.Fatalf("EncodeCert: %v", err)
	}
	certPath := filepath.Join(t.TempDir(), "ok.vcert")
	if err := os.WriteFile(certPath, certBytes, 0o644); err != nil {
		t.Fatalf("WriteFile cert: %v", err)
	}

	// Valid safety obligation passes.
	thms, err := CheckCertificates(env, []SpecObligation{
		{Name: "VerifySafety", Class: Rung123Safety},
	}, []string{certPath})
	if err != nil {
		t.Fatalf("CheckCertificates valid cert failed: %v", err)
	}
	if len(thms) != 1 || thms[0].Name() != "VerifySafety" {
		t.Fatalf("unexpected theorems: %+v", thms)
	}

	// Draft JSON from proof.Builder (lacking kernel proof terms) must be rejected.
	draftPath := filepath.Join(t.TempDir(), "draft.vcert")
	draftJSON := `{"version":1,"pkg_path":"example.com/demo","invariants":[],"theorems":[{"name":"VerifySafety","steps":[]}]}`
	if err := os.WriteFile(draftPath, []byte(draftJSON), 0o644); err != nil {
		t.Fatalf("WriteFile draft: %v", err)
	}
	if _, err := CheckCertificates(env, []SpecObligation{{Name: "VerifySafety", Class: Rung123Safety}}, []string{draftPath}); err == nil {
		t.Fatal("expected rejection for unverified proof.Builder draft JSON, got nil")
	} else if !strings.Contains(err.Error(), "draft JSON") {
		t.Fatalf("expected draft JSON error message, got: %v", err)
	}

	// Trap #8: 1-trace AssumeContract in Rung123KSafety must be rejected.
	_, err = CheckCertificates(env, []SpecObligation{
		{
			Name:  "VerifyNI",
			Class: Rung123KSafety,
			Assumptions: []tcb.Entry{
				{Kind: tcb.KindAssumeContract, Symbol: "ext.Op", Detail: "1-trace"},
			},
		},
	}, []string{certPath})
	if err == nil {
		t.Fatal("expected Trap #8 rejection for AssumeContract in Rung123KSafety, got nil")
	}

	// Trap #8: 1-trace AssumeContract in Rung3HyperRefines must be rejected.
	_, err = CheckCertificates(env, []SpecObligation{
		{
			Name:  "VerifyRefines",
			Class: Rung3HyperRefines,
			Assumptions: []tcb.Entry{
				{Kind: tcb.KindAssumeContract, Symbol: "ext.Op", Detail: "1-trace"},
			},
		},
	}, []string{certPath})
	if err == nil {
		t.Fatal("expected Trap #8 rejection for AssumeContract in Rung3HyperRefines, got nil")
	}

	// AssumeRelContract in Rung123KSafety is allowed.
	_, err = CheckCertificates(env, []SpecObligation{
		{
			Name:  "VerifyNI",
			Class: Rung123KSafety,
			Assumptions: []tcb.Entry{
				{Kind: tcb.KindAssumeRelContract, Symbol: "ext.Op", Detail: "2-trace"},
			},
		},
	}, []string{certPath})
	if err != nil {
		t.Fatalf("AssumeRelContract should be allowed in Rung123KSafety, got: %v", err)
	}

	// Trap #8: certificate referencing Rel.Assume1Contract inside a Rung123KSafety theorem must be rejected.
	badCert := kernel.Certificate{
		Version:    kernel.CertVersion,
		KernelHash: kernel.KernelHash(),
		Theorems: []kernel.TheoremCert{
			{
				Name: "VerifyNI",
				Prop: kernel.Pi("p", kernel.Const(opsem.ProgramType),
					kernel.Pi("P", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
						kernel.Pi("Q", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
							kernel.Arrow(
								kernel.App(kernel.App(kernel.App(kernel.Const(rel.Assume1Contract), kernel.Var(2)), kernel.Var(1)), kernel.Var(0)),
								kernel.App(kernel.App(kernel.App(kernel.Const(rel.Assume1Contract), kernel.Var(2)), kernel.Var(1)), kernel.Var(0)),
							),
						),
					),
				),
				Proof: kernel.Lam("p", kernel.Const(opsem.ProgramType),
					kernel.Lam("P", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
						kernel.Lam("Q", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
							kernel.Lam("h",
								kernel.App(kernel.App(kernel.App(kernel.Const(rel.Assume1Contract), kernel.Var(2)), kernel.Var(1)), kernel.Var(0)),
								kernel.Var(0),
							),
						),
					),
				),
			},
		},
	}
	badBytes, err := kernel.EncodeCert(badCert)
	if err != nil {
		t.Fatalf("EncodeCert bad: %v", err)
	}
	badPath := filepath.Join(t.TempDir(), "bad.vcert")
	if err := os.WriteFile(badPath, badBytes, 0o644); err != nil {
		t.Fatalf("WriteFile bad cert: %v", err)
	}
	// First confirm the bad cert is genuinely kernel-valid on its own so Trap #8 is what rejects it.
	if _, vErr := kernel.VerifyCert(env, badCert); vErr != nil {
		t.Fatalf("expected badCert to be kernel-valid (to prove Trap #8 rejects it): %v", vErr)
	}
	_, err = CheckCertificates(env, []SpecObligation{
		{Name: "VerifyNI", Class: Rung123KSafety},
	}, []string{badPath})
	var rpErr *RefinementParadoxError
	if !errors.As(err, &rpErr) {
		t.Fatalf("expected *RefinementParadoxError when cert theorem references Rel.Assume1Contract, got %T: %v", err, err)
	}

	// Trap #8: DeclDef alias hiding Rel.Assume1Contract must also be rejected.
	aliasCert := kernel.Certificate{
		Version:    kernel.CertVersion,
		KernelHash: kernel.KernelHash(),
		Decls: []kernel.Decl{
			{
				Kind: kernel.DeclDef,
				Name: "Hidden1C",
				Type: kernel.Arrow(kernel.Const(opsem.ProgramType),
					kernel.Arrow(kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
						kernel.Arrow(kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()), kernel.Prop()))),
				Val: kernel.Const(rel.Assume1Contract),
			},
		},
		Theorems: []kernel.TheoremCert{
			{
				Name: "VerifyNI",
				Prop: kernel.Pi("p", kernel.Const(opsem.ProgramType),
					kernel.Pi("P", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
						kernel.Pi("Q", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
							kernel.Arrow(
								kernel.App(kernel.App(kernel.App(kernel.Const("Hidden1C"), kernel.Var(2)), kernel.Var(1)), kernel.Var(0)),
								kernel.App(kernel.App(kernel.App(kernel.Const("Hidden1C"), kernel.Var(2)), kernel.Var(1)), kernel.Var(0)),
							),
						),
					),
				),
				Proof: kernel.Lam("p", kernel.Const(opsem.ProgramType),
					kernel.Lam("P", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
						kernel.Lam("Q", kernel.Arrow(kernel.Const(opsem.SysConfigType), kernel.Prop()),
							kernel.Lam("h",
								kernel.App(kernel.App(kernel.App(kernel.Const("Hidden1C"), kernel.Var(2)), kernel.Var(1)), kernel.Var(0)),
								kernel.Var(0),
							),
						),
					),
				),
			},
		},
	}
	aliasBytes, err := kernel.EncodeCert(aliasCert)
	if err != nil {
		t.Fatalf("EncodeCert alias: %v", err)
	}
	aliasPath := filepath.Join(t.TempDir(), "alias.vcert")
	if err := os.WriteFile(aliasPath, aliasBytes, 0o644); err != nil {
		t.Fatalf("WriteFile alias cert: %v", err)
	}
	_, err = CheckCertificates(env, []SpecObligation{
		{Name: "VerifyNI", Class: Rung123KSafety},
	}, []string{aliasPath})
	if !errors.As(err, &rpErr) {
		t.Fatalf("expected *RefinementParadoxError for DeclDef alias hiding Rel.Assume1Contract, got %T: %v", err, err)
	}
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
