// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package auto

import (
	"errors"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"time"

	"cmd/verify/internal/coreir"
	"cmd/verify/internal/elab"
	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/csl"
	"cmd/verify/internal/logic/opsem"
	"cmd/verify/internal/tcb"
)

func TestCSLFrameInference(t *testing.T) {
	env, err := elab.DefaultLogicEnv()
	if err != nil {
		t.Fatalf("DefaultLogicEnv: %v", err)
	}
	if err := EnsureCSLFrameLemmasInEnv(env); err != nil {
		t.Fatalf("EnsureCSLFrameLemmasInEnv: %v", err)
	}

	natLit := func(n int) kernel.Term { return EncodeNat(n) }
	valBool := func(b bool) kernel.Term {
		if b {
			return kernel.App(kernel.Const(opsem.ValBool), kernel.Const(opsem.BoolTrue))
		}
		return kernel.App(kernel.Const(opsem.ValBool), kernel.Const(opsem.BoolFalse))
	}
	ptsTo := func(addr int, v kernel.Term) kernel.Term {
		return Apps(kernel.Const(csl.PtsTo), natLit(addr), v)
	}

	p := ptsTo(1, valBool(true))
	q := ptsTo(2, valBool(false))
	r := ptsTo(3, valBool(true))

	t.Run("PermuteThreeAtoms_PQR_to_Q_PR", func(t *testing.T) {
		frame, prop, proof, err := InferCSLFrame(env, []kernel.Term{p, q, r}, []kernel.Term{q})
		if err != nil {
			t.Fatalf("InferCSLFrame: %v", err)
		}
		if len(frame) != 2 || !kernel.TermsAlphaEq(frame[0], p) || !kernel.TermsAlphaEq(frame[1], r) {
			t.Fatalf("unexpected frame: %v", frame)
		}
		thm, err := env.Prove("test.csl.pqr", prop, proof)
		if err != nil {
			t.Fatalf("env.Prove: %v", err)
		}
		if len(thm.UserAxioms()) != 0 {
			t.Fatalf("expected 0 user axioms, got %v", thm.UserAxioms())
		}
	})

	t.Run("SwapPtsToWithEmp", func(t *testing.T) {
		emp := kernel.Const(csl.Emp)
		pre := []kernel.Term{Apps(kernel.Const(csl.Sep), p, q), emp}
		want := []kernel.Term{q, p}
		frame, prop, proof, err := InferCSLFrame(env, pre, want)
		if err != nil {
			t.Fatalf("InferCSLFrame: %v", err)
		}
		if len(frame) != 0 {
			t.Fatalf("expected empty frame, got %v", frame)
		}
		thm, err := env.Prove("test.csl.swap_emp", prop, proof)
		if err != nil {
			t.Fatalf("env.Prove: %v", err)
		}
		if len(thm.UserAxioms()) != 0 {
			t.Fatalf("expected 0 user axioms, got %v", thm.UserAxioms())
		}
	})

	t.Run("RejectsMissingResource", func(t *testing.T) {
		_, _, _, err := InferCSLFrame(env, []kernel.Term{p}, []kernel.Term{p, q})
		if err == nil {
			t.Fatalf("expected error for missing resource Q, got nil")
		}
		if !strings.Contains(err.Error(), "missing resource") {
			t.Fatalf("expected missing resource message, got: %v", err)
		}
	})
}

// --- Helpers for constructing realistic Core Go IR programs ---

func testVCall(method string, args ...coreir.Expr) coreir.Expr {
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

func testRunCall(method string, args ...coreir.Expr) coreir.Stmt {
	ex := coreir.Expr{
		Kind:      coreir.ExprCall,
		CallKind:  coreir.CallDirect,
		CalleeSym: "github.com/mtaufen/go-verify.(*Run)." + method,
		Fun: &coreir.Expr{
			Kind: coreir.ExprSelector,
			X:    &coreir.Expr{Kind: coreir.ExprIdent, Name: "r"},
			Sel:  method,
		},
		Args: args,
	}
	return coreir.Stmt{Kind: coreir.StmtExpr, Expr: &ex}
}

func testPkgCall(sym string, args ...coreir.Expr) coreir.Expr {
	return coreir.Expr{
		Kind:      coreir.ExprCall,
		CallKind:  coreir.CallDirect,
		CalleeSym: "github.com/mtaufen/go-verify." + sym,
		Args:      args,
	}
}

func testClosure(sym string) coreir.Expr {
	return coreir.Expr{
		Kind:    coreir.ExprClosure,
		FuncSym: sym,
	}
}

func testVParams() []coreir.Var {
	return []coreir.Var{
		{Name: "v", Type: coreir.Type{Kind: coreir.TypePtr, Elem: &coreir.Type{Kind: coreir.TypeNamed, Sym: "github.com/mtaufen/go-verify.V"}}},
	}
}

func testRunParams() []coreir.Var {
	return []coreir.Var{
		{Name: "r", Type: coreir.Type{Kind: coreir.TypePtr, Elem: &coreir.Type{Kind: coreir.TypeNamed, Sym: "github.com/mtaufen/go-verify.Run"}}},
	}
}

func testIntType() coreir.Type  { return coreir.Type{Kind: coreir.TypeInt64, Bits: 64, Signed: true} }
func testBoolType() coreir.Type { return coreir.Type{Kind: coreir.TypeBool} }

func testIntLit(n int64) coreir.Expr {
	return coreir.Expr{
		Kind: coreir.ExprLit,
		Lit:  &coreir.LitVal{Kind: coreir.LitInt, Exact: strconv.FormatInt(n, 10)},
		Type: testIntType(),
	}
}

func testBoolLit(b bool) coreir.Expr {
	return coreir.Expr{
		Kind: coreir.ExprLit,
		Lit:  &coreir.LitVal{Kind: coreir.LitBool, Bool: b},
		Type: testBoolType(),
	}
}

func testIdent(name string, ty coreir.Type) coreir.Expr {
	return coreir.Expr{Kind: coreir.ExprIdent, Name: name, Type: ty}
}

func testBin(op string, x, y coreir.Expr, ty coreir.Type) coreir.Expr {
	return coreir.Expr{Kind: coreir.ExprBinary, Op: op, X: &x, Y: &y, Type: ty}
}

func testStmtExpr(ex coreir.Expr) coreir.Stmt {
	return coreir.Stmt{Kind: coreir.StmtExpr, Expr: &ex}
}

func testStmtDecl(name string, ty coreir.Type, init *coreir.Expr) coreir.Stmt {
	v := coreir.Var{Name: name, Type: ty}
	return coreir.Stmt{Kind: coreir.StmtDecl, Var: &v, Value: init}
}

func testStmtAssign(lhs, rhs coreir.Expr) coreir.Stmt {
	return coreir.Stmt{Kind: coreir.StmtAssign, Lhs: []coreir.Expr{lhs}, Rhs: []coreir.Expr{rhs}}
}

func testCheckCertViaElab(t *testing.T, env *kernel.Env, specs []elab.SpecObligation, cert *kernel.Certificate) {
	t.Helper()
	// Confirm 0 DeclAxioms directly on the certificate.
	for _, d := range cert.Decls {
		if d.Kind == kernel.DeclAxiom {
			t.Fatalf("certificate contains forbidden DeclAxiom %q", d.Name)
		}
	}
	raw, err := kernel.EncodeCert(*cert)
	if err != nil {
		t.Fatalf("EncodeCert: %v", err)
	}
	certPath := filepath.Join(t.TempDir(), "auto.vcert")
	if err := os.WriteFile(certPath, raw, 0o600); err != nil {
		t.Fatalf("WriteFile: %v", err)
	}
	proved, err := elab.CheckCertificates(env, specs, []string{certPath})
	if err != nil {
		t.Fatalf("elab.CheckCertificates failed: %v", err)
	}
	if len(proved) != len(specs) {
		t.Fatalf("elab.CheckCertificates proved %d obligations, want %d", len(proved), len(specs))
	}
	for _, th := range proved {
		if len(th.UserAxioms()) != 0 {
			t.Fatalf("proved theorem %q depends on user axioms: %v", th.Name(), th.UserAxioms())
		}
	}
}

func TestAutoSynthesizeZeroManualProof(t *testing.T) {
	env, err := elab.DefaultLogicEnv()
	if err != nil {
		t.Fatalf("DefaultLogicEnv: %v", err)
	}

	t.Run("SafetyArithmeticLoop", func(t *testing.T) {
		// sum := 0; i := 0; for i < 4 { sum = sum + i; i = i + 1 }; r.Assert(sum == 6)
		initZero := testIntLit(0)
		cond := testBin("<", testIdent("i", testIntType()), testIntLit(4), testBoolType())
		prog := &coreir.Program{
			PkgPath: "example.com/autosafe",
			PtrSize: 8,
			Funcs: map[string]*coreir.Func{
				"example.com/autosafe.VerifySumLoop": {
					Sym:    "example.com/autosafe.VerifySumLoop",
					Name:   "VerifySumLoop",
					Params: testVParams(),
					Body: []coreir.Stmt{
						testStmtExpr(testVCall("Safety", testPkgCall("Sequential"), testClosure("example.com/autosafe.VerifySumLoop$1"))),
					},
				},
				"example.com/autosafe.VerifySumLoop$1": {
					Sym:    "example.com/autosafe.VerifySumLoop$1",
					Name:   "VerifySumLoop$1",
					Params: testRunParams(),
					Body: []coreir.Stmt{
						testStmtDecl("sum", testIntType(), &initZero),
						testStmtDecl("i", testIntType(), &initZero),
						{
							Kind: coreir.StmtFor,
							Cond: &cond,
							Body: []coreir.Stmt{
								testStmtAssign(
									testIdent("sum", testIntType()),
									testBin("+", testIdent("sum", testIntType()), testIdent("i", testIntType()), testIntType()),
								),
								testStmtAssign(
									testIdent("i", testIntType()),
									testBin("+", testIdent("i", testIntType()), testIntLit(1), testIntType()),
								),
							},
						},
						testRunCall("Assert", testBin("==", testIdent("sum", testIntType()), testIntLit(6), testBoolType())),
					},
				},
			},
		}

		_, specs, err := elab.ElaborateProgram(prog, nil)
		if err != nil {
			t.Fatalf("ElaborateProgram: %v", err)
		}
		if len(specs) != 1 || specs[0].Class != elab.Rung123Safety {
			t.Fatalf("unexpected specs: %+v", specs)
		}

		res, err := ProveObligations(env, prog, specs, Options{Timeout: 30 * time.Second, MaxSteps: 256})
		if err != nil {
			t.Fatalf("ProveObligations: %v (statuses=%+v)", err, res)
		}
		if res.Cert == nil || len(res.Statuses) != 1 || !res.Statuses[0].Proved {
			t.Fatalf("expected proved result, got %+v", res)
		}
		testCheckCertViaElab(t, env, specs, res.Cert)
	})

	t.Run("TwoSafetyNonInterference", func(t *testing.T) {
		// NonInterference workload emitting a public observation via r.Observe.
		initPub := testIntLit(42)
		prog := &coreir.Program{
			PkgPath: "example.com/autoni",
			PtrSize: 8,
			Funcs: map[string]*coreir.Func{
				"example.com/autoni.VerifyTenantNI": {
					Sym:    "example.com/autoni.VerifyTenantNI",
					Name:   "VerifyTenantNI",
					Params: testVParams(),
					Body: []coreir.Stmt{
						testStmtExpr(testVCall("NonInterference", testPkgCall("Sequential"), testClosure("example.com/autoni.VerifyTenantNI$1"))),
					},
				},
				"example.com/autoni.VerifyTenantNI$1": {
					Sym:    "example.com/autoni.VerifyTenantNI$1",
					Name:   "VerifyTenantNI$1",
					Params: testRunParams(),
					Body: []coreir.Stmt{
						testStmtDecl("pub", testIntType(), &initPub),
						testRunCall("Observe", testIdent("pub", testIntType())),
					},
				},
			},
		}

		_, specs, err := elab.ElaborateProgram(prog, nil)
		if err != nil {
			t.Fatalf("ElaborateProgram: %v", err)
		}
		if len(specs) != 1 || specs[0].Class != elab.Rung123KSafety {
			t.Fatalf("unexpected specs: %+v", specs)
		}

		res, err := ProveObligations(env, prog, specs, Options{Timeout: 30 * time.Second, MaxSteps: 256})
		if err != nil {
			t.Fatalf("ProveObligations: %v", err)
		}
		if res.Cert == nil || !res.Statuses[0].Proved {
			t.Fatalf("expected proved result, got %+v", res)
		}
		testCheckCertViaElab(t, env, specs, res.Cert)
	})

	t.Run("Refinement", func(t *testing.T) {
		// impl computes 2 + 3 in a helper function and observes 5; model observes 5 directly.
		initA := testIntLit(2)
		initB := testIntLit(3)
		prog := &coreir.Program{
			PkgPath: "example.com/autoref",
			PtrSize: 8,
			Funcs: map[string]*coreir.Func{
				"example.com/autoref.addTwo": {
					Sym:  "example.com/autoref.addTwo",
					Name: "addTwo",
					Params: []coreir.Var{
						{Name: "a", Type: testIntType()},
						{Name: "b", Type: testIntType()},
					},
					Results: []coreir.Var{{Name: "", Type: testIntType()}},
					Body: []coreir.Stmt{
						{
							Kind:    coreir.StmtReturn,
							Results: []coreir.Expr{testBin("+", testIdent("a", testIntType()), testIdent("b", testIntType()), testIntType())},
						},
					},
				},
				"example.com/autoref.VerifyAddRefines": {
					Sym:    "example.com/autoref.VerifyAddRefines",
					Name:   "VerifyAddRefines",
					Params: testVParams(),
					Body: []coreir.Stmt{
						testStmtExpr(testVCall("Refines",
							testPkgCall("Sequential"),
							testClosure("example.com/autoref.VerifyAddRefines$impl"),
							testClosure("example.com/autoref.VerifyAddRefines$model"),
						)),
					},
				},
				"example.com/autoref.VerifyAddRefines$impl": {
					Sym:    "example.com/autoref.VerifyAddRefines$impl",
					Name:   "VerifyAddRefines$impl",
					Params: testRunParams(),
					Body: []coreir.Stmt{
						testStmtDecl("x", testIntType(), &initA),
						testStmtDecl("y", testIntType(), &initB),
						testStmtDecl("res", testIntType(), nil),
						testStmtAssign(
							testIdent("res", testIntType()),
							coreir.Expr{
								Kind:      coreir.ExprCall,
								CallKind:  coreir.CallDirect,
								CalleeSym: "example.com/autoref.addTwo",
								Args:      []coreir.Expr{testIdent("x", testIntType()), testIdent("y", testIntType())},
								Type:      testIntType(),
							},
						),
						testRunCall("Observe", testIdent("res", testIntType())),
					},
				},
				"example.com/autoref.VerifyAddRefines$model": {
					Sym:    "example.com/autoref.VerifyAddRefines$model",
					Name:   "VerifyAddRefines$model",
					Params: testRunParams(),
					Body: []coreir.Stmt{
						testRunCall("Observe", testIntLit(5)),
					},
				},
			},
		}

		_, specs, err := elab.ElaborateProgram(prog, nil)
		if err != nil {
			t.Fatalf("ElaborateProgram: %v", err)
		}
		if len(specs) != 1 || specs[0].Class != elab.Rung3HyperRefines {
			t.Fatalf("unexpected specs: %+v", specs)
		}

		res, err := ProveObligations(env, prog, specs, Options{Timeout: 30 * time.Second, MaxSteps: 256})
		if err != nil {
			t.Fatalf("ProveObligations: %v", err)
		}
		if res.Cert == nil || !res.Statuses[0].Proved {
			t.Fatalf("expected proved result, got %+v", res)
		}
		testCheckCertViaElab(t, env, specs, res.Cert)
	})

	t.Run("Liveness", func(t *testing.T) {
		// Eventually under WeakFair (Sequential): bounded loop terminates cleanly.
		initZero := testIntLit(0)
		cond := testBin("<", testIdent("n", testIntType()), testIntLit(3), testBoolType())
		prog := &coreir.Program{
			PkgPath: "example.com/autolive",
			PtrSize: 8,
			Funcs: map[string]*coreir.Func{
				"example.com/autolive.VerifyTerminates": {
					Sym:    "example.com/autolive.VerifyTerminates",
					Name:   "VerifyTerminates",
					Params: testVParams(),
					Body: []coreir.Stmt{
						testStmtExpr(testVCall("Eventually", testPkgCall("Sequential"), testClosure("example.com/autolive.VerifyTerminates$1"))),
					},
				},
				"example.com/autolive.VerifyTerminates$1": {
					Sym:    "example.com/autolive.VerifyTerminates$1",
					Name:   "VerifyTerminates$1",
					Params: testRunParams(),
					Body: []coreir.Stmt{
						testStmtDecl("n", testIntType(), &initZero),
						{
							Kind: coreir.StmtFor,
							Cond: &cond,
							Body: []coreir.Stmt{
								testStmtAssign(
									testIdent("n", testIntType()),
									testBin("+", testIdent("n", testIntType()), testIntLit(1), testIntType()),
								),
							},
						},
					},
				},
			},
		}

		_, specs, err := elab.ElaborateProgram(prog, nil)
		if err != nil {
			t.Fatalf("ElaborateProgram: %v", err)
		}
		if len(specs) != 1 || specs[0].Class != elab.Rung3Liveness {
			t.Fatalf("unexpected specs: %+v", specs)
		}

		res, err := ProveObligations(env, prog, specs, Options{Timeout: 30 * time.Second, MaxSteps: 256})
		if err != nil {
			t.Fatalf("ProveObligations: %v", err)
		}
		if res.Cert == nil || !res.Statuses[0].Proved {
			t.Fatalf("expected proved result, got %+v", res)
		}
		testCheckCertViaElab(t, env, specs, res.Cert)
	})
}

func TestAutoRejectsBuggyPrograms(t *testing.T) {
	env, err := elab.DefaultLogicEnv()
	if err != nil {
		t.Fatalf("DefaultLogicEnv: %v", err)
	}

	t.Run("FailingAssert", func(t *testing.T) {
		prog := &coreir.Program{
			PkgPath: "example.com/bugassert",
			PtrSize: 8,
			Funcs: map[string]*coreir.Func{
				"example.com/bugassert.VerifyBadAssert": {
					Sym:    "example.com/bugassert.VerifyBadAssert",
					Name:   "VerifyBadAssert",
					Params: testVParams(),
					Body: []coreir.Stmt{
						testStmtExpr(testVCall("Safety", testPkgCall("Sequential"), testClosure("example.com/bugassert.VerifyBadAssert$1"))),
					},
				},
				"example.com/bugassert.VerifyBadAssert$1": {
					Sym:    "example.com/bugassert.VerifyBadAssert$1",
					Name:   "VerifyBadAssert$1",
					Params: testRunParams(),
					Body: []coreir.Stmt{
						testRunCall("Assert", testBoolLit(false)),
					},
				},
			},
		}
		_, specs, err := elab.ElaborateProgram(prog, nil)
		if err != nil {
			t.Fatalf("ElaborateProgram: %v", err)
		}
		res, err := ProveObligations(env, prog, specs, Options{MaxSteps: 64})
		if err == nil {
			t.Fatalf("expected ProveObligations to fail on false assertion, got nil")
		}
		if res == nil || res.Cert != nil {
			t.Fatalf("buggy program must never produce a certificate, got %+v", res)
		}
		if len(res.Statuses) != 1 || res.Statuses[0].Proved || len(res.Statuses[0].FailingVCs) == 0 {
			t.Fatalf("expected structured FailingVCs, got %+v", res.Statuses)
		}
	})

	t.Run("ExplicitPanic", func(t *testing.T) {
		panicVal := testIntLit(1)
		prog := &coreir.Program{
			PkgPath: "example.com/bugpanic",
			PtrSize: 8,
			Funcs: map[string]*coreir.Func{
				"example.com/bugpanic.VerifyPanic": {
					Sym:    "example.com/bugpanic.VerifyPanic",
					Name:   "VerifyPanic",
					Params: testVParams(),
					Body: []coreir.Stmt{
						testStmtExpr(testVCall("Safety", testPkgCall("Sequential"), testClosure("example.com/bugpanic.VerifyPanic$1"))),
					},
				},
				"example.com/bugpanic.VerifyPanic$1": {
					Sym:    "example.com/bugpanic.VerifyPanic$1",
					Name:   "VerifyPanic$1",
					Params: testRunParams(),
					Body: []coreir.Stmt{
						{Kind: coreir.StmtPanic, Value: &panicVal},
					},
				},
			},
		}
		_, specs, err := elab.ElaborateProgram(prog, nil)
		if err != nil {
			t.Fatalf("ElaborateProgram: %v", err)
		}
		res, err := ProveObligations(env, prog, specs, Options{MaxSteps: 64})
		if err == nil {
			t.Fatalf("expected ProveObligations to fail on panic, got nil")
		}
		if res == nil || res.Cert != nil {
			t.Fatalf("panicking program must never produce a certificate")
		}
		if len(res.Statuses) != 1 || res.Statuses[0].Proved || len(res.Statuses[0].FailingVCs) == 0 {
			t.Fatalf("expected structured FailingVCs, got %+v", res.Statuses)
		}
	})

	t.Run("RefinementMismatch", func(t *testing.T) {
		prog := &coreir.Program{
			PkgPath: "example.com/bugref",
			PtrSize: 8,
			Funcs: map[string]*coreir.Func{
				"example.com/bugref.VerifyBadRefines": {
					Sym:    "example.com/bugref.VerifyBadRefines",
					Name:   "VerifyBadRefines",
					Params: testVParams(),
					Body: []coreir.Stmt{
						testStmtExpr(testVCall("Refines",
							testPkgCall("Sequential"),
							testClosure("example.com/bugref.VerifyBadRefines$impl"),
							testClosure("example.com/bugref.VerifyBadRefines$model"),
						)),
					},
				},
				"example.com/bugref.VerifyBadRefines$impl": {
					Sym:    "example.com/bugref.VerifyBadRefines$impl",
					Name:   "VerifyBadRefines$impl",
					Params: testRunParams(),
					Body: []coreir.Stmt{
						testRunCall("Observe", testIntLit(1)),
					},
				},
				"example.com/bugref.VerifyBadRefines$model": {
					Sym:    "example.com/bugref.VerifyBadRefines$model",
					Name:   "VerifyBadRefines$model",
					Params: testRunParams(),
					Body: []coreir.Stmt{
						testRunCall("Observe", testIntLit(2)),
					},
				},
			},
		}
		_, specs, err := elab.ElaborateProgram(prog, nil)
		if err != nil {
			t.Fatalf("ElaborateProgram: %v", err)
		}
		res, err := ProveObligations(env, prog, specs, Options{MaxSteps: 64})
		if err == nil {
			t.Fatalf("expected ProveObligations to reject refinement mismatch")
		}
		if res == nil || res.Cert != nil {
			t.Fatalf("mismatched refinement must never produce a certificate")
		}
		if len(res.Statuses) != 1 || res.Statuses[0].Proved || len(res.Statuses[0].FailingVCs) == 0 {
			t.Fatalf("expected structured FailingVCs, got %+v", res.Statuses)
		}
	})

	t.Run("Trap8AssumeContractRejected", func(t *testing.T) {
		prog := &coreir.Program{
			PkgPath: "example.com/bugtrap8",
			PtrSize: 8,
			Funcs: map[string]*coreir.Func{
				"example.com/bugtrap8.VerifyTrap8": {
					Sym:    "example.com/bugtrap8.VerifyTrap8",
					Name:   "VerifyTrap8",
					Params: testVParams(),
					Body: []coreir.Stmt{
						testStmtExpr(testVCall("NonInterference", testPkgCall("Sequential"), testClosure("example.com/bugtrap8.VerifyTrap8$1"))),
					},
				},
				"example.com/bugtrap8.VerifyTrap8$1": {
					Sym:    "example.com/bugtrap8.VerifyTrap8$1",
					Name:   "VerifyTrap8$1",
					Params: testRunParams(),
					Body:   nil,
				},
			},
		}
		_, specs, err := elab.ElaborateProgram(prog, nil)
		if err != nil {
			t.Fatalf("ElaborateProgram: %v", err)
		}
		// Attach a forbidden 1-trace AssumeContract to the 2-safety obligation.
		specs[0].Assumptions = append(specs[0].Assumptions, tcb.Entry{
			Kind:   tcb.KindAssumeContract,
			Symbol: "ext/crypto.Rand",
		})
		res, err := ProveObligations(env, prog, specs, Options{MaxSteps: 64})
		var rpe *elab.RefinementParadoxError
		if !errors.As(err, &rpe) {
			t.Fatalf("expected *elab.RefinementParadoxError, got %v", err)
		}
		if res == nil || res.Cert != nil {
			t.Fatalf("Trap #8 violation must never produce a certificate")
		}
		if len(res.Statuses) != 1 || res.Statuses[0].Proved {
			t.Fatalf("expected Proved=false, got %+v", res.Statuses)
		}
	})
}
