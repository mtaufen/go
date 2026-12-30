// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package auto_test

import (
	"context"
	"fmt"
	"io"
	"os"
	"strings"
	"testing"

	"cmd/verify/internal/auto"
	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/opsem"
)

func TestSMTLIB2Emission(t *testing.T) {
	t.Run("EUF", func(t *testing.T) {
		natTy := kernel.Const(opsem.NatType)
		a := auto.EncodeNat(1)
		b := auto.EncodeNat(2)
		q := auto.SMTQuery{
			Kind: auto.SMTKindEUF,
			CC: &auto.CCGoal{
				Type:  natTy,
				Level: auto.LevelOne,
				Premises: []auto.EqPremise{
					{Name: "h0", Type: natTy, Level: auto.LevelOne, LHS: a, RHS: b, Proof: kernel.Var(0)},
				},
				LHS: b,
				RHS: a,
			},
			TermBindings: map[string]kernel.Term{
				"a": a,
				"b": b,
			},
		}
		script, err := auto.EmitSMTLIB2(q)
		if err != nil {
			t.Fatalf("EmitSMTLIB2 EUF: %v", err)
		}
		for _, want := range []string{
			"(set-option :produce-proofs true)",
			"(set-logic QF_UF)",
			"(declare-const a U)",
			"(declare-const b U)",
			"(= a b)",
			"(assert (not (= b a)))",
			"(check-sat)",
			"(get-proof)",
		} {
			if !strings.Contains(script, want) {
				t.Fatalf("EUF script missing %q:\n%s", want, script)
			}
		}
	})

	t.Run("SAT", func(t *testing.T) {
		q := auto.SMTQuery{
			Kind: auto.SMTKindSAT,
			CNF: &auto.CNFGoal{
				Atoms:   []kernel.Term{auto.MkTrue(), auto.MkFalse()},
				Clauses: [][]int{{1, 2}, {-1}, {-2}},
			},
			AtomNames: []string{"p", "q"},
		}
		script, err := auto.EmitSMTLIB2(q)
		if err != nil {
			t.Fatalf("EmitSMTLIB2 SAT: %v", err)
		}
		for _, want := range []string{
			"(declare-const p Bool)",
			"(declare-const q Bool)",
			"(or p q)",
			"(not p)",
			"(not q)",
		} {
			if !strings.Contains(script, want) {
				t.Fatalf("SAT script missing %q:\n%s", want, script)
			}
		}
	})

	t.Run("LIA", func(t *testing.T) {
		goal := auto.NatIneq{LHS: auto.VarExpr("i"), RHS: auto.VarExpr("cap"), Strict: true}
		q := auto.SMTQuery{
			Kind:    auto.SMTKindLIA,
			LIAVars: []string{"i", "n", "cap"},
			LIAPremises: []auto.NatIneq{
				{LHS: auto.VarExpr("i"), RHS: auto.VarExpr("n"), Strict: true},
				{LHS: auto.VarExpr("n"), RHS: auto.VarExpr("cap"), Strict: false},
			},
			LIAGoal: &goal,
		}
		script, err := auto.EmitSMTLIB2(q)
		if err != nil {
			t.Fatalf("EmitSMTLIB2 LIA: %v", err)
		}
		for _, want := range []string{
			"(set-logic QF_LIA)",
			"(declare-const i Int)",
			"(assert (>= i 0))",
			"(< i n)",
			"(<= n cap)",
			"(not (< i cap))",
		} {
			if !strings.Contains(script, want) {
				t.Fatalf("LIA script missing %q:\n%s", want, script)
			}
		}
	})
}

func TestAletheReplayEUF(t *testing.T) {
	env := mustDefaultEnv(t)

	// Open-telescope EUF:
	// ∀ (A : Type 0) (f : A -> A) (a b c : A), a = b -> c = b -> f a = f c
	// Binder layout (outer to inner):
	// A (#6), f (#5), a (#4), b (#3), c (#2), h1: a=b (#1), h2: c=b (#0)
	A := kernel.Var(6)
	f := kernel.Var(5)
	a, b, c := kernel.Var(4), kernel.Var(3), kernel.Var(2)
	h1, h2 := kernel.Var(1), kernel.Var(0)
	fa := kernel.App(f, a)
	fc := kernel.App(f, c)

	q := auto.SMTQuery{
		Kind: auto.SMTKindEUF,
		CC: &auto.CCGoal{
			Type:  A,
			Level: auto.LevelOne,
			Premises: []auto.EqPremise{
				{Name: "h1", Type: A, Level: auto.LevelOne, LHS: a, RHS: b, Proof: h1},
				{Name: "h2", Type: A, Level: auto.LevelOne, LHS: c, RHS: b, Proof: h2},
			},
			LHS: fa,
			RHS: fc,
			TermTypes: map[string]auto.TermType{
				auto.TermKey(f): {Type: kernel.Pi("_", A, auto.Shift(A, 1, 0)), Level: auto.LevelOne},
			},
		},
		TermBindings: map[string]kernel.Term{
			"f": f,
			"a": a,
			"b": b,
			"c": c,
		},
	}

	proofText := `
unsat
(assume h1 (= a b))
(assume h2 (= c b))
(assume hneg (not (= (f a) (f c))))
(step t1 (cl (= b c)) :rule symm :premises (h2))
(step t2 (cl (= a c)) :rule trans :premises (h1 t1))
(step t3 (cl (= (f a) (f c))) :rule cong :premises (t2))
(step t4 (cl) :rule resolution :premises (t3 hneg))
`
	bodyProof, err := auto.ReplayAletheProof(env, q, proofText)
	if err != nil {
		t.Fatalf("ReplayAletheProof EUF failed: %v", err)
	}

	prop := kernel.Pi("A", auto.Type0,
		kernel.Pi("f", kernel.Pi("_", kernel.Var(0), kernel.Var(1)),
			kernel.Pi("a", kernel.Var(1),
				kernel.Pi("b", kernel.Var(2),
					kernel.Pi("c", kernel.Var(3),
						kernel.Pi("h1", auto.MkEq(auto.LevelOne, kernel.Var(4), kernel.Var(2), kernel.Var(1)),
							kernel.Pi("h2", auto.MkEq(auto.LevelOne, kernel.Var(5), kernel.Var(1), kernel.Var(2)),
								auto.MkEq(auto.LevelOne, kernel.Var(6), kernel.App(kernel.Var(5), kernel.Var(4)), kernel.App(kernel.Var(5), kernel.Var(2))),
							),
						),
					),
				),
			),
		),
	)
	fullProof := kernel.Lam("A", auto.Type0,
		kernel.Lam("f", kernel.Pi("_", kernel.Var(0), kernel.Var(1)),
			kernel.Lam("a", kernel.Var(1),
				kernel.Lam("b", kernel.Var(2),
					kernel.Lam("c", kernel.Var(3),
						kernel.Lam("h1", auto.MkEq(auto.LevelOne, kernel.Var(4), kernel.Var(2), kernel.Var(1)),
							kernel.Lam("h2", auto.MkEq(auto.LevelOne, kernel.Var(5), kernel.Var(1), kernel.Var(2)),
								bodyProof,
							),
						),
					),
				),
			),
		),
	)

	thm, err := env.Clone().Prove("test.smt.euf", prop, fullProof)
	if err != nil {
		t.Fatalf("env.Prove EUF replayed proof failed: %v", err)
	}
	assertZeroUserAxioms(t, thm)
}

func TestAletheReplaySAT(t *testing.T) {
	env := mustDefaultEnv(t)

	// Closed propositional atoms using Nat equalities (zero axioms):
	natTy := kernel.Const(opsem.NatType)
	pAtom := auto.MkEq(auto.LevelOne, natTy, auto.EncodeNat(0), auto.EncodeNat(0))
	qAtom := auto.MkEq(auto.LevelOne, natTy, auto.EncodeNat(1), auto.EncodeNat(1))

	cnf := &auto.CNFGoal{
		Atoms:   []kernel.Term{pAtom, qAtom},
		Clauses: [][]int{{1, 2}, {-1, 2}, {1, -2}, {-1, -2}},
	}
	query := auto.SMTQuery{
		Kind:      auto.SMTKindSAT,
		CNF:       cnf,
		AtomNames: []string{"p", "q"},
	}

	proofText := `
(unsat
  (assume c0 (or p q))
  (assume c1 (or (not p) q))
  (assume c2 (or p (not q)))
  (assume c3 (or (not p) (not q)))
  (step t1 (cl q) :rule resolution :premises (c0 c1))
  (step t2 (cl (not q)) :rule th_resolution :premises (c2 c3))
  (step t3 (cl) :rule resolution :premises (t1 t2))
)
`
	pf, err := auto.ReplayAletheProof(env, query, proofText)
	if err != nil {
		t.Fatalf("ReplayAletheProof SAT failed: %v", err)
	}
	thm, err := env.Clone().Prove("test.smt.sat", auto.CNFGoalProp(*cnf), pf)
	if err != nil {
		t.Fatalf("env.Prove SAT replayed proof failed: %v", err)
	}
	assertZeroUserAxioms(t, thm)
}

func TestAletheReplayLIA(t *testing.T) {
	env := mustDefaultEnv(t)
	if err := auto.EnsureNatLIALemmasInEnv(env); err != nil {
		t.Fatalf("EnsureNatLIALemmasInEnv: %v", err)
	}

	// i < n /\ n <= cap -> i < cap
	goal := auto.NatIneq{LHS: auto.VarExpr("i"), RHS: auto.VarExpr("cap"), Strict: true}
	query := auto.SMTQuery{
		Kind:    auto.SMTKindLIA,
		LIAVars: []string{"i", "n", "cap"},
		LIAPremises: []auto.NatIneq{
			{LHS: auto.VarExpr("i"), RHS: auto.VarExpr("n"), Strict: true},
			{LHS: auto.VarExpr("n"), RHS: auto.VarExpr("cap"), Strict: false},
		},
		LIAGoal: &goal,
	}

	proofText := `
unsat
(assume h0 (< i n))
(assume h1 (<= n cap))
(assume hgoal (not (< i cap)))
(step t1 (cl) :rule la_generic :premises (h0 h1 hgoal) :args (1 1 1))
`
	pf, err := auto.ReplayAletheProof(env, query, proofText)
	if err != nil {
		t.Fatalf("ReplayAletheProof LIA failed: %v", err)
	}
	prop, _, err := auto.ProveNatLIA(env, query.LIAVars, query.LIAPremises, goal)
	if err != nil {
		t.Fatalf("ProveNatLIA prop: %v", err)
	}
	thm, err := env.Clone().Prove("test.smt.lia", prop, pf)
	if err != nil {
		t.Fatalf("env.Prove LIA replayed proof failed: %v", err)
	}
	assertZeroUserAxioms(t, thm)
}

func TestAletheRejectsForgedProofs(t *testing.T) {
	env := mustDefaultEnv(t)
	natTy := kernel.Const(opsem.NatType)
	zero := auto.EncodeNat(0)
	one := auto.EncodeNat(1)

	t.Run("ForgedEUFRefl", func(t *testing.T) {
		q := auto.SMTQuery{
			Kind: auto.SMTKindEUF,
			CC: &auto.CCGoal{
				Type:  natTy,
				Level: auto.LevelOne,
				LHS:   zero,
				RHS:   one,
			},
			TermBindings: map[string]kernel.Term{"z": zero, "o": one},
		}
		forged := `
unsat
(step t1 (cl (= z o)) :rule refl)
`
		if _, err := auto.ReplayAletheProof(env, q, forged); err == nil {
			t.Fatalf("expected forged refl proof to be rejected, but it succeeded")
		}
	})

	t.Run("ForgedEUFAssume", func(t *testing.T) {
		q := auto.SMTQuery{
			Kind: auto.SMTKindEUF,
			CC: &auto.CCGoal{
				Type:  natTy,
				Level: auto.LevelOne,
				LHS:   zero,
				RHS:   one,
			},
			TermBindings: map[string]kernel.Term{"z": zero, "o": one},
		}
		forged := `
unsat
(assume hfake (= z o))
`
		if _, err := auto.ReplayAletheProof(env, q, forged); err == nil {
			t.Fatalf("expected forged unverified assume to be rejected, but it succeeded")
		}
	})

	t.Run("ForgedSATResolution", func(t *testing.T) {
		pAtom := auto.MkEq(auto.LevelOne, natTy, zero, zero)
		qAtom := auto.MkEq(auto.LevelOne, natTy, one, one)
		q := auto.SMTQuery{
			Kind: auto.SMTKindSAT,
			CNF: &auto.CNFGoal{
				Atoms:   []kernel.Term{pAtom, qAtom},
				Clauses: [][]int{{1}, {2}}, // SAT!
			},
			AtomNames: []string{"p", "q"},
		}
		forged := `
unsat
(assume c0 p)
(assume c1 q)
(step t1 (cl) :rule resolution :premises (c0 c1))
`
		if _, err := auto.ReplayAletheProof(env, q, forged); err == nil {
			t.Fatalf("expected forged SAT resolution to be rejected, but it succeeded")
		}
	})

	t.Run("ForgedLIAFarkasMultipliers", func(t *testing.T) {
		goal := auto.NatIneq{LHS: auto.VarExpr("a"), RHS: auto.VarExpr("b"), Strict: true}
		q := auto.SMTQuery{
			Kind:    auto.SMTKindLIA,
			LIAVars: []string{"a", "b"},
			LIAPremises: []auto.NatIneq{
				{LHS: auto.VarExpr("a"), RHS: auto.VarExpr("b"), Strict: false}, // a <= b does NOT imply a < b!
			},
			LIAGoal: &goal,
		}
		forged := `
unsat
(assume h0 (<= a b))
(assume hgoal (not (< a b)))
(step t1 (cl) :rule farkas :premises (h0 hgoal) :args (1 1))
`
		if _, err := auto.ReplayAletheProof(env, q, forged); err == nil {
			t.Fatalf("expected forged Farkas multipliers to be rejected, but it succeeded")
		}
	})

	t.Run("WrongLIAFarkasMultipliersOnValidGoal", func(t *testing.T) {
		// Even when the goal IS valid, wrong multipliers from the untrusted solver MUST be rejected!
		goal := auto.NatIneq{LHS: auto.VarExpr("i"), RHS: auto.VarExpr("cap"), Strict: true}
		q := auto.SMTQuery{
			Kind:    auto.SMTKindLIA,
			LIAVars: []string{"i", "n", "cap"},
			LIAPremises: []auto.NatIneq{
				{LHS: auto.VarExpr("i"), RHS: auto.VarExpr("n"), Strict: true},
				{LHS: auto.VarExpr("n"), RHS: auto.VarExpr("cap"), Strict: false},
			},
			LIAGoal: &goal,
		}
		wrongMults := `
unsat
(assume h0 (< i n))
(assume h1 (<= n cap))
(assume hgoal (not (< i cap)))
(step t1 (cl) :rule farkas :premises (h0 h1 hgoal) :args (1 0 1))
`
		if _, err := auto.ReplayAletheProof(env, q, wrongMults); err == nil {
			t.Fatalf("expected wrong Farkas multipliers to be rejected, but it succeeded")
		}
	})
}

func TestRunExternalSMTSubprocess(t *testing.T) {
	env := mustDefaultEnv(t)
	if err := auto.EnsureNatLIALemmasInEnv(env); err != nil {
		t.Fatalf("EnsureNatLIALemmasInEnv: %v", err)
	}
	exe, err := os.Executable()
	if err != nil {
		t.Fatalf("os.Executable: %v", err)
	}

	goal := auto.NatIneq{LHS: auto.VarExpr("i"), RHS: auto.VarExpr("cap"), Strict: true}
	liaQuery := auto.SMTQuery{
		Kind:    auto.SMTKindLIA,
		LIAVars: []string{"i", "n", "cap"},
		LIAPremises: []auto.NatIneq{
			{LHS: auto.VarExpr("i"), RHS: auto.VarExpr("n"), Strict: true},
			{LHS: auto.VarExpr("n"), RHS: auto.VarExpr("cap"), Strict: false},
		},
		LIAGoal: &goal,
		Env:     env,
	}

	t.Run("ValidExternalSolverLIA", func(t *testing.T) {
		t.Setenv("GO_VERIFY_SMT_HELPER_MODE", "valid_lia")
		proofText, err := auto.RunExternalSMT(
			context.Background(),
			exe,
			[]string{"-test.run=^TestHelperProcess$"},
			liaQuery,
		)
		if err != nil {
			t.Fatalf("RunExternalSMT valid LIA failed: %v", err)
		}
		if !strings.Contains(proofText, "la_generic") {
			t.Fatalf("unexpected proof text: %s", proofText)
		}
		pf, err := auto.ProveWithExternalSMT(
			context.Background(),
			env,
			exe,
			[]string{"-test.run=^TestHelperProcess$"},
			liaQuery,
		)
		if err != nil {
			t.Fatalf("ProveWithExternalSMT valid LIA failed: %v", err)
		}
		prop, _, err := auto.ProveNatLIA(env, liaQuery.LIAVars, liaQuery.LIAPremises, goal)
		if err != nil {
			t.Fatalf("ProveNatLIA: %v", err)
		}
		thm, err := env.Clone().Prove("test.smt.subproc.lia", prop, pf)
		if err != nil {
			t.Fatalf("env.Prove subprocess LIA failed: %v", err)
		}
		assertZeroUserAxioms(t, thm)
	})

	t.Run("ForgedExternalSolverRejected", func(t *testing.T) {
		t.Setenv("GO_VERIFY_SMT_HELPER_MODE", "forged_lia")
		if _, err := auto.RunExternalSMT(
			context.Background(),
			exe,
			[]string{"-test.run=^TestHelperProcess$"},
			liaQuery,
		); err == nil {
			t.Fatalf("expected forged external solver proof to be rejected, got nil")
		}
	})

	t.Run("BareUnsatWithoutProofRejected", func(t *testing.T) {
		t.Setenv("GO_VERIFY_SMT_HELPER_MODE", "bare_unsat")
		if _, err := auto.RunExternalSMT(
			context.Background(),
			exe,
			[]string{"-test.run=^TestHelperProcess$"},
			liaQuery,
		); err == nil {
			t.Fatalf("expected bare unsat without proof to be rejected, got nil")
		}
	})
}

// TestHelperProcess is invoked as a mock external SMT solver subprocess by
// TestRunExternalSMTSubprocess (standard Go TestHelperProcess pattern).
func TestHelperProcess(t *testing.T) {
	mode := os.Getenv("GO_VERIFY_SMT_HELPER_MODE")
	if mode == "" {
		return
	}
	// Drain stdin (the SMT-LIB2 script) so the parent's write completes cleanly.
	script, err := io.ReadAll(os.Stdin)
	if err != nil {
		fmt.Fprintf(os.Stderr, "read stdin: %v\n", err)
		os.Exit(2)
	}
	if !strings.Contains(string(script), "(check-sat)") {
		fmt.Fprintf(os.Stderr, "missing (check-sat) in SMT-LIB2 input\n")
		os.Exit(2)
	}

	switch mode {
	case "valid_lia":
		fmt.Print(`unsat
(assume h0 (< i n))
(assume h1 (<= n cap))
(assume hgoal (not (< i cap)))
(step t1 (cl) :rule la_generic :premises (h0 h1 hgoal) :args (1 1 1))
`)
	case "forged_lia":
		fmt.Print(`unsat
(assume h0 (< i n))
(assume h1 (<= n cap))
(assume hgoal (not (< i cap)))
(step t1 (cl) :rule la_generic :premises (h0 h1 hgoal) :args (0 1 1))
`)
	case "bare_unsat":
		fmt.Print("unsat\n")
	default:
		fmt.Fprintf(os.Stderr, "unknown helper mode %q\n", mode)
		os.Exit(2)
	}
	os.Exit(0)
}
