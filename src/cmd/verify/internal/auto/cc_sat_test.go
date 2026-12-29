// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package auto_test

import (
	"fmt"
	"slices"
	"testing"

	"cmd/verify/internal/auto"
	"cmd/verify/internal/elab"
	"cmd/verify/internal/kernel"
)

func mustDefaultEnv(t *testing.T) *kernel.Env {
	t.Helper()
	env, err := elab.DefaultLogicEnv()
	if err != nil {
		t.Fatalf("elab.DefaultLogicEnv: %v", err)
	}
	return env
}

func assertZeroUserAxioms(t *testing.T, thm kernel.Theorem) {
	t.Helper()
	if u := thm.UserAxioms(); len(u) != 0 {
		t.Fatalf("theorem %s unexpectedly uses user axioms: %v", thm.Name(), u)
	}
	allowed := map[string]bool{
		"propext":          true,
		"Quot.sound":       true,
		"Classical.choice": true,
	}
	for _, ax := range thm.Axioms() {
		if !allowed[ax] {
			t.Fatalf("theorem %s unexpectedly uses non-foundation axiom %q (all=%v)", thm.Name(), ax, thm.Axioms())
		}
	}
}

func TestClassicalEMKernelChecked(t *testing.T) {
	env := mustDefaultEnv(t)

	// 1. Direct verification via ProveClassicalEM + env.Prove.
	prop, proof, err := auto.ProveClassicalEM(env)
	if err != nil {
		t.Fatalf("ProveClassicalEM: %v", err)
	}
	thm, err := env.Prove("Classical.em", prop, proof)
	if err != nil {
		t.Fatalf("kernel failed to verify Classical.em: %v", err)
	}
	assertZeroUserAxioms(t, thm)
	t.Logf("Classical.em verified! foundations=%v", thm.FoundationAxioms())

	// 2. Self-contained certificate round-trip (EncodeCert -> DecodeCert -> VerifyCert)
	// against a fresh untouched DefaultLogicEnv with zero DeclAxioms.
	freshEnv := mustDefaultEnv(t)
	cb := auto.NewCertBuilder()
	emRef := auto.EnsureClassicalEM(cb)
	cb.AddTheorem("Classical.em_thm", prop, emRef, nil)
	cert := cb.BuildCert("")

	for _, d := range cert.Decls {
		if d.Kind == kernel.DeclAxiom {
			t.Fatalf("certificate contains forbidden DeclAxiom %q", d.Name)
		}
	}

	wire, err := kernel.EncodeCert(*cert)
	if err != nil {
		t.Fatalf("EncodeCert: %v", err)
	}
	decoded, err := kernel.DecodeCert(wire)
	if err != nil {
		t.Fatalf("DecodeCert: %v", err)
	}
	thms, err := kernel.VerifyCert(freshEnv, decoded)
	if err != nil {
		t.Fatalf("VerifyCert: %v", err)
	}
	if len(thms) != 1 {
		t.Fatalf("expected 1 theorem, got %d", len(thms))
	}
	assertZeroUserAxioms(t, thms[0])
}

func TestCCTransitivitySymmetryCongruence(t *testing.T) {
	env := mustDefaultEnv(t)

	// 1. Multi-hop transitivity + symmetry:
	// ∀ (A : Type 0) (a b c d e : A), a = b -> c = b -> c = d -> e = d -> a = e
	t.Run("TransitivityAndSymmetry", func(t *testing.T) {
		// Binder layout (outer to inner):
		// A (#9), a (#8), b (#7), c (#6), d (#5), e (#4),
		// h1: a=b (#3), h2: c=b (#2), h3: c=d (#1), h4: e=d (#0)
		A := kernel.Var(9)
		a, b, c, d, e := kernel.Var(8), kernel.Var(7), kernel.Var(6), kernel.Var(5), kernel.Var(4)
		h1, h2, h3, h4 := kernel.Var(3), kernel.Var(2), kernel.Var(1), kernel.Var(0)

		bodyProof, err := auto.ProveCC(env, auto.CCGoal{
			Type:  A,
			Level: auto.LevelOne,
			Premises: []auto.EqPremise{
				{Name: "h1", Type: A, Level: auto.LevelOne, LHS: a, RHS: b, Proof: h1},
				{Name: "h2", Type: A, Level: auto.LevelOne, LHS: c, RHS: b, Proof: h2},
				{Name: "h3", Type: A, Level: auto.LevelOne, LHS: c, RHS: d, Proof: h3},
				{Name: "h4", Type: A, Level: auto.LevelOne, LHS: e, RHS: d, Proof: h4},
			},
			LHS: a,
			RHS: e,
		})
		if err != nil {
			t.Fatalf("ProveCC failed: %v", err)
		}

		// Wrap in Pi/Lam telescope.
		prop := kernel.Pi("A", auto.Type0,
			kernel.Pi("a", kernel.Var(0),
				kernel.Pi("b", kernel.Var(1),
					kernel.Pi("c", kernel.Var(2),
						kernel.Pi("d", kernel.Var(3),
							kernel.Pi("e", kernel.Var(4),
								kernel.Pi("h1", auto.MkEq(auto.LevelOne, kernel.Var(5), kernel.Var(4), kernel.Var(3)),
									kernel.Pi("h2", auto.MkEq(auto.LevelOne, kernel.Var(6), kernel.Var(3), kernel.Var(4)),
										kernel.Pi("h3", auto.MkEq(auto.LevelOne, kernel.Var(7), kernel.Var(4), kernel.Var(3)),
											kernel.Pi("h4", auto.MkEq(auto.LevelOne, kernel.Var(8), kernel.Var(3), kernel.Var(4)),
												auto.MkEq(auto.LevelOne, kernel.Var(9), kernel.Var(8), kernel.Var(4)),
											),
										),
									),
								),
							),
						),
					),
				),
			),
		)
		proof := kernel.Lam("A", auto.Type0,
			kernel.Lam("a", kernel.Var(0),
				kernel.Lam("b", kernel.Var(1),
					kernel.Lam("c", kernel.Var(2),
						kernel.Lam("d", kernel.Var(3),
							kernel.Lam("e", kernel.Var(4),
								kernel.Lam("h1", auto.MkEq(auto.LevelOne, kernel.Var(5), kernel.Var(4), kernel.Var(3)),
									kernel.Lam("h2", auto.MkEq(auto.LevelOne, kernel.Var(6), kernel.Var(3), kernel.Var(4)),
										kernel.Lam("h3", auto.MkEq(auto.LevelOne, kernel.Var(7), kernel.Var(4), kernel.Var(3)),
											kernel.Lam("h4", auto.MkEq(auto.LevelOne, kernel.Var(8), kernel.Var(3), kernel.Var(4)),
												bodyProof,
											),
										),
									),
								),
							),
						),
					),
				),
			),
		)

		thm, err := env.Prove("cc_trans_symm", prop, proof)
		if err != nil {
			t.Fatalf("kernel check failed: %v", err)
		}
		assertZeroUserAxioms(t, thm)
	})

	// 2. Nested curried congruence:
	// ∀ (A : Type 0) (f : A -> A -> A) (g h : A -> A) (a b c d : A),
	//   a = c -> b = d -> f (g a) (h b) = f (g c) (h d)
	t.Run("NestedCongruence", func(t *testing.T) {
		// Binder layout (10 binders):
		// A(#9), f(#8), g(#7), h(#6), a(#5), b(#4), c(#3), d(#2), hac(#1), hbd(#0)
		A := kernel.Var(9)
		f, g, h := kernel.Var(8), kernel.Var(7), kernel.Var(6)
		a, b, c, d := kernel.Var(5), kernel.Var(4), kernel.Var(3), kernel.Var(2)
		hac, hbd := kernel.Var(1), kernel.Var(0)

		lhs := auto.Apps(f, kernel.App(g, a), kernel.App(h, b))
		rhs := auto.Apps(f, kernel.App(g, c), kernel.App(h, d))

		bodyProof, err := auto.ProveCC(env, auto.CCGoal{
			Type:  A,
			Level: auto.LevelOne,
			Premises: []auto.EqPremise{
				{Name: "hac", Type: A, Level: auto.LevelOne, LHS: a, RHS: c, Proof: hac},
				{Name: "hbd", Type: A, Level: auto.LevelOne, LHS: b, RHS: d, Proof: hbd},
			},
			LHS: lhs,
			RHS: rhs,
		})
		if err != nil {
			t.Fatalf("ProveCC nested congruence failed: %v", err)
		}

		// Wrap in Pi/Lam telescope.
		wrap := func(isPi bool, inner kernel.Term) kernel.Term {
			mk := kernel.Lam
			if isPi {
				mk = kernel.Pi
			}
			return mk("A", auto.Type0,
				mk("f", auto.Arrows(kernel.Var(0), kernel.Var(0), kernel.Var(0)),
					mk("g", auto.Arrows(kernel.Var(1), kernel.Var(1)),
						mk("h", auto.Arrows(kernel.Var(2), kernel.Var(2)),
							mk("a", kernel.Var(3),
								mk("b", kernel.Var(4),
									mk("c", kernel.Var(5),
										mk("d", kernel.Var(6),
											mk("hac", auto.MkEq(auto.LevelOne, kernel.Var(7), kernel.Var(3), kernel.Var(1)),
												mk("hbd", auto.MkEq(auto.LevelOne, kernel.Var(8), kernel.Var(3), kernel.Var(1)),
													inner,
												),
											),
										),
									),
								),
							),
						),
					),
				),
			)
		}

		prop := wrap(true, auto.MkEq(auto.LevelOne, A, lhs, rhs))
		proof := wrap(false, bodyProof)

		thm, err := env.Prove("cc_nested_congr", prop, proof)
		if err != nil {
			t.Fatalf("kernel check failed: %v", err)
		}
		assertZeroUserAxioms(t, thm)
	})

	// 3. Function-variable congruence:
	// ∀ (A B : Type 0) (f g : A -> B) (a b : A), f = g -> a = b -> f a = g b
	t.Run("FunctionVariableCongruence", func(t *testing.T) {
		// Binders (8): A(#7), B(#6), f(#5), g(#4), a(#3), b(#2), hfg(#1), hab(#0)
		A, B := kernel.Var(7), kernel.Var(6)
		f, g := kernel.Var(5), kernel.Var(4)
		a, b := kernel.Var(3), kernel.Var(2)
		hfg, hab := kernel.Var(1), kernel.Var(0)
		fnTy := kernel.Arrow(A, B)

		bodyProof, err := auto.ProveCC(env, auto.CCGoal{
			Type:  B,
			Level: auto.LevelOne,
			Premises: []auto.EqPremise{
				{Name: "hfg", Type: fnTy, Level: auto.LevelOne, LHS: f, RHS: g, Proof: hfg},
				{Name: "hab", Type: A, Level: auto.LevelOne, LHS: a, RHS: b, Proof: hab},
			},
			LHS: kernel.App(f, a),
			RHS: kernel.App(g, b),
		})
		if err != nil {
			t.Fatalf("ProveCC function-variable congruence failed: %v", err)
		}

		wrap := func(isPi bool, inner kernel.Term) kernel.Term {
			mk := kernel.Lam
			if isPi {
				mk = kernel.Pi
			}
			return mk("A", auto.Type0,
				mk("B", auto.Type0,
					mk("f", kernel.Arrow(kernel.Var(1), kernel.Var(0)),
						mk("g", kernel.Arrow(kernel.Var(2), kernel.Var(1)),
							mk("a", kernel.Var(3),
								mk("b", kernel.Var(4),
									mk("hfg", auto.MkEq(auto.LevelOne, kernel.Arrow(kernel.Var(5), kernel.Var(4)), kernel.Var(3), kernel.Var(2)),
										mk("hab", auto.MkEq(auto.LevelOne, kernel.Var(6), kernel.Var(2), kernel.Var(1)),
											inner,
										),
									),
								),
							),
						),
					),
				),
			)
		}

		prop := wrap(true, auto.MkEq(auto.LevelOne, B, kernel.App(f, a), kernel.App(g, b)))
		proof := wrap(false, bodyProof)

		thm, err := env.Prove("cc_fun_var_congr", prop, proof)
		if err != nil {
			t.Fatalf("kernel check failed: %v", err)
		}
		assertZeroUserAxioms(t, thm)
	})

	// 4. Reject unprovable equality.
	t.Run("RejectUnprovable", func(t *testing.T) {
		A := kernel.Var(4)
		a, b, c := kernel.Var(3), kernel.Var(2), kernel.Var(1)
		hab := kernel.Var(0)

		_, err := auto.ProveCC(env, auto.CCGoal{
			Type:  A,
			Level: auto.LevelOne,
			Premises: []auto.EqPremise{
				{Name: "hab", Type: A, Level: auto.LevelOne, LHS: a, RHS: b, Proof: hab},
			},
			LHS: a,
			RHS: c,
		})
		if err == nil {
			t.Fatalf("expected ProveCC to reject unprovable equality a = c")
		}
	})
}

func checkModelSatisfies(t *testing.T, model []bool, clauses [][]int) {
	t.Helper()
	for ci, cl := range clauses {
		sat := false
		for _, lit := range cl {
			v := lit
			if v < 0 {
				v = -v
			}
			val := model[v-1]
			if (lit > 0 && val) || (lit < 0 && !val) {
				sat = true
				break
			}
		}
		if !sat {
			t.Fatalf("model %v does not satisfy clause %d (%v)", model, ci, cl)
		}
	}
}

// makePigeonhole generates PHP(pigeons, holes): pigeons = holes + 1 is UNSAT.
func makePigeonhole(pigeons, holes int) (numVars int, clauses [][]int) {
	varID := func(p, h int) int {
		return p*holes + h + 1
	}
	numVars = pigeons * holes
	// Every pigeon must sit in at least one hole.
	for p := 0; p < pigeons; p++ {
		cl := make([]int, holes)
		for h := 0; h < holes; h++ {
			cl[h] = varID(p, h)
		}
		clauses = append(clauses, cl)
	}
	// No two pigeons in the same hole.
	for h := 0; h < holes; h++ {
		for p1 := 0; p1 < pigeons; p1++ {
			for p2 := p1 + 1; p2 < pigeons; p2++ {
				clauses = append(clauses, []int{-varID(p1, h), -varID(p2, h)})
			}
		}
	}
	return numVars, clauses
}

// verifyUNSATInKernel universally quantifies over numVars Prop atoms and
// checks the SAT-compiled DTT proof term directly through env.Prove.
func verifyUNSATInKernel(t *testing.T, env *kernel.Env, name string, numVars int, clauses [][]int) {
	t.Helper()
	atoms := make([]kernel.Term, numVars)
	for i := 0; i < numVars; i++ {
		atoms[i] = kernel.Var(numVars - 1 - i)
	}
	g := auto.CNFGoal{Atoms: atoms, Clauses: clauses}

	sat, model, bodyProof, err := auto.SolveAndProveUNSAT(env, g)
	if err != nil {
		t.Fatalf("%s: SolveAndProveUNSAT error: %v", name, err)
	}
	if sat {
		t.Fatalf("%s: expected UNSAT, got SAT with model %v", name, model)
	}

	prop := auto.CNFGoalProp(g)
	proof := bodyProof
	for i := numVars - 1; i >= 0; i-- {
		vName := fmt.Sprintf("P%d", i+1)
		prop = kernel.Pi(vName, auto.PropSort, prop)
		proof = kernel.Lam(vName, auto.PropSort, proof)
	}

	thm, err := env.Prove(name, prop, proof)
	if err != nil {
		t.Fatalf("%s: kernel check failed: %v", name, err)
	}
	assertZeroUserAxioms(t, thm)
	if len(thm.Axioms()) != 0 {
		t.Fatalf("%s: pure CNF resolution should use 0 axioms, got %v", name, thm.Axioms())
	}
}

func TestCDCLSATAndProofEmission(t *testing.T) {
	env := mustDefaultEnv(t)

	// 1. SAT cases.
	t.Run("SATSimpleAnd3SAT", func(t *testing.T) {
		clauses := [][]int{
			{1, 2, -3},
			{-1, 3, 4},
			{-2, -4},
			{1, -2, 4},
			{-3, 4},
		}
		atoms := make([]kernel.Term, 4)
		for i := range atoms {
			atoms[i] = kernel.Var(3 - i)
		}
		sat, model, proof, err := auto.SolveAndProveUNSAT(env, auto.CNFGoal{Atoms: atoms, Clauses: clauses})
		if err != nil {
			t.Fatalf("SolveAndProveUNSAT: %v", err)
		}
		if !sat || proof != nil {
			t.Fatalf("expected SAT with nil proof, got sat=%v proof=%v", sat, proof)
		}
		checkModelSatisfies(t, model, clauses)
	})

	// 2. Simple unit contradiction.
	t.Run("UNSATUnit", func(t *testing.T) {
		verifyUNSATInKernel(t, env, "sat_unit_unsat", 1, [][]int{{1}, {-1}})
	})

	// 3. 3-SAT UNSAT (all 8 combinations of 3 variables).
	t.Run("UNSAT3SATComplete", func(t *testing.T) {
		clauses := [][]int{
			{1, 2, 3},
			{1, 2, -3},
			{1, -2, 3},
			{1, -2, -3},
			{-1, 2, 3},
			{-1, 2, -3},
			{-1, -2, 3},
			{-1, -2, -3},
		}
		verifyUNSATInKernel(t, env, "sat_3sat_unsat", 3, clauses)
	})

	// 4. Duplicate literals + tautological clauses.
	t.Run("UNSATDuplicatesAndTautology", func(t *testing.T) {
		clauses := [][]int{
			{1, -1, 2}, // tautology
			{1, 1, 2},  // duplicate literal
			{-1, 2},
			{1, -2, -2},
			{-1, -2},
		}
		verifyUNSATInKernel(t, env, "sat_dup_taut_unsat", 2, clauses)
	})

	// 5. Pigeonhole PHP(3, 2): 6 vars, 9 clauses.
	t.Run("UNSAT_PHP_3_2", func(t *testing.T) {
		n, cl := makePigeonhole(3, 2)
		if n != 6 || len(cl) != 9 {
			t.Fatalf("PHP(3,2) expected 6 vars 9 clauses, got %d vars %d clauses", n, len(cl))
		}
		verifyUNSATInKernel(t, env, "sat_php_3_2", n, cl)
	})

	// 6. Pigeonhole PHP(4, 3): 12 vars, 22 clauses (multi-step 1-UIP learned-clause DAG).
	t.Run("UNSAT_PHP_4_3", func(t *testing.T) {
		n, cl := makePigeonhole(4, 3)
		if n != 12 || len(cl) != 22 {
			t.Fatalf("PHP(4,3) expected 12 vars 22 clauses, got %d vars %d clauses", n, len(cl))
		}
		verifyUNSATInKernel(t, env, "sat_php_4_3", n, cl)
	})
}

func TestClassicalRefutationViaSAT(t *testing.T) {
	env := mustDefaultEnv(t)
	_, emProof, err := auto.ProveClassicalEM(env)
	if err != nil {
		t.Fatalf("ProveClassicalEM: %v", err)
	}

	// Prove Peirce's Law: ∀ P Q : Prop, ((P -> Q) -> P) -> P
	// Proof by classical contradiction using MkByContradiction + SolveAndProveUNSAT:
	// Given h : (P -> Q) -> P and hnp : Not P:
	//   From hnp : Not P we have clause C0 = [-1] (Not P).
	//   From h and hnp, we build P -> Q = fun (hp : P) => False.rec Q (hnp hp),
	//   so h (fun hp => False.rec Q (hnp hp)) : P gives clause C1 = [+1] (P).
	//   SAT refutes {[+1], [-1]} -> False, and MkByContradiction concludes P!
	t.Run("PeircesLaw", func(t *testing.T) {
		// Binders: P(#3), Q(#2), h:((P->Q)->P)(#1), hnp:(Not P)(#0)
		P := kernel.Var(3)
		Q := kernel.Var(2)
		h := kernel.Var(1)
		hnp := kernel.Var(0)

		pImpQ := kernel.Lam("hp", P,
			auto.MkFalseRec(auto.LevelZero, auto.Shift(Q, 1, 0), kernel.App(auto.Shift(hnp, 1, 0), kernel.Var(0))),
		)
		hP := kernel.App(h, pImpQ) // : P

		sat, _, satRefute, err := auto.SolveAndProveUNSAT(env, auto.CNFGoal{
			Atoms:   []kernel.Term{P},
			Clauses: [][]int{{1}, {-1}},
		})
		if err != nil || sat {
			t.Fatalf("expected UNSAT, got sat=%v err=%v", sat, err)
		}
		refuteFn := kernel.Lam("hnp", auto.MkNot(kernel.Var(2)),
			auto.Apps(satRefute, hP, hnp),
		)
		body := auto.MkByContradiction(auto.Shift(emProof, 3, 0), kernel.Var(2), refuteFn)

		prop := kernel.Pi("P", auto.PropSort,
			kernel.Pi("Q", auto.PropSort,
				kernel.Pi("h", kernel.Arrow(kernel.Arrow(kernel.Var(1), kernel.Var(0)), kernel.Var(1)),
					kernel.Var(2),
				),
			),
		)
		proof := kernel.Lam("P", auto.PropSort,
			kernel.Lam("Q", auto.PropSort,
				kernel.Lam("h", kernel.Arrow(kernel.Arrow(kernel.Var(1), kernel.Var(0)), kernel.Var(1)),
					body,
				),
			),
		)

		thm, err := env.Prove("classical_peirce", prop, proof)
		if err != nil {
			t.Fatalf("kernel check of Peirce's Law failed: %v", err)
		}
		assertZeroUserAxioms(t, thm)
	})

	// Prove classical De Morgan: ∀ P Q : Prop, Not (And P Q) -> Or (Not P) (Not Q)
	// By refuting Not (Or (Not P) (Not Q)) via SolveAndProveUNSAT + Classical.em!
	t.Run("ClassicalDeMorgan", func(t *testing.T) {
		// Binders inside byContradiction:
		// P(#3), Q(#2), h: Not (And P Q) (#1), hng: Not (Or (Not P) (Not Q)) (#0)
		// From Classical.em P : Or P (Not P) -> clause [1, -1] (or direct Or.rec + SAT):
		// Actually, from hng : Not (Or (Not P) (Not Q)), we derive:
		//   nnp : Not (Not P) = fun np => hng (Or.inl np) -> by DNE -> p : P!
		//   nnq : Not (Not Q) = fun nq => hng (Or.inr nq) -> by DNE -> q : Q!
		//   And from h : Not (And P Q), we have Not P \/ Not Q? Even better:
		//   Use CNF over atoms [P, Q, And P Q] with clauses:
		//     C0 = [1]    (P from DNE + hng)
		//     C1 = [2]    (Q from DNE + hng)
		//     C2 = [-1, -2, 3] (from Classical.em P, Classical.em Q, And.intro)
		//     C3 = [-3]   (h : Not (And P Q))
		//   SAT refutes {C0, C1, C2, C3} -> False!
		P := kernel.Var(3)
		Q := kernel.Var(2)
		h := kernel.Var(1)
		hng := kernel.Var(0)
		andPQ := auto.MkAnd(P, Q)

		// Proof of P via MkByContradiction(em, P, fun np => hng (Or.inl np))
		pProof := auto.MkByContradiction(auto.Shift(emProof, 4, 0), P,
			kernel.Lam("np", auto.MkNot(P),
				kernel.App(auto.Shift(hng, 1, 0), auto.MkOrInl(auto.MkNot(auto.Shift(P, 1, 0)), auto.MkNot(auto.Shift(Q, 1, 0)), kernel.Var(0))),
			),
		)
		// Proof of Q via MkByContradiction(em, Q, fun nq => hng (Or.inr nq))
		qProof := auto.MkByContradiction(auto.Shift(emProof, 4, 0), Q,
			kernel.Lam("nq", auto.MkNot(Q),
				kernel.App(auto.Shift(hng, 1, 0), auto.MkOrInr(auto.MkNot(auto.Shift(P, 1, 0)), auto.MkNot(auto.Shift(Q, 1, 0)), kernel.Var(0))),
			),
		)
		// Proof of Or (Not P) (Or (Not Q) (And P Q)) via em P and em Q:
		c2Prop := auto.MkOr(auto.MkNot(P), auto.MkOr(auto.MkNot(Q), andPQ))
		c2Proof := auto.MkOrRec(P, auto.MkNot(P), c2Prop,
			kernel.Lam("hp", P,
				auto.MkOrRec(auto.Shift(Q, 1, 0), auto.MkNot(auto.Shift(Q, 1, 0)), auto.Shift(c2Prop, 1, 0),
					kernel.Lam("hq", auto.Shift(Q, 1, 0),
						auto.MkOrInr(auto.MkNot(auto.Shift(P, 2, 0)), auto.MkOr(auto.MkNot(auto.Shift(Q, 2, 0)), auto.Shift(andPQ, 2, 0)),
							auto.MkOrInr(auto.MkNot(auto.Shift(Q, 2, 0)), auto.Shift(andPQ, 2, 0),
								auto.MkAndIntro(auto.Shift(P, 2, 0), auto.Shift(Q, 2, 0), kernel.Var(1), kernel.Var(0)),
							),
						),
					),
					kernel.Lam("hnq", auto.MkNot(auto.Shift(Q, 1, 0)),
						auto.MkOrInr(auto.MkNot(auto.Shift(P, 2, 0)), auto.MkOr(auto.MkNot(auto.Shift(Q, 2, 0)), auto.Shift(andPQ, 2, 0)),
							auto.MkOrInl(auto.MkNot(auto.Shift(Q, 2, 0)), auto.Shift(andPQ, 2, 0), kernel.Var(0)),
						),
					),
					kernel.App(auto.Shift(emProof, 5, 0), auto.Shift(Q, 1, 0)),
				),
			),
			kernel.Lam("hnp", auto.MkNot(P),
				auto.MkOrInl(auto.MkNot(auto.Shift(P, 1, 0)), auto.MkOr(auto.MkNot(auto.Shift(Q, 1, 0)), auto.Shift(andPQ, 1, 0)), kernel.Var(0)),
			),
			kernel.App(auto.Shift(emProof, 4, 0), P),
		)

		sat, _, satRefute, err := auto.SolveAndProveUNSAT(env, auto.CNFGoal{
			Atoms:   []kernel.Term{P, Q, andPQ},
			Clauses: [][]int{{1}, {2}, {-1, -2, 3}, {-3}},
		})
		if err != nil || sat {
			t.Fatalf("expected UNSAT, got sat=%v err=%v", sat, err)
		}

		goalAt3 := auto.MkOr(auto.MkNot(kernel.Var(2)), auto.MkNot(kernel.Var(1)))
		refuteFn := kernel.Lam("hng", auto.MkNot(goalAt3),
			auto.Apps(satRefute, pProof, qProof, c2Proof, h),
		)
		body := auto.MkByContradiction(auto.Shift(emProof, 3, 0), goalAt3, refuteFn)

		prop := kernel.Pi("P", auto.PropSort,
			kernel.Pi("Q", auto.PropSort,
				kernel.Pi("h", auto.MkNot(auto.MkAnd(kernel.Var(1), kernel.Var(0))),
					auto.MkOr(auto.MkNot(kernel.Var(2)), auto.MkNot(kernel.Var(1))),
				),
			),
		)
		proof := kernel.Lam("P", auto.PropSort,
			kernel.Lam("Q", auto.PropSort,
				kernel.Lam("h", auto.MkNot(auto.MkAnd(kernel.Var(1), kernel.Var(0))),
					body,
				),
			),
		)

		thm, err := env.Prove("classical_de_morgan", prop, proof)
		if err != nil {
			t.Fatalf("kernel check of De Morgan failed: %v", err)
		}
		assertZeroUserAxioms(t, thm)
		if !slices.Contains(thm.FoundationAxioms(), "Classical.choice") {
			t.Fatalf("expected Classical.choice in foundations, got %v", thm.FoundationAxioms())
		}
	})
}
