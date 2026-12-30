// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package auto_test

import (
	"math"
	"strings"
	"testing"

	"cmd/verify/internal/auto"
	"cmd/verify/internal/kernel"
)

func verifyZeroAxioms(t *testing.T, env *kernel.Env, name string, prop, proof kernel.Term) {
	t.Helper()
	thm, err := env.Prove(name, prop, proof)
	if err != nil {
		t.Fatalf("env.Prove(%s) failed: %v", name, err)
	}
	assertZeroUserAxioms(t, thm)
	if len(thm.Axioms()) != 0 {
		t.Fatalf("theorem %s expected 0 axioms (purely constructive), got %v", name, thm.Axioms())
	}
}

func TestNatLIAFarkasAndBounds(t *testing.T) {
	env := mustDefaultEnv(t)

	// 1. Ground inequalities: 3 <= 5 and 2 + 3 < 7.
	t.Run("GroundInequalities", func(t *testing.T) {
		prop, proof, err := auto.ProveNatLIA(env, nil, nil, auto.NatIneq{
			LHS: auto.ConstExpr(3),
			RHS: auto.ConstExpr(5),
		})
		if err != nil {
			t.Fatalf("3 <= 5 failed: %v", err)
		}
		verifyZeroAxioms(t, env, "lia_ground_le", prop, proof)

		prop2, proof2, err := auto.ProveNatLIA(env, nil, nil, auto.NatIneq{
			LHS:    auto.AddExpr(auto.ConstExpr(2), auto.ConstExpr(3)),
			RHS:    auto.ConstExpr(7),
			Strict: true,
		})
		if err != nil {
			t.Fatalf("2 + 3 < 7 failed: %v", err)
		}
		verifyZeroAxioms(t, env, "lia_ground_lt", prop2, proof2)
	})

	// 2. Transitivity & loop-index bounds:
	//    a <= b ∧ b + 1 <= c -> a < c
	//    i < n ∧ n <= cap -> i < cap
	t.Run("TransitivityAndLoopBounds", func(t *testing.T) {
		a, b, c := auto.VarExpr("a"), auto.VarExpr("b"), auto.VarExpr("c")
		prop, proof, err := auto.ProveNatLIA(env, []string{"a", "b", "c"},
			[]auto.NatIneq{
				{LHS: a, RHS: b},
				{LHS: auto.AddExpr(b, auto.ConstExpr(1)), RHS: c},
			},
			auto.NatIneq{LHS: a, RHS: c, Strict: true},
		)
		if err != nil {
			t.Fatalf("a <= b ∧ b+1 <= c -> a < c failed: %v", err)
		}
		verifyZeroAxioms(t, env, "lia_trans_strict", prop, proof)

		iv, nv, capv := auto.VarExpr("i"), auto.VarExpr("n"), auto.VarExpr("cap")
		prop2, proof2, err := auto.ProveNatLIA(env, []string{"i", "n", "cap"},
			[]auto.NatIneq{
				{LHS: iv, RHS: nv, Strict: true},
				{LHS: nv, RHS: capv},
			},
			auto.NatIneq{LHS: iv, RHS: capv, Strict: true},
		)
		if err != nil {
			t.Fatalf("i < n ∧ n <= cap -> i < cap failed: %v", err)
		}
		verifyZeroAxioms(t, env, "lia_loop_bound", prop2, proof2)
	})

	// 3. Multi-variable Farkas linear combinations:
	//    a + 2 <= b ∧ b + 3 <= c -> a + 5 <= c
	//    x + y <= 10 ∧ 2*x <= z -> 3*x + y <= z + 10
	t.Run("MultiVarFarkas", func(t *testing.T) {
		a, b, c := auto.VarExpr("a"), auto.VarExpr("b"), auto.VarExpr("c")
		prop, proof, err := auto.ProveNatLIA(env, []string{"a", "b", "c"},
			[]auto.NatIneq{
				{LHS: auto.AddExpr(a, auto.ConstExpr(2)), RHS: b},
				{LHS: auto.AddExpr(b, auto.ConstExpr(3)), RHS: c},
			},
			auto.NatIneq{LHS: auto.AddExpr(a, auto.ConstExpr(5)), RHS: c},
		)
		if err != nil {
			t.Fatalf("a+2 <= b ∧ b+3 <= c -> a+5 <= c failed: %v", err)
		}
		verifyZeroAxioms(t, env, "lia_offset_chain", prop, proof)

		x, y, z := auto.VarExpr("x"), auto.VarExpr("y"), auto.VarExpr("z")
		prop2, proof2, err := auto.ProveNatLIA(env, []string{"x", "y", "z"},
			[]auto.NatIneq{
				{LHS: auto.AddExpr(x, y), RHS: auto.ConstExpr(10)},
				{LHS: auto.ScaleExpr(2, x), RHS: z},
			},
			auto.NatIneq{
				LHS: auto.AddExpr(auto.ScaleExpr(3, x), y),
				RHS: auto.AddExpr(z, auto.ConstExpr(10)),
			},
		)
		if err != nil {
			t.Fatalf("x+y <= 10 ∧ 2*x <= z -> 3*x+y <= z+10 failed: %v", err)
		}
		verifyZeroAxioms(t, env, "lia_farkas_comb", prop2, proof2)
	})

	// 4. Higher integer Farkas multipliers (goalMult >= 2):
	//    2*x <= 2*y -> x <= y
	//    2*x <= 5 -> x <= 2
	t.Run("IntegerMultiplierDivision", func(t *testing.T) {
		x, y := auto.VarExpr("x"), auto.VarExpr("y")
		prop, proof, err := auto.ProveNatLIA(env, []string{"x", "y"},
			[]auto.NatIneq{{LHS: auto.ScaleExpr(2, x), RHS: auto.ScaleExpr(2, y)}},
			auto.NatIneq{LHS: x, RHS: y},
		)
		if err != nil {
			t.Fatalf("2*x <= 2*y -> x <= y failed: %v", err)
		}
		verifyZeroAxioms(t, env, "lia_div2_var", prop, proof)

		prop2, proof2, err := auto.ProveNatLIA(env, []string{"x"},
			[]auto.NatIneq{{LHS: auto.ScaleExpr(2, x), RHS: auto.ConstExpr(5)}},
			auto.NatIneq{LHS: x, RHS: auto.ConstExpr(2)},
		)
		if err != nil {
			t.Fatalf("2*x <= 5 -> x <= 2 failed: %v", err)
		}
		verifyZeroAxioms(t, env, "lia_div2_round", prop2, proof2)
	})

	// 5. Contradictory premises -> False (and arbitrary goal via ex falso):
	//    x + 1 <= x -> False
	//    a < b ∧ b < a -> False
	t.Run("ContradictoryPremises", func(t *testing.T) {
		x := auto.VarExpr("x")
		prop, proof, err := auto.ProveNatLIARefutation(env, []string{"x"},
			[]auto.NatIneq{{LHS: auto.AddExpr(x, auto.ConstExpr(1)), RHS: x}},
		)
		if err != nil {
			t.Fatalf("x + 1 <= x -> False failed: %v", err)
		}
		verifyZeroAxioms(t, env, "lia_refute_succ_le_self", prop, proof)

		a, b := auto.VarExpr("a"), auto.VarExpr("b")
		prop2, proof2, err := auto.ProveNatLIARefutation(env, []string{"a", "b"},
			[]auto.NatIneq{
				{LHS: a, RHS: b, Strict: true},
				{LHS: b, RHS: a, Strict: true},
			},
		)
		if err != nil {
			t.Fatalf("a < b ∧ b < a -> False failed: %v", err)
		}
		verifyZeroAxioms(t, env, "lia_refute_cycle", prop2, proof2)

		// Contradictory premises imply arbitrary goal (goalMult == 0).
		prop3, proof3, err := auto.ProveNatLIA(env, []string{"a", "b"},
			[]auto.NatIneq{
				{LHS: a, RHS: b, Strict: true},
				{LHS: b, RHS: a, Strict: true},
			},
			auto.NatIneq{LHS: auto.ConstExpr(10), RHS: auto.ConstExpr(0)},
		)
		if err != nil {
			t.Fatalf("a < b ∧ b < a -> 10 <= 0 failed: %v", err)
		}
		verifyZeroAxioms(t, env, "lia_ex_falso", prop3, proof3)
	})

	// 6. Satisfiable invalid goal cleanly rejected with counterexample!
	t.Run("RejectsInvalidGoal", func(t *testing.T) {
		a, b := auto.VarExpr("a"), auto.VarExpr("b")
		_, _, err := auto.ProveNatLIA(env, []string{"a", "b"},
			[]auto.NatIneq{{LHS: a, RHS: auto.AddExpr(b, auto.ConstExpr(2))}},
			auto.NatIneq{LHS: a, RHS: b},
		)
		if err == nil {
			t.Fatalf("expected error for invalid goal a <= b+2 -> a <= b, got nil")
		}
		if !strings.Contains(err.Error(), "counterexample") {
			t.Fatalf("expected counterexample in error, got: %v", err)
		}
		t.Logf("correctly rejected invalid goal: %v", err)
	})

	// 7. Self-contained .vcert round-trip against fresh DefaultLogicEnv with 0 DeclAxioms.
	t.Run("CertRoundTripZeroAxioms", func(t *testing.T) {
		i, n, capv := auto.VarExpr("i"), auto.VarExpr("n"), auto.VarExpr("cap")
		prop, proof, err := auto.ProveNatLIA(nil, []string{"i", "n", "cap"},
			[]auto.NatIneq{
				{LHS: i, RHS: n, Strict: true},
				{LHS: n, RHS: capv},
			},
			auto.NatIneq{LHS: i, RHS: capv, Strict: true},
		)
		if err != nil {
			t.Fatalf("ProveNatLIA(nil, ...) failed: %v", err)
		}
		cb := auto.NewCertBuilder()
		auto.EnsureNatLIALemmas(cb)
		cb.AddTheorem("lia_cert_bound", prop, proof, nil)
		cert := cb.BuildCert("")

		for _, d := range cert.Decls {
			if d.Kind == kernel.DeclAxiom {
				t.Fatalf("LIA certificate contains forbidden DeclAxiom %q", d.Name)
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
		freshEnv := mustDefaultEnv(t)
		thms, err := kernel.VerifyCert(freshEnv, decoded)
		if err != nil {
			t.Fatalf("VerifyCert: %v", err)
		}
		if len(thms) != 1 || len(thms[0].Axioms()) != 0 {
			t.Fatalf("unexpected VerifyCert result: len=%d axioms=%v", len(thms), thms[0].Axioms())
		}
	})
}

func TestBitVecGroundAndSymbolic(t *testing.T) {
	env := mustDefaultEnv(t)

	// 1. Ground w8, w32, w64 arithmetic, modular wraparound, and bitwise ops via Eq.refl.
	t.Run("GroundOverflowAndBitwise", func(t *testing.T) {
		// w8: 255 + 1 == 0
		prop, proof, err := auto.ProveBitVecEq(env, "w8", nil,
			auto.BVAdd(auto.BVConst(255), auto.BVConst(1)),
			auto.BVConst(0),
		)
		if err != nil {
			t.Fatalf("w8 255+1==0 failed: %v", err)
		}
		verifyZeroAxioms(t, env, "bv_w8_overflow", prop, proof)

		// w32: 0 - 1 == 0xffffffff
		prop32, proof32, err := auto.ProveBitVecEq(env, "w32", nil,
			auto.BVSub(auto.BVConst(0), auto.BVConst(1)),
			auto.BVConst(0xffffffff),
		)
		if err != nil {
			t.Fatalf("w32 0-1==0xffffffff failed: %v", err)
		}
		verifyZeroAxioms(t, env, "bv_w32_underflow", prop32, proof32)

		// w64: MaxUint64 + 1 == 0
		prop64, proof64, err := auto.ProveBitVecEq(env, "w64", nil,
			auto.BVAdd(auto.BVConst(math.MaxUint64), auto.BVConst(1)),
			auto.BVConst(0),
		)
		if err != nil {
			t.Fatalf("w64 MaxUint64+1==0 failed: %v", err)
		}
		verifyZeroAxioms(t, env, "bv_w64_overflow", prop64, proof64)

		// w32 bitwise: (0xf0f0f0f0 & 0x0f0f0f0f) | (0x12345678 ^ 0x12345678) == 0
		propBit, proofBit, err := auto.ProveBitVecEq(env, "w32", nil,
			auto.BVOr(
				auto.BVAnd(auto.BVConst(0xf0f0f0f0), auto.BVConst(0x0f0f0f0f)),
				auto.BVXor(auto.BVConst(0x12345678), auto.BVConst(0x12345678)),
			),
			auto.BVConst(0),
		)
		if err != nil {
			t.Fatalf("w32 ground bitwise failed: %v", err)
		}
		verifyZeroAxioms(t, env, "bv_w32_bitwise", propBit, proofBit)

		// Ground disequality: 42 != 43 in w8
		propNe, proofNe, err := auto.ProveBitVecProp(env, "w8", nil, auto.BVNe(auto.BVConst(42), auto.BVConst(43)))
		if err != nil {
			t.Fatalf("w8 42 != 43 failed: %v", err)
		}
		verifyZeroAxioms(t, env, "bv_w8_ground_ne", propNe, proofNe)
	})

	// 2. Symbolic w8 identities via Tseitin bit-blasting + CDCL SAT -> DTT.
	t.Run("SymbolicW8Identities", func(t *testing.T) {
		x, y := auto.BVVar("x"), auto.BVVar("y")
		a, b := auto.BVVar("a"), auto.BVVar("b")

		cases := []struct {
			name string
			vars []string
			lhs  auto.BVExpr
			rhs  auto.BVExpr
		}{
			{
				name: "bv_w8_xor_self",
				vars: []string{"x"},
				lhs:  auto.BVXor(x, x),
				rhs:  auto.BVConst(0),
			},
			{
				name: "bv_w8_not_not",
				vars: []string{"x"},
				lhs:  auto.BVNot(auto.BVNot(x)),
				rhs:  x,
			},
			{
				name: "bv_w8_mask_partition",
				vars: []string{"x", "y"},
				lhs:  auto.BVOr(auto.BVAnd(x, y), auto.BVAnd(x, auto.BVNot(y))),
				rhs:  x,
			},
			{
				name: "bv_w8_add_zero",
				vars: []string{"x"},
				lhs:  auto.BVAdd(x, auto.BVConst(0)),
				rhs:  x,
			},
			{
				name: "bv_w8_and_comm",
				vars: []string{"a", "b"},
				lhs:  auto.BVAnd(a, b),
				rhs:  auto.BVAnd(b, a),
			},
			{
				name: "bv_w8_add_comm",
				vars: []string{"a", "b"},
				lhs:  auto.BVAdd(a, b),
				rhs:  auto.BVAdd(b, a),
			},
			{
				name: "bv_w8_sub_self",
				vars: []string{"x"},
				lhs:  auto.BVSub(x, x),
				rhs:  auto.BVConst(0),
			},
		}

		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				prop, proof, err := auto.ProveBitVecEq(env, "w8", tc.vars, tc.lhs, tc.rhs)
				if err != nil {
					t.Fatalf("ProveBitVecEq(%s) failed: %v", tc.name, err)
				}
				verifyZeroAxioms(t, env, tc.name, prop, proof)
			})
		}
	})

	// 3. Symbolic BVProp: x == y -> x ^ y == 0, and x != ~x.
	t.Run("SymbolicBVProps", func(t *testing.T) {
		x, y := auto.BVVar("x"), auto.BVVar("y")
		prop, proof, err := auto.ProveBitVecProp(env, "w8", []string{"x", "y"},
			auto.BVImplies(auto.BVEq(x, y), auto.BVEq(auto.BVXor(x, y), auto.BVConst(0))),
		)
		if err != nil {
			t.Fatalf("x == y -> x ^ y == 0 failed: %v", err)
		}
		verifyZeroAxioms(t, env, "bv_w8_eq_implies_xor_zero", prop, proof)

		propNe, proofNe, err := auto.ProveBitVecProp(env, "w8", []string{"x"},
			auto.BVNe(x, auto.BVNot(x)),
		)
		if err != nil {
			t.Fatalf("x != ~x failed: %v", err)
		}
		verifyZeroAxioms(t, env, "bv_w8_ne_not_self", propNe, proofNe)
	})

	// 4. Invalid symbolic identities cleanly rejected with concrete counterexample!
	t.Run("RejectsInvalidSymbolicIdentity", func(t *testing.T) {
		x, y := auto.BVVar("x"), auto.BVVar("y")
		_, _, err := auto.ProveBitVecEq(env, "w8", []string{"x", "y"}, auto.BVXor(x, y), auto.BVConst(0))
		if err == nil {
			t.Fatalf("expected error for invalid identity x ^ y == 0, got nil")
		}
		if !strings.Contains(err.Error(), "counterexample") {
			t.Fatalf("expected counterexample in error, got: %v", err)
		}
		t.Logf("correctly rejected x ^ y == 0: %v", err)

		// Invalid ground equality rejected.
		_, _, err2 := auto.ProveBitVecEq(env, "w8", nil, auto.BVAdd(auto.BVConst(255), auto.BVConst(1)), auto.BVConst(1))
		if err2 == nil {
			t.Fatalf("expected error for invalid ground equality 255+1 == 1, got nil")
		}
	})

	// 5. Self-contained .vcert round-trip against fresh DefaultLogicEnv with 0 DeclAxioms.
	t.Run("CertRoundTripZeroAxioms", func(t *testing.T) {
		a, b := auto.BVVar("a"), auto.BVVar("b")
		prop, proof, err := auto.ProveBitVecEq(nil, "w8", []string{"a", "b"}, auto.BVAdd(a, b), auto.BVAdd(b, a))
		if err != nil {
			t.Fatalf("ProveBitVecEq(nil, ...) failed: %v", err)
		}
		cb := auto.NewCertBuilder()
		auto.EnsureBVLemmas(cb)
		cb.AddTheorem("bv_cert_add_comm", prop, proof, nil)
		cert := cb.BuildCert("")

		for _, d := range cert.Decls {
			if d.Kind == kernel.DeclAxiom {
				t.Fatalf("BV certificate contains forbidden DeclAxiom %q", d.Name)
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
		freshEnv := mustDefaultEnv(t)
		thms, err := kernel.VerifyCert(freshEnv, decoded)
		if err != nil {
			t.Fatalf("VerifyCert: %v", err)
		}
		if len(thms) != 1 || len(thms[0].Axioms()) != 0 {
			t.Fatalf("unexpected VerifyCert result: len=%d axioms=%v", len(thms), thms[0].Axioms())
		}
	})
}
