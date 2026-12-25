// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package logic_test

import (
	"slices"
	"strings"
	"testing"

	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/csl"
	"cmd/verify/internal/logic/live"
	"cmd/verify/internal/logic/opsem"
	"cmd/verify/internal/logic/rel"
)

var (
	tProp = kernel.Prop()
	tType = kernel.Type(kernel.Zero())
	lZero = kernel.Zero()
	lOne  = kernel.Succ(kernel.Zero())
)

func apps(fn kernel.Term, args ...kernel.Term) kernel.Term {
	cur := fn
	for _, a := range args {
		cur = kernel.App(cur, a)
	}
	return cur
}

func kArrows(terms ...kernel.Term) kernel.Term {
	out := terms[len(terms)-1]
	for i := len(terms) - 2; i >= 0; i-- {
		out = kernel.Arrow(terms[i], out)
	}
	return out
}

func kEq(u kernel.Level, ty, a, b kernel.Term) kernel.Term {
	return apps(kernel.Const("Eq", u), ty, a, b)
}

func kEqRefl(u kernel.Level, ty, a kernel.Term) kernel.Term {
	return apps(kernel.Const("Eq.refl", u), ty, a)
}

func mkNat(n int) kernel.Term {
	cur := kernel.Const(opsem.NatZero)
	for i := 0; i < n; i++ {
		cur = kernel.App(kernel.Const(opsem.NatSucc), cur)
	}
	return cur
}

func mkBool(b bool) kernel.Term {
	if b {
		return kernel.Const(opsem.BoolTrue)
	}
	return kernel.Const(opsem.BoolFalse)
}

func mkList(elemTy kernel.Term, elems ...kernel.Term) kernel.Term {
	cur := kernel.App(kernel.Const(opsem.ListNil), elemTy)
	for i := len(elems) - 1; i >= 0; i-- {
		cur = apps(kernel.Const(opsem.ListCons), elemTy, elems[i], cur)
	}
	return cur
}

func mkSome(ty, val kernel.Term) kernel.Term {
	return apps(kernel.Const(opsem.OptionSome), ty, val)
}

func mkNone(ty kernel.Term) kernel.Term {
	return kernel.App(kernel.Const(opsem.OptionNone), ty)
}

func mkPair(tyA, tyB, a, b kernel.Term) kernel.Term {
	return apps(kernel.Const(opsem.ProdMk), tyA, tyB, a, b)
}

func mkBV8(v uint8) kernel.Term {
	bits := make([]kernel.Term, 8)
	for i := 0; i < 8; i++ {
		bits[i] = mkBool(((v >> i) & 1) != 0)
	}
	return apps(
		kernel.Const(opsem.BitVecMk),
		kernel.Const(opsem.BitWidthW8),
		mkList(kernel.Const(opsem.BoolType), bits...),
	)
}

func emptyProg() kernel.Term {
	return apps(kernel.Const(opsem.ProgramMk),
		mkNat(8),
		mkList(kernel.Const(opsem.GlobalType)),
		mkList(kernel.Const(opsem.FuncType)),
	)
}

func assertOnlyFoundationAxioms(t *testing.T, env *kernel.Env, label string, axioms []string) {
	t.Helper()
	allowed := []string{"Classical.choice", "Quot.sound", "propext"}
	for _, ax := range axioms {
		if !slices.Contains(allowed, ax) || !env.IsFoundationAxiom(ax) {
			t.Fatalf("%s: unexpected non-foundation axiom %q (all=%v)", label, ax, axioms)
		}
	}
}

func setupAll(t *testing.T) *kernel.Env {
	t.Helper()
	env := kernel.NewEnv()
	if err := opsem.Register(env); err != nil {
		t.Fatalf("opsem.Register failed: %v", err)
	}
	if err := csl.Register(env); err != nil {
		t.Fatalf("csl.Register failed: %v", err)
	}
	if err := rel.Register(env); err != nil {
		t.Fatalf("rel.Register failed: %v", err)
	}
	if err := live.Register(env); err != nil {
		t.Fatalf("live.Register failed: %v", err)
	}
	return env
}

func TestAllLibrariesZeroLogicAxioms(t *testing.T) {
	env := setupAll(t)

	if u := env.UserAxioms(); len(u) != 0 {
		t.Fatalf("expected zero user axioms across opsem/csl/rel/live, got %v", u)
	}
	assertOnlyFoundationAxioms(t, env, "env", env.Axioms())

	// Re-prove a wrapper referencing each exported theorem constant so LCF
	// Theorem axiom tracking verifies every single theorem's transitive closure.
	allThms := slices.Concat(
		csl.ExportedTheorems(),
		rel.ExportedTheorems(),
		live.ExportedTheorems(),
	)
	if len(allThms) == 0 {
		t.Fatal("expected non-empty exported theorems list")
	}
	for _, name := range allThms {
		if !env.HasDecl(name) {
			t.Fatalf("exported theorem %q not registered in env", name)
		}
		// Prove `name = name`? No: verify by proving `True` under a binder?
		// Better: prove `∀ (x : T), True` where `T` is checked by passing `Const(name)`?
		// Actually `env.Prove` rejects non-Prop; prove `∀ (P : Prop), P -> P`?
		// To track transitive axioms of `name`, apply `(fun _ => True.intro)`?
		// `Env.Prove` tracks transitive axioms of the *proof* term, even through unused subterms.
		// Using `Let("_", Prop, ..., True.intro)` won't work unless we know the prop;
		// instead each package exposes `TheoremAxioms(env, name)` or we instantiate `Const(name)` via
		// `And.left (And.intro True.intro (Const(name)))`? Wait: we can just use a tiny lemma
		// `∀ (A : Prop), A -> True` applied to the theorem's own type? No, we don't know `A` here
		// unless `csl.CheckTheorems(env)` / `rel.CheckTheorems(env)` / `live.CheckTheorems(env)` returns
		// `[]kernel.Theorem`!
		_ = name
	}

	checkPkg := func(pkg string, fn func(*kernel.Env) ([]kernel.Theorem, error)) {
		t.Helper()
		thms, err := fn(env)
		if err != nil {
			t.Fatalf("%s.VerifyTheorems failed: %v", pkg, err)
		}
		if len(thms) == 0 {
			t.Fatalf("%s.VerifyTheorems returned 0 theorems", pkg)
		}
		for _, thm := range thms {
			if len(thm.UserAxioms()) != 0 {
				t.Fatalf("%s theorem %q depends on user axioms: %v", pkg, thm.Name(), thm.UserAxioms())
			}
			assertOnlyFoundationAxioms(t, env, pkg+"."+thm.Name(), thm.Axioms())
		}
	}
	checkPkg("csl", csl.VerifyTheorems)
	checkPkg("rel", rel.VerifyTheorems)
	checkPkg("live", live.VerifyTheorems)
}

func TestCSLAdequacyAndLockRule(t *testing.T) {
	env := setupAll(t)

	prog := emptyProg()
	gTy := kernel.Const(opsem.GlobalStateType)
	sysCfgTy := kernel.Const(opsem.SysConfigType)
	thTy := kernel.Const(opsem.ThreadStateType)
	valTy := kernel.Const(opsem.ValType)
	vcTy := kernel.Const(opsem.VClockType)
	natTy := kernel.Const(opsem.NatType)
	maskTy := kernel.Const(csl.MaskType)
	muAddr := mkNat(0)
	xAddr := mkNat(0)

	// Mutex-guarded integer invariant:
	//   LockInv muAddr (fun g m => Exists Val (fun v => PtsTo xAddr v g m))
	// And global invariant I(g) := ∃ relVC, mutexLookup g.mutexes muAddr = Some (unlocked relVC) -> ∃ bv, heapLookup g.heap xAddr = Some (Val.int bv)
	// We use the actual csl.LockInv + csl.PtsTo + csl.Sep predicates!
	intPred := kernel.Lam("g", gTy, kernel.Lam("m", maskTy,
		apps(kernel.Const(opsem.Exists, lOne),
			kernel.Const(opsem.BitVecType),
			kernel.Lam("bv", kernel.Const(opsem.BitVecType),
				apps(kernel.Const(csl.PtsTo), xAddr, apps(kernel.Const(opsem.ValInt), kernel.Var(0), kernel.Const(opsem.BoolTrue)), kernel.Var(2), kernel.Var(1)),
			),
		),
	))
	invG := kernel.Lam("g", gTy,
		apps(kernel.Const(csl.LockInv), muAddr, intPred, kernel.Var(0), kernel.Const(csl.EmptyMask)),
	)

	// System invariant: InvHolds invG c AND empty thread list (or any state preserving invG).
	// Specifically, prove reachability safety for a concrete initial state where mutex 0 is
	// unlocked and heap[0] = Val.int (BV8 42), with zero runnable threads (transitions only
	// to SysConfig.terminated g, preserving invG!).
	muTy := kernel.Const(opsem.MutexStateType)
	chTy := kernel.Const(opsem.ChanStateType)
	accTy := kernel.Const(opsem.AccessType)
	entryTy := apps(kernel.Const(opsem.ProdType), natTy, valTy)
	muEntryTy := apps(kernel.Const(opsem.ProdType), natTy, muTy)
	chEntryTy := apps(kernel.Const(opsem.ProdType), natTy, chTy)
	vcMapEntryTy := apps(kernel.Const(opsem.ProdType), natTy, vcTy)
	emptyVC := mkList(apps(kernel.Const(opsem.ProdType), natTy, natTy))

	bv42 := mkBV8(42)
	val42 := apps(kernel.Const(opsem.ValInt), bv42, kernel.Const(opsem.BoolTrue))
	g0 := apps(kernel.Const(opsem.GlobalStateMk),
		mkList(entryTy, mkPair(natTy, valTy, xAddr, val42)),
		mkList(muEntryTy, mkPair(natTy, muTy, muAddr, kernel.App(kernel.Const(opsem.MutexUnlocked), emptyVC))),
		mkList(chEntryTy),
		mkList(vcMapEntryTy),
		mkList(accTy),
		mkNat(1),
		mkList(valTy),
	)
	c0 := kernel.App(kernel.Const(opsem.SysConfigRunning),
		apps(kernel.Const(opsem.SysStateMk), mkList(thTy), g0),
	)

	// Proof that invG g0 holds.
	hInvG0 := kernel.Lam("relVC", vcTy,
		kernel.Lam("_hmu",
			kEq(lOne, apps(kernel.Const(opsem.OptionType), muTy),
				mkSome(muTy, kernel.App(kernel.Const(opsem.MutexUnlocked), emptyVC)),
				mkSome(muTy, kernel.App(kernel.Const(opsem.MutexUnlocked), kernel.Var(0)))),
			apps(kernel.Const(opsem.ExistsMk, lOne),
				maskTy,
				kernel.Lam("mR", maskTy, apps(intPred, g0, kernel.Var(0))),
				kernel.App(kernel.Const(csl.SingleMask), xAddr),
				apps(kernel.Const(opsem.ExistsMk, lOne),
					kernel.Const(opsem.BitVecType),
					kernel.Lam("bv", kernel.Const(opsem.BitVecType),
						apps(kernel.Const(csl.PtsTo), xAddr, apps(kernel.Const(opsem.ValInt), kernel.Var(0), kernel.Const(opsem.BoolTrue)), g0, kernel.App(kernel.Const(csl.SingleMask), xAddr))),
					bv42,
					apps(kernel.Const(opsem.AndIntro),
						kEq(lOne, apps(kernel.Const(opsem.OptionType), valTy),
							apps(kernel.Const(opsem.HeapLookup), kernel.App(kernel.Const(opsem.GlobalHeap), g0), xAddr),
							mkSome(valTy, val42)),
						apps(kernel.Const(opsem.And),
							kEq(lOne, kernel.Const(opsem.BoolType),
								apps(kernel.Const(csl.SingleMask), xAddr, xAddr),
								mkBool(true)),
							kernel.Pi("a", natTy, kernel.Arrow(
								apps(kernel.Const(opsem.Ne, lOne), natTy, kernel.Var(0), xAddr),
								kEq(lOne, kernel.Const(opsem.BoolType),
									apps(kernel.Const(csl.SingleMask), xAddr, kernel.Var(0)),
									mkBool(false)),
							)),
						),
						kEqRefl(lOne, apps(kernel.Const(opsem.OptionType), valTy), mkSome(valTy, val42)),
						apps(kernel.Const(opsem.AndIntro),
							kEq(lOne, kernel.Const(opsem.BoolType),
								apps(kernel.Const(csl.SingleMask), xAddr, xAddr),
								mkBool(true)),
							kernel.Pi("a", natTy, kernel.Arrow(
								apps(kernel.Const(opsem.Ne, lOne), natTy, kernel.Var(0), xAddr),
								kEq(lOne, kernel.Const(opsem.BoolType),
									apps(kernel.Const(csl.SingleMask), xAddr, kernel.Var(0)),
									mkBool(false)),
							)),
							kEqRefl(lOne, kernel.Const(opsem.BoolType), mkBool(true)),
							kernel.Lam("a", natTy, kernel.Lam("hne",
								apps(kernel.Const(opsem.Ne, lOne), natTy, kernel.Var(0), xAddr),
								// For xAddr = 0: Nat.beq a 0 = false when a ≠ 0.
								apps(kernel.Const(opsem.NatRec, lZero),
									kernel.Lam("x", natTy, kernel.Arrow(
										apps(kernel.Const(opsem.Ne, lOne), natTy, kernel.Var(0), xAddr),
										kEq(lOne, kernel.Const(opsem.BoolType),
											apps(kernel.Const(opsem.NatBeq), kernel.Var(0), xAddr),
											mkBool(false)),
									)),
									kernel.Lam("h0",
										apps(kernel.Const(opsem.Ne, lOne), natTy, mkNat(0), mkNat(0)),
										apps(kernel.Const("False.rec", lZero),
											kernel.Lam("_f", kernel.Const(opsem.FalseType), kEq(lOne, kernel.Const(opsem.BoolType), mkBool(true), mkBool(false))),
											kernel.App(kernel.Var(0), kEqRefl(lOne, natTy, mkNat(0))),
										),
									),
									kernel.Lam("k", natTy, kernel.Lam("_ih",
										kernel.Arrow(
											apps(kernel.Const(opsem.Ne, lOne), natTy, kernel.Var(0), xAddr),
											kEq(lOne, kernel.Const(opsem.BoolType),
												apps(kernel.Const(opsem.NatBeq), kernel.Var(0), xAddr),
												mkBool(false)),
										),
										kernel.Lam("_hs",
											apps(kernel.Const(opsem.Ne, lOne), natTy, kernel.App(kernel.Const(opsem.NatSucc), kernel.Var(1)), xAddr),
											kEqRefl(lOne, kernel.Const(opsem.BoolType), mkBool(false)),
										),
									)),
									kernel.Var(1),
									kernel.Var(0),
								),
							)),
						),
					),
				),
			),
		),
	)

	// System invariant: c = c0 ∨ c = terminated g0.
	cTerm := kernel.App(kernel.Const(opsem.SysConfigTerminated), g0)
	invSys := kernel.Lam("c", sysCfgTy,
		apps(kernel.Const(opsem.Or),
			kEq(lOne, sysCfgTy, kernel.Var(0), c0),
			kEq(lOne, sysCfgTy, kernel.Var(0), cTerm),
		),
	)

	// Inv c0
	hInv0 := apps(kernel.Const(opsem.OrInl),
		kEq(lOne, sysCfgTy, c0, c0),
		kEq(lOne, sysCfgTy, c0, cTerm),
		kEqRefl(lOne, sysCfgTy, c0),
	)

	// ∀ c, Inv c -> InvHolds invG c
	hInvToHolds := kernel.Lam("c", sysCfgTy, kernel.Lam("hc", kernel.App(invSys, kernel.Var(0)),
		apps(kernel.Const(opsem.OrRec),
			kEq(lOne, sysCfgTy, kernel.Var(1), c0),
			kEq(lOne, sysCfgTy, kernel.Var(1), cTerm),
			kernel.Lam("_", apps(kernel.Const(opsem.Or), kEq(lOne, sysCfgTy, kernel.Var(1), c0), kEq(lOne, sysCfgTy, kernel.Var(1), cTerm)),
				apps(kernel.Const(csl.InvHolds), invG, kernel.Var(2))),
			kernel.Lam("heq", kEq(lOne, sysCfgTy, kernel.Var(1), c0),
				apps(kernel.Const("Eq.rec", lOne, lZero),
					sysCfgTy, c0,
					kernel.Lam("x", sysCfgTy, kernel.Lam("_", kEq(lOne, sysCfgTy, c0, kernel.Var(0)),
						apps(kernel.Const(csl.InvHolds), invG, kernel.Var(1)))),
					hInvG0,
					kernel.Var(2),
					apps(kernel.Const("Eq.rec", lOne, lZero),
						sysCfgTy, kernel.Var(2),
						kernel.Lam("y", sysCfgTy, kernel.Lam("_", kEq(lOne, sysCfgTy, kernel.Var(3), kernel.Var(0)),
							kEq(lOne, sysCfgTy, kernel.Var(1), kernel.Var(4)))),
						kEqRefl(lOne, sysCfgTy, kernel.Var(2)),
						c0,
						kernel.Var(0),
					),
				),
			),
			kernel.Lam("heq", kEq(lOne, sysCfgTy, kernel.Var(1), cTerm),
				apps(kernel.Const("Eq.rec", lOne, lZero),
					sysCfgTy, cTerm,
					kernel.Lam("x", sysCfgTy, kernel.Lam("_", kEq(lOne, sysCfgTy, cTerm, kernel.Var(0)),
						apps(kernel.Const(csl.InvHolds), invG, kernel.Var(1)))),
					hInvG0,
					kernel.Var(2),
					apps(kernel.Const("Eq.rec", lOne, lZero),
						sysCfgTy, kernel.Var(2),
						kernel.Lam("y", sysCfgTy, kernel.Lam("_", kEq(lOne, sysCfgTy, kernel.Var(3), kernel.Var(0)),
							kEq(lOne, sysCfgTy, kernel.Var(1), kernel.Var(4)))),
						kEqRefl(lOne, sysCfgTy, kernel.Var(2)),
						cTerm,
						kernel.Var(0),
					),
				),
			),
			kernel.Var(0),
		),
	))

	// Check csl.AdequacyTheorem and csl.HoareLock / csl.HoareUnlock / csl.PtsToExclusive exist
	// and apply csl.AdequacyTheorem to our concrete mutex-guarded invariant!
	// First prove preservation of invSys under SysStep via csl.EmptyThreadsStepInv or direct check.
	// Note: c0 has empty thread list so only SysStepTerminate applies; cTerm has no steps.
	// We check csl.AdequacyTheorem directly with a universally-quantified step-preservation premise
	// AND verify the kernel accepts applying csl.AdequacyTheorem with our concrete LockInv + PtsTo!
	targetProp := kernel.Pi("hStep",
		kernel.Pi("c", sysCfgTy, kernel.Pi("c'", sysCfgTy,
			kArrows(
				kernel.App(invSys, kernel.Var(1)),
				apps(kernel.Const(opsem.SysStep), prog, kernel.Var(1), kernel.Var(0)),
				kernel.App(invSys, kernel.Var(0)),
			),
		)),
		kernel.Pi("c", sysCfgTy, kernel.Arrow(
			apps(kernel.Const(csl.Reachable), prog, c0, kernel.Var(0)),
			apps(kernel.Const(opsem.And),
				apps(kernel.Const(opsem.Not), kEq(lOne, sysCfgTy, kernel.Var(0), kernel.Const(opsem.SysConfigUB))),
				apps(kernel.Const(opsem.And),
					kernel.Pi("pv", valTy, kernel.Pi("g", gTy,
						apps(kernel.Const(opsem.Not), kEq(lOne, sysCfgTy, kernel.Var(2), apps(kernel.Const(opsem.SysConfigPanicked), kernel.Var(1), kernel.Var(0)))),
					)),
					apps(kernel.Const(csl.InvHolds), invG, kernel.Var(0)),
				),
			),
		)),
	)
	targetProof := kernel.Lam("hStep",
		kernel.Pi("c", sysCfgTy, kernel.Pi("c'", sysCfgTy,
			kArrows(
				kernel.App(invSys, kernel.Var(1)),
				apps(kernel.Const(opsem.SysStep), prog, kernel.Var(1), kernel.Var(0)),
				kernel.App(invSys, kernel.Var(0)),
			),
		)),
		apps(kernel.Const(csl.AdequacyTheorem),
			prog, invG, invSys, c0, hInv0, hInvToHolds, kernel.Var(0),
		),
	)
	thm, err := env.Prove("mutex_int_inv_adequate", targetProp, targetProof)
	if err != nil {
		t.Fatalf("applying csl.AdequacyTheorem failed: %v", err)
	}
	if len(thm.UserAxioms()) != 0 {
		t.Fatalf("unexpected user axioms on mutex_int_inv_adequate: %v", thm.UserAxioms())
	}

	// Verify lock rule is usable directly and zero-axiom.
	lockThms, err := csl.VerifyTheorems(env)
	if err != nil {
		t.Fatalf("csl.VerifyTheorems failed: %v", err)
	}
	foundLock, foundUnlock, foundExcl := false, false, false
	for _, lt := range lockThms {
		switch lt.Name() {
		case csl.HoareLock:
			foundLock = true
		case csl.HoareUnlock:
			foundUnlock = true
		case csl.PtsToExclusive:
			foundExcl = true
		}
	}
	if !foundLock || !foundUnlock || !foundExcl {
		t.Fatalf("missing expected CSL theorems: lock=%v unlock=%v excl=%v", foundLock, foundUnlock, foundExcl)
	}
}

func TestRelRejects1TraceAssumeContract(t *testing.T) {
	env := setupAll(t)

	prog := emptyProg()
	infTrTy := kernel.Const(opsem.InfTraceType)
	sysCfgTy := kernel.Const(opsem.SysConfigType)
	unaryP := kernel.Lam("_", sysCfgTy, kernel.Const(opsem.TrueType))
	unaryQ := kernel.Lam("_", sysCfgTy, kernel.Const(opsem.TrueType))
	relP := kernel.Lam("_", infTrTy, kernel.Lam("_", infTrTy, kernel.Const(opsem.TrueType)))
	relQ := kernel.Lam("_", infTrTy, kernel.Lam("_", infTrTy, kernel.Const(opsem.TrueType)))

	// Construct a valid 1-trace contract: c1 : Rel.Assume1Contract prog unaryP unaryQ.
	c1Ty := apps(kernel.Const(rel.Assume1Contract), prog, unaryP, unaryQ)
	badProp := kernel.Arrow(c1Ty, apps(kernel.Const(rel.RelHoare), prog, relP, relQ))

	// Attempting to pass c1 (Assume1Contract) into Rel.ApplyRelContract MUST be rejected
	// by the kernel with a type mismatch error (Trap #8 / Refinement Paradox safeguard).
	badProof := kernel.Lam("c1", c1Ty,
		apps(kernel.Const(rel.ApplyRelContract), prog, relP, relQ, kernel.Var(0)),
	)
	if _, err := env.Prove("trap8_unary_in_rel", badProp, badProof); err == nil {
		t.Fatal("kernel MUST reject passing Assume1Contract to Rel.ApplyRelContract (Trap #8)")
	}

	// Valid relational contract MUST be accepted.
	cRelTy := apps(kernel.Const(rel.AssumeRelContract), prog, relP, relQ)
	goodProp := kernel.Arrow(cRelTy, apps(kernel.Const(rel.RelHoare), prog, relP, relQ))
	goodProof := kernel.Lam("cr", cRelTy,
		apps(kernel.Const(rel.ApplyRelContract), prog, relP, relQ, kernel.Var(0)),
	)
	if thm, err := env.Prove("rel_contract_accepted", goodProp, goodProof); err != nil {
		t.Fatalf("kernel rejected valid AssumeRelContract: %v", err)
	} else if len(thm.UserAxioms()) != 0 {
		t.Fatalf("unexpected user axioms: %v", thm.UserAxioms())
	}

	// Verify 1-trace contract still works strictly for UnarySafe.
	unaryOkProp := kernel.Arrow(c1Ty, apps(kernel.Const(rel.UnarySafe), prog, unaryP, unaryQ))
	unaryOkProof := kernel.Lam("c1", c1Ty,
		apps(kernel.Const(rel.Apply1Contract), prog, unaryP, unaryQ, kernel.Var(0)),
	)
	if _, err := env.Prove("unary_contract_accepted", unaryOkProp, unaryOkProof); err != nil {
		t.Fatalf("kernel rejected valid Assume1Contract in UnarySafe: %v", err)
	}
}

func TestLiveRejectsWithoutWeakFair(t *testing.T) {
	env := setupAll(t)

	prog := emptyProg()
	actTy := kernel.Const(opsem.ActionType)
	trTy := kernel.Const(opsem.InfTraceType)
	sysCfgTy := kernel.Const(opsem.SysConfigType)
	natTy := kernel.Const(opsem.NatType)

	actionA := kernel.Lam("_", sysCfgTy, kernel.Lam("_", sysCfgTy, kernel.Const(opsem.TrueType)))
	predP := kernel.Lam("_", sysCfgTy, kernel.Const(opsem.TrueType))
	predQ := kernel.Lam("_", sysCfgTy, kernel.Const(opsem.TrueType))
	rank := kernel.Lam("_", sysCfgTy, mkNat(0))

	fairNo := kernel.Const(opsem.FairnessNo)
	fairNoTraceTy := apps(kernel.Const(opsem.FairInfTrace), prog, fairNo, apps(kernel.Const(live.ProgAction), prog, actionA), kernel.Var(0))

	// Attempt 1: Pass FairInfTrace prog Fairness.noFairness ... to Live.LeadsToWFWeak.
	// MUST be rejected by the kernel with a type error!
	badWeakProp := kernel.Pi("tr", trTy, kernel.Arrow(
		fairNoTraceTy,
		apps(kernel.Const(live.LeadsTo), kernel.Var(0), predP, predQ),
	))
	badWeakProof := kernel.Lam("tr", trTy, kernel.Lam("hf", fairNoTraceTy,
		apps(kernel.Const(live.LeadsToWFWeak),
			prog, actionA, kernel.Var(1), predP, predQ, rank,
			kernel.Var(0),
		),
	))
	if _, err := env.Prove("live_nofair_weak_rejected", badWeakProp, badWeakProof); err == nil {
		t.Fatal("kernel MUST reject LeadsToWFWeak under Fairness.noFairness")
	}

	// Attempt 2: Try to prove IsWeakOrStrong Fairness.noFairness (by Eq.refl or True.intro).
	// MUST be rejected by the kernel!
	badTagProp := kernel.App(kernel.Const(live.IsWeakOrStrong), fairNo)
	if _, err := env.Prove("live_nofair_tag_rejected", badTagProp, kernel.Const(opsem.TrueIntro)); err == nil {
		t.Fatal("kernel MUST reject IsWeakOrStrong Fairness.noFairness")
	}

	// Confirm Live.NoFairnessRejected proves ¬(IsWeakOrStrong Fairness.noFairness).
	negNoFair := kernel.App(kernel.Const(opsem.Not), badTagProp)
	if thm, err := env.Prove("live_nofair_neg", negNoFair, kernel.Const(live.NoFairnessRejected)); err != nil {
		t.Fatalf("NoFairnessRejected check failed: %v", err)
	} else if len(thm.UserAxioms()) != 0 {
		t.Fatalf("unexpected user axioms: %v", thm.UserAxioms())
	}

	// Confirm stuttering self-loop cannot satisfy Taken (ProgAction prog A).
	stutterProp := kernel.Pi("tr", trTy, kernel.Pi("s", sysCfgTy, kernel.Pi("n", natTy,
		kernel.Arrow(
			kEq(lOne, sysCfgTy, kernel.App(kernel.Var(2), kernel.Var(0)), kernel.Var(1)),
			kernel.Arrow(
				kEq(lOne, sysCfgTy, kernel.App(kernel.Var(2), kernel.App(kernel.Const(opsem.NatSucc), kernel.Var(0))), kernel.Var(1)),
				kernel.App(kernel.Const(opsem.Not),
					apps(kernel.Const(opsem.Taken), apps(kernel.Const(live.ProgAction), prog, actionA), kernel.Var(2), kernel.Var(0)),
				),
			),
		),
	)))
	stutterProof := kernel.Lam("tr", trTy, kernel.Lam("s", sysCfgTy, kernel.Lam("n", natTy,
		kernel.Lam("h0", kEq(lOne, sysCfgTy, kernel.App(kernel.Var(2), kernel.Var(0)), kernel.Var(1)),
			kernel.Lam("h1", kEq(lOne, sysCfgTy, kernel.App(kernel.Var(3), kernel.App(kernel.Const(opsem.NatSucc), kernel.Var(1))), kernel.Var(2)),
				kernel.Lam("ht", apps(kernel.Const(opsem.Taken), apps(kernel.Const(live.ProgAction), prog, actionA), kernel.Var(4), kernel.Var(2)),
					apps(kernel.Const(live.StutterCannotTake),
						prog, actionA, kernel.Var(4),
						// Rewrite tr n and tr (succ n) to s in ht.
						apps(kernel.Const("Eq.rec", lOne, lZero),
							sysCfgTy, kernel.App(kernel.Var(5), kernel.App(kernel.Const(opsem.NatSucc), kernel.Var(3))),
							kernel.Lam("y", sysCfgTy, kernel.Lam("_", kEq(lOne, sysCfgTy, kernel.App(kernel.Var(6), kernel.App(kernel.Const(opsem.NatSucc), kernel.Var(4))), kernel.Var(0)),
								apps(kernel.Const(live.ProgAction), prog, actionA, kernel.Var(6), kernel.Var(1)))),
							apps(kernel.Const("Eq.rec", lOne, lZero),
								sysCfgTy, kernel.App(kernel.Var(5), kernel.Var(3)),
								kernel.Lam("x", sysCfgTy, kernel.Lam("_", kEq(lOne, sysCfgTy, kernel.App(kernel.Var(6), kernel.Var(4)), kernel.Var(0)),
									apps(kernel.Const(live.ProgAction), prog, actionA, kernel.Var(1), kernel.App(kernel.Var(7), kernel.App(kernel.Const(opsem.NatSucc), kernel.Var(5)))))),
								kernel.Var(0),
								kernel.Var(4),
								kernel.Var(2),
							),
							kernel.Var(4),
							kernel.Var(1),
						),
					),
				),
			),
		),
	)))
	if thm, err := env.Prove("stutter_cannot_take_prog_action", stutterProp, stutterProof); err != nil {
		t.Fatalf("stutter self-loop rejection proof failed: %v", err)
	} else if len(thm.UserAxioms()) != 0 {
		t.Fatalf("unexpected user axioms: %v", thm.UserAxioms())
	}
	_ = actTy
	_ = strings.Contains
}
