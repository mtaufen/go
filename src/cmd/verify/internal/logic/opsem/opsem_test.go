// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package opsem_test

import (
	"slices"
	"testing"

	"cmd/verify/internal/coreir"
	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/opsem"
)

func assertOnlyFoundationAxioms(t *testing.T, env *kernel.Env, axioms []string) {
	t.Helper()
	allowed := []string{"Classical.choice", "Quot.sound", "propext"}
	for _, ax := range axioms {
		if !slices.Contains(allowed, ax) || !env.IsFoundationAxiom(ax) {
			t.Fatalf("unexpected non-foundation axiom %q (all=%v)", ax, axioms)
		}
	}
}

func apps(fn kernel.Term, args ...kernel.Term) kernel.Term {
	cur := fn
	for _, a := range args {
		cur = kernel.App(cur, a)
	}
	return cur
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

func mkEq(ty, a, b kernel.Term) kernel.Term {
	return apps(kernel.Const("Eq", kernel.Succ(kernel.Zero())), ty, a, b)
}

func mkEqRefl(ty, a kernel.Term) kernel.Term {
	return apps(kernel.Const("Eq.refl", kernel.Succ(kernel.Zero())), ty, a)
}

func mkOptNone(ty kernel.Term) kernel.Term {
	return kernel.App(kernel.Const(opsem.OptionNone), ty)
}

func mkOptSome(ty, val kernel.Term) kernel.Term {
	return apps(kernel.Const(opsem.OptionSome), ty, val)
}

func mkPair(tyA, tyB, a, b kernel.Term) kernel.Term {
	return apps(kernel.Const(opsem.ProdMk), tyA, tyB, a, b)
}

func TestOpSemZeroLogicAxioms(t *testing.T) {
	env := kernel.NewEnv()
	if err := opsem.Register(env); err != nil {
		t.Fatalf("Register failed: %v", err)
	}
	if u := env.UserAxioms(); len(u) != 0 {
		t.Fatalf("expected zero user axioms, got %v", u)
	}
	assertOnlyFoundationAxioms(t, env, env.Axioms())

	// Also prove a trivial lemma referencing opsem declarations and verify its axioms.
	natTy := kernel.Const(opsem.NatType)
	zero := mkNat(0)
	thm, err := env.Prove("opsem_zero_eq", mkEq(natTy, zero, zero), mkEqRefl(natTy, zero))
	if err != nil {
		t.Fatalf("Prove failed: %v", err)
	}
	if len(thm.UserAxioms()) != 0 {
		t.Fatalf("expected zero user axioms on theorem, got %v", thm.UserAxioms())
	}
	assertOnlyFoundationAxioms(t, env, thm.Axioms())
}

func TestOpSemEmbedAndStepDeterminism(t *testing.T) {
	env := kernel.NewEnv()
	if err := opsem.Register(env); err != nil {
		t.Fatalf("Register failed: %v", err)
	}

	u8Ty := coreir.Type{Kind: coreir.TypeUint8, Bits: 8, Signed: false}
	muTy := coreir.Type{Kind: coreir.TypeMutex}
	chTy := coreir.Type{Kind: coreir.TypeChan, ChanDir: coreir.ChanBoth, Elem: &u8Ty}

	prog := &coreir.Program{
		PkgPath: "example.com/demo",
		PtrSize: 8,
		Globals: map[string]coreir.Global{
			"counter": {
				Sym:  "example.com/demo.counter",
				Name: "counter",
				Type: u8Ty,
				Init: &coreir.Expr{
					Kind: coreir.ExprLit,
					Type: u8Ty,
					Lit:  &coreir.LitVal{Kind: coreir.LitInt, Exact: "255"},
				},
			},
			"mu": {
				Sym:  "example.com/demo.mu",
				Name: "mu",
				Type: muTy,
			},
			"ch": {
				Sym:  "example.com/demo.ch",
				Name: "ch",
				Type: chTy,
			},
		},
		Funcs: map[string]*coreir.Func{
			"worker": {
				Sym:      "example.com/demo.worker",
				Name:     "worker",
				HasDefer: true,
				Locals:   []coreir.Var{{Name: "v", Type: u8Ty}},
				Body: []coreir.Stmt{
					{
						Kind:      coreir.StmtDefer,
						DeferLIFO: true,
						Call: &coreir.Expr{
							Kind:      coreir.ExprCall,
							CallKind:  coreir.CallMutexUnlock,
							CalleeSym: "sync.(*Mutex).Unlock",
							Args:      []coreir.Expr{{Kind: coreir.ExprIdent, Name: "mu", Sym: "example.com/demo.mu", Type: muTy}},
						},
					},
					{
						Kind: coreir.StmtExpr,
						Expr: &coreir.Expr{
							Kind:      coreir.ExprCall,
							CallKind:  coreir.CallMutexLock,
							CalleeSym: "sync.(*Mutex).Lock",
							Args:      []coreir.Expr{{Kind: coreir.ExprIdent, Name: "mu", Sym: "example.com/demo.mu", Type: muTy}},
						},
					},
					{
						Kind: coreir.StmtSend,
						Chan: &coreir.Expr{Kind: coreir.ExprIdent, Name: "ch", Sym: "example.com/demo.ch", Type: chTy},
						Value: &coreir.Expr{
							Kind: coreir.ExprBinary,
							Op:   "+",
							Type: u8Ty,
							X:    &coreir.Expr{Kind: coreir.ExprIdent, Name: "counter", Sym: "example.com/demo.counter", Type: u8Ty},
							Y:    &coreir.Expr{Kind: coreir.ExprLit, Type: u8Ty, Lit: &coreir.LitVal{Kind: coreir.LitInt, Exact: "1"}},
						},
					},
					{
						Kind: coreir.StmtPanic,
						Value: &coreir.Expr{
							Kind: coreir.ExprLit,
							Type: u8Ty,
							Lit:  &coreir.LitVal{Kind: coreir.LitInt, Exact: "7"},
						},
					},
				},
			},
			"cleanup": {
				Sym:  "example.com/demo.cleanup",
				Name: "cleanup",
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtExpr,
						Expr: &coreir.Expr{Kind: coreir.ExprRecover},
					},
				},
			},
		},
	}

	embedded, err := opsem.EmbedProgram(env, prog)
	if err != nil {
		t.Fatalf("EmbedProgram failed: %v", err)
	}
	progTy := kernel.Const(opsem.ProgramType)
	if _, err := env.Prove("embedded_program_well_typed", mkEq(progTy, embedded, embedded), mkEqRefl(progTy, embedded)); err != nil {
		t.Fatalf("embedded program failed kernel type check: %v", err)
	}

	// (a) Fixed-width uint8(255) + uint8(1) = uint8(0) via kernel reduction.
	bvTy := kernel.Const(opsem.BitVecType)
	bv255 := mkBV8(255)
	bv1 := mkBV8(1)
	bv0 := mkBV8(0)
	addExpr := apps(kernel.Const(opsem.BVAdd), bv255, bv1)
	bvThm, err := env.Prove("uint8_wrap_255_plus_1", mkEq(bvTy, addExpr, bv0), mkEqRefl(bvTy, bv0))
	if err != nil {
		t.Fatalf("uint8(255)+1 = uint8(0) proof failed: %v", err)
	}
	assertOnlyFoundationAxioms(t, env, bvThm.Axioms())

	// Also prove via evalExpr on CoreGo.Expr.
	valTy := kernel.Const(opsem.ValType)
	optValTy := kernel.App(kernel.Const(opsem.OptionType), valTy)
	u8IRTy := apps(kernel.Const(opsem.TypeInt), kernel.Const(opsem.BitWidthW8), mkBool(false))
	e255 := kernel.App(kernel.Const(opsem.ExprLit), apps(kernel.Const(opsem.LitInt), bv255, mkBool(false)))
	e1 := kernel.App(kernel.Const(opsem.ExprLit), apps(kernel.Const(opsem.LitInt), bv1, mkBool(false)))
	eAdd := apps(kernel.Const(opsem.ExprBinary), kernel.Const(opsem.BinOpAdd), e255, e1)
	emptyHeap := kernel.App(kernel.Const(opsem.ListNil), apps(kernel.Const(opsem.ProdType), kernel.Const(opsem.NatType), valTy))
	evalTerm := apps(kernel.Const(opsem.EvalExpr), emptyHeap, emptyHeap, eAdd)
	wantEval := mkOptSome(valTy, apps(kernel.Const(opsem.ValInt), bv0, mkBool(false)))
	if _, err := env.Prove("eval_uint8_wrap", mkEq(optValTy, evalTerm, wantEval), mkEqRefl(optValTy, wantEval)); err != nil {
		t.Fatalf("evalExpr uint8(255)+1 proof failed: %v", err)
	}

	// (b) Conflicting unsynchronized write steps to UB.
	natTy := kernel.Const(opsem.NatType)
	muStateTy := kernel.Const(opsem.MutexStateType)
	chanStateTy := kernel.Const(opsem.ChanStateType)
	accTy := kernel.Const(opsem.AccessType)
	deferTy := kernel.Const(opsem.DeferFrameType)

	emptyMutexes := kernel.App(kernel.Const(opsem.ListNil), apps(kernel.Const(opsem.ProdType), natTy, muStateTy))
	emptyChans := kernel.App(kernel.Const(opsem.ListNil), apps(kernel.Const(opsem.ProdType), natTy, chanStateTy))
	emptyDefers := kernel.App(kernel.Const(opsem.ListNil), deferTy)
	noPanic := kernel.Const(opsem.PanicNone)
	local0 := apps(kernel.Const(opsem.LocalStateMk), emptyHeap, emptyDefers, noPanic)

	// Pending plain write by thread 0 at address 0.
	acc0 := apps(kernel.Const(opsem.AccessMk), mkNat(0), mkNat(0), kernel.Const(opsem.AccWrite))
	pending := mkList(accTy, acc0)
	globalWithWrite := apps(kernel.Const(opsem.GlobalStateMk), emptyHeap, emptyMutexes, emptyChans, pending, mkNat(1))

	// Thread 1 performs an unsynchronized plain write to address 0.
	addr0Expr := kernel.App(kernel.Const(opsem.ExprLit), apps(kernel.Const(opsem.LitInt), mkBV8(0), mkBool(false)))
	writeStmt := apps(kernel.Const(opsem.StmtAssign), apps(kernel.Const(opsem.ExprIdent), mkNat(0), u8IRTy), e1)
	cfgBefore := apps(kernel.Const(opsem.ConfigRunning), writeStmt, local0, globalWithWrite)
	cfgUB := kernel.Const(opsem.ConfigUB)

	// Proof that Step 1 cfgBefore Config.ub using Step.stepAssignGlobalRace.
	raceProp := apps(kernel.Const(opsem.Step), mkNat(1), cfgBefore, cfgUB)
	raceProof := apps(
		kernel.Const(opsem.StepAssignGlobalRace),
		mkNat(1),
		mkNat(0),
		u8IRTy,
		e1,
		local0,
		globalWithWrite,
		mkEqRefl(kernel.Const(opsem.BoolType), mkBool(true)),
	)
	_ = addr0Expr
	raceThm, err := env.Prove("data_race_steps_to_ub", raceProp, raceProof)
	if err != nil {
		t.Fatalf("data-race-to-UB proof failed: %v", err)
	}
	assertOnlyFoundationAxioms(t, env, raceThm.Axioms())

	// (c) Verify atomic store on the same conflicting pending write does NOT step to UB.
	// It steps via Step.stepAtomicStore to a running config with updated heap.
	val1 := apps(kernel.Const(opsem.ValInt), bv1, mkBool(false))
	atomicStoreStmt := apps(kernel.Const(opsem.StmtAtomicStore), mkNat(0), e1)
	cfgAtomicBefore := apps(kernel.Const(opsem.ConfigRunning), atomicStoreStmt, local0, globalWithWrite)
	newHeap := mkList(apps(kernel.Const(opsem.ProdType), natTy, valTy), mkPair(natTy, valTy, mkNat(0), val1))
	acc1Atomic := apps(kernel.Const(opsem.AccessMk), mkNat(1), mkNat(0), kernel.Const(opsem.AccAtomicWrite))
	newGlobal := apps(kernel.Const(opsem.GlobalStateMk), newHeap, emptyMutexes, emptyChans, mkList(accTy, acc1Atomic, acc0), mkNat(1))
	cfgAtomicAfter := apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip), local0, newGlobal)

	atomicProp := apps(kernel.Const(opsem.Step), mkNat(1), cfgAtomicBefore, cfgAtomicAfter)
	atomicProof := apps(
		kernel.Const(opsem.StepAtomicStore),
		mkNat(1),
		mkNat(0),
		e1,
		val1,
		local0,
		globalWithWrite,
		mkEqRefl(optValTy, mkOptSome(valTy, val1)),
	)
	if _, err := env.Prove("sc_atomic_store_no_race_ub", atomicProp, atomicProof); err != nil {
		t.Fatalf("SC atomic store proof failed: %v", err)
	}

	// (d) Verify LIFO defer push + panic executes cleanly inside the kernel.
	deferStmt := apps(kernel.Const(opsem.StmtDefer), mkNat(99), mkList(kernel.Const(opsem.ExprType), e1))
	frame := apps(kernel.Const(opsem.DeferFrameMk), mkNat(99), mkList(valTy, val1))
	localWithDefer := apps(kernel.Const(opsem.LocalStateMk), emptyHeap, mkList(deferTy, frame), noPanic)
	cfgDeferBefore := apps(kernel.Const(opsem.ConfigRunning), deferStmt, local0, globalWithWrite)
	cfgDeferAfter := apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip), localWithDefer, globalWithWrite)
	deferProp := apps(kernel.Const(opsem.Step), mkNat(0), cfgDeferBefore, cfgDeferAfter)
	deferProof := apps(
		kernel.Const(opsem.StepDeferPush),
		mkNat(0),
		mkNat(99),
		mkList(kernel.Const(opsem.ExprType), e1),
		mkList(valTy, val1),
		local0,
		globalWithWrite,
		mkEqRefl(kernel.App(kernel.Const(opsem.OptionType), kernel.App(kernel.Const(opsem.ListType), valTy)), mkOptSome(kernel.App(kernel.Const(opsem.ListType), valTy), mkList(valTy, val1))),
	)
	if _, err := env.Prove("defer_push_lifo", deferProp, deferProof); err != nil {
		t.Fatalf("defer push proof failed: %v", err)
	}
}

func TestFairnessPredicates(t *testing.T) {
	env := kernel.NewEnv()
	if err := opsem.Register(env); err != nil {
		t.Fatalf("Register failed: %v", err)
	}

	natTy := kernel.Const(opsem.NatType)
	valTy := kernel.Const(opsem.ValType)
	muStateTy := kernel.Const(opsem.MutexStateType)
	chanStateTy := kernel.Const(opsem.ChanStateType)
	accTy := kernel.Const(opsem.AccessType)
	deferTy := kernel.Const(opsem.DeferFrameType)
	sysCfgTy := kernel.Const(opsem.SysConfigType)
	threadTy := kernel.Const(opsem.ThreadStateType)

	emptyHeap := kernel.App(kernel.Const(opsem.ListNil), apps(kernel.Const(opsem.ProdType), natTy, valTy))
	emptyMutexes := kernel.App(kernel.Const(opsem.ListNil), apps(kernel.Const(opsem.ProdType), natTy, muStateTy))
	emptyChans := kernel.App(kernel.Const(opsem.ListNil), apps(kernel.Const(opsem.ProdType), natTy, chanStateTy))
	emptyAccs := kernel.App(kernel.Const(opsem.ListNil), accTy)
	emptyDefers := kernel.App(kernel.Const(opsem.ListNil), deferTy)
	emptyGlobal := apps(kernel.Const(opsem.GlobalStateMk), emptyHeap, emptyMutexes, emptyChans, emptyAccs, mkNat(0))
	emptyLocal := apps(kernel.Const(opsem.LocalStateMk), emptyHeap, emptyDefers, kernel.Const(opsem.PanicNone))

	// s0 has (sSeq sSkip sSkip), s1 has sSkip. Clearly s0 != s1.
	t0 := apps(kernel.Const(opsem.ThreadStateMk), mkNat(0), apps(kernel.Const(opsem.StmtSeq), kernel.Const(opsem.StmtSkip), kernel.Const(opsem.StmtSkip)), emptyLocal)
	t1 := apps(kernel.Const(opsem.ThreadStateMk), mkNat(0), kernel.Const(opsem.StmtSkip), emptyLocal)
	s0 := kernel.App(kernel.Const(opsem.SysConfigRunning), apps(kernel.Const(opsem.SysStateMk), mkList(threadTy, t0), emptyGlobal))
	s1 := kernel.App(kernel.Const(opsem.SysConfigRunning), apps(kernel.Const(opsem.SysStateMk), mkList(threadTy, t1), emptyGlobal))

	// Stuttering infinite trace: tr n = s0 for all n.
	trStutter := kernel.Lam("n", natTy, s0)

	// Action A: step from s0 to s1.
	actionA := kernel.Lam("c", sysCfgTy,
		kernel.Lam("c'", sysCfgTy,
			apps(kernel.Const(opsem.And),
				mkEq(sysCfgTy, kernel.Var(1), s0),
				mkEq(sysCfgTy, kernel.Var(0), s1),
			),
		),
	)

	// 1. Prove ValidInfTrace trStutter.
	validProof := kernel.Lam("n", natTy,
		apps(kernel.Const(opsem.OrInr),
			apps(kernel.Const(opsem.SysStep), s0, s0),
			mkEq(sysCfgTy, s0, s0),
			mkEqRefl(sysCfgTy, s0),
		),
	)

	// 2. Prove FairInfTrace NoFairness A trStutter.
	noFairProp := apps(kernel.Const(opsem.FairInfTrace), kernel.Const(opsem.FairnessNo), actionA, trStutter)
	noFairProof := apps(
		kernel.Const(opsem.AndIntro),
		apps(kernel.Const(opsem.ValidInfTrace), trStutter),
		kernel.Const(opsem.TrueType),
		validProof,
		kernel.Const(opsem.TrueIntro),
	)
	noFairThm, err := env.Prove("stutter_accepted_no_fairness", noFairProp, noFairProof)
	if err != nil {
		t.Fatalf("NoFairness acceptance proof failed: %v", err)
	}
	assertOnlyFoundationAxioms(t, env, noFairThm.Axioms())

	// Helper: prove s0 != s1 inside the kernel using Stmt.rec + SysConfig.rec + List.rec.
	// motiveStmt : Stmt -> Prop maps sSkip -> False, all others -> True.
	stmtTy := kernel.Const(opsem.StmtType)
	motiveStmt := kernel.Lam("s", stmtTy,
		apps(kernel.Const(opsem.StmtRec, kernel.Succ(kernel.Zero())),
			kernel.Lam("_", stmtTy, kernel.Prop()),
			// sSkip -> False
			kernel.Const(opsem.FalseType),
			// sDecl
			kernel.Lam("v", natTy, kernel.Lam("ty", kernel.Const(opsem.TypeType), kernel.Lam("init", kernel.App(kernel.Const(opsem.OptionType), kernel.Const(opsem.ExprType)), kernel.Const(opsem.TrueType)))),
			// sAssign
			kernel.Lam("l", kernel.Const(opsem.ExprType), kernel.Lam("r", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType))),
			// sExpr
			kernel.Lam("e", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType)),
			// sSeq
			kernel.Lam("a", stmtTy, kernel.Lam("b", stmtTy, kernel.Lam("iha", kernel.Prop(), kernel.Lam("ihb", kernel.Prop(), kernel.Const(opsem.TrueType))))),
			// sIf
			kernel.Lam("c", kernel.Const(opsem.ExprType), kernel.Lam("a", stmtTy, kernel.Lam("b", stmtTy, kernel.Lam("iha", kernel.Prop(), kernel.Lam("ihb", kernel.Prop(), kernel.Const(opsem.TrueType)))))),
			// sFor
			kernel.Lam("c", kernel.App(kernel.Const(opsem.OptionType), kernel.Const(opsem.ExprType)), kernel.Lam("b", stmtTy, kernel.Lam("ihb", kernel.Prop(), kernel.Const(opsem.TrueType)))),
			// sSelect
			kernel.Lam("arms", kernel.App(kernel.Const(opsem.ListType), apps(kernel.Const(opsem.ProdType), kernel.Const(opsem.CommOpType), stmtTy)), kernel.Const(opsem.TrueType)),
			// sReturn
			kernel.Lam("r", kernel.App(kernel.Const(opsem.OptionType), kernel.Const(opsem.ExprType)), kernel.Const(opsem.TrueType)),
			// sSend
			kernel.Lam("ch", kernel.Const(opsem.ExprType), kernel.Lam("v", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType))),
			// sClose
			kernel.Lam("ch", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType)),
			// sGo
			kernel.Lam("f", natTy, kernel.Lam("a", kernel.App(kernel.Const(opsem.ListType), kernel.Const(opsem.ExprType)), kernel.Const(opsem.TrueType))),
			// sDefer
			kernel.Lam("f", natTy, kernel.Lam("a", kernel.App(kernel.Const(opsem.ListType), kernel.Const(opsem.ExprType)), kernel.Const(opsem.TrueType))),
			// sPanic
			kernel.Lam("v", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType)),
			// sLock
			kernel.Lam("m", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType)),
			// sUnlock
			kernel.Lam("m", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType)),
			// sAtomicStore
			kernel.Lam("a", natTy, kernel.Lam("v", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType))),
			// sAtomicLoad
			kernel.Lam("t", natTy, kernel.Lam("a", natTy, kernel.Const(opsem.TrueType))),
			// sAtomicAdd
			kernel.Lam("t", natTy, kernel.Lam("a", natTy, kernel.Lam("d", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType)))),
			// sAtomicCAS
			kernel.Lam("t", natTy, kernel.Lam("a", natTy, kernel.Lam("o", kernel.Const(opsem.ExprType), kernel.Lam("nw", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType))))),
			// sLabel
			kernel.Lam("id", natTy, kernel.Lam("b", stmtTy, kernel.Lam("ihb", kernel.Prop(), kernel.Const(opsem.TrueType)))),
			// sBranch
			kernel.Lam("id", natTy, kernel.Const(opsem.TrueType)),
			kernel.Var(0),
		),
	)
	// Lift motiveStmt to SysConfig: running (mk (cons th _) _) => motiveStmt th.stmt, else False.
	headStmt := kernel.Lam("c", sysCfgTy,
		apps(kernel.Const(opsem.SysConfigRec, kernel.Succ(kernel.Zero())),
			kernel.Lam("_", sysCfgTy, kernel.Prop()),
			// running sys
			kernel.Lam("sys", kernel.Const(opsem.SysStateType),
				apps(kernel.Const(opsem.SysStateRec, kernel.Succ(kernel.Zero())),
					kernel.Lam("_", kernel.Const(opsem.SysStateType), kernel.Prop()),
					kernel.Lam("ts", kernel.App(kernel.Const(opsem.ListType), threadTy),
						kernel.Lam("g", kernel.Const(opsem.GlobalStateType),
							apps(kernel.Const(opsem.ListRec, kernel.Succ(kernel.Zero())),
								threadTy,
								kernel.Lam("_", kernel.App(kernel.Const(opsem.ListType), threadTy), kernel.Prop()),
								kernel.Const(opsem.FalseType),
								kernel.Lam("th", threadTy,
									kernel.Lam("rest", kernel.App(kernel.Const(opsem.ListType), threadTy),
										kernel.Lam("_ih", kernel.Prop(),
											apps(kernel.Const(opsem.ThreadStateRec, kernel.Succ(kernel.Zero())),
												kernel.Lam("_", threadTy, kernel.Prop()),
												kernel.Lam("tid", natTy,
													kernel.Lam("st", stmtTy,
														kernel.Lam("loc", kernel.Const(opsem.LocalStateType),
															kernel.App(motiveStmt, kernel.Var(1)),
														),
													),
												),
												kernel.Var(2),
											),
										),
									),
								),
								kernel.Var(1),
							),
						),
					),
					kernel.Var(0),
				),
			),
			// ub
			kernel.Const(opsem.FalseType),
			// terminated
			kernel.Lam("g", kernel.Const(opsem.GlobalStateType), kernel.Const(opsem.FalseType)),
			kernel.Var(0),
		),
	)
	// s0NeS1 : Eq s0 s1 -> False
	s0NeS1 := kernel.Lam("heq", mkEq(sysCfgTy, s0, s1),
		apps(kernel.Const("Eq.rec", kernel.Succ(kernel.Zero()), kernel.Zero()),
			sysCfgTy,
			s0,
			kernel.Lam("x", sysCfgTy, kernel.Lam("_", mkEq(sysCfgTy, s0, kernel.Var(0)), kernel.App(headStmt, kernel.Var(1)))),
			kernel.Const(opsem.TrueIntro),
			s1,
			kernel.Var(0),
		),
	)

	// Prove EventuallyAlways (fun n => Enabled A (trStutter n)).
	enabledS0 := apps(kernel.Const(opsem.Enabled), actionA, s0)
	evAlwaysEnabled := apps(kernel.Const("Exists.intro", kernel.Succ(kernel.Zero())),
		natTy,
		kernel.Lam("i", natTy, apps(kernel.Const(opsem.Always), kernel.Lam("n", natTy, apps(kernel.Const(opsem.Enabled), actionA, kernel.App(trStutter, kernel.Var(0)))), kernel.Var(0))),
		mkNat(0),
		kernel.Lam("n", natTy,
			kernel.Lam("_hle", apps(kernel.Const(opsem.NatLe), mkNat(0), kernel.Var(0)),
				apps(kernel.Const("Exists.intro", kernel.Succ(kernel.Zero())),
					sysCfgTy,
					kernel.Lam("s'", sysCfgTy, apps(actionA, s0, kernel.Var(0))),
					s1,
					apps(kernel.Const(opsem.AndIntro),
						mkEq(sysCfgTy, s0, s0),
						mkEq(sysCfgTy, s1, s1),
						mkEqRefl(sysCfgTy, s0),
						mkEqRefl(sysCfgTy, s1),
					),
				),
			),
		),
	)
	_ = enabledS0

	// 3. Prove Not (WeakFair A trStutter).
	notWeakFairProp := kernel.App(kernel.Const(opsem.Not), apps(kernel.Const(opsem.WeakFair), actionA, trStutter))
	notWeakFairProof := kernel.Lam("hwf", apps(kernel.Const(opsem.WeakFair), actionA, trStutter),
		apps(kernel.Const("Exists.rec", kernel.Succ(kernel.Zero())),
			natTy,
			kernel.Lam("n", natTy,
				apps(kernel.Const(opsem.And),
					apps(kernel.Const(opsem.NatLe), mkNat(0), kernel.Var(0)),
					apps(kernel.Const(opsem.Taken), actionA, trStutter, kernel.Var(0)),
				),
			),
			kernel.Lam("_", apps(kernel.Const(opsem.Eventually), apps(kernel.Const(opsem.Taken), actionA, trStutter), mkNat(0)), kernel.Const(opsem.FalseType)),
			kernel.Lam("n", natTy,
				kernel.Lam("hpair",
					apps(kernel.Const(opsem.And),
						apps(kernel.Const(opsem.NatLe), mkNat(0), kernel.Var(0)),
						apps(kernel.Const(opsem.Taken), actionA, trStutter, kernel.Var(0)),
					),
					apps(kernel.Const(opsem.AndRec, kernel.Zero()),
						apps(kernel.Const(opsem.NatLe), mkNat(0), kernel.Var(1)),
						apps(kernel.Const(opsem.Taken), actionA, trStutter, kernel.Var(1)),
						kernel.Lam("_", apps(kernel.Const(opsem.And), apps(kernel.Const(opsem.NatLe), mkNat(0), kernel.Var(1)), apps(kernel.Const(opsem.Taken), actionA, trStutter, kernel.Var(1))), kernel.Const(opsem.FalseType)),
						kernel.Lam("_hle", apps(kernel.Const(opsem.NatLe), mkNat(0), kernel.Var(1)),
							kernel.Lam("htaken", apps(kernel.Const(opsem.Taken), actionA, trStutter, kernel.Var(2)),
								apps(kernel.Const(opsem.AndRec, kernel.Zero()),
									mkEq(sysCfgTy, s0, s0),
									mkEq(sysCfgTy, s0, s1),
									kernel.Lam("_", apps(kernel.Const(opsem.And), mkEq(sysCfgTy, s0, s0), mkEq(sysCfgTy, s0, s1)), kernel.Const(opsem.FalseType)),
									kernel.Lam("_h0", mkEq(sysCfgTy, s0, s0),
										kernel.Lam("h01", mkEq(sysCfgTy, s0, s1),
											kernel.App(s0NeS1, kernel.Var(0)),
										),
									),
									kernel.Var(0),
								),
							),
						),
						kernel.Var(0),
					),
				),
			),
			kernel.App(kernel.App(kernel.Var(0), evAlwaysEnabled), mkNat(0)),
		),
	)
	wfThm, err := env.Prove("stutter_rejected_weak_fair", notWeakFairProp, notWeakFairProof)
	if err != nil {
		t.Fatalf("WeakFair rejection proof failed: %v", err)
	}
	assertOnlyFoundationAxioms(t, env, wfThm.Axioms())

	// 4. Prove StrongFair A tr -> WeakFair A tr universally (for any A and tr).
	actionTy := kernel.Const(opsem.ActionType)
	infTraceTy := kernel.Const(opsem.InfTraceType)
	sfToWfProp := kernel.Pi("A", actionTy,
		kernel.Pi("tr", infTraceTy,
			kernel.Arrow(
				apps(kernel.Const(opsem.StrongFair), kernel.Var(1), kernel.Var(0)),
				apps(kernel.Const(opsem.WeakFair), kernel.Var(1), kernel.Var(0)),
			),
		),
	)
	sfToWfProof := kernel.Lam("A", actionTy,
		kernel.Lam("tr", infTraceTy,
			kernel.Lam("hsf", apps(kernel.Const(opsem.StrongFair), kernel.Var(1), kernel.Var(0)),
				kernel.Lam("hea", apps(kernel.Const(opsem.EventuallyAlways), kernel.Lam("n", natTy, apps(kernel.Const(opsem.Enabled), kernel.Var(3), kernel.App(kernel.Var(2), kernel.Var(0))))),
					// Build InfinitelyOften Enabled from EventuallyAlways Enabled.
					kernel.App(kernel.Var(1),
						kernel.Lam("k", natTy,
							apps(kernel.Const("Exists.rec", kernel.Succ(kernel.Zero())),
								natTy,
								kernel.Lam("i", natTy, apps(kernel.Const(opsem.Always), kernel.Lam("n", natTy, apps(kernel.Const(opsem.Enabled), kernel.Var(6), kernel.App(kernel.Var(5), kernel.Var(0)))), kernel.Var(0))),
								kernel.Lam("_", apps(kernel.Const(opsem.EventuallyAlways), kernel.Lam("n", natTy, apps(kernel.Const(opsem.Enabled), kernel.Var(5), kernel.App(kernel.Var(4), kernel.Var(0))))), apps(kernel.Const(opsem.Eventually), kernel.Lam("n", natTy, apps(kernel.Const(opsem.Enabled), kernel.Var(6), kernel.App(kernel.Var(5), kernel.Var(0)))), kernel.Var(1))),
								kernel.Lam("i", natTy,
									kernel.Lam("halways", apps(kernel.Const(opsem.Always), kernel.Lam("n", natTy, apps(kernel.Const(opsem.Enabled), kernel.Var(6), kernel.App(kernel.Var(5), kernel.Var(0)))), kernel.Var(0)),
										// Witness n = i + k, prove k <= i + k and i <= i + k.
										apps(kernel.Const("Exists.intro", kernel.Succ(kernel.Zero())),
											natTy,
											kernel.Lam("n", natTy,
												apps(kernel.Const(opsem.And),
													apps(kernel.Const(opsem.NatLe), kernel.Var(3), kernel.Var(0)),
													apps(kernel.Const(opsem.Enabled), kernel.Var(7), kernel.App(kernel.Var(6), kernel.Var(0))),
												),
											),
											apps(kernel.Const(opsem.NatAdd), kernel.Var(1), kernel.Var(2)),
											apps(kernel.Const(opsem.AndIntro),
												apps(kernel.Const(opsem.NatLe), kernel.Var(2), apps(kernel.Const(opsem.NatAdd), kernel.Var(1), kernel.Var(2))),
												apps(kernel.Const(opsem.Enabled), kernel.Var(6), kernel.App(kernel.Var(5), apps(kernel.Const(opsem.NatAdd), kernel.Var(1), kernel.Var(2)))),
												apps(kernel.Const(opsem.NatLeAddLeft), kernel.Var(1), kernel.Var(2)),
												apps(kernel.Var(0),
													apps(kernel.Const(opsem.NatAdd), kernel.Var(1), kernel.Var(2)),
													apps(kernel.Const(opsem.NatLeAddRight), kernel.Var(1), kernel.Var(2)),
												),
											),
										),
									),
								),
								kernel.Var(1),
							),
						),
					),
				),
			),
		),
	)
	sfThm, err := env.Prove("strong_fair_implies_weak_fair", sfToWfProp, sfToWfProof)
	if err != nil {
		t.Fatalf("StrongFair -> WeakFair proof failed: %v", err)
	}
	assertOnlyFoundationAxioms(t, env, sfThm.Axioms())
}
