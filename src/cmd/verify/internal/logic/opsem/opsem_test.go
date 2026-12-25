// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package opsem_test

import (
	"slices"
	"strings"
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

func mkOptSome(ty, val kernel.Term) kernel.Term {
	return apps(kernel.Const(opsem.OptionSome), ty, val)
}

func mkPair(tyA, tyB, a, b kernel.Term) kernel.Term {
	return apps(kernel.Const(opsem.ProdMk), tyA, tyB, a, b)
}

func mkVC(pairs ...[2]int) kernel.Term {
	natTy := kernel.Const(opsem.NatType)
	items := make([]kernel.Term, len(pairs))
	for i, p := range pairs {
		items[i] = mkPair(natTy, natTy, mkNat(p[0]), mkNat(p[1]))
	}
	return mkList(apps(kernel.Const(opsem.ProdType), natTy, natTy), items...)
}

func emptyProg() kernel.Term {
	return apps(kernel.Const(opsem.ProgramMk),
		mkNat(8),
		kernel.App(kernel.Const(opsem.ListNil), kernel.Const(opsem.GlobalType)),
		kernel.App(kernel.Const(opsem.ListNil), kernel.Const(opsem.FuncType)),
	)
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
			"mu": {Sym: "example.com/demo.mu", Name: "mu", Type: muTy},
			"ch": {Sym: "example.com/demo.ch", Name: "ch", Type: chTy},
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
						Kind:   coreir.StmtAssignOp,
						Op:     "+",
						Target: &coreir.Expr{Kind: coreir.ExprIdent, Name: "counter", Sym: "example.com/demo.counter", Type: u8Ty},
						Value:  &coreir.Expr{Kind: coreir.ExprLit, Type: u8Ty, Lit: &coreir.LitVal{Kind: coreir.LitInt, Exact: "1"}},
					},
					{
						Kind: coreir.StmtFor,
						Cond: &coreir.Expr{Kind: coreir.ExprLit, Type: coreir.Type{Kind: coreir.TypeBool}, Lit: &coreir.LitVal{Kind: coreir.LitBool, Bool: true}},
						Post: &coreir.Stmt{
							Kind:   coreir.StmtAssignOp,
							Op:     "+",
							Target: &coreir.Expr{Kind: coreir.ExprIdent, Name: "v", Type: u8Ty},
							Value:  &coreir.Expr{Kind: coreir.ExprLit, Type: u8Ty, Lit: &coreir.LitVal{Kind: coreir.LitInt, Exact: "1"}},
						},
						Body: []coreir.Stmt{
							{
								Kind: coreir.StmtExpr,
								Expr: &coreir.Expr{
									Kind: coreir.ExprMake,
									Type: chTy,
									Len:  &coreir.Expr{Kind: coreir.ExprLit, Type: u8Ty, Lit: &coreir.LitVal{Kind: coreir.LitInt, Exact: "4"}},
								},
							},
						},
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
	embStr := embedded.String()
	// Verify Fix #5 (StmtAssignOp -> ExprBinary), #6a (make chan cap 4), #7a (ExprGlobal), #9b (For.Post).
	if !strings.Contains(embStr, opsem.ExprGlobal) {
		t.Fatalf("expected embedded program to lower global ident to %s", opsem.ExprGlobal)
	}
	if !strings.Contains(embStr, opsem.ExprBinary) || !strings.Contains(embStr, opsem.BinOpAdd) {
		t.Fatalf("expected embedded program to preserve StmtAssignOp as ExprBinary +")
	}
	if !strings.Contains(embStr, opsem.ExprMakeChan) {
		t.Fatalf("expected embedded program to contain ExprMakeChan with buffer capacity")
	}
	if !strings.Contains(embStr, opsem.StmtFor) || !strings.Contains(embStr, opsem.StmtSeq) {
		t.Fatalf("expected embedded program to preserve StmtFor.Post inside body")
	}

	natTy := kernel.Const(opsem.NatType)
	boolTy := kernel.Const(opsem.BoolType)
	bvTy := kernel.Const(opsem.BitVecType)
	valTy := kernel.Const(opsem.ValType)
	optValTy := kernel.App(kernel.Const(opsem.OptionType), valTy)
	u8IRTy := apps(kernel.Const(opsem.TypeInt), kernel.Const(opsem.BitWidthW8), mkBool(false))
	muStateTy := kernel.Const(opsem.MutexStateType)
	chanStateTy := kernel.Const(opsem.ChanStateType)
	vcTy := kernel.Const(opsem.VClockType)
	vcMapPairTy := apps(kernel.Const(opsem.ProdType), natTy, vcTy)
	accTy := kernel.Const(opsem.AccessType)
	deferTy := kernel.Const(opsem.DeferFrameType)
	funcTy := kernel.Const(opsem.FuncType)
	exprTy := kernel.Const(opsem.ExprType)
	stmtTy := kernel.Const(opsem.StmtType)
	commTy := kernel.Const(opsem.CommOpType)
	armTy := apps(kernel.Const(opsem.ProdType), commTy, stmtTy)
	chEntryTy := apps(kernel.Const(opsem.ProdType), valTy, vcTy)
	thTy := kernel.Const(opsem.ThreadStateType)

	emptyHeap := kernel.App(kernel.Const(opsem.ListNil), apps(kernel.Const(opsem.ProdType), natTy, valTy))
	emptyMutexes := kernel.App(kernel.Const(opsem.ListNil), apps(kernel.Const(opsem.ProdType), natTy, muStateTy))
	emptyChans := kernel.App(kernel.Const(opsem.ListNil), apps(kernel.Const(opsem.ProdType), natTy, chanStateTy))
	emptyAtomicVC := kernel.App(kernel.Const(opsem.ListNil), vcMapPairTy)
	emptyAccs := kernel.App(kernel.Const(opsem.ListNil), accTy)
	emptyDefers := kernel.App(kernel.Const(opsem.ListNil), deferTy)
	emptyFrames := kernel.App(kernel.Const(opsem.ListNil), kernel.Const(opsem.CallFrameType))
	emptyObs := kernel.App(kernel.Const(opsem.ListNil), valTy)
	emptyVC := mkVC()
	noPanic := kernel.Const(opsem.PanicNone)
	bv0, bv1, bv2, bv255 := mkBV8(0), mkBV8(1), mkBV8(2), mkBV8(255)
	val1 := apps(kernel.Const(opsem.ValInt), bv1, mkBool(false))
	e1 := kernel.App(kernel.Const(opsem.ExprLit), apps(kernel.Const(opsem.LitInt), bv1, mkBool(false)))
	e255 := kernel.App(kernel.Const(opsem.ExprLit), apps(kernel.Const(opsem.LitInt), bv255, mkBool(false)))

	// (a) Fixed-width uint8(255) + 1 = uint8(0) via bvAdd and evalExpr.
	addExpr := apps(kernel.Const(opsem.BVAdd), bv255, bv1)
	if _, err := env.Prove("uint8_wrap_255_plus_1", mkEq(bvTy, addExpr, bv0), mkEqRefl(bvTy, bv0)); err != nil {
		t.Fatalf("uint8(255)+1 = uint8(0) proof failed: %v", err)
	}
	eAdd := apps(kernel.Const(opsem.ExprBinary), kernel.Const(opsem.BinOpAdd), e255, e1)
	wantEval := mkOptSome(valTy, apps(kernel.Const(opsem.ValInt), bv0, mkBool(false)))
	if _, err := env.Prove("eval_uint8_wrap", mkEq(optValTy, apps(kernel.Const(opsem.EvalExpr), emptyHeap, emptyHeap, eAdd), wantEval), mkEqRefl(optValTy, wantEval)); err != nil {
		t.Fatalf("evalExpr uint8(255)+1 proof failed: %v", err)
	}

	// (b) Fix #11: symmetric bitsEqb.
	emptyBits := kernel.App(kernel.Const(opsem.ListNil), boolTy)
	oneZeroBit := mkList(boolTy, mkBool(false))
	if _, err := env.Prove("bits_eqb_nil_false", mkEq(boolTy, apps(kernel.Const(opsem.BitsEqb), emptyBits, oneZeroBit), mkBool(false)), mkEqRefl(boolTy, mkBool(false))); err != nil {
		t.Fatalf("bitsEqb [] [false] = false failed: %v", err)
	}
	if _, err := env.Prove("bits_eqb_false_nil", mkEq(boolTy, apps(kernel.Const(opsem.BitsEqb), oneZeroBit, emptyBits), mkBool(false)), mkEqRefl(boolTy, mkBool(false))); err != nil {
		t.Fatalf("bitsEqb [false] [] = false failed: %v", err)
	}
	if _, err := env.Prove("bits_eqb_nil_nil", mkEq(boolTy, apps(kernel.Const(opsem.BitsEqb), emptyBits, emptyBits), mkBool(true)), mkEqRefl(boolTy, mkBool(true))); err != nil {
		t.Fatalf("bitsEqb [] [] = true failed: %v", err)
	}

	// (c) Fix #9a: unsigned & signed bitvector comparisons (< and <=).
	if _, err := env.Prove("bv_ult_1_255", mkEq(boolTy, apps(kernel.Const(opsem.BVLt), mkBool(false), bv1, bv255), mkBool(true)), mkEqRefl(boolTy, mkBool(true))); err != nil {
		t.Fatalf("unsigned 1 < 255 failed: %v", err)
	}
	if _, err := env.Prove("bv_slt_neg1_1", mkEq(boolTy, apps(kernel.Const(opsem.BVLt), mkBool(true), bv255, bv1), mkBool(true)), mkEqRefl(boolTy, mkBool(true))); err != nil {
		t.Fatalf("signed -1 < 1 failed: %v", err)
	}
	if _, err := env.Prove("bv_ult_2_1_false", mkEq(boolTy, apps(kernel.Const(opsem.BVLt), mkBool(false), bv2, bv1), mkBool(false)), mkEqRefl(boolTy, mkBool(false))); err != nil {
		t.Fatalf("unsigned 2 < 1 = false failed: %v", err)
	}
	if _, err := env.Prove("bv_ule_255_255", mkEq(boolTy, apps(kernel.Const(opsem.BVLe), mkBool(false), bv255, bv255), mkBool(true)), mkEqRefl(boolTy, mkBool(true))); err != nil {
		t.Fatalf("unsigned 255 <= 255 failed: %v", err)
	}

	// (d) Fix #2 & #7c: unsynchronized write-write AND plain-vs-atomic race to UB,
	// atomic-vs-atomic does NOT race, and mutex-synchronized write-write does NOT race!
	p0 := emptyProg()
	acc0Wr := apps(kernel.Const(opsem.AccessMk), mkNat(0), mkNat(0), kernel.Const(opsem.AccWrite), mkNat(1))
	pendingWr := mkList(accTy, acc0Wr)
	globalPending := apps(kernel.Const(opsem.GlobalStateMk), emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, pendingWr, mkNat(1), emptyObs)
	localT1Unsync := apps(kernel.Const(opsem.LocalStateMk), emptyHeap, emptyDefers, noPanic, mkVC([2]int{1, 1}), emptyFrames)
	localT1Sync := apps(kernel.Const(opsem.LocalStateMk), emptyHeap, emptyDefers, noPanic, mkVC([2]int{0, 1}, [2]int{1, 1}), emptyFrames)

	writeGlobal := apps(kernel.Const(opsem.StmtAssign), apps(kernel.Const(opsem.ExprGlobal), mkNat(0), u8IRTy), e1)
	acc1Wr := apps(kernel.Const(opsem.AccessMk), mkNat(1), mkNat(0), kernel.Const(opsem.AccWrite), mkNat(1))
	// Helper to prove ConflictEq vc (AccessMk t1 a1 k1 tm1) (AccessMk t2 a2 k2 tm2) result.
	mkConflictProof := func(vc kernel.Term, t1, a1 int, k1 string, tm1 int, t2, a2 int, k2 string, tm2 int, sameA, sameT bool, seen int, lt bool) kernel.Term {
		return apps(kernel.Const(opsem.ConflictEqMk),
			vc,
			mkNat(t1), mkNat(a1), kernel.Const(k1), mkNat(tm1),
			mkNat(t2), mkNat(a2), kernel.Const(k2), mkNat(tm2),
			mkBool(sameA), mkBool(sameT), mkNat(seen), mkBool(lt),
			apps(kernel.Const(opsem.NatBeqEqMk), mkNat(a1), mkNat(a2)),
			apps(kernel.Const(opsem.NatBeqEqMk), mkNat(t1), mkNat(t2)),
			apps(kernel.Const(opsem.VCGetEqMk), vc, mkNat(t1)),
			apps(kernel.Const(opsem.NatLtbEqMk), mkNat(seen), mkNat(tm1)),
		)
	}
	raceProp := apps(kernel.Const(opsem.Step), p0, mkNat(1), apps(kernel.Const(opsem.ConfigRunning), writeGlobal, localT1Unsync, globalPending), kernel.Const(opsem.ConfigUB))
	raceProof := apps(kernel.Const(opsem.StepAssignGlobalRace),
		p0, mkNat(1), mkNat(0), u8IRTy, e1, mkNat(1), localT1Unsync, globalPending,
		apps(kernel.Const(opsem.VCGetEqMk), mkVC([2]int{1, 1}), mkNat(1)),
		apps(kernel.Const(opsem.HasRaceEqCons),
			acc0Wr, kernel.App(kernel.Const(opsem.ListNil), accTy), mkVC([2]int{1, 1}), acc1Wr, mkBool(true), mkBool(false),
			mkConflictProof(mkVC([2]int{1, 1}), 0, 0, opsem.AccWrite, 1, 1, 0, opsem.AccWrite, 1, true, false, 0, true),
			apps(kernel.Const(opsem.HasRaceEqNil), mkVC([2]int{1, 1}), acc1Wr),
		),
	)
	if _, err := env.Prove("data_race_unsync_steps_to_ub", raceProp, raceProof); err != nil {
		t.Fatalf("unsynchronized data-race-to-UB failed: %v", err)
	}

	// Mutex-synchronized write (vc1 has {0:1} >= acc0.time=1): HasDataRace = false, StepAssignGlobalOK succeeds!
	vcT1AfterTick := mkVC([2]int{0, 1}, [2]int{1, 2})
	acc1Sync := apps(kernel.Const(opsem.AccessMk), mkNat(1), mkNat(0), kernel.Const(opsem.AccWrite), mkNat(2))
	heapAfter := mkList(apps(kernel.Const(opsem.ProdType), natTy, valTy), mkPair(natTy, valTy, mkNat(0), val1))
	syncProp := apps(kernel.Const(opsem.Step), p0, mkNat(1),
		apps(kernel.Const(opsem.ConfigRunning), writeGlobal, localT1Sync, globalPending),
		apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip),
			apps(kernel.Const(opsem.LocalStateMk), emptyHeap, emptyDefers, noPanic, vcT1AfterTick, emptyFrames),
			apps(kernel.Const(opsem.GlobalStateMk), heapAfter, emptyMutexes, emptyChans, emptyAtomicVC, mkList(accTy, acc1Sync, acc0Wr), mkNat(1), emptyObs),
		),
	)
	syncProof := apps(kernel.Const(opsem.StepAssignGlobalOK),
		p0, mkNat(1), mkNat(0), u8IRTy, e1, val1,
		emptyHeap, emptyDefers, noPanic, mkVC([2]int{0, 1}, [2]int{1, 1}), vcT1AfterTick, emptyFrames, mkNat(2),
		emptyHeap, heapAfter, emptyMutexes, emptyChans, emptyAtomicVC, pendingWr, pendingWr, mkNat(1), emptyObs,
		apps(kernel.Const(opsem.VCTickEqMk), mkVC([2]int{0, 1}, [2]int{1, 1}), mkNat(1)),
		apps(kernel.Const(opsem.VCGetEqMk), vcT1AfterTick, mkNat(1)),
		apps(kernel.Const(opsem.NoExprGlobalRaceLit), pendingWr, vcT1AfterTick, mkNat(1), apps(kernel.Const(opsem.LitInt), bv1, mkBool(false))),
		apps(kernel.Const(opsem.HasRaceEqCons),
			acc0Wr, kernel.App(kernel.Const(opsem.ListNil), accTy), vcT1AfterTick, acc1Sync, mkBool(false), mkBool(false),
			mkConflictProof(vcT1AfterTick, 0, 0, opsem.AccWrite, 1, 1, 0, opsem.AccWrite, 2, true, false, 1, false),
			apps(kernel.Const(opsem.HasRaceEqNil), vcT1AfterTick, acc1Sync),
		),
		apps(kernel.Const(opsem.EvalEqLitInt), emptyHeap, emptyHeap, bv1, mkBool(false)),
		apps(kernel.Const(opsem.HeapWriteEqMk), emptyHeap, mkNat(0), val1),
	)
	if _, err := env.Prove("mutex_sync_write_no_race", syncProp, syncProof); err != nil {
		t.Fatalf("mutex-synchronized write no-race proof failed: %v", err)
	}

	// Plain-vs-atomic conflicts (true); atomic-vs-atomic does NOT conflict (false).
	acc1AtomicWr := apps(kernel.Const(opsem.AccessMk), mkNat(1), mkNat(0), kernel.Const(opsem.AccAtomicWrite), mkNat(1))
	acc0AtomicWr := apps(kernel.Const(opsem.AccessMk), mkNat(0), mkNat(0), kernel.Const(opsem.AccAtomicWrite), mkNat(1))
	if _, err := env.Prove("plain_vs_atomic_is_race",
		mkEq(boolTy, apps(kernel.Const(opsem.AccessConflict), emptyVC, acc0Wr, acc1AtomicWr), mkBool(true)),
		mkEqRefl(boolTy, mkBool(true))); err != nil {
		t.Fatalf("plain-vs-atomic conflict check failed: %v", err)
	}
	if _, err := env.Prove("atomic_vs_atomic_not_race",
		mkEq(boolTy, apps(kernel.Const(opsem.AccessConflict), emptyVC, acc0AtomicWr, acc1AtomicWr), mkBool(false)),
		mkEqRefl(boolTy, mkBool(false))); err != nil {
		t.Fatalf("atomic-vs-atomic non-conflict check failed: %v", err)
	}

	// Read-before-write race (Fix #7b).
	readGlobal := apps(kernel.Const(opsem.StmtAssign), apps(kernel.Const(opsem.ExprIdent), mkNat(5), u8IRTy), apps(kernel.Const(opsem.ExprGlobal), mkNat(0), u8IRTy))
	acc1Rd := apps(kernel.Const(opsem.AccessMk), mkNat(1), mkNat(0), kernel.Const(opsem.AccRead), mkNat(1))
	readRaceProp := apps(kernel.Const(opsem.Step), p0, mkNat(1), apps(kernel.Const(opsem.ConfigRunning), readGlobal, localT1Unsync, globalPending), kernel.Const(opsem.ConfigUB))
	readRaceProof := apps(kernel.Const(opsem.StepReadGlobalRace),
		p0, mkNat(1), mkNat(5), u8IRTy, mkNat(0), u8IRTy, mkNat(1), localT1Unsync, globalPending,
		apps(kernel.Const(opsem.VCGetEqMk), mkVC([2]int{1, 1}), mkNat(1)),
		apps(kernel.Const(opsem.HasRaceEqCons),
			acc0Wr, kernel.App(kernel.Const(opsem.ListNil), accTy), mkVC([2]int{1, 1}), acc1Rd, mkBool(true), mkBool(false),
			mkConflictProof(mkVC([2]int{1, 1}), 0, 0, opsem.AccWrite, 1, 1, 0, opsem.AccRead, 1, true, false, 0, true),
			apps(kernel.Const(opsem.HasRaceEqNil), mkVC([2]int{1, 1}), acc1Rd),
		),
	)
	if _, err := env.Prove("read_before_write_race_ub", readRaceProp, readRaceProof); err != nil {
		t.Fatalf("read-before-write race proof failed: %v", err)
	}

	// StepMutexUnlockOtherUB: unlocking a mutex owned by another thread steps to UB.
	muMapLocked0 := mkList(apps(kernel.Const(opsem.ProdType), natTy, muStateTy), mkPair(natTy, muStateTy, mkNat(0), kernel.App(kernel.Const(opsem.MutexLocked), mkNat(0))))
	muLocal := mkList(apps(kernel.Const(opsem.ProdType), natTy, valTy), mkPair(natTy, valTy, mkNat(40), kernel.App(kernel.Const(opsem.ValMutex), mkNat(0))))
	locMuT1 := apps(kernel.Const(opsem.LocalStateMk), muLocal, emptyDefers, noPanic, emptyVC, emptyFrames)
	gMuLocked0 := apps(kernel.Const(opsem.GlobalStateMk), emptyHeap, muMapLocked0, emptyChans, emptyAtomicVC, emptyAccs, mkNat(1), emptyObs)
	muIdentE := apps(kernel.Const(opsem.ExprIdent), mkNat(40), kernel.Const(opsem.TypeMutex))
	if _, err := env.Prove("mutex_unlock_other_ub",
		apps(kernel.Const(opsem.Step), p0, mkNat(1),
			apps(kernel.Const(opsem.ConfigRunning), kernel.App(kernel.Const(opsem.StmtUnlock), muIdentE), locMuT1, gMuLocked0),
			kernel.Const(opsem.ConfigUB),
		),
		apps(kernel.Const(opsem.StepMutexUnlockOtherUB),
			p0, mkNat(1), mkNat(0), muIdentE, mkNat(0), locMuT1, gMuLocked0,
			apps(kernel.Const(opsem.EvalEqIdent), muLocal, emptyHeap, mkNat(40), kernel.Const(opsem.TypeMutex)),
			apps(kernel.Const(opsem.MutexLookupEqMk), muMapLocked0, mkNat(0)),
			apps(kernel.Const(opsem.NotTidEqMk), mkNat(1), mkNat(0)),
		),
	); err != nil {
		t.Fatalf("StepMutexUnlockOtherUB proof failed: %v", err)
	}

	// (e) Fix #3 & #8: seq (panicRun v) s2 aborts s2; StepPanicRunDefer executes defer fn body with bound params;
	// StepRecover uses concrete u8IRTy (not TypeInvalid).
	recoverStmt := apps(kernel.Const(opsem.StmtAssign), apps(kernel.Const(opsem.ExprIdent), mkNat(7), u8IRTy), kernel.Const(opsem.ExprRecover))
	deferFn := apps(kernel.Const(opsem.FuncMk), mkNat(99), mkList(natTy, mkNat(10)), mkList(natTy), mkBool(false), recoverStmt)
	pDefer := apps(kernel.Const(opsem.ProgramMk), mkNat(8), kernel.App(kernel.Const(opsem.ListNil), kernel.Const(opsem.GlobalType)), mkList(funcTy, deferFn))
	frame := apps(kernel.Const(opsem.DeferFrameMk), mkNat(99), mkList(valTy, val1))
	localPanWithDefer := apps(kernel.Const(opsem.LocalStateMk), emptyHeap, mkList(deferTy, frame), apps(kernel.Const(opsem.PanicSome), val1), emptyVC, emptyFrames)
	boundHeap := mkList(apps(kernel.Const(opsem.ProdType), natTy, valTy), mkPair(natTy, valTy, mkNat(10), val1))
	panicRunE1 := kernel.App(kernel.Const(opsem.StmtPanicRun), e1)
	if _, err := env.Prove("seq_abort_panic",
		apps(kernel.Const(opsem.Step), pDefer, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtSeq), panicRunE1, writeGlobal), localPanWithDefer, globalPending),
			apps(kernel.Const(opsem.ConfigRunning), panicRunE1, localPanWithDefer, globalPending),
		),
		apps(kernel.Const(opsem.StepSeqAbortPanic), pDefer, mkNat(0), e1, writeGlobal, localPanWithDefer, globalPending),
	); err != nil {
		t.Fatalf("seq_abort_panic proof failed: %v", err)
	}
	if _, err := env.Prove("panic_run_defer_executes_body",
		apps(kernel.Const(opsem.Step), pDefer, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), panicRunE1, localPanWithDefer, globalPending),
			apps(kernel.Const(opsem.ConfigRunning),
				apps(kernel.Const(opsem.StmtSeq), recoverStmt, panicRunE1),
				apps(kernel.Const(opsem.LocalStateMk), boundHeap, emptyDefers, apps(kernel.Const(opsem.PanicSome), val1), emptyVC, emptyFrames),
				globalPending,
			),
		),
		apps(kernel.Const(opsem.StepPanicRunDefer),
			pDefer, mkNat(0), e1, val1, mkNat(99), mkList(valTy, val1), deferFn, emptyDefers,
			emptyHeap, boundHeap, emptyVC, emptyFrames, globalPending,
			apps(kernel.Const(opsem.FuncLookupEqMk), pDefer, mkNat(99)),
			apps(kernel.Const(opsem.BindParamsEqCons),
				emptyHeap, emptyHeap, boundHeap, mkNat(10), kernel.App(kernel.Const(opsem.ListNil), natTy), val1, kernel.App(kernel.Const(opsem.ListNil), valTy),
				apps(kernel.Const(opsem.BindParamsEqNilL), emptyHeap, kernel.App(kernel.Const(opsem.ListNil), valTy)),
				apps(kernel.Const(opsem.HeapWriteEqMk), emptyHeap, mkNat(10), val1),
			),
		),
	); err != nil {
		t.Fatalf("panic_run_defer_executes_body proof failed: %v", err)
	}
	// StepRecover with concrete u8IRTy clears panic state.
	recHeapAfter := mkList(apps(kernel.Const(opsem.ProdType), natTy, valTy), mkPair(natTy, valTy, mkNat(7), val1))
	if _, err := env.Prove("recover_concrete_ty",
		apps(kernel.Const(opsem.Step), pDefer, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), recoverStmt, apps(kernel.Const(opsem.LocalStateMk), emptyHeap, emptyDefers, apps(kernel.Const(opsem.PanicSome), val1), emptyVC, emptyFrames), globalPending),
			apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip), apps(kernel.Const(opsem.LocalStateMk), recHeapAfter, emptyDefers, noPanic, emptyVC, emptyFrames), globalPending),
		),
		apps(kernel.Const(opsem.StepRecover),
			pDefer, mkNat(0), mkNat(7), u8IRTy, val1, emptyHeap, recHeapAfter, emptyDefers, emptyVC, emptyFrames, globalPending,
			apps(kernel.Const(opsem.HeapWriteEqMk), emptyHeap, mkNat(7), val1),
		),
	); err != nil {
		t.Fatalf("StepRecover concrete type proof failed: %v", err)
	}

	// (f) Fix #4: select picks non-head ready arm via List.In.there; default requires NoCommReady = true.
	chIdentE := apps(kernel.Const(opsem.ExprIdent), mkNat(20), u8IRTy)
	localWithCh := apps(kernel.Const(opsem.LocalStateMk),
		mkList(apps(kernel.Const(opsem.ProdType), natTy, valTy), mkPair(natTy, valTy, mkNat(20), kernel.App(kernel.Const(opsem.ValChan), mkNat(0)))),
		emptyDefers, noPanic, emptyVC, emptyFrames,
	)
	emptyChBuf := kernel.App(kernel.Const(opsem.ListNil), chEntryTy)
	bufChan := apps(kernel.Const(opsem.ChanStateMk), mkNat(1), mkBool(false), emptyChBuf, emptyVC)
	chMap := mkList(apps(kernel.Const(opsem.ProdType), natTy, chanStateTy), mkPair(natTy, chanStateTy, mkNat(0), bufChan))
	globalWithCh := apps(kernel.Const(opsem.GlobalStateMk), emptyHeap, emptyMutexes, chMap, emptyAtomicVC, emptyAccs, mkNat(1), emptyObs)
	defArm := mkPair(commTy, stmtTy, kernel.Const(opsem.CommDefault), kernel.Const(opsem.StmtSkip))
	sendOp := apps(kernel.Const(opsem.CommSend), chIdentE, e1)
	sendArm := mkPair(commTy, stmtTy, sendOp, kernel.Const(opsem.StmtSkip))
	arms := mkList(armTy, defArm, sendArm)
	if _, err := env.Prove("select_nonhead_ready_send",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), kernel.App(kernel.Const(opsem.StmtSelect), arms), localWithCh, globalWithCh),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtSeq), apps(kernel.Const(opsem.StmtSend), chIdentE, e1), kernel.Const(opsem.StmtSkip)), localWithCh, globalWithCh),
		),
		apps(kernel.Const(opsem.StepSelectSend),
			p0, mkNat(0), chIdentE, e1, kernel.Const(opsem.StmtSkip), arms, localWithCh, globalWithCh,
			apps(kernel.Const(opsem.ListInThere), armTy, sendArm, defArm, mkList(armTy, sendArm), apps(kernel.Const(opsem.ListInHere), armTy, sendArm, kernel.App(kernel.Const(opsem.ListNil), armTy))),
			apps(kernel.Const(opsem.CommReadyEqSend),
				localWithCh, globalWithCh, chIdentE, e1, mkNat(0), mkNat(1), mkBool(false), emptyChBuf, emptyVC, mkBool(true),
				apps(kernel.Const(opsem.EvalEqIdent), kernel.App(kernel.Const(opsem.LocalLocals), localWithCh), emptyHeap, mkNat(20), u8IRTy),
				apps(kernel.Const(opsem.ChanLookupEqMk), chMap, mkNat(0)),
				apps(kernel.Const(opsem.LenLtbEqMk), emptyChBuf, mkNat(1)),
			),
		),
	); err != nil {
		t.Fatalf("select_nonhead_ready_send proof failed: %v", err)
	}
	// Default arm only fires when NoCommReady = true (e.g. arms = [default]).
	defOnlyArms := mkList(armTy, defArm)
	if _, err := env.Prove("select_default_when_none_ready",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), kernel.App(kernel.Const(opsem.StmtSelect), defOnlyArms), localWithCh, globalWithCh),
			apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip), localWithCh, globalWithCh),
		),
		apps(kernel.Const(opsem.StepSelectDefault),
			p0, mkNat(0), kernel.Const(opsem.StmtSkip), defOnlyArms, localWithCh, globalWithCh,
			apps(kernel.Const(opsem.ListInHere), armTy, defArm, kernel.App(kernel.Const(opsem.ListNil), armTy)),
			apps(kernel.Const(opsem.NoCommReadyEqCons),
				localWithCh, globalWithCh, kernel.Const(opsem.CommDefault), kernel.Const(opsem.StmtSkip), kernel.App(kernel.Const(opsem.ListNil), armTy), mkBool(false), mkBool(true),
				apps(kernel.Const(opsem.CommReadyEqDefault), localWithCh, globalWithCh),
				apps(kernel.Const(opsem.NoCommReadyEqNil), localWithCh, globalWithCh),
			),
		),
	); err != nil {
		t.Fatalf("select_default_when_none_ready proof failed: %v", err)
	}

	// (g) Fix #1 & #10 (+ Task 13C): SysStepSpawn matches GoMatch contextually, resolves
	// funcId, checks fresh newTid, checks NoExprListGlobalRace, works on non-head thread.
	emptyGlobal := apps(kernel.Const(opsem.GlobalStateMk), emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, mkNat(0), emptyObs)
	emptyLocal := apps(kernel.Const(opsem.LocalStateMk), emptyHeap, emptyDefers, noPanic, emptyVC, emptyFrames)
	goStmt := apps(kernel.Const(opsem.StmtGo), mkNat(99), mkList(exprTy, e1))
	otherTh := apps(kernel.Const(opsem.ThreadStateMk), mkNat(0), kernel.Const(opsem.StmtSkip), emptyLocal)
	parentTh := apps(kernel.Const(opsem.ThreadStateMk), mkNat(1), goStmt, emptyLocal)
	beforeList := mkList(thTy, otherTh)
	afterList := kernel.App(kernel.Const(opsem.ListNil), thTy)
	allBefore := mkList(thTy, otherTh, parentTh)
	vc1Tick := mkVC([2]int{1, 1})
	vcChild := mkVC([2]int{1, 1}, [2]int{2, 1})
	parentAfter := apps(kernel.Const(opsem.ThreadStateMk), mkNat(1), kernel.Const(opsem.StmtSkip), apps(kernel.Const(opsem.LocalStateMk), emptyHeap, emptyDefers, noPanic, vc1Tick, emptyFrames))
	childTh := apps(kernel.Const(opsem.ThreadStateMk), mkNat(2), recoverStmt, apps(kernel.Const(opsem.LocalStateMk), boundHeap, emptyDefers, noPanic, vcChild, emptyFrames))
	noRaceE1 := apps(kernel.Const(opsem.NoExprListGlobalRaceCons),
		emptyAccs, emptyAccs, emptyAccs, vc1Tick, mkNat(1), e1, kernel.App(kernel.Const(opsem.ListNil), exprTy),
		apps(kernel.Const(opsem.NoExprGlobalRaceLit), emptyAccs, vc1Tick, mkNat(1), apps(kernel.Const(opsem.LitInt), bv1, mkBool(false))),
		apps(kernel.Const(opsem.NoExprListGlobalRaceNil), emptyAccs, vc1Tick, mkNat(1)),
	)
	spawnProp := apps(kernel.Const(opsem.SysStep), pDefer,
		kernel.App(kernel.Const(opsem.SysConfigRunning), apps(kernel.Const(opsem.SysStateMk), allBefore, emptyGlobal)),
		kernel.App(kernel.Const(opsem.SysConfigRunning), apps(kernel.Const(opsem.SysStateMk), mkList(thTy, otherTh, parentAfter, childTh), emptyGlobal)),
	)
	spawnProof := apps(kernel.Const(opsem.SysStepSpawn),
		pDefer, beforeList, afterList, mkNat(1), mkNat(2), mkNat(99), mkList(exprTy, e1), mkList(valTy, val1),
		deferFn, boundHeap, goStmt, kernel.Const(opsem.StmtSkip),
		emptyHeap, emptyDefers, noPanic, emptyVC, vc1Tick, vcChild, emptyFrames,
		emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, mkNat(0), emptyObs,
		apps(kernel.Const(opsem.GoMatchStmt), mkNat(99), mkList(exprTy, e1)),
		apps(kernel.Const(opsem.FuncLookupEqMk), pDefer, mkNat(99)),
		apps(kernel.Const(opsem.EvalListEqCons),
			emptyHeap, emptyHeap, e1, kernel.App(kernel.Const(opsem.ListNil), exprTy), val1, kernel.App(kernel.Const(opsem.ListNil), valTy),
			apps(kernel.Const(opsem.EvalEqLitInt), emptyHeap, emptyHeap, bv1, mkBool(false)),
			apps(kernel.Const(opsem.EvalListEqNil), emptyHeap, emptyHeap),
		),
		apps(kernel.Const(opsem.TidInEqMk), mkNat(2), allBefore),
		apps(kernel.Const(opsem.BindParamsEqCons),
			emptyHeap, emptyHeap, boundHeap, mkNat(10), kernel.App(kernel.Const(opsem.ListNil), natTy), val1, kernel.App(kernel.Const(opsem.ListNil), valTy),
			apps(kernel.Const(opsem.BindParamsEqNilL), emptyHeap, kernel.App(kernel.Const(opsem.ListNil), valTy)),
			apps(kernel.Const(opsem.HeapWriteEqMk), emptyHeap, mkNat(10), val1),
		),
		apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(1)),
		noRaceE1,
		apps(kernel.Const(opsem.VCTickEqMk), vc1Tick, mkNat(2)),
	)
	if _, err := env.Prove("sys_step_spawn_fresh_nonhead", spawnProp, spawnProof); err != nil {
		t.Fatalf("SysStepSpawn proof failed: %v", err)
	}

	// (g2) Task 13C: contextual GoMatch lifts SysStep.spawn through seq, callRun, and forRun.
	seqGo := apps(kernel.Const(opsem.StmtSeq), goStmt, kernel.Const(opsem.StmtSkip))
	seqGoAfter := apps(kernel.Const(opsem.StmtSeq), kernel.Const(opsem.StmtSkip), kernel.Const(opsem.StmtSkip))
	callGo := apps(kernel.Const(opsem.StmtCallRun), kernel.App(kernel.Const(opsem.ListNil), natTy), seqGo)
	callGoAfter := apps(kernel.Const(opsem.StmtCallRun), kernel.App(kernel.Const(opsem.ListNil), natTy), seqGoAfter)
	noCond := kernel.App(kernel.Const(opsem.OptionNone), exprTy)
	forGo := apps(kernel.Const(opsem.StmtForRun), noCond, kernel.Const(opsem.StmtSkip), callGo)
	forGoAfter := apps(kernel.Const(opsem.StmtForRun), noCond, kernel.Const(opsem.StmtSkip), callGoAfter)
	mkCtxSpawnTest := func(name string, s, sAfter, goMatchPf kernel.Term) {
		pTh := apps(kernel.Const(opsem.ThreadStateMk), mkNat(1), s, emptyLocal)
		pThAfter := apps(kernel.Const(opsem.ThreadStateMk), mkNat(1), sAfter, apps(kernel.Const(opsem.LocalStateMk), emptyHeap, emptyDefers, noPanic, vc1Tick, emptyFrames))
		beforeAll := mkList(thTy, otherTh, pTh)
		prop := apps(kernel.Const(opsem.SysStep), pDefer,
			kernel.App(kernel.Const(opsem.SysConfigRunning), apps(kernel.Const(opsem.SysStateMk), beforeAll, emptyGlobal)),
			kernel.App(kernel.Const(opsem.SysConfigRunning), apps(kernel.Const(opsem.SysStateMk), mkList(thTy, otherTh, pThAfter, childTh), emptyGlobal)),
		)
		pf := apps(kernel.Const(opsem.SysStepSpawn),
			pDefer, beforeList, afterList, mkNat(1), mkNat(2), mkNat(99), mkList(exprTy, e1), mkList(valTy, val1),
			deferFn, boundHeap, s, sAfter,
			emptyHeap, emptyDefers, noPanic, emptyVC, vc1Tick, vcChild, emptyFrames,
			emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, mkNat(0), emptyObs,
			goMatchPf,
			apps(kernel.Const(opsem.FuncLookupEqMk), pDefer, mkNat(99)),
			apps(kernel.Const(opsem.EvalListEqCons),
				emptyHeap, emptyHeap, e1, kernel.App(kernel.Const(opsem.ListNil), exprTy), val1, kernel.App(kernel.Const(opsem.ListNil), valTy),
				apps(kernel.Const(opsem.EvalEqLitInt), emptyHeap, emptyHeap, bv1, mkBool(false)),
				apps(kernel.Const(opsem.EvalListEqNil), emptyHeap, emptyHeap),
			),
			apps(kernel.Const(opsem.TidInEqMk), mkNat(2), beforeAll),
			apps(kernel.Const(opsem.BindParamsEqCons),
				emptyHeap, emptyHeap, boundHeap, mkNat(10), kernel.App(kernel.Const(opsem.ListNil), natTy), val1, kernel.App(kernel.Const(opsem.ListNil), valTy),
				apps(kernel.Const(opsem.BindParamsEqNilL), emptyHeap, kernel.App(kernel.Const(opsem.ListNil), valTy)),
				apps(kernel.Const(opsem.HeapWriteEqMk), emptyHeap, mkNat(10), val1),
			),
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(1)),
			noRaceE1,
			apps(kernel.Const(opsem.VCTickEqMk), vc1Tick, mkNat(2)),
		)
		if _, err := env.Prove(name, prop, pf); err != nil {
			t.Fatalf("%s failed: %v", name, err)
		}
	}
	goMatchBase := apps(kernel.Const(opsem.GoMatchStmt), mkNat(99), mkList(exprTy, e1))
	goMatchSeq := apps(kernel.Const(opsem.GoMatchSeq), goStmt, kernel.Const(opsem.StmtSkip), kernel.Const(opsem.StmtSkip), mkNat(99), mkList(exprTy, e1), goMatchBase)
	goMatchCall := apps(kernel.Const(opsem.GoMatchCallRun), kernel.App(kernel.Const(opsem.ListNil), natTy), seqGo, seqGoAfter, mkNat(99), mkList(exprTy, e1), goMatchSeq)
	goMatchFor := apps(kernel.Const(opsem.GoMatchForRun), noCond, kernel.Const(opsem.StmtSkip), callGo, callGoAfter, mkNat(99), mkList(exprTy, e1), goMatchCall)
	mkCtxSpawnTest("sys_step_spawn_seq", seqGo, seqGoAfter, goMatchSeq)
	mkCtxSpawnTest("sys_step_spawn_call_run", callGo, callGoAfter, goMatchCall)
	mkCtxSpawnTest("sys_step_spawn_for_run", forGo, forGoAfter, goMatchFor)

	// (g3) Task 13C: SysStep.spawnRace steps to SysConfig.ub on racing go argument.
	globRaceE := apps(kernel.Const(opsem.ExprGlobal), mkNat(42), u8IRTy)
	raceGo := apps(kernel.Const(opsem.StmtGo), mkNat(99), mkList(exprTy, globRaceE))
	raceSeq := apps(kernel.Const(opsem.StmtSeq), raceGo, kernel.Const(opsem.StmtSkip))
	raceSeqAfter := apps(kernel.Const(opsem.StmtSeq), kernel.Const(opsem.StmtSkip), kernel.Const(opsem.StmtSkip))
	pendingWrite := mkList(accTy, apps(kernel.Const(opsem.AccessMk), mkNat(0), mkNat(42), kernel.Const(opsem.AccWrite), mkNat(1)))
	gRacing := apps(kernel.Const(opsem.GlobalStateMk), emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, pendingWrite, mkNat(0), emptyObs)
	raceParent := apps(kernel.Const(opsem.ThreadStateMk), mkNat(1), raceSeq, emptyLocal)
	raceRead := apps(kernel.Const(opsem.AccessMk), mkNat(1), mkNat(42), kernel.Const(opsem.AccRead), mkNat(0))
	hasRacePf := apps(kernel.Const(opsem.HasExprListGlobalRaceHead),
		pendingWrite, emptyVC, mkNat(1), globRaceE, kernel.App(kernel.Const(opsem.ListNil), exprTy),
		apps(kernel.Const(opsem.HasExprGlobalRaceGlob),
			pendingWrite, emptyVC, mkNat(1), mkNat(42), u8IRTy, mkNat(0),
			apps(kernel.Const(opsem.VCGetEqMk), emptyVC, mkNat(1)),
			apps(kernel.Const(opsem.HasRaceEqCons),
				apps(kernel.Const(opsem.AccessMk), mkNat(0), mkNat(42), kernel.Const(opsem.AccWrite), mkNat(1)),
				emptyAccs, emptyVC, raceRead, mkBool(true), mkBool(false),
				mkConflictProof(emptyVC, 0, 42, opsem.AccWrite, 1, 1, 42, opsem.AccRead, 0, true, false, 0, true),
				apps(kernel.Const(opsem.HasRaceEqNil), emptyVC, raceRead),
			),
		),
	)
	spawnRaceProp := apps(kernel.Const(opsem.SysStep), pDefer,
		kernel.App(kernel.Const(opsem.SysConfigRunning), apps(kernel.Const(opsem.SysStateMk), mkList(thTy, otherTh, raceParent), gRacing)),
		kernel.Const(opsem.SysConfigUB),
	)
	spawnRacePf := apps(kernel.Const(opsem.SysStepSpawnRace),
		pDefer, beforeList, afterList, mkNat(1), raceSeq, raceSeqAfter, mkNat(99), mkList(exprTy, globRaceE),
		emptyLocal, gRacing,
		apps(kernel.Const(opsem.GoMatchSeq), raceGo, kernel.Const(opsem.StmtSkip), kernel.Const(opsem.StmtSkip), mkNat(99), mkList(exprTy, globRaceE),
			apps(kernel.Const(opsem.GoMatchStmt), mkNat(99), mkList(exprTy, globRaceE))),
		hasRacePf,
	)
	if _, err := env.Prove("sys_step_spawn_race_ub", spawnRaceProp, spawnRacePf); err != nil {
		t.Fatalf("SysStepSpawnRace proof failed: %v", err)
	}

	// (h) Fix #6b: unbuffered channel rendezvous (cap == 0) pairs sender & receiver with HB sync.
	unbufCh := apps(kernel.Const(opsem.ChanStateMk), mkNat(0), mkBool(false), emptyChBuf, emptyVC)
	unbufChMap := mkList(apps(kernel.Const(opsem.ProdType), natTy, chanStateTy), mkPair(natTy, chanStateTy, mkNat(0), unbufCh))
	gUnbuf := apps(kernel.Const(opsem.GlobalStateMk), emptyHeap, emptyMutexes, unbufChMap, emptyAtomicVC, emptyAccs, mkNat(1), emptyObs)
	chLocal := mkList(apps(kernel.Const(opsem.ProdType), natTy, valTy), mkPair(natTy, valTy, mkNat(20), kernel.App(kernel.Const(opsem.ValChan), mkNat(0))))
	recvLocalAfter := mkList(apps(kernel.Const(opsem.ProdType), natTy, valTy),
		mkPair(natTy, valTy, mkNat(20), kernel.App(kernel.Const(opsem.ValChan), mkNat(0))),
		mkPair(natTy, valTy, mkNat(30), val1),
	)
	sendS := apps(kernel.Const(opsem.StmtSend), chIdentE, e1)
	recvS := apps(kernel.Const(opsem.StmtAssign), apps(kernel.Const(opsem.ExprIdent), mkNat(30), u8IRTy), kernel.App(kernel.Const(opsem.ExprRecv), chIdentE))
	vcT0Tick := mkVC([2]int{0, 1})
	vcSync := mkVC([2]int{0, 1}, [2]int{1, 1})
	thSend := apps(kernel.Const(opsem.ThreadStateMk), mkNat(0), sendS, apps(kernel.Const(opsem.LocalStateMk), chLocal, emptyDefers, noPanic, emptyVC, emptyFrames))
	thRecv := apps(kernel.Const(opsem.ThreadStateMk), mkNat(1), recvS, apps(kernel.Const(opsem.LocalStateMk), chLocal, emptyDefers, noPanic, emptyVC, emptyFrames))
	thSendNext := apps(kernel.Const(opsem.ThreadStateMk), mkNat(0), kernel.Const(opsem.StmtSkip), apps(kernel.Const(opsem.LocalStateMk), chLocal, emptyDefers, noPanic, vcSync, emptyFrames))
	thRecvNext := apps(kernel.Const(opsem.ThreadStateMk), mkNat(1), kernel.Const(opsem.StmtSkip), apps(kernel.Const(opsem.LocalStateMk), recvLocalAfter, emptyDefers, noPanic, vcSync, emptyFrames))
	emptyThs := kernel.App(kernel.Const(opsem.ListNil), thTy)
	rendProp := apps(kernel.Const(opsem.SysStep), p0,
		kernel.App(kernel.Const(opsem.SysConfigRunning), apps(kernel.Const(opsem.SysStateMk), mkList(thTy, thSend, thRecv), gUnbuf)),
		kernel.App(kernel.Const(opsem.SysConfigRunning), apps(kernel.Const(opsem.SysStateMk), mkList(thTy, thSendNext, thRecvNext), gUnbuf)),
	)
	rendProof := apps(kernel.Const(opsem.SysStepRendezvous),
		p0, mkNat(0), sendS, kernel.Const(opsem.StmtSkip), chIdentE, e1, chLocal, emptyDefers, noPanic, emptyVC, emptyFrames,
		mkNat(1), recvS, kernel.Const(opsem.StmtSkip), chIdentE, mkNat(30), chLocal, recvLocalAfter, emptyDefers, noPanic, emptyVC, emptyFrames,
		mkNat(0), val1, emptyVC, emptyThs, gUnbuf, vcT0Tick, vc1Tick, vcSync,
		apps(kernel.Const(opsem.SendMatchStmt), chIdentE, e1),
		apps(kernel.Const(opsem.RecvMatchStmt), chIdentE, mkNat(30), u8IRTy),
		apps(kernel.Const(opsem.NotTidEqMk), mkNat(0), mkNat(1)),
		apps(kernel.Const(opsem.EvalEqIdent), chLocal, emptyHeap, mkNat(20), u8IRTy),
		apps(kernel.Const(opsem.EvalEqIdent), chLocal, emptyHeap, mkNat(20), u8IRTy),
		apps(kernel.Const(opsem.EvalEqLitInt), chLocal, emptyHeap, bv1, mkBool(false)),
		apps(kernel.Const(opsem.ChanLookupEqMk), unbufChMap, mkNat(0)),
		apps(kernel.Const(opsem.HeapWriteEqMk), chLocal, mkNat(30), val1),
		apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
		apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(1)),
		apps(kernel.Const(opsem.VCJoinEqMk), vcT0Tick, vc1Tick),
	)
	if _, err := env.Prove("unbuffered_chan_rendezvous", rendProp, rendProof); err != nil {
		t.Fatalf("unbuffered rendezvous proof failed: %v", err)
	}
}

func TestFairnessPredicates(t *testing.T) {
	env := kernel.NewEnv()
	if err := opsem.Register(env); err != nil {
		t.Fatalf("Register failed: %v", err)
	}

	p0 := emptyProg()
	natTy := kernel.Const(opsem.NatType)
	valTy := kernel.Const(opsem.ValType)
	muStateTy := kernel.Const(opsem.MutexStateType)
	chanStateTy := kernel.Const(opsem.ChanStateType)
	vcTy := kernel.Const(opsem.VClockType)
	vcMapPairTy := apps(kernel.Const(opsem.ProdType), natTy, vcTy)
	accTy := kernel.Const(opsem.AccessType)
	deferTy := kernel.Const(opsem.DeferFrameType)
	sysCfgTy := kernel.Const(opsem.SysConfigType)
	threadTy := kernel.Const(opsem.ThreadStateType)
	stmtTy := kernel.Const(opsem.StmtType)

	emptyHeap := kernel.App(kernel.Const(opsem.ListNil), apps(kernel.Const(opsem.ProdType), natTy, valTy))
	emptyMutexes := kernel.App(kernel.Const(opsem.ListNil), apps(kernel.Const(opsem.ProdType), natTy, muStateTy))
	emptyChans := kernel.App(kernel.Const(opsem.ListNil), apps(kernel.Const(opsem.ProdType), natTy, chanStateTy))
	emptyAtomicVC := kernel.App(kernel.Const(opsem.ListNil), vcMapPairTy)
	emptyAccs := kernel.App(kernel.Const(opsem.ListNil), accTy)
	emptyDefers := kernel.App(kernel.Const(opsem.ListNil), deferTy)
	emptyFrames := kernel.App(kernel.Const(opsem.ListNil), kernel.Const(opsem.CallFrameType))
	emptyObs := kernel.App(kernel.Const(opsem.ListNil), valTy)
	emptyGlobal := apps(kernel.Const(opsem.GlobalStateMk), emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, mkNat(0), emptyObs)
	emptyLocal := apps(kernel.Const(opsem.LocalStateMk), emptyHeap, emptyDefers, kernel.Const(opsem.PanicNone), mkVC(), emptyFrames)

	t0 := apps(kernel.Const(opsem.ThreadStateMk), mkNat(0), apps(kernel.Const(opsem.StmtSeq), kernel.Const(opsem.StmtSkip), kernel.Const(opsem.StmtSkip)), emptyLocal)
	t1 := apps(kernel.Const(opsem.ThreadStateMk), mkNat(0), kernel.Const(opsem.StmtSkip), emptyLocal)
	s0 := kernel.App(kernel.Const(opsem.SysConfigRunning), apps(kernel.Const(opsem.SysStateMk), mkList(threadTy, t0), emptyGlobal))
	s1 := kernel.App(kernel.Const(opsem.SysConfigRunning), apps(kernel.Const(opsem.SysStateMk), mkList(threadTy, t1), emptyGlobal))

	trStutter := kernel.Lam("n", natTy, s0)
	actionA := kernel.Lam("c", sysCfgTy,
		kernel.Lam("c'", sysCfgTy,
			apps(kernel.Const(opsem.And),
				mkEq(sysCfgTy, kernel.Var(1), s0),
				mkEq(sysCfgTy, kernel.Var(0), s1),
			),
		),
	)

	// 1. FairInfTrace p0 noFairness A trStutter holds.
	validProof := kernel.Lam("n", natTy,
		apps(kernel.Const(opsem.OrInr),
			apps(kernel.Const(opsem.SysStep), p0, s0, s0),
			mkEq(sysCfgTy, s0, s0),
			mkEqRefl(sysCfgTy, s0),
		),
	)
	noFairProp := apps(kernel.Const(opsem.FairInfTrace), p0, kernel.Const(opsem.FairnessNo), actionA, trStutter)
	noFairProof := apps(kernel.Const(opsem.AndIntro),
		apps(kernel.Const(opsem.ValidInfTrace), p0, trStutter),
		kernel.Const(opsem.TrueType),
		validProof,
		kernel.Const(opsem.TrueIntro),
	)
	noFairThm, err := env.Prove("stutter_accepted_no_fairness", noFairProp, noFairProof)
	if err != nil {
		t.Fatalf("NoFairness acceptance proof failed: %v", err)
	}
	assertOnlyFoundationAxioms(t, env, noFairThm.Axioms())

	// 2. Not (WeakFair A trStutter).
	motiveStmt := kernel.Lam("s", stmtTy,
		apps(kernel.Const(opsem.StmtRec, kernel.Succ(kernel.Zero())),
			kernel.Lam("_", stmtTy, kernel.Prop()),
			kernel.Const(opsem.FalseType), // skip
			kernel.Lam("v", natTy, kernel.Lam("ty", kernel.Const(opsem.TypeType), kernel.Lam("i", kernel.App(kernel.Const(opsem.OptionType), kernel.Const(opsem.ExprType)), kernel.Const(opsem.TrueType)))),   // decl
			kernel.Lam("l", kernel.Const(opsem.ExprType), kernel.Lam("r", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType))),                                                                        // assign
			kernel.Lam("e", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType)),                                                                                                                       // expr
			kernel.Lam("a", stmtTy, kernel.Lam("b", stmtTy, kernel.Lam("iha", kernel.Prop(), kernel.Lam("ihb", kernel.Prop(), kernel.Const(opsem.TrueType))))),                                                // seq
			kernel.Lam("c", kernel.Const(opsem.ExprType), kernel.Lam("a", stmtTy, kernel.Lam("b", stmtTy, kernel.Lam("iha", kernel.Prop(), kernel.Lam("ihb", kernel.Prop(), kernel.Const(opsem.TrueType)))))), // if
			kernel.Lam("c", kernel.App(kernel.Const(opsem.OptionType), kernel.Const(opsem.ExprType)), kernel.Lam("b", stmtTy, kernel.Lam("ihb", kernel.Prop(), kernel.Const(opsem.TrueType)))),                // for
			kernel.Lam("arms", kernel.App(kernel.Const(opsem.ListType), apps(kernel.Const(opsem.ProdType), kernel.Const(opsem.CommOpType), stmtTy)), kernel.Const(opsem.TrueType)),                            // select
			kernel.Lam("r", kernel.App(kernel.Const(opsem.ListType), kernel.Const(opsem.ExprType)), kernel.Const(opsem.TrueType)),                                                                           // return
			kernel.Lam("r", kernel.App(kernel.Const(opsem.ListType), kernel.Const(opsem.ExprType)), kernel.Const(opsem.TrueType)),                                                                           // returnRun
			kernel.Lam("ch", kernel.Const(opsem.ExprType), kernel.Lam("v", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType))),                                                                       // send
			kernel.Lam("ch", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType)),                                                                                                                      // close
			kernel.Lam("f", natTy, kernel.Lam("a", kernel.App(kernel.Const(opsem.ListType), kernel.Const(opsem.ExprType)), kernel.Const(opsem.TrueType))),                                                     // go
			kernel.Lam("f", natTy, kernel.Lam("a", kernel.App(kernel.Const(opsem.ListType), kernel.Const(opsem.ExprType)), kernel.Const(opsem.TrueType))),                                                     // defer
			kernel.Lam("v", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType)),                                                                                                                       // panic
			kernel.Lam("v", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType)),                                                                                                                       // panicRun
			kernel.Lam("m", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType)),                                                                                                                       // lock
			kernel.Lam("m", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType)),                                                                                                                       // unlock
			kernel.Lam("a", natTy, kernel.Lam("v", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType))),                                                                                               // atomicStore
			kernel.Lam("t", natTy, kernel.Lam("a", natTy, kernel.Const(opsem.TrueType))),                                                                                                                      // atomicLoad
			kernel.Lam("t", natTy, kernel.Lam("a", natTy, kernel.Lam("d", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType)))),                                                                       // atomicAdd
			kernel.Lam("t", natTy, kernel.Lam("a", natTy, kernel.Lam("o", kernel.Const(opsem.ExprType), kernel.Lam("nw", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType))))),                       // atomicCAS
			kernel.Lam("id", natTy, kernel.Lam("b", stmtTy, kernel.Lam("ihb", kernel.Prop(), kernel.Const(opsem.TrueType)))),                                                                                  // label
			kernel.Lam("id", natTy, kernel.Const(opsem.TrueType)),                                                                                                                                             // branch
			kernel.Lam("c", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType)),                                                                                                                       // assert
			kernel.Lam("vs", kernel.App(kernel.Const(opsem.ListType), kernel.Const(opsem.ExprType)), kernel.Const(opsem.TrueType)),                                                                            // observe
			kernel.Lam("dsts", kernel.App(kernel.Const(opsem.ListType), natTy), kernel.Lam("f", natTy, kernel.Lam("a", kernel.App(kernel.Const(opsem.ListType), kernel.Const(opsem.ExprType)), kernel.Const(opsem.TrueType)))), // call
			kernel.Lam("dsts", kernel.App(kernel.Const(opsem.ListType), natTy), kernel.Lam("b", stmtTy, kernel.Lam("ihb", kernel.Prop(), kernel.Const(opsem.TrueType)))),                                    // callRun
			kernel.Lam("c", kernel.App(kernel.Const(opsem.OptionType), kernel.Const(opsem.ExprType)), kernel.Lam("b", stmtTy, kernel.Lam("cur", stmtTy, kernel.Lam("ihb", kernel.Prop(), kernel.Lam("ihc", kernel.Prop(), kernel.Const(opsem.TrueType)))))), // forRun
			kernel.Lam("vd", natTy, kernel.Lam("od", natTy, kernel.Lam("ch", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType)))),                                                                    // recvOk
			kernel.Lam("d", natTy, kernel.Lam("s", natTy, kernel.Const(opsem.TrueType))),                                                                                                                      // allocStruct
			kernel.Lam("b", kernel.Const(opsem.ExprType), kernel.Lam("f", natTy, kernel.Const(opsem.TrueType))),                                                                                               // initMutex
			kernel.Lam("d", natTy, kernel.Lam("l", kernel.Const(opsem.ExprType), kernel.Lam("t", kernel.Const(opsem.TypeType), kernel.Const(opsem.TrueType)))),                                                // makeSlice
			kernel.Lam("d", natTy, kernel.Lam("s", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType))),                                                                                               // len
			kernel.Lam("d", kernel.Const(opsem.ExprType), kernel.Lam("s", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType))),                                                                        // copy
			kernel.Lam("d", natTy, kernel.Lam("b", kernel.Const(opsem.ExprType), kernel.Lam("f", natTy, kernel.Const(opsem.TrueType)))),                                                                       // atomicLoadPtr
			kernel.Lam("d", natTy, kernel.Lam("b", kernel.Const(opsem.ExprType), kernel.Lam("f", natTy, kernel.Lam("de", kernel.Const(opsem.ExprType), kernel.Const(opsem.TrueType))))),                       // atomicAddPtr
			kernel.Var(0),
		),
	)
	headStmt := kernel.Lam("c", sysCfgTy,
		apps(kernel.Const(opsem.SysConfigRec, kernel.Succ(kernel.Zero())),
			kernel.Lam("_", sysCfgTy, kernel.Prop()),
			kernel.Lam("sys", kernel.Const(opsem.SysStateType),
				apps(kernel.Const(opsem.SysStateRec, kernel.Succ(kernel.Zero())),
					kernel.Lam("_", kernel.Const(opsem.SysStateType), kernel.Prop()),
					kernel.Lam("ts", kernel.App(kernel.Const(opsem.ListType), threadTy),
						kernel.Lam("g", kernel.Const(opsem.GlobalStateType),
							apps(kernel.Const(opsem.ListRec, kernel.Succ(kernel.Zero())),
								threadTy,
								kernel.Lam("_", kernel.App(kernel.Const(opsem.ListType), threadTy), kernel.Prop()),
								kernel.Const(opsem.FalseType),
								kernel.Lam("th", threadTy, kernel.Lam("rest", kernel.App(kernel.Const(opsem.ListType), threadTy), kernel.Lam("_ih", kernel.Prop(),
									apps(kernel.Const(opsem.ThreadStateRec, kernel.Succ(kernel.Zero())),
										kernel.Lam("_", threadTy, kernel.Prop()),
										kernel.Lam("tid", natTy, kernel.Lam("st", stmtTy, kernel.Lam("loc", kernel.Const(opsem.LocalStateType), kernel.App(motiveStmt, kernel.Var(1))))),
										kernel.Var(2),
									),
								))),
								kernel.Var(1),
							),
						),
					),
					kernel.Var(0),
				),
			),
			kernel.Const(opsem.FalseType),
			kernel.Lam("g", kernel.Const(opsem.GlobalStateType), kernel.Const(opsem.FalseType)),
			kernel.Lam("pv", valTy, kernel.Lam("g", kernel.Const(opsem.GlobalStateType), kernel.Const(opsem.FalseType))),
			kernel.Var(0),
		),
	)
	s0NeS1 := kernel.Lam("heq", mkEq(sysCfgTy, s0, s1),
		apps(kernel.Const("Eq.rec", kernel.Succ(kernel.Zero()), kernel.Zero()),
			sysCfgTy, s0,
			kernel.Lam("x", sysCfgTy, kernel.Lam("_", mkEq(sysCfgTy, s0, kernel.Var(0)), kernel.App(headStmt, kernel.Var(1)))),
			kernel.Const(opsem.TrueIntro),
			s1, kernel.Var(0),
		),
	)
	evAlwaysEnabled := apps(kernel.Const("Exists.intro", kernel.Succ(kernel.Zero())),
		natTy,
		kernel.Lam("i", natTy, apps(kernel.Const(opsem.Always), kernel.Lam("n", natTy, apps(kernel.Const(opsem.Enabled), actionA, kernel.App(trStutter, kernel.Var(0)))), kernel.Var(0))),
		mkNat(0),
		kernel.Lam("n", natTy, kernel.Lam("_hle", apps(kernel.Const(opsem.NatLe), mkNat(0), kernel.Var(0)),
			apps(kernel.Const("Exists.intro", kernel.Succ(kernel.Zero())),
				sysCfgTy,
				kernel.Lam("s'", sysCfgTy, apps(actionA, s0, kernel.Var(0))),
				s1,
				apps(kernel.Const(opsem.AndIntro), mkEq(sysCfgTy, s0, s0), mkEq(sysCfgTy, s1, s1), mkEqRefl(sysCfgTy, s0), mkEqRefl(sysCfgTy, s1)),
			),
		)),
	)
	notWeakFairProp := kernel.App(kernel.Const(opsem.Not), apps(kernel.Const(opsem.WeakFair), actionA, trStutter))
	notWeakFairProof := kernel.Lam("hwf", apps(kernel.Const(opsem.WeakFair), actionA, trStutter),
		apps(kernel.Const("Exists.rec", kernel.Succ(kernel.Zero())),
			natTy,
			kernel.Lam("n", natTy, apps(kernel.Const(opsem.And), apps(kernel.Const(opsem.NatLe), mkNat(0), kernel.Var(0)), apps(kernel.Const(opsem.Taken), actionA, trStutter, kernel.Var(0)))),
			kernel.Lam("_", apps(kernel.Const(opsem.Eventually), apps(kernel.Const(opsem.Taken), actionA, trStutter), mkNat(0)), kernel.Const(opsem.FalseType)),
			kernel.Lam("n", natTy, kernel.Lam("hpair", apps(kernel.Const(opsem.And), apps(kernel.Const(opsem.NatLe), mkNat(0), kernel.Var(0)), apps(kernel.Const(opsem.Taken), actionA, trStutter, kernel.Var(0))),
				apps(kernel.Const(opsem.AndRec, kernel.Zero()),
					apps(kernel.Const(opsem.NatLe), mkNat(0), kernel.Var(1)),
					apps(kernel.Const(opsem.Taken), actionA, trStutter, kernel.Var(1)),
					kernel.Lam("_", apps(kernel.Const(opsem.And), apps(kernel.Const(opsem.NatLe), mkNat(0), kernel.Var(1)), apps(kernel.Const(opsem.Taken), actionA, trStutter, kernel.Var(1))), kernel.Const(opsem.FalseType)),
					kernel.Lam("_hle", apps(kernel.Const(opsem.NatLe), mkNat(0), kernel.Var(1)),
						kernel.Lam("htaken", apps(kernel.Const(opsem.Taken), actionA, trStutter, kernel.Var(2)),
							apps(kernel.Const(opsem.AndRec, kernel.Zero()),
								mkEq(sysCfgTy, s0, s0), mkEq(sysCfgTy, s0, s1),
								kernel.Lam("_", apps(kernel.Const(opsem.And), mkEq(sysCfgTy, s0, s0), mkEq(sysCfgTy, s0, s1)), kernel.Const(opsem.FalseType)),
								kernel.Lam("_h0", mkEq(sysCfgTy, s0, s0), kernel.Lam("h01", mkEq(sysCfgTy, s0, s1), kernel.App(s0NeS1, kernel.Var(0)))),
								kernel.Var(0),
							),
						),
					),
					kernel.Var(0),
				),
			)),
			kernel.App(kernel.App(kernel.Var(0), evAlwaysEnabled), mkNat(0)),
		),
	)
	wfThm, err := env.Prove("stutter_rejected_weak_fair", notWeakFairProp, notWeakFairProof)
	if err != nil {
		t.Fatalf("WeakFair rejection proof failed: %v", err)
	}
	assertOnlyFoundationAxioms(t, env, wfThm.Axioms())

	// 3. StrongFair A tr -> WeakFair A tr universally.
	actionTy := kernel.Const(opsem.ActionType)
	infTraceTy := kernel.Const(opsem.InfTraceType)
	sfToWfProp := kernel.Pi("A", actionTy, kernel.Pi("tr", infTraceTy,
		kernel.Arrow(apps(kernel.Const(opsem.StrongFair), kernel.Var(1), kernel.Var(0)), apps(kernel.Const(opsem.WeakFair), kernel.Var(1), kernel.Var(0))),
	))
	sfToWfProof := kernel.Lam("A", actionTy, kernel.Lam("tr", infTraceTy,
		kernel.Lam("hsf", apps(kernel.Const(opsem.StrongFair), kernel.Var(1), kernel.Var(0)),
			kernel.Lam("hea", apps(kernel.Const(opsem.EventuallyAlways), kernel.Lam("n", natTy, apps(kernel.Const(opsem.Enabled), kernel.Var(3), kernel.App(kernel.Var(2), kernel.Var(0))))),
				kernel.App(kernel.Var(1), kernel.Lam("k", natTy,
					apps(kernel.Const("Exists.rec", kernel.Succ(kernel.Zero())),
						natTy,
						kernel.Lam("i", natTy, apps(kernel.Const(opsem.Always), kernel.Lam("n", natTy, apps(kernel.Const(opsem.Enabled), kernel.Var(6), kernel.App(kernel.Var(5), kernel.Var(0)))), kernel.Var(0))),
						kernel.Lam("_", apps(kernel.Const(opsem.EventuallyAlways), kernel.Lam("n", natTy, apps(kernel.Const(opsem.Enabled), kernel.Var(5), kernel.App(kernel.Var(4), kernel.Var(0))))), apps(kernel.Const(opsem.Eventually), kernel.Lam("n", natTy, apps(kernel.Const(opsem.Enabled), kernel.Var(6), kernel.App(kernel.Var(5), kernel.Var(0)))), kernel.Var(1))),
						kernel.Lam("i", natTy, kernel.Lam("halways", apps(kernel.Const(opsem.Always), kernel.Lam("n", natTy, apps(kernel.Const(opsem.Enabled), kernel.Var(6), kernel.App(kernel.Var(5), kernel.Var(0)))), kernel.Var(0)),
							apps(kernel.Const("Exists.intro", kernel.Succ(kernel.Zero())),
								natTy,
								kernel.Lam("n", natTy, apps(kernel.Const(opsem.And), apps(kernel.Const(opsem.NatLe), kernel.Var(3), kernel.Var(0)), apps(kernel.Const(opsem.Enabled), kernel.Var(7), kernel.App(kernel.Var(6), kernel.Var(0))))),
								apps(kernel.Const(opsem.NatAdd), kernel.Var(1), kernel.Var(2)),
								apps(kernel.Const(opsem.AndIntro),
									apps(kernel.Const(opsem.NatLe), kernel.Var(2), apps(kernel.Const(opsem.NatAdd), kernel.Var(1), kernel.Var(2))),
									apps(kernel.Const(opsem.Enabled), kernel.Var(6), kernel.App(kernel.Var(5), apps(kernel.Const(opsem.NatAdd), kernel.Var(1), kernel.Var(2)))),
									apps(kernel.Const(opsem.NatLeAddLeft), kernel.Var(1), kernel.Var(2)),
									apps(kernel.Var(0), apps(kernel.Const(opsem.NatAdd), kernel.Var(1), kernel.Var(2)), apps(kernel.Const(opsem.NatLeAddRight), kernel.Var(1), kernel.Var(2))),
								),
							),
						)),
						kernel.Var(1),
					),
				)),
			),
		),
	))
	sfThm, err := env.Prove("strong_fair_implies_weak_fair", sfToWfProp, sfToWfProof)
	if err != nil {
		t.Fatalf("StrongFair -> WeakFair proof failed: %v", err)
	}
	assertOnlyFoundationAxioms(t, env, sfThm.Axioms())
}

func TestRound2Fixes(t *testing.T) {
	env := kernel.NewEnv()
	if err := opsem.Register(env); err != nil {
		t.Fatalf("Register failed: %v", err)
	}

	natTy := kernel.Const(opsem.NatType)
	boolTy := kernel.Const(opsem.BoolType)
	valTy := kernel.Const(opsem.ValType)
	exprTy := kernel.Const(opsem.ExprType)
	accTy := kernel.Const(opsem.AccessType)
	deferTy := kernel.Const(opsem.DeferFrameType)
	muStateTy := kernel.Const(opsem.MutexStateType)
	chanStateTy := kernel.Const(opsem.ChanStateType)
	vcTy := kernel.Const(opsem.VClockType)
	vcMapPairTy := apps(kernel.Const(opsem.ProdType), natTy, vcTy)
	u8IRTy := apps(kernel.Const(opsem.TypeInt), kernel.Const(opsem.BitWidthW8), mkBool(false))
	bv1 := mkBV8(1)
	e1 := kernel.App(kernel.Const(opsem.ExprLit), apps(kernel.Const(opsem.LitInt), bv1, mkBool(false)))
	p0 := emptyProg()
	emptyHeap := kernel.App(kernel.Const(opsem.ListNil), apps(kernel.Const(opsem.ProdType), natTy, valTy))
	emptyMutexes := kernel.App(kernel.Const(opsem.ListNil), apps(kernel.Const(opsem.ProdType), natTy, muStateTy))
	emptyChans := kernel.App(kernel.Const(opsem.ListNil), apps(kernel.Const(opsem.ProdType), natTy, chanStateTy))
	emptyAtomicVC := kernel.App(kernel.Const(opsem.ListNil), vcMapPairTy)
	emptyDefers := kernel.App(kernel.Const(opsem.ListNil), deferTy)
	emptyFrames := kernel.App(kernel.Const(opsem.ListNil), kernel.Const(opsem.CallFrameType))
	emptyObs := kernel.App(kernel.Const(opsem.ListNil), valTy)
	noPanic := kernel.Const(opsem.PanicNone)
	emptyVC := mkVC()

	// 1. StepSeqLeft guard: CanSeqLeft returns false on StmtPanicRun and StmtReturnRun, true on StmtSkip.
	panicRun := kernel.App(kernel.Const(opsem.StmtPanicRun), e1)
	returnRunNone := kernel.App(kernel.Const(opsem.StmtReturnRun), kernel.App(kernel.Const(opsem.ListNil), exprTy))
	if _, err := env.Prove("can_seq_left_panic_run_false",
		mkEq(boolTy, kernel.App(kernel.Const(opsem.CanSeqLeft), panicRun), mkBool(false)),
		mkEqRefl(boolTy, mkBool(false))); err != nil {
		t.Fatalf("CanSeqLeft(StmtPanicRun) = false failed: %v", err)
	}
	if _, err := env.Prove("can_seq_left_return_run_false",
		mkEq(boolTy, kernel.App(kernel.Const(opsem.CanSeqLeft), returnRunNone), mkBool(false)),
		mkEqRefl(boolTy, mkBool(false))); err != nil {
		t.Fatalf("CanSeqLeft(StmtReturnRun) = false failed: %v", err)
	}
	if _, err := env.Prove("can_seq_left_skip_true",
		mkEq(boolTy, kernel.App(kernel.Const(opsem.CanSeqLeft), kernel.Const(opsem.StmtSkip)), mkBool(true)),
		mkEqRefl(boolTy, mkBool(true))); err != nil {
		t.Fatalf("CanSeqLeft(StmtSkip) = true failed: %v", err)
	}
	// Prove Not (Eq Bool (CanSeqLeft (StmtPanicRun e1)) true) via Bool.rec discrimination.
	boolDisj := kernel.Lam("heq", mkEq(boolTy, mkBool(false), mkBool(true)),
		apps(kernel.Const("Eq.rec", kernel.Succ(kernel.Zero()), kernel.Zero()),
			boolTy, mkBool(false),
			kernel.Lam("b", boolTy, kernel.Lam("_", mkEq(boolTy, mkBool(false), kernel.Var(0)),
				apps(kernel.Const(opsem.BoolRec, kernel.Succ(kernel.Zero())),
					kernel.Lam("_", boolTy, kernel.Prop()),
					kernel.Const(opsem.TrueType), kernel.Const(opsem.FalseType), kernel.Var(1)))),
			kernel.Const(opsem.TrueIntro), mkBool(true), kernel.Var(0)))
	if _, err := env.Prove("cannot_seq_left_panic_run",
		kernel.App(kernel.Const(opsem.Not), mkEq(boolTy, kernel.App(kernel.Const(opsem.CanSeqLeft), panicRun), mkBool(true))),
		boolDisj); err != nil {
		t.Fatalf("Not (CanSeqLeft(PanicRun) = true) failed: %v", err)
	}

	// 2a. Plain write by thread 0 followed by unsynchronized atomic.Load / atomic.Store by thread 1 -> UB.
	acc0Wr := apps(kernel.Const(opsem.AccessMk), mkNat(0), mkNat(0), kernel.Const(opsem.AccWrite), mkNat(1))
	pendingWr := mkList(accTy, acc0Wr)
	gPending := apps(kernel.Const(opsem.GlobalStateMk), emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, pendingWr, mkNat(1), emptyObs)
	locT1 := apps(kernel.Const(opsem.LocalStateMk), emptyHeap, emptyDefers, noPanic, emptyVC, emptyFrames)
	vc1Tick := mkVC([2]int{1, 1})
	mkConflictProof := func(vc kernel.Term, t1, a1 int, k1 string, tm1 int, t2, a2 int, k2 string, tm2 int, sameA, sameT bool, seen int, lt bool) kernel.Term {
		return apps(kernel.Const(opsem.ConflictEqMk),
			vc, mkNat(t1), mkNat(a1), kernel.Const(k1), mkNat(tm1), mkNat(t2), mkNat(a2), kernel.Const(k2), mkNat(tm2),
			mkBool(sameA), mkBool(sameT), mkNat(seen), mkBool(lt),
			apps(kernel.Const(opsem.NatBeqEqMk), mkNat(a1), mkNat(a2)),
			apps(kernel.Const(opsem.NatBeqEqMk), mkNat(t1), mkNat(t2)),
			apps(kernel.Const(opsem.VCGetEqMk), vc, mkNat(t1)),
			apps(kernel.Const(opsem.NatLtbEqMk), mkNat(seen), mkNat(tm1)),
		)
	}
	acc1AtRd := apps(kernel.Const(opsem.AccessMk), mkNat(1), mkNat(0), kernel.Const(opsem.AccAtomicRead), mkNat(1))
	if _, err := env.Prove("plain_then_atomic_load_ub",
		apps(kernel.Const(opsem.Step), p0, mkNat(1),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtAtomicLoad), mkNat(5), mkNat(0)), locT1, gPending),
			kernel.Const(opsem.ConfigUB)),
		apps(kernel.Const(opsem.StepAtomicLoadRace),
			p0, mkNat(1), mkNat(5), mkNat(0), emptyVC, emptyVC, vc1Tick, mkNat(1), locT1, gPending,
			apps(kernel.Const(opsem.VCMapGetEqMk), emptyAtomicVC, mkNat(0)),
			apps(kernel.Const(opsem.VCJoinEqMk), emptyVC, emptyVC),
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(1)),
			apps(kernel.Const(opsem.VCGetEqMk), vc1Tick, mkNat(1)),
			apps(kernel.Const(opsem.HasRaceEqCons),
				acc0Wr, kernel.App(kernel.Const(opsem.ListNil), accTy), vc1Tick, acc1AtRd, mkBool(true), mkBool(false),
				mkConflictProof(vc1Tick, 0, 0, opsem.AccWrite, 1, 1, 0, opsem.AccAtomicRead, 1, true, false, 0, true),
				apps(kernel.Const(opsem.HasRaceEqNil), vc1Tick, acc1AtRd)),
		)); err != nil {
		t.Fatalf("plain-then-atomic.Load UB proof failed: %v", err)
	}
	acc1AtWr := apps(kernel.Const(opsem.AccessMk), mkNat(1), mkNat(0), kernel.Const(opsem.AccAtomicWrite), mkNat(1))
	if _, err := env.Prove("plain_then_atomic_store_ub",
		apps(kernel.Const(opsem.Step), p0, mkNat(1),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtAtomicStore), mkNat(0), e1), locT1, gPending),
			kernel.Const(opsem.ConfigUB)),
		apps(kernel.Const(opsem.StepAtomicStoreRace),
			p0, mkNat(1), mkNat(0), e1, vc1Tick, mkNat(1), locT1, gPending,
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(1)),
			apps(kernel.Const(opsem.VCGetEqMk), vc1Tick, mkNat(1)),
			apps(kernel.Const(opsem.HasRaceEqCons),
				acc0Wr, kernel.App(kernel.Const(opsem.ListNil), accTy), vc1Tick, acc1AtWr, mkBool(true), mkBool(false),
				mkConflictProof(vc1Tick, 0, 0, opsem.AccWrite, 1, 1, 0, opsem.AccAtomicWrite, 1, true, false, 0, true),
				apps(kernel.Const(opsem.HasRaceEqNil), vc1Tick, acc1AtWr)),
		)); err != nil {
		t.Fatalf("plain-then-atomic.Store UB proof failed: %v", err)
	}

	// 2b. Compound expression reading racing global inside local assign -> UB via StepAssignLocalRace.
	gExpr := apps(kernel.Const(opsem.ExprGlobal), mkNat(0), u8IRTy)
	compoundRhs := apps(kernel.Const(opsem.ExprBinary), kernel.Const(opsem.BinOpAdd), gExpr, e1)
	acc1Rd0 := apps(kernel.Const(opsem.AccessMk), mkNat(1), mkNat(0), kernel.Const(opsem.AccRead), mkNat(0))
	if _, err := env.Prove("local_assign_compound_global_read_race_ub",
		apps(kernel.Const(opsem.Step), p0, mkNat(1),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtAssign), apps(kernel.Const(opsem.ExprIdent), mkNat(9), u8IRTy), compoundRhs), locT1, gPending),
			kernel.Const(opsem.ConfigUB)),
		apps(kernel.Const(opsem.StepAssignLocalRace),
			p0, mkNat(1), mkNat(9), u8IRTy, compoundRhs, locT1, gPending,
			apps(kernel.Const(opsem.HasExprGlobalRaceBinL),
				pendingWr, emptyVC, mkNat(1), kernel.Const(opsem.BinOpAdd), gExpr, e1,
				apps(kernel.Const(opsem.HasExprGlobalRaceGlob),
					pendingWr, emptyVC, mkNat(1), mkNat(0), u8IRTy, mkNat(0),
					apps(kernel.Const(opsem.VCGetEqMk), emptyVC, mkNat(1)),
					apps(kernel.Const(opsem.HasRaceEqCons),
						acc0Wr, kernel.App(kernel.Const(opsem.ListNil), accTy), emptyVC, acc1Rd0, mkBool(true), mkBool(false),
						mkConflictProof(emptyVC, 0, 0, opsem.AccWrite, 1, 1, 0, opsem.AccRead, 0, true, false, 0, true),
						apps(kernel.Const(opsem.HasRaceEqNil), emptyVC, acc1Rd0)),
				)),
		)); err != nil {
		t.Fatalf("compound expr global read race UB proof failed: %v", err)
	}

	// 3. StepReturnVoidStart -> StepReturnVoidDone completes void return cleanly.
	gEmpty := apps(kernel.Const(opsem.GlobalStateMk), emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, kernel.App(kernel.Const(opsem.ListNil), accTy), mkNat(0), emptyObs)
	retVoid := kernel.App(kernel.Const(opsem.StmtReturn), kernel.App(kernel.Const(opsem.ListNil), exprTy))
	if _, err := env.Prove("return_void_start",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), retVoid, locT1, gEmpty),
			apps(kernel.Const(opsem.ConfigRunning), returnRunNone, locT1, gEmpty)),
		apps(kernel.Const(opsem.StepReturnVoidStart), p0, mkNat(0), locT1, gEmpty)); err != nil {
		t.Fatalf("StepReturnVoidStart proof failed: %v", err)
	}
	if _, err := env.Prove("return_void_done",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), returnRunNone, locT1, gEmpty),
			apps(kernel.Const(opsem.ConfigReturned), kernel.Const(opsem.ValNil), gEmpty)),
		apps(kernel.Const(opsem.StepReturnVoidDone), p0, mkNat(0), emptyHeap, emptyVC, gEmpty)); err != nil {
		t.Fatalf("StepReturnVoidDone proof failed: %v", err)
	}

	// 4. EmbedProgram global short-name collision: parameter/local "x" stays ExprIdent while global "example.com/demo.x" becomes ExprGlobal.
	u8Ty := coreir.Type{Kind: coreir.TypeUint8, Bits: 8, Signed: false}
	shadowProg := &coreir.Program{
		PkgPath: "example.com/demo",
		PtrSize: 8,
		Globals: map[string]coreir.Global{
			"x": {Sym: "example.com/demo.x", Name: "x", Type: u8Ty},
		},
		Funcs: map[string]*coreir.Func{
			"shadow": {
				Sym:    "example.com/demo.shadow",
				Name:   "shadow",
				Params: []coreir.Var{{Name: "x", Type: u8Ty}},
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtAssign,
						Lhs:  []coreir.Expr{{Kind: coreir.ExprIdent, Sym: "example.com/demo.x", Name: "x", Type: u8Ty}},
						Rhs:  []coreir.Expr{{Kind: coreir.ExprIdent, Name: "x", Type: u8Ty}},
					},
				},
			},
		},
	}
	emb, err := opsem.EmbedProgram(env, shadowProg)
	if err != nil {
		t.Fatalf("EmbedProgram(shadowProg) failed: %v", err)
	}
	progTy := kernel.Const(opsem.ProgramType)
	if _, err := env.Prove("shadow_prog_well_typed", mkEq(progTy, emb, emb), mkEqRefl(progTy, emb)); err != nil {
		t.Fatalf("shadowProg failed kernel type check: %v", err)
	}
	s := emb.String()
	// Must contain BOTH ExprGlobal (for LHS package global) and ExprIdent (for RHS shadowed param).
	if !strings.Contains(s, "("+opsem.StmtAssign+" (("+opsem.ExprGlobal) || !strings.Contains(s, "("+opsem.ExprIdent+" ") {
		t.Fatalf("expected StmtAssign with ExprGlobal LHS and ExprIdent RHS, got %s", s)
	}

	// 5. StepAssignLocal reading a global from fresh vc=[] ticks vc to {0:1}, records AccRead with time=1,
	// and a subsequent unsynchronized write by thread 1 triggers HasRaceEq ... true (and Config.ub).
	val1 := apps(kernel.Const(opsem.ValInt), bv1, mkBool(false))
	gHeapWith0 := mkList(apps(kernel.Const(opsem.ProdType), natTy, valTy), mkPair(natTy, valTy, mkNat(0), val1))
	locT0Fresh := apps(kernel.Const(opsem.LocalStateMk), emptyHeap, emptyDefers, noPanic, emptyVC, emptyFrames)
	vcT0Ticked := mkVC([2]int{0, 1})
	acc0Rd1 := apps(kernel.Const(opsem.AccessMk), mkNat(0), mkNat(0), kernel.Const(opsem.AccRead), mkNat(1))
	pendingAfterRd := mkList(accTy, acc0Rd1)
	lhAfterRd := mkList(apps(kernel.Const(opsem.ProdType), natTy, valTy), mkPair(natTy, valTy, mkNat(9), val1))
	gBeforeRd := apps(kernel.Const(opsem.GlobalStateMk), gHeapWith0, emptyMutexes, emptyChans, emptyAtomicVC, kernel.App(kernel.Const(opsem.ListNil), accTy), mkNat(1), emptyObs)
	gAfterRd := apps(kernel.Const(opsem.GlobalStateMk), gHeapWith0, emptyMutexes, emptyChans, emptyAtomicVC, pendingAfterRd, mkNat(1), emptyObs)
	assignFromGlobal := apps(kernel.Const(opsem.StmtAssign), apps(kernel.Const(opsem.ExprIdent), mkNat(9), u8IRTy), gExpr)
	if _, err := env.Prove("assign_local_global_read_ticks_vc",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), assignFromGlobal, locT0Fresh, gBeforeRd),
			apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip),
				apps(kernel.Const(opsem.LocalStateMk), lhAfterRd, emptyDefers, noPanic, vcT0Ticked, emptyFrames),
				gAfterRd)),
		apps(kernel.Const(opsem.StepAssignLocal),
			p0, mkNat(0), mkNat(9), u8IRTy, gExpr, val1,
			emptyHeap, lhAfterRd, emptyDefers, noPanic, emptyVC, vcT0Ticked, emptyFrames,
			gHeapWith0, emptyMutexes, emptyChans, emptyAtomicVC, kernel.App(kernel.Const(opsem.ListNil), accTy), pendingAfterRd, mkNat(1), emptyObs,
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.NoExprGlobalRaceGlobal),
				kernel.App(kernel.Const(opsem.ListNil), accTy), vcT0Ticked, mkNat(0), mkNat(0), u8IRTy, mkNat(1),
				apps(kernel.Const(opsem.VCGetEqMk), vcT0Ticked, mkNat(0)),
				apps(kernel.Const(opsem.HasRaceEqNil), vcT0Ticked, acc0Rd1)),
			apps(kernel.Const(opsem.EvalEqGlobal), emptyHeap, gHeapWith0, mkNat(0), u8IRTy),
			apps(kernel.Const(opsem.HeapWriteEqMk), emptyHeap, mkNat(9), val1),
		)); err != nil {
		t.Fatalf("StepAssignLocal ticked vc proof failed: %v", err)
	}
	// Thread 1 unsynchronized write races against recorded acc0Rd1 (time=1 > vc1[0]=0).
	if _, err := env.Prove("recorded_read_triggers_write_race",
		apps(kernel.Const(opsem.HasRaceEq), pendingAfterRd, vc1Tick, acc1AtWr, mkBool(true)),
		apps(kernel.Const(opsem.HasRaceEqCons),
			acc0Rd1, kernel.App(kernel.Const(opsem.ListNil), accTy), vc1Tick, acc1AtWr, mkBool(true), mkBool(false),
			mkConflictProof(vc1Tick, 0, 0, opsem.AccRead, 1, 1, 0, opsem.AccAtomicWrite, 1, true, false, 0, true),
			apps(kernel.Const(opsem.HasRaceEqNil), vc1Tick, acc1AtWr))); err != nil {
		t.Fatalf("recorded read triggering write race failed: %v", err)
	}
}

func TestOpSemConcreteAssertObserveAndInit(t *testing.T) {
	env := kernel.NewEnv()
	if err := opsem.Register(env); err != nil {
		t.Fatalf("Register failed: %v", err)
	}

	natTy := kernel.Const(opsem.NatType)
	boolTy := kernel.Const(opsem.BoolType)
	valTy := kernel.Const(opsem.ValType)
	exprTy := kernel.Const(opsem.ExprType)
	stmtTy := kernel.Const(opsem.StmtType)
	accTy := kernel.Const(opsem.AccessType)
	deferTy := kernel.Const(opsem.DeferFrameType)
	frameTy := kernel.Const(opsem.CallFrameType)
	muStateTy := kernel.Const(opsem.MutexStateType)
	chanStateTy := kernel.Const(opsem.ChanStateType)
	vcTy := kernel.Const(opsem.VClockType)
	vcMapPairTy := apps(kernel.Const(opsem.ProdType), natTy, vcTy)
	funcTy := kernel.Const(opsem.FuncType)
	globalTy := kernel.Const(opsem.GlobalType)
	thTy := kernel.Const(opsem.ThreadStateType)
	heapEntryTy := apps(kernel.Const(opsem.ProdType), natTy, valTy)
	u8IRTy := apps(kernel.Const(opsem.TypeInt), kernel.Const(opsem.BitWidthW8), mkBool(false))

	emptyHeap := kernel.App(kernel.Const(opsem.ListNil), heapEntryTy)
	emptyMutexes := kernel.App(kernel.Const(opsem.ListNil), apps(kernel.Const(opsem.ProdType), natTy, muStateTy))
	emptyChans := kernel.App(kernel.Const(opsem.ListNil), apps(kernel.Const(opsem.ProdType), natTy, chanStateTy))
	emptyAtomicVC := kernel.App(kernel.Const(opsem.ListNil), vcMapPairTy)
	emptyAccs := kernel.App(kernel.Const(opsem.ListNil), accTy)
	emptyDefers := kernel.App(kernel.Const(opsem.ListNil), deferTy)
	emptyFrames := kernel.App(kernel.Const(opsem.ListNil), frameTy)
	emptyObs := kernel.App(kernel.Const(opsem.ListNil), valTy)
	emptyVC := mkVC()
	noPanic := kernel.Const(opsem.PanicNone)
	noneExpr := kernel.App(kernel.Const(opsem.OptionNone), exprTy)
	noneNat := kernel.App(kernel.Const(opsem.OptionNone), natTy)
	someExpr := func(e kernel.Term) kernel.Term { return mkOptSome(exprTy, e) }

	mkLoc := func(lh, ds, pan, vc, fs kernel.Term) kernel.Term {
		return apps(kernel.Const(opsem.LocalStateMk), lh, ds, pan, vc, fs)
	}
	mkG := func(gh, ms, cs, av, ps, na, obs kernel.Term) kernel.Term {
		return apps(kernel.Const(opsem.GlobalStateMk), gh, ms, cs, av, ps, na, obs)
	}
	mkSys := func(ts, g kernel.Term) kernel.Term {
		return kernel.App(kernel.Const(opsem.SysConfigRunning), apps(kernel.Const(opsem.SysStateMk), ts, g))
	}
	mkTh := func(tid int, s, l kernel.Term) kernel.Term {
		return apps(kernel.Const(opsem.ThreadStateMk), mkNat(tid), s, l)
	}

	eTrue := kernel.App(kernel.Const(opsem.ExprLit), kernel.App(kernel.Const(opsem.LitBool), mkBool(true)))
	eFalse := kernel.App(kernel.Const(opsem.ExprLit), kernel.App(kernel.Const(opsem.LitBool), mkBool(false)))
	bv0, bv1 := mkBV8(0), mkBV8(1)
	val0 := apps(kernel.Const(opsem.ValInt), bv0, mkBool(false))
	val1 := apps(kernel.Const(opsem.ValInt), bv1, mkBool(false))
	e0 := kernel.App(kernel.Const(opsem.ExprLit), apps(kernel.Const(opsem.LitInt), bv0, mkBool(false)))
	e1 := kernel.App(kernel.Const(opsem.ExprLit), apps(kernel.Const(opsem.LitInt), bv1, mkBool(false)))

	// 1. InitSysConfig + StmtAssert true -> StmtSkip.
	assertTrueS := kernel.App(kernel.Const(opsem.StmtAssert), eTrue)
	fnAssertTrue := apps(kernel.Const(opsem.FuncMk), mkNat(1), mkList(natTy), mkList(natTy), mkBool(false), assertTrueS)
	pAssertTrue := apps(kernel.Const(opsem.ProgramMk), mkNat(8), mkList(globalTy), mkList(funcTy, fnAssertTrue))
	initTrue := apps(kernel.Const(opsem.InitSysConfig), pAssertTrue, mkNat(1))
	loc0 := mkLoc(emptyHeap, emptyDefers, noPanic, emptyVC, emptyFrames)
	g0 := mkG(emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, mkNat(0), emptyObs)
	vc0T1 := mkVC([2]int{0, 1})
	loc0T1 := mkLoc(emptyHeap, emptyDefers, noPanic, vc0T1, emptyFrames)
	emptyThs := kernel.App(kernel.Const(opsem.ListNil), thTy)

	if _, err := env.Prove("assert_true_from_init_skip",
		apps(kernel.Const(opsem.SysStep), pAssertTrue, initTrue, mkSys(mkList(thTy, mkTh(0, kernel.Const(opsem.StmtSkip), loc0T1)), g0)),
		apps(kernel.Const(opsem.SysStepThread),
			pAssertTrue, emptyThs, emptyThs, mkNat(0), assertTrueS, kernel.Const(opsem.StmtSkip), loc0, loc0T1, g0, g0,
			apps(kernel.Const(opsem.StepAssertTrue),
				pAssertTrue, mkNat(0), eTrue, emptyHeap, emptyDefers, noPanic, emptyVC, vc0T1, emptyFrames,
				emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, mkNat(0), emptyObs,
				apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
				apps(kernel.Const(opsem.NoExprGlobalRaceLit), emptyAccs, vc0T1, mkNat(0), kernel.App(kernel.Const(opsem.LitBool), mkBool(true))),
				apps(kernel.Const(opsem.EvalEqLitBool), emptyHeap, emptyHeap, mkBool(true)),
			),
		),
	); err != nil {
		t.Fatalf("StmtAssert true from InitSysConfig proof failed: %v", err)
	}

	// 2. StmtAssert false -> StmtPanic -> StmtPanicRun -> SysConfigPanicked.
	assertFalseS := kernel.App(kernel.Const(opsem.StmtAssert), eFalse)
	fnAssertFalse := apps(kernel.Const(opsem.FuncMk), mkNat(1), mkList(natTy), mkList(natTy), mkBool(false), assertFalseS)
	pAssertFalse := apps(kernel.Const(opsem.ProgramMk), mkNat(8), mkList(globalTy), mkList(funcTy, fnAssertFalse))
	initFalse := apps(kernel.Const(opsem.InitSysConfig), pAssertFalse, mkNat(1))
	failExpr := kernel.Const(opsem.AssertFailedExpr)
	failVal := kernel.Const(opsem.AssertFailedVal)
	panicS := kernel.App(kernel.Const(opsem.StmtPanic), failExpr)
	panicRunS := kernel.App(kernel.Const(opsem.StmtPanicRun), failExpr)
	locPan := mkLoc(emptyHeap, emptyDefers, kernel.App(kernel.Const(opsem.PanicSome), failVal), vc0T1, emptyFrames)

	if _, err := env.Prove("assert_false_to_panic_stmt",
		apps(kernel.Const(opsem.SysStep), pAssertFalse, initFalse, mkSys(mkList(thTy, mkTh(0, panicS, loc0T1)), g0)),
		apps(kernel.Const(opsem.SysStepThread),
			pAssertFalse, emptyThs, emptyThs, mkNat(0), assertFalseS, panicS, loc0, loc0T1, g0, g0,
			apps(kernel.Const(opsem.StepAssertFalsePanic),
				pAssertFalse, mkNat(0), eFalse, emptyHeap, emptyDefers, noPanic, emptyVC, vc0T1, emptyFrames,
				emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, mkNat(0), emptyObs,
				apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
				apps(kernel.Const(opsem.NoExprGlobalRaceLit), emptyAccs, vc0T1, mkNat(0), kernel.App(kernel.Const(opsem.LitBool), mkBool(false))),
				apps(kernel.Const(opsem.EvalEqLitBool), emptyHeap, emptyHeap, mkBool(false)),
			),
		),
	); err != nil {
		t.Fatalf("StmtAssert false -> StmtPanic proof failed: %v", err)
	}
	if _, err := env.Prove("assert_false_panic_enter_run",
		apps(kernel.Const(opsem.SysStep), pAssertFalse,
			mkSys(mkList(thTy, mkTh(0, panicS, loc0T1)), g0),
			mkSys(mkList(thTy, mkTh(0, panicRunS, locPan)), g0)),
		apps(kernel.Const(opsem.SysStepThread),
			pAssertFalse, emptyThs, emptyThs, mkNat(0), panicS, panicRunS, loc0T1, locPan, g0, g0,
			apps(kernel.Const(opsem.StepPanic),
				pAssertFalse, mkNat(0), failExpr, failVal, emptyHeap, emptyDefers, noPanic, vc0T1, emptyFrames, g0,
				apps(kernel.Const(opsem.EvalEqLitString), emptyHeap, emptyHeap, kernel.Const(opsem.AssertFailedMsgId)),
			),
		),
	); err != nil {
		t.Fatalf("StmtPanic -> StmtPanicRun proof failed: %v", err)
	}
	if _, err := env.Prove("assert_false_to_sysconfig_panicked",
		apps(kernel.Const(opsem.SysStep), pAssertFalse,
			mkSys(mkList(thTy, mkTh(0, panicRunS, locPan)), g0),
			apps(kernel.Const(opsem.SysConfigPanicked), failVal, g0)),
		apps(kernel.Const(opsem.SysStepPanicked),
			pAssertFalse, emptyThs, emptyThs, mkNat(0), panicRunS, locPan, failVal, g0, g0,
			apps(kernel.Const(opsem.StepPanicUncaught),
				pAssertFalse, mkNat(0), failExpr, failVal, emptyHeap, vc0T1, g0,
			),
		),
	); err != nil {
		t.Fatalf("StmtPanicRun -> SysConfigPanicked proof failed: %v", err)
	}

	// 3. StmtObserve [v] appends v to GlobalState.obs.
	obsS := kernel.App(kernel.Const(opsem.StmtObserve), mkList(exprTy, e1))
	gObs1 := mkG(emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, mkNat(0), mkList(valTy, val1))
	if _, err := env.Prove("observe_appends_val",
		apps(kernel.Const(opsem.Step), pAssertTrue, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), obsS, loc0, g0),
			apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip), loc0T1, gObs1)),
		apps(kernel.Const(opsem.StepObserve),
			pAssertTrue, mkNat(0), mkList(exprTy, e1), mkList(valTy, val1),
			emptyHeap, emptyDefers, noPanic, emptyVC, vc0T1, emptyFrames,
			emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, mkNat(0), emptyObs,
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.NoExprListGlobalRaceCons),
				emptyAccs, emptyAccs, emptyAccs, vc0T1, mkNat(0), e1, kernel.App(kernel.Const(opsem.ListNil), exprTy),
				apps(kernel.Const(opsem.NoExprGlobalRaceLit), emptyAccs, vc0T1, mkNat(0), apps(kernel.Const(opsem.LitInt), bv1, mkBool(false))),
				apps(kernel.Const(opsem.NoExprListGlobalRaceNil), emptyAccs, vc0T1, mkNat(0)),
			),
			apps(kernel.Const(opsem.EvalListEqCons),
				emptyHeap, emptyHeap, e1, kernel.App(kernel.Const(opsem.ListNil), exprTy), val1, kernel.App(kernel.Const(opsem.ListNil), valTy),
				apps(kernel.Const(opsem.EvalEqLitInt), emptyHeap, emptyHeap, bv1, mkBool(false)),
				apps(kernel.Const(opsem.EvalListEqNil), emptyHeap, emptyHeap),
			),
		),
	); err != nil {
		t.Fatalf("StmtObserve proof failed: %v", err)
	}
	if _, err := env.Prove("global_obs_proj",
		mkEq(kernel.App(kernel.Const(opsem.ListType), valTy), kernel.App(kernel.Const(opsem.GlobalObs), gObs1), mkList(valTy, val1)),
		mkEqRefl(kernel.App(kernel.Const(opsem.ListType), valTy), mkList(valTy, val1)),
	); err != nil {
		t.Fatalf("GlobalObs projection failed: %v", err)
	}

	// 4. StmtDecl + StmtFor + StmtCall sequence steps cleanly from InitSysConfig to SysConfigTerminated.
	// callee(p=10): returns p (StmtReturn (some (ident 10)))
	// entry(id=1): decl x = 0; for (x < 1) { x = call callee(1) }
	retParamExpr := apps(kernel.Const(opsem.ExprIdent), mkNat(10), u8IRTy)
	retParamList := mkList(exprTy, retParamExpr)
	retParam := kernel.App(kernel.Const(opsem.StmtReturn), retParamList)
	fnCallee := apps(kernel.Const(opsem.FuncMk), mkNat(2), mkList(natTy, mkNat(10)), mkList(natTy), mkBool(false), retParam)
	declX := apps(kernel.Const(opsem.StmtDecl), mkNat(5), u8IRTy, someExpr(e0))
	condLt := apps(kernel.Const(opsem.ExprBinary), kernel.Const(opsem.BinOpLt), apps(kernel.Const(opsem.ExprIdent), mkNat(5), u8IRTy), e1)
	dstXList := mkList(natTy, mkNat(5))
	callCallee := apps(kernel.Const(opsem.StmtCall), dstXList, mkNat(2), mkList(exprTy, e1))
	forLoop := apps(kernel.Const(opsem.StmtFor), someExpr(condLt), callCallee)
	forRun := func(cur kernel.Term) kernel.Term {
		return apps(kernel.Const(opsem.StmtForRun), someExpr(condLt), callCallee, cur)
	}
	entryBody := apps(kernel.Const(opsem.StmtSeq), declX, forLoop)
	fnEntry := apps(kernel.Const(opsem.FuncMk), mkNat(1), mkList(natTy), mkList(natTy, mkNat(5)), mkBool(false), entryBody)
	progSeq := apps(kernel.Const(opsem.ProgramMk), mkNat(8), mkList(globalTy), mkList(funcTy, fnEntry, fnCallee))

	initSeq := apps(kernel.Const(opsem.InitSysConfig), progSeq, mkNat(1))
	lhX0 := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(5), val0))
	lhX1 := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(5), val1))
	lhP1 := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(10), val1))
	vc0T2 := mkVC([2]int{0, 2})
	vc0T3 := mkVC([2]int{0, 3})

	locX0 := mkLoc(lhX0, emptyDefers, noPanic, vc0T1, emptyFrames)
	locX1 := mkLoc(lhX1, emptyDefers, noPanic, vc0T3, emptyFrames)
	frameX0 := apps(kernel.Const(opsem.CallFrameMk), dstXList, lhX0, emptyDefers, noPanic)
	locCallee := mkLoc(lhP1, emptyDefers, noPanic, vc0T2, mkList(frameTy, frameX0))
	callRunBody := apps(kernel.Const(opsem.StmtCallRun), dstXList, retParam)
	callRunRet := apps(kernel.Const(opsem.StmtCallRun), dstXList, kernel.App(kernel.Const(opsem.StmtReturnRun), retParamList))

	// Step A: decl x = 0; for ... -> skip; for ... -> for ...
	sA1 := mkSys(mkList(thTy, mkTh(0, apps(kernel.Const(opsem.StmtSeq), kernel.Const(opsem.StmtSkip), forLoop), locX0)), g0)
	if _, err := env.Prove("seq_step_decl_x0",
		apps(kernel.Const(opsem.SysStep), progSeq, initSeq, sA1),
		apps(kernel.Const(opsem.SysStepThread),
			progSeq, emptyThs, emptyThs, mkNat(0), entryBody, apps(kernel.Const(opsem.StmtSeq), kernel.Const(opsem.StmtSkip), forLoop), loc0, locX0, g0, g0,
			apps(kernel.Const(opsem.StepSeqLeft),
				progSeq, mkNat(0), declX, kernel.Const(opsem.StmtSkip), forLoop, loc0, locX0, g0, g0,
				apps(kernel.Const(opsem.CanSeqLeftEqMk), declX, mkBool(true), mkEqRefl(boolTy, mkBool(true))),
				apps(kernel.Const(opsem.StepDeclInit),
					progSeq, mkNat(0), mkNat(5), u8IRTy, e0, val0,
					emptyHeap, lhX0, emptyDefers, noPanic, emptyVC, vc0T1, emptyFrames,
					emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, mkNat(0), emptyObs,
					apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
					apps(kernel.Const(opsem.NoExprGlobalRaceLit), emptyAccs, vc0T1, mkNat(0), apps(kernel.Const(opsem.LitInt), bv0, mkBool(false))),
					apps(kernel.Const(opsem.EvalEqLitInt), emptyHeap, emptyHeap, bv0, mkBool(false)),
					apps(kernel.Const(opsem.HeapWriteEqMk), emptyHeap, mkNat(5), val0),
				),
			),
		),
	); err != nil {
		t.Fatalf("seq step decl x=0 failed: %v", err)
	}

	sA2 := mkSys(mkList(thTy, mkTh(0, forLoop, locX0)), g0)
	if _, err := env.Prove("seq_step_skip_decl",
		apps(kernel.Const(opsem.SysStep), progSeq, sA1, sA2),
		apps(kernel.Const(opsem.SysStepThread),
			progSeq, emptyThs, emptyThs, mkNat(0), apps(kernel.Const(opsem.StmtSeq), kernel.Const(opsem.StmtSkip), forLoop), forLoop, locX0, locX0, g0, g0,
			apps(kernel.Const(opsem.StepSeqSkip), progSeq, mkNat(0), forLoop, locX0, g0),
		),
	); err != nil {
		t.Fatalf("seq step skip decl failed: %v", err)
	}

	// Step B: for (x < 1) { call } -> forRun (x < 1) { call } call
	sB := mkSys(mkList(thTy, mkTh(0, forRun(callCallee), locX0)), g0)
	evalLtTrue := apps(kernel.Const(opsem.EvalEqBinary),
		lhX0, emptyHeap, kernel.Const(opsem.BinOpLt), apps(kernel.Const(opsem.ExprIdent), mkNat(5), u8IRTy), e1,
		val0, val1, mkOptSome(valTy, kernel.App(kernel.Const(opsem.ValBool), mkBool(true))),
		apps(kernel.Const(opsem.EvalEqIdent), lhX0, emptyHeap, mkNat(5), u8IRTy),
		apps(kernel.Const(opsem.EvalEqLitInt), lhX0, emptyHeap, bv1, mkBool(false)),
		apps(kernel.Const(opsem.EvalBinOpEqLt), kernel.Const(opsem.BitWidthW8), mkBool(false), mkBool(false),
			apps(kernel.Const(opsem.BitVecBits), bv0), apps(kernel.Const(opsem.BitVecBits), bv1), mkBool(true),
			mkEqRefl(boolTy, mkBool(true))),
	)
	if _, err := env.Prove("seq_step_for_true",
		apps(kernel.Const(opsem.SysStep), progSeq, sA2, sB),
		apps(kernel.Const(opsem.SysStepThread),
			progSeq, emptyThs, emptyThs, mkNat(0), forLoop, forRun(callCallee), locX0, locX0, g0, g0,
			apps(kernel.Const(opsem.StepForTrue), progSeq, mkNat(0), condLt, callCallee, locX0, g0, evalLtTrue),
		),
	); err != nil {
		t.Fatalf("seq step for true failed: %v", err)
	}

	// Step C: call callee(1) -> callRun (return p) with saved frame
	sC := mkSys(mkList(thTy, mkTh(0, forRun(callRunBody), locCallee)), g0)
	if _, err := env.Prove("seq_step_call",
		apps(kernel.Const(opsem.SysStep), progSeq, sB, sC),
		apps(kernel.Const(opsem.SysStepThread),
			progSeq, emptyThs, emptyThs, mkNat(0), forRun(callCallee), forRun(callRunBody), locX0, locCallee, g0, g0,
			apps(kernel.Const(opsem.StepForRunStep),
				progSeq, mkNat(0), someExpr(condLt), callCallee, callCallee, callRunBody, locX0, locCallee, g0, g0,
				apps(kernel.Const(opsem.CanSeqLeftEqMk), callCallee, mkBool(true), mkEqRefl(boolTy, mkBool(true))),
				apps(kernel.Const(opsem.StepCall),
					progSeq, mkNat(0), dstXList, mkNat(2), mkList(exprTy, e1), mkList(valTy, val1), fnCallee,
					lhX0, lhP1, emptyDefers, noPanic, vc0T1, vc0T2, emptyFrames,
					emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, mkNat(0), emptyObs,
					apps(kernel.Const(opsem.VCTickEqMk), vc0T1, mkNat(0)),
					apps(kernel.Const(opsem.NoExprListGlobalRaceCons),
						emptyAccs, emptyAccs, emptyAccs, vc0T2, mkNat(0), e1, kernel.App(kernel.Const(opsem.ListNil), exprTy),
						apps(kernel.Const(opsem.NoExprGlobalRaceLit), emptyAccs, vc0T2, mkNat(0), apps(kernel.Const(opsem.LitInt), bv1, mkBool(false))),
						apps(kernel.Const(opsem.NoExprListGlobalRaceNil), emptyAccs, vc0T2, mkNat(0)),
					),
					apps(kernel.Const(opsem.FuncLookupEqMk), progSeq, mkNat(2)),
					apps(kernel.Const(opsem.EvalListEqCons),
						lhX0, emptyHeap, e1, kernel.App(kernel.Const(opsem.ListNil), exprTy), val1, kernel.App(kernel.Const(opsem.ListNil), valTy),
						apps(kernel.Const(opsem.EvalEqLitInt), lhX0, emptyHeap, bv1, mkBool(false)),
						apps(kernel.Const(opsem.EvalListEqNil), lhX0, emptyHeap),
					),
					apps(kernel.Const(opsem.BindParamsEqCons),
						emptyHeap, emptyHeap, lhP1, mkNat(10), mkList(natTy), val1, mkList(valTy),
						apps(kernel.Const(opsem.BindParamsEqNilL), emptyHeap, mkList(valTy)),
						apps(kernel.Const(opsem.HeapWriteEqMk), emptyHeap, mkNat(10), val1),
					),
				),
			),
		),
	); err != nil {
		t.Fatalf("seq step call failed: %v", err)
	}

	// Step D: inside callee, return p -> returnRun p
	sD := mkSys(mkList(thTy, mkTh(0, forRun(callRunRet), locCallee)), g0)
	if _, err := env.Prove("seq_step_callee_ret_start",
		apps(kernel.Const(opsem.SysStep), progSeq, sC, sD),
		apps(kernel.Const(opsem.SysStepThread),
			progSeq, emptyThs, emptyThs, mkNat(0), forRun(callRunBody), forRun(callRunRet), locCallee, locCallee, g0, g0,
			apps(kernel.Const(opsem.StepForRunStep),
				progSeq, mkNat(0), someExpr(condLt), callCallee, callRunBody, callRunRet, locCallee, locCallee, g0, g0,
				apps(kernel.Const(opsem.CanSeqLeftEqMk), callRunBody, mkBool(true), mkEqRefl(boolTy, mkBool(true))),
				apps(kernel.Const(opsem.StepCallRunStep),
					progSeq, mkNat(0), dstXList, retParam, kernel.App(kernel.Const(opsem.StmtReturnRun), retParamList), locCallee, locCallee, g0, g0,
					apps(kernel.Const(opsem.StepReturnStart), progSeq, mkNat(0), retParamExpr, mkList(exprTy), locCallee, g0),
				),
			),
		),
	); err != nil {
		t.Fatalf("seq step callee return start failed: %v", err)
	}

	// Step E: callRun (returnRun [p]) pops frame, writes x := 1 -> forRun skip
	sE := mkSys(mkList(thTy, mkTh(0, forRun(kernel.Const(opsem.StmtSkip)), locX1)), g0)
	if _, err := env.Prove("seq_step_call_return",
		apps(kernel.Const(opsem.SysStep), progSeq, sD, sE),
		apps(kernel.Const(opsem.SysStepThread),
			progSeq, emptyThs, emptyThs, mkNat(0), forRun(callRunRet), forRun(kernel.Const(opsem.StmtSkip)), locCallee, locX1, g0, g0,
			apps(kernel.Const(opsem.StepForRunStep),
				progSeq, mkNat(0), someExpr(condLt), callCallee, callRunRet, kernel.Const(opsem.StmtSkip), locCallee, locX1, g0, g0,
				apps(kernel.Const(opsem.CanSeqLeftEqMk), callRunRet, mkBool(true), mkEqRefl(boolTy, mkBool(true))),
				apps(kernel.Const(opsem.StepCallRunReturn),
					progSeq, mkNat(0), dstXList, retParamList, mkList(valTy, val1),
					lhP1, lhX0, lhX1, emptyDefers, noPanic, vc0T2, vc0T3, emptyFrames,
					emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, mkNat(0), emptyObs,
					apps(kernel.Const(opsem.VCTickEqMk), vc0T2, mkNat(0)),
					apps(kernel.Const(opsem.NoExprListGlobalRaceCons),
						emptyAccs, emptyAccs, emptyAccs, vc0T3, mkNat(0), retParamExpr, mkList(exprTy),
						apps(kernel.Const(opsem.NoExprGlobalRaceIdent), emptyAccs, vc0T3, mkNat(0), mkNat(10), u8IRTy),
						apps(kernel.Const(opsem.NoExprListGlobalRaceNil), emptyAccs, vc0T3, mkNat(0)),
					),
					apps(kernel.Const(opsem.EvalListEqCons),
						lhP1, emptyHeap, retParamExpr, mkList(exprTy), val1, mkList(valTy),
						apps(kernel.Const(opsem.EvalEqIdent), lhP1, emptyHeap, mkNat(10), u8IRTy),
						apps(kernel.Const(opsem.EvalListEqNil), lhP1, emptyHeap),
					),
					apps(kernel.Const(opsem.BindParamsEqCons),
						lhX0, lhX0, lhX1, mkNat(5), mkList(natTy), val1, mkList(valTy),
						apps(kernel.Const(opsem.BindParamsEqNilL), lhX0, mkList(valTy)),
						apps(kernel.Const(opsem.HeapWriteEqMk), lhX0, mkNat(5), val1),
					),
				),
			),
		),
	); err != nil {
		t.Fatalf("seq step call return failed: %v", err)
	}

	// Step F: forRun skip -> for ... -> skip -> done -> terminated!
	sF1 := mkSys(mkList(thTy, mkTh(0, forLoop, locX1)), g0)
	if _, err := env.Prove("seq_step_skip_call",
		apps(kernel.Const(opsem.SysStep), progSeq, sE, sF1),
		apps(kernel.Const(opsem.SysStepThread),
			progSeq, emptyThs, emptyThs, mkNat(0), forRun(kernel.Const(opsem.StmtSkip)), forLoop, locX1, locX1, g0, g0,
			apps(kernel.Const(opsem.StepForRunSkip), progSeq, mkNat(0), someExpr(condLt), callCallee, locX1, g0),
		),
	); err != nil {
		t.Fatalf("seq step skip call failed: %v", err)
	}

	evalLtFalse := apps(kernel.Const(opsem.EvalEqBinary),
		lhX1, emptyHeap, kernel.Const(opsem.BinOpLt), apps(kernel.Const(opsem.ExprIdent), mkNat(5), u8IRTy), e1,
		val1, val1, mkOptSome(valTy, kernel.App(kernel.Const(opsem.ValBool), mkBool(false))),
		apps(kernel.Const(opsem.EvalEqIdent), lhX1, emptyHeap, mkNat(5), u8IRTy),
		apps(kernel.Const(opsem.EvalEqLitInt), lhX1, emptyHeap, bv1, mkBool(false)),
		apps(kernel.Const(opsem.EvalBinOpEqLt), kernel.Const(opsem.BitWidthW8), mkBool(false), mkBool(false),
			apps(kernel.Const(opsem.BitVecBits), bv1), apps(kernel.Const(opsem.BitVecBits), bv1), mkBool(false),
			mkEqRefl(boolTy, mkBool(false))),
	)
	sF2 := mkSys(mkList(thTy, mkTh(0, kernel.Const(opsem.StmtSkip), locX1)), g0)
	if _, err := env.Prove("seq_step_for_false",
		apps(kernel.Const(opsem.SysStep), progSeq, sF1, sF2),
		apps(kernel.Const(opsem.SysStepThread),
			progSeq, emptyThs, emptyThs, mkNat(0), forLoop, kernel.Const(opsem.StmtSkip), locX1, locX1, g0, g0,
			apps(kernel.Const(opsem.StepForFalse), progSeq, mkNat(0), condLt, callCallee, locX1, g0, evalLtFalse),
		),
	); err != nil {
		t.Fatalf("seq step for false failed: %v", err)
	}

	sF3 := mkSys(emptyThs, g0)
	if _, err := env.Prove("seq_step_done_skip",
		apps(kernel.Const(opsem.SysStep), progSeq, sF2, sF3),
		apps(kernel.Const(opsem.SysStepDoneSkip), progSeq, emptyThs, emptyThs, mkNat(0), lhX1, vc0T3, g0),
	); err != nil {
		t.Fatalf("seq step done skip failed: %v", err)
	}

	sDone := kernel.App(kernel.Const(opsem.SysConfigTerminated), g0)
	if _, err := env.Prove("seq_step_terminate",
		apps(kernel.Const(opsem.SysStep), progSeq, sF3, sDone),
		apps(kernel.Const(opsem.SysStepTerminate), progSeq, g0),
	); err != nil {
		t.Fatalf("seq step terminate failed: %v", err)
	}

	assertOnlyFoundationAxioms(t, env, env.Axioms())
	_ = noneNat
	_ = noneExpr
	_ = stmtTy
}

func TestOpSemSoundnessRound1Fixes(t *testing.T) {
	env := kernel.NewEnv()
	if err := opsem.Register(env); err != nil {
		t.Fatalf("opsem.Register failed: %v", err)
	}

	natTy := kernel.Const(opsem.NatType)
	boolTy := kernel.Const(opsem.BoolType)
	valTy := kernel.Const(opsem.ValType)
	exprTy := kernel.Const(opsem.ExprType)
	deferTy := kernel.Const(opsem.DeferFrameType)
	frameTy := kernel.Const(opsem.CallFrameType)
	accTy := kernel.Const(opsem.AccessType)
	muEntryTy := apps(kernel.Const(opsem.ProdType), natTy, kernel.Const(opsem.MutexStateType))
	chEntryTy := apps(kernel.Const(opsem.ProdType), natTy, kernel.Const(opsem.ChanStateType))
	vcMapEntryTy := apps(kernel.Const(opsem.ProdType), natTy, kernel.Const(opsem.VClockType))
	heapEntryTy := apps(kernel.Const(opsem.ProdType), natTy, valTy)
	funcTy := kernel.Const(opsem.FuncType)
	globalTy := kernel.Const(opsem.GlobalType)
	u8IRTy := apps(kernel.Const(opsem.TypeInt), kernel.Const(opsem.BitWidthW8), mkBool(false))

	emptyHeap := kernel.App(kernel.Const(opsem.ListNil), heapEntryTy)
	emptyDefers := kernel.App(kernel.Const(opsem.ListNil), deferTy)
	emptyFrames := kernel.App(kernel.Const(opsem.ListNil), frameTy)
	emptyMutexes := kernel.App(kernel.Const(opsem.ListNil), muEntryTy)
	emptyChans := kernel.App(kernel.Const(opsem.ListNil), chEntryTy)
	emptyAtomicVC := kernel.App(kernel.Const(opsem.ListNil), vcMapEntryTy)
	emptyAccs := kernel.App(kernel.Const(opsem.ListNil), accTy)
	emptyObs := kernel.App(kernel.Const(opsem.ListNil), valTy)
	emptyVC := mkVC()
	noPanic := kernel.Const(opsem.PanicNone)

	mkLoc := func(lh, ds, pan, vc, fs kernel.Term) kernel.Term {
		return apps(kernel.Const(opsem.LocalStateMk), lh, ds, pan, vc, fs)
	}
	mkG := func(gh, ms, cs, av, ps, na, obs kernel.Term) kernel.Term {
		return apps(kernel.Const(opsem.GlobalStateMk), gh, ms, cs, av, ps, na, obs)
	}
	mkConflictProof := func(vc kernel.Term, t1, a1 int, k1 string, tm1 int, t2, a2 int, k2 string, tm2 int, sameA, sameT bool, seen int, lt bool) kernel.Term {
		return apps(kernel.Const(opsem.ConflictEqMk),
			vc, mkNat(t1), mkNat(a1), kernel.Const(k1), mkNat(tm1), mkNat(t2), mkNat(a2), kernel.Const(k2), mkNat(tm2),
			mkBool(sameA), mkBool(sameT), mkNat(seen), mkBool(lt),
			apps(kernel.Const(opsem.NatBeqEqMk), mkNat(a1), mkNat(a2)),
			apps(kernel.Const(opsem.NatBeqEqMk), mkNat(t1), mkNat(t2)),
			apps(kernel.Const(opsem.VCGetEqMk), vc, mkNat(t1)),
			apps(kernel.Const(opsem.NatLtbEqMk), mkNat(seen), mkNat(tm1)),
		)
	}

	bv1 := mkBV8(1)
	val1 := apps(kernel.Const(opsem.ValInt), bv1, mkBool(false))
	e1 := kernel.App(kernel.Const(opsem.ExprLit), apps(kernel.Const(opsem.LitInt), bv1, mkBool(false)))
	gExpr := apps(kernel.Const(opsem.ExprGlobal), mkNat(0), u8IRTy)

	// Pending plain write by thread 0 at addr 0, time 1 -> races with thread 1 reading addr 0 at time 0 (seen 0 < 1).
	acc0Wr := apps(kernel.Const(opsem.AccessMk), mkNat(0), mkNat(0), kernel.Const(opsem.AccWrite), mkNat(1))
	acc1Rd0 := apps(kernel.Const(opsem.AccessMk), mkNat(1), mkNat(0), kernel.Const(opsem.AccRead), mkNat(0))
	pendingWr := mkList(accTy, acc0Wr)
	gPending := mkG(emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, pendingWr, mkNat(1), emptyObs)
	locT1 := mkLoc(emptyHeap, emptyDefers, noPanic, emptyVC, emptyFrames)
	mkRaceGlob0 := func() kernel.Term {
		return apps(kernel.Const(opsem.HasExprGlobalRaceGlob),
			pendingWr, emptyVC, mkNat(1), mkNat(0), u8IRTy, mkNat(0),
			apps(kernel.Const(opsem.VCGetEqMk), emptyVC, mkNat(1)),
			apps(kernel.Const(opsem.HasRaceEqCons),
				acc0Wr, kernel.App(kernel.Const(opsem.ListNil), accTy), emptyVC, acc1Rd0, mkBool(true), mkBool(false),
				mkConflictProof(emptyVC, 0, 0, opsem.AccWrite, 1, 1, 0, opsem.AccRead, 0, true, false, 0, true),
				apps(kernel.Const(opsem.HasRaceEqNil), emptyVC, acc1Rd0)))
	}

	pEmpty := apps(kernel.Const(opsem.ProgramMk), mkNat(8), mkList(globalTy), mkList(funcTy))

	// 1. Critical fix: racing global in base / idxE of field/index ops steps to ConfigUB.
	if _, err := env.Prove("read_field_base_race_ub",
		apps(kernel.Const(opsem.Step), pEmpty, mkNat(1),
			apps(kernel.Const(opsem.ConfigRunning),
				apps(kernel.Const(opsem.StmtAssign), apps(kernel.Const(opsem.ExprIdent), mkNat(9), u8IRTy), apps(kernel.Const(opsem.ExprSelector), gExpr, mkNat(0))),
				locT1, gPending),
			kernel.Const(opsem.ConfigUB)),
		apps(kernel.Const(opsem.StepReadFieldBaseRace),
			pEmpty, mkNat(1), mkNat(9), u8IRTy, gExpr, mkNat(0), locT1, gPending,
			mkRaceGlob0())); err != nil {
		t.Fatalf("StepReadFieldBaseRace proof failed: %v", err)
	}
	if _, err := env.Prove("write_field_base_race_ub",
		apps(kernel.Const(opsem.Step), pEmpty, mkNat(1),
			apps(kernel.Const(opsem.ConfigRunning),
				apps(kernel.Const(opsem.StmtAssign), apps(kernel.Const(opsem.ExprSelector), gExpr, mkNat(0)), e1),
				locT1, gPending),
			kernel.Const(opsem.ConfigUB)),
		apps(kernel.Const(opsem.StepWriteFieldBaseRace),
			pEmpty, mkNat(1), gExpr, mkNat(0), e1, locT1, gPending,
			mkRaceGlob0())); err != nil {
		t.Fatalf("StepWriteFieldBaseRace proof failed: %v", err)
	}
	if _, err := env.Prove("read_index_idx_race_ub",
		apps(kernel.Const(opsem.Step), pEmpty, mkNat(1),
			apps(kernel.Const(opsem.ConfigRunning),
				apps(kernel.Const(opsem.StmtAssign), apps(kernel.Const(opsem.ExprIdent), mkNat(9), u8IRTy), apps(kernel.Const(opsem.ExprIndex), e1, gExpr)),
				locT1, gPending),
			kernel.Const(opsem.ConfigUB)),
		apps(kernel.Const(opsem.StepReadIndexIdxRace),
			pEmpty, mkNat(1), mkNat(9), u8IRTy, e1, gExpr, locT1, gPending,
			mkRaceGlob0())); err != nil {
		t.Fatalf("StepReadIndexIdxRace proof failed: %v", err)
	}
	if _, err := env.Prove("write_index_idx_race_ub",
		apps(kernel.Const(opsem.Step), pEmpty, mkNat(1),
			apps(kernel.Const(opsem.ConfigRunning),
				apps(kernel.Const(opsem.StmtAssign), apps(kernel.Const(opsem.ExprIndex), e1, gExpr), e1),
				locT1, gPending),
			kernel.Const(opsem.ConfigUB)),
		apps(kernel.Const(opsem.StepWriteIndexIdxRace),
			pEmpty, mkNat(1), e1, gExpr, e1, locT1, gPending,
			mkRaceGlob0())); err != nil {
		t.Fatalf("StepWriteIndexIdxRace proof failed: %v", err)
	}

	// 2. Important fix: returning a racing global from StmtCallRun steps to ConfigUB.
	dst5 := mkList(natTy, mkNat(5))
	noDsts := mkList(natTy)
	savedFrame := apps(kernel.Const(opsem.CallFrameMk), dst5, emptyHeap, emptyDefers, noPanic)
	locCalleeRace := mkLoc(emptyHeap, emptyDefers, noPanic, emptyVC, mkList(frameTy, savedFrame))
	if _, err := env.Prove("call_run_return_race_ub",
		apps(kernel.Const(opsem.Step), pEmpty, mkNat(1),
			apps(kernel.Const(opsem.ConfigRunning),
				apps(kernel.Const(opsem.StmtCallRun), dst5, kernel.App(kernel.Const(opsem.StmtReturnRun), mkList(exprTy, gExpr))),
				locCalleeRace, gPending),
			kernel.Const(opsem.ConfigUB)),
		apps(kernel.Const(opsem.StepCallRunReturnRace),
			pEmpty, mkNat(1), dst5, mkList(exprTy, gExpr),
			emptyHeap, emptyHeap, emptyDefers, noPanic, emptyVC, emptyFrames, gPending,
			apps(kernel.Const(opsem.HasExprListGlobalRaceHead), pendingWr, emptyVC, mkNat(1), gExpr, mkList(exprTy), mkRaceGlob0()))); err != nil {
		t.Fatalf("StepCallRunReturnRace proof failed: %v", err)
	}

	// 3. Important fix: active PanicState survives a nested StmtCall inside a defer.
	failVal := kernel.Const(opsem.AssertFailedVal)
	panActive := kernel.App(kernel.Const(opsem.PanicSome), failVal)
	g0 := mkG(emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, mkNat(0), emptyObs)
	retOne := kernel.App(kernel.Const(opsem.StmtReturn), mkList(exprTy, e1))
	fnRetOne := apps(kernel.Const(opsem.FuncMk), mkNat(2), mkList(natTy), mkList(natTy), mkBool(false), retOne)
	obsParam := kernel.App(kernel.Const(opsem.StmtObserve), mkList(exprTy, apps(kernel.Const(opsem.ExprIdent), mkNat(10), u8IRTy)))
	fnDefer := apps(kernel.Const(opsem.FuncMk), mkNat(3), mkList(natTy, mkNat(10)), mkList(natTy), mkBool(false), obsParam)
	pCalls := apps(kernel.Const(opsem.ProgramMk), mkNat(8), mkList(globalTy), mkList(funcTy, fnRetOne, fnDefer))

	vc0T1 := mkVC([2]int{0, 1})
	vc0T2 := mkVC([2]int{0, 2})
	locInDeferPan := mkLoc(emptyHeap, emptyDefers, panActive, emptyVC, emptyFrames)
	frameWithPan := apps(kernel.Const(opsem.CallFrameMk), dst5, emptyHeap, emptyDefers, panActive)
	locCalleeInDefer := mkLoc(emptyHeap, emptyDefers, noPanic, vc0T1, mkList(frameTy, frameWithPan))
	lhX1 := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(5), val1))
	locRestoredPan := mkLoc(lhX1, emptyDefers, panActive, vc0T2, emptyFrames)

	if _, err := env.Prove("nested_call_saves_panic_state",
		apps(kernel.Const(opsem.Step), pCalls, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtCall), dst5, mkNat(2), mkList(exprTy)), locInDeferPan, g0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtCallRun), dst5, retOne), locCalleeInDefer, g0)),
		apps(kernel.Const(opsem.StepCall),
			pCalls, mkNat(0), dst5, mkNat(2), mkList(exprTy), mkList(valTy), fnRetOne,
			emptyHeap, emptyHeap, emptyDefers, panActive, emptyVC, vc0T1, emptyFrames,
			emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, mkNat(0), emptyObs,
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.NoExprListGlobalRaceNil), emptyAccs, vc0T1, mkNat(0)),
			apps(kernel.Const(opsem.FuncLookupEqMk), pCalls, mkNat(2)),
			apps(kernel.Const(opsem.EvalListEqNil), emptyHeap, emptyHeap),
			apps(kernel.Const(opsem.BindParamsEqNilL), emptyHeap, mkList(valTy)),
		)); err != nil {
		t.Fatalf("StepCall saving PanicState failed: %v", err)
	}
	if _, err := env.Prove("nested_call_return_restores_panic_state",
		apps(kernel.Const(opsem.Step), pCalls, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtCallRun), dst5, kernel.App(kernel.Const(opsem.StmtReturnRun), mkList(exprTy, e1))), locCalleeInDefer, g0),
			apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip), locRestoredPan, g0)),
		apps(kernel.Const(opsem.StepCallRunReturn),
			pCalls, mkNat(0), dst5, mkList(exprTy, e1), mkList(valTy, val1),
			emptyHeap, emptyHeap, lhX1, emptyDefers, panActive, vc0T1, vc0T2, emptyFrames,
			emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, mkNat(0), emptyObs,
			apps(kernel.Const(opsem.VCTickEqMk), vc0T1, mkNat(0)),
			apps(kernel.Const(opsem.NoExprListGlobalRaceCons),
				emptyAccs, emptyAccs, emptyAccs, vc0T2, mkNat(0), e1, mkList(exprTy),
				apps(kernel.Const(opsem.NoExprGlobalRaceLit), emptyAccs, vc0T2, mkNat(0), apps(kernel.Const(opsem.LitInt), bv1, mkBool(false))),
				apps(kernel.Const(opsem.NoExprListGlobalRaceNil), emptyAccs, vc0T2, mkNat(0)),
			),
			apps(kernel.Const(opsem.EvalListEqCons),
				emptyHeap, emptyHeap, e1, mkList(exprTy), val1, mkList(valTy),
				apps(kernel.Const(opsem.EvalEqLitInt), emptyHeap, emptyHeap, bv1, mkBool(false)),
				apps(kernel.Const(opsem.EvalListEqNil), emptyHeap, emptyHeap),
			),
			apps(kernel.Const(opsem.BindParamsEqCons),
				emptyHeap, emptyHeap, lhX1, mkNat(5), mkList(natTy), val1, mkList(valTy),
				apps(kernel.Const(opsem.BindParamsEqNilL), emptyHeap, mkList(valTy)),
				apps(kernel.Const(opsem.HeapWriteEqMk), emptyHeap, mkNat(5), val1),
			),
		)); err != nil {
		t.Fatalf("StepCallRunReturn restoring PanicState failed: %v", err)
	}

	// 4. Important fix: callee with pending defer falling off end runs defer before popping frame.
	deferFrame := apps(kernel.Const(opsem.DeferFrameMk), mkNat(3), mkList(valTy, val1))
	lhP1 := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(10), val1))
	frameSkipPan := apps(kernel.Const(opsem.CallFrameMk), noDsts, emptyHeap, emptyDefers, panActive)
	locCalleeDefer := mkLoc(emptyHeap, mkList(deferTy, deferFrame), noPanic, vc0T1, mkList(frameTy, frameSkipPan))
	locCalleeDeferRun := mkLoc(lhP1, emptyDefers, noPanic, vc0T1, mkList(frameTy, frameSkipPan))
	if _, err := env.Prove("call_run_skip_runs_defer",
		apps(kernel.Const(opsem.Step), pCalls, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtCallRun), noDsts, kernel.Const(opsem.StmtSkip)), locCalleeDefer, g0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtCallRun), noDsts, obsParam), locCalleeDeferRun, g0)),
		apps(kernel.Const(opsem.StepCallRunSkipDefer),
			pCalls, mkNat(0), noDsts, mkNat(3), mkList(valTy, val1), fnDefer, emptyDefers,
			emptyHeap, lhP1, vc0T1, mkList(frameTy, frameSkipPan), g0,
			apps(kernel.Const(opsem.FuncLookupEqMk), pCalls, mkNat(3)),
			apps(kernel.Const(opsem.BindParamsEqCons),
				emptyHeap, emptyHeap, lhP1, mkNat(10), mkList(natTy), val1, mkList(valTy),
				apps(kernel.Const(opsem.BindParamsEqNilL), emptyHeap, mkList(valTy)),
				apps(kernel.Const(opsem.HeapWriteEqMk), emptyHeap, mkNat(10), val1),
			),
		)); err != nil {
		t.Fatalf("StepCallRunSkipDefer proof failed: %v", err)
	}
	// After the defer finishes (StmtSkip with empty defers), StepCallRunSkip pops the frame and restores panActive.
	locCalleeAfterDefer := mkLoc(lhP1, emptyDefers, noPanic, vc0T1, mkList(frameTy, frameSkipPan))
	locCallerRestored := mkLoc(emptyHeap, emptyDefers, panActive, vc0T1, emptyFrames)
	if _, err := env.Prove("call_run_skip_restores_panic",
		apps(kernel.Const(opsem.Step), pCalls, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtCallRun), noDsts, kernel.Const(opsem.StmtSkip)), locCalleeAfterDefer, g0),
			apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip), locCallerRestored, g0)),
		apps(kernel.Const(opsem.StepCallRunSkip),
			pCalls, mkNat(0), noDsts, lhP1, emptyHeap, emptyDefers, panActive, emptyFrames, vc0T1, g0,
		)); err != nil {
		t.Fatalf("StepCallRunSkip restoring PanicState failed: %v", err)
	}

	assertOnlyFoundationAxioms(t, env, env.Axioms())
	_ = boolTy
}

func TestTask13BNewStepRules(t *testing.T) {
	env := kernel.NewEnv()
	if err := opsem.Register(env); err != nil {
		t.Fatalf("opsem.Register failed: %v", err)
	}

	natTy := kernel.Const(opsem.NatType)
	boolTy := kernel.Const(opsem.BoolType)
	valTy := kernel.Const(opsem.ValType)
	exprTy := kernel.Const(opsem.ExprType)
	tyTy := kernel.Const(opsem.TypeType)
	muStateTy := kernel.Const(opsem.MutexStateType)
	chanStateTy := kernel.Const(opsem.ChanStateType)
	deferTy := kernel.Const(opsem.DeferFrameType)
	frameTy := kernel.Const(opsem.CallFrameType)
	accTy := kernel.Const(opsem.AccessType)
	vcTy := kernel.Const(opsem.VClockType)
	bvTy := kernel.Const(opsem.BitVecType)
	optValTy := kernel.App(kernel.Const(opsem.OptionType), valTy)
	heapEntryTy := apps(kernel.Const(opsem.ProdType), natTy, valTy)
	vcMapPairTy := apps(kernel.Const(opsem.ProdType), natTy, vcTy)
	chEntryTy := apps(kernel.Const(opsem.ProdType), valTy, vcTy)
	u8IRTy := apps(kernel.Const(opsem.TypeInt), kernel.Const(opsem.BitWidthW8), mkBool(false))
	i64IRTy := apps(kernel.Const(opsem.TypeInt), kernel.Const(opsem.BitWidthW64), mkBool(true))
	chanBoolTy := apps(kernel.Const(opsem.TypeChan), kernel.Const(opsem.ChanBoth), kernel.Const(opsem.TypeBool))

	mkBV8 := func(n int) kernel.Term {
		bits := make([]kernel.Term, 8)
		for i := 0; i < 8; i++ {
			bits[i] = mkBool((n>>i)&1 == 1)
		}
		return apps(kernel.Const(opsem.BitVecMk), kernel.Const(opsem.BitWidthW8), mkList(boolTy, bits...))
	}
	mkBV64 := func(n int) kernel.Term {
		bits := make([]kernel.Term, 64)
		for i := 0; i < 64; i++ {
			bits[i] = mkBool((n>>i)&1 == 1)
		}
		return apps(kernel.Const(opsem.BitVecMk), kernel.Const(opsem.BitWidthW64), mkList(boolTy, bits...))
	}
	mkValInt8 := func(n int) kernel.Term {
		return apps(kernel.Const(opsem.ValInt), mkBV8(n), mkBool(false))
	}
	mkValInt64 := func(n int) kernel.Term {
		return apps(kernel.Const(opsem.ValInt), mkBV64(n), mkBool(true))
	}
	mkExprInt8 := func(n int) kernel.Term {
		return kernel.App(kernel.Const(opsem.ExprLit), apps(kernel.Const(opsem.LitInt), mkBV8(n), mkBool(false)))
	}
	mkExprInt64 := func(n int) kernel.Term {
		return kernel.App(kernel.Const(opsem.ExprLit), apps(kernel.Const(opsem.LitInt), mkBV64(n), mkBool(true)))
	}
	mkLoc := func(lh, ds, pan, vc, fs kernel.Term) kernel.Term {
		return apps(kernel.Const(opsem.LocalStateMk), lh, ds, pan, vc, fs)
	}
	mkG := func(gh, ms, cs, av, ps, na, obs kernel.Term) kernel.Term {
		return apps(kernel.Const(opsem.GlobalStateMk), gh, ms, cs, av, ps, na, obs)
	}
	mkAcc := func(tid, addr, kind, tm kernel.Term) kernel.Term {
		return apps(kernel.Const(opsem.AccessMk), tid, addr, kind, tm)
	}

	emptyHeap := mkList(heapEntryTy)
	emptyMutexes := mkList(apps(kernel.Const(opsem.ProdType), natTy, muStateTy))
	emptyChans := mkList(apps(kernel.Const(opsem.ProdType), natTy, chanStateTy))
	emptyAtomicVC := mkList(vcMapPairTy)
	emptyAccs := mkList(accTy)
	emptyObs := mkList(valTy)
	emptyDefers := mkList(deferTy)
	emptyFrames := mkList(frameTy)
	emptyVC := mkVC()
	noPanic := kernel.Const(opsem.PanicNone)
	p0 := emptyProg()
	g0 := mkG(emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, mkNat(0), emptyObs)
	l0 := mkLoc(emptyHeap, emptyDefers, noPanic, emptyVC, emptyFrames)
	vc0T1 := mkVC([2]int{0, 1})

	// 1. BinOpMod: 5 % 4 = 1 and 5 % 0 = none (8-bit and 64-bit).
	if _, err := env.Prove("mod_5_4_eq_1_u8",
		mkEq(optValTy, apps(kernel.Const(opsem.EvalBinOp), kernel.Const(opsem.BinOpMod), mkValInt8(5), mkValInt8(4)), mkOptSome(valTy, mkValInt8(1))),
		mkEqRefl(optValTy, mkOptSome(valTy, mkValInt8(1)))); err != nil {
		t.Fatalf("5%%4=1 (u8) failed: %v", err)
	}
	if _, err := env.Prove("mod_5_0_none_u8",
		mkEq(optValTy, apps(kernel.Const(opsem.EvalBinOp), kernel.Const(opsem.BinOpMod), mkValInt8(5), mkValInt8(0)), kernel.App(kernel.Const(opsem.OptionNone), valTy)),
		mkEqRefl(optValTy, kernel.App(kernel.Const(opsem.OptionNone), valTy))); err != nil {
		t.Fatalf("5%%0=none (u8) failed: %v", err)
	}
	if _, err := env.Prove("mod_5_4_eq_1_i64",
		mkEq(optValTy, apps(kernel.Const(opsem.EvalBinOp), kernel.Const(opsem.BinOpMod), mkValInt64(5), mkValInt64(4)), mkOptSome(valTy, mkValInt64(1))),
		mkEqRefl(optValTy, mkOptSome(valTy, mkValInt64(1)))); err != nil {
		t.Fatalf("5%%4=1 (i64) failed: %v", err)
	}

	// 2. Multi-return StepCallRunReturn: (dst1, dst2) := return [1, true].
	v1 := mkValInt8(1)
	vTrue := kernel.App(kernel.Const(opsem.ValBool), mkBool(true))
	e1 := mkExprInt8(1)
	eTrue := kernel.App(kernel.Const(opsem.ExprLit), kernel.App(kernel.Const(opsem.LitBool), mkBool(true)))
	dsts := mkList(natTy, mkNat(1), mkNat(2))
	retEs := mkList(exprTy, e1, eTrue)
	retVs := mkList(valTy, v1, vTrue)
	lhD2 := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(2), vTrue))
	lhD12 := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(2), vTrue), mkPair(natTy, valTy, mkNat(1), v1))
	frame2 := apps(kernel.Const(opsem.CallFrameMk), dsts, emptyHeap, emptyDefers, noPanic)
	locCallee2 := mkLoc(emptyHeap, emptyDefers, noPanic, emptyVC, mkList(frameTy, frame2))
	locCaller2 := mkLoc(lhD12, emptyDefers, noPanic, vc0T1, emptyFrames)
	if _, err := env.Prove("step_call_run_multi_return",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtCallRun), dsts, kernel.App(kernel.Const(opsem.StmtReturnRun), retEs)), locCallee2, g0),
			apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip), locCaller2, g0)),
		apps(kernel.Const(opsem.StepCallRunReturn),
			p0, mkNat(0), dsts, retEs, retVs,
			emptyHeap, emptyHeap, lhD12, emptyDefers, noPanic, emptyVC, vc0T1, emptyFrames,
			emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, mkNat(0), emptyObs,
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.NoExprListGlobalRaceCons),
				emptyAccs, emptyAccs, emptyAccs, vc0T1, mkNat(0), e1, mkList(exprTy, eTrue),
				apps(kernel.Const(opsem.NoExprGlobalRaceLit), emptyAccs, vc0T1, mkNat(0), apps(kernel.Const(opsem.LitInt), mkBV8(1), mkBool(false))),
				apps(kernel.Const(opsem.NoExprListGlobalRaceCons),
					emptyAccs, emptyAccs, emptyAccs, vc0T1, mkNat(0), eTrue, mkList(exprTy),
					apps(kernel.Const(opsem.NoExprGlobalRaceLit), emptyAccs, vc0T1, mkNat(0), kernel.App(kernel.Const(opsem.LitBool), mkBool(true))),
					apps(kernel.Const(opsem.NoExprListGlobalRaceNil), emptyAccs, vc0T1, mkNat(0)),
				),
			),
			apps(kernel.Const(opsem.EvalListEqCons),
				emptyHeap, emptyHeap, e1, mkList(exprTy, eTrue), v1, mkList(valTy, vTrue),
				apps(kernel.Const(opsem.EvalEqLitInt), emptyHeap, emptyHeap, mkBV8(1), mkBool(false)),
				apps(kernel.Const(opsem.EvalListEqCons),
					emptyHeap, emptyHeap, eTrue, mkList(exprTy), vTrue, mkList(valTy),
					apps(kernel.Const(opsem.EvalEqLitBool), emptyHeap, emptyHeap, mkBool(true)),
					apps(kernel.Const(opsem.EvalListEqNil), emptyHeap, emptyHeap),
				),
			),
			apps(kernel.Const(opsem.BindParamsEqCons),
				emptyHeap, lhD2, lhD12, mkNat(1), mkList(natTy, mkNat(2)), v1, mkList(valTy, vTrue),
				apps(kernel.Const(opsem.BindParamsEqCons),
					emptyHeap, emptyHeap, lhD2, mkNat(2), mkList(natTy), vTrue, mkList(valTy),
					apps(kernel.Const(opsem.BindParamsEqNilL), emptyHeap, mkList(valTy)),
					apps(kernel.Const(opsem.HeapWriteEqMk), emptyHeap, mkNat(2), vTrue),
				),
				apps(kernel.Const(opsem.HeapWriteEqMk), lhD2, mkNat(1), v1),
			),
		)); err != nil {
		t.Fatalf("multi-return StepCallRunReturn failed: %v", err)
	}

	// 3. StepSeqBranch & StepForRunBreak.
	br0 := kernel.App(kernel.Const(opsem.StmtBranch), mkNat(0))
	if _, err := env.Prove("step_seq_branch",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtSeq), br0, kernel.Const(opsem.StmtSkip)), l0, g0),
			apps(kernel.Const(opsem.ConfigRunning), br0, l0, g0)),
		apps(kernel.Const(opsem.StepSeqBranch), p0, mkNat(0), mkNat(0), kernel.Const(opsem.StmtSkip), l0, g0)); err != nil {
		t.Fatalf("StepSeqBranch failed: %v", err)
	}
	noneExpr := kernel.App(kernel.Const(opsem.OptionNone), exprTy)
	if _, err := env.Prove("step_for_run_break",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtForRun), noneExpr, br0, br0), l0, g0),
			apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip), l0, g0)),
		apps(kernel.Const(opsem.StepForRunBreak), p0, mkNat(0), noneExpr, br0, l0, g0)); err != nil {
		t.Fatalf("StepForRunBreak failed: %v", err)
	}

	// 4. StepMakeChan.
	chId0 := kernel.App(kernel.Const(opsem.ValChan), mkNat(0))
	chState0 := apps(kernel.Const(opsem.ChanStateMk), mkNat(2), mkBool(false), mkList(chEntryTy), emptyVC)
	csWith0 := mkList(apps(kernel.Const(opsem.ProdType), natTy, chanStateTy), mkPair(natTy, chanStateTy, mkNat(0), chState0))
	lhCh0 := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(3), chId0))
	if _, err := env.Prove("step_make_chan",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning),
				apps(kernel.Const(opsem.StmtAssign), apps(kernel.Const(opsem.ExprIdent), mkNat(3), chanBoolTy), apps(kernel.Const(opsem.ExprMakeChan), kernel.Const(opsem.TypeBool), mkNat(2))),
				l0, g0),
			apps(kernel.Const(opsem.ConfigRunning),
				kernel.Const(opsem.StmtSkip),
				mkLoc(lhCh0, emptyDefers, noPanic, vc0T1, emptyFrames),
				mkG(emptyHeap, emptyMutexes, csWith0, emptyAtomicVC, emptyAccs, mkNat(1), emptyObs))),
		apps(kernel.Const(opsem.StepMakeChan),
			p0, mkNat(0), mkNat(3), chanBoolTy, kernel.Const(opsem.TypeBool), mkNat(2),
			emptyHeap, lhCh0, emptyDefers, noPanic, emptyVC, vc0T1, emptyFrames,
			emptyHeap, emptyMutexes, emptyChans, csWith0, emptyAtomicVC, emptyAccs, mkNat(0), emptyObs,
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.ChanWriteEqMk), emptyChans, mkNat(0), chState0),
			apps(kernel.Const(opsem.HeapWriteEqMk), emptyHeap, mkNat(3), chId0),
		)); err != nil {
		t.Fatalf("StepMakeChan failed: %v", err)
	}

	// 5. StepChanRecvOk and StepChanRecvOkClosed.
	chExpr := apps(kernel.Const(opsem.ExprIdent), mkNat(3), chanBoolTy)
	chBuf1 := apps(kernel.Const(opsem.ChanStateMk), mkNat(2), mkBool(false), mkList(chEntryTy, mkPair(valTy, vcTy, v1, emptyVC)), emptyVC)
	csBuf1 := mkList(apps(kernel.Const(opsem.ProdType), natTy, chanStateTy), mkPair(natTy, chanStateTy, mkNat(0), chBuf1))
	csEmpty0 := mkList(apps(kernel.Const(opsem.ProdType), natTy, chanStateTy), mkPair(natTy, chanStateTy, mkNat(0), chState0))
	lhVal := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(3), chId0), mkPair(natTy, valTy, mkNat(4), v1))
	lhValOk := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(3), chId0), mkPair(natTy, valTy, mkNat(4), v1), mkPair(natTy, valTy, mkNat(5), vTrue))
	if _, err := env.Prove("step_chan_recv_ok",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning),
				apps(kernel.Const(opsem.StmtRecvOk), mkNat(4), mkNat(5), chExpr),
				mkLoc(lhCh0, emptyDefers, noPanic, emptyVC, emptyFrames),
				mkG(emptyHeap, emptyMutexes, csBuf1, emptyAtomicVC, emptyAccs, mkNat(1), emptyObs)),
			apps(kernel.Const(opsem.ConfigRunning),
				kernel.Const(opsem.StmtSkip),
				mkLoc(lhValOk, emptyDefers, noPanic, vc0T1, emptyFrames),
				mkG(emptyHeap, emptyMutexes, csEmpty0, emptyAtomicVC, emptyAccs, mkNat(1), emptyObs))),
		apps(kernel.Const(opsem.StepChanRecvOk),
			p0, mkNat(0), mkNat(4), mkNat(5), chExpr, mkNat(0),
			mkNat(2), mkBool(false), v1, emptyVC, mkList(chEntryTy), emptyVC,
			lhCh0, lhVal, lhValOk, emptyDefers, noPanic, emptyVC, emptyVC, vc0T1, emptyFrames,
			emptyHeap, emptyMutexes, csBuf1, csEmpty0, emptyAtomicVC, emptyAccs, mkNat(1), emptyObs,
			apps(kernel.Const(opsem.EvalEqIdent), lhCh0, emptyHeap, mkNat(3), chanBoolTy),
			apps(kernel.Const(opsem.ChanLookupEqMk), csBuf1, mkNat(0)),
			apps(kernel.Const(opsem.VCJoinEqMk), emptyVC, emptyVC),
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.HeapWriteEqMk), lhCh0, mkNat(4), v1),
			apps(kernel.Const(opsem.HeapWriteEqMk), lhVal, mkNat(5), vTrue),
			apps(kernel.Const(opsem.ChanWriteEqMk), csBuf1, mkNat(0), chState0),
		)); err != nil {
		t.Fatalf("StepChanRecvOk failed: %v", err)
	}
	vFalse := kernel.App(kernel.Const(opsem.ValBool), mkBool(false))
	chClosed := apps(kernel.Const(opsem.ChanStateMk), mkNat(2), mkBool(true), mkList(chEntryTy), emptyVC)
	csClosed := mkList(apps(kernel.Const(opsem.ProdType), natTy, chanStateTy), mkPair(natTy, chanStateTy, mkNat(0), chClosed))
	lhNil := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(3), chId0), mkPair(natTy, valTy, mkNat(4), kernel.Const(opsem.ValNil)))
	lhNilFalse := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(3), chId0), mkPair(natTy, valTy, mkNat(4), kernel.Const(opsem.ValNil)), mkPair(natTy, valTy, mkNat(5), vFalse))
	if _, err := env.Prove("step_chan_recv_ok_closed",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning),
				apps(kernel.Const(opsem.StmtRecvOk), mkNat(4), mkNat(5), chExpr),
				mkLoc(lhCh0, emptyDefers, noPanic, emptyVC, emptyFrames),
				mkG(emptyHeap, emptyMutexes, csClosed, emptyAtomicVC, emptyAccs, mkNat(1), emptyObs)),
			apps(kernel.Const(opsem.ConfigRunning),
				kernel.Const(opsem.StmtSkip),
				mkLoc(lhNilFalse, emptyDefers, noPanic, vc0T1, emptyFrames),
				mkG(emptyHeap, emptyMutexes, csClosed, emptyAtomicVC, emptyAccs, mkNat(1), emptyObs))),
		apps(kernel.Const(opsem.StepChanRecvOkClosed),
			p0, mkNat(0), mkNat(4), mkNat(5), chExpr, mkNat(0), mkNat(2), emptyVC,
			lhCh0, lhNil, lhNilFalse, emptyDefers, noPanic, emptyVC, emptyVC, vc0T1, emptyFrames,
			emptyHeap, emptyMutexes, csClosed, emptyAtomicVC, emptyAccs, mkNat(1), emptyObs,
			apps(kernel.Const(opsem.EvalEqIdent), lhCh0, emptyHeap, mkNat(3), chanBoolTy),
			apps(kernel.Const(opsem.ChanLookupEqMk), csClosed, mkNat(0)),
			apps(kernel.Const(opsem.VCJoinEqMk), emptyVC, emptyVC),
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.HeapWriteEqMk), lhCh0, mkNat(4), kernel.Const(opsem.ValNil)),
			apps(kernel.Const(opsem.HeapWriteEqMk), lhNil, mkNat(5), vFalse),
		)); err != nil {
		t.Fatalf("StepChanRecvOkClosed failed: %v", err)
	}

	// 6. StepAllocStruct & StepInitMutex.
	ptr0 := kernel.App(kernel.Const(opsem.ValPtr), mkNat(0))
	lhPtr0 := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(6), ptr0))
	if _, err := env.Prove("step_alloc_struct",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtAllocStruct), mkNat(6), mkNat(3)), l0, g0),
			apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip),
				mkLoc(lhPtr0, emptyDefers, noPanic, vc0T1, emptyFrames),
				mkG(emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, mkNat(3), emptyObs))),
		apps(kernel.Const(opsem.StepAllocStruct),
			p0, mkNat(0), mkNat(6), mkNat(3), mkNat(3),
			emptyHeap, lhPtr0, emptyDefers, noPanic, emptyVC, vc0T1, emptyFrames,
			emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, mkNat(0), emptyObs,
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.NatAddEqMk), mkNat(0), mkNat(3)),
			apps(kernel.Const(opsem.HeapWriteEqMk), emptyHeap, mkNat(6), ptr0),
		)); err != nil {
		t.Fatalf("StepAllocStruct failed: %v", err)
	}
	baseExpr := apps(kernel.Const(opsem.ExprIdent), mkNat(6), tyTy)
	_ = baseExpr
	basePtrExpr := apps(kernel.Const(opsem.ExprIdent), mkNat(6), apps(kernel.Const(opsem.TypePtr), i64IRTy))
	ghMu0 := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(0), kernel.App(kernel.Const(opsem.ValMutex), mkNat(0))))
	msMu0 := mkList(apps(kernel.Const(opsem.ProdType), natTy, muStateTy), mkPair(natTy, muStateTy, mkNat(0), kernel.App(kernel.Const(opsem.MutexUnlocked), emptyVC)))
	if _, err := env.Prove("step_init_mutex",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning),
				apps(kernel.Const(opsem.StmtInitMutex), basePtrExpr, mkNat(0)),
				mkLoc(lhPtr0, emptyDefers, noPanic, emptyVC, emptyFrames), g0),
			apps(kernel.Const(opsem.ConfigRunning),
				kernel.Const(opsem.StmtSkip),
				mkLoc(lhPtr0, emptyDefers, noPanic, vc0T1, emptyFrames),
				mkG(ghMu0, msMu0, emptyChans, emptyAtomicVC, emptyAccs, mkNat(0), emptyObs))),
		apps(kernel.Const(opsem.StepInitMutex),
			p0, mkNat(0), basePtrExpr, mkNat(0), mkNat(0), mkNat(0),
			lhPtr0, emptyDefers, noPanic, emptyVC, vc0T1, emptyFrames,
			emptyHeap, ghMu0, emptyMutexes, msMu0, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, mkNat(0), emptyObs,
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.NoExprGlobalRaceIdent), emptyAccs, vc0T1, mkNat(0), mkNat(6), apps(kernel.Const(opsem.TypePtr), i64IRTy)),
			apps(kernel.Const(opsem.EvalEqIdent), lhPtr0, emptyHeap, mkNat(6), apps(kernel.Const(opsem.TypePtr), i64IRTy)),
			apps(kernel.Const(opsem.NatAddEqMk), mkNat(0), mkNat(0)),
			apps(kernel.Const(opsem.HeapWriteEqMk), emptyHeap, mkNat(0), kernel.App(kernel.Const(opsem.ValMutex), mkNat(0))),
			apps(kernel.Const(opsem.MutexWriteEqMk), emptyMutexes, mkNat(0), kernel.App(kernel.Const(opsem.MutexUnlocked), emptyVC)),
		)); err != nil {
		t.Fatalf("StepInitMutex failed: %v", err)
	}

	// 7. StepMakeSlice, StepLen, StepLenNil, StepCopy.
	lenE2 := mkExprInt8(2)
	val2_64 := mkValInt64(2)
	val0_64 := mkValInt64(0)
	val0_u8 := mkValInt8(0)
	ghHdr := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(0), val2_64))
	ghSlice := mkList(heapEntryTy,
		mkPair(natTy, valTy, mkNat(0), val2_64),
		mkPair(natTy, valTy, mkNat(1), val0_u8),
		mkPair(natTy, valTy, mkNat(2), val0_u8))
	ptr1 := kernel.App(kernel.Const(opsem.ValPtr), mkNat(1))
	lhSlice := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(7), ptr1))
	if _, err := env.Prove("step_make_slice",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtMakeSlice), mkNat(7), lenE2, u8IRTy), l0, g0),
			apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip),
				mkLoc(lhSlice, emptyDefers, noPanic, vc0T1, emptyFrames),
				mkG(ghSlice, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, mkNat(3), emptyObs))),
		apps(kernel.Const(opsem.StepMakeSlice),
			p0, mkNat(0), mkNat(7), lenE2, u8IRTy,
			mkBV8(2), mkBool(false), mkNat(2), mkBV64(2), val0_u8, mkNat(3),
			emptyHeap, lhSlice, emptyDefers, noPanic, emptyVC, vc0T1, emptyFrames,
			emptyHeap, ghHdr, ghSlice, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, mkNat(0), emptyObs,
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.NoExprGlobalRaceLit), emptyAccs, vc0T1, mkNat(0), apps(kernel.Const(opsem.LitInt), mkBV8(2), mkBool(false))),
			apps(kernel.Const(opsem.EvalEqLitInt), emptyHeap, emptyHeap, mkBV8(2), mkBool(false)),
			mkEqRefl(boolTy, mkBool(true)),
			apps(kernel.Const(opsem.BVToNatEqMk), mkBV8(2)),
			apps(kernel.Const(opsem.NatToBVEqMk), kernel.Const(opsem.BitWidthW64), mkNat(2), mkBV64(2), mkEqRefl(bvTy, mkBV64(2))),
			apps(kernel.Const(opsem.ZeroValEqMk), u8IRTy, val0_u8, mkEqRefl(valTy, val0_u8)),
			apps(kernel.Const(opsem.HeapWriteEqMk), emptyHeap, mkNat(0), val2_64),
			apps(kernel.Const(opsem.InitSliceHeapEqMk), ghHdr, mkNat(1), mkNat(2), val0_u8),
			apps(kernel.Const(opsem.NatAddEqMk), mkNat(1), mkNat(2)),
			apps(kernel.Const(opsem.HeapWriteEqMk), emptyHeap, mkNat(7), ptr1),
		)); err != nil {
		t.Fatalf("StepMakeSlice failed: %v", err)
	}
	sliceExpr := apps(kernel.Const(opsem.ExprIdent), mkNat(7), kernel.App(kernel.Const(opsem.TypeSlice), u8IRTy))
	lhLen := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(7), ptr1), mkPair(natTy, valTy, mkNat(8), val2_64))
	if _, err := env.Prove("step_len",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtLen), mkNat(8), sliceExpr),
				mkLoc(lhSlice, emptyDefers, noPanic, emptyVC, emptyFrames),
				mkG(ghSlice, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, mkNat(3), emptyObs)),
			apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip),
				mkLoc(lhLen, emptyDefers, noPanic, vc0T1, emptyFrames),
				mkG(ghSlice, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, mkNat(3), emptyObs))),
		apps(kernel.Const(opsem.StepLen),
			p0, mkNat(0), mkNat(8), sliceExpr, mkNat(0), val2_64,
			lhSlice, lhLen, emptyDefers, noPanic, emptyVC, vc0T1, emptyFrames,
			ghSlice, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, mkNat(3), emptyObs,
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.NoExprGlobalRaceIdent), emptyAccs, vc0T1, mkNat(0), mkNat(7), kernel.App(kernel.Const(opsem.TypeSlice), u8IRTy)),
			apps(kernel.Const(opsem.EvalEqIdent), lhSlice, ghSlice, mkNat(7), kernel.App(kernel.Const(opsem.TypeSlice), u8IRTy)),
			apps(kernel.Const(opsem.HeapLookupEqMk), ghSlice, mkNat(0)),
			apps(kernel.Const(opsem.HeapWriteEqMk), lhSlice, mkNat(8), val2_64),
		)); err != nil {
		t.Fatalf("StepLen failed: %v", err)
	}
	nilSliceExpr := kernel.App(kernel.Const(opsem.ExprNil), kernel.App(kernel.Const(opsem.TypeSlice), u8IRTy))
	lhLen0 := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(8), val0_64))
	if _, err := env.Prove("step_len_nil",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtLen), mkNat(8), nilSliceExpr), l0, g0),
			apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip),
				mkLoc(lhLen0, emptyDefers, noPanic, vc0T1, emptyFrames), g0)),
		apps(kernel.Const(opsem.StepLenNil),
			p0, mkNat(0), mkNat(8), nilSliceExpr, mkBV64(0),
			emptyHeap, lhLen0, emptyDefers, noPanic, emptyVC, vc0T1, emptyFrames,
			emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, mkNat(0), emptyObs,
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.NoExprGlobalRaceNil), emptyAccs, vc0T1, mkNat(0), kernel.App(kernel.Const(opsem.TypeSlice), u8IRTy)),
			apps(kernel.Const(opsem.EvalEqNil), emptyHeap, emptyHeap, kernel.App(kernel.Const(opsem.TypeSlice), u8IRTy)),
			apps(kernel.Const(opsem.NatToBVEqMk), kernel.Const(opsem.BitWidthW64), mkNat(0), mkBV64(0), mkEqRefl(bvTy, mkBV64(0))),
			apps(kernel.Const(opsem.HeapWriteEqMk), emptyHeap, mkNat(8), val0_64),
		)); err != nil {
		t.Fatalf("StepLenNil failed: %v", err)
	}
	// StepCopy: copy 1-element slice at 1 (hdr 0) -> 1-element slice at 3 (hdr 2).
	val1_64 := mkValInt64(1)
	val9_64 := mkValInt64(9)
	ghCopy0 := mkList(heapEntryTy,
		mkPair(natTy, valTy, mkNat(0), val1_64),
		mkPair(natTy, valTy, mkNat(1), val9_64),
		mkPair(natTy, valTy, mkNat(2), val1_64),
		mkPair(natTy, valTy, mkNat(3), val0_64))
	ghCopy1 := mkList(heapEntryTy,
		mkPair(natTy, valTy, mkNat(0), val1_64),
		mkPair(natTy, valTy, mkNat(1), val9_64),
		mkPair(natTy, valTy, mkNat(2), val1_64),
		mkPair(natTy, valTy, mkNat(3), val9_64))
	dstSlTy := kernel.App(kernel.Const(opsem.TypeSlice), i64IRTy)
	dstSlE := apps(kernel.Const(opsem.ExprIdent), mkNat(10), dstSlTy)
	srcSlE := apps(kernel.Const(opsem.ExprIdent), mkNat(11), dstSlTy)
	lhCopy := mkList(heapEntryTy,
		mkPair(natTy, valTy, mkNat(10), kernel.App(kernel.Const(opsem.ValPtr), mkNat(3))),
		mkPair(natTy, valTy, mkNat(11), kernel.App(kernel.Const(opsem.ValPtr), mkNat(1))))
	rAccCopy := mkAcc(mkNat(0), mkNat(1), kernel.Const(opsem.AccRead), mkNat(1))
	wAccCopy := mkAcc(mkNat(0), mkNat(3), kernel.Const(opsem.AccWrite), mkNat(1))
	psCopy1 := mkList(accTy, rAccCopy)
	psCopy2 := mkList(accTy, wAccCopy, rAccCopy)
	mkConflict := func(vc kernel.Term, t1, a1 int, k1 string, tm1 int, t2, a2 int, k2 string, tm2 int, sameA, sameT bool, seen int, lt bool) kernel.Term {
		return apps(kernel.Const(opsem.ConflictEqMk),
			vc,
			mkNat(t1), mkNat(a1), kernel.Const(k1), mkNat(tm1),
			mkNat(t2), mkNat(a2), kernel.Const(k2), mkNat(tm2),
			mkBool(sameA), mkBool(sameT), mkNat(seen), mkBool(lt),
			apps(kernel.Const(opsem.NatBeqEqMk), mkNat(a1), mkNat(a2)),
			apps(kernel.Const(opsem.NatBeqEqMk), mkNat(t1), mkNat(t2)),
			apps(kernel.Const(opsem.VCGetEqMk), vc, mkNat(t1)),
			apps(kernel.Const(opsem.NatLtbEqMk), mkNat(seen), mkNat(tm1)),
		)
	}
	noCopyRace := apps(kernel.Const(opsem.NoCopySliceRaceCons),
		emptyAccs, psCopy2, vc0T1, mkNat(0), mkNat(1), mkNat(3), mkNat(1), mkNat(0), mkNat(0), mkNat(3), mkNat(1),
		apps(kernel.Const(opsem.NatAddEqMk), mkNat(3), mkNat(0)),
		apps(kernel.Const(opsem.NatAddEqMk), mkNat(1), mkNat(0)),
		apps(kernel.Const("CoreGo.HasRaceEq.nil"), vc0T1, rAccCopy),
		apps(kernel.Const("CoreGo.HasRaceEq.cons"), rAccCopy, emptyAccs, vc0T1, wAccCopy, mkBool(false), mkBool(false),
			mkConflict(vc0T1, 0, 1, opsem.AccRead, 1, 0, 3, opsem.AccWrite, 1, false, true, 1, false),
			apps(kernel.Const("CoreGo.HasRaceEq.nil"), vc0T1, wAccCopy)),
		apps(kernel.Const(opsem.NoCopySliceRaceNil), psCopy2, vc0T1, mkNat(0), mkNat(1), mkNat(3), mkNat(1), mkNat(1)))
	if _, err := env.Prove("step_copy",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtCopy), dstSlE, srcSlE),
				mkLoc(lhCopy, emptyDefers, noPanic, emptyVC, emptyFrames),
				mkG(ghCopy0, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, mkNat(4), emptyObs)),
			apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip),
				mkLoc(lhCopy, emptyDefers, noPanic, vc0T1, emptyFrames),
				mkG(ghCopy1, emptyMutexes, emptyChans, emptyAtomicVC, psCopy2, mkNat(4), emptyObs))),
		apps(kernel.Const(opsem.StepCopy),
			p0, mkNat(0), dstSlE, srcSlE,
			mkNat(2), mkNat(0), mkBV64(1), mkBool(true), mkBV64(1), mkBool(true),
			mkNat(1), mkNat(1), mkNat(1), mkNat(1),
			lhCopy, emptyDefers, noPanic, emptyVC, vc0T1, emptyFrames,
			ghCopy0, ghCopy1, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, emptyAccs, psCopy2, mkNat(4), emptyObs,
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.NoExprGlobalRaceIdent), emptyAccs, vc0T1, mkNat(0), mkNat(10), dstSlTy),
			apps(kernel.Const(opsem.NoExprGlobalRaceIdent), emptyAccs, vc0T1, mkNat(0), mkNat(11), dstSlTy),
			apps(kernel.Const(opsem.EvalEqIdent), lhCopy, ghCopy0, mkNat(10), dstSlTy),
			apps(kernel.Const(opsem.EvalEqIdent), lhCopy, ghCopy0, mkNat(11), dstSlTy),
			apps(kernel.Const(opsem.HeapLookupEqMk), ghCopy0, mkNat(2)),
			apps(kernel.Const(opsem.HeapLookupEqMk), ghCopy0, mkNat(0)),
			apps(kernel.Const(opsem.BVToNatEqMk), mkBV64(1)),
			apps(kernel.Const(opsem.BVToNatEqMk), mkBV64(1)),
			apps(kernel.Const(opsem.NatMinEqMk), mkNat(1), mkNat(1)),
			apps(kernel.Const(opsem.VCGetEqMk), vc0T1, mkNat(0)),
			noCopyRace,
			apps(kernel.Const(opsem.CopySliceHeapEqMk), ghCopy0, mkNat(3), mkNat(1), mkNat(1)),
		)); err != nil {
		t.Fatalf("StepCopy failed: %v", err)
	}
	_ = psCopy1

	// 8. StepAtomicLoadPtr & StepAtomicAddPtr.
	ghAtom0 := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(2), val0_64))
	ghAtom1 := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(2), val1_64))
	lhAtomLoad := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(6), ptr0), mkPair(natTy, valTy, mkNat(9), val0_64))
	accR := mkAcc(mkNat(0), mkNat(2), kernel.Const(opsem.AccAtomicRead), mkNat(1))
	if _, err := env.Prove("step_atomic_load_ptr",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtAtomicLoadPtr), mkNat(9), basePtrExpr, mkNat(2)),
				mkLoc(lhPtr0, emptyDefers, noPanic, emptyVC, emptyFrames),
				mkG(ghAtom0, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, mkNat(3), emptyObs)),
			apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip),
				mkLoc(lhAtomLoad, emptyDefers, noPanic, vc0T1, emptyFrames),
				mkG(ghAtom0, emptyMutexes, emptyChans, emptyAtomicVC, mkList(accTy, accR), mkNat(3), emptyObs))),
		apps(kernel.Const(opsem.StepAtomicLoadPtr),
			p0, mkNat(0), mkNat(9), basePtrExpr, mkNat(2), mkNat(0), mkNat(2), val0_64,
			lhPtr0, lhAtomLoad, emptyDefers, noPanic, emptyVC, emptyVC, emptyVC, vc0T1, emptyFrames, mkNat(1),
			ghAtom0, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, mkNat(3), emptyObs,
			apps(kernel.Const(opsem.NoExprGlobalRaceIdent), emptyAccs, emptyVC, mkNat(0), mkNat(6), apps(kernel.Const(opsem.TypePtr), i64IRTy)),
			apps(kernel.Const(opsem.EvalEqIdent), lhPtr0, ghAtom0, mkNat(6), apps(kernel.Const(opsem.TypePtr), i64IRTy)),
			apps(kernel.Const(opsem.NatAddEqMk), mkNat(0), mkNat(2)),
			apps(kernel.Const(opsem.HeapLookupEqMk), ghAtom0, mkNat(2)),
			apps(kernel.Const(opsem.HeapWriteEqMk), lhPtr0, mkNat(9), val0_64),
			apps(kernel.Const(opsem.VCMapGetEqMk), emptyAtomicVC, mkNat(2)),
			apps(kernel.Const(opsem.VCJoinEqMk), emptyVC, emptyVC),
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.VCGetEqMk), vc0T1, mkNat(0)),
			apps(kernel.Const("CoreGo.HasRaceEq.nil"), vc0T1, accR),
		)); err != nil {
		t.Fatalf("StepAtomicLoadPtr failed: %v", err)
	}
	lhAtomAdd := mkList(heapEntryTy, mkPair(natTy, valTy, mkNat(6), ptr0), mkPair(natTy, valTy, mkNat(9), val1_64))
	accW := mkAcc(mkNat(0), mkNat(2), kernel.Const(opsem.AccAtomicWrite), mkNat(1))
	avAfter := mkList(vcMapPairTy, mkPair(natTy, vcTy, mkNat(2), vc0T1))
	addEq := apps(kernel.Const("CoreGo.EvalBinOpEq.add"),
		kernel.Const(opsem.BitWidthW64), mkBool(true), mkBool(true),
		apps(kernel.Const(opsem.BitVecBits), mkBV64(0)),
		apps(kernel.Const(opsem.BitVecBits), mkBV64(1)),
		apps(kernel.Const(opsem.BitVecBits), mkBV64(1)),
		mkBitsAddRelProof(t, env, mkBV64(0), mkBV64(1), mkBV64(1)))
	if _, err := env.Prove("step_atomic_add_ptr",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtAtomicAddPtr), mkNat(9), basePtrExpr, mkNat(2), mkExprInt64(1)),
				mkLoc(lhPtr0, emptyDefers, noPanic, emptyVC, emptyFrames),
				mkG(ghAtom0, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, mkNat(3), emptyObs)),
			apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip),
				mkLoc(lhAtomAdd, emptyDefers, noPanic, vc0T1, emptyFrames),
				mkG(ghAtom1, emptyMutexes, emptyChans, avAfter, mkList(accTy, accW), mkNat(3), emptyObs))),
		apps(kernel.Const(opsem.StepAtomicAddPtr),
			p0, mkNat(0), mkNat(9), basePtrExpr, mkNat(2), mkExprInt64(1),
			mkNat(0), mkNat(2), val0_64, val1_64, val1_64,
			lhPtr0, lhAtomAdd, emptyDefers, noPanic, emptyVC, emptyVC, emptyVC, vc0T1, emptyFrames, mkNat(1),
			ghAtom0, ghAtom1, emptyMutexes, emptyChans, emptyAtomicVC, avAfter, emptyAccs, emptyAccs, emptyAccs, mkNat(3), emptyObs,
			apps(kernel.Const(opsem.NoExprGlobalRaceIdent), emptyAccs, emptyVC, mkNat(0), mkNat(6), apps(kernel.Const(opsem.TypePtr), i64IRTy)),
			apps(kernel.Const(opsem.NoExprGlobalRaceLit), emptyAccs, emptyVC, mkNat(0), apps(kernel.Const(opsem.LitInt), mkBV64(1), mkBool(true))),
			apps(kernel.Const(opsem.EvalEqIdent), lhPtr0, ghAtom0, mkNat(6), apps(kernel.Const(opsem.TypePtr), i64IRTy)),
			apps(kernel.Const(opsem.NatAddEqMk), mkNat(0), mkNat(2)),
			apps(kernel.Const(opsem.HeapLookupEqMk), ghAtom0, mkNat(2)),
			apps(kernel.Const(opsem.EvalEqLitInt), lhPtr0, ghAtom0, mkBV64(1), mkBool(true)),
			addEq,
			apps(kernel.Const(opsem.HeapWriteEqMk), lhPtr0, mkNat(9), val1_64),
			apps(kernel.Const(opsem.HeapWriteEqMk), ghAtom0, mkNat(2), val1_64),
			apps(kernel.Const(opsem.VCMapGetEqMk), emptyAtomicVC, mkNat(2)),
			apps(kernel.Const(opsem.VCJoinEqMk), emptyVC, emptyVC),
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.VCGetEqMk), vc0T1, mkNat(0)),
			apps(kernel.Const("CoreGo.HasRaceEq.nil"), vc0T1, accW),
			apps(kernel.Const(opsem.VCMapSetEqMk), emptyAtomicVC, mkNat(2), vc0T1),
		)); err != nil {
		t.Fatalf("StepAtomicAddPtr failed: %v", err)
	}

	// 9. Signed Go truncated remainder: (-1)%4==-1, (-7)%3==-1, 7%(-3)==1 (8-bit signed).
	mkSigned8 := func(n int) kernel.Term {
		return apps(kernel.Const(opsem.ValInt), mkBV8(int(uint8(n))), mkBool(true))
	}
	for _, tc := range []struct {
		name    string
		a, b, r int
	}{
		{"smod_neg1_4_eq_neg1", -1, 4, -1},
		{"smod_neg7_3_eq_neg1", -7, 3, -1},
		{"smod_7_neg3_eq_1", 7, -3, 1},
	} {
		va, vb, vr := mkSigned8(tc.a), mkSigned8(tc.b), mkSigned8(tc.r)
		if _, err := env.Prove(tc.name,
			apps(kernel.Const(opsem.EvalBinOpEq), kernel.Const(opsem.BinOpMod), va, vb, mkOptSome(valTy, vr)),
			apps(kernel.Const(opsem.EvalBinOpEqMod), va, vb, mkOptSome(valTy, vr), mkEqRefl(optValTy, mkOptSome(valTy, vr)))); err != nil {
			t.Fatalf("%s failed: %v", tc.name, err)
		}
	}

	// 10. StepMakeSliceNegPanic (signed -1 length panics).
	negLenE := apps(kernel.Const(opsem.ExprLit), apps(kernel.Const(opsem.LitInt), mkBV8(0xff), mkBool(true)))
	if _, err := env.Prove("step_make_slice_neg_panic",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtMakeSlice), mkNat(7), negLenE, u8IRTy), l0, g0),
			apps(kernel.Const(opsem.ConfigRunning),
				kernel.App(kernel.Const(opsem.StmtPanic), kernel.App(kernel.Const(opsem.ExprLit), kernel.App(kernel.Const(opsem.LitString), mkNat(0)))),
				mkLoc(emptyHeap, emptyDefers, noPanic, vc0T1, emptyFrames), g0)),
		apps(kernel.Const(opsem.StepMakeSliceNegPanic),
			p0, mkNat(0), mkNat(7), negLenE, u8IRTy, mkBV8(0xff),
			emptyHeap, emptyDefers, noPanic, emptyVC, vc0T1, emptyFrames,
			emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, mkNat(0), emptyObs,
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.NoExprGlobalRaceLit), emptyAccs, vc0T1, mkNat(0), apps(kernel.Const(opsem.LitInt), mkBV8(0xff), mkBool(true))),
			apps(kernel.Const(opsem.EvalEqLitInt), emptyHeap, emptyHeap, mkBV8(0xff), mkBool(true)),
			mkEqRefl(boolTy, mkBool(true)),
		)); err != nil {
		t.Fatalf("StepMakeSliceNegPanic failed: %v", err)
	}

	// 11. StepForRunBreak must NOT swallow non-zero label (StmtBranch 1).
	br1 := kernel.App(kernel.Const(opsem.StmtBranch), mkNat(1))
	if _, err := env.Prove("step_for_run_break_label_rejected",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtForRun), noneExpr, br1, br1), l0, g0),
			apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip), l0, g0)),
		apps(kernel.Const(opsem.StepForRunBreak), p0, mkNat(0), noneExpr, br1, l0, g0)); err == nil {
		t.Fatalf("StepForRunBreak unexpectedly swallowed non-zero label StmtBranch 1")
	}

	// 12. StepCopyNilDst and StepCopyNilSrc.
	if _, err := env.Prove("step_copy_nil_dst",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtCopy), nilSliceExpr, srcSlE),
				mkLoc(lhCopy, emptyDefers, noPanic, emptyVC, emptyFrames),
				mkG(ghCopy0, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, mkNat(4), emptyObs)),
			apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip),
				mkLoc(lhCopy, emptyDefers, noPanic, vc0T1, emptyFrames),
				mkG(ghCopy0, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, mkNat(4), emptyObs))),
		apps(kernel.Const(opsem.StepCopyNilDst),
			p0, mkNat(0), nilSliceExpr, srcSlE,
			lhCopy, emptyDefers, noPanic, emptyVC, vc0T1, emptyFrames,
			ghCopy0, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, emptyAccs, mkNat(4), emptyObs,
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.NoExprGlobalRaceNil), emptyAccs, vc0T1, mkNat(0), kernel.App(kernel.Const(opsem.TypeSlice), u8IRTy)),
			apps(kernel.Const(opsem.NoExprGlobalRaceIdent), emptyAccs, vc0T1, mkNat(0), mkNat(11), dstSlTy),
			apps(kernel.Const(opsem.EvalEqNil), lhCopy, ghCopy0, kernel.App(kernel.Const(opsem.TypeSlice), u8IRTy)),
		)); err != nil {
		t.Fatalf("StepCopyNilDst failed: %v", err)
	}
	if _, err := env.Prove("step_copy_nil_src",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtCopy), dstSlE, nilSliceExpr),
				mkLoc(lhCopy, emptyDefers, noPanic, emptyVC, emptyFrames),
				mkG(ghCopy0, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, mkNat(4), emptyObs)),
			apps(kernel.Const(opsem.ConfigRunning), kernel.Const(opsem.StmtSkip),
				mkLoc(lhCopy, emptyDefers, noPanic, vc0T1, emptyFrames),
				mkG(ghCopy0, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, mkNat(4), emptyObs))),
		apps(kernel.Const(opsem.StepCopyNilSrc),
			p0, mkNat(0), dstSlE, nilSliceExpr,
			lhCopy, emptyDefers, noPanic, emptyVC, vc0T1, emptyFrames,
			ghCopy0, emptyMutexes, emptyChans, emptyAtomicVC, emptyAccs, emptyAccs, emptyAccs, mkNat(4), emptyObs,
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.NoExprGlobalRaceIdent), emptyAccs, vc0T1, mkNat(0), mkNat(10), dstSlTy),
			apps(kernel.Const(opsem.NoExprGlobalRaceNil), emptyAccs, vc0T1, mkNat(0), kernel.App(kernel.Const(opsem.TypeSlice), u8IRTy)),
			apps(kernel.Const(opsem.EvalEqNil), lhCopy, ghCopy0, kernel.App(kernel.Const(opsem.TypeSlice), u8IRTy)),
		)); err != nil {
		t.Fatalf("StepCopyNilSrc failed: %v", err)
	}

	// 13. StepCopyElemRace -> ConfigUB (concurrent write by tid 1 on src[0] at addr 1).
	raceWrSrc0 := mkAcc(mkNat(1), mkNat(1), kernel.Const(opsem.AccWrite), mkNat(1))
	psRaceSrc0 := mkList(accTy, raceWrSrc0)
	hasCopyRace := apps(kernel.Const(opsem.HasCopySliceRaceHeadRead),
		psRaceSrc0, vc0T1, mkNat(0), mkNat(1), mkNat(3), mkNat(1), mkNat(0), mkNat(0), mkNat(1),
		apps(kernel.Const(opsem.NatAddEqMk), mkNat(1), mkNat(0)),
		apps(kernel.Const("CoreGo.HasRaceEq.cons"), raceWrSrc0, emptyAccs, vc0T1, rAccCopy, mkBool(true), mkBool(false),
			mkConflict(vc0T1, 1, 1, opsem.AccWrite, 1, 0, 1, opsem.AccRead, 1, true, false, 0, true),
			apps(kernel.Const("CoreGo.HasRaceEq.nil"), vc0T1, rAccCopy)))
	if _, err := env.Prove("step_copy_elem_race",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtCopy), dstSlE, srcSlE),
				mkLoc(lhCopy, emptyDefers, noPanic, emptyVC, emptyFrames),
				mkG(ghCopy0, emptyMutexes, emptyChans, emptyAtomicVC, psRaceSrc0, mkNat(4), emptyObs)),
			kernel.Const(opsem.ConfigUB)),
		apps(kernel.Const(opsem.StepCopyElemRace),
			p0, mkNat(0), dstSlE, srcSlE,
			mkNat(2), mkNat(0), mkBV64(1), mkBool(true), mkBV64(1), mkBool(true),
			mkNat(1), mkNat(1), mkNat(1), mkNat(1),
			lhCopy, emptyDefers, noPanic, emptyVC, vc0T1, emptyFrames,
			ghCopy0, emptyMutexes, emptyChans, emptyAtomicVC, psRaceSrc0, psRaceSrc0, psRaceSrc0, mkNat(4), emptyObs,
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.NoExprGlobalRaceIdent), psRaceSrc0, vc0T1, mkNat(0), mkNat(10), dstSlTy),
			apps(kernel.Const(opsem.NoExprGlobalRaceIdent), psRaceSrc0, vc0T1, mkNat(0), mkNat(11), dstSlTy),
			apps(kernel.Const(opsem.EvalEqIdent), lhCopy, ghCopy0, mkNat(10), dstSlTy),
			apps(kernel.Const(opsem.EvalEqIdent), lhCopy, ghCopy0, mkNat(11), dstSlTy),
			apps(kernel.Const(opsem.HeapLookupEqMk), ghCopy0, mkNat(2)),
			apps(kernel.Const(opsem.HeapLookupEqMk), ghCopy0, mkNat(0)),
			apps(kernel.Const(opsem.BVToNatEqMk), mkBV64(1)),
			apps(kernel.Const(opsem.BVToNatEqMk), mkBV64(1)),
			apps(kernel.Const(opsem.NatMinEqMk), mkNat(1), mkNat(1)),
			apps(kernel.Const(opsem.VCGetEqMk), vc0T1, mkNat(0)),
			hasCopyRace,
		)); err != nil {
		t.Fatalf("StepCopyElemRace failed: %v", err)
	}

	// 14. Missing *Race -> ConfigUB rules:
	// StepInitMutexBRace, StepMakeSliceLRace, StepLenRace, StepCopyDRace, StepCopySRace, StepReturnDoneRace.
	globRaceE := apps(kernel.Const(opsem.ExprGlobal), mkNat(5), i64IRTy)
	raceWrG5 := mkAcc(mkNat(1), mkNat(5), kernel.Const(opsem.AccWrite), mkNat(1))
	psRaceG5 := mkList(accTy, raceWrG5)
	gRaceG5 := mkG(emptyHeap, emptyMutexes, emptyChans, emptyAtomicVC, psRaceG5, mkNat(6), emptyObs)
	rdG5 := mkAcc(mkNat(0), mkNat(5), kernel.Const(opsem.AccRead), mkNat(0))
	rdG5T1 := mkAcc(mkNat(0), mkNat(5), kernel.Const(opsem.AccRead), mkNat(1))
	hasGlobRaceVC0 := apps(kernel.Const(opsem.HasExprGlobalRaceGlob), psRaceG5, emptyVC, mkNat(0), mkNat(5), i64IRTy, mkNat(0),
		apps(kernel.Const(opsem.VCGetEqMk), emptyVC, mkNat(0)),
		apps(kernel.Const("CoreGo.HasRaceEq.cons"), raceWrG5, emptyAccs, emptyVC, rdG5, mkBool(true), mkBool(false),
			mkConflict(emptyVC, 1, 5, opsem.AccWrite, 1, 0, 5, opsem.AccRead, 0, true, false, 0, true),
			apps(kernel.Const("CoreGo.HasRaceEq.nil"), emptyVC, rdG5)))
	hasGlobRaceVC1 := apps(kernel.Const(opsem.HasExprGlobalRaceGlob), psRaceG5, vc0T1, mkNat(0), mkNat(5), i64IRTy, mkNat(1),
		apps(kernel.Const(opsem.VCGetEqMk), vc0T1, mkNat(0)),
		apps(kernel.Const("CoreGo.HasRaceEq.cons"), raceWrG5, emptyAccs, vc0T1, rdG5T1, mkBool(true), mkBool(false),
			mkConflict(vc0T1, 1, 5, opsem.AccWrite, 1, 0, 5, opsem.AccRead, 1, true, false, 0, true),
			apps(kernel.Const("CoreGo.HasRaceEq.nil"), vc0T1, rdG5T1)))
	if _, err := env.Prove("step_init_mutex_base_race",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtInitMutex), globRaceE, mkNat(0)), l0, gRaceG5),
			kernel.Const(opsem.ConfigUB)),
		apps(kernel.Const(opsem.StepInitMutexBRace), p0, mkNat(0), globRaceE, mkNat(0), l0, gRaceG5, hasGlobRaceVC0)); err != nil {
		t.Fatalf("StepInitMutexBRace failed: %v", err)
	}
	if _, err := env.Prove("step_make_slice_len_race",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtMakeSlice), mkNat(7), globRaceE, u8IRTy), l0, gRaceG5),
			kernel.Const(opsem.ConfigUB)),
		apps(kernel.Const(opsem.StepMakeSliceLRace), p0, mkNat(0), mkNat(7), globRaceE, u8IRTy, l0, gRaceG5, hasGlobRaceVC0)); err != nil {
		t.Fatalf("StepMakeSliceLRace failed: %v", err)
	}
	if _, err := env.Prove("step_len_race",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtLen), mkNat(8), globRaceE), l0, gRaceG5),
			kernel.Const(opsem.ConfigUB)),
		apps(kernel.Const(opsem.StepLenRace), p0, mkNat(0), mkNat(8), globRaceE, l0, gRaceG5, hasGlobRaceVC0)); err != nil {
		t.Fatalf("StepLenRace failed: %v", err)
	}
	if _, err := env.Prove("step_copy_dst_race",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtCopy), globRaceE, srcSlE), l0, gRaceG5),
			kernel.Const(opsem.ConfigUB)),
		apps(kernel.Const(opsem.StepCopyDRace), p0, mkNat(0), globRaceE, srcSlE, l0, gRaceG5, hasGlobRaceVC0)); err != nil {
		t.Fatalf("StepCopyDRace failed: %v", err)
	}
	if _, err := env.Prove("step_copy_src_race",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), apps(kernel.Const(opsem.StmtCopy), dstSlE, globRaceE), l0, gRaceG5),
			kernel.Const(opsem.ConfigUB)),
		apps(kernel.Const(opsem.StepCopySRace), p0, mkNat(0), dstSlE, globRaceE, l0, gRaceG5, hasGlobRaceVC0)); err != nil {
		t.Fatalf("StepCopySRace failed: %v", err)
	}
	if _, err := env.Prove("step_return_done_race",
		apps(kernel.Const(opsem.Step), p0, mkNat(0),
			apps(kernel.Const(opsem.ConfigRunning), kernel.App(kernel.Const(opsem.StmtReturnRun), mkList(exprTy, globRaceE)), l0, gRaceG5),
			kernel.Const(opsem.ConfigUB)),
		apps(kernel.Const(opsem.StepReturnDoneRace),
			p0, mkNat(0), globRaceE, mkList(exprTy), emptyHeap, emptyVC, vc0T1, gRaceG5,
			apps(kernel.Const(opsem.VCTickEqMk), emptyVC, mkNat(0)),
			apps(kernel.Const(opsem.HasExprListGlobalRaceHead), psRaceG5, vc0T1, mkNat(0), globRaceE, mkList(exprTy), hasGlobRaceVC1))); err != nil {
		t.Fatalf("StepReturnDoneRace failed: %v", err)
	}

	assertOnlyFoundationAxioms(t, env, env.Axioms())
}

func mkBitsAddRelProof(t *testing.T, env *kernel.Env, bvA, bvB, bvR kernel.Term) kernel.Term {
	t.Helper()
	_ = env
	// Helper builds BitsAddRel false (bits of 0..0) (bits of 1,0..0) (bits of 1,0..0).
	boolTy := kernel.Const(opsem.BoolType)
	zeroBits := make([]bool, 64)
	oneBits := make([]bool, 64)
	oneBits[0] = true
	_, _ = bvA, bvB
	_ = bvR
	cur := apps(kernel.Const("CoreGo.BitsAddRel.nil"), mkBool(false), mkList(boolTy))
	for i := 63; i >= 0; i-- {
		xs := make([]kernel.Term, 0, 64-i-1)
		ys := make([]kernel.Term, 0, 64-i-1)
		rs := make([]kernel.Term, 0, 64-i-1)
		for j := i + 1; j < 64; j++ {
			xs = append(xs, mkBool(zeroBits[j]))
			ys = append(ys, mkBool(oneBits[j]))
			rs = append(rs, mkBool(oneBits[j]))
		}
		cur = apps(kernel.Const("CoreGo.BitsAddRel.cons1"),
			mkBool(false), mkBool(zeroBits[i]), mkBool(oneBits[i]),
			mkList(boolTy, xs...), mkList(boolTy, ys...), mkList(boolTy, rs...),
			cur)
	}
	return cur
}

func TestEmbedProgramLocalNameVsSym(t *testing.T) {
	env := kernel.NewEnv()
	if err := opsem.Register(env); err != nil {
		t.Fatalf("Register: %v", err)
	}
	intTy := coreir.Type{Kind: coreir.TypeInt64, Bits: 64, Signed: true}
	prog := &coreir.Program{
		PkgPath: "example.com/pkg",
		PtrSize: 8,
		Globals: map[string]coreir.Global{
			"example.com/pkg.g": {Sym: "example.com/pkg.g", Name: "g", Type: intTy},
		},
		Funcs: map[string]*coreir.Func{
			"example.com/pkg.f": {
				Sym:  "example.com/pkg.f",
				Name: "f",
				Params: []coreir.Var{
					{Name: "n", Type: intTy},
				},
				Locals: []coreir.Var{
					{Name: "tmp", Type: intTy},
				},
				Body: []coreir.Stmt{
					{
						Kind: coreir.StmtAssign,
						Lhs:  []coreir.Expr{{Kind: coreir.ExprIdent, Name: "tmp", Sym: "example.com/pkg.tmp", Type: intTy}},
						Rhs: []coreir.Expr{{
							Kind: coreir.ExprBinary,
							Op:   "+",
							Type: intTy,
							X:    &coreir.Expr{Kind: coreir.ExprIdent, Name: "n", Sym: "example.com/pkg.n", Type: intTy},
							Y:    &coreir.Expr{Kind: coreir.ExprIdent, Name: "g", Sym: "example.com/pkg.g", Type: intTy},
						}},
					},
					{
						Kind: coreir.StmtReturn,
						Results: []coreir.Expr{
							{Kind: coreir.ExprIdent, Name: "tmp", Sym: "example.com/pkg.tmp", Type: intTy},
						},
					},
				},
			},
		},
	}

	term, err := opsem.EmbedProgram(env, prog)
	if err != nil {
		t.Fatalf("EmbedProgram: %v", err)
	}

	unfold := func(tm kernel.Term) (string, []kernel.Term) {
		var args []kernel.Term
		cur := tm
		for {
			app, ok := cur.(kernel.AppTerm)
			if !ok {
				break
			}
			args = append(args, app.Arg)
			cur = app.Fn
		}
		for i, j := 0, len(args)-1; i < j; i, j = i+1, j-1 {
			args[i], args[j] = args[j], args[i]
		}
		c, ok := cur.(kernel.ConstTerm)
		if !ok {
			return "", args
		}
		return c.Name, args
	}
	natVal := func(tm kernel.Term) (int, bool) {
		n := 0
		cur := tm
		for {
			if c, ok := cur.(kernel.ConstTerm); ok && c.Name == opsem.NatZero {
				return n, true
			}
			app, ok := cur.(kernel.AppTerm)
			if !ok {
				return 0, false
			}
			fn, ok := app.Fn.(kernel.ConstTerm)
			if !ok || fn.Name != opsem.NatSucc {
				return 0, false
			}
			n++
			cur = app.Arg
		}
	}
	listItems := func(tm kernel.Term) []kernel.Term {
		var out []kernel.Term
		cur := tm
		for {
			h, a := unfold(cur)
			if h == "List.cons" && len(a) == 3 {
				out = append(out, a[1])
				cur = a[2]
				continue
			}
			return out
		}
	}
	var walk func(kernel.Term, func(kernel.Term))
	walk = func(tm kernel.Term, fn func(kernel.Term)) {
		fn(tm)
		switch x := tm.(type) {
		case kernel.AppTerm:
			walk(x.Fn, fn)
			walk(x.Arg, fn)
		case kernel.LamTerm:
			walk(x.Type, fn)
			walk(x.Body, fn)
		case kernel.PiTerm:
			walk(x.Type, fn)
			walk(x.Body, fn)
		case kernel.LetTerm:
			walk(x.Type, fn)
			walk(x.Val, fn)
			walk(x.Body, fn)
		}
	}

	ph, pa := unfold(term)
	if ph != opsem.ProgramMk || len(pa) != 3 {
		t.Fatalf("unexpected program term head=%q args=%d", ph, len(pa))
	}
	globals := listItems(pa[1])
	if len(globals) != 1 {
		t.Fatalf("expected 1 global, got %d", len(globals))
	}
	_, ga := unfold(globals[0])
	globalID, ok := natVal(ga[0])
	if !ok {
		t.Fatalf("bad global ID")
	}

	funcs := listItems(pa[2])
	if len(funcs) != 1 {
		t.Fatalf("expected 1 func, got %d", len(funcs))
	}
	_, fa := unfold(funcs[0])
	params := listItems(fa[1])
	locals := listItems(fa[2])
	if len(params) != 1 || len(locals) != 1 {
		t.Fatalf("expected 1 param & 1 local, got %d & %d", len(params), len(locals))
	}
	paramID, _ := natVal(params[0])
	localID, _ := natVal(locals[0])

	seenIdent := make(map[int]int)
	seenGlobal := make(map[int]int)
	walk(fa[4], func(tm kernel.Term) {
		h, a := unfold(tm)
		if h == opsem.ExprIdent && len(a) == 2 {
			if id, ok := natVal(a[0]); ok {
				seenIdent[id]++
			}
		}
		if h == opsem.ExprGlobal && len(a) == 2 {
			if id, ok := natVal(a[0]); ok {
				seenGlobal[id]++
			}
		}
	})

	if seenIdent[paramID] == 0 {
		t.Fatalf("body never references param ID %d; seenIdent=%v", paramID, seenIdent)
	}
	if seenIdent[localID] == 0 {
		t.Fatalf("body never references local ID %d; seenIdent=%v", localID, seenIdent)
	}
	for id := range seenIdent {
		if id != paramID && id != localID {
			t.Fatalf("body references unbound local ID %d (param=%d, local=%d, global=%d)", id, paramID, localID, globalID)
		}
	}
	if seenGlobal[globalID] != 1 {
		t.Fatalf("expected global ID %d referenced once; seenGlobal=%v", globalID, seenGlobal)
	}
	if globalID == paramID || globalID == localID {
		t.Fatalf("global ID %d collided with local ID (param=%d, local=%d)", globalID, paramID, localID)
	}
}



