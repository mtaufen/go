// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package opsem formalizes the Phase 1 Core Go IR, fixed-width bitvector
// arithmetic, heap/global/local state, LIFO defer/panic/recover stack,
// DRF-SC data-race-as-UB semantics, SC atomics, mutex/channel/select
// transitions, and finite/infinite fairness-parameterized trace semantics
// purely as inductive types and transparent definitions inside cmd/verify's
// DTT kernel (zero logic axioms).
package opsem

import (
	"fmt"
	"math/big"
	"sort"

	"cmd/verify/internal/coreir"
	"cmd/verify/internal/kernel"
)

// Exported kernel declaration names registered by Register.
// Downstream logics (csl, rel, live) build directly on these constants.
const (
	// Logical connectives in Prop.
	TrueType  = "True"
	TrueIntro = "True.intro"
	FalseType = "False"
	Not       = "Not"
	And       = "And"
	AndIntro  = "And.intro"
	AndRec    = "And.rec"
	Or        = "Or"
	OrInl     = "Or.inl"
	OrInr     = "Or.inr"
	OrRec     = "Or.rec"
	Iff       = "Iff"
	Ne        = "Ne"
	Exists    = "Exists"
	ExistsMk  = "Exists.intro"
	ExistsRec = "Exists.rec"

	// Basic data types in Type 0.
	UnitType  = "Unit"
	UnitVal   = "Unit.unit"
	BoolType  = "Bool"
	BoolTrue  = "Bool.true"
	BoolFalse = "Bool.false"
	BoolRec   = "Bool.rec"
	BoolNot   = "Bool.not"
	BoolAnd   = "Bool.and"
	BoolOr    = "Bool.or"
	BoolXor   = "Bool.xor"
	BoolEqb   = "Bool.eqb"

	NatType       = "Nat"
	NatZero       = "Nat.zero"
	NatSucc       = "Nat.succ"
	NatRec        = "Nat.rec"
	NatPred       = "Nat.pred"
	NatIsZero     = "Nat.isZero"
	NatAdd        = "Nat.add"
	NatSub        = "Nat.sub"
	NatBeq        = "Nat.beq"
	NatLe         = "Nat.le"
	NatLeRefl     = "Nat.le.refl"
	NatLeStep     = "Nat.le.step"
	NatLeRec      = "Nat.le.rec"
	NatLt         = "Nat.lt"
	NatLeb        = "Nat.leb"
	NatLtb        = "Nat.ltb"
	NatLeZero     = "Nat.le.zero"
	NatLeSuccBoth = "Nat.le.succBoth"
	NatLeAddLeft  = "Nat.le.addLeft"
	NatLeAddRight = "Nat.le.addRight"

	OptionType = "Option"
	OptionNone = "Option.none"
	OptionSome = "Option.some"
	OptionRec  = "Option.rec"

	ProdType = "Prod"
	ProdMk   = "Prod.mk"
	ProdRec  = "Prod.rec"
	ProdFst  = "Prod.fst"
	ProdSnd  = "Prod.snd"

	ListType   = "List"
	ListNil    = "List.nil"
	ListCons   = "List.cons"
	ListRec    = "List.rec"
	ListAppend = "List.append"
	ListLength = "List.length"

	// Fixed-width bitvectors (LSB-first List Bool).
	BitWidthType  = "CoreGo.BitWidth"
	BitWidthW8    = "CoreGo.BitWidth.w8"
	BitWidthW16   = "CoreGo.BitWidth.w16"
	BitWidthW32   = "CoreGo.BitWidth.w32"
	BitWidthW64   = "CoreGo.BitWidth.w64"
	BitWidthRec   = "CoreGo.BitWidth.rec"
	BitWidthEqb   = "CoreGo.BitWidth.eqb"
	BitWidthToNat = "CoreGo.BitWidth.toNat"

	BitVecType  = "CoreGo.BitVec"
	BitVecMk    = "CoreGo.BitVec.mk"
	BitVecRec   = "CoreGo.BitVec.rec"
	BitVecWidth = "CoreGo.BitVec.width"
	BitVecBits  = "CoreGo.BitVec.bits"

	BitsAddCarry = "CoreGo.bitsAddCarry"
	BitsNot      = "CoreGo.bitsNot"
	BitsAnd      = "CoreGo.bitsAnd"
	BitsOr       = "CoreGo.bitsOr"
	BitsXor      = "CoreGo.bitsXor"
	BitsNeg      = "CoreGo.bitsNeg"
	BitsSub      = "CoreGo.bitsSub"
	BitsMul      = "CoreGo.bitsMul"
	BitsEqb      = "CoreGo.bitsEqb"
	BitsIsZero   = "CoreGo.bitsIsZero"

	BVAdd = "CoreGo.bvAdd"
	BVSub = "CoreGo.bvSub"
	BVMul = "CoreGo.bvMul"
	BVAnd = "CoreGo.bvAnd"
	BVOr  = "CoreGo.bvOr"
	BVXor = "CoreGo.bvXor"
	BVNot = "CoreGo.bvNot"
	BVNeg = "CoreGo.bvNeg"
	BVEqb = "CoreGo.bvEqb"

	// Core Go IR syntax.
	ChanDirType = "CoreGo.ChanDir"
	ChanNone    = "CoreGo.ChanDir.none"
	ChanRecv    = "CoreGo.ChanDir.recv"
	ChanSend    = "CoreGo.ChanDir.send"
	ChanBoth    = "CoreGo.ChanDir.both"

	TypeType      = "CoreGo.Type"
	TypeInvalid   = "CoreGo.Type.invalid"
	TypeBool      = "CoreGo.Type.bool"
	TypeInt       = "CoreGo.Type.int"
	TypeString    = "CoreGo.Type.string"
	TypeStruct    = "CoreGo.Type.struct"
	TypePtr       = "CoreGo.Type.ptr"
	TypeArray     = "CoreGo.Type.array"
	TypeSlice     = "CoreGo.Type.slice"
	TypeFunc      = "CoreGo.Type.func"
	TypeInterface = "CoreGo.Type.interface"
	TypeChan      = "CoreGo.Type.chan"
	TypeMutex     = "CoreGo.Type.mutex"
	TypeNamed     = "CoreGo.Type.named"

	LitType   = "CoreGo.Lit"
	LitBool   = "CoreGo.Lit.bool"
	LitInt    = "CoreGo.Lit.int"
	LitString = "CoreGo.Lit.string"
	LitRec    = "CoreGo.Lit.rec"

	BinOpType   = "CoreGo.BinOp"
	BinOpAdd    = "CoreGo.BinOp.add"
	BinOpSub    = "CoreGo.BinOp.sub"
	BinOpMul    = "CoreGo.BinOp.mul"
	BinOpAnd    = "CoreGo.BinOp.and"
	BinOpOr     = "CoreGo.BinOp.or"
	BinOpXor    = "CoreGo.BinOp.xor"
	BinOpEq     = "CoreGo.BinOp.eq"
	BinOpNe     = "CoreGo.BinOp.ne"
	BinOpLt     = "CoreGo.BinOp.lt"
	BinOpLe     = "CoreGo.BinOp.le"
	BinOpLogAnd = "CoreGo.BinOp.logAnd"
	BinOpLogOr  = "CoreGo.BinOp.logOr"
	BinOpOther  = "CoreGo.BinOp.other"
	BinOpRec    = "CoreGo.BinOp.rec"

	UnOpType   = "CoreGo.UnOp"
	UnOpNeg    = "CoreGo.UnOp.neg"
	UnOpNot    = "CoreGo.UnOp.not"
	UnOpBitNot = "CoreGo.UnOp.bitNot"
	UnOpDeref  = "CoreGo.UnOp.deref"
	UnOpAddr   = "CoreGo.UnOp.addr"
	UnOpOther  = "CoreGo.UnOp.other"
	UnOpRec    = "CoreGo.UnOp.rec"

	CallKindType    = "CoreGo.CallKind"
	CallDirect      = "CoreGo.CallKind.direct"
	CallClosure     = "CoreGo.CallKind.closure"
	CallInterface   = "CoreGo.CallKind.interface"
	CallMutexLock   = "CoreGo.CallKind.mutexLock"
	CallMutexUnlock = "CoreGo.CallKind.mutexUnlock"
	CallAtomic      = "CoreGo.CallKind.atomic"
	CallBuiltin     = "CoreGo.CallKind.builtin"

	AtomicOpType = "CoreGo.AtomicOp"
	AtomicLoad   = "CoreGo.AtomicOp.load"
	AtomicStore  = "CoreGo.AtomicOp.store"
	AtomicAdd    = "CoreGo.AtomicOp.add"
	AtomicSwap   = "CoreGo.AtomicOp.swap"
	AtomicCAS    = "CoreGo.AtomicOp.cas"
	AtomicOther  = "CoreGo.AtomicOp.other"

	ExprType     = "CoreGo.Expr"
	ExprInvalid  = "CoreGo.Expr.invalid"
	ExprIdent    = "CoreGo.Expr.ident"
	ExprLit      = "CoreGo.Expr.lit"
	ExprNil      = "CoreGo.Expr.nil"
	ExprBinary   = "CoreGo.Expr.binary"
	ExprUnary    = "CoreGo.Expr.unary"
	ExprCall     = "CoreGo.Expr.call"
	ExprSelector = "CoreGo.Expr.selector"
	ExprIndex    = "CoreGo.Expr.index"
	ExprConv     = "CoreGo.Expr.conv"
	ExprMakeChan = "CoreGo.Expr.makeChan"
	ExprClosure  = "CoreGo.Expr.closure"
	ExprRecv     = "CoreGo.Expr.recv"
	ExprRecover  = "CoreGo.Expr.recover"
	ExprPanic    = "CoreGo.Expr.panic"
	ExprClose    = "CoreGo.Expr.close"
	ExprOther    = "CoreGo.Expr.other"
	ExprRec      = "CoreGo.Expr.rec"

	CommOpType  = "CoreGo.CommOp"
	CommDefault = "CoreGo.CommOp.default"
	CommSend    = "CoreGo.CommOp.send"
	CommRecv    = "CoreGo.CommOp.recv"

	StmtType        = "CoreGo.Stmt"
	StmtSkip        = "CoreGo.Stmt.skip"
	StmtDecl        = "CoreGo.Stmt.decl"
	StmtAssign      = "CoreGo.Stmt.assign"
	StmtExpr        = "CoreGo.Stmt.expr"
	StmtSeq         = "CoreGo.Stmt.seq"
	StmtIf          = "CoreGo.Stmt.if"
	StmtFor         = "CoreGo.Stmt.for"
	StmtSelect      = "CoreGo.Stmt.select"
	StmtReturn      = "CoreGo.Stmt.return"
	StmtSend        = "CoreGo.Stmt.send"
	StmtClose       = "CoreGo.Stmt.close"
	StmtGo          = "CoreGo.Stmt.go"
	StmtDefer       = "CoreGo.Stmt.defer"
	StmtPanic       = "CoreGo.Stmt.panic"
	StmtLock        = "CoreGo.Stmt.lock"
	StmtUnlock      = "CoreGo.Stmt.unlock"
	StmtAtomicStore = "CoreGo.Stmt.atomicStore"
	StmtAtomicLoad  = "CoreGo.Stmt.atomicLoad"
	StmtAtomicAdd   = "CoreGo.Stmt.atomicAdd"
	StmtAtomicCAS   = "CoreGo.Stmt.atomicCAS"
	StmtLabel       = "CoreGo.Stmt.label"
	StmtBranch      = "CoreGo.Stmt.branch"
	StmtRec         = "CoreGo.Stmt.rec"

	FuncType    = "CoreGo.Func"
	FuncMk      = "CoreGo.Func.mk"
	GlobalType  = "CoreGo.Global"
	GlobalMk    = "CoreGo.Global.mk"
	ProgramType = "CoreGo.Program"
	ProgramMk   = "CoreGo.Program.mk"

	// Runtime values, state, and configurations.
	ValType    = "CoreGo.Val"
	ValUnit    = "CoreGo.Val.unit"
	ValBool    = "CoreGo.Val.bool"
	ValInt     = "CoreGo.Val.int"
	ValString  = "CoreGo.Val.string"
	ValPtr     = "CoreGo.Val.ptr"
	ValNil     = "CoreGo.Val.nil"
	ValChan    = "CoreGo.Val.chan"
	ValMutex   = "CoreGo.Val.mutex"
	ValClosure = "CoreGo.Val.closure"
	ValRec     = "CoreGo.Val.rec"
	ValEqb     = "CoreGo.Val.eqb"

	MutexStateType = "CoreGo.MutexState"
	MutexUnlocked  = "CoreGo.MutexState.unlocked"
	MutexLocked    = "CoreGo.MutexState.locked"

	ChanStateType   = "CoreGo.ChanState"
	ChanStateMk     = "CoreGo.ChanState.mk"
	ChanStateRec    = "CoreGo.ChanState.rec"
	ChanStateCap    = "CoreGo.ChanState.cap"
	ChanStateClosed = "CoreGo.ChanState.closed"
	ChanStateBuf    = "CoreGo.ChanState.buf"

	AccessKindType = "CoreGo.AccessKind"
	AccRead        = "CoreGo.AccessKind.read"
	AccWrite       = "CoreGo.AccessKind.write"
	AccAtomicRead  = "CoreGo.AccessKind.atomicRead"
	AccAtomicWrite = "CoreGo.AccessKind.atomicWrite"
	AccessKindRec  = "CoreGo.AccessKind.rec"
	AccIsPlain     = "CoreGo.AccessKind.isPlain"
	AccIsPlainWr   = "CoreGo.AccessKind.isPlainWrite"

	AccessType = "CoreGo.Access"
	AccessMk   = "CoreGo.Access.mk"
	AccessRec  = "CoreGo.Access.rec"
	AccessTid  = "CoreGo.Access.tid"
	AccessAddr = "CoreGo.Access.addr"
	AccessKind = "CoreGo.Access.kind"

	DeferFrameType = "CoreGo.DeferFrame"
	DeferFrameMk   = "CoreGo.DeferFrame.mk"

	PanicStateType = "CoreGo.PanicState"
	PanicNone      = "CoreGo.PanicState.none"
	PanicSome      = "CoreGo.PanicState.panicking"

	HeapType    = "CoreGo.Heap"
	HeapLookup  = "CoreGo.heapLookup"
	HeapWrite   = "CoreGo.heapWrite"
	MutexLookup = "CoreGo.mutexLookup"
	MutexWrite  = "CoreGo.mutexWrite"
	ChanLookup  = "CoreGo.chanLookup"
	ChanWrite   = "CoreGo.chanWrite"

	AccessConflict = "CoreGo.accessConflict"
	HasDataRace    = "CoreGo.hasDataRace"

	GlobalStateType   = "CoreGo.GlobalState"
	GlobalStateMk     = "CoreGo.GlobalState.mk"
	GlobalStateRec    = "CoreGo.GlobalState.rec"
	GlobalHeap        = "CoreGo.GlobalState.heap"
	GlobalMutexes     = "CoreGo.GlobalState.mutexes"
	GlobalChans       = "CoreGo.GlobalState.chans"
	GlobalPending     = "CoreGo.GlobalState.pending"
	GlobalNextAddr    = "CoreGo.GlobalState.nextAddr"
	GlobalWithHeap    = "CoreGo.GlobalState.withHeap"
	GlobalWithMutexes = "CoreGo.GlobalState.withMutexes"
	GlobalWithChans   = "CoreGo.GlobalState.withChans"
	GlobalWithPending = "CoreGo.GlobalState.withPending"

	LocalStateType  = "CoreGo.LocalState"
	LocalStateMk    = "CoreGo.LocalState.mk"
	LocalStateRec   = "CoreGo.LocalState.rec"
	LocalLocals     = "CoreGo.LocalState.locals"
	LocalDefers     = "CoreGo.LocalState.defers"
	LocalPanic      = "CoreGo.LocalState.panic"
	LocalWithLocals = "CoreGo.LocalState.withLocals"
	LocalWithDefers = "CoreGo.LocalState.withDefers"
	LocalWithPanic  = "CoreGo.LocalState.withPanic"

	ConfigType     = "CoreGo.Config"
	ConfigRunning  = "CoreGo.Config.running"
	ConfigUB       = "CoreGo.Config.ub"
	ConfigReturned = "CoreGo.Config.returned"
	ConfigPanicked = "CoreGo.Config.panicked"

	ThreadStateType = "CoreGo.ThreadState"
	ThreadStateMk   = "CoreGo.ThreadState.mk"
	ThreadStateRec  = "CoreGo.ThreadState.rec"

	SysStateType = "CoreGo.SysState"
	SysStateMk   = "CoreGo.SysState.mk"
	SysStateRec  = "CoreGo.SysState.rec"

	SysConfigType       = "CoreGo.SysConfig"
	SysConfigRunning    = "CoreGo.SysConfig.running"
	SysConfigUB         = "CoreGo.SysConfig.ub"
	SysConfigTerminated = "CoreGo.SysConfig.terminated"
	SysConfigRec        = "CoreGo.SysConfig.rec"

	// Evaluation and step relations.
	EvalBinOp    = "CoreGo.evalBinOp"
	EvalUnOp     = "CoreGo.evalUnOp"
	EvalExpr     = "CoreGo.evalExpr"
	EvalExprList = "CoreGo.evalExprList"

	Step                  = "CoreGo.Step"
	StepSeqLeft           = "CoreGo.Step.stepSeqLeft"
	StepSeqUB             = "CoreGo.Step.stepSeqUB"
	StepSeqSkip           = "CoreGo.Step.stepSeqSkip"
	StepAssignLocal       = "CoreGo.Step.stepAssignLocal"
	StepAssignGlobalRace  = "CoreGo.Step.stepAssignGlobalRace"
	StepAssignGlobalOK    = "CoreGo.Step.stepAssignGlobalOK"
	StepReadGlobalRace    = "CoreGo.Step.stepReadGlobalRace"
	StepIfTrue            = "CoreGo.Step.stepIfTrue"
	StepIfFalse           = "CoreGo.Step.stepIfFalse"
	StepForTrue           = "CoreGo.Step.stepForTrue"
	StepForFalse          = "CoreGo.Step.stepForFalse"
	StepForUncond         = "CoreGo.Step.stepForUncond"
	StepAtomicLoad        = "CoreGo.Step.stepAtomicLoad"
	StepAtomicStore       = "CoreGo.Step.stepAtomicStore"
	StepAtomicAdd         = "CoreGo.Step.stepAtomicAdd"
	StepAtomicCASOk       = "CoreGo.Step.stepAtomicCASOk"
	StepAtomicCASFail     = "CoreGo.Step.stepAtomicCASFail"
	StepMutexLock         = "CoreGo.Step.stepMutexLock"
	StepMutexUnlock       = "CoreGo.Step.stepMutexUnlock"
	StepMutexUnlockUB     = "CoreGo.Step.stepMutexUnlockUB"
	StepChanSend          = "CoreGo.Step.stepChanSend"
	StepChanSendClosedUB  = "CoreGo.Step.stepChanSendClosedUB"
	StepChanRecv          = "CoreGo.Step.stepChanRecv"
	StepChanRecvClosed    = "CoreGo.Step.stepChanRecvClosed"
	StepChanClose         = "CoreGo.Step.stepChanClose"
	StepChanCloseClosedUB = "CoreGo.Step.stepChanCloseClosedUB"
	StepSelectDefault     = "CoreGo.Step.stepSelectDefault"
	StepSelectSend        = "CoreGo.Step.stepSelectSend"
	StepSelectRecv        = "CoreGo.Step.stepSelectRecv"
	StepDeferPush         = "CoreGo.Step.stepDeferPush"
	StepReturnRunDefer    = "CoreGo.Step.stepReturnRunDefer"
	StepReturnDone        = "CoreGo.Step.stepReturnDone"
	StepPanic             = "CoreGo.Step.stepPanic"
	StepPanicRunDefer     = "CoreGo.Step.stepPanicRunDefer"
	StepPanicUncaught     = "CoreGo.Step.stepPanicUncaught"
	StepRecover           = "CoreGo.Step.stepRecover"

	SysStep          = "CoreGo.SysStep"
	SysStepThread    = "CoreGo.SysStep.thread"
	SysStepUB        = "CoreGo.SysStep.ub"
	SysStepSpawn     = "CoreGo.SysStep.spawn"
	SysStepDone      = "CoreGo.SysStep.done"
	SysStepTerminate = "CoreGo.SysStep.terminate"
)

// Register defines the Core Go operational and trace semantics purely via
// inductive types and transparent definitions inside env. Zero logic axioms
// are registered.
func Register(env *kernel.Env) error {
	if env == nil {
		return fmt.Errorf("opsem: nil kernel environment")
	}
	steps := []func(*kernel.Env) error{
		registerFoundations,
		registerBitVecs,
		registerCoreIRSyntax,
		registerRuntimeState,
		registerEvalAndOps,
		registerStepRelations,
		registerTraceSemantics,
	}
	for _, fn := range steps {
		if err := fn(env); err != nil {
			return err
		}
	}
	return nil
}

// Local de Bruijn term construction helpers.
var (
	tProp = kernel.Prop()
	tType = kernel.Type(kernel.Zero()) // Type 0 = Sort(1)
	lZero = kernel.Zero()
	lOne  = kernel.Succ(kernel.Zero())
)

func kApps(fn kernel.Term, args ...kernel.Term) kernel.Term {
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

func kConst(name string, lvls ...kernel.Level) kernel.Term {
	return kernel.Const(name, lvls...)
}

func kVar(i int) kernel.Term { return kernel.Var(i) }
func kPi(name string, ty, body kernel.Term) kernel.Term {
	return kernel.Pi(name, ty, body)
}
func kLam(name string, ty, body kernel.Term) kernel.Term {
	return kernel.Lam(name, ty, body)
}

func kEq(lvl kernel.Level, ty, a, b kernel.Term) kernel.Term {
	return kApps(kConst("Eq", lvl), ty, a, b)
}

func kOpt(ty kernel.Term) kernel.Term     { return kernel.App(kConst(OptionType), ty) }
func kNone(ty kernel.Term) kernel.Term    { return kernel.App(kConst(OptionNone), ty) }
func kSome(ty, v kernel.Term) kernel.Term { return kApps(kConst(OptionSome), ty, v) }
func kProd(a, b kernel.Term) kernel.Term  { return kApps(kConst(ProdType), a, b) }
func kPair(a, b, x, y kernel.Term) kernel.Term {
	return kApps(kConst(ProdMk), a, b, x, y)
}
func kList(ty kernel.Term) kernel.Term       { return kernel.App(kConst(ListType), ty) }
func kNil(ty kernel.Term) kernel.Term        { return kernel.App(kConst(ListNil), ty) }
func kCons(ty, h, t kernel.Term) kernel.Term { return kApps(kConst(ListCons), ty, h, t) }
func kBool(b bool) kernel.Term {
	if b {
		return kConst(BoolTrue)
	}
	return kConst(BoolFalse)
}
func kNat(n int) kernel.Term {
	cur := kConst(NatZero)
	for i := 0; i < n; i++ {
		cur = kernel.App(kConst(NatSucc), cur)
	}
	return cur
}

func kIfBool(resTy, cond, thenVal, elseVal kernel.Term) kernel.Term {
	return kApps(kConst(BoolRec, lOne),
		kLam("_", kConst(BoolType), resTy),
		elseVal,
		thenVal,
		cond,
	)
}

func registerFoundations(env *kernel.Env) error {
	// True : Prop
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: TrueType,
		Type: tProp,
		Ctors: []kernel.CtorDecl{
			{Name: TrueIntro, Type: kConst(TrueType)},
		},
	}); err != nil {
		return err
	}
	// False : Prop
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: FalseType,
		Type: tProp,
	}); err != nil {
		return err
	}
	// Not : Prop -> Prop := fun P => P -> False
	if err := env.AddDef(Not, kArrows(tProp, tProp), kLam("P", tProp, kernel.Arrow(kVar(0), kConst(FalseType))), nil); err != nil {
		return err
	}
	// And : Prop -> Prop -> Prop
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      And,
		NumParams: 2,
		Type:      kArrows(tProp, tProp, tProp),
		Ctors: []kernel.CtorDecl{
			{
				Name: AndIntro,
				Type: kPi("A", tProp, kPi("B", tProp,
					kernel.Arrow(kVar(1), kernel.Arrow(kVar(0), kApps(kConst(And), kVar(1), kVar(0)))),
				)),
			},
		},
	}); err != nil {
		return err
	}
	// Or : Prop -> Prop -> Prop
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      Or,
		NumParams: 2,
		Type:      kArrows(tProp, tProp, tProp),
		Ctors: []kernel.CtorDecl{
			{
				Name: OrInl,
				Type: kPi("A", tProp, kPi("B", tProp,
					kernel.Arrow(kVar(1), kApps(kConst(Or), kVar(1), kVar(0))),
				)),
			},
			{
				Name: OrInr,
				Type: kPi("A", tProp, kPi("B", tProp,
					kernel.Arrow(kVar(0), kApps(kConst(Or), kVar(1), kVar(0))),
				)),
			},
		},
	}); err != nil {
		return err
	}
	// Iff : Prop -> Prop -> Prop
	if err := env.AddDef(Iff, kArrows(tProp, tProp, tProp),
		kLam("A", tProp, kLam("B", tProp,
			kApps(kConst(And), kernel.Arrow(kVar(1), kVar(0)), kernel.Arrow(kVar(0), kVar(1))),
		)), nil); err != nil {
		return err
	}
	// Ne.{u} : (α : Sort u) -> α -> α -> Prop
	u := kernel.Param("u")
	if err := env.AddDef(Ne,
		kPi("α", kernel.Sort(u), kernel.Arrow(kVar(0), kernel.Arrow(kVar(0), tProp))),
		kLam("α", kernel.Sort(u), kLam("a", kVar(0), kLam("b", kVar(1),
			kernel.App(kConst(Not), kEq(u, kVar(2), kVar(1), kVar(0))),
		))),
		[]string{"u"},
	); err != nil {
		return err
	}
	// Exists.{u} : (α : Sort u) -> (P : α -> Prop) -> Prop
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:        Exists,
		LevelParams: []string{"u"},
		NumParams:   2,
		Type:        kPi("α", kernel.Sort(u), kPi("P", kernel.Arrow(kVar(0), tProp), tProp)),
		Ctors: []kernel.CtorDecl{
			{
				Name: ExistsMk,
				Type: kPi("α", kernel.Sort(u),
					kPi("P", kernel.Arrow(kVar(0), tProp),
						kPi("w", kVar(1),
							kernel.Arrow(
								kernel.App(kVar(1), kVar(0)),
								kApps(kConst(Exists, u), kVar(2), kVar(1)),
							),
						),
					),
				),
			},
		},
	}); err != nil {
		return err
	}

	// Unit : Type 0
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: UnitType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: UnitVal, Type: kConst(UnitType)},
		},
	}); err != nil {
		return err
	}

	// Bool : Type 0
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: BoolType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: BoolFalse, Type: kConst(BoolType)},
			{Name: BoolTrue, Type: kConst(BoolType)},
		},
	}); err != nil {
		return err
	}
	boolTy := kConst(BoolType)
	// Bool.not
	if err := env.AddDef(BoolNot, kArrows(boolTy, boolTy),
		kLam("b", boolTy, kIfBool(boolTy, kVar(0), kConst(BoolFalse), kConst(BoolTrue))), nil); err != nil {
		return err
	}
	// Bool.and
	if err := env.AddDef(BoolAnd, kArrows(boolTy, boolTy, boolTy),
		kLam("a", boolTy, kLam("b", boolTy, kIfBool(boolTy, kVar(1), kVar(0), kConst(BoolFalse)))), nil); err != nil {
		return err
	}
	// Bool.or
	if err := env.AddDef(BoolOr, kArrows(boolTy, boolTy, boolTy),
		kLam("a", boolTy, kLam("b", boolTy, kIfBool(boolTy, kVar(1), kConst(BoolTrue), kVar(0)))), nil); err != nil {
		return err
	}
	// Bool.xor
	if err := env.AddDef(BoolXor, kArrows(boolTy, boolTy, boolTy),
		kLam("a", boolTy, kLam("b", boolTy, kIfBool(boolTy, kVar(1), kernel.App(kConst(BoolNot), kVar(0)), kVar(0)))), nil); err != nil {
		return err
	}
	// Bool.eqb
	if err := env.AddDef(BoolEqb, kArrows(boolTy, boolTy, boolTy),
		kLam("a", boolTy, kLam("b", boolTy, kIfBool(boolTy, kVar(1), kVar(0), kernel.App(kConst(BoolNot), kVar(0))))), nil); err != nil {
		return err
	}

	// Nat : Type 0
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: NatType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: NatZero, Type: kConst(NatType)},
			{Name: NatSucc, Type: kArrows(kConst(NatType), kConst(NatType))},
		},
	}); err != nil {
		return err
	}
	natTy := kConst(NatType)
	// Nat.pred
	if err := env.AddDef(NatPred, kArrows(natTy, natTy),
		kLam("n", natTy, kApps(kConst(NatRec, lOne),
			kLam("_", natTy, natTy),
			kConst(NatZero),
			kLam("k", natTy, kLam("_", natTy, kVar(1))),
			kVar(0),
		)), nil); err != nil {
		return err
	}
	// Nat.isZero
	if err := env.AddDef(NatIsZero, kArrows(natTy, boolTy),
		kLam("n", natTy, kApps(kConst(NatRec, lOne),
			kLam("_", natTy, boolTy),
			kConst(BoolTrue),
			kLam("_", natTy, kLam("_", boolTy, kConst(BoolFalse))),
			kVar(0),
		)), nil); err != nil {
		return err
	}
	// Nat.add n m
	if err := env.AddDef(NatAdd, kArrows(natTy, natTy, natTy),
		kLam("n", natTy, kLam("m", natTy, kApps(kConst(NatRec, lOne),
			kLam("_", natTy, natTy),
			kVar(0),
			kLam("_", natTy, kLam("ih", natTy, kernel.App(kConst(NatSucc), kVar(0)))),
			kVar(1),
		))), nil); err != nil {
		return err
	}
	// Nat.sub n m
	if err := env.AddDef(NatSub, kArrows(natTy, natTy, natTy),
		kLam("n", natTy, kLam("m", natTy, kApps(kConst(NatRec, lOne),
			kLam("_", natTy, natTy),
			kVar(1),
			kLam("_", natTy, kLam("ih", natTy, kernel.App(kConst(NatPred), kVar(0)))),
			kVar(0),
		))), nil); err != nil {
		return err
	}
	// Nat.beq n m
	if err := env.AddDef(NatBeq, kArrows(natTy, natTy, boolTy),
		kLam("n", natTy, kApps(kConst(NatRec, lOne),
			kLam("_", natTy, kArrows(natTy, boolTy)),
			kConst(NatIsZero),
			kLam("_", natTy, kLam("ih", kArrows(natTy, boolTy),
				kLam("m", natTy, kApps(kConst(NatRec, lOne),
					kLam("_", natTy, boolTy),
					kConst(BoolFalse),
					kLam("m'", natTy, kLam("_", boolTy, kernel.App(kVar(3), kVar(1)))),
					kVar(0),
				)),
			)),
			kVar(0),
		)), nil); err != nil {
		return err
	}
	// Nat.le : Nat -> Nat -> Prop
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      NatLe,
		NumParams: 1,
		Type:      kArrows(natTy, natTy, tProp),
		Ctors: []kernel.CtorDecl{
			{
				Name: NatLeRefl,
				Type: kPi("n", natTy, kApps(kConst(NatLe), kVar(0), kVar(0))),
			},
			{
				Name: NatLeStep,
				Type: kPi("n", natTy, kPi("m", natTy,
					kernel.Arrow(
						kApps(kConst(NatLe), kVar(1), kVar(0)),
						kApps(kConst(NatLe), kVar(1), kernel.App(kConst(NatSucc), kVar(0))),
					),
				)),
			},
		},
	}); err != nil {
		return err
	}
	// Nat.lt n m := Nat.le (Nat.succ n) m
	if err := env.AddDef(NatLt, kArrows(natTy, natTy, tProp),
		kLam("n", natTy, kLam("m", natTy,
			kApps(kConst(NatLe), kernel.App(kConst(NatSucc), kVar(1)), kVar(0)),
		)), nil); err != nil {
		return err
	}
	// Nat.leb n m := Nat.isZero (Nat.sub n m)
	if err := env.AddDef(NatLeb, kArrows(natTy, natTy, boolTy),
		kLam("n", natTy, kLam("m", natTy,
			kernel.App(kConst(NatIsZero), kApps(kConst(NatSub), kVar(1), kVar(0))),
		)), nil); err != nil {
		return err
	}
	// Nat.ltb n m := Nat.leb (Nat.succ n) m
	if err := env.AddDef(NatLtb, kArrows(natTy, natTy, boolTy),
		kLam("n", natTy, kLam("m", natTy,
			kApps(kConst(NatLeb), kernel.App(kConst(NatSucc), kVar(1)), kVar(0)),
		)), nil); err != nil {
		return err
	}
	// Nat.le.zero : (k : Nat) -> Nat.le 0 k
	if err := env.AddDef(NatLeZero,
		kPi("k", natTy, kApps(kConst(NatLe), kConst(NatZero), kVar(0))),
		kLam("k", natTy, kApps(kConst(NatRec, lZero),
			kLam("x", natTy, kApps(kConst(NatLe), kConst(NatZero), kVar(0))),
			kernel.App(kConst(NatLeRefl), kConst(NatZero)),
			kLam("m", natTy, kLam("ih", kApps(kConst(NatLe), kConst(NatZero), kVar(0)),
				kApps(kConst(NatLeStep), kConst(NatZero), kVar(1), kVar(0)),
			)),
			kVar(0),
		)), nil); err != nil {
		return err
	}
	// Nat.le.succBoth : (n m : Nat) -> Nat.le n m -> Nat.le (succ n) (succ m)
	if err := env.AddDef(NatLeSuccBoth,
		kPi("n", natTy, kPi("m", natTy,
			kernel.Arrow(
				kApps(kConst(NatLe), kVar(1), kVar(0)),
				kApps(kConst(NatLe), kernel.App(kConst(NatSucc), kVar(1)), kernel.App(kConst(NatSucc), kVar(0))),
			),
		)),
		kLam("n", natTy, kLam("m", natTy, kLam("h", kApps(kConst(NatLe), kVar(1), kVar(0)),
			kApps(kConst(NatLeRec),
				kVar(2), // param n
				kLam("x", natTy, kLam("_", kApps(kConst(NatLe), kVar(3), kVar(0)),
					kApps(kConst(NatLe), kernel.App(kConst(NatSucc), kVar(4)), kernel.App(kConst(NatSucc), kVar(1))),
				)),
				kernel.App(kConst(NatLeRefl), kernel.App(kConst(NatSucc), kVar(2))),
				kLam("x", natTy, kLam("_hx", kApps(kConst(NatLe), kVar(3), kVar(0)),
					kLam("ih", kApps(kConst(NatLe), kernel.App(kConst(NatSucc), kVar(4)), kernel.App(kConst(NatSucc), kVar(1))),
						kApps(kConst(NatLeStep),
							kernel.App(kConst(NatSucc), kVar(5)),
							kernel.App(kConst(NatSucc), kVar(2)),
							kVar(0),
						),
					),
				)),
				kVar(1),
				kVar(0),
			),
		))), nil); err != nil {
		return err
	}
	// Nat.le.addLeft : (i k : Nat) -> Nat.le k (Nat.add i k)
	if err := env.AddDef(NatLeAddLeft,
		kPi("i", natTy, kPi("k", natTy, kApps(kConst(NatLe), kVar(0), kApps(kConst(NatAdd), kVar(1), kVar(0))))),
		kLam("i", natTy, kLam("k", natTy, kApps(kConst(NatRec, lZero),
			kLam("x", natTy, kApps(kConst(NatLe), kVar(1), kApps(kConst(NatAdd), kVar(0), kVar(1)))),
			kernel.App(kConst(NatLeRefl), kVar(0)),
			kLam("x", natTy, kLam("ih", kApps(kConst(NatLe), kVar(1), kApps(kConst(NatAdd), kVar(0), kVar(1))),
				kApps(kConst(NatLeStep), kVar(2), kApps(kConst(NatAdd), kVar(1), kVar(2)), kVar(0)),
			)),
			kVar(1),
		))), nil); err != nil {
		return err
	}
	// Nat.le.addRight : (i k : Nat) -> Nat.le i (Nat.add i k)
	if err := env.AddDef(NatLeAddRight,
		kPi("i", natTy, kPi("k", natTy, kApps(kConst(NatLe), kVar(1), kApps(kConst(NatAdd), kVar(1), kVar(0))))),
		kLam("i", natTy, kLam("k", natTy, kApps(kConst(NatRec, lZero),
			kLam("x", natTy, kApps(kConst(NatLe), kVar(0), kApps(kConst(NatAdd), kVar(0), kVar(1)))),
			kernel.App(kConst(NatLeZero), kVar(0)),
			kLam("x", natTy, kLam("ih", kApps(kConst(NatLe), kVar(0), kApps(kConst(NatAdd), kVar(0), kVar(1))),
				kApps(kConst(NatLeSuccBoth), kVar(1), kApps(kConst(NatAdd), kVar(1), kVar(2)), kVar(0)),
			)),
			kVar(1),
		))), nil); err != nil {
		return err
	}

	// Option : Type 0 -> Type 0
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      OptionType,
		NumParams: 1,
		Type:      kArrows(tType, tType),
		Ctors: []kernel.CtorDecl{
			{
				Name: OptionNone,
				Type: kPi("A", tType, kernel.App(kConst(OptionType), kVar(0))),
			},
			{
				Name: OptionSome,
				Type: kPi("A", tType, kernel.Arrow(kVar(0), kernel.App(kConst(OptionType), kVar(0)))),
			},
		},
	}); err != nil {
		return err
	}

	// Prod : Type 0 -> Type 0 -> Type 0
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      ProdType,
		NumParams: 2,
		Type:      kArrows(tType, tType, tType),
		Ctors: []kernel.CtorDecl{
			{
				Name: ProdMk,
				Type: kPi("A", tType, kPi("B", tType,
					kernel.Arrow(kVar(1), kernel.Arrow(kVar(0), kApps(kConst(ProdType), kVar(1), kVar(0)))),
				)),
			},
		},
	}); err != nil {
		return err
	}
	if err := env.AddDef(ProdFst,
		kPi("A", tType, kPi("B", tType, kernel.Arrow(kProd(kVar(1), kVar(0)), kVar(1)))),
		kLam("A", tType, kLam("B", tType, kLam("p", kProd(kVar(1), kVar(0)),
			kApps(kConst(ProdRec, lOne),
				kVar(2), kVar(1),
				kLam("_", kProd(kVar(2), kVar(1)), kVar(3)),
				kLam("x", kVar(2), kLam("y", kVar(2), kVar(1))),
				kVar(0),
			),
		))), nil); err != nil {
		return err
	}
	if err := env.AddDef(ProdSnd,
		kPi("A", tType, kPi("B", tType, kernel.Arrow(kProd(kVar(1), kVar(0)), kVar(0)))),
		kLam("A", tType, kLam("B", tType, kLam("p", kProd(kVar(1), kVar(0)),
			kApps(kConst(ProdRec, lOne),
				kVar(2), kVar(1),
				kLam("_", kProd(kVar(2), kVar(1)), kVar(2)),
				kLam("x", kVar(2), kLam("y", kVar(2), kVar(0))),
				kVar(0),
			),
		))), nil); err != nil {
		return err
	}

	// List : Type 0 -> Type 0
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      ListType,
		NumParams: 1,
		Type:      kArrows(tType, tType),
		Ctors: []kernel.CtorDecl{
			{
				Name: ListNil,
				Type: kPi("A", tType, kList(kVar(0))),
			},
			{
				Name: ListCons,
				Type: kPi("A", tType, kernel.Arrow(kVar(0), kernel.Arrow(kList(kVar(0)), kList(kVar(0))))),
			},
		},
	}); err != nil {
		return err
	}
	// List.append
	if err := env.AddDef(ListAppend,
		kPi("A", tType, kArrows(kList(kVar(0)), kList(kVar(0)), kList(kVar(0)))),
		kLam("A", tType, kLam("xs", kList(kVar(0)), kLam("ys", kList(kVar(1)),
			kApps(kConst(ListRec, lOne),
				kVar(2),
				kLam("_", kList(kVar(2)), kList(kVar(3))),
				kVar(0),
				kLam("h", kVar(2), kLam("t", kList(kVar(3)), kLam("ih", kList(kVar(4)),
					kCons(kVar(5), kVar(2), kVar(0)),
				))),
				kVar(1),
			),
		))), nil); err != nil {
		return err
	}
	// List.length
	if err := env.AddDef(ListLength,
		kPi("A", tType, kArrows(kList(kVar(0)), natTy)),
		kLam("A", tType, kLam("xs", kList(kVar(0)),
			kApps(kConst(ListRec, lOne),
				kVar(1),
				kLam("_", kList(kVar(1)), natTy),
				kConst(NatZero),
				kLam("h", kVar(1), kLam("t", kList(kVar(2)), kLam("ih", natTy,
					kernel.App(kConst(NatSucc), kVar(0)),
				))),
				kVar(0),
			),
		)), nil); err != nil {
		return err
	}
	return nil
}

func registerBitVecs(env *kernel.Env) error {
	boolTy := kConst(BoolType)
	natTy := kConst(NatType)
	bitListTy := kList(boolTy)

	// CoreGo.BitWidth : Type 0
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: BitWidthType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: BitWidthW8, Type: kConst(BitWidthType)},
			{Name: BitWidthW16, Type: kConst(BitWidthType)},
			{Name: BitWidthW32, Type: kConst(BitWidthType)},
			{Name: BitWidthW64, Type: kConst(BitWidthType)},
		},
	}); err != nil {
		return err
	}
	bwTy := kConst(BitWidthType)
	// CoreGo.BitWidth.toNat
	if err := env.AddDef(BitWidthToNat, kArrows(bwTy, natTy),
		kLam("w", bwTy, kApps(kConst(BitWidthRec, lOne),
			kLam("_", bwTy, natTy),
			kNat(8), kNat(16), kNat(32), kNat(64),
			kVar(0),
		)), nil); err != nil {
		return err
	}
	// CoreGo.BitWidth.eqb
	if err := env.AddDef(BitWidthEqb, kArrows(bwTy, bwTy, boolTy),
		kLam("a", bwTy, kLam("b", bwTy,
			kApps(kConst(NatBeq),
				kernel.App(kConst(BitWidthToNat), kVar(1)),
				kernel.App(kConst(BitWidthToNat), kVar(0)),
			),
		)), nil); err != nil {
		return err
	}

	// CoreGo.BitVec : Type 0 := mk (width : BitWidth) (bits : List Bool)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: BitVecType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: BitVecMk, Type: kArrows(bwTy, bitListTy, kConst(BitVecType))},
		},
	}); err != nil {
		return err
	}
	bvTy := kConst(BitVecType)
	if err := env.AddDef(BitVecWidth, kArrows(bvTy, bwTy),
		kLam("bv", bvTy, kApps(kConst(BitVecRec, lOne),
			kLam("_", bvTy, bwTy),
			kLam("w", bwTy, kLam("bs", bitListTy, kVar(1))),
			kVar(0),
		)), nil); err != nil {
		return err
	}
	if err := env.AddDef(BitVecBits, kArrows(bvTy, bitListTy),
		kLam("bv", bvTy, kApps(kConst(BitVecRec, lOne),
			kLam("_", bvTy, bitListTy),
			kLam("w", bwTy, kLam("bs", bitListTy, kVar(0))),
			kVar(0),
		)), nil); err != nil {
		return err
	}

	// Helper: full-adder sum = x ^ y ^ c, carry = (x & y) | (c & (x ^ y)).
	fullSum := func(x, y, c kernel.Term) kernel.Term {
		return kApps(kConst(BoolXor), kApps(kConst(BoolXor), x, y), c)
	}
	fullCarry := func(x, y, c kernel.Term) kernel.Term {
		xy := kApps(kConst(BoolAnd), x, y)
		cx := kApps(kConst(BoolAnd), c, kApps(kConst(BoolXor), x, y))
		return kApps(kConst(BoolOr), xy, cx)
	}

	// CoreGo.bitsAddCarry : List Bool -> Bool -> List Bool -> List Bool
	// Stops at end of first list so output length always matches width (modulo 2^w).
	if err := env.AddDef(BitsAddCarry, kArrows(bitListTy, boolTy, bitListTy, bitListTy),
		kLam("a", bitListTy, kApps(kConst(ListRec, lOne),
			boolTy,
			kLam("_", bitListTy, kArrows(boolTy, bitListTy, bitListTy)),
			kLam("_c", boolTy, kLam("_b", bitListTy, kNil(boolTy))),
			kLam("x", boolTy, kLam("xs", bitListTy,
				kLam("ih", kArrows(boolTy, bitListTy, bitListTy),
					kLam("carry", boolTy, kLam("b", bitListTy,
						kApps(kConst(ListRec, lOne),
							boolTy,
							kLam("_", bitListTy, bitListTy),
							kCons(boolTy,
								fullSum(kVar(4), kConst(BoolFalse), kVar(1)),
								kApps(kVar(2), fullCarry(kVar(4), kConst(BoolFalse), kVar(1)), kNil(boolTy)),
							),
							kLam("y", boolTy, kLam("ys", bitListTy, kLam("_ihb", bitListTy,
								kCons(boolTy,
									fullSum(kVar(7), kVar(2), kVar(4)),
									kApps(kVar(5), fullCarry(kVar(7), kVar(2), kVar(4)), kVar(1)),
								),
							))),
							kVar(0),
						),
					)),
				),
			)),
			kVar(0),
		)), nil); err != nil {
		return err
	}

	// CoreGo.bitsNot : List Bool -> List Bool
	if err := env.AddDef(BitsNot, kArrows(bitListTy, bitListTy),
		kLam("a", bitListTy, kApps(kConst(ListRec, lOne),
			boolTy,
			kLam("_", bitListTy, bitListTy),
			kNil(boolTy),
			kLam("x", boolTy, kLam("xs", bitListTy, kLam("ih", bitListTy,
				kCons(boolTy, kernel.App(kConst(BoolNot), kVar(2)), kVar(0)),
			))),
			kVar(0),
		)), nil); err != nil {
		return err
	}

	// Helper to register bitwise zip operations (truncating/zero-extending to len(a)).
	mkBitwiseBin := func(name, opConst string) error {
		return env.AddDef(name, kArrows(bitListTy, bitListTy, bitListTy),
			kLam("a", bitListTy, kApps(kConst(ListRec, lOne),
				boolTy,
				kLam("_", bitListTy, kArrows(bitListTy, bitListTy)),
				kLam("_b", bitListTy, kNil(boolTy)),
				kLam("x", boolTy, kLam("xs", bitListTy,
					kLam("ih", kArrows(bitListTy, bitListTy),
						kLam("b", bitListTy,
							kApps(kConst(ListRec, lOne),
								boolTy,
								kLam("_", bitListTy, bitListTy),
								kCons(boolTy, kApps(kConst(opConst), kVar(3), kConst(BoolFalse)), kernel.App(kVar(1), kNil(boolTy))),
								kLam("y", boolTy, kLam("ys", bitListTy, kLam("_ihb", bitListTy,
									kCons(boolTy, kApps(kConst(opConst), kVar(6), kVar(2)), kernel.App(kVar(4), kVar(1))),
								))),
								kVar(0),
							),
						),
					),
				)),
				kVar(0),
			)), nil)
	}
	if err := mkBitwiseBin(BitsAnd, BoolAnd); err != nil {
		return err
	}
	if err := mkBitwiseBin(BitsOr, BoolOr); err != nil {
		return err
	}
	if err := mkBitwiseBin(BitsXor, BoolXor); err != nil {
		return err
	}

	// CoreGo.bitsNeg a := bitsAddCarry (bitsNot a) true nil (two's complement ~a + 1)
	if err := env.AddDef(BitsNeg, kArrows(bitListTy, bitListTy),
		kLam("a", bitListTy,
			kApps(kConst(BitsAddCarry), kernel.App(kConst(BitsNot), kVar(0)), kConst(BoolTrue), kNil(boolTy)),
		), nil); err != nil {
		return err
	}
	// CoreGo.bitsSub a b := bitsAddCarry a false (bitsNeg b)
	if err := env.AddDef(BitsSub, kArrows(bitListTy, bitListTy, bitListTy),
		kLam("a", bitListTy, kLam("b", bitListTy,
			kApps(kConst(BitsAddCarry), kVar(1), kConst(BoolFalse), kernel.App(kConst(BitsNeg), kVar(0))),
		)), nil); err != nil {
		return err
	}
	// CoreGo.bitsMul a b (shift-and-add truncated to len(a)):
	// mulRec a b = match b with nil => zeros(len(a)) | y::ys => let rest = cons false (mulRec a ys) in if y then bitsAddCarry a false rest else rest
	// Simpler equivalent: bitsAddCarry a false (cons false ...) truncated via bitsAddCarry with a as outer mask!
	// Even cleaner: bitsAddCarry (if y then a else allZeros) false (cons false ih) — no separate mask needed!
	if err := env.AddDef(BitsMul, kArrows(bitListTy, bitListTy, bitListTy),
		kLam("a", bitListTy, kLam("b", bitListTy,
			kApps(kConst(ListRec, lOne),
				boolTy,
				kLam("_", bitListTy, bitListTy),
				kApps(kConst(BitsAnd), kVar(1), kNil(boolTy)),
				kLam("y", boolTy, kLam("ys", bitListTy, kLam("ih", bitListTy,
					kApps(kConst(BitsAddCarry),
						kIfBool(bitListTy, kVar(2), kVar(4), kApps(kConst(BitsAnd), kVar(4), kNil(boolTy))),
						kConst(BoolFalse),
						kCons(boolTy, kConst(BoolFalse), kVar(0)),
					),
				))),
				kVar(0),
			),
		)), nil); err != nil {
		return err
	}
	// CoreGo.bitsIsZero
	if err := env.AddDef(BitsIsZero, kArrows(bitListTy, boolTy),
		kLam("a", bitListTy, kApps(kConst(ListRec, lOne),
			boolTy,
			kLam("_", bitListTy, boolTy),
			kConst(BoolTrue),
			kLam("x", boolTy, kLam("xs", bitListTy, kLam("ih", boolTy,
				kApps(kConst(BoolAnd), kernel.App(kConst(BoolNot), kVar(2)), kVar(0)),
			))),
			kVar(0),
		)), nil); err != nil {
		return err
	}
	// CoreGo.bitsEqb
	if err := env.AddDef(BitsEqb, kArrows(bitListTy, bitListTy, boolTy),
		kLam("a", bitListTy, kApps(kConst(ListRec, lOne),
			boolTy,
			kLam("_", bitListTy, kArrows(bitListTy, boolTy)),
			kConst(BitsIsZero),
			kLam("x", boolTy, kLam("xs", bitListTy,
				kLam("ih", kArrows(bitListTy, boolTy),
					kLam("b", bitListTy,
						kApps(kConst(ListRec, lOne),
							boolTy,
							kLam("_", bitListTy, boolTy),
							kConst(BoolFalse),
							kLam("y", boolTy, kLam("ys", bitListTy, kLam("_ihb", boolTy,
								kApps(kConst(BoolAnd),
									kApps(kConst(BoolEqb), kVar(6), kVar(2)),
									kernel.App(kVar(4), kVar(1)),
								),
							))),
							kVar(0),
						),
					),
				),
			)),
			kVar(0),
		)), nil); err != nil {
		return err
	}

	// Lift bit-list operations to CoreGo.BitVec (preserving LHS width).
	mkBVBin := func(name string, fn kernel.Term) error {
		return env.AddDef(name, kArrows(bvTy, bvTy, bvTy),
			kLam("a", bvTy, kLam("b", bvTy,
				kApps(kConst(BitVecMk),
					kernel.App(kConst(BitVecWidth), kVar(1)),
					kApps(fn, kernel.App(kConst(BitVecBits), kVar(1)), kernel.App(kConst(BitVecBits), kVar(0))),
				),
			)), nil)
	}
	if err := mkBVBin(BVAdd, kLam("x", bitListTy, kLam("y", bitListTy, kApps(kConst(BitsAddCarry), kVar(1), kConst(BoolFalse), kVar(0))))); err != nil {
		return err
	}
	if err := mkBVBin(BVSub, kConst(BitsSub)); err != nil {
		return err
	}
	if err := mkBVBin(BVMul, kConst(BitsMul)); err != nil {
		return err
	}
	if err := mkBVBin(BVAnd, kConst(BitsAnd)); err != nil {
		return err
	}
	if err := mkBVBin(BVOr, kConst(BitsOr)); err != nil {
		return err
	}
	if err := mkBVBin(BVXor, kConst(BitsXor)); err != nil {
		return err
	}
	if err := env.AddDef(BVNot, kArrows(bvTy, bvTy),
		kLam("a", bvTy, kApps(kConst(BitVecMk),
			kernel.App(kConst(BitVecWidth), kVar(0)),
			kernel.App(kConst(BitsNot), kernel.App(kConst(BitVecBits), kVar(0))),
		)), nil); err != nil {
		return err
	}
	if err := env.AddDef(BVNeg, kArrows(bvTy, bvTy),
		kLam("a", bvTy, kApps(kConst(BitVecMk),
			kernel.App(kConst(BitVecWidth), kVar(0)),
			kernel.App(kConst(BitsNeg), kernel.App(kConst(BitVecBits), kVar(0))),
		)), nil); err != nil {
		return err
	}
	if err := env.AddDef(BVEqb, kArrows(bvTy, bvTy, boolTy),
		kLam("a", bvTy, kLam("b", bvTy,
			kApps(kConst(BoolAnd),
				kApps(kConst(BitWidthEqb), kernel.App(kConst(BitVecWidth), kVar(1)), kernel.App(kConst(BitVecWidth), kVar(0))),
				kApps(kConst(BitsEqb), kernel.App(kConst(BitVecBits), kVar(1)), kernel.App(kConst(BitVecBits), kVar(0))),
			),
		)), nil); err != nil {
		return err
	}
	return nil
}

func registerCoreIRSyntax(env *kernel.Env) error {
	natTy := kConst(NatType)
	boolTy := kConst(BoolType)
	bwTy := kConst(BitWidthType)
	bvTy := kConst(BitVecType)

	// ChanDir
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: ChanDirType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: ChanNone, Type: kConst(ChanDirType)},
			{Name: ChanRecv, Type: kConst(ChanDirType)},
			{Name: ChanSend, Type: kConst(ChanDirType)},
			{Name: ChanBoth, Type: kConst(ChanDirType)},
		},
	}); err != nil {
		return err
	}
	dirTy := kConst(ChanDirType)

	// CoreGo.Type
	tyTy := kConst(TypeType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: TypeType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: TypeInvalid, Type: tyTy},
			{Name: TypeBool, Type: tyTy},
			{Name: TypeInt, Type: kArrows(bwTy, boolTy, tyTy)},
			{Name: TypeString, Type: tyTy},
			{Name: TypeStruct, Type: kArrows(natTy, tyTy)},
			{Name: TypePtr, Type: kArrows(tyTy, tyTy)},
			{Name: TypeArray, Type: kArrows(natTy, tyTy, tyTy)},
			{Name: TypeSlice, Type: kArrows(tyTy, tyTy)},
			{Name: TypeFunc, Type: kArrows(natTy, tyTy)},
			{Name: TypeInterface, Type: kArrows(natTy, tyTy)},
			{Name: TypeChan, Type: kArrows(dirTy, tyTy, tyTy)},
			{Name: TypeMutex, Type: tyTy},
			{Name: TypeNamed, Type: kArrows(natTy, tyTy)},
		},
	}); err != nil {
		return err
	}

	// CoreGo.Lit
	litTy := kConst(LitType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: LitType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: LitBool, Type: kArrows(boolTy, litTy)},
			{Name: LitInt, Type: kArrows(bvTy, boolTy, litTy)},
			{Name: LitString, Type: kArrows(natTy, litTy)},
		},
	}); err != nil {
		return err
	}

	// CoreGo.BinOp
	binOpTy := kConst(BinOpType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: BinOpType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: BinOpAdd, Type: binOpTy},
			{Name: BinOpSub, Type: binOpTy},
			{Name: BinOpMul, Type: binOpTy},
			{Name: BinOpAnd, Type: binOpTy},
			{Name: BinOpOr, Type: binOpTy},
			{Name: BinOpXor, Type: binOpTy},
			{Name: BinOpEq, Type: binOpTy},
			{Name: BinOpNe, Type: binOpTy},
			{Name: BinOpLt, Type: binOpTy},
			{Name: BinOpLe, Type: binOpTy},
			{Name: BinOpLogAnd, Type: binOpTy},
			{Name: BinOpLogOr, Type: binOpTy},
			{Name: BinOpOther, Type: kArrows(natTy, binOpTy)},
		},
	}); err != nil {
		return err
	}

	// CoreGo.UnOp
	unOpTy := kConst(UnOpType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: UnOpType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: UnOpNeg, Type: unOpTy},
			{Name: UnOpNot, Type: unOpTy},
			{Name: UnOpBitNot, Type: unOpTy},
			{Name: UnOpDeref, Type: unOpTy},
			{Name: UnOpAddr, Type: unOpTy},
			{Name: UnOpOther, Type: kArrows(natTy, unOpTy)},
		},
	}); err != nil {
		return err
	}

	// CoreGo.CallKind
	ckTy := kConst(CallKindType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: CallKindType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: CallDirect, Type: ckTy},
			{Name: CallClosure, Type: ckTy},
			{Name: CallInterface, Type: ckTy},
			{Name: CallMutexLock, Type: ckTy},
			{Name: CallMutexUnlock, Type: ckTy},
			{Name: CallAtomic, Type: ckTy},
			{Name: CallBuiltin, Type: ckTy},
		},
	}); err != nil {
		return err
	}

	// CoreGo.AtomicOp
	aoTy := kConst(AtomicOpType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: AtomicOpType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: AtomicLoad, Type: aoTy},
			{Name: AtomicStore, Type: aoTy},
			{Name: AtomicAdd, Type: aoTy},
			{Name: AtomicSwap, Type: aoTy},
			{Name: AtomicCAS, Type: aoTy},
			{Name: AtomicOther, Type: kArrows(natTy, aoTy)},
		},
	}); err != nil {
		return err
	}

	// CoreGo.Expr
	exprTy := kConst(ExprType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: ExprType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: ExprInvalid, Type: exprTy},
			{Name: ExprIdent, Type: kArrows(natTy, tyTy, exprTy)},
			{Name: ExprLit, Type: kArrows(litTy, exprTy)},
			{Name: ExprNil, Type: kArrows(tyTy, exprTy)},
			{Name: ExprBinary, Type: kArrows(binOpTy, exprTy, exprTy, exprTy)},
			{Name: ExprUnary, Type: kArrows(unOpTy, exprTy, exprTy)},
			{Name: ExprCall, Type: kArrows(ckTy, natTy, aoTy, kList(exprTy), exprTy)},
			{Name: ExprSelector, Type: kArrows(exprTy, natTy, exprTy)},
			{Name: ExprIndex, Type: kArrows(exprTy, exprTy, exprTy)},
			{Name: ExprConv, Type: kArrows(tyTy, exprTy, exprTy)},
			{Name: ExprMakeChan, Type: kArrows(tyTy, natTy, exprTy)},
			{Name: ExprClosure, Type: kArrows(natTy, exprTy)},
			{Name: ExprRecv, Type: kArrows(exprTy, exprTy)},
			{Name: ExprRecover, Type: exprTy},
			{Name: ExprPanic, Type: kArrows(exprTy, exprTy)},
			{Name: ExprClose, Type: kArrows(exprTy, exprTy)},
			{Name: ExprOther, Type: kArrows(natTy, exprTy)},
		},
	}); err != nil {
		return err
	}

	// CoreGo.CommOp (for select arms)
	commTy := kConst(CommOpType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: CommOpType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: CommDefault, Type: commTy},
			{Name: CommSend, Type: kArrows(exprTy, exprTy, commTy)},
			{Name: CommRecv, Type: kArrows(exprTy, natTy, commTy)},
		},
	}); err != nil {
		return err
	}

	// CoreGo.Stmt
	stmtTy := kConst(StmtType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: StmtType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: StmtSkip, Type: stmtTy},
			{Name: StmtDecl, Type: kArrows(natTy, tyTy, kOpt(exprTy), stmtTy)},
			{Name: StmtAssign, Type: kArrows(exprTy, exprTy, stmtTy)},
			{Name: StmtExpr, Type: kArrows(exprTy, stmtTy)},
			{Name: StmtSeq, Type: kArrows(stmtTy, stmtTy, stmtTy)},
			{Name: StmtIf, Type: kArrows(exprTy, stmtTy, stmtTy, stmtTy)},
			{Name: StmtFor, Type: kArrows(kOpt(exprTy), stmtTy, stmtTy)},
			{Name: StmtSelect, Type: kArrows(kList(kProd(commTy, stmtTy)), stmtTy)},
			{Name: StmtReturn, Type: kArrows(kOpt(exprTy), stmtTy)},
			{Name: StmtSend, Type: kArrows(exprTy, exprTy, stmtTy)},
			{Name: StmtClose, Type: kArrows(exprTy, stmtTy)},
			{Name: StmtGo, Type: kArrows(natTy, kList(exprTy), stmtTy)},
			{Name: StmtDefer, Type: kArrows(natTy, kList(exprTy), stmtTy)},
			{Name: StmtPanic, Type: kArrows(exprTy, stmtTy)},
			{Name: StmtLock, Type: kArrows(exprTy, stmtTy)},
			{Name: StmtUnlock, Type: kArrows(exprTy, stmtTy)},
			{Name: StmtAtomicStore, Type: kArrows(natTy, exprTy, stmtTy)},
			{Name: StmtAtomicLoad, Type: kArrows(natTy, natTy, stmtTy)},
			{Name: StmtAtomicAdd, Type: kArrows(natTy, natTy, exprTy, stmtTy)},
			{Name: StmtAtomicCAS, Type: kArrows(natTy, natTy, exprTy, exprTy, stmtTy)},
			{Name: StmtLabel, Type: kArrows(natTy, stmtTy, stmtTy)},
			{Name: StmtBranch, Type: kArrows(natTy, stmtTy)},
		},
	}); err != nil {
		return err
	}

	// CoreGo.Func, CoreGo.Global, CoreGo.Program
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: FuncType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: FuncMk, Type: kArrows(natTy, kList(natTy), kList(natTy), boolTy, stmtTy, kConst(FuncType))},
		},
	}); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: GlobalType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: GlobalMk, Type: kArrows(natTy, tyTy, kOpt(litTy), kConst(GlobalType))},
		},
	}); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: ProgramType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: ProgramMk, Type: kArrows(natTy, kList(kConst(GlobalType)), kList(kConst(FuncType)), kConst(ProgramType))},
		},
	}); err != nil {
		return err
	}
	return nil
}

func registerAssocHelpers(env *kernel.Env, lookupName, writeName string, valTy kernel.Term) error {
	natTy := kConst(NatType)
	boolTy := kConst(BoolType)
	pairTy := kProd(natTy, valTy)
	mapTy := kList(pairTy)
	optValTy := kOpt(valTy)

	// lookup m k : Option Val
	if err := env.AddDef(lookupName, kArrows(mapTy, natTy, optValTy),
		kLam("m", mapTy, kApps(kConst(ListRec, lOne),
			pairTy,
			kLam("_", mapTy, kArrows(natTy, optValTy)),
			kLam("_k", natTy, kNone(valTy)),
			kLam("p", pairTy, kLam("rest", mapTy,
				kLam("ih", kArrows(natTy, optValTy),
					kLam("k", natTy,
						kIfBool(optValTy,
							kApps(kConst(NatBeq), kApps(kConst(ProdFst), natTy, valTy, kVar(3)), kVar(0)),
							kSome(valTy, kApps(kConst(ProdSnd), natTy, valTy, kVar(3))),
							kernel.App(kVar(1), kVar(0)),
						),
					),
				),
			)),
			kVar(0),
		)), nil); err != nil {
		return err
	}

	// write m k v : List (Prod Nat Val) — updates existing key or prepends.
	if err := env.AddDef(writeName, kArrows(mapTy, natTy, valTy, mapTy),
		kLam("m", mapTy, kApps(kConst(ListRec, lOne),
			pairTy,
			kLam("_", mapTy, kArrows(natTy, valTy, mapTy)),
			kLam("k", natTy, kLam("v", valTy, kCons(pairTy, kPair(natTy, valTy, kVar(1), kVar(0)), kNil(pairTy)))),
			kLam("p", pairTy, kLam("rest", mapTy,
				kLam("ih", kArrows(natTy, valTy, mapTy),
					kLam("k", natTy, kLam("v", valTy,
						kIfBool(mapTy,
							kApps(kConst(NatBeq), kApps(kConst(ProdFst), natTy, valTy, kVar(4)), kVar(1)),
							kCons(pairTy, kPair(natTy, valTy, kVar(1), kVar(0)), kVar(3)),
							kCons(pairTy, kVar(4), kApps(kVar(2), kVar(1), kVar(0))),
						),
					)),
				),
			)),
			kVar(0),
		)), nil); err != nil {
		return err
	}
	_ = boolTy
	return nil
}

func registerRuntimeState(env *kernel.Env) error {
	natTy := kConst(NatType)
	boolTy := kConst(BoolType)
	bvTy := kConst(BitVecType)
	valTy := kConst(ValType)
	stmtTy := kConst(StmtType)

	// CoreGo.Val
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: ValType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: ValUnit, Type: valTy},
			{Name: ValBool, Type: kArrows(boolTy, valTy)},
			{Name: ValInt, Type: kArrows(bvTy, boolTy, valTy)},
			{Name: ValString, Type: kArrows(natTy, valTy)},
			{Name: ValPtr, Type: kArrows(natTy, valTy)},
			{Name: ValNil, Type: valTy},
			{Name: ValChan, Type: kArrows(natTy, valTy)},
			{Name: ValMutex, Type: kArrows(natTy, valTy)},
			{Name: ValClosure, Type: kArrows(natTy, valTy)},
		},
	}); err != nil {
		return err
	}

	// CoreGo.Val.eqb : Val -> Val -> Bool (for == / != / CAS)
	mkFalseBranch := func(ty ...kernel.Term) kernel.Term {
		cur := kConst(BoolFalse)
		for i := len(ty) - 1; i >= 0; i-- {
			cur = kLam("_", ty[i], cur)
		}
		return cur
	}
	if err := env.AddDef(ValEqb, kArrows(valTy, valTy, boolTy),
		kLam("a", valTy, kLam("b", valTy,
			kApps(kConst(ValRec, lOne),
				kLam("_", valTy, boolTy),
				// a = unit
				kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy),
					kConst(BoolTrue), mkFalseBranch(boolTy), mkFalseBranch(bvTy, boolTy),
					mkFalseBranch(natTy), mkFalseBranch(natTy), kConst(BoolFalse),
					mkFalseBranch(natTy), mkFalseBranch(natTy), mkFalseBranch(natTy), kVar(0)),
				// a = bool x
				kLam("x", boolTy, kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy),
					kConst(BoolFalse), kLam("y", boolTy, kApps(kConst(BoolEqb), kVar(1), kVar(0))), mkFalseBranch(bvTy, boolTy),
					mkFalseBranch(natTy), mkFalseBranch(natTy), kConst(BoolFalse),
					mkFalseBranch(natTy), mkFalseBranch(natTy), mkFalseBranch(natTy), kVar(1))),
				// a = int bx sx
				kLam("bx", bvTy, kLam("sx", boolTy, kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy),
					kConst(BoolFalse), mkFalseBranch(boolTy),
					kLam("by", bvTy, kLam("sy", boolTy, kApps(kConst(BoolAnd), kApps(kConst(BVEqb), kVar(3), kVar(1)), kApps(kConst(BoolEqb), kVar(2), kVar(0))))),
					mkFalseBranch(natTy), mkFalseBranch(natTy), kConst(BoolFalse),
					mkFalseBranch(natTy), mkFalseBranch(natTy), mkFalseBranch(natTy), kVar(2)))),
				// a = string x
				kLam("x", natTy, kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy),
					kConst(BoolFalse), mkFalseBranch(boolTy), mkFalseBranch(bvTy, boolTy),
					kLam("y", natTy, kApps(kConst(NatBeq), kVar(1), kVar(0))), mkFalseBranch(natTy), kConst(BoolFalse),
					mkFalseBranch(natTy), mkFalseBranch(natTy), mkFalseBranch(natTy), kVar(1))),
				// a = ptr x
				kLam("x", natTy, kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy),
					kConst(BoolFalse), mkFalseBranch(boolTy), mkFalseBranch(bvTy, boolTy),
					mkFalseBranch(natTy), kLam("y", natTy, kApps(kConst(NatBeq), kVar(1), kVar(0))), kConst(BoolFalse),
					mkFalseBranch(natTy), mkFalseBranch(natTy), mkFalseBranch(natTy), kVar(1))),
				// a = nil
				kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy),
					kConst(BoolFalse), mkFalseBranch(boolTy), mkFalseBranch(bvTy, boolTy),
					mkFalseBranch(natTy), mkFalseBranch(natTy), kConst(BoolTrue),
					mkFalseBranch(natTy), mkFalseBranch(natTy), mkFalseBranch(natTy), kVar(0)),
				// a = chan x
				kLam("x", natTy, kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy),
					kConst(BoolFalse), mkFalseBranch(boolTy), mkFalseBranch(bvTy, boolTy),
					mkFalseBranch(natTy), mkFalseBranch(natTy), kConst(BoolFalse),
					kLam("y", natTy, kApps(kConst(NatBeq), kVar(1), kVar(0))), mkFalseBranch(natTy), mkFalseBranch(natTy), kVar(1))),
				// a = mutex x
				kLam("x", natTy, kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy),
					kConst(BoolFalse), mkFalseBranch(boolTy), mkFalseBranch(bvTy, boolTy),
					mkFalseBranch(natTy), mkFalseBranch(natTy), kConst(BoolFalse),
					mkFalseBranch(natTy), kLam("y", natTy, kApps(kConst(NatBeq), kVar(1), kVar(0))), mkFalseBranch(natTy), kVar(1))),
				// a = closure x
				kLam("x", natTy, kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy),
					kConst(BoolFalse), mkFalseBranch(boolTy), mkFalseBranch(bvTy, boolTy),
					mkFalseBranch(natTy), mkFalseBranch(natTy), kConst(BoolFalse),
					mkFalseBranch(natTy), mkFalseBranch(natTy), kLam("y", natTy, kApps(kConst(NatBeq), kVar(1), kVar(0))), kVar(1))),
				kVar(1),
			),
		)), nil); err != nil {
		return err
	}

	// MutexState
	muTy := kConst(MutexStateType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: MutexStateType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: MutexUnlocked, Type: muTy},
			{Name: MutexLocked, Type: kArrows(natTy, muTy)},
		},
	}); err != nil {
		return err
	}

	// ChanState
	chTy := kConst(ChanStateType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: ChanStateType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: ChanStateMk, Type: kArrows(natTy, boolTy, kList(valTy), chTy)},
		},
	}); err != nil {
		return err
	}
	if err := env.AddDef(ChanStateCap, kArrows(chTy, natTy),
		kLam("c", chTy, kApps(kConst(ChanStateRec, lOne), kLam("_", chTy, natTy),
			kLam("cap", natTy, kLam("cl", boolTy, kLam("buf", kList(valTy), kVar(2)))), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(ChanStateClosed, kArrows(chTy, boolTy),
		kLam("c", chTy, kApps(kConst(ChanStateRec, lOne), kLam("_", chTy, boolTy),
			kLam("cap", natTy, kLam("cl", boolTy, kLam("buf", kList(valTy), kVar(1)))), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(ChanStateBuf, kArrows(chTy, kList(valTy)),
		kLam("c", chTy, kApps(kConst(ChanStateRec, lOne), kLam("_", chTy, kList(valTy)),
			kLam("cap", natTy, kLam("cl", boolTy, kLam("buf", kList(valTy), kVar(0)))), kVar(0))), nil); err != nil {
		return err
	}

	// AccessKind & DRF-SC data-race conflict detector.
	akTy := kConst(AccessKindType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: AccessKindType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: AccRead, Type: akTy},
			{Name: AccWrite, Type: akTy},
			{Name: AccAtomicRead, Type: akTy},
			{Name: AccAtomicWrite, Type: akTy},
		},
	}); err != nil {
		return err
	}
	if err := env.AddDef(AccIsPlain, kArrows(akTy, boolTy),
		kLam("k", akTy, kApps(kConst(AccessKindRec, lOne), kLam("_", akTy, boolTy),
			kConst(BoolTrue), kConst(BoolTrue), kConst(BoolFalse), kConst(BoolFalse), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(AccIsPlainWr, kArrows(akTy, boolTy),
		kLam("k", akTy, kApps(kConst(AccessKindRec, lOne), kLam("_", akTy, boolTy),
			kConst(BoolFalse), kConst(BoolTrue), kConst(BoolFalse), kConst(BoolFalse), kVar(0))), nil); err != nil {
		return err
	}

	accTy := kConst(AccessType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: AccessType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: AccessMk, Type: kArrows(natTy, natTy, akTy, accTy)},
		},
	}); err != nil {
		return err
	}
	if err := env.AddDef(AccessTid, kArrows(accTy, natTy),
		kLam("a", accTy, kApps(kConst(AccessRec, lOne), kLam("_", accTy, natTy),
			kLam("t", natTy, kLam("ad", natTy, kLam("k", akTy, kVar(2)))), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(AccessAddr, kArrows(accTy, natTy),
		kLam("a", accTy, kApps(kConst(AccessRec, lOne), kLam("_", accTy, natTy),
			kLam("t", natTy, kLam("ad", natTy, kLam("k", akTy, kVar(1)))), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(AccessKind, kArrows(accTy, akTy),
		kLam("a", accTy, kApps(kConst(AccessRec, lOne), kLam("_", accTy, akTy),
			kLam("t", natTy, kLam("ad", natTy, kLam("k", akTy, kVar(0)))), kVar(0))), nil); err != nil {
		return err
	}

	// DRF-SC conflict: same address, different threads, both plain accesses, at least one write.
	if err := env.AddDef(AccessConflict, kArrows(accTy, accTy, boolTy),
		kLam("a", accTy, kLam("b", accTy,
			kApps(kConst(BoolAnd),
				kApps(kConst(NatBeq), kernel.App(kConst(AccessAddr), kVar(1)), kernel.App(kConst(AccessAddr), kVar(0))),
				kApps(kConst(BoolAnd),
					kernel.App(kConst(BoolNot), kApps(kConst(NatBeq), kernel.App(kConst(AccessTid), kVar(1)), kernel.App(kConst(AccessTid), kVar(0)))),
					kApps(kConst(BoolAnd),
						kApps(kConst(BoolAnd),
							kernel.App(kConst(AccIsPlain), kernel.App(kConst(AccessKind), kVar(1))),
							kernel.App(kConst(AccIsPlain), kernel.App(kConst(AccessKind), kVar(0))),
						),
						kApps(kConst(BoolOr),
							kernel.App(kConst(AccIsPlainWr), kernel.App(kConst(AccessKind), kVar(1))),
							kernel.App(kConst(AccIsPlainWr), kernel.App(kConst(AccessKind), kVar(0))),
						),
					),
				),
			),
		)), nil); err != nil {
		return err
	}
	if err := env.AddDef(HasDataRace, kArrows(kList(accTy), accTy, boolTy),
		kLam("pending", kList(accTy), kLam("acc", accTy,
			kApps(kConst(ListRec, lOne),
				accTy,
				kLam("_", kList(accTy), boolTy),
				kConst(BoolFalse),
				kLam("p", accTy, kLam("rest", kList(accTy), kLam("ih", boolTy,
					kApps(kConst(BoolOr), kApps(kConst(AccessConflict), kVar(2), kVar(3)), kVar(0)),
				))),
				kVar(1),
			),
		)), nil); err != nil {
		return err
	}

	// DeferFrame & PanicState
	deferTy := kConst(DeferFrameType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: DeferFrameType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: DeferFrameMk, Type: kArrows(natTy, kList(valTy), deferTy)},
		},
	}); err != nil {
		return err
	}
	panicTy := kConst(PanicStateType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: PanicStateType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: PanicNone, Type: panicTy},
			{Name: PanicSome, Type: kArrows(valTy, panicTy)},
		},
	}); err != nil {
		return err
	}

	// Heap / MutexMap / ChanMap association-list helpers.
	heapTy := kList(kProd(natTy, valTy))
	if err := env.AddDef(HeapType, tType, heapTy, nil); err != nil {
		return err
	}
	if err := registerAssocHelpers(env, HeapLookup, HeapWrite, valTy); err != nil {
		return err
	}
	if err := registerAssocHelpers(env, MutexLookup, MutexWrite, muTy); err != nil {
		return err
	}
	if err := registerAssocHelpers(env, ChanLookup, ChanWrite, chTy); err != nil {
		return err
	}

	// GlobalState
	muMapTy := kList(kProd(natTy, muTy))
	chMapTy := kList(kProd(natTy, chTy))
	accListTy := kList(accTy)
	gTy := kConst(GlobalStateType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: GlobalStateType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: GlobalStateMk, Type: kArrows(heapTy, muMapTy, chMapTy, accListTy, natTy, gTy)},
		},
	}); err != nil {
		return err
	}
	mkGlobalProj := func(name string, resTy kernel.Term, idx int) error {
		return env.AddDef(name, kArrows(gTy, resTy),
			kLam("g", gTy, kApps(kConst(GlobalStateRec, lOne), kLam("_", gTy, resTy),
				kLam("h", heapTy, kLam("ms", muMapTy, kLam("cs", chMapTy, kLam("ps", accListTy, kLam("na", natTy,
					kVar(4-idx),
				))))), kVar(0))), nil)
	}
	if err := mkGlobalProj(GlobalHeap, heapTy, 0); err != nil {
		return err
	}
	if err := mkGlobalProj(GlobalMutexes, muMapTy, 1); err != nil {
		return err
	}
	if err := mkGlobalProj(GlobalChans, chMapTy, 2); err != nil {
		return err
	}
	if err := mkGlobalProj(GlobalPending, accListTy, 3); err != nil {
		return err
	}
	if err := mkGlobalProj(GlobalNextAddr, natTy, 4); err != nil {
		return err
	}
	if err := env.AddDef(GlobalWithHeap, kArrows(gTy, heapTy, gTy),
		kLam("g", gTy, kLam("nh", heapTy, kApps(kConst(GlobalStateRec, lOne), kLam("_", gTy, gTy),
			kLam("h", heapTy, kLam("ms", muMapTy, kLam("cs", chMapTy, kLam("ps", accListTy, kLam("na", natTy,
				kApps(kConst(GlobalStateMk), kVar(5), kVar(3), kVar(2), kVar(1), kVar(0)),
			))))), kVar(1)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(GlobalWithMutexes, kArrows(gTy, muMapTy, gTy),
		kLam("g", gTy, kLam("nms", muMapTy, kApps(kConst(GlobalStateRec, lOne), kLam("_", gTy, gTy),
			kLam("h", heapTy, kLam("ms", muMapTy, kLam("cs", chMapTy, kLam("ps", accListTy, kLam("na", natTy,
				kApps(kConst(GlobalStateMk), kVar(4), kVar(5), kVar(2), kVar(1), kVar(0)),
			))))), kVar(1)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(GlobalWithChans, kArrows(gTy, chMapTy, gTy),
		kLam("g", gTy, kLam("ncs", chMapTy, kApps(kConst(GlobalStateRec, lOne), kLam("_", gTy, gTy),
			kLam("h", heapTy, kLam("ms", muMapTy, kLam("cs", chMapTy, kLam("ps", accListTy, kLam("na", natTy,
				kApps(kConst(GlobalStateMk), kVar(4), kVar(3), kVar(5), kVar(1), kVar(0)),
			))))), kVar(1)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(GlobalWithPending, kArrows(gTy, accListTy, gTy),
		kLam("g", gTy, kLam("nps", accListTy, kApps(kConst(GlobalStateRec, lOne), kLam("_", gTy, gTy),
			kLam("h", heapTy, kLam("ms", muMapTy, kLam("cs", chMapTy, kLam("ps", accListTy, kLam("na", natTy,
				kApps(kConst(GlobalStateMk), kVar(4), kVar(3), kVar(2), kVar(5), kVar(0)),
			))))), kVar(1)))), nil); err != nil {
		return err
	}

	// LocalState
	deferListTy := kList(deferTy)
	locTy := kConst(LocalStateType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: LocalStateType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: LocalStateMk, Type: kArrows(heapTy, deferListTy, panicTy, locTy)},
		},
	}); err != nil {
		return err
	}
	if err := env.AddDef(LocalLocals, kArrows(locTy, heapTy),
		kLam("l", locTy, kApps(kConst(LocalStateRec, lOne), kLam("_", locTy, heapTy),
			kLam("h", heapTy, kLam("ds", deferListTy, kLam("p", panicTy, kVar(2)))), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(LocalDefers, kArrows(locTy, deferListTy),
		kLam("l", locTy, kApps(kConst(LocalStateRec, lOne), kLam("_", locTy, deferListTy),
			kLam("h", heapTy, kLam("ds", deferListTy, kLam("p", panicTy, kVar(1)))), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(LocalPanic, kArrows(locTy, panicTy),
		kLam("l", locTy, kApps(kConst(LocalStateRec, lOne), kLam("_", locTy, panicTy),
			kLam("h", heapTy, kLam("ds", deferListTy, kLam("p", panicTy, kVar(0)))), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(LocalWithLocals, kArrows(locTy, heapTy, locTy),
		kLam("l", locTy, kLam("nh", heapTy, kApps(kConst(LocalStateRec, lOne), kLam("_", locTy, locTy),
			kLam("h", heapTy, kLam("ds", deferListTy, kLam("p", panicTy,
				kApps(kConst(LocalStateMk), kVar(3), kVar(1), kVar(0)),
			))), kVar(1)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(LocalWithDefers, kArrows(locTy, deferListTy, locTy),
		kLam("l", locTy, kLam("nds", deferListTy, kApps(kConst(LocalStateRec, lOne), kLam("_", locTy, locTy),
			kLam("h", heapTy, kLam("ds", deferListTy, kLam("p", panicTy,
				kApps(kConst(LocalStateMk), kVar(2), kVar(3), kVar(0)),
			))), kVar(1)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(LocalWithPanic, kArrows(locTy, panicTy, locTy),
		kLam("l", locTy, kLam("np", panicTy, kApps(kConst(LocalStateRec, lOne), kLam("_", locTy, locTy),
			kLam("h", heapTy, kLam("ds", deferListTy, kLam("p", panicTy,
				kApps(kConst(LocalStateMk), kVar(2), kVar(1), kVar(3)),
			))), kVar(1)))), nil); err != nil {
		return err
	}

	// Thread-local Config
	cfgTy := kConst(ConfigType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: ConfigType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: ConfigRunning, Type: kArrows(stmtTy, locTy, gTy, cfgTy)},
			{Name: ConfigUB, Type: cfgTy},
			{Name: ConfigReturned, Type: kArrows(valTy, gTy, cfgTy)},
			{Name: ConfigPanicked, Type: kArrows(valTy, gTy, cfgTy)},
		},
	}); err != nil {
		return err
	}

	// ThreadState, SysState, SysConfig
	thTy := kConst(ThreadStateType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: ThreadStateType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: ThreadStateMk, Type: kArrows(natTy, stmtTy, locTy, thTy)},
		},
	}); err != nil {
		return err
	}
	sysTy := kConst(SysStateType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: SysStateType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: SysStateMk, Type: kArrows(kList(thTy), gTy, sysTy)},
		},
	}); err != nil {
		return err
	}
	sysCfgTy := kConst(SysConfigType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: SysConfigType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: SysConfigRunning, Type: kArrows(sysTy, sysCfgTy)},
			{Name: SysConfigUB, Type: sysCfgTy},
			{Name: SysConfigTerminated, Type: kArrows(gTy, sysCfgTy)},
		},
	}); err != nil {
		return err
	}
	return nil
}

func registerEvalAndOps(env *kernel.Env) error {
	natTy := kConst(NatType)
	boolTy := kConst(BoolType)
	bvTy := kConst(BitVecType)
	binOpTy := kConst(BinOpType)
	unOpTy := kConst(UnOpType)
	exprTy := kConst(ExprType)
	valTy := kConst(ValType)
	optValTy := kOpt(valTy)
	heapTy := kConst(HeapType)
	litTy := kConst(LitType)

	// Helper: match two vInts and apply a bitvec op, else none.
	matchTwoInts := func(resFn func(bv1, s1, bv2, s2 kernel.Term) kernel.Term) kernel.Term {
		mkNone := func(tys ...kernel.Term) kernel.Term {
			cur := kNone(valTy)
			for i := len(tys) - 1; i >= 0; i-- {
				cur = kLam("_", tys[i], cur)
			}
			return cur
		}
		return kLam("v1", valTy, kLam("v2", valTy,
			kApps(kConst(ValRec, lOne), kLam("_", valTy, optValTy),
				kNone(valTy),
				mkNone(boolTy),
				kLam("bv1", bvTy, kLam("s1", boolTy,
					kApps(kConst(ValRec, lOne), kLam("_", valTy, optValTy),
						kNone(valTy),
						mkNone(boolTy),
						kLam("bv2", bvTy, kLam("s2", boolTy,
							kIfBool(optValTy,
								kApps(kConst(BitWidthEqb), kernel.App(kConst(BitVecWidth), kVar(3)), kernel.App(kConst(BitVecWidth), kVar(1))),
								kSome(valTy, resFn(kVar(3), kVar(2), kVar(1), kVar(0))),
								kNone(valTy),
							),
						)),
						mkNone(natTy), mkNone(natTy), kNone(valTy),
						mkNone(natTy), mkNone(natTy), mkNone(natTy),
						kVar(2),
					),
				)),
				mkNone(natTy), mkNone(natTy), kNone(valTy),
				mkNone(natTy), mkNone(natTy), mkNone(natTy),
				kVar(1),
			),
		))
	}
	matchTwoBools := func(opConst string) kernel.Term {
		mkNone := func(tys ...kernel.Term) kernel.Term {
			cur := kNone(valTy)
			for i := len(tys) - 1; i >= 0; i-- {
				cur = kLam("_", tys[i], cur)
			}
			return cur
		}
		return kLam("v1", valTy, kLam("v2", valTy,
			kApps(kConst(ValRec, lOne), kLam("_", valTy, optValTy),
				kNone(valTy),
				kLam("b1", boolTy,
					kApps(kConst(ValRec, lOne), kLam("_", valTy, optValTy),
						kNone(valTy),
						kLam("b2", boolTy, kSome(valTy, kernel.App(kConst(ValBool), kApps(kConst(opConst), kVar(1), kVar(0))))),
						mkNone(bvTy, boolTy),
						mkNone(natTy), mkNone(natTy), kNone(valTy),
						mkNone(natTy), mkNone(natTy), mkNone(natTy),
						kVar(1),
					),
				),
				mkNone(bvTy, boolTy),
				mkNone(natTy), mkNone(natTy), kNone(valTy),
				mkNone(natTy), mkNone(natTy), mkNone(natTy),
				kVar(1),
			),
		))
	}

	intBinOp := func(bvOp string) kernel.Term {
		return matchTwoInts(func(bv1, s1, bv2, _ kernel.Term) kernel.Term {
			return kApps(kConst(ValInt), kApps(kConst(bvOp), bv1, bv2), s1)
		})
	}

	// CoreGo.evalBinOp : BinOp -> Val -> Val -> Option Val
	if err := env.AddDef(EvalBinOp, kArrows(binOpTy, valTy, valTy, optValTy),
		kLam("op", binOpTy, kLam("v1", valTy, kLam("v2", valTy,
			kApps(kConst(BinOpRec, lOne), kLam("_", binOpTy, optValTy),
				kApps(intBinOp(BVAdd), kVar(1), kVar(0)),
				kApps(intBinOp(BVSub), kVar(1), kVar(0)),
				kApps(intBinOp(BVMul), kVar(1), kVar(0)),
				kApps(intBinOp(BVAnd), kVar(1), kVar(0)),
				kApps(intBinOp(BVOr), kVar(1), kVar(0)),
				kApps(intBinOp(BVXor), kVar(1), kVar(0)),
				kSome(valTy, kernel.App(kConst(ValBool), kApps(kConst(ValEqb), kVar(1), kVar(0)))),
				kSome(valTy, kernel.App(kConst(ValBool), kernel.App(kConst(BoolNot), kApps(kConst(ValEqb), kVar(1), kVar(0))))),
				kNone(valTy), // opLt
				kNone(valTy), // opLe
				kApps(matchTwoBools(BoolAnd), kVar(1), kVar(0)),
				kApps(matchTwoBools(BoolOr), kVar(1), kVar(0)),
				kLam("_", natTy, kNone(valTy)),
				kVar(2),
			),
		))), nil); err != nil {
		return err
	}

	// CoreGo.evalUnOp : UnOp -> Val -> Option Val
	mkNone1 := func(tys ...kernel.Term) kernel.Term {
		cur := kNone(valTy)
		for i := len(tys) - 1; i >= 0; i-- {
			cur = kLam("_", tys[i], cur)
		}
		return cur
	}
	if err := env.AddDef(EvalUnOp, kArrows(unOpTy, valTy, optValTy),
		kLam("op", unOpTy, kLam("v", valTy,
			kApps(kConst(UnOpRec, lOne), kLam("_", unOpTy, optValTy),
				// uNeg
				kApps(kConst(ValRec, lOne), kLam("_", valTy, optValTy),
					kNone(valTy), mkNone1(boolTy),
					kLam("bv", bvTy, kLam("s", boolTy, kSome(valTy, kApps(kConst(ValInt), kernel.App(kConst(BVNeg), kVar(1)), kVar(0))))),
					mkNone1(natTy), mkNone1(natTy), kNone(valTy),
					mkNone1(natTy), mkNone1(natTy), mkNone1(natTy), kVar(0)),
				// uNot
				kApps(kConst(ValRec, lOne), kLam("_", valTy, optValTy),
					kNone(valTy),
					kLam("b", boolTy, kSome(valTy, kernel.App(kConst(ValBool), kernel.App(kConst(BoolNot), kVar(0))))),
					mkNone1(bvTy, boolTy),
					mkNone1(natTy), mkNone1(natTy), kNone(valTy),
					mkNone1(natTy), mkNone1(natTy), mkNone1(natTy), kVar(0)),
				// uBitNot
				kApps(kConst(ValRec, lOne), kLam("_", valTy, optValTy),
					kNone(valTy), mkNone1(boolTy),
					kLam("bv", bvTy, kLam("s", boolTy, kSome(valTy, kApps(kConst(ValInt), kernel.App(kConst(BVNot), kVar(1)), kVar(0))))),
					mkNone1(natTy), mkNone1(natTy), kNone(valTy),
					mkNone1(natTy), mkNone1(natTy), mkNone1(natTy), kVar(0)),
				kNone(valTy), // uDeref
				kNone(valTy), // uAddr
				kLam("_", natTy, kNone(valTy)),
				kVar(1),
			),
		)), nil); err != nil {
		return err
	}

	// CoreGo.evalExpr : Heap -> Heap -> Expr -> Option Val
	tyTy := kConst(TypeType)
	ckTy := kConst(CallKindType)
	aoTy := kConst(AtomicOpType)
	if err := env.AddDef(EvalExpr, kArrows(heapTy, heapTy, exprTy, optValTy),
		kLam("locals", heapTy, kLam("globals", heapTy, kLam("e", exprTy,
			kApps(kConst(ExprRec, lOne), kLam("_", exprTy, optValTy),
				// eInvalid
				kNone(valTy),
				// eIdent id ty: look in locals, fallback to globals
				kLam("id", natTy, kLam("_ty", tyTy,
					kApps(kConst(OptionRec, lOne), valTy, kLam("_", optValTy, optValTy),
						kApps(kConst(HeapLookup), kVar(3), kVar(1)),
						kLam("v", valTy, kSome(valTy, kVar(0))),
						kApps(kConst(HeapLookup), kVar(4), kVar(1)),
					),
				)),
				// eLit lit
				kLam("lit", litTy,
					kApps(kConst(LitRec, lOne), kLam("_", litTy, optValTy),
						kLam("b", boolTy, kSome(valTy, kernel.App(kConst(ValBool), kVar(0)))),
						kLam("bv", bvTy, kLam("s", boolTy, kSome(valTy, kApps(kConst(ValInt), kVar(1), kVar(0))))),
						kLam("id", natTy, kSome(valTy, kernel.App(kConst(ValString), kVar(0)))),
						kVar(0),
					),
				),
				// eNil
				kLam("_ty", tyTy, kSome(valTy, kConst(ValNil))),
				// eBinary op l r ihl ihr
				kLam("op", binOpTy, kLam("_l", exprTy, kLam("_r", exprTy,
					kLam("ihl", optValTy, kLam("ihr", optValTy,
						kApps(kConst(OptionRec, lOne), valTy, kLam("_", optValTy, optValTy),
							kNone(valTy),
							kLam("v1", valTy,
								kApps(kConst(OptionRec, lOne), valTy, kLam("_", optValTy, optValTy),
									kNone(valTy),
									kLam("v2", valTy, kApps(kConst(EvalBinOp), kVar(6), kVar(1), kVar(0))),
									kVar(1),
								),
							),
							kVar(1),
						),
					)),
				))),
				// eUnary op x ihx
				kLam("op", unOpTy, kLam("_x", exprTy, kLam("ihx", optValTy,
					kApps(kConst(OptionRec, lOne), valTy, kLam("_", optValTy, optValTy),
						kNone(valTy),
						kLam("v", valTy, kApps(kConst(EvalUnOp), kVar(3), kVar(0))),
						kVar(0),
					),
				))),
				// eCall (effectful, not pure)
				kLam("_ck", ckTy, kLam("_c", natTy, kLam("_ao", aoTy, kLam("_args", kList(exprTy), kNone(valTy))))),
				// eSelector
				kLam("_b", exprTy, kLam("_f", natTy, kLam("_ih", optValTy, kNone(valTy)))),
				// eIndex
				kLam("_b", exprTy, kLam("_i", exprTy, kLam("_ihb", optValTy, kLam("_ihi", optValTy, kNone(valTy))))),
				// eConv
				kLam("_ty", tyTy, kLam("_x", exprTy, kLam("ihx", optValTy, kVar(0)))),
				// eMakeChan
				kLam("_ty", tyTy, kLam("_cap", natTy, kNone(valTy))),
				// eClosure
				kLam("fid", natTy, kSome(valTy, kernel.App(kConst(ValClosure), kVar(0)))),
				// eRecv
				kLam("_ch", exprTy, kLam("_ih", optValTy, kNone(valTy))),
				// eRecover
				kNone(valTy),
				// ePanic
				kLam("_v", exprTy, kLam("_ih", optValTy, kNone(valTy))),
				// eClose
				kLam("_ch", exprTy, kLam("_ih", optValTy, kNone(valTy))),
				// eOther
				kLam("_code", natTy, kNone(valTy)),
				kVar(0),
			),
		))), nil); err != nil {
		return err
	}

	// CoreGo.evalExprList : Heap -> Heap -> List Expr -> Option (List Val)
	optListValTy := kOpt(kList(valTy))
	if err := env.AddDef(EvalExprList, kArrows(heapTy, heapTy, kList(exprTy), optListValTy),
		kLam("locals", heapTy, kLam("globals", heapTy, kLam("es", kList(exprTy),
			kApps(kConst(ListRec, lOne),
				exprTy,
				kLam("_", kList(exprTy), optListValTy),
				kSome(kList(valTy), kNil(valTy)),
				kLam("e", exprTy, kLam("rest", kList(exprTy), kLam("ih", optListValTy,
					kApps(kConst(OptionRec, lOne), valTy, kLam("_", optValTy, optListValTy),
						kNone(kList(valTy)),
						kLam("v", valTy,
							kApps(kConst(OptionRec, lOne), kList(valTy), kLam("_", optListValTy, optListValTy),
								kNone(kList(valTy)),
								kLam("vs", kList(valTy), kSome(kList(valTy), kCons(valTy, kVar(1), kVar(0)))),
								kVar(1),
							),
						),
						kApps(kConst(EvalExpr), kVar(5), kVar(4), kVar(2)),
					),
				))),
				kVar(0),
			),
		))), nil); err != nil {
		return err
	}
	return nil
}

func registerStepRelations(env *kernel.Env) error {
	natTy := kConst(NatType)
	boolTy := kConst(BoolType)
	tyTy := kConst(TypeType)
	exprTy := kConst(ExprType)
	stmtTy := kConst(StmtType)
	valTy := kConst(ValType)
	optValTy := kOpt(valTy)
	optListValTy := kOpt(kList(valTy))
	muTy := kConst(MutexStateType)
	chTy := kConst(ChanStateType)
	accTy := kConst(AccessType)
	deferTy := kConst(DeferFrameType)
	locTy := kConst(LocalStateType)
	gTy := kConst(GlobalStateType)
	cfgTy := kConst(ConfigType)
	thTy := kConst(ThreadStateType)
	sysCfgTy := kConst(SysConfigType)

	stepApp := func(tid, c1, c2 kernel.Term) kernel.Term {
		return kApps(kConst(Step), tid, c1, c2)
	}
	runCfg := func(s, l, g kernel.Term) kernel.Term {
		return kApps(kConst(ConfigRunning), s, l, g)
	}
	evalE := func(l, g, e kernel.Term) kernel.Term {
		return kApps(kConst(EvalExpr), kernel.App(kConst(LocalLocals), l), kernel.App(kConst(GlobalHeap), g), e)
	}
	evalEL := func(l, g, es kernel.Term) kernel.Term {
		return kApps(kConst(EvalExprList), kernel.App(kConst(LocalLocals), l), kernel.App(kConst(GlobalHeap), g), es)
	}
	hasRace := func(g, tid, addr, kind kernel.Term) kernel.Term {
		return kApps(kConst(HasDataRace),
			kernel.App(kConst(GlobalPending), g),
			kApps(kConst(AccessMk), tid, addr, kind),
		)
	}
	addPending := func(g, tid, addr, kind kernel.Term) kernel.Term {
		return kCons(accTy, kApps(kConst(AccessMk), tid, addr, kind), kernel.App(kConst(GlobalPending), g))
	}

	// CoreGo.Step : Nat -> Config -> Config -> Prop
	ctors := []kernel.CtorDecl{
		// stepSeqLeft
		{
			Name: StepSeqLeft,
			Type: kPi("tid", natTy, kPi("s1", stmtTy, kPi("s1'", stmtTy, kPi("s2", stmtTy,
				kPi("l", locTy, kPi("l'", locTy, kPi("g", gTy, kPi("g'", gTy,
					kernel.Arrow(
						stepApp(kVar(7), runCfg(kVar(6), kVar(3), kVar(1)), runCfg(kVar(5), kVar(2), kVar(0))),
						stepApp(kVar(7), runCfg(kApps(kConst(StmtSeq), kVar(6), kVar(4)), kVar(3), kVar(1)), runCfg(kApps(kConst(StmtSeq), kVar(5), kVar(4)), kVar(2), kVar(0))),
					),
				)))),
			)))),
		},
		// stepSeqUB
		{
			Name: StepSeqUB,
			Type: kPi("tid", natTy, kPi("s1", stmtTy, kPi("s2", stmtTy,
				kPi("l", locTy, kPi("g", gTy,
					kernel.Arrow(
						stepApp(kVar(4), runCfg(kVar(3), kVar(1), kVar(0)), kConst(ConfigUB)),
						stepApp(kVar(4), runCfg(kApps(kConst(StmtSeq), kVar(3), kVar(2)), kVar(1), kVar(0)), kConst(ConfigUB)),
					),
				)),
			))),
		},
		// stepSeqSkip
		{
			Name: StepSeqSkip,
			Type: kPi("tid", natTy, kPi("s2", stmtTy, kPi("l", locTy, kPi("g", gTy,
				stepApp(kVar(3), runCfg(kApps(kConst(StmtSeq), kConst(StmtSkip), kVar(2)), kVar(1), kVar(0)), runCfg(kVar(2), kVar(1), kVar(0))),
			)))),
		},
		// stepAssignLocal
		{
			Name: StepAssignLocal,
			Type: kPi("tid", natTy, kPi("id", natTy, kPi("ty", tyTy, kPi("rhs", exprTy, kPi("v", valTy,
				kPi("l", locTy, kPi("g", gTy,
					kernel.Arrow(
						kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(3)), kSome(valTy, kVar(2))),
						stepApp(kVar(6),
							runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), kVar(5), kVar(4)), kVar(3)), kVar(1), kVar(0)),
							runCfg(kConst(StmtSkip), kApps(kConst(LocalWithLocals), kVar(1), kApps(kConst(HeapWrite), kernel.App(kConst(LocalLocals), kVar(1)), kVar(5), kVar(2))), kVar(0)),
						),
					),
				)),
			))))),
		},
		// stepAssignGlobalRace: DRF-SC conflicting unsynchronized write steps to UB!
		{
			Name: StepAssignGlobalRace,
			Type: kPi("tid", natTy, kPi("addr", natTy, kPi("ty", tyTy, kPi("rhs", exprTy,
				kPi("l", locTy, kPi("g", gTy,
					kernel.Arrow(
						kEq(lOne, boolTy, hasRace(kVar(0), kVar(5), kVar(4), kConst(AccWrite)), kConst(BoolTrue)),
						stepApp(kVar(5),
							runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), kVar(4), kVar(3)), kVar(2)), kVar(1), kVar(0)),
							kConst(ConfigUB),
						),
					),
				)),
			)))),
		},
		// stepAssignGlobalOK: non-racing write updates global heap and records pending write.
		{
			Name: StepAssignGlobalOK,
			Type: kPi("tid", natTy, kPi("addr", natTy, kPi("ty", tyTy, kPi("rhs", exprTy, kPi("v", valTy,
				kPi("l", locTy, kPi("g", gTy,
					kernel.Arrow(
						kEq(lOne, boolTy, hasRace(kVar(0), kVar(6), kVar(5), kConst(AccWrite)), kConst(BoolFalse)),
						kernel.Arrow(
							kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(3)), kSome(valTy, kVar(2))),
							stepApp(kVar(6),
								runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), kVar(5), kVar(4)), kVar(3)), kVar(1), kVar(0)),
								runCfg(kConst(StmtSkip), kVar(1),
									kApps(kConst(GlobalStateMk),
										kApps(kConst(HeapWrite), kernel.App(kConst(GlobalHeap), kVar(0)), kVar(5), kVar(2)),
										kernel.App(kConst(GlobalMutexes), kVar(0)),
										kernel.App(kConst(GlobalChans), kVar(0)),
										addPending(kVar(0), kVar(6), kVar(5), kConst(AccWrite)),
										kernel.App(kConst(GlobalNextAddr), kVar(0)),
									),
								),
							),
						),
					),
				)),
			))))),
		},
		// stepReadGlobalRace
		{
			Name: StepReadGlobalRace,
			Type: kPi("tid", natTy, kPi("dst", natTy, kPi("dstTy", tyTy, kPi("addr", natTy, kPi("srcTy", tyTy,
				kPi("l", locTy, kPi("g", gTy,
					kernel.Arrow(
						kEq(lOne, boolTy, hasRace(kVar(0), kVar(6), kVar(3), kConst(AccRead)), kConst(BoolTrue)),
						stepApp(kVar(6),
							runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), kVar(5), kVar(4)), kApps(kConst(ExprIdent), kVar(3), kVar(2))), kVar(1), kVar(0)),
							kConst(ConfigUB),
						),
					),
				)),
			))))),
		},
		// stepIfTrue / stepIfFalse
		{
			Name: StepIfTrue,
			Type: kPi("tid", natTy, kPi("c", exprTy, kPi("s1", stmtTy, kPi("s2", stmtTy, kPi("l", locTy, kPi("g", gTy,
				kernel.Arrow(
					kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(4)), kSome(valTy, kernel.App(kConst(ValBool), kConst(BoolTrue)))),
					stepApp(kVar(5), runCfg(kApps(kConst(StmtIf), kVar(4), kVar(3), kVar(2)), kVar(1), kVar(0)), runCfg(kVar(3), kVar(1), kVar(0))),
				),
			)))))),
		},
		{
			Name: StepIfFalse,
			Type: kPi("tid", natTy, kPi("c", exprTy, kPi("s1", stmtTy, kPi("s2", stmtTy, kPi("l", locTy, kPi("g", gTy,
				kernel.Arrow(
					kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(4)), kSome(valTy, kernel.App(kConst(ValBool), kConst(BoolFalse)))),
					stepApp(kVar(5), runCfg(kApps(kConst(StmtIf), kVar(4), kVar(3), kVar(2)), kVar(1), kVar(0)), runCfg(kVar(2), kVar(1), kVar(0))),
				),
			)))))),
		},
		// stepForTrue / stepForFalse / stepForUncond
		{
			Name: StepForTrue,
			Type: kPi("tid", natTy, kPi("c", exprTy, kPi("b", stmtTy, kPi("l", locTy, kPi("g", gTy,
				kernel.Arrow(
					kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(3)), kSome(valTy, kernel.App(kConst(ValBool), kConst(BoolTrue)))),
					stepApp(kVar(4),
						runCfg(kApps(kConst(StmtFor), kSome(exprTy, kVar(3)), kVar(2)), kVar(1), kVar(0)),
						runCfg(kApps(kConst(StmtSeq), kVar(2), kApps(kConst(StmtFor), kSome(exprTy, kVar(3)), kVar(2))), kVar(1), kVar(0)),
					),
				),
			))))),
		},
		{
			Name: StepForFalse,
			Type: kPi("tid", natTy, kPi("c", exprTy, kPi("b", stmtTy, kPi("l", locTy, kPi("g", gTy,
				kernel.Arrow(
					kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(3)), kSome(valTy, kernel.App(kConst(ValBool), kConst(BoolFalse)))),
					stepApp(kVar(4),
						runCfg(kApps(kConst(StmtFor), kSome(exprTy, kVar(3)), kVar(2)), kVar(1), kVar(0)),
						runCfg(kConst(StmtSkip), kVar(1), kVar(0)),
					),
				),
			))))),
		},
		{
			Name: StepForUncond,
			Type: kPi("tid", natTy, kPi("b", stmtTy, kPi("l", locTy, kPi("g", gTy,
				stepApp(kVar(3),
					runCfg(kApps(kConst(StmtFor), kNone(exprTy), kVar(2)), kVar(1), kVar(0)),
					runCfg(kApps(kConst(StmtSeq), kVar(2), kApps(kConst(StmtFor), kNone(exprTy), kVar(2))), kVar(1), kVar(0)),
				),
			)))),
		},
		// stepAtomicLoad
		{
			Name: StepAtomicLoad,
			Type: kPi("tid", natTy, kPi("dst", natTy, kPi("addr", natTy, kPi("v", valTy, kPi("l", locTy, kPi("g", gTy,
				kernel.Arrow(
					kEq(lOne, optValTy, kApps(kConst(HeapLookup), kernel.App(kConst(GlobalHeap), kVar(0)), kVar(3)), kSome(valTy, kVar(2))),
					stepApp(kVar(5),
						runCfg(kApps(kConst(StmtAtomicLoad), kVar(4), kVar(3)), kVar(1), kVar(0)),
						runCfg(kConst(StmtSkip),
							kApps(kConst(LocalWithLocals), kVar(1), kApps(kConst(HeapWrite), kernel.App(kConst(LocalLocals), kVar(1)), kVar(4), kVar(2))),
							kApps(kConst(GlobalWithPending), kVar(0), addPending(kVar(0), kVar(5), kVar(3), kConst(AccAtomicRead))),
						),
					),
				),
			)))))),
		},
		// stepAtomicStore (exact signature used by tests and downstream csl/rel)
		{
			Name: StepAtomicStore,
			Type: kPi("tid", natTy, kPi("addr", natTy, kPi("valExpr", exprTy, kPi("v", valTy, kPi("l", locTy, kPi("g", gTy,
				kernel.Arrow(
					kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(3)), kSome(valTy, kVar(2))),
					stepApp(kVar(5),
						runCfg(kApps(kConst(StmtAtomicStore), kVar(4), kVar(3)), kVar(1), kVar(0)),
						runCfg(kConst(StmtSkip), kVar(1),
							kApps(kConst(GlobalStateMk),
								kApps(kConst(HeapWrite), kernel.App(kConst(GlobalHeap), kVar(0)), kVar(4), kVar(2)),
								kernel.App(kConst(GlobalMutexes), kVar(0)),
								kernel.App(kConst(GlobalChans), kVar(0)),
								addPending(kVar(0), kVar(5), kVar(4), kConst(AccAtomicWrite)),
								kernel.App(kConst(GlobalNextAddr), kVar(0)),
							),
						),
					),
				),
			)))))),
		},
		// stepAtomicAdd
		{
			Name: StepAtomicAdd,
			Type: kPi("tid", natTy, kPi("dst", natTy, kPi("addr", natTy, kPi("deltaExpr", exprTy,
				kPi("oldV", valTy, kPi("dV", valTy, kPi("newV", valTy, kPi("l", locTy, kPi("g", gTy,
					kernel.Arrow(
						kEq(lOne, optValTy, kApps(kConst(HeapLookup), kernel.App(kConst(GlobalHeap), kVar(0)), kVar(6)), kSome(valTy, kVar(4))),
						kernel.Arrow(
							kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(5)), kSome(valTy, kVar(3))),
							kernel.Arrow(
								kEq(lOne, optValTy, kApps(kConst(EvalBinOp), kConst(BinOpAdd), kVar(4), kVar(3)), kSome(valTy, kVar(2))),
								stepApp(kVar(8),
									runCfg(kApps(kConst(StmtAtomicAdd), kVar(7), kVar(6), kVar(5)), kVar(1), kVar(0)),
									runCfg(kConst(StmtSkip),
										kApps(kConst(LocalWithLocals), kVar(1), kApps(kConst(HeapWrite), kernel.App(kConst(LocalLocals), kVar(1)), kVar(7), kVar(2))),
										kApps(kConst(GlobalStateMk),
											kApps(kConst(HeapWrite), kernel.App(kConst(GlobalHeap), kVar(0)), kVar(6), kVar(2)),
											kernel.App(kConst(GlobalMutexes), kVar(0)),
											kernel.App(kConst(GlobalChans), kVar(0)),
											addPending(kVar(0), kVar(8), kVar(6), kConst(AccAtomicWrite)),
											kernel.App(kConst(GlobalNextAddr), kVar(0)),
										),
									),
								),
							),
						),
					),
				)))))))),
			),
		},
		// stepAtomicCASOk
		{
			Name: StepAtomicCASOk,
			Type: kPi("tid", natTy, kPi("dst", natTy, kPi("addr", natTy, kPi("oldExpr", exprTy, kPi("newExpr", exprTy,
				kPi("curV", valTy, kPi("oldV", valTy, kPi("newV", valTy, kPi("l", locTy, kPi("g", gTy,
					kernel.Arrow(
						kEq(lOne, optValTy, kApps(kConst(HeapLookup), kernel.App(kConst(GlobalHeap), kVar(0)), kVar(7)), kSome(valTy, kVar(4))),
						kernel.Arrow(
							kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(6)), kSome(valTy, kVar(3))),
							kernel.Arrow(
								kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(5)), kSome(valTy, kVar(2))),
								kernel.Arrow(
									kEq(lOne, boolTy, kApps(kConst(ValEqb), kVar(4), kVar(3)), kConst(BoolTrue)),
									stepApp(kVar(9),
										runCfg(kApps(kConst(StmtAtomicCAS), kVar(8), kVar(7), kVar(6), kVar(5)), kVar(1), kVar(0)),
										runCfg(kConst(StmtSkip),
											kApps(kConst(LocalWithLocals), kVar(1), kApps(kConst(HeapWrite), kernel.App(kConst(LocalLocals), kVar(1)), kVar(8), kernel.App(kConst(ValBool), kConst(BoolTrue)))),
											kApps(kConst(GlobalStateMk),
												kApps(kConst(HeapWrite), kernel.App(kConst(GlobalHeap), kVar(0)), kVar(7), kVar(2)),
												kernel.App(kConst(GlobalMutexes), kVar(0)),
												kernel.App(kConst(GlobalChans), kVar(0)),
												addPending(kVar(0), kVar(9), kVar(7), kConst(AccAtomicWrite)),
												kernel.App(kConst(GlobalNextAddr), kVar(0)),
											),
										),
									),
								),
							),
						),
					),
				))))))))),
			),
		},
		// stepAtomicCASFail
		{
			Name: StepAtomicCASFail,
			Type: kPi("tid", natTy, kPi("dst", natTy, kPi("addr", natTy, kPi("oldExpr", exprTy, kPi("newExpr", exprTy,
				kPi("curV", valTy, kPi("oldV", valTy, kPi("l", locTy, kPi("g", gTy,
					kernel.Arrow(
						kEq(lOne, optValTy, kApps(kConst(HeapLookup), kernel.App(kConst(GlobalHeap), kVar(0)), kVar(6)), kSome(valTy, kVar(3))),
						kernel.Arrow(
							kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(5)), kSome(valTy, kVar(2))),
							kernel.Arrow(
								kEq(lOne, boolTy, kApps(kConst(ValEqb), kVar(3), kVar(2)), kConst(BoolFalse)),
								stepApp(kVar(8),
									runCfg(kApps(kConst(StmtAtomicCAS), kVar(7), kVar(6), kVar(5), kVar(4)), kVar(1), kVar(0)),
									runCfg(kConst(StmtSkip),
										kApps(kConst(LocalWithLocals), kVar(1), kApps(kConst(HeapWrite), kernel.App(kConst(LocalLocals), kVar(1)), kVar(7), kernel.App(kConst(ValBool), kConst(BoolFalse)))),
										kApps(kConst(GlobalWithPending), kVar(0), addPending(kVar(0), kVar(8), kVar(6), kConst(AccAtomicRead))),
									),
								),
							),
						),
					),
				)))))))),
			),
		},
		// stepMutexLock
		{
			Name: StepMutexLock,
			Type: kPi("tid", natTy, kPi("muExpr", exprTy, kPi("addr", natTy, kPi("l", locTy, kPi("g", gTy,
				kernel.Arrow(
					kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(3)), kSome(valTy, kernel.App(kConst(ValMutex), kVar(2)))),
					kernel.Arrow(
						kEq(lOne, kOpt(muTy), kApps(kConst(MutexLookup), kernel.App(kConst(GlobalMutexes), kVar(0)), kVar(2)), kSome(muTy, kConst(MutexUnlocked))),
						stepApp(kVar(4),
							runCfg(kernel.App(kConst(StmtLock), kVar(3)), kVar(1), kVar(0)),
							runCfg(kConst(StmtSkip), kVar(1),
								kApps(kConst(GlobalStateMk),
									kernel.App(kConst(GlobalHeap), kVar(0)),
									kApps(kConst(MutexWrite), kernel.App(kConst(GlobalMutexes), kVar(0)), kVar(2), kernel.App(kConst(MutexLocked), kVar(4))),
									kernel.App(kConst(GlobalChans), kVar(0)),
									kernel.App(kConst(GlobalPending), kVar(0)),
									kernel.App(kConst(GlobalNextAddr), kVar(0)),
								),
							),
						),
					),
				),
			))))),
		},
		// stepMutexUnlock
		{
			Name: StepMutexUnlock,
			Type: kPi("tid", natTy, kPi("muExpr", exprTy, kPi("addr", natTy, kPi("l", locTy, kPi("g", gTy,
				kernel.Arrow(
					kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(3)), kSome(valTy, kernel.App(kConst(ValMutex), kVar(2)))),
					kernel.Arrow(
						kEq(lOne, kOpt(muTy), kApps(kConst(MutexLookup), kernel.App(kConst(GlobalMutexes), kVar(0)), kVar(2)), kSome(muTy, kernel.App(kConst(MutexLocked), kVar(4)))),
						stepApp(kVar(4),
							runCfg(kernel.App(kConst(StmtUnlock), kVar(3)), kVar(1), kVar(0)),
							runCfg(kConst(StmtSkip), kVar(1),
								kApps(kConst(GlobalStateMk),
									kernel.App(kConst(GlobalHeap), kVar(0)),
									kApps(kConst(MutexWrite), kernel.App(kConst(GlobalMutexes), kVar(0)), kVar(2), kConst(MutexUnlocked)),
									kernel.App(kConst(GlobalChans), kVar(0)),
									kernel.App(kConst(GlobalPending), kVar(0)),
									kernel.App(kConst(GlobalNextAddr), kVar(0)),
								),
							),
						),
					),
				),
			))))),
		},
		// stepMutexUnlockUB
		{
			Name: StepMutexUnlockUB,
			Type: kPi("tid", natTy, kPi("muExpr", exprTy, kPi("addr", natTy, kPi("l", locTy, kPi("g", gTy,
				kernel.Arrow(
					kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(3)), kSome(valTy, kernel.App(kConst(ValMutex), kVar(2)))),
					kernel.Arrow(
						kEq(lOne, kOpt(muTy), kApps(kConst(MutexLookup), kernel.App(kConst(GlobalMutexes), kVar(0)), kVar(2)), kSome(muTy, kConst(MutexUnlocked))),
						stepApp(kVar(4), runCfg(kernel.App(kConst(StmtUnlock), kVar(3)), kVar(1), kVar(0)), kConst(ConfigUB)),
					),
				),
			))))),
		},
		// stepChanSend
		{
			Name: StepChanSend,
			Type: kPi("tid", natTy, kPi("chExpr", exprTy, kPi("vExpr", exprTy, kPi("addr", natTy, kPi("v", valTy,
				kPi("cap", natTy, kPi("buf", kList(valTy), kPi("l", locTy, kPi("g", gTy,
					kernel.Arrow(
						kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(7)), kSome(valTy, kernel.App(kConst(ValChan), kVar(5)))),
						kernel.Arrow(
							kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(6)), kSome(valTy, kVar(4))),
							kernel.Arrow(
								kEq(lOne, kOpt(chTy), kApps(kConst(ChanLookup), kernel.App(kConst(GlobalChans), kVar(0)), kVar(5)), kSome(chTy, kApps(kConst(ChanStateMk), kVar(3), kConst(BoolFalse), kVar(2)))),
								kernel.Arrow(
									kEq(lOne, boolTy, kApps(kConst(NatLtb), kApps(kConst(ListLength), valTy, kVar(2)), kVar(3)), kConst(BoolTrue)),
									stepApp(kVar(8),
										runCfg(kApps(kConst(StmtSend), kVar(7), kVar(6)), kVar(1), kVar(0)),
										runCfg(kConst(StmtSkip), kVar(1),
											kApps(kConst(GlobalStateMk),
												kernel.App(kConst(GlobalHeap), kVar(0)),
												kernel.App(kConst(GlobalMutexes), kVar(0)),
												kApps(kConst(ChanWrite), kernel.App(kConst(GlobalChans), kVar(0)), kVar(5),
													kApps(kConst(ChanStateMk), kVar(3), kConst(BoolFalse), kApps(kConst(ListAppend), valTy, kVar(2), kCons(valTy, kVar(4), kNil(valTy)))),
												),
												kernel.App(kConst(GlobalPending), kVar(0)),
												kernel.App(kConst(GlobalNextAddr), kVar(0)),
											),
										),
									),
								),
							),
						),
					),
				)))))))),
			),
		},
		// stepChanSendClosedUB
		{
			Name: StepChanSendClosedUB,
			Type: kPi("tid", natTy, kPi("chExpr", exprTy, kPi("vExpr", exprTy, kPi("addr", natTy,
				kPi("cap", natTy, kPi("buf", kList(valTy), kPi("l", locTy, kPi("g", gTy,
					kernel.Arrow(
						kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(6)), kSome(valTy, kernel.App(kConst(ValChan), kVar(4)))),
						kernel.Arrow(
							kEq(lOne, kOpt(chTy), kApps(kConst(ChanLookup), kernel.App(kConst(GlobalChans), kVar(0)), kVar(4)), kSome(chTy, kApps(kConst(ChanStateMk), kVar(3), kConst(BoolTrue), kVar(2)))),
							stepApp(kVar(7), runCfg(kApps(kConst(StmtSend), kVar(6), kVar(5)), kVar(1), kVar(0)), kConst(ConfigUB)),
						),
					),
				))))))),
			),
		},
		// stepChanRecv
		{
			Name: StepChanRecv,
			Type: kPi("tid", natTy, kPi("dst", natTy, kPi("chExpr", exprTy, kPi("addr", natTy,
				kPi("cap", natTy, kPi("closed", boolTy, kPi("v", valTy, kPi("rest", kList(valTy), kPi("l", locTy, kPi("g", gTy,
					kernel.Arrow(
						kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(7)), kSome(valTy, kernel.App(kConst(ValChan), kVar(6)))),
						kernel.Arrow(
							kEq(lOne, kOpt(chTy), kApps(kConst(ChanLookup), kernel.App(kConst(GlobalChans), kVar(0)), kVar(6)), kSome(chTy, kApps(kConst(ChanStateMk), kVar(5), kVar(4), kCons(valTy, kVar(3), kVar(2))))),
							stepApp(kVar(9),
								runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), kVar(8), kConst(TypeInvalid)), kernel.App(kConst(ExprRecv), kVar(7))), kVar(1), kVar(0)),
								runCfg(kConst(StmtSkip),
									kApps(kConst(LocalWithLocals), kVar(1), kApps(kConst(HeapWrite), kernel.App(kConst(LocalLocals), kVar(1)), kVar(8), kVar(3))),
									kApps(kConst(GlobalStateMk),
										kernel.App(kConst(GlobalHeap), kVar(0)),
										kernel.App(kConst(GlobalMutexes), kVar(0)),
										kApps(kConst(ChanWrite), kernel.App(kConst(GlobalChans), kVar(0)), kVar(6),
											kApps(kConst(ChanStateMk), kVar(5), kVar(4), kVar(2)),
										),
										kernel.App(kConst(GlobalPending), kVar(0)),
										kernel.App(kConst(GlobalNextAddr), kVar(0)),
									),
								),
							),
						),
					),
				))))))))),
			),
		},
		// stepChanRecvClosed
		{
			Name: StepChanRecvClosed,
			Type: kPi("tid", natTy, kPi("dst", natTy, kPi("chExpr", exprTy, kPi("addr", natTy, kPi("cap", natTy, kPi("l", locTy, kPi("g", gTy,
				kernel.Arrow(
					kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(4)), kSome(valTy, kernel.App(kConst(ValChan), kVar(3)))),
					kernel.Arrow(
						kEq(lOne, kOpt(chTy), kApps(kConst(ChanLookup), kernel.App(kConst(GlobalChans), kVar(0)), kVar(3)), kSome(chTy, kApps(kConst(ChanStateMk), kVar(2), kConst(BoolTrue), kNil(valTy)))),
						stepApp(kVar(6),
							runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), kVar(5), kConst(TypeInvalid)), kernel.App(kConst(ExprRecv), kVar(4))), kVar(1), kVar(0)),
							runCfg(kConst(StmtSkip),
								kApps(kConst(LocalWithLocals), kVar(1), kApps(kConst(HeapWrite), kernel.App(kConst(LocalLocals), kVar(1)), kVar(5), kConst(ValNil))),
								kVar(0),
							),
						),
					),
				),
			))))))),
		},
		// stepChanClose
		{
			Name: StepChanClose,
			Type: kPi("tid", natTy, kPi("chExpr", exprTy, kPi("addr", natTy, kPi("cap", natTy, kPi("buf", kList(valTy), kPi("l", locTy, kPi("g", gTy,
				kernel.Arrow(
					kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(5)), kSome(valTy, kernel.App(kConst(ValChan), kVar(4)))),
					kernel.Arrow(
						kEq(lOne, kOpt(chTy), kApps(kConst(ChanLookup), kernel.App(kConst(GlobalChans), kVar(0)), kVar(4)), kSome(chTy, kApps(kConst(ChanStateMk), kVar(3), kConst(BoolFalse), kVar(2)))),
						stepApp(kVar(6),
							runCfg(kernel.App(kConst(StmtClose), kVar(5)), kVar(1), kVar(0)),
							runCfg(kConst(StmtSkip), kVar(1),
								kApps(kConst(GlobalStateMk),
									kernel.App(kConst(GlobalHeap), kVar(0)),
									kernel.App(kConst(GlobalMutexes), kVar(0)),
									kApps(kConst(ChanWrite), kernel.App(kConst(GlobalChans), kVar(0)), kVar(4), kApps(kConst(ChanStateMk), kVar(3), kConst(BoolTrue), kVar(2))),
									kernel.App(kConst(GlobalPending), kVar(0)),
									kernel.App(kConst(GlobalNextAddr), kVar(0)),
								),
							),
						),
					),
				),
			))))))),
		},
		// stepChanCloseClosedUB
		{
			Name: StepChanCloseClosedUB,
			Type: kPi("tid", natTy, kPi("chExpr", exprTy, kPi("addr", natTy, kPi("cap", natTy, kPi("buf", kList(valTy), kPi("l", locTy, kPi("g", gTy,
				kernel.Arrow(
					kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(5)), kSome(valTy, kernel.App(kConst(ValChan), kVar(4)))),
					kernel.Arrow(
						kEq(lOne, kOpt(chTy), kApps(kConst(ChanLookup), kernel.App(kConst(GlobalChans), kVar(0)), kVar(4)), kSome(chTy, kApps(kConst(ChanStateMk), kVar(3), kConst(BoolTrue), kVar(2)))),
						stepApp(kVar(6), runCfg(kernel.App(kConst(StmtClose), kVar(5)), kVar(1), kVar(0)), kConst(ConfigUB)),
					),
				),
			))))))),
		},
		// stepSelectDefault / stepSelectSend / stepSelectRecv (nondeterministic head-of-arms selection)
		{
			Name: StepSelectDefault,
			Type: kPi("tid", natTy, kPi("body", stmtTy, kPi("rest", kList(kProd(kConst(CommOpType), stmtTy)), kPi("l", locTy, kPi("g", gTy,
				stepApp(kVar(4),
					runCfg(kernel.App(kConst(StmtSelect), kCons(kProd(kConst(CommOpType), stmtTy), kPair(kConst(CommOpType), stmtTy, kConst(CommDefault), kVar(3)), kVar(2))), kVar(1), kVar(0)),
					runCfg(kVar(3), kVar(1), kVar(0)),
				),
			))))),
		},
		{
			Name: StepSelectSend,
			Type: kPi("tid", natTy, kPi("ch", exprTy, kPi("v", exprTy, kPi("body", stmtTy,
				kPi("rest", kList(kProd(kConst(CommOpType), stmtTy)), kPi("l", locTy, kPi("g", gTy,
					stepApp(kVar(6),
						runCfg(kernel.App(kConst(StmtSelect), kCons(kProd(kConst(CommOpType), stmtTy), kPair(kConst(CommOpType), stmtTy, kApps(kConst(CommSend), kVar(5), kVar(4)), kVar(3)), kVar(2))), kVar(1), kVar(0)),
						runCfg(kApps(kConst(StmtSeq), kApps(kConst(StmtSend), kVar(5), kVar(4)), kVar(3)), kVar(1), kVar(0)),
					),
				))),
			)))),
		},
		{
			Name: StepSelectRecv,
			Type: kPi("tid", natTy, kPi("ch", exprTy, kPi("dst", natTy, kPi("body", stmtTy,
				kPi("rest", kList(kProd(kConst(CommOpType), stmtTy)), kPi("l", locTy, kPi("g", gTy,
					stepApp(kVar(6),
						runCfg(kernel.App(kConst(StmtSelect), kCons(kProd(kConst(CommOpType), stmtTy), kPair(kConst(CommOpType), stmtTy, kApps(kConst(CommRecv), kVar(5), kVar(4)), kVar(3)), kVar(2))), kVar(1), kVar(0)),
						runCfg(kApps(kConst(StmtSeq), kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), kVar(4), kConst(TypeInvalid)), kernel.App(kConst(ExprRecv), kVar(5))), kVar(3)), kVar(1), kVar(0)),
					),
				))),
			)))),
		},
		// stepDeferPush (LIFO push onto head of LocalState.defers)
		{
			Name: StepDeferPush,
			Type: kPi("tid", natTy, kPi("funcId", natTy, kPi("argExprs", kList(exprTy), kPi("argVals", kList(valTy), kPi("l", locTy, kPi("g", gTy,
				kernel.Arrow(
					kEq(lOne, optListValTy, evalEL(kVar(1), kVar(0), kVar(3)), kSome(kList(valTy), kVar(2))),
					stepApp(kVar(5),
						runCfg(kApps(kConst(StmtDefer), kVar(4), kVar(3)), kVar(1), kVar(0)),
						runCfg(kConst(StmtSkip),
							kApps(kConst(LocalStateMk),
								kernel.App(kConst(LocalLocals), kVar(1)),
								kCons(deferTy, kApps(kConst(DeferFrameMk), kVar(4), kVar(2)), kernel.App(kConst(LocalDefers), kVar(1))),
								kernel.App(kConst(LocalPanic), kVar(1)),
							),
							kVar(0),
						),
					),
				),
			)))))),
		},
		// stepReturnRunDefer (LIFO pop before returning)
		{
			Name: StepReturnRunDefer,
			Type: kPi("tid", natTy, kPi("res", kOpt(exprTy), kPi("frame", deferTy, kPi("rest", kList(deferTy), kPi("l", locTy, kPi("g", gTy,
				kernel.Arrow(
					kEq(lOne, kList(deferTy), kernel.App(kConst(LocalDefers), kVar(1)), kCons(deferTy, kVar(3), kVar(2))),
					stepApp(kVar(5),
						runCfg(kernel.App(kConst(StmtReturn), kVar(4)), kVar(1), kVar(0)),
						runCfg(kernel.App(kConst(StmtReturn), kVar(4)), kApps(kConst(LocalWithDefers), kVar(1), kVar(2)), kVar(0)),
					),
				),
			)))))),
		},
		// stepReturnDone
		{
			Name: StepReturnDone,
			Type: kPi("tid", natTy, kPi("res", exprTy, kPi("v", valTy, kPi("l", locTy, kPi("g", gTy,
				kernel.Arrow(
					kEq(lOne, kList(deferTy), kernel.App(kConst(LocalDefers), kVar(1)), kNil(deferTy)),
					kernel.Arrow(
						kEq(lOne, kConst(PanicStateType), kernel.App(kConst(LocalPanic), kVar(1)), kConst(PanicNone)),
						kernel.Arrow(
							kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(3)), kSome(valTy, kVar(2))),
							stepApp(kVar(4),
								runCfg(kernel.App(kConst(StmtReturn), kSome(exprTy, kVar(3))), kVar(1), kVar(0)),
								kApps(kConst(ConfigReturned), kVar(2), kVar(0)),
							),
						),
					),
				),
			))))),
		},
		// stepPanic
		{
			Name: StepPanic,
			Type: kPi("tid", natTy, kPi("vExpr", exprTy, kPi("v", valTy, kPi("l", locTy, kPi("g", gTy,
				kernel.Arrow(
					kEq(lOne, optValTy, evalE(kVar(1), kVar(0), kVar(3)), kSome(valTy, kVar(2))),
					stepApp(kVar(4),
						runCfg(kernel.App(kConst(StmtPanic), kVar(3)), kVar(1), kVar(0)),
						runCfg(kConst(StmtSkip), kApps(kConst(LocalWithPanic), kVar(1), kernel.App(kConst(PanicSome), kVar(2))), kVar(0)),
					),
				),
			))))),
		},
		// stepPanicRunDefer
		{
			Name: StepPanicRunDefer,
			Type: kPi("tid", natTy, kPi("pv", valTy, kPi("frame", deferTy, kPi("rest", kList(deferTy), kPi("l", locTy, kPi("g", gTy,
				kernel.Arrow(
					kEq(lOne, kConst(PanicStateType), kernel.App(kConst(LocalPanic), kVar(1)), kernel.App(kConst(PanicSome), kVar(4))),
					kernel.Arrow(
						kEq(lOne, kList(deferTy), kernel.App(kConst(LocalDefers), kVar(1)), kCons(deferTy, kVar(3), kVar(2))),
						stepApp(kVar(5),
							runCfg(kConst(StmtSkip), kVar(1), kVar(0)),
							runCfg(kConst(StmtSkip), kApps(kConst(LocalWithDefers), kVar(1), kVar(2)), kVar(0)),
						),
					),
				),
			)))))),
		},
		// stepPanicUncaught
		{
			Name: StepPanicUncaught,
			Type: kPi("tid", natTy, kPi("pv", valTy, kPi("l", locTy, kPi("g", gTy,
				kernel.Arrow(
					kEq(lOne, kConst(PanicStateType), kernel.App(kConst(LocalPanic), kVar(1)), kernel.App(kConst(PanicSome), kVar(2))),
					kernel.Arrow(
						kEq(lOne, kList(deferTy), kernel.App(kConst(LocalDefers), kVar(1)), kNil(deferTy)),
						stepApp(kVar(3),
							runCfg(kConst(StmtSkip), kVar(1), kVar(0)),
							kApps(kConst(ConfigPanicked), kVar(2), kVar(0)),
						),
					),
				),
			)))),
		},
		// stepRecover
		{
			Name: StepRecover,
			Type: kPi("tid", natTy, kPi("dst", natTy, kPi("pv", valTy, kPi("l", locTy, kPi("g", gTy,
				kernel.Arrow(
					kEq(lOne, kConst(PanicStateType), kernel.App(kConst(LocalPanic), kVar(1)), kernel.App(kConst(PanicSome), kVar(2))),
					stepApp(kVar(4),
						runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), kVar(3), kConst(TypeInvalid)), kConst(ExprRecover)), kVar(1), kVar(0)),
						runCfg(kConst(StmtSkip),
							kApps(kConst(LocalStateMk),
								kApps(kConst(HeapWrite), kernel.App(kConst(LocalLocals), kVar(1)), kVar(3), kVar(2)),
								kernel.App(kConst(LocalDefers), kVar(1)),
								kConst(PanicNone),
							),
							kVar(0),
						),
					),
				),
			))))),
		},
	}

	if err := env.AddInductive(kernel.InductiveDecl{
		Name:  Step,
		Type:  kArrows(natTy, cfgTy, cfgTy, tProp),
		Ctors: ctors,
	}); err != nil {
		return err
	}

	// CoreGo.SysStep : SysConfig -> SysConfig -> Prop
	sysRun := func(ts, g kernel.Term) kernel.Term {
		return kernel.App(kConst(SysConfigRunning), kApps(kConst(SysStateMk), ts, g))
	}
	sysCtors := []kernel.CtorDecl{
		{
			Name: SysStepThread,
			Type: kPi("before", kList(thTy), kPi("after", kList(thTy),
				kPi("tid", natTy, kPi("s", stmtTy, kPi("s'", stmtTy, kPi("l", locTy, kPi("l'", locTy, kPi("g", gTy, kPi("g'", gTy,
					kernel.Arrow(
						stepApp(kVar(6), runCfg(kVar(5), kVar(3), kVar(1)), runCfg(kVar(4), kVar(2), kVar(0))),
						kApps(kConst(SysStep),
							sysRun(kApps(kConst(ListAppend), thTy, kVar(8), kCons(thTy, kApps(kConst(ThreadStateMk), kVar(6), kVar(5), kVar(3)), kVar(7))), kVar(1)),
							sysRun(kApps(kConst(ListAppend), thTy, kVar(8), kCons(thTy, kApps(kConst(ThreadStateMk), kVar(6), kVar(4), kVar(2)), kVar(7))), kVar(0)),
						),
					),
				))))))))),
		},
		{
			Name: SysStepUB,
			Type: kPi("before", kList(thTy), kPi("after", kList(thTy),
				kPi("tid", natTy, kPi("s", stmtTy, kPi("l", locTy, kPi("g", gTy,
					kernel.Arrow(
						stepApp(kVar(3), runCfg(kVar(2), kVar(1), kVar(0)), kConst(ConfigUB)),
						kApps(kConst(SysStep),
							sysRun(kApps(kConst(ListAppend), thTy, kVar(5), kCons(thTy, kApps(kConst(ThreadStateMk), kVar(3), kVar(2), kVar(1)), kVar(4))), kVar(0)),
							kConst(SysConfigUB),
						),
					),
				)))))),
		},
		{
			Name: SysStepSpawn,
			Type: kPi("tid", natTy, kPi("newTid", natTy, kPi("funcId", natTy, kPi("args", kList(exprTy),
				kPi("spawnedBody", stmtTy, kPi("l", locTy, kPi("newL", locTy, kPi("rest", kList(thTy), kPi("g", gTy,
					kApps(kConst(SysStep),
						sysRun(kCons(thTy, kApps(kConst(ThreadStateMk), kVar(8), kApps(kConst(StmtGo), kVar(6), kVar(5)), kVar(3)), kVar(1)), kVar(0)),
						sysRun(kCons(thTy, kApps(kConst(ThreadStateMk), kVar(8), kConst(StmtSkip), kVar(3)),
							kCons(thTy, kApps(kConst(ThreadStateMk), kVar(7), kVar(4), kVar(2)), kVar(1))), kVar(0)),
					),
				))))))))),
		},
		{
			Name: SysStepDone,
			Type: kPi("tid", natTy, kPi("l", locTy, kPi("rest", kList(thTy), kPi("g", gTy,
				kApps(kConst(SysStep),
					sysRun(kCons(thTy, kApps(kConst(ThreadStateMk), kVar(3), kConst(StmtSkip), kVar(2)), kVar(1)), kVar(0)),
					sysRun(kVar(1), kVar(0)),
				),
			)))),
		},
		{
			Name: SysStepTerminate,
			Type: kPi("g", gTy,
				kApps(kConst(SysStep), sysRun(kNil(thTy), kVar(0)), kernel.App(kConst(SysConfigTerminated), kVar(0))),
			),
		},
	}
	return env.AddInductive(kernel.InductiveDecl{
		Name:  SysStep,
		Type:  kArrows(sysCfgTy, sysCfgTy, tProp),
		Ctors: sysCtors,
	})
}

// EmbedProgram embeds a lowered *coreir.Program as a closed kernel term of
// type CoreGo.Program. Identifiers, symbols, and string literals are assigned
// deterministic sorted Nat IDs.
func EmbedProgram(env *kernel.Env, prog *coreir.Program) (kernel.Term, error) {
	if env == nil {
		return nil, fmt.Errorf("opsem: nil kernel environment")
	}
	if prog == nil {
		return nil, fmt.Errorf("opsem: nil coreir program")
	}
	if !env.HasDecl(ProgramType) {
		return nil, fmt.Errorf("opsem: operational semantics not registered in environment")
	}

	e := &embedder{
		syms: make(map[string]int),
	}
	// Deterministic sorted symbol table for globals, functions, and types.
	globalKeys := make([]string, 0, len(prog.Globals))
	for k := range prog.Globals {
		globalKeys = append(globalKeys, k)
	}
	sort.Strings(globalKeys)

	funcKeys := make([]string, 0, len(prog.Funcs))
	for k := range prog.Funcs {
		funcKeys = append(funcKeys, k)
	}
	sort.Strings(funcKeys)

	for _, k := range globalKeys {
		g := prog.Globals[k]
		e.intern(firstNonEmpty(g.Sym, g.Name, k))
	}
	for _, k := range funcKeys {
		fn := prog.Funcs[k]
		if fn != nil {
			e.intern(firstNonEmpty(fn.Sym, fn.Name, k))
		}
	}

	globals := make([]kernel.Term, 0, len(globalKeys))
	for _, k := range globalKeys {
		g := prog.Globals[k]
		var initTerm kernel.Term
		if g.ConstVal != nil {
			initTerm = kSome(kConst(LitType), e.embedLit(g.ConstVal, g.Type))
		} else if g.Init != nil && g.Init.Kind == coreir.ExprLit && g.Init.Lit != nil {
			initTerm = kSome(kConst(LitType), e.embedLit(g.Init.Lit, g.Init.Type))
		} else {
			initTerm = kNone(kConst(LitType))
		}
		globals = append(globals, kApps(kConst(GlobalMk),
			kNat(e.intern(firstNonEmpty(g.Sym, g.Name, k))),
			e.embedType(g.Type),
			initTerm,
		))
	}

	funcs := make([]kernel.Term, 0, len(funcKeys))
	for _, k := range funcKeys {
		fn := prog.Funcs[k]
		if fn == nil {
			continue
		}
		params := make([]kernel.Term, len(fn.Params))
		for i, p := range fn.Params {
			params[i] = kNat(e.intern(p.Name))
		}
		locals := make([]kernel.Term, len(fn.Locals))
		for i, l := range fn.Locals {
			locals[i] = kNat(e.intern(l.Name))
		}
		funcs = append(funcs, kApps(kConst(FuncMk),
			kNat(e.intern(firstNonEmpty(fn.Sym, fn.Name, k))),
			embedList(kConst(NatType), params),
			embedList(kConst(NatType), locals),
			kBool(fn.HasDefer),
			e.embedStmts(fn.Body),
		))
	}

	return kApps(kConst(ProgramMk),
		kNat(prog.PtrSize),
		embedList(kConst(GlobalType), globals),
		embedList(kConst(FuncType), funcs),
	), nil
}

type embedder struct {
	syms map[string]int
	next int
}

func (e *embedder) intern(s string) int {
	if s == "" {
		return 0
	}
	if id, ok := e.syms[s]; ok {
		return id
	}
	e.next++
	e.syms[s] = e.next
	return e.next
}

func firstNonEmpty(vals ...string) string {
	for _, v := range vals {
		if v != "" {
			return v
		}
	}
	return ""
}

func embedList(elemTy kernel.Term, items []kernel.Term) kernel.Term {
	cur := kNil(elemTy)
	for i := len(items) - 1; i >= 0; i-- {
		cur = kCons(elemTy, items[i], cur)
	}
	return cur
}

func embedBitWidth(bits int) string {
	switch bits {
	case 8:
		return BitWidthW8
	case 16:
		return BitWidthW16
	case 32:
		return BitWidthW32
	default:
		return BitWidthW64
	}
}

func embedBitVec(bits int, exact string) kernel.Term {
	wConst := embedBitWidth(bits)
	width := 64
	switch bits {
	case 8:
		width = 8
	case 16:
		width = 16
	case 32:
		width = 32
	}
	n := new(big.Int)
	if exact != "" {
		if _, ok := n.SetString(exact, 0); !ok {
			n.SetInt64(0)
		}
	}
	bitTerms := make([]kernel.Term, width)
	for i := 0; i < width; i++ {
		bitTerms[i] = kBool(n.Bit(i) == 1)
	}
	return kApps(kConst(BitVecMk), kConst(wConst), embedList(kConst(BoolType), bitTerms))
}

func (e *embedder) embedType(t coreir.Type) kernel.Term {
	switch t.Kind {
	case coreir.TypeBool:
		return kConst(TypeBool)
	case coreir.TypeInt8:
		return kApps(kConst(TypeInt), kConst(BitWidthW8), kBool(true))
	case coreir.TypeInt16:
		return kApps(kConst(TypeInt), kConst(BitWidthW16), kBool(true))
	case coreir.TypeInt32:
		return kApps(kConst(TypeInt), kConst(BitWidthW32), kBool(true))
	case coreir.TypeInt64:
		return kApps(kConst(TypeInt), kConst(BitWidthW64), kBool(true))
	case coreir.TypeUint8:
		return kApps(kConst(TypeInt), kConst(BitWidthW8), kBool(false))
	case coreir.TypeUint16:
		return kApps(kConst(TypeInt), kConst(BitWidthW16), kBool(false))
	case coreir.TypeUint32:
		return kApps(kConst(TypeInt), kConst(BitWidthW32), kBool(false))
	case coreir.TypeUint64:
		return kApps(kConst(TypeInt), kConst(BitWidthW64), kBool(false))
	case coreir.TypeUintptr:
		return kApps(kConst(TypeInt), kConst(embedBitWidth(t.Bits)), kBool(false))
	case coreir.TypeString:
		return kConst(TypeString)
	case coreir.TypeMutex:
		return kConst(TypeMutex)
	case coreir.TypeNamed:
		return kernel.App(kConst(TypeNamed), kNat(e.intern(t.Sym)))
	case coreir.TypeStruct:
		return kernel.App(kConst(TypeStruct), kNat(e.intern(t.Sym)))
	case coreir.TypeFunc:
		return kernel.App(kConst(TypeFunc), kNat(e.intern(t.Sym)))
	case coreir.TypeInterface:
		return kernel.App(kConst(TypeInterface), kNat(e.intern(t.Sym)))
	case coreir.TypePtr:
		elem := kConst(TypeInvalid)
		if t.Elem != nil {
			elem = e.embedType(*t.Elem)
		}
		return kernel.App(kConst(TypePtr), elem)
	case coreir.TypeArray:
		elem := kConst(TypeInvalid)
		if t.Elem != nil {
			elem = e.embedType(*t.Elem)
		}
		return kApps(kConst(TypeArray), kNat(int(t.Len)), elem)
	case coreir.TypeSlice:
		elem := kConst(TypeInvalid)
		if t.Elem != nil {
			elem = e.embedType(*t.Elem)
		}
		return kernel.App(kConst(TypeSlice), elem)
	case coreir.TypeChan:
		dir := ChanNone
		switch t.ChanDir {
		case coreir.ChanRecv:
			dir = ChanRecv
		case coreir.ChanSend:
			dir = ChanSend
		case coreir.ChanBoth:
			dir = ChanBoth
		}
		elem := kConst(TypeInvalid)
		if t.Elem != nil {
			elem = e.embedType(*t.Elem)
		}
		return kApps(kConst(TypeChan), kConst(dir), elem)
	default:
		return kConst(TypeInvalid)
	}
}

func (e *embedder) embedLit(lit *coreir.LitVal, ty coreir.Type) kernel.Term {
	if lit == nil {
		return kernel.App(kConst(LitBool), kBool(false))
	}
	switch lit.Kind {
	case coreir.LitBool:
		return kernel.App(kConst(LitBool), kBool(lit.Bool))
	case coreir.LitInt:
		bits := ty.Bits
		if bits == 0 {
			bits = 64
		}
		return kApps(kConst(LitInt), embedBitVec(bits, lit.Exact), kBool(ty.Signed))
	case coreir.LitString:
		return kernel.App(kConst(LitString), kNat(e.intern(lit.Text)))
	default:
		return kernel.App(kConst(LitString), kNat(e.intern(lit.Exact)))
	}
}

func (e *embedder) embedBinOp(op string) kernel.Term {
	switch op {
	case "+":
		return kConst(BinOpAdd)
	case "-":
		return kConst(BinOpSub)
	case "*":
		return kConst(BinOpMul)
	case "&":
		return kConst(BinOpAnd)
	case "|":
		return kConst(BinOpOr)
	case "^":
		return kConst(BinOpXor)
	case "==":
		return kConst(BinOpEq)
	case "!=":
		return kConst(BinOpNe)
	case "<":
		return kConst(BinOpLt)
	case "<=":
		return kConst(BinOpLe)
	case "&&":
		return kConst(BinOpLogAnd)
	case "||":
		return kConst(BinOpLogOr)
	default:
		return kernel.App(kConst(BinOpOther), kNat(e.intern(op)))
	}
}

func (e *embedder) embedUnOp(op string) kernel.Term {
	switch op {
	case "-":
		return kConst(UnOpNeg)
	case "!":
		return kConst(UnOpNot)
	case "^":
		return kConst(UnOpBitNot)
	case "*":
		return kConst(UnOpDeref)
	case "&":
		return kConst(UnOpAddr)
	default:
		return kernel.App(kConst(UnOpOther), kNat(e.intern(op)))
	}
}

func (e *embedder) embedCallKind(ck coreir.CallKind) kernel.Term {
	switch ck {
	case coreir.CallClosure:
		return kConst(CallClosure)
	case coreir.CallInterface:
		return kConst(CallInterface)
	case coreir.CallMutexLock:
		return kConst(CallMutexLock)
	case coreir.CallMutexUnlock:
		return kConst(CallMutexUnlock)
	case coreir.CallAtomic:
		return kConst(CallAtomic)
	case coreir.CallBuiltin:
		return kConst(CallBuiltin)
	default:
		return kConst(CallDirect)
	}
}

func (e *embedder) embedAtomicOp(op string) kernel.Term {
	switch op {
	case "Load", "LoadInt32", "LoadInt64", "LoadUint32", "LoadUint64", "LoadUintptr", "LoadPointer":
		return kConst(AtomicLoad)
	case "Store", "StoreInt32", "StoreInt64", "StoreUint32", "StoreUint64", "StoreUintptr", "StorePointer":
		return kConst(AtomicStore)
	case "AddInt32", "AddInt64", "AddUint32", "AddUint64", "AddUintptr":
		return kConst(AtomicAdd)
	case "Swap", "SwapInt32", "SwapInt64", "SwapUint32", "SwapUint64", "SwapUintptr", "SwapPointer":
		return kConst(AtomicSwap)
	case "CompareAndSwap", "CompareAndSwapInt32", "CompareAndSwapInt64", "CompareAndSwapUint32", "CompareAndSwapUint64", "CompareAndSwapUintptr", "CompareAndSwapPointer":
		return kConst(AtomicCAS)
	default:
		return kernel.App(kConst(AtomicOther), kNat(e.intern(op)))
	}
}

func (e *embedder) embedExpr(ex *coreir.Expr) kernel.Term {
	if ex == nil {
		return kConst(ExprInvalid)
	}
	switch ex.Kind {
	case coreir.ExprIdent:
		return kApps(kConst(ExprIdent), kNat(e.intern(firstNonEmpty(ex.Sym, ex.Name))), e.embedType(ex.Type))
	case coreir.ExprLit:
		return kernel.App(kConst(ExprLit), e.embedLit(ex.Lit, ex.Type))
	case coreir.ExprNil:
		return kernel.App(kConst(ExprNil), e.embedType(ex.Type))
	case coreir.ExprBinary:
		return kApps(kConst(ExprBinary), e.embedBinOp(ex.Op), e.embedExpr(ex.X), e.embedExpr(ex.Y))
	case coreir.ExprUnary:
		return kApps(kConst(ExprUnary), e.embedUnOp(ex.Op), e.embedExpr(ex.X))
	case coreir.ExprCall:
		args := make([]kernel.Term, len(ex.Args))
		for i := range ex.Args {
			args[i] = e.embedExpr(&ex.Args[i])
		}
		return kApps(kConst(ExprCall),
			e.embedCallKind(ex.CallKind),
			kNat(e.intern(ex.CalleeSym)),
			e.embedAtomicOp(ex.AtomicOp),
			embedList(kConst(ExprType), args),
		)
	case coreir.ExprSelector:
		return kApps(kConst(ExprSelector), e.embedExpr(ex.X), kNat(e.intern(ex.Sel)))
	case coreir.ExprIndex:
		return kApps(kConst(ExprIndex), e.embedExpr(ex.X), e.embedExpr(ex.Index))
	case coreir.ExprConv:
		return kApps(kConst(ExprConv), e.embedType(ex.Type), e.embedExpr(ex.X))
	case coreir.ExprMake:
		if ex.Type.Kind == coreir.TypeChan {
			elem := kConst(TypeInvalid)
			if ex.Type.Elem != nil {
				elem = e.embedType(*ex.Type.Elem)
			}
			return kApps(kConst(ExprMakeChan), elem, kNat(0))
		}
		return kernel.App(kConst(ExprOther), kNat(int(ex.Kind)))
	case coreir.ExprClosure:
		return kernel.App(kConst(ExprClosure), kNat(e.intern(ex.FuncSym)))
	case coreir.ExprRecv:
		return kernel.App(kConst(ExprRecv), e.embedExpr(ex.X))
	case coreir.ExprRecover:
		return kConst(ExprRecover)
	case coreir.ExprPanic:
		return kernel.App(kConst(ExprPanic), e.embedExpr(ex.X))
	case coreir.ExprClose:
		return kernel.App(kConst(ExprClose), e.embedExpr(ex.X))
	default:
		return kernel.App(kConst(ExprOther), kNat(int(ex.Kind)))
	}
}

func (e *embedder) embedStmts(stmts []coreir.Stmt) kernel.Term {
	if len(stmts) == 0 {
		return kConst(StmtSkip)
	}
	cur := e.embedStmt(stmts[len(stmts)-1])
	for i := len(stmts) - 2; i >= 0; i-- {
		cur = kApps(kConst(StmtSeq), e.embedStmt(stmts[i]), cur)
	}
	return cur
}

func (e *embedder) embedStmt(st coreir.Stmt) kernel.Term {
	switch st.Kind {
	case coreir.StmtDecl:
		id := 0
		ty := coreir.Type{}
		if st.Var != nil {
			id = e.intern(st.Var.Name)
			ty = st.Var.Type
		}
		init := kNone(kConst(ExprType))
		if st.Value != nil {
			init = kSome(kConst(ExprType), e.embedExpr(st.Value))
		}
		return kApps(kConst(StmtDecl), kNat(id), e.embedType(ty), init)
	case coreir.StmtAssign, coreir.StmtAssignOp:
		var lhs, rhs coreir.Expr
		if len(st.Lhs) > 0 {
			lhs = st.Lhs[0]
		}
		if len(st.Rhs) > 0 {
			rhs = st.Rhs[0]
		}
		return kApps(kConst(StmtAssign), e.embedExpr(&lhs), e.embedExpr(&rhs))
	case coreir.StmtExpr:
		if st.Expr != nil && st.Expr.Kind == coreir.ExprCall {
			if st.Expr.CallKind == coreir.CallMutexLock && len(st.Expr.Args) > 0 {
				return kernel.App(kConst(StmtLock), e.embedExpr(&st.Expr.Args[0]))
			}
			if st.Expr.CallKind == coreir.CallMutexUnlock && len(st.Expr.Args) > 0 {
				return kernel.App(kConst(StmtUnlock), e.embedExpr(&st.Expr.Args[0]))
			}
		}
		return kernel.App(kConst(StmtExpr), e.embedExpr(st.Expr))
	case coreir.StmtBlock:
		return e.embedStmts(st.Body)
	case coreir.StmtIf:
		return kApps(kConst(StmtIf), e.embedExpr(st.Cond), e.embedStmts(st.Body), e.embedStmts(st.Else))
	case coreir.StmtFor:
		cond := kNone(kConst(ExprType))
		if st.Cond != nil {
			cond = kSome(kConst(ExprType), e.embedExpr(st.Cond))
		}
		return kApps(kConst(StmtFor), cond, e.embedStmts(st.Body))
	case coreir.StmtSelect:
		armTy := kProd(kConst(CommOpType), kConst(StmtType))
		arms := make([]kernel.Term, 0, len(st.CommCases))
		for _, cc := range st.CommCases {
			comm := kConst(CommDefault)
			if cc.Comm != nil {
				switch cc.Comm.Kind {
				case coreir.StmtSend:
					comm = kApps(kConst(CommSend), e.embedExpr(cc.Comm.Chan), e.embedExpr(cc.Comm.Value))
				case coreir.StmtAssign:
					dst := 0
					if len(cc.Comm.Lhs) > 0 {
						dst = e.intern(firstNonEmpty(cc.Comm.Lhs[0].Sym, cc.Comm.Lhs[0].Name))
					}
					var ch *coreir.Expr
					if len(cc.Comm.Rhs) > 0 && cc.Comm.Rhs[0].Kind == coreir.ExprRecv {
						ch = cc.Comm.Rhs[0].X
					}
					comm = kApps(kConst(CommRecv), e.embedExpr(ch), kNat(dst))
				}
			}
			arms = append(arms, kPair(kConst(CommOpType), kConst(StmtType), comm, e.embedStmts(cc.Body)))
		}
		return kernel.App(kConst(StmtSelect), embedList(armTy, arms))
	case coreir.StmtReturn:
		res := kNone(kConst(ExprType))
		if len(st.Results) > 0 {
			res = kSome(kConst(ExprType), e.embedExpr(&st.Results[0]))
		}
		return kernel.App(kConst(StmtReturn), res)
	case coreir.StmtSend:
		return kApps(kConst(StmtSend), e.embedExpr(st.Chan), e.embedExpr(st.Value))
	case coreir.StmtClose:
		return kernel.App(kConst(StmtClose), e.embedExpr(st.Chan))
	case coreir.StmtGo:
		fid := 0
		var args []kernel.Term
		if st.Call != nil {
			fid = e.intern(st.Call.CalleeSym)
			args = make([]kernel.Term, len(st.Call.Args))
			for i := range st.Call.Args {
				args[i] = e.embedExpr(&st.Call.Args[i])
			}
		}
		return kApps(kConst(StmtGo), kNat(fid), embedList(kConst(ExprType), args))
	case coreir.StmtDefer:
		fid := 0
		var args []kernel.Term
		if st.Call != nil {
			fid = e.intern(st.Call.CalleeSym)
			args = make([]kernel.Term, len(st.Call.Args))
			for i := range st.Call.Args {
				args[i] = e.embedExpr(&st.Call.Args[i])
			}
		}
		return kApps(kConst(StmtDefer), kNat(fid), embedList(kConst(ExprType), args))
	case coreir.StmtPanic:
		return kernel.App(kConst(StmtPanic), e.embedExpr(st.Value))
	case coreir.StmtLabel:
		return kApps(kConst(StmtLabel), kNat(e.intern(st.Label)), e.embedStmts(st.Body))
	case coreir.StmtBranch:
		return kernel.App(kConst(StmtBranch), kNat(e.intern(st.Label)))
	default:
		return kConst(StmtSkip)
	}
}
