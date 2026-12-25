// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package opsem formalizes the Phase 1 Core Go IR, fixed-width bitvector
// arithmetic, vector-clock DRF-SC data-race-as-UB semantics, SC atomics,
// mutex/buffered-channel/unbuffered-rendezvous/select transitions, LIFO
// defer/panic/recover unwinding, and finite/infinite fairness-parameterized
// trace semantics purely as inductive types and transparent definitions inside
// cmd/verify's DTT kernel (zero logic axioms).
package opsem

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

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
	NatMax        = "Nat.max"
	NatMin        = "Nat.min"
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

	ListType    = "List"
	ListNil     = "List.nil"
	ListCons    = "List.cons"
	ListRec     = "List.rec"
	ListAppend  = "List.append"
	ListLength  = "List.length"
	ListIn      = "List.In"
	ListInHere  = "List.In.here"
	ListInThere = "List.In.there"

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
	BitsSign     = "CoreGo.bitsSign"
	BitsUltAux   = "CoreGo.bitsUltAux"
	BitsUlt      = "CoreGo.bitsUlt"
	BitsSlt      = "CoreGo.bitsSlt"

	BVAdd = "CoreGo.bvAdd"
	BVSub = "CoreGo.bvSub"
	BVMul = "CoreGo.bvMul"
	BVAnd = "CoreGo.bvAnd"
	BVOr  = "CoreGo.bvOr"
	BVXor = "CoreGo.bvXor"
	BVNot = "CoreGo.bvNot"
	BVNeg = "CoreGo.bvNeg"
	BVEqb = "CoreGo.bvEqb"
	BVLt  = "CoreGo.bvLt"
	BVLe          = "CoreGo.bvLe"
	NatMod        = "CoreGo.natMod"
	NatDiv2       = "CoreGo.natDiv2"
	NatMod2       = "CoreGo.natMod2"
	NatToBits     = "CoreGo.natToBits"
	NatToBV       = "CoreGo.natToBV"
	BVMod         = "CoreGo.bvMod"
	BVRem         = "CoreGo.bvRem"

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
	BinOpMod    = "CoreGo.BinOp.mod"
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
	ExprIdent    = "CoreGo.Expr.ident"  // local variable / parameter ID
	ExprGlobal   = "CoreGo.Expr.global" // global variable / heap address ID (disjoint from ExprIdent)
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
	CommOpRec   = "CoreGo.CommOp.rec"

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
	StmtReturnRun   = "CoreGo.Stmt.returnRun"
	StmtSend        = "CoreGo.Stmt.send"
	StmtClose       = "CoreGo.Stmt.close"
	StmtGo          = "CoreGo.Stmt.go"
	StmtDefer       = "CoreGo.Stmt.defer"
	StmtPanic       = "CoreGo.Stmt.panic"
	StmtPanicRun    = "CoreGo.Stmt.panicRun"
	StmtLock        = "CoreGo.Stmt.lock"
	StmtUnlock      = "CoreGo.Stmt.unlock"
	StmtAtomicStore = "CoreGo.Stmt.atomicStore"
	StmtAtomicLoad  = "CoreGo.Stmt.atomicLoad"
	StmtAtomicAdd   = "CoreGo.Stmt.atomicAdd"
	StmtAtomicCAS   = "CoreGo.Stmt.atomicCAS"
	StmtLabel       = "CoreGo.Stmt.label"
	StmtBranch      = "CoreGo.Stmt.branch"
	StmtAssert      = "CoreGo.Stmt.assert"
	StmtObserve     = "CoreGo.Stmt.observe"
	StmtCall        = "CoreGo.Stmt.call"
	StmtCallRun     = "CoreGo.Stmt.callRun"
	StmtForRun      = "CoreGo.Stmt.forRun"
	StmtRecvOk      = "CoreGo.Stmt.recvOk"
	StmtAllocStruct = "CoreGo.Stmt.allocStruct"
	StmtInitMutex   = "CoreGo.Stmt.initMutex"
	StmtMakeSlice   = "CoreGo.Stmt.makeSlice"
	StmtLen         = "CoreGo.Stmt.len"
	StmtCopy        = "CoreGo.Stmt.copy"
	StmtAtomicLoadPtr = "CoreGo.Stmt.atomicLoadPtr"
	StmtAtomicAddPtr  = "CoreGo.Stmt.atomicAddPtr"
	StmtRec         = "CoreGo.Stmt.rec"

	FuncType       = "CoreGo.Func"
	FuncMk         = "CoreGo.Func.mk"
	FuncRec        = "CoreGo.Func.rec"
	FuncSymId      = "CoreGo.Func.symId"
	FuncParams     = "CoreGo.Func.params"
	FuncBody       = "CoreGo.Func.body"
	GlobalType     = "CoreGo.Global"
	GlobalMk       = "CoreGo.Global.mk"
	GlobalRec      = "CoreGo.Global.rec"
	GlobalSymId    = "CoreGo.Global.symId"
	GlobalTy       = "CoreGo.Global.ty"
	GlobalInit     = "CoreGo.Global.init"
	ProgramType    = "CoreGo.Program"
	ProgramMk      = "CoreGo.Program.mk"
	ProgramRec     = "CoreGo.Program.rec"
	ProgramGlobals = "CoreGo.Program.globals"
	ProgramFuncs   = "CoreGo.Program.funcs"
	LookupFunc     = "CoreGo.lookupFunc"

	// Vector clocks for happens-before DRF-SC tracking.
	VClockType = "CoreGo.VClock"
	VCMapType  = "CoreGo.VCMap"
	VCGet      = "CoreGo.vcGet"
	VCSet      = "CoreGo.vcSet"
	VCTick     = "CoreGo.vcTick"
	VCJoin     = "CoreGo.vcJoin"
	VCMapGet   = "CoreGo.vcMapGet"
	VCMapSet   = "CoreGo.vcMapSet"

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
	MutexUnlocked  = "CoreGo.MutexState.unlocked" // (releaseVC : VClock)
	MutexLocked    = "CoreGo.MutexState.locked"   // (owner : Nat)

	ChanStateType    = "CoreGo.ChanState"
	ChanStateMk      = "CoreGo.ChanState.mk" // (cap : Nat) (closed : Bool) (buf : List (Prod Val VClock)) (closeVC : VClock)
	ChanStateRec     = "CoreGo.ChanState.rec"
	ChanStateCap     = "CoreGo.ChanState.cap"
	ChanStateClosed  = "CoreGo.ChanState.closed"
	ChanStateBuf     = "CoreGo.ChanState.buf"
	ChanStateCloseVC = "CoreGo.ChanState.closeVC"

	AccessKindType = "CoreGo.AccessKind"
	AccRead        = "CoreGo.AccessKind.read"
	AccWrite       = "CoreGo.AccessKind.write"
	AccAtomicRead  = "CoreGo.AccessKind.atomicRead"
	AccAtomicWrite = "CoreGo.AccessKind.atomicWrite"
	AccessKindRec  = "CoreGo.AccessKind.rec"
	AccIsAtomic    = "CoreGo.AccessKind.isAtomic"
	AccIsWrite     = "CoreGo.AccessKind.isWrite"

	AccessType = "CoreGo.Access"
	AccessMk   = "CoreGo.Access.mk" // (tid : Nat) (addr : Nat) (kind : AccessKind) (time : Nat)
	AccessRec  = "CoreGo.Access.rec"
	AccessTid  = "CoreGo.Access.tid"
	AccessAddr = "CoreGo.Access.addr"
	AccessKind = "CoreGo.Access.kind"
	AccessTime = "CoreGo.Access.time"

	DeferFrameType = "CoreGo.DeferFrame"
	DeferFrameMk   = "CoreGo.DeferFrame.mk"

	CallFrameType = "CoreGo.CallFrame"
	CallFrameMk   = "CoreGo.CallFrame.mk" // (dsts : List Nat) (savedLocals : Heap) (savedDefers : List DeferFrame) (savedPan : PanicState)

	PanicStateType = "CoreGo.PanicState"
	PanicNone      = "CoreGo.PanicState.none"
	PanicSome      = "CoreGo.PanicState.panicking"

	AssertFailedMsgId = "CoreGo.assertFailedMsg"
	AssertFailedVal   = "CoreGo.assertFailedVal"
	AssertFailedExpr  = "CoreGo.assertFailedExpr"

	ZeroBits  = "CoreGo.zeroBits"
	LitToVal  = "CoreGo.litToVal"
	ZeroVal   = "CoreGo.zeroVal"
	BitsToNat = "CoreGo.bitsToNat"
	BVToNat   = "CoreGo.bvToNat"

	HeapType      = "CoreGo.Heap"
	HeapLookup    = "CoreGo.heapLookup"
	HeapWrite     = "CoreGo.heapWrite"
	InitSliceHeap = "CoreGo.initSliceHeap"
	CopySliceHeap = "CoreGo.copySliceHeap"
	WriteOptLocal = "CoreGo.writeOptLocal"
	BindParams    = "CoreGo.bindParams"
	MutexLookup   = "CoreGo.mutexLookup"
	MutexWrite    = "CoreGo.mutexWrite"
	ChanLookup    = "CoreGo.chanLookup"
	ChanWrite     = "CoreGo.chanWrite"

	AccessConflict = "CoreGo.accessConflict"
	HasDataRace    = "CoreGo.hasDataRace"
	TidInThreads   = "CoreGo.tidInThreads"

	GlobalStateType = "CoreGo.GlobalState"
	GlobalStateMk   = "CoreGo.GlobalState.mk" // (heap, mutexes, chans, atomicVC, pending, nextAddr, obs)
	GlobalStateRec  = "CoreGo.GlobalState.rec"
	GlobalHeap      = "CoreGo.GlobalState.heap"
	GlobalMutexes   = "CoreGo.GlobalState.mutexes"
	GlobalChans     = "CoreGo.GlobalState.chans"
	GlobalAtomicVC  = "CoreGo.GlobalState.atomicVC"
	GlobalPending   = "CoreGo.GlobalState.pending"
	GlobalNextAddr  = "CoreGo.GlobalState.nextAddr"
	GlobalObs       = "CoreGo.GlobalState.obs"

	LocalStateType = "CoreGo.LocalState"
	LocalStateMk   = "CoreGo.LocalState.mk" // (locals, defers, panic, vc, frames)
	LocalStateRec  = "CoreGo.LocalState.rec"
	LocalLocals    = "CoreGo.LocalState.locals"
	LocalDefers    = "CoreGo.LocalState.defers"
	LocalPanic     = "CoreGo.LocalState.panic"
	LocalVC        = "CoreGo.LocalState.vc"
	LocalFrames    = "CoreGo.LocalState.frames"

	ConfigType     = "CoreGo.Config"
	ConfigRunning  = "CoreGo.Config.running"
	ConfigUB       = "CoreGo.Config.ub"
	ConfigReturned = "CoreGo.Config.returned"
	ConfigPanicked = "CoreGo.Config.panicked"

	ThreadStateType = "CoreGo.ThreadState"
	ThreadStateMk   = "CoreGo.ThreadState.mk"
	ThreadStateRec  = "CoreGo.ThreadState.rec"
	ThreadTid       = "CoreGo.ThreadState.tid"

	SysStateType = "CoreGo.SysState"
	SysStateMk   = "CoreGo.SysState.mk"
	SysStateRec  = "CoreGo.SysState.rec"

	SysConfigType       = "CoreGo.SysConfig"
	SysConfigRunning    = "CoreGo.SysConfig.running"
	SysConfigUB         = "CoreGo.SysConfig.ub"
	SysConfigTerminated = "CoreGo.SysConfig.terminated"
	SysConfigPanicked   = "CoreGo.SysConfig.panicked"
	SysConfigRec        = "CoreGo.SysConfig.rec"

	// Evaluation and readiness helpers.
	EvalBinOp    = "CoreGo.evalBinOp"
	EvalUnOp     = "CoreGo.evalUnOp"
	EvalExpr     = "CoreGo.evalExpr"
	EvalExprList = "CoreGo.evalExprList"
	CommReady    = "CoreGo.commReady"
	NoCommReady  = "CoreGo.noCommReady"

	// Pure Prop witness/big-step inductives keeping Step/SysStep compact
	// (avoids kernel/inductive.go checkNoOccurrence unfolding depth limits).
	BitsAddRel         = "CoreGo.BitsAddRel"
	BitsAddRelNil      = "CoreGo.BitsAddRel.nil"
	BitsAddRelCons0    = "CoreGo.BitsAddRel.cons0"
	BitsAddRelCons1    = "CoreGo.BitsAddRel.cons1"
	NatBeqEq           = "CoreGo.NatBeqEq"
	NatBeqEqMk         = "CoreGo.NatBeqEq.mk"
	NatLtbEq           = "CoreGo.NatLtbEq"
	NatLtbEqMk         = "CoreGo.NatLtbEq.mk"
	EvalEq             = "CoreGo.EvalEq"
	EvalEqIdent        = "CoreGo.EvalEq.ident"
	EvalEqGlobal       = "CoreGo.EvalEq.global"
	EvalEqLitBool      = "CoreGo.EvalEq.litBool"
	EvalEqLitInt       = "CoreGo.EvalEq.litInt"
	EvalEqLitString    = "CoreGo.EvalEq.litString"
	EvalEqNil          = "CoreGo.EvalEq.nil"
	EvalEqClosure      = "CoreGo.EvalEq.closure"
	EvalEqConv         = "CoreGo.EvalEq.conv"
	EvalEqBinary       = "CoreGo.EvalEq.binary"
	EvalEqUnary        = "CoreGo.EvalEq.unary"
	EvalUnOpEq         = "CoreGo.EvalUnOpEq"
	EvalUnOpEqMk       = "CoreGo.EvalUnOpEq.mk"
	EvalListEq         = "CoreGo.EvalListEq"
	EvalListEqNil      = "CoreGo.EvalListEq.nil"
	EvalListEqCons     = "CoreGo.EvalListEq.cons"
	EvalBinOpEq        = "CoreGo.EvalBinOpEq"
	EvalBinOpEqAdd     = "CoreGo.EvalBinOpEq.add"
	EvalBinOpEqSub     = "CoreGo.EvalBinOpEq.sub"
	EvalBinOpEqMod     = "CoreGo.EvalBinOpEq.mod"
	EvalBinOpEqEq      = "CoreGo.EvalBinOpEq.eq"
	EvalBinOpEqNe      = "CoreGo.EvalBinOpEq.ne"
	EvalBinOpEqLt      = "CoreGo.EvalBinOpEq.lt"
	EvalBinOpEqLe      = "CoreGo.EvalBinOpEq.le"
	EvalBinOpEqLogAnd  = "CoreGo.EvalBinOpEq.logAnd"
	EvalBinOpEqLogOr   = "CoreGo.EvalBinOpEq.logOr"
	HeapLookupEq       = "CoreGo.HeapLookupEq"
	HeapLookupEqMk     = "CoreGo.HeapLookupEq.mk"
	HeapWriteEq        = "CoreGo.HeapWriteEq"
	HeapWriteEqMk      = "CoreGo.HeapWriteEq.mk"
	InitSliceHeapEq    = "CoreGo.InitSliceHeapEq"
	InitSliceHeapEqMk  = "CoreGo.InitSliceHeapEq.mk"
	CopySliceHeapEq    = "CoreGo.CopySliceHeapEq"
	CopySliceHeapEqMk  = "CoreGo.CopySliceHeapEq.mk"
	WriteOptLocalEq    = "CoreGo.WriteOptLocalEq"
	WriteOptLocalEqMk  = "CoreGo.WriteOptLocalEq.mk"
	NatAddEq           = "CoreGo.NatAddEq"
	NatAddEqMk         = "CoreGo.NatAddEq.mk"
	NatMinEq           = "CoreGo.NatMinEq"
	NatMinEqMk         = "CoreGo.NatMinEq.mk"
	NatToBVEq          = "CoreGo.NatToBVEq"
	NatToBVEqMk        = "CoreGo.NatToBVEq.mk"
	BVToNatEq          = "CoreGo.BVToNatEq"
	BVToNatEqMk        = "CoreGo.BVToNatEq.mk"
	ZeroValEq          = "CoreGo.ZeroValEq"
	ZeroValEqMk        = "CoreGo.ZeroValEq.mk"
	MutexLookupEq      = "CoreGo.MutexLookupEq"
	MutexLookupEqMk    = "CoreGo.MutexLookupEq.mk"
	MutexWriteEq       = "CoreGo.MutexWriteEq"
	MutexWriteEqMk     = "CoreGo.MutexWriteEq.mk"
	ChanLookupEq       = "CoreGo.ChanLookupEq"
	ChanLookupEqMk     = "CoreGo.ChanLookupEq.mk"
	ChanWriteEq        = "CoreGo.ChanWriteEq"
	ChanWriteEqMk      = "CoreGo.ChanWriteEq.mk"
	VCJoinEq           = "CoreGo.VCJoinEq"
	VCJoinEqMk         = "CoreGo.VCJoinEq.mk"
	VCTickEq           = "CoreGo.VCTickEq"
	VCTickEqMk         = "CoreGo.VCTickEq.mk"
	VCGetEq            = "CoreGo.VCGetEq"
	VCGetEqMk          = "CoreGo.VCGetEq.mk"
	VCMapGetEq         = "CoreGo.VCMapGetEq"
	VCMapGetEqMk       = "CoreGo.VCMapGetEq.mk"
	VCMapSetEq         = "CoreGo.VCMapSetEq"
	VCMapSetEqMk       = "CoreGo.VCMapSetEq.mk"
	ConflictEq         = "CoreGo.ConflictEq"
	ConflictEqMk       = "CoreGo.ConflictEq.mk"
	HasRaceEq          = "CoreGo.HasRaceEq"
	HasRaceEqNil       = "CoreGo.HasRaceEq.nil"
	HasRaceEqCons      = "CoreGo.HasRaceEq.cons"
	FuncLookupEq       = "CoreGo.FuncLookupEq"
	FuncLookupEqMk     = "CoreGo.FuncLookupEq.mk"
	BindParamsEq       = "CoreGo.BindParamsEq"
	BindParamsEqNilL   = "CoreGo.BindParamsEq.nilL"
	BindParamsEqNilR   = "CoreGo.BindParamsEq.nilR"
	BindParamsEqCons   = "CoreGo.BindParamsEq.cons"
	TidInEq            = "CoreGo.TidInEq"
	TidInEqMk          = "CoreGo.TidInEq.mk"
	CommReadyEq        = "CoreGo.CommReadyEq"
	CommReadyEqDefault = "CoreGo.CommReadyEq.default"
	CommReadyEqSend    = "CoreGo.CommReadyEq.send"
	CommReadyEqRecv    = "CoreGo.CommReadyEq.recv"
	NoCommReadyEq      = "CoreGo.NoCommReadyEq"
	NoCommReadyEqNil   = "CoreGo.NoCommReadyEq.nil"
	NoCommReadyEqCons  = "CoreGo.NoCommReadyEq.cons"
	LenLtbEq           = "CoreGo.LenLtbEq"
	LenLtbEqMk         = "CoreGo.LenLtbEq.mk"
	NotTidEq           = "CoreGo.NotTidEq"
	NotTidEqMk         = "CoreGo.NotTidEq.mk"

	CanSeqLeft                = "CoreGo.canSeqLeft"
	CanSeqLeftEq              = "CoreGo.CanSeqLeftEq"
	CanSeqLeftEqMk            = "CoreGo.CanSeqLeftEq.mk"
	NoExprGlobalRace          = "CoreGo.NoExprGlobalRace"
	NoExprGlobalRaceIdent     = "CoreGo.NoExprGlobalRace.ident"
	NoExprGlobalRaceGlobal    = "CoreGo.NoExprGlobalRace.global"
	NoExprGlobalRaceLit       = "CoreGo.NoExprGlobalRace.lit"
	NoExprGlobalRaceNil       = "CoreGo.NoExprGlobalRace.nil"
	NoExprGlobalRaceClos      = "CoreGo.NoExprGlobalRace.closure"
	NoExprGlobalRaceConv      = "CoreGo.NoExprGlobalRace.conv"
	NoExprGlobalRaceBin       = "CoreGo.NoExprGlobalRace.binary"
	NoExprGlobalRaceUn        = "CoreGo.NoExprGlobalRace.unary"
	NoExprListGlobalRace      = "CoreGo.NoExprListGlobalRace"
	NoExprListGlobalRaceNil   = "CoreGo.NoExprListGlobalRace.nil"
	NoExprListGlobalRaceCons  = "CoreGo.NoExprListGlobalRace.cons"
	HasExprGlobalRace         = "CoreGo.HasExprGlobalRace"
	HasExprGlobalRaceGlob     = "CoreGo.HasExprGlobalRace.global"
	HasExprGlobalRaceConv     = "CoreGo.HasExprGlobalRace.conv"
	HasExprGlobalRaceBinL     = "CoreGo.HasExprGlobalRace.binaryL"
	HasExprGlobalRaceBinR     = "CoreGo.HasExprGlobalRace.binaryR"
	HasExprGlobalRaceUn       = "CoreGo.HasExprGlobalRace.unary"
	HasExprListGlobalRace     = "CoreGo.HasExprListGlobalRace"
	HasExprListGlobalRaceHead = "CoreGo.HasExprListGlobalRace.head"
	HasExprListGlobalRaceTail = "CoreGo.HasExprListGlobalRace.tail"
	NoCopySliceRace           = "CoreGo.NoCopySliceRace"
	NoCopySliceRaceNil        = "CoreGo.NoCopySliceRace.nil"
	NoCopySliceRaceCons       = "CoreGo.NoCopySliceRace.cons"
	HasCopySliceRace          = "CoreGo.HasCopySliceRace"
	HasCopySliceRaceHeadRead  = "CoreGo.HasCopySliceRace.headRead"
	HasCopySliceRaceHeadWrite = "CoreGo.HasCopySliceRace.headWrite"
	HasCopySliceRaceTail      = "CoreGo.HasCopySliceRace.tail"

	// Thread-local and multi-threaded step relations (both parameterized by Program).
	Step                   = "CoreGo.Step"
	StepSeqLeft            = "CoreGo.Step.stepSeqLeft"
	StepSeqUB              = "CoreGo.Step.stepSeqUB"
	StepSeqSkip            = "CoreGo.Step.stepSeqSkip"
	StepSeqAbortPanic      = "CoreGo.Step.stepSeqAbortPanic"
	StepSeqAbortReturn     = "CoreGo.Step.stepSeqAbortReturn"
	StepAssignLocal        = "CoreGo.Step.stepAssignLocal"
	StepAssignLocalRace    = "CoreGo.Step.stepAssignLocalExprRace"
	StepAssignGlobalRace   = "CoreGo.Step.stepAssignGlobalRace"
	StepAssignGlobalERace  = "CoreGo.Step.stepAssignGlobalExprRace"
	StepAssignGlobalOK     = "CoreGo.Step.stepAssignGlobalOK"
	StepReadGlobalRace     = "CoreGo.Step.stepReadGlobalRace"
	StepReadGlobalOK       = "CoreGo.Step.stepReadGlobalOK"
	StepIfTrue             = "CoreGo.Step.stepIfTrue"
	StepIfFalse            = "CoreGo.Step.stepIfFalse"
	StepIfExprRace         = "CoreGo.Step.stepIfExprRace"
	StepForTrue            = "CoreGo.Step.stepForTrue"
	StepForFalse           = "CoreGo.Step.stepForFalse"
	StepForUncond          = "CoreGo.Step.stepForUncond"
	StepAtomicLoad         = "CoreGo.Step.stepAtomicLoad"
	StepAtomicLoadRace     = "CoreGo.Step.stepAtomicLoadRace"
	StepAtomicStore        = "CoreGo.Step.stepAtomicStore"
	StepAtomicStoreRace    = "CoreGo.Step.stepAtomicStoreRace"
	StepAtomicAdd          = "CoreGo.Step.stepAtomicAdd"
	StepAtomicAddRace      = "CoreGo.Step.stepAtomicAddRace"
	StepAtomicCASOk        = "CoreGo.Step.stepAtomicCASOk"
	StepAtomicCASFail      = "CoreGo.Step.stepAtomicCASFail"
	StepAtomicCASOkRace    = "CoreGo.Step.stepAtomicCASOkRace"
	StepAtomicCASFailRace  = "CoreGo.Step.stepAtomicCASFailRace"
	StepMutexLock          = "CoreGo.Step.stepMutexLock"
	StepMutexUnlock        = "CoreGo.Step.stepMutexUnlock"
	StepMutexUnlockUB      = "CoreGo.Step.stepMutexUnlockUB"
	StepMutexUnlockOtherUB = "CoreGo.Step.stepMutexUnlockOtherUB"
	StepChanSend           = "CoreGo.Step.stepChanSend"
	StepChanSendClosedUB   = "CoreGo.Step.stepChanSendClosedUB"
	StepChanRecv           = "CoreGo.Step.stepChanRecv"
	StepChanRecvClosed     = "CoreGo.Step.stepChanRecvClosed"
	StepChanClose          = "CoreGo.Step.stepChanClose"
	StepChanCloseClosedUB  = "CoreGo.Step.stepChanCloseClosedUB"
	StepSelectDefault      = "CoreGo.Step.stepSelectDefault"
	StepSelectSend         = "CoreGo.Step.stepSelectSend"
	StepSelectRecv         = "CoreGo.Step.stepSelectRecv"
	StepDeferPush          = "CoreGo.Step.stepDeferPush"
	StepReturnStart        = "CoreGo.Step.stepReturnStart"
	StepReturnVoidStart    = "CoreGo.Step.stepReturnVoidStart"
	StepReturnRunDefer     = "CoreGo.Step.stepReturnRunDefer"
	StepReturnDone         = "CoreGo.Step.stepReturnDone"
	StepReturnVoidDone     = "CoreGo.Step.stepReturnVoidDone"
	StepPanic              = "CoreGo.Step.stepPanic"
	StepPanicRunDefer      = "CoreGo.Step.stepPanicRunDefer"
	StepPanicRecovered     = "CoreGo.Step.stepPanicRecovered"
	StepPanicUncaught      = "CoreGo.Step.stepPanicUncaught"
	StepRecover            = "CoreGo.Step.stepRecover"
	StepDeclInit           = "CoreGo.Step.stepDeclInit"
	StepDeclInitRace       = "CoreGo.Step.stepDeclInitRace"
	StepDeclZero           = "CoreGo.Step.stepDeclZero"
	StepExprSkip           = "CoreGo.Step.stepExprSkip"
	StepExprRace           = "CoreGo.Step.stepExprRace"
	StepAssertTrue         = "CoreGo.Step.stepAssertTrue"
	StepAssertFalsePanic   = "CoreGo.Step.stepAssertFalsePanic"
	StepAssertRace         = "CoreGo.Step.stepAssertRace"
	StepObserve            = "CoreGo.Step.stepObserve"
	StepObserveRace        = "CoreGo.Step.stepObserveRace"
	StepCall               = "CoreGo.Step.stepCall"
	StepCallRace           = "CoreGo.Step.stepCallRace"
	StepCallRunStep        = "CoreGo.Step.stepCallRunStep"
	StepCallRunUB          = "CoreGo.Step.stepCallRunUB"
	StepCallRunReturn      = "CoreGo.Step.stepCallRunReturn"
	StepCallRunReturnRace  = "CoreGo.Step.stepCallRunReturnRace"
	StepCallRunReturnVoid  = "CoreGo.Step.stepCallRunReturnVoid"
	StepCallRunSkip        = "CoreGo.Step.stepCallRunSkip"
	StepCallRunSkipDefer   = "CoreGo.Step.stepCallRunSkipDefer"
	StepCallRunPanic       = "CoreGo.Step.stepCallRunPanic"
	StepReadFieldOK        = "CoreGo.Step.stepReadFieldOK"
	StepReadFieldRace      = "CoreGo.Step.stepReadFieldRace"
	StepReadFieldBaseRace  = "CoreGo.Step.stepReadFieldBaseRace"
	StepWriteFieldOK       = "CoreGo.Step.stepWriteFieldOK"
	StepWriteFieldRace     = "CoreGo.Step.stepWriteFieldRace"
	StepWriteFieldBaseRace = "CoreGo.Step.stepWriteFieldBaseRace"
	StepWriteFieldERace    = "CoreGo.Step.stepWriteFieldExprRace"
	StepReadIndexOK        = "CoreGo.Step.stepReadIndexOK"
	StepReadIndexRace      = "CoreGo.Step.stepReadIndexRace"
	StepReadIndexBaseRace  = "CoreGo.Step.stepReadIndexBaseRace"
	StepReadIndexIdxRace   = "CoreGo.Step.stepReadIndexIdxRace"
	StepWriteIndexOK       = "CoreGo.Step.stepWriteIndexOK"
	StepWriteIndexRace     = "CoreGo.Step.stepWriteIndexRace"
	StepWriteIndexBaseRace = "CoreGo.Step.stepWriteIndexBaseRace"
	StepWriteIndexIdxRace  = "CoreGo.Step.stepWriteIndexIdxRace"
	StepWriteIndexERace    = "CoreGo.Step.stepWriteIndexExprRace"
	StepSeqBranch          = "CoreGo.Step.stepSeqBranch"
	StepForRunStep         = "CoreGo.Step.stepForRunStep"
	StepForRunUB           = "CoreGo.Step.stepForRunUB"
	StepForRunSkip         = "CoreGo.Step.stepForRunSkip"
	StepForRunBreak        = "CoreGo.Step.stepForRunBreak"
	StepForRunReturn       = "CoreGo.Step.stepForRunReturn"
	StepForRunPanic        = "CoreGo.Step.stepForRunPanic"
	StepMakeChan           = "CoreGo.Step.stepMakeChan"
	StepChanRecvOk         = "CoreGo.Step.stepChanRecvOk"
	StepChanRecvOkClosed   = "CoreGo.Step.stepChanRecvOkClosed"
	StepAllocStruct        = "CoreGo.Step.stepAllocStruct"
	StepInitMutex          = "CoreGo.Step.stepInitMutex"
	StepMakeSlice          = "CoreGo.Step.stepMakeSlice"
	StepLen                = "CoreGo.Step.stepLen"
	StepLenNil             = "CoreGo.Step.stepLenNil"
	StepCopy               = "CoreGo.Step.stepCopy"
	StepAtomicLoadPtr      = "CoreGo.Step.stepAtomicLoadPtr"
	StepAtomicLoadPtrRace  = "CoreGo.Step.stepAtomicLoadPtrRace"
	StepAtomicLoadPtrBRace = "CoreGo.Step.stepAtomicLoadPtrBaseRace"
	StepAtomicAddPtr       = "CoreGo.Step.stepAtomicAddPtr"
	StepAtomicAddPtrRace   = "CoreGo.Step.stepAtomicAddPtrRace"
	StepAtomicAddPtrBRace  = "CoreGo.Step.stepAtomicAddPtrBaseRace"
	StepAtomicAddPtrDRace  = "CoreGo.Step.stepAtomicAddPtrDeltaRace"
	StepReturnDoneRace     = "CoreGo.Step.stepReturnDoneRace"
	StepInitMutexBRace     = "CoreGo.Step.stepInitMutexBaseRace"
	StepMakeSliceNegPanic  = "CoreGo.Step.stepMakeSliceNegPanic"
	StepMakeSliceLRace     = "CoreGo.Step.stepMakeSliceLenRace"
	StepLenRace            = "CoreGo.Step.stepLenRace"
	StepCopyNilDst         = "CoreGo.Step.stepCopyNilDst"
	StepCopyNilSrc         = "CoreGo.Step.stepCopyNilSrc"
	StepCopyDRace          = "CoreGo.Step.stepCopyDstRace"
	StepCopySRace          = "CoreGo.Step.stepCopySrcRace"
	StepCopyElemRace       = "CoreGo.Step.stepCopyElemRace"

	// Unbuffered rendezvous match predicates for SysStep.
	SendMatch     = "CoreGo.SendMatch"
	SendMatchStmt = "CoreGo.SendMatch.stmt"
	SendMatchSeq  = "CoreGo.SendMatch.seq"
	SendMatchSel  = "CoreGo.SendMatch.select"
	RecvMatch     = "CoreGo.RecvMatch"
	RecvMatchStmt = "CoreGo.RecvMatch.stmt"
	RecvMatchSeq  = "CoreGo.RecvMatch.seq"
	RecvMatchSel  = "CoreGo.RecvMatch.select"

	// Contextual spawn match predicate for SysStep.spawn / SysStep.spawnRace.
	GoMatch        = "CoreGo.GoMatch"
	GoMatchStmt    = "CoreGo.GoMatch.stmt"
	GoMatchSeq     = "CoreGo.GoMatch.seq"
	GoMatchCallRun = "CoreGo.GoMatch.callRun"
	GoMatchForRun  = "CoreGo.GoMatch.forRun"

	SysStep             = "CoreGo.SysStep"
	SysStepThread       = "CoreGo.SysStep.thread"
	SysStepUB           = "CoreGo.SysStep.ub"
	SysStepRendezvous   = "CoreGo.SysStep.rendezvous"
	SysStepSpawn        = "CoreGo.SysStep.spawn"
	SysStepSpawnRace    = "CoreGo.SysStep.spawnRace"
	SysStepDoneSkip     = "CoreGo.SysStep.doneSkip"
	SysStepDoneReturned = "CoreGo.SysStep.doneReturned"
	SysStepPanicked     = "CoreGo.SysStep.panicked"
	SysStepTerminate    = "CoreGo.SysStep.terminate"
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
		registerWitnesses,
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

func kVar(i int) kernel.Term                             { return kernel.Var(i) }
func kPi(name string, ty, body kernel.Term) kernel.Term  { return kernel.Pi(name, ty, body) }
func kLam(name string, ty, body kernel.Term) kernel.Term { return kernel.Lam(name, ty, body) }

func kEq(lvl kernel.Level, ty, a, b kernel.Term) kernel.Term {
	return kApps(kConst("Eq", lvl), ty, a, b)
}

func kOpt(ty kernel.Term) kernel.Term          { return kernel.App(kConst(OptionType), ty) }
func kNone(ty kernel.Term) kernel.Term         { return kernel.App(kConst(OptionNone), ty) }
func kSome(ty, v kernel.Term) kernel.Term      { return kApps(kConst(OptionSome), ty, v) }
func kProd(a, b kernel.Term) kernel.Term       { return kApps(kConst(ProdType), a, b) }
func kPair(a, b, x, y kernel.Term) kernel.Term { return kApps(kConst(ProdMk), a, b, x, y) }
func kList(ty kernel.Term) kernel.Term         { return kernel.App(kConst(ListType), ty) }
func kNil(ty kernel.Term) kernel.Term          { return kernel.App(kConst(ListNil), ty) }
func kCons(ty, h, t kernel.Term) kernel.Term   { return kApps(kConst(ListCons), ty, h, t) }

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

// addEqWitness registers a 1-constructor Prop inductive whose return index
// ties the last binder to the value of fn applied to the preceding binders.
// This keeps Step/SysStep constructor types shallow for checkNoOccurrence
// while remaining 100% pure (zero axioms) and eliminating to Eq via .rec.
func addEqWitness(env *kernel.Env, name, ctorName string, argTys []kernel.Term, resTy kernel.Term, bodyFn func(args []kernel.Term) kernel.Term) error {
	n := len(argTys)
	ty := kArrows(append(append([]kernel.Term{}, argTys...), resTy, tProp)...)
	args := make([]kernel.Term, n)
	for i := 0; i < n; i++ {
		args[i] = kVar(n - 1 - i)
	}
	cArgs := append(append([]kernel.Term{}, args...), bodyFn(args))
	ctorBody := kApps(kConst(name), cArgs...)
	for i := n - 1; i >= 0; i-- {
		ctorBody = kPi(fmt.Sprintf("a%d", i), argTys[i], ctorBody)
	}
	return env.AddInductive(kernel.InductiveDecl{
		Name:  name,
		Type:  ty,
		Ctors: []kernel.CtorDecl{{Name: ctorName, Type: ctorBody}},
	})
}

func registerFoundations(env *kernel.Env) error {
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:  TrueType,
		Type:  tProp,
		Ctors: []kernel.CtorDecl{{Name: TrueIntro, Type: kConst(TrueType)}},
	}); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{Name: FalseType, Type: tProp}); err != nil {
		return err
	}
	if err := env.AddDef(Not, kArrows(tProp, tProp), kLam("P", tProp, kernel.Arrow(kVar(0), kConst(FalseType))), nil); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      And,
		NumParams: 2,
		Type:      kArrows(tProp, tProp, tProp),
		Ctors: []kernel.CtorDecl{{
			Name: AndIntro,
			Type: kPi("A", tProp, kPi("B", tProp,
				kernel.Arrow(kVar(1), kernel.Arrow(kVar(0), kApps(kConst(And), kVar(1), kVar(0)))),
			)),
		}},
	}); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      Or,
		NumParams: 2,
		Type:      kArrows(tProp, tProp, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: OrInl, Type: kPi("A", tProp, kPi("B", tProp, kernel.Arrow(kVar(1), kApps(kConst(Or), kVar(1), kVar(0)))))},
			{Name: OrInr, Type: kPi("A", tProp, kPi("B", tProp, kernel.Arrow(kVar(0), kApps(kConst(Or), kVar(1), kVar(0)))))},
		},
	}); err != nil {
		return err
	}
	if err := env.AddDef(Iff, kArrows(tProp, tProp, tProp),
		kLam("A", tProp, kLam("B", tProp,
			kApps(kConst(And), kernel.Arrow(kVar(1), kVar(0)), kernel.Arrow(kVar(0), kVar(1))),
		)), nil); err != nil {
		return err
	}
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
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:        Exists,
		LevelParams: []string{"u"},
		NumParams:   2,
		Type:        kPi("α", kernel.Sort(u), kPi("P", kernel.Arrow(kVar(0), tProp), tProp)),
		Ctors: []kernel.CtorDecl{{
			Name: ExistsMk,
			Type: kPi("α", kernel.Sort(u), kPi("P", kernel.Arrow(kVar(0), tProp), kPi("w", kVar(1),
				kernel.Arrow(kernel.App(kVar(1), kVar(0)), kApps(kConst(Exists, u), kVar(2), kVar(1))),
			))),
		}},
	}); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:  UnitType,
		Type:  tType,
		Ctors: []kernel.CtorDecl{{Name: UnitVal, Type: kConst(UnitType)}},
	}); err != nil {
		return err
	}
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
	if err := env.AddDef(BoolNot, kArrows(boolTy, boolTy),
		kLam("b", boolTy, kIfBool(boolTy, kVar(0), kConst(BoolFalse), kConst(BoolTrue))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BoolAnd, kArrows(boolTy, boolTy, boolTy),
		kLam("a", boolTy, kLam("b", boolTy, kIfBool(boolTy, kVar(1), kVar(0), kConst(BoolFalse)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BoolOr, kArrows(boolTy, boolTy, boolTy),
		kLam("a", boolTy, kLam("b", boolTy, kIfBool(boolTy, kVar(1), kConst(BoolTrue), kVar(0)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BoolXor, kArrows(boolTy, boolTy, boolTy),
		kLam("a", boolTy, kLam("b", boolTy, kIfBool(boolTy, kVar(1), kernel.App(kConst(BoolNot), kVar(0)), kVar(0)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BoolEqb, kArrows(boolTy, boolTy, boolTy),
		kLam("a", boolTy, kLam("b", boolTy, kIfBool(boolTy, kVar(1), kVar(0), kernel.App(kConst(BoolNot), kVar(0))))), nil); err != nil {
		return err
	}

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
	if err := env.AddDef(NatPred, kArrows(natTy, natTy),
		kLam("n", natTy, kApps(kConst(NatRec, lOne), kLam("_", natTy, natTy),
			kConst(NatZero), kLam("k", natTy, kLam("_", natTy, kVar(1))), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(NatIsZero, kArrows(natTy, boolTy),
		kLam("n", natTy, kApps(kConst(NatRec, lOne), kLam("_", natTy, boolTy),
			kConst(BoolTrue), kLam("_", natTy, kLam("_", boolTy, kConst(BoolFalse))), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(NatAdd, kArrows(natTy, natTy, natTy),
		kLam("n", natTy, kLam("m", natTy, kApps(kConst(NatRec, lOne), kLam("_", natTy, natTy),
			kVar(0), kLam("_", natTy, kLam("ih", natTy, kernel.App(kConst(NatSucc), kVar(0)))), kVar(1)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(NatSub, kArrows(natTy, natTy, natTy),
		kLam("n", natTy, kLam("m", natTy, kApps(kConst(NatRec, lOne), kLam("_", natTy, natTy),
			kVar(1), kLam("_", natTy, kLam("ih", natTy, kernel.App(kConst(NatPred), kVar(0)))), kVar(0)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(NatBeq, kArrows(natTy, natTy, boolTy),
		kLam("n", natTy, kApps(kConst(NatRec, lOne), kLam("_", natTy, kArrows(natTy, boolTy)),
			kConst(NatIsZero),
			kLam("_", natTy, kLam("ih", kArrows(natTy, boolTy),
				kLam("m", natTy, kApps(kConst(NatRec, lOne), kLam("_", natTy, boolTy),
					kConst(BoolFalse),
					kLam("m'", natTy, kLam("_", boolTy, kernel.App(kVar(3), kVar(1)))),
					kVar(0),
				)),
			)),
			kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      NatLe,
		NumParams: 1,
		Type:      kArrows(natTy, natTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: NatLeRefl, Type: kPi("n", natTy, kApps(kConst(NatLe), kVar(0), kVar(0)))},
			{Name: NatLeStep, Type: kPi("n", natTy, kPi("m", natTy,
				kernel.Arrow(kApps(kConst(NatLe), kVar(1), kVar(0)), kApps(kConst(NatLe), kVar(1), kernel.App(kConst(NatSucc), kVar(0)))),
			))},
		},
	}); err != nil {
		return err
	}
	if err := env.AddDef(NatLt, kArrows(natTy, natTy, tProp),
		kLam("n", natTy, kLam("m", natTy, kApps(kConst(NatLe), kernel.App(kConst(NatSucc), kVar(1)), kVar(0)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(NatLeb, kArrows(natTy, natTy, boolTy),
		kLam("n", natTy, kLam("m", natTy, kernel.App(kConst(NatIsZero), kApps(kConst(NatSub), kVar(1), kVar(0))))), nil); err != nil {
		return err
	}
	if err := env.AddDef(NatLtb, kArrows(natTy, natTy, boolTy),
		kLam("n", natTy, kLam("m", natTy, kApps(kConst(NatLeb), kernel.App(kConst(NatSucc), kVar(1)), kVar(0)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(NatMax, kArrows(natTy, natTy, natTy),
		kLam("a", natTy, kLam("b", natTy, kIfBool(natTy, kApps(kConst(NatLeb), kVar(1), kVar(0)), kVar(0), kVar(1)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(NatMin, kArrows(natTy, natTy, natTy),
		kLam("a", natTy, kLam("b", natTy, kIfBool(natTy, kApps(kConst(NatLeb), kVar(1), kVar(0)), kVar(1), kVar(0)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(NatLeZero,
		kPi("k", natTy, kApps(kConst(NatLe), kConst(NatZero), kVar(0))),
		kLam("k", natTy, kApps(kConst(NatRec, lZero),
			kLam("x", natTy, kApps(kConst(NatLe), kConst(NatZero), kVar(0))),
			kernel.App(kConst(NatLeRefl), kConst(NatZero)),
			kLam("m", natTy, kLam("ih", kApps(kConst(NatLe), kConst(NatZero), kVar(0)),
				kApps(kConst(NatLeStep), kConst(NatZero), kVar(1), kVar(0)))),
			kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(NatLeSuccBoth,
		kPi("n", natTy, kPi("m", natTy,
			kernel.Arrow(kApps(kConst(NatLe), kVar(1), kVar(0)),
				kApps(kConst(NatLe), kernel.App(kConst(NatSucc), kVar(1)), kernel.App(kConst(NatSucc), kVar(0)))),
		)),
		kLam("n", natTy, kLam("m", natTy, kLam("h", kApps(kConst(NatLe), kVar(1), kVar(0)),
			kApps(kConst(NatLeRec),
				kVar(2),
				kLam("x", natTy, kLam("_", kApps(kConst(NatLe), kVar(3), kVar(0)),
					kApps(kConst(NatLe), kernel.App(kConst(NatSucc), kVar(4)), kernel.App(kConst(NatSucc), kVar(1))))),
				kernel.App(kConst(NatLeRefl), kernel.App(kConst(NatSucc), kVar(2))),
				kLam("x", natTy, kLam("_hx", kApps(kConst(NatLe), kVar(3), kVar(0)),
					kLam("ih", kApps(kConst(NatLe), kernel.App(kConst(NatSucc), kVar(4)), kernel.App(kConst(NatSucc), kVar(1))),
						kApps(kConst(NatLeStep), kernel.App(kConst(NatSucc), kVar(5)), kernel.App(kConst(NatSucc), kVar(2)), kVar(0))))),
				kVar(1), kVar(0))))), nil); err != nil {
		return err
	}
	if err := env.AddDef(NatLeAddLeft,
		kPi("i", natTy, kPi("k", natTy, kApps(kConst(NatLe), kVar(0), kApps(kConst(NatAdd), kVar(1), kVar(0))))),
		kLam("i", natTy, kLam("k", natTy, kApps(kConst(NatRec, lZero),
			kLam("x", natTy, kApps(kConst(NatLe), kVar(1), kApps(kConst(NatAdd), kVar(0), kVar(1)))),
			kernel.App(kConst(NatLeRefl), kVar(0)),
			kLam("x", natTy, kLam("ih", kApps(kConst(NatLe), kVar(1), kApps(kConst(NatAdd), kVar(0), kVar(1))),
				kApps(kConst(NatLeStep), kVar(2), kApps(kConst(NatAdd), kVar(1), kVar(2)), kVar(0)))),
			kVar(1)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(NatLeAddRight,
		kPi("i", natTy, kPi("k", natTy, kApps(kConst(NatLe), kVar(1), kApps(kConst(NatAdd), kVar(1), kVar(0))))),
		kLam("i", natTy, kLam("k", natTy, kApps(kConst(NatRec, lZero),
			kLam("x", natTy, kApps(kConst(NatLe), kVar(0), kApps(kConst(NatAdd), kVar(0), kVar(1)))),
			kernel.App(kConst(NatLeZero), kVar(0)),
			kLam("x", natTy, kLam("ih", kApps(kConst(NatLe), kVar(0), kApps(kConst(NatAdd), kVar(0), kVar(1))),
				kApps(kConst(NatLeSuccBoth), kVar(1), kApps(kConst(NatAdd), kVar(1), kVar(2)), kVar(0)))),
			kVar(1)))), nil); err != nil {
		return err
	}

	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      OptionType,
		NumParams: 1,
		Type:      kArrows(tType, tType),
		Ctors: []kernel.CtorDecl{
			{Name: OptionNone, Type: kPi("A", tType, kOpt(kVar(0)))},
			{Name: OptionSome, Type: kPi("A", tType, kernel.Arrow(kVar(0), kOpt(kVar(0))))},
		},
	}); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      ProdType,
		NumParams: 2,
		Type:      kArrows(tType, tType, tType),
		Ctors: []kernel.CtorDecl{{
			Name: ProdMk,
			Type: kPi("A", tType, kPi("B", tType, kernel.Arrow(kVar(1), kernel.Arrow(kVar(0), kProd(kVar(1), kVar(0)))))),
		}},
	}); err != nil {
		return err
	}
	if err := env.AddDef(ProdFst,
		kPi("A", tType, kPi("B", tType, kernel.Arrow(kProd(kVar(1), kVar(0)), kVar(1)))),
		kLam("A", tType, kLam("B", tType, kLam("p", kProd(kVar(1), kVar(0)),
			kApps(kConst(ProdRec, lOne), kVar(2), kVar(1), kLam("_", kProd(kVar(2), kVar(1)), kVar(3)),
				kLam("x", kVar(2), kLam("y", kVar(2), kVar(1))), kVar(0))))), nil); err != nil {
		return err
	}
	if err := env.AddDef(ProdSnd,
		kPi("A", tType, kPi("B", tType, kernel.Arrow(kProd(kVar(1), kVar(0)), kVar(0)))),
		kLam("A", tType, kLam("B", tType, kLam("p", kProd(kVar(1), kVar(0)),
			kApps(kConst(ProdRec, lOne), kVar(2), kVar(1), kLam("_", kProd(kVar(2), kVar(1)), kVar(2)),
				kLam("x", kVar(2), kLam("y", kVar(2), kVar(0))), kVar(0))))), nil); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      ListType,
		NumParams: 1,
		Type:      kArrows(tType, tType),
		Ctors: []kernel.CtorDecl{
			{Name: ListNil, Type: kPi("A", tType, kList(kVar(0)))},
			{Name: ListCons, Type: kPi("A", tType, kernel.Arrow(kVar(0), kernel.Arrow(kList(kVar(0)), kList(kVar(0)))))},
		},
	}); err != nil {
		return err
	}
	if err := env.AddDef(ListAppend,
		kPi("A", tType, kArrows(kList(kVar(0)), kList(kVar(0)), kList(kVar(0)))),
		kLam("A", tType, kLam("xs", kList(kVar(0)), kLam("ys", kList(kVar(1)),
			kApps(kConst(ListRec, lOne), kVar(2), kLam("_", kList(kVar(2)), kList(kVar(3))),
				kVar(0),
				kLam("h", kVar(2), kLam("t", kList(kVar(3)), kLam("ih", kList(kVar(4)), kCons(kVar(5), kVar(2), kVar(0))))),
				kVar(1))))), nil); err != nil {
		return err
	}
	if err := env.AddDef(ListLength,
		kPi("A", tType, kArrows(kList(kVar(0)), natTy)),
		kLam("A", tType, kLam("xs", kList(kVar(0)),
			kApps(kConst(ListRec, lOne), kVar(1), kLam("_", kList(kVar(1)), natTy),
				kConst(NatZero),
				kLam("h", kVar(1), kLam("t", kList(kVar(2)), kLam("ih", natTy, kernel.App(kConst(NatSucc), kVar(0))))),
				kVar(0)))), nil); err != nil {
		return err
	}
	// List.In : (A : Type 0) -> A -> List A -> Prop
	return env.AddInductive(kernel.InductiveDecl{
		Name:      ListIn,
		NumParams: 2,
		Type:      kPi("A", tType, kernel.Arrow(kVar(0), kernel.Arrow(kList(kVar(0)), tProp))),
		Ctors: []kernel.CtorDecl{
			{
				Name: ListInHere,
				Type: kPi("A", tType, kPi("x", kVar(0), kPi("xs", kList(kVar(1)),
					kApps(kConst(ListIn), kVar(2), kVar(1), kCons(kVar(2), kVar(1), kVar(0))),
				))),
			},
			{
				Name: ListInThere,
				Type: kPi("A", tType, kPi("x", kVar(0), kPi("y", kVar(1), kPi("xs", kList(kVar(2)),
					kernel.Arrow(
						kApps(kConst(ListIn), kVar(3), kVar(2), kVar(0)),
						kApps(kConst(ListIn), kVar(3), kVar(2), kCons(kVar(3), kVar(1), kVar(0))),
					),
				)))),
			},
		},
	})
}

func registerBitVecs(env *kernel.Env) error {
	boolTy := kConst(BoolType)
	natTy := kConst(NatType)
	bitListTy := kList(boolTy)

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
	if err := env.AddDef(BitWidthToNat, kArrows(bwTy, natTy),
		kLam("w", bwTy, kApps(kConst(BitWidthRec, lOne), kLam("_", bwTy, natTy),
			kNat(8), kNat(16), kNat(32), kNat(64), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BitWidthEqb, kArrows(bwTy, bwTy, boolTy),
		kLam("a", bwTy, kLam("b", bwTy,
			kApps(kConst(NatBeq), kernel.App(kConst(BitWidthToNat), kVar(1)), kernel.App(kConst(BitWidthToNat), kVar(0))))), nil); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:  BitVecType,
		Type:  tType,
		Ctors: []kernel.CtorDecl{{Name: BitVecMk, Type: kArrows(bwTy, bitListTy, kConst(BitVecType))}},
	}); err != nil {
		return err
	}
	bvTy := kConst(BitVecType)
	if err := env.AddDef(BitVecWidth, kArrows(bvTy, bwTy),
		kLam("bv", bvTy, kApps(kConst(BitVecRec, lOne), kLam("_", bvTy, bwTy),
			kLam("w", bwTy, kLam("bs", bitListTy, kVar(1))), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BitVecBits, kArrows(bvTy, bitListTy),
		kLam("bv", bvTy, kApps(kConst(BitVecRec, lOne), kLam("_", bvTy, bitListTy),
			kLam("w", bwTy, kLam("bs", bitListTy, kVar(0))), kVar(0))), nil); err != nil {
		return err
	}

	fullSum := func(x, y, c kernel.Term) kernel.Term {
		return kApps(kConst(BoolXor), kApps(kConst(BoolXor), x, y), c)
	}
	fullCarry := func(x, y, c kernel.Term) kernel.Term {
		xy := kApps(kConst(BoolAnd), x, y)
		cx := kApps(kConst(BoolAnd), c, kApps(kConst(BoolXor), x, y))
		return kApps(kConst(BoolOr), xy, cx)
	}
	if err := env.AddDef(BitsAddCarry, kArrows(bitListTy, boolTy, bitListTy, bitListTy),
		kLam("a", bitListTy, kApps(kConst(ListRec, lOne), boolTy,
			kLam("_", bitListTy, kArrows(boolTy, bitListTy, bitListTy)),
			kLam("_c", boolTy, kLam("_b", bitListTy, kNil(boolTy))),
			kLam("x", boolTy, kLam("xs", bitListTy, kLam("ih", kArrows(boolTy, bitListTy, bitListTy),
				kLam("carry", boolTy, kLam("b", bitListTy,
					kApps(kConst(ListRec, lOne), boolTy, kLam("_", bitListTy, bitListTy),
						kCons(boolTy, fullSum(kVar(4), kConst(BoolFalse), kVar(1)),
							kApps(kVar(2), fullCarry(kVar(4), kConst(BoolFalse), kVar(1)), kNil(boolTy))),
						kLam("y", boolTy, kLam("ys", bitListTy, kLam("_ihb", bitListTy,
							kCons(boolTy, fullSum(kVar(7), kVar(2), kVar(4)),
								kApps(kVar(5), fullCarry(kVar(7), kVar(2), kVar(4)), kVar(1)))))),
						kVar(0))))))),
			kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BitsNot, kArrows(bitListTy, bitListTy),
		kLam("a", bitListTy, kApps(kConst(ListRec, lOne), boolTy, kLam("_", bitListTy, bitListTy),
			kNil(boolTy),
			kLam("x", boolTy, kLam("xs", bitListTy, kLam("ih", bitListTy,
				kCons(boolTy, kernel.App(kConst(BoolNot), kVar(2)), kVar(0))))),
			kVar(0))), nil); err != nil {
		return err
	}
	mkBitwiseBin := func(name, opConst string) error {
		return env.AddDef(name, kArrows(bitListTy, bitListTy, bitListTy),
			kLam("a", bitListTy, kApps(kConst(ListRec, lOne), boolTy,
				kLam("_", bitListTy, kArrows(bitListTy, bitListTy)),
				kLam("_b", bitListTy, kNil(boolTy)),
				kLam("x", boolTy, kLam("xs", bitListTy, kLam("ih", kArrows(bitListTy, bitListTy),
					kLam("b", bitListTy, kApps(kConst(ListRec, lOne), boolTy, kLam("_", bitListTy, bitListTy),
						kCons(boolTy, kApps(kConst(opConst), kVar(3), kConst(BoolFalse)), kernel.App(kVar(1), kNil(boolTy))),
						kLam("y", boolTy, kLam("ys", bitListTy, kLam("_ihb", bitListTy,
							kCons(boolTy, kApps(kConst(opConst), kVar(6), kVar(2)), kernel.App(kVar(4), kVar(1)))))),
						kVar(0)))))),
				kVar(0))), nil)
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
	if err := env.AddDef(BitsNeg, kArrows(bitListTy, bitListTy),
		kLam("a", bitListTy, kApps(kConst(BitsAddCarry), kernel.App(kConst(BitsNot), kVar(0)), kConst(BoolTrue), kNil(boolTy))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BitsSub, kArrows(bitListTy, bitListTy, bitListTy),
		kLam("a", bitListTy, kLam("b", bitListTy,
			kApps(kConst(BitsAddCarry), kVar(1), kConst(BoolFalse), kernel.App(kConst(BitsNeg), kVar(0))))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BitsMul, kArrows(bitListTy, bitListTy, bitListTy),
		kLam("a", bitListTy, kLam("b", bitListTy,
			kApps(kConst(ListRec, lOne), boolTy, kLam("_", bitListTy, bitListTy),
				kApps(kConst(BitsAnd), kVar(1), kNil(boolTy)),
				kLam("y", boolTy, kLam("ys", bitListTy, kLam("ih", bitListTy,
					kApps(kConst(BitsAddCarry),
						kIfBool(bitListTy, kVar(2), kVar(4), kApps(kConst(BitsAnd), kVar(4), kNil(boolTy))),
						kConst(BoolFalse),
						kCons(boolTy, kConst(BoolFalse), kVar(0)))))),
				kVar(0)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BitsIsZero, kArrows(bitListTy, boolTy),
		kLam("a", bitListTy, kApps(kConst(ListRec, lOne), boolTy, kLam("_", bitListTy, boolTy),
			kConst(BoolTrue),
			kLam("x", boolTy, kLam("xs", bitListTy, kLam("ih", boolTy,
				kApps(kConst(BoolAnd), kernel.App(kConst(BoolNot), kVar(2)), kVar(0))))),
			kVar(0))), nil); err != nil {
		return err
	}
	// Fix #11: symmetric CoreGo.bitsEqb: [] == b iff b == [].
	if err := env.AddDef(BitsEqb, kArrows(bitListTy, bitListTy, boolTy),
		kLam("a", bitListTy, kApps(kConst(ListRec, lOne), boolTy,
			kLam("_", bitListTy, kArrows(bitListTy, boolTy)),
			kLam("b", bitListTy, kApps(kConst(ListRec, lOne), boolTy, kLam("_", bitListTy, boolTy),
				kConst(BoolTrue),
				kLam("_y", boolTy, kLam("_ys", bitListTy, kLam("_ih", boolTy, kConst(BoolFalse)))),
				kVar(0))),
			kLam("x", boolTy, kLam("xs", bitListTy, kLam("ih", kArrows(bitListTy, boolTy),
				kLam("b", bitListTy, kApps(kConst(ListRec, lOne), boolTy, kLam("_", bitListTy, boolTy),
					kConst(BoolFalse),
					kLam("y", boolTy, kLam("ys", bitListTy, kLam("_ihb", boolTy,
						kApps(kConst(BoolAnd), kApps(kConst(BoolEqb), kVar(6), kVar(2)), kernel.App(kVar(4), kVar(1)))))),
					kVar(0)))))),
			kVar(0))), nil); err != nil {
		return err
	}
	// Fix #9a: unsigned and signed bitvector comparisons.
	if err := env.AddDef(BitsSign, kArrows(bitListTy, boolTy),
		kLam("a", bitListTy, kApps(kConst(ListRec, lOne), boolTy, kLam("_", bitListTy, boolTy),
			kConst(BoolFalse),
			kLam("x", boolTy, kLam("xs", bitListTy, kLam("ih", boolTy,
				kApps(kConst(ListRec, lOne), boolTy, kLam("_", bitListTy, boolTy),
					kVar(2),
					kLam("_h", boolTy, kLam("_t", bitListTy, kLam("_ih2", boolTy, kVar(3)))),
					kVar(1))))),
			kVar(0))), nil); err != nil {
		return err
	}
	// bitsUltAux a b acc: scans LSB->MSB; last differing bit wins (MSB dominates).
	if err := env.AddDef(BitsUltAux, kArrows(bitListTy, bitListTy, boolTy, boolTy),
		kLam("a", bitListTy, kApps(kConst(ListRec, lOne), boolTy,
			kLam("_", bitListTy, kArrows(bitListTy, boolTy, boolTy)),
			kLam("_b", bitListTy, kLam("acc", boolTy, kVar(0))),
			kLam("x", boolTy, kLam("xs", bitListTy, kLam("ih", kArrows(bitListTy, boolTy, boolTy),
				kLam("b", bitListTy, kLam("acc", boolTy,
					kApps(kConst(ListRec, lOne), boolTy, kLam("_", bitListTy, boolTy),
						kVar(0),
						kLam("y", boolTy, kLam("ys", bitListTy, kLam("_ihb", boolTy,
							kApps(kVar(5), kVar(1),
								kIfBool(boolTy,
									kApps(kConst(BoolEqb), kVar(7), kVar(2)),
									kVar(3),
									kApps(kConst(BoolAnd), kernel.App(kConst(BoolNot), kVar(7)), kVar(2)),
								))))),
						kVar(1))))))),
			kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BitsUlt, kArrows(bitListTy, bitListTy, boolTy),
		kLam("a", bitListTy, kLam("b", bitListTy,
			kApps(kConst(BitsUltAux), kVar(1), kVar(0), kConst(BoolFalse)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BitsSlt, kArrows(bitListTy, bitListTy, boolTy),
		kLam("a", bitListTy, kLam("b", bitListTy,
			kIfBool(boolTy,
				kApps(kConst(BoolEqb), kernel.App(kConst(BitsSign), kVar(1)), kernel.App(kConst(BitsSign), kVar(0))),
				kApps(kConst(BitsUlt), kVar(1), kVar(0)),
				kernel.App(kConst(BitsSign), kVar(1)),
			))), nil); err != nil {
		return err
	}

	mkBVBin := func(name string, fn kernel.Term) error {
		return env.AddDef(name, kArrows(bvTy, bvTy, bvTy),
			kLam("a", bvTy, kLam("b", bvTy,
				kApps(kConst(BitVecMk),
					kernel.App(kConst(BitVecWidth), kVar(1)),
					kApps(fn, kernel.App(kConst(BitVecBits), kVar(1)), kernel.App(kConst(BitVecBits), kVar(0)))))), nil)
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
			kernel.App(kConst(BitsNot), kernel.App(kConst(BitVecBits), kVar(0))))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BVNeg, kArrows(bvTy, bvTy),
		kLam("a", bvTy, kApps(kConst(BitVecMk),
			kernel.App(kConst(BitVecWidth), kVar(0)),
			kernel.App(kConst(BitsNeg), kernel.App(kConst(BitVecBits), kVar(0))))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BVEqb, kArrows(bvTy, bvTy, boolTy),
		kLam("a", bvTy, kLam("b", bvTy,
			kApps(kConst(BoolAnd),
				kApps(kConst(BitWidthEqb), kernel.App(kConst(BitVecWidth), kVar(1)), kernel.App(kConst(BitVecWidth), kVar(0))),
				kApps(kConst(BitsEqb), kernel.App(kConst(BitVecBits), kVar(1)), kernel.App(kConst(BitVecBits), kVar(0)))))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BVLt, kArrows(boolTy, bvTy, bvTy, boolTy),
		kLam("signed", boolTy, kLam("a", bvTy, kLam("b", bvTy,
			kIfBool(boolTy, kVar(2),
				kApps(kConst(BitsSlt), kernel.App(kConst(BitVecBits), kVar(1)), kernel.App(kConst(BitVecBits), kVar(0))),
				kApps(kConst(BitsUlt), kernel.App(kConst(BitVecBits), kVar(1)), kernel.App(kConst(BitVecBits), kVar(0))),
			)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BVLe, kArrows(boolTy, bvTy, bvTy, boolTy),
		kLam("signed", boolTy, kLam("a", bvTy, kLam("b", bvTy,
			kApps(kConst(BoolOr),
				kApps(kConst(BVLt), kVar(2), kVar(1), kVar(0)),
				kApps(kConst(BVEqb), kVar(1), kVar(0)),
			)))), nil); err != nil {
		return err
	}
	return nil
}

func registerCoreIRSyntax(env *kernel.Env) error {
	natTy := kConst(NatType)
	boolTy := kConst(BoolType)
	bwTy := kConst(BitWidthType)
	bvTy := kConst(BitVecType)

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
	binOpTy := kConst(BinOpType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: BinOpType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: BinOpAdd, Type: binOpTy},
			{Name: BinOpSub, Type: binOpTy},
			{Name: BinOpMul, Type: binOpTy},
			{Name: BinOpMod, Type: binOpTy},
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
	// Fix #7a: distinct ExprIdent (local) and ExprGlobal (global heap address).
	exprTy := kConst(ExprType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: ExprType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: ExprInvalid, Type: exprTy},
			{Name: ExprIdent, Type: kArrows(natTy, tyTy, exprTy)},
			{Name: ExprGlobal, Type: kArrows(natTy, tyTy, exprTy)},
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
			{Name: StmtReturn, Type: kArrows(kList(exprTy), stmtTy)},
			{Name: StmtReturnRun, Type: kArrows(kList(exprTy), stmtTy)},
			{Name: StmtSend, Type: kArrows(exprTy, exprTy, stmtTy)},
			{Name: StmtClose, Type: kArrows(exprTy, stmtTy)},
			{Name: StmtGo, Type: kArrows(natTy, kList(exprTy), stmtTy)},
			{Name: StmtDefer, Type: kArrows(natTy, kList(exprTy), stmtTy)},
			{Name: StmtPanic, Type: kArrows(exprTy, stmtTy)},
			{Name: StmtPanicRun, Type: kArrows(exprTy, stmtTy)},
			{Name: StmtLock, Type: kArrows(exprTy, stmtTy)},
			{Name: StmtUnlock, Type: kArrows(exprTy, stmtTy)},
			{Name: StmtAtomicStore, Type: kArrows(natTy, exprTy, stmtTy)},
			{Name: StmtAtomicLoad, Type: kArrows(natTy, natTy, stmtTy)},
			{Name: StmtAtomicAdd, Type: kArrows(natTy, natTy, exprTy, stmtTy)},
			{Name: StmtAtomicCAS, Type: kArrows(natTy, natTy, exprTy, exprTy, stmtTy)},
			{Name: StmtLabel, Type: kArrows(natTy, stmtTy, stmtTy)},
			{Name: StmtBranch, Type: kArrows(natTy, stmtTy)},
			{Name: StmtAssert, Type: kArrows(exprTy, stmtTy)},
			{Name: StmtObserve, Type: kArrows(kList(exprTy), stmtTy)},
			{Name: StmtCall, Type: kArrows(kList(natTy), natTy, kList(exprTy), stmtTy)},
			{Name: StmtCallRun, Type: kArrows(kList(natTy), stmtTy, stmtTy)},
			{Name: StmtForRun, Type: kArrows(kOpt(exprTy), stmtTy, stmtTy, stmtTy)},
			{Name: StmtRecvOk, Type: kArrows(natTy, natTy, exprTy, stmtTy)},
			{Name: StmtAllocStruct, Type: kArrows(natTy, natTy, stmtTy)},
			{Name: StmtInitMutex, Type: kArrows(exprTy, natTy, stmtTy)},
			{Name: StmtMakeSlice, Type: kArrows(natTy, exprTy, tyTy, stmtTy)},
			{Name: StmtLen, Type: kArrows(natTy, exprTy, stmtTy)},
			{Name: StmtCopy, Type: kArrows(exprTy, exprTy, stmtTy)},
			{Name: StmtAtomicLoadPtr, Type: kArrows(natTy, exprTy, natTy, stmtTy)},
			{Name: StmtAtomicAddPtr, Type: kArrows(natTy, exprTy, natTy, exprTy, stmtTy)},
		},
	}); err != nil {
		return err
	}
	funcTy := kConst(FuncType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:  FuncType,
		Type:  tType,
		Ctors: []kernel.CtorDecl{{Name: FuncMk, Type: kArrows(natTy, kList(natTy), kList(natTy), boolTy, stmtTy, funcTy)}},
	}); err != nil {
		return err
	}
	if err := env.AddDef(FuncSymId, kArrows(funcTy, natTy),
		kLam("f", funcTy, kApps(kConst(FuncRec, lOne), kLam("_", funcTy, natTy),
			kLam("id", natTy, kLam("ps", kList(natTy), kLam("ls", kList(natTy), kLam("hd", boolTy, kLam("b", stmtTy, kVar(4)))))),
			kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(FuncParams, kArrows(funcTy, kList(natTy)),
		kLam("f", funcTy, kApps(kConst(FuncRec, lOne), kLam("_", funcTy, kList(natTy)),
			kLam("id", natTy, kLam("ps", kList(natTy), kLam("ls", kList(natTy), kLam("hd", boolTy, kLam("b", stmtTy, kVar(3)))))),
			kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(FuncBody, kArrows(funcTy, stmtTy),
		kLam("f", funcTy, kApps(kConst(FuncRec, lOne), kLam("_", funcTy, stmtTy),
			kLam("id", natTy, kLam("ps", kList(natTy), kLam("ls", kList(natTy), kLam("hd", boolTy, kLam("b", stmtTy, kVar(0)))))),
			kVar(0))), nil); err != nil {
		return err
	}
	globalTy := kConst(GlobalType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:  GlobalType,
		Type:  tType,
		Ctors: []kernel.CtorDecl{{Name: GlobalMk, Type: kArrows(natTy, tyTy, kOpt(litTy), globalTy)}},
	}); err != nil {
		return err
	}
	if err := env.AddDef(GlobalSymId, kArrows(globalTy, natTy),
		kLam("g", globalTy, kApps(kConst(GlobalRec, lOne), kLam("_", globalTy, natTy),
			kLam("id", natTy, kLam("ty", tyTy, kLam("init", kOpt(litTy), kVar(2)))),
			kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(GlobalTy, kArrows(globalTy, tyTy),
		kLam("g", globalTy, kApps(kConst(GlobalRec, lOne), kLam("_", globalTy, tyTy),
			kLam("id", natTy, kLam("ty", tyTy, kLam("init", kOpt(litTy), kVar(1)))),
			kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(GlobalInit, kArrows(globalTy, kOpt(litTy)),
		kLam("g", globalTy, kApps(kConst(GlobalRec, lOne), kLam("_", globalTy, kOpt(litTy)),
			kLam("id", natTy, kLam("ty", tyTy, kLam("init", kOpt(litTy), kVar(0)))),
			kVar(0))), nil); err != nil {
		return err
	}
	progTy := kConst(ProgramType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:  ProgramType,
		Type:  tType,
		Ctors: []kernel.CtorDecl{{Name: ProgramMk, Type: kArrows(natTy, kList(globalTy), kList(funcTy), progTy)}},
	}); err != nil {
		return err
	}
	if err := env.AddDef(ProgramGlobals, kArrows(progTy, kList(globalTy)),
		kLam("p", progTy, kApps(kConst(ProgramRec, lOne), kLam("_", progTy, kList(globalTy)),
			kLam("ps", natTy, kLam("gs", kList(globalTy), kLam("fs", kList(funcTy), kVar(1)))),
			kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(ProgramFuncs, kArrows(progTy, kList(funcTy)),
		kLam("p", progTy, kApps(kConst(ProgramRec, lOne), kLam("_", progTy, kList(funcTy)),
			kLam("ps", natTy, kLam("gs", kList(globalTy), kLam("fs", kList(funcTy), kVar(0)))),
			kVar(0))), nil); err != nil {
		return err
	}
	// CoreGo.lookupFunc : Program -> Nat -> Option Func
	if err := env.AddDef(LookupFunc, kArrows(progTy, natTy, kOpt(funcTy)),
		kLam("p", progTy, kLam("fid", natTy,
			kApps(kConst(ListRec, lOne), funcTy, kLam("_", kList(funcTy), kOpt(funcTy)),
				kNone(funcTy),
				kLam("fn", funcTy, kLam("rest", kList(funcTy), kLam("ih", kOpt(funcTy),
					kIfBool(kOpt(funcTy),
						kApps(kConst(NatBeq), kernel.App(kConst(FuncSymId), kVar(2)), kVar(3)),
						kSome(funcTy, kVar(2)),
						kVar(0))))),
				kernel.App(kConst(ProgramFuncs), kVar(1))))), nil); err != nil {
		return err
	}
	return nil
}

func registerAssocHelpers(env *kernel.Env, lookupName, writeName string, valTy kernel.Term) error {
	natTy := kConst(NatType)
	pairTy := kProd(natTy, valTy)
	mapTy := kList(pairTy)
	optValTy := kOpt(valTy)
	if err := env.AddDef(lookupName, kArrows(mapTy, natTy, optValTy),
		kLam("m", mapTy, kApps(kConst(ListRec, lOne), pairTy, kLam("_", mapTy, kArrows(natTy, optValTy)),
			kLam("_k", natTy, kNone(valTy)),
			kLam("p", pairTy, kLam("rest", mapTy, kLam("ih", kArrows(natTy, optValTy),
				kLam("k", natTy, kIfBool(optValTy,
					kApps(kConst(NatBeq), kApps(kConst(ProdFst), natTy, valTy, kVar(3)), kVar(0)),
					kSome(valTy, kApps(kConst(ProdSnd), natTy, valTy, kVar(3))),
					kernel.App(kVar(1), kVar(0))))))),
			kVar(0))), nil); err != nil {
		return err
	}
	return env.AddDef(writeName, kArrows(mapTy, natTy, valTy, mapTy),
		kLam("m", mapTy, kApps(kConst(ListRec, lOne), pairTy, kLam("_", mapTy, kArrows(natTy, valTy, mapTy)),
			kLam("k", natTy, kLam("v", valTy, kCons(pairTy, kPair(natTy, valTy, kVar(1), kVar(0)), kNil(pairTy)))),
			kLam("p", pairTy, kLam("rest", mapTy, kLam("ih", kArrows(natTy, valTy, mapTy),
				kLam("k", natTy, kLam("v", valTy, kIfBool(mapTy,
					kApps(kConst(NatBeq), kApps(kConst(ProdFst), natTy, valTy, kVar(4)), kVar(1)),
					kCons(pairTy, kPair(natTy, valTy, kVar(1), kVar(0)), kVar(3)),
					kCons(pairTy, kVar(4), kApps(kVar(2), kVar(1), kVar(0))))))))),
			kVar(0))), nil)
}

func registerRuntimeState(env *kernel.Env) error {
	natTy := kConst(NatType)
	boolTy := kConst(BoolType)
	bvTy := kConst(BitVecType)
	valTy := kConst(ValType)
	stmtTy := kConst(StmtType)

	// Vector clocks: VClock := List (Prod Nat Nat), VCMap := List (Prod Nat VClock).
	vcTy := kList(kProd(natTy, natTy))
	if err := env.AddDef(VClockType, tType, vcTy, nil); err != nil {
		return err
	}
	if err := registerAssocHelpers(env, "CoreGo.vcLookup", VCSet, natTy); err != nil {
		return err
	}
	if err := env.AddDef(VCGet, kArrows(vcTy, natTy, natTy),
		kLam("vc", vcTy, kLam("tid", natTy,
			kApps(kConst(OptionRec, lOne), natTy, kLam("_", kOpt(natTy), natTy),
				kConst(NatZero),
				kLam("t", natTy, kVar(0)),
				kApps(kConst("CoreGo.vcLookup"), kVar(1), kVar(0))))), nil); err != nil {
		return err
	}
	if err := env.AddDef(VCTick, kArrows(vcTy, natTy, vcTy),
		kLam("vc", vcTy, kLam("tid", natTy,
			kApps(kConst(VCSet), kVar(1), kVar(0), kernel.App(kConst(NatSucc), kApps(kConst(VCGet), kVar(1), kVar(0)))))), nil); err != nil {
		return err
	}
	// vcJoin a b: pointwise Nat.max across all entries of a and b.
	vcPairTy := kProd(natTy, natTy)
	if err := env.AddDef(VCJoin, kArrows(vcTy, vcTy, vcTy),
		kLam("a", vcTy, kLam("b", vcTy,
			kApps(kConst(ListRec, lOne), vcPairTy, kLam("_", vcTy, vcTy),
				kVar(1),
				kLam("p", vcPairTy, kLam("rest", vcTy, kLam("ih", vcTy,
					kApps(kConst(VCSet), kVar(0),
						kApps(kConst(ProdFst), natTy, natTy, kVar(2)),
						kApps(kConst(NatMax),
							kApps(kConst(VCGet), kVar(0), kApps(kConst(ProdFst), natTy, natTy, kVar(2))),
							kApps(kConst(ProdSnd), natTy, natTy, kVar(2))))))),
				kVar(0)))), nil); err != nil {
		return err
	}
	vcMapTy := kList(kProd(natTy, vcTy))
	if err := env.AddDef(VCMapType, tType, vcMapTy, nil); err != nil {
		return err
	}
	if err := registerAssocHelpers(env, "CoreGo.vcMapLookup", VCMapSet, vcTy); err != nil {
		return err
	}
	if err := env.AddDef(VCMapGet, kArrows(vcMapTy, natTy, vcTy),
		kLam("m", vcMapTy, kLam("addr", natTy,
			kApps(kConst(OptionRec, lOne), vcTy, kLam("_", kOpt(vcTy), vcTy),
				kNil(vcPairTy),
				kLam("v", vcTy, kVar(0)),
				kApps(kConst("CoreGo.vcMapLookup"), kVar(1), kVar(0))))), nil); err != nil {
		return err
	}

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
	mkFalseBranch := func(ty ...kernel.Term) kernel.Term {
		cur := kConst(BoolFalse)
		for i := len(ty) - 1; i >= 0; i-- {
			cur = kLam("_", ty[i], cur)
		}
		return cur
	}
	if err := env.AddDef(ValEqb, kArrows(valTy, valTy, boolTy),
		kLam("a", valTy, kLam("b", valTy, kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy),
			kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy), kConst(BoolTrue), mkFalseBranch(boolTy), mkFalseBranch(bvTy, boolTy),
				mkFalseBranch(natTy), mkFalseBranch(natTy), kConst(BoolFalse), mkFalseBranch(natTy), mkFalseBranch(natTy), mkFalseBranch(natTy), kVar(0)),
			kLam("x", boolTy, kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy), kConst(BoolFalse),
				kLam("y", boolTy, kApps(kConst(BoolEqb), kVar(1), kVar(0))), mkFalseBranch(bvTy, boolTy),
				mkFalseBranch(natTy), mkFalseBranch(natTy), kConst(BoolFalse), mkFalseBranch(natTy), mkFalseBranch(natTy), mkFalseBranch(natTy), kVar(1))),
			kLam("bx", bvTy, kLam("sx", boolTy, kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy), kConst(BoolFalse), mkFalseBranch(boolTy),
				kLam("by", bvTy, kLam("sy", boolTy, kApps(kConst(BoolAnd), kApps(kConst(BVEqb), kVar(3), kVar(1)), kApps(kConst(BoolEqb), kVar(2), kVar(0))))),
				mkFalseBranch(natTy), mkFalseBranch(natTy), kConst(BoolFalse), mkFalseBranch(natTy), mkFalseBranch(natTy), mkFalseBranch(natTy), kVar(2)))),
			kLam("x", natTy, kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy), kConst(BoolFalse), mkFalseBranch(boolTy), mkFalseBranch(bvTy, boolTy),
				kLam("y", natTy, kApps(kConst(NatBeq), kVar(1), kVar(0))), mkFalseBranch(natTy), kConst(BoolFalse), mkFalseBranch(natTy), mkFalseBranch(natTy), mkFalseBranch(natTy), kVar(1))),
			kLam("x", natTy, kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy), kConst(BoolFalse), mkFalseBranch(boolTy), mkFalseBranch(bvTy, boolTy),
				mkFalseBranch(natTy), kLam("y", natTy, kApps(kConst(NatBeq), kVar(1), kVar(0))), kConst(BoolFalse), mkFalseBranch(natTy), mkFalseBranch(natTy), mkFalseBranch(natTy), kVar(1))),
			kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy), kConst(BoolFalse), mkFalseBranch(boolTy), mkFalseBranch(bvTy, boolTy),
				mkFalseBranch(natTy), mkFalseBranch(natTy), kConst(BoolTrue), mkFalseBranch(natTy), mkFalseBranch(natTy), mkFalseBranch(natTy), kVar(0)),
			kLam("x", natTy, kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy), kConst(BoolFalse), mkFalseBranch(boolTy), mkFalseBranch(bvTy, boolTy),
				mkFalseBranch(natTy), mkFalseBranch(natTy), kConst(BoolFalse), kLam("y", natTy, kApps(kConst(NatBeq), kVar(1), kVar(0))), mkFalseBranch(natTy), mkFalseBranch(natTy), kVar(1))),
			kLam("x", natTy, kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy), kConst(BoolFalse), mkFalseBranch(boolTy), mkFalseBranch(bvTy, boolTy),
				mkFalseBranch(natTy), mkFalseBranch(natTy), kConst(BoolFalse), mkFalseBranch(natTy), kLam("y", natTy, kApps(kConst(NatBeq), kVar(1), kVar(0))), mkFalseBranch(natTy), kVar(1))),
			kLam("x", natTy, kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy), kConst(BoolFalse), mkFalseBranch(boolTy), mkFalseBranch(bvTy, boolTy),
				mkFalseBranch(natTy), mkFalseBranch(natTy), kConst(BoolFalse), mkFalseBranch(natTy), mkFalseBranch(natTy), kLam("y", natTy, kApps(kConst(NatBeq), kVar(1), kVar(0))), kVar(1))),
			kVar(1)))), nil); err != nil {
		return err
	}

	// MutexState with release vector clock (Fix #2).
	muTy := kConst(MutexStateType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: MutexStateType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: MutexUnlocked, Type: kArrows(vcTy, muTy)},
			{Name: MutexLocked, Type: kArrows(natTy, muTy)},
		},
	}); err != nil {
		return err
	}

	// ChanState carrying per-message and close vector clocks (Fix #2).
	chEntryTy := kProd(valTy, vcTy)
	chTy := kConst(ChanStateType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:  ChanStateType,
		Type:  tType,
		Ctors: []kernel.CtorDecl{{Name: ChanStateMk, Type: kArrows(natTy, boolTy, kList(chEntryTy), vcTy, chTy)}},
	}); err != nil {
		return err
	}
	if err := env.AddDef(ChanStateCap, kArrows(chTy, natTy),
		kLam("c", chTy, kApps(kConst(ChanStateRec, lOne), kLam("_", chTy, natTy),
			kLam("cap", natTy, kLam("cl", boolTy, kLam("buf", kList(chEntryTy), kLam("cv", vcTy, kVar(3))))), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(ChanStateClosed, kArrows(chTy, boolTy),
		kLam("c", chTy, kApps(kConst(ChanStateRec, lOne), kLam("_", chTy, boolTy),
			kLam("cap", natTy, kLam("cl", boolTy, kLam("buf", kList(chEntryTy), kLam("cv", vcTy, kVar(2))))), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(ChanStateBuf, kArrows(chTy, kList(chEntryTy)),
		kLam("c", chTy, kApps(kConst(ChanStateRec, lOne), kLam("_", chTy, kList(chEntryTy)),
			kLam("cap", natTy, kLam("cl", boolTy, kLam("buf", kList(chEntryTy), kLam("cv", vcTy, kVar(1))))), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(ChanStateCloseVC, kArrows(chTy, vcTy),
		kLam("c", chTy, kApps(kConst(ChanStateRec, lOne), kLam("_", chTy, vcTy),
			kLam("cap", natTy, kLam("cl", boolTy, kLam("buf", kList(chEntryTy), kLam("cv", vcTy, kVar(0))))), kVar(0))), nil); err != nil {
		return err
	}

	// AccessKind & Access with logical timestamp for HB race checking.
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
	if err := env.AddDef(AccIsAtomic, kArrows(akTy, boolTy),
		kLam("k", akTy, kApps(kConst(AccessKindRec, lOne), kLam("_", akTy, boolTy),
			kConst(BoolFalse), kConst(BoolFalse), kConst(BoolTrue), kConst(BoolTrue), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(AccIsWrite, kArrows(akTy, boolTy),
		kLam("k", akTy, kApps(kConst(AccessKindRec, lOne), kLam("_", akTy, boolTy),
			kConst(BoolFalse), kConst(BoolTrue), kConst(BoolFalse), kConst(BoolTrue), kVar(0))), nil); err != nil {
		return err
	}
	accTy := kConst(AccessType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:  AccessType,
		Type:  tType,
		Ctors: []kernel.CtorDecl{{Name: AccessMk, Type: kArrows(natTy, natTy, akTy, natTy, accTy)}},
	}); err != nil {
		return err
	}
	if err := env.AddDef(AccessTid, kArrows(accTy, natTy),
		kLam("a", accTy, kApps(kConst(AccessRec, lOne), kLam("_", accTy, natTy),
			kLam("t", natTy, kLam("ad", natTy, kLam("k", akTy, kLam("tm", natTy, kVar(3))))), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(AccessAddr, kArrows(accTy, natTy),
		kLam("a", accTy, kApps(kConst(AccessRec, lOne), kLam("_", accTy, natTy),
			kLam("t", natTy, kLam("ad", natTy, kLam("k", akTy, kLam("tm", natTy, kVar(2))))), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(AccessKind, kArrows(accTy, akTy),
		kLam("a", accTy, kApps(kConst(AccessRec, lOne), kLam("_", accTy, akTy),
			kLam("t", natTy, kLam("ad", natTy, kLam("k", akTy, kLam("tm", natTy, kVar(1))))), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(AccessTime, kArrows(accTy, natTy),
		kLam("a", accTy, kApps(kConst(AccessRec, lOne), kLam("_", accTy, natTy),
			kLam("t", natTy, kLam("ad", natTy, kLam("k", akTy, kLam("tm", natTy, kVar(0))))), kVar(0))), nil); err != nil {
		return err
	}

	// Fixes #2 & #7c: DRF-SC conflict with happens-before vector clock check:
	// same addr, different threads, NOT (atomic && atomic), at least one write
	// (plain or atomic), and NOT happens-before ordered (vcNew[a.tid] < a.time).
	if err := env.AddDef(AccessConflict, kArrows(vcTy, accTy, accTy, boolTy),
		kLam("vcNew", vcTy, kLam("a", accTy, kLam("b", accTy,
			kApps(kConst(BoolAnd),
				kApps(kConst(NatBeq), kernel.App(kConst(AccessAddr), kVar(1)), kernel.App(kConst(AccessAddr), kVar(0))),
				kApps(kConst(BoolAnd),
					kernel.App(kConst(BoolNot), kApps(kConst(NatBeq), kernel.App(kConst(AccessTid), kVar(1)), kernel.App(kConst(AccessTid), kVar(0)))),
					kApps(kConst(BoolAnd),
						kernel.App(kConst(BoolNot), kApps(kConst(BoolAnd),
							kernel.App(kConst(AccIsAtomic), kernel.App(kConst(AccessKind), kVar(1))),
							kernel.App(kConst(AccIsAtomic), kernel.App(kConst(AccessKind), kVar(0))),
						)),
						kApps(kConst(BoolAnd),
							kApps(kConst(BoolOr),
								kernel.App(kConst(AccIsWrite), kernel.App(kConst(AccessKind), kVar(1))),
								kernel.App(kConst(AccIsWrite), kernel.App(kConst(AccessKind), kVar(0))),
							),
							kApps(kConst(NatLtb),
								kApps(kConst(VCGet), kVar(2), kernel.App(kConst(AccessTid), kVar(1))),
								kernel.App(kConst(AccessTime), kVar(1)),
							),
						),
					),
				),
			)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(HasDataRace, kArrows(kList(accTy), vcTy, accTy, boolTy),
		kLam("pending", kList(accTy), kLam("vcNew", vcTy, kLam("acc", accTy,
			kApps(kConst(ListRec, lOne), accTy, kLam("_", kList(accTy), boolTy),
				kConst(BoolFalse),
				kLam("p", accTy, kLam("rest", kList(accTy), kLam("ih", boolTy,
					kApps(kConst(BoolOr), kApps(kConst(AccessConflict), kVar(4), kVar(2), kVar(3)), kVar(0))))),
				kVar(2))))), nil); err != nil {
		return err
	}

	deferTy := kConst(DeferFrameType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:  DeferFrameType,
		Type:  tType,
		Ctors: []kernel.CtorDecl{{Name: DeferFrameMk, Type: kArrows(natTy, kList(valTy), deferTy)}},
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

	// Dedicated assertion-failure panic payload (symId 0 is reserved by EmbedProgram).
	if err := env.AddDef(AssertFailedMsgId, natTy, kConst(NatZero), nil); err != nil {
		return err
	}
	if err := env.AddDef(AssertFailedVal, valTy, kernel.App(kConst(ValString), kConst(AssertFailedMsgId)), nil); err != nil {
		return err
	}
	if err := env.AddDef(AssertFailedExpr, kConst(ExprType), kernel.App(kConst(ExprLit), kernel.App(kConst(LitString), kConst(AssertFailedMsgId))), nil); err != nil {
		return err
	}

	// Helpers for default initialization and bitvector-to-Nat index conversion.
	bwTy := kConst(BitWidthType)
	bitListTy := kList(boolTy)
	zeroBitList := func(n int) kernel.Term {
		cur := kNil(boolTy)
		for i := 0; i < n; i++ {
			cur = kCons(boolTy, kConst(BoolFalse), cur)
		}
		return cur
	}
	if err := env.AddDef(ZeroBits, kArrows(bwTy, bitListTy),
		kLam("w", bwTy, kApps(kConst(BitWidthRec, lOne), kLam("_", bwTy, bitListTy),
			zeroBitList(8), zeroBitList(16), zeroBitList(32), zeroBitList(64), kVar(0))), nil); err != nil {
		return err
	}
	litTy := kConst(LitType)
	if err := env.AddDef(LitToVal, kArrows(litTy, valTy),
		kLam("l", litTy, kApps(kConst(LitRec, lOne), kLam("_", litTy, valTy),
			kLam("b", boolTy, kernel.App(kConst(ValBool), kVar(0))),
			kLam("bv", bvTy, kLam("s", boolTy, kApps(kConst(ValInt), kVar(1), kVar(0)))),
			kLam("id", natTy, kernel.App(kConst(ValString), kVar(0))),
			kVar(0))), nil); err != nil {
		return err
	}
	tyTy := kConst(TypeType)
	if err := env.AddDef(ZeroVal, kArrows(tyTy, valTy),
		kLam("t", tyTy, kApps(kConst(TypeType+".rec", lOne), kLam("_", tyTy, valTy),
			kConst(ValUnit),                                                                                                          // invalid
			kernel.App(kConst(ValBool), kConst(BoolFalse)),                                                                           // bool
			kLam("w", bwTy, kLam("s", boolTy, kApps(kConst(ValInt), kApps(kConst(BitVecMk), kVar(1), kernel.App(kConst(ZeroBits), kVar(1))), kVar(0)))), // int
			kernel.App(kConst(ValString), kConst(NatZero)),                                                                           // string
			kLam("_", natTy, kConst(ValUnit)),                                                                                        // struct
			kLam("_", tyTy, kLam("_ih", valTy, kConst(ValNil))),                                                                      // ptr
			kLam("_n", natTy, kLam("_", tyTy, kLam("_ih", valTy, kConst(ValUnit)))),                                                  // array
			kLam("_", tyTy, kLam("_ih", valTy, kConst(ValNil))),                                                                      // slice
			kLam("_", natTy, kConst(ValNil)),                                                                                         // func
			kLam("_", natTy, kConst(ValNil)),                                                                                         // interface
			kLam("_", kConst(ChanDirType), kLam("_", tyTy, kLam("_ih", valTy, kConst(ValNil)))),                                      // chan
			kConst(ValUnit),                                                                                                          // mutex
			kLam("_", natTy, kConst(ValUnit)),                                                                                        // named
			kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BitsToNat, kArrows(bitListTy, natTy),
		kLam("bs", bitListTy, kApps(kConst(ListRec, lOne), boolTy, kLam("_", bitListTy, natTy),
			kConst(NatZero),
			kLam("b", boolTy, kLam("rest", bitListTy, kLam("ih", natTy,
				kIfBool(natTy, kVar(2),
					kernel.App(kConst(NatSucc), kApps(kConst(NatAdd), kVar(0), kVar(0))),
					kApps(kConst(NatAdd), kVar(0), kVar(0)))))),
			kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BVToNat, kArrows(bvTy, natTy),
		kLam("bv", bvTy, kernel.App(kConst(BitsToNat), kernel.App(kConst(BitVecBits), kVar(0)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(NatMod, kArrows(natTy, natTy, natTy),
		kLam("a", natTy, kLam("b", natTy,
			kApps(kConst(NatRec, lOne), kLam("_", natTy, natTy),
				kConst(NatZero),
				kLam("_", natTy, kLam("ih", natTy,
					kIfBool(natTy,
						kApps(kConst(NatLeb), kVar(2), kernel.App(kConst(NatSucc), kVar(0))),
						kConst(NatZero),
						kernel.App(kConst(NatSucc), kVar(0))))),
				kVar(1)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(NatMod2, kArrows(natTy, boolTy),
		kLam("n", natTy,
			kApps(kConst(NatRec, lOne), kLam("_", natTy, boolTy),
				kConst(BoolFalse),
				kLam("_", natTy, kLam("ih", boolTy, kernel.App(kConst(BoolNot), kVar(0)))),
				kVar(0))), nil); err != nil {
		return err
	}
	natBoolTy := kProd(natTy, boolTy)
	if err := env.AddDef(NatDiv2, kArrows(natTy, natTy),
		kLam("n", natTy,
			kApps(kConst(ProdFst), natTy, boolTy,
				kApps(kConst(NatRec, lOne), kLam("_", natTy, natBoolTy),
					kPair(natTy, boolTy, kConst(NatZero), kConst(BoolFalse)),
					kLam("_", natTy, kLam("ih", natBoolTy,
						kIfBool(natBoolTy,
							kApps(kConst(ProdSnd), natTy, boolTy, kVar(0)),
							kPair(natTy, boolTy, kernel.App(kConst(NatSucc), kApps(kConst(ProdFst), natTy, boolTy, kVar(0))), kConst(BoolFalse)),
							kPair(natTy, boolTy, kApps(kConst(ProdFst), natTy, boolTy, kVar(0)), kConst(BoolTrue))))),
					kVar(0)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(NatToBits, kArrows(natTy, natTy, bitListTy),
		kLam("len", natTy, kLam("n", natTy,
			kernel.App(
				kApps(kConst(NatRec, lOne), kLam("_", natTy, kArrows(natTy, bitListTy)),
					kLam("_q", natTy, kNil(boolTy)),
					kLam("_", natTy, kLam("ih", kArrows(natTy, bitListTy), kLam("q", natTy,
						kIfBool(bitListTy,
							kernel.App(kConst(NatIsZero), kVar(0)),
							kCons(boolTy, kConst(BoolFalse), kernel.App(kVar(1), kConst(NatZero))),
							kCons(boolTy,
								kernel.App(kConst(NatMod2), kVar(0)),
								kernel.App(kVar(1), kernel.App(kConst(NatDiv2), kVar(0)))))))),
					kVar(1)),
				kVar(0)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(NatToBV, kArrows(bwTy, natTy, bvTy),
		kLam("w", bwTy, kLam("n", natTy,
			kApps(kConst(BitVecMk), kVar(1),
				kApps(kConst(NatToBits), kernel.App(kConst(BitWidthToNat), kVar(1)), kVar(0))))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BVMod, kArrows(bvTy, bvTy, bvTy),
		kLam("a", bvTy, kLam("b", bvTy,
			kApps(kConst(NatToBV),
				kernel.App(kConst(BitVecWidth), kVar(1)),
				kApps(kConst(NatMod),
					kernel.App(kConst(BVToNat), kVar(1)),
					kernel.App(kConst(BVToNat), kVar(0)))))), nil); err != nil {
		return err
	}
	if err := env.AddDef(BVRem, kArrows(boolTy, bvTy, bvTy, bvTy),
		kLam("signed", boolTy, kLam("a", bvTy, kLam("b", bvTy,
			kIfBool(bvTy, kVar(2),
				// Go signed truncated remainder: sign follows dividend a.
				kIfBool(bvTy,
					kernel.App(kConst(BitsSign), kernel.App(kConst(BitVecBits), kVar(1))),
					kernel.App(kConst(BVNeg),
						kApps(kConst(BVMod),
							kernel.App(kConst(BVNeg), kVar(1)),
							kIfBool(bvTy,
								kernel.App(kConst(BitsSign), kernel.App(kConst(BitVecBits), kVar(0))),
								kernel.App(kConst(BVNeg), kVar(0)),
								kVar(0)))),
					kApps(kConst(BVMod),
						kVar(1),
						kIfBool(bvTy,
							kernel.App(kConst(BitsSign), kernel.App(kConst(BitVecBits), kVar(0))),
							kernel.App(kConst(BVNeg), kVar(0)),
							kVar(0)))),
				kApps(kConst(BVMod), kVar(1), kVar(0)))))), nil); err != nil {
		return err
	}

	heapTy := kList(kProd(natTy, valTy))
	if err := env.AddDef(HeapType, tType, heapTy, nil); err != nil {
		return err
	}
	if err := registerAssocHelpers(env, HeapLookup, HeapWrite, valTy); err != nil {
		return err
	}
	if err := env.AddDef(InitSliceHeap, kArrows(heapTy, natTy, natTy, valTy, heapTy),
		kLam("gh", heapTy, kLam("base", natTy, kLam("len", natTy, kLam("zv", valTy,
			kApps(kConst(NatRec, lOne), kLam("_", natTy, heapTy),
				kVar(3),
				kLam("i", natTy, kLam("ih", heapTy,
					kApps(kConst(HeapWrite), kVar(0), kApps(kConst(NatAdd), kVar(4), kVar(1)), kVar(2)))),
				kVar(1)))))), nil); err != nil {
		return err
	}
	if err := env.AddDef(CopySliceHeap, kArrows(heapTy, natTy, natTy, natTy, heapTy),
		kLam("gh", heapTy, kLam("dstBase", natTy, kLam("srcBase", natTy, kLam("n", natTy,
			kApps(kConst(NatRec, lOne), kLam("_", natTy, heapTy),
				kVar(3),
				kLam("i", natTy, kLam("ih", heapTy,
					kApps(kConst(OptionRec, lOne), valTy, kLam("_", kOpt(valTy), heapTy),
						kVar(0),
						kLam("v", valTy, kApps(kConst(HeapWrite), kVar(1), kApps(kConst(NatAdd), kVar(5), kVar(2)), kVar(0))),
						kApps(kConst(HeapLookup), kVar(5), kApps(kConst(NatAdd), kVar(3), kVar(1)))))),
				kVar(0)))))), nil); err != nil {
		return err
	}
	if err := env.AddDef(WriteOptLocal, kArrows(heapTy, kOpt(natTy), valTy, heapTy),
		kLam("h", heapTy, kLam("dst", kOpt(natTy), kLam("v", valTy,
			kApps(kConst(OptionRec, lOne), natTy, kLam("_", kOpt(natTy), heapTy),
				kVar(2),
				kLam("id", natTy, kApps(kConst(HeapWrite), kVar(3), kVar(0), kVar(1))),
				kVar(1))))), nil); err != nil {
		return err
	}
	if err := registerAssocHelpers(env, MutexLookup, MutexWrite, muTy); err != nil {
		return err
	}
	if err := registerAssocHelpers(env, ChanLookup, ChanWrite, chTy); err != nil {
		return err
	}
	// CoreGo.bindParams : Heap -> List Nat -> List Val -> Heap
	if err := env.AddDef(BindParams, kArrows(heapTy, kList(natTy), kList(valTy), heapTy),
		kLam("base", heapTy, kLam("params", kList(natTy),
			kApps(kConst(ListRec, lOne), natTy, kLam("_", kList(natTy), kArrows(kList(valTy), heapTy)),
				kLam("_vs", kList(valTy), kVar(2)),
				kLam("p", natTy, kLam("ps", kList(natTy), kLam("ih", kArrows(kList(valTy), heapTy),
					kLam("vs", kList(valTy), kApps(kConst(ListRec, lOne), valTy, kLam("_", kList(valTy), heapTy),
						kVar(5),
						kLam("v", valTy, kLam("vrest", kList(valTy), kLam("_ihv", heapTy,
							kApps(kConst(HeapWrite), kernel.App(kVar(4), kVar(1)), kVar(6), kVar(2))))),
						kVar(0)))))),
				kVar(0)))), nil); err != nil {
		return err
	}

	deferListTy := kList(deferTy)
	frameTy := kConst(CallFrameType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:  CallFrameType,
		Type:  tType,
		Ctors: []kernel.CtorDecl{{Name: CallFrameMk, Type: kArrows(kList(natTy), heapTy, deferListTy, panicTy, frameTy)}},
	}); err != nil {
		return err
	}
	frameListTy := kList(frameTy)

	muMapTy := kList(kProd(natTy, muTy))
	chMapTy := kList(kProd(natTy, chTy))
	accListTy := kList(accTy)
	valListTy := kList(valTy)
	gTy := kConst(GlobalStateType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:  GlobalStateType,
		Type:  tType,
		Ctors: []kernel.CtorDecl{{Name: GlobalStateMk, Type: kArrows(heapTy, muMapTy, chMapTy, vcMapTy, accListTy, natTy, valListTy, gTy)}},
	}); err != nil {
		return err
	}
	mkGlobalProj := func(name string, resTy kernel.Term, idx int) error {
		return env.AddDef(name, kArrows(gTy, resTy),
			kLam("g", gTy, kApps(kConst(GlobalStateRec, lOne), kLam("_", gTy, resTy),
				kLam("h", heapTy, kLam("ms", muMapTy, kLam("cs", chMapTy, kLam("av", vcMapTy, kLam("ps", accListTy, kLam("na", natTy, kLam("obs", valListTy,
					kVar(6-idx)))))))), kVar(0))), nil)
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
	if err := mkGlobalProj(GlobalAtomicVC, vcMapTy, 3); err != nil {
		return err
	}
	if err := mkGlobalProj(GlobalPending, accListTy, 4); err != nil {
		return err
	}
	if err := mkGlobalProj(GlobalNextAddr, natTy, 5); err != nil {
		return err
	}
	if err := mkGlobalProj(GlobalObs, valListTy, 6); err != nil {
		return err
	}

	locTy := kConst(LocalStateType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:  LocalStateType,
		Type:  tType,
		Ctors: []kernel.CtorDecl{{Name: LocalStateMk, Type: kArrows(heapTy, deferListTy, panicTy, vcTy, frameListTy, locTy)}},
	}); err != nil {
		return err
	}
	mkLocalProj := func(name string, resTy kernel.Term, idx int) error {
		return env.AddDef(name, kArrows(locTy, resTy),
			kLam("l", locTy, kApps(kConst(LocalStateRec, lOne), kLam("_", locTy, resTy),
				kLam("h", heapTy, kLam("ds", deferListTy, kLam("p", panicTy, kLam("vc", vcTy, kLam("fs", frameListTy, kVar(4-idx)))))), kVar(0))), nil)
	}
	if err := mkLocalProj(LocalLocals, heapTy, 0); err != nil {
		return err
	}
	if err := mkLocalProj(LocalDefers, deferListTy, 1); err != nil {
		return err
	}
	if err := mkLocalProj(LocalPanic, panicTy, 2); err != nil {
		return err
	}
	if err := mkLocalProj(LocalVC, vcTy, 3); err != nil {
		return err
	}
	if err := mkLocalProj(LocalFrames, frameListTy, 4); err != nil {
		return err
	}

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

	thTy := kConst(ThreadStateType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:  ThreadStateType,
		Type:  tType,
		Ctors: []kernel.CtorDecl{{Name: ThreadStateMk, Type: kArrows(natTy, stmtTy, locTy, thTy)}},
	}); err != nil {
		return err
	}
	if err := env.AddDef(ThreadTid, kArrows(thTy, natTy),
		kLam("th", thTy, kApps(kConst(ThreadStateRec, lOne), kLam("_", thTy, natTy),
			kLam("id", natTy, kLam("s", stmtTy, kLam("l", locTy, kVar(2)))), kVar(0))), nil); err != nil {
		return err
	}
	if err := env.AddDef(TidInThreads, kArrows(natTy, kList(thTy), boolTy),
		kLam("tid", natTy, kLam("ts", kList(thTy),
			kApps(kConst(ListRec, lOne), thTy, kLam("_", kList(thTy), boolTy),
				kConst(BoolFalse),
				kLam("th", thTy, kLam("rest", kList(thTy), kLam("ih", boolTy,
					kApps(kConst(BoolOr), kApps(kConst(NatBeq), kernel.App(kConst(ThreadTid), kVar(2)), kVar(4)), kVar(0))))),
				kVar(0)))), nil); err != nil {
		return err
	}
	sysTy := kConst(SysStateType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:  SysStateType,
		Type:  tType,
		Ctors: []kernel.CtorDecl{{Name: SysStateMk, Type: kArrows(kList(thTy), gTy, sysTy)}},
	}); err != nil {
		return err
	}
	sysCfgTy := kConst(SysConfigType)
	return env.AddInductive(kernel.InductiveDecl{
		Name: SysConfigType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: SysConfigRunning, Type: kArrows(sysTy, sysCfgTy)},
			{Name: SysConfigUB, Type: sysCfgTy},
			{Name: SysConfigTerminated, Type: kArrows(gTy, sysCfgTy)},
			{Name: SysConfigPanicked, Type: kArrows(valTy, gTy, sysCfgTy)},
		},
	})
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
				kNone(valTy), mkNone(boolTy),
				kLam("bv1", bvTy, kLam("s1", boolTy,
					kApps(kConst(ValRec, lOne), kLam("_", valTy, optValTy),
						kNone(valTy), mkNone(boolTy),
						kLam("bv2", bvTy, kLam("s2", boolTy,
							kIfBool(optValTy,
								kApps(kConst(BitWidthEqb), kernel.App(kConst(BitVecWidth), kVar(3)), kernel.App(kConst(BitVecWidth), kVar(1))),
								kSome(valTy, resFn(kVar(3), kVar(2), kVar(1), kVar(0))),
								kNone(valTy)))),
						mkNone(natTy), mkNone(natTy), kNone(valTy), mkNone(natTy), mkNone(natTy), mkNone(natTy), kVar(2)))),
				mkNone(natTy), mkNone(natTy), kNone(valTy), mkNone(natTy), mkNone(natTy), mkNone(natTy), kVar(1))))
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
				kLam("b1", boolTy, kApps(kConst(ValRec, lOne), kLam("_", valTy, optValTy),
					kNone(valTy),
					kLam("b2", boolTy, kSome(valTy, kernel.App(kConst(ValBool), kApps(kConst(opConst), kVar(1), kVar(0))))),
					mkNone(bvTy, boolTy), mkNone(natTy), mkNone(natTy), kNone(valTy), mkNone(natTy), mkNone(natTy), mkNone(natTy), kVar(1))),
				mkNone(bvTy, boolTy), mkNone(natTy), mkNone(natTy), kNone(valTy), mkNone(natTy), mkNone(natTy), mkNone(natTy), kVar(1))))
	}
	intBinOp := func(bvOp string) kernel.Term {
		return matchTwoInts(func(bv1, s1, bv2, _ kernel.Term) kernel.Term {
			return kApps(kConst(ValInt), kApps(kConst(bvOp), bv1, bv2), s1)
		})
	}
	intCmpOp := func(bvCmp string) kernel.Term {
		return matchTwoInts(func(bv1, s1, bv2, _ kernel.Term) kernel.Term {
			return kernel.App(kConst(ValBool), kApps(kConst(bvCmp), s1, bv1, bv2))
		})
	}
	intModOp := func() kernel.Term {
		mkNone := func(tys ...kernel.Term) kernel.Term {
			cur := kNone(valTy)
			for i := len(tys) - 1; i >= 0; i-- {
				cur = kLam("_", tys[i], cur)
			}
			return cur
		}
		return kLam("v1", valTy, kLam("v2", valTy,
			kApps(kConst(ValRec, lOne), kLam("_", valTy, optValTy),
				kNone(valTy), mkNone(boolTy),
				kLam("bv1", bvTy, kLam("s1", boolTy,
					kApps(kConst(ValRec, lOne), kLam("_", valTy, optValTy),
						kNone(valTy), mkNone(boolTy),
						kLam("bv2", bvTy, kLam("s2", boolTy,
							kIfBool(optValTy,
								kApps(kConst(BitWidthEqb), kernel.App(kConst(BitVecWidth), kVar(3)), kernel.App(kConst(BitVecWidth), kVar(1))),
								kIfBool(optValTy,
									kernel.App(kConst(NatIsZero), kernel.App(kConst(BVToNat), kVar(1))),
									kNone(valTy),
									kSome(valTy, kApps(kConst(ValInt), kApps(kConst(BVRem), kVar(2), kVar(3), kVar(1)), kVar(2)))),
								kNone(valTy)))),
						mkNone(natTy), mkNone(natTy), kNone(valTy), mkNone(natTy), mkNone(natTy), mkNone(natTy), kVar(2)))),
				mkNone(natTy), mkNone(natTy), kNone(valTy), mkNone(natTy), mkNone(natTy), mkNone(natTy), kVar(1))))
	}
	if err := env.AddDef(EvalBinOp, kArrows(binOpTy, valTy, valTy, optValTy),
		kLam("op", binOpTy, kLam("v1", valTy, kLam("v2", valTy,
			kApps(kConst(BinOpRec, lOne), kLam("_", binOpTy, optValTy),
				kApps(intBinOp(BVAdd), kVar(1), kVar(0)),
				kApps(intBinOp(BVSub), kVar(1), kVar(0)),
				kApps(intBinOp(BVMul), kVar(1), kVar(0)),
				kApps(intModOp(), kVar(1), kVar(0)),
				kApps(intBinOp(BVAnd), kVar(1), kVar(0)),
				kApps(intBinOp(BVOr), kVar(1), kVar(0)),
				kApps(intBinOp(BVXor), kVar(1), kVar(0)),
				kSome(valTy, kernel.App(kConst(ValBool), kApps(kConst(ValEqb), kVar(1), kVar(0)))),
				kSome(valTy, kernel.App(kConst(ValBool), kernel.App(kConst(BoolNot), kApps(kConst(ValEqb), kVar(1), kVar(0))))),
				kApps(intCmpOp(BVLt), kVar(1), kVar(0)),
				kApps(intCmpOp(BVLe), kVar(1), kVar(0)),
				kApps(matchTwoBools(BoolAnd), kVar(1), kVar(0)),
				kApps(matchTwoBools(BoolOr), kVar(1), kVar(0)),
				kLam("_", natTy, kNone(valTy)),
				kVar(2))))), nil); err != nil {
		return err
	}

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
				kApps(kConst(ValRec, lOne), kLam("_", valTy, optValTy), kNone(valTy), mkNone1(boolTy),
					kLam("bv", bvTy, kLam("s", boolTy, kSome(valTy, kApps(kConst(ValInt), kernel.App(kConst(BVNeg), kVar(1)), kVar(0))))),
					mkNone1(natTy), mkNone1(natTy), kNone(valTy), mkNone1(natTy), mkNone1(natTy), mkNone1(natTy), kVar(0)),
				kApps(kConst(ValRec, lOne), kLam("_", valTy, optValTy), kNone(valTy),
					kLam("b", boolTy, kSome(valTy, kernel.App(kConst(ValBool), kernel.App(kConst(BoolNot), kVar(0))))),
					mkNone1(bvTy, boolTy), mkNone1(natTy), mkNone1(natTy), kNone(valTy), mkNone1(natTy), mkNone1(natTy), mkNone1(natTy), kVar(0)),
				kApps(kConst(ValRec, lOne), kLam("_", valTy, optValTy), kNone(valTy), mkNone1(boolTy),
					kLam("bv", bvTy, kLam("s", boolTy, kSome(valTy, kApps(kConst(ValInt), kernel.App(kConst(BVNot), kVar(1)), kVar(0))))),
					mkNone1(natTy), mkNone1(natTy), kNone(valTy), mkNone1(natTy), mkNone1(natTy), mkNone1(natTy), kVar(0)),
				kNone(valTy), kNone(valTy), kLam("_", natTy, kNone(valTy)), kVar(1)))), nil); err != nil {
		return err
	}

	tyTy := kConst(TypeType)
	ckTy := kConst(CallKindType)
	aoTy := kConst(AtomicOpType)
	if err := env.AddDef(EvalExpr, kArrows(heapTy, heapTy, exprTy, optValTy),
		kLam("locals", heapTy, kLam("globals", heapTy, kLam("e", exprTy,
			kApps(kConst(ExprRec, lOne), kLam("_", exprTy, optValTy),
				kNone(valTy),
				// eIdent: locals only
				kLam("id", natTy, kLam("_ty", tyTy, kApps(kConst(HeapLookup), kVar(4), kVar(1)))),
				// eGlobal: globals only
				kLam("addr", natTy, kLam("_ty", tyTy, kApps(kConst(HeapLookup), kVar(3), kVar(1)))),
				kLam("lit", litTy, kApps(kConst(LitRec, lOne), kLam("_", litTy, optValTy),
					kLam("b", boolTy, kSome(valTy, kernel.App(kConst(ValBool), kVar(0)))),
					kLam("bv", bvTy, kLam("s", boolTy, kSome(valTy, kApps(kConst(ValInt), kVar(1), kVar(0))))),
					kLam("id", natTy, kSome(valTy, kernel.App(kConst(ValString), kVar(0)))), kVar(0))),
				kLam("_ty", tyTy, kSome(valTy, kConst(ValNil))),
				kLam("op", binOpTy, kLam("_l", exprTy, kLam("_r", exprTy, kLam("ihl", optValTy, kLam("ihr", optValTy,
					kApps(kConst(OptionRec, lOne), valTy, kLam("_", optValTy, optValTy), kNone(valTy),
						kLam("v1", valTy, kApps(kConst(OptionRec, lOne), valTy, kLam("_", optValTy, optValTy), kNone(valTy),
							kLam("v2", valTy, kApps(kConst(EvalBinOp), kVar(6), kVar(1), kVar(0))), kVar(1))),
						kVar(1))))))),
				kLam("op", unOpTy, kLam("_x", exprTy, kLam("ihx", optValTy,
					kApps(kConst(OptionRec, lOne), valTy, kLam("_", optValTy, optValTy), kNone(valTy),
						kLam("v", valTy, kApps(kConst(EvalUnOp), kVar(3), kVar(0))), kVar(0))))),
				kLam("_ck", ckTy, kLam("_c", natTy, kLam("_ao", aoTy, kLam("_args", kList(exprTy), kNone(valTy))))),
				kLam("_b", exprTy, kLam("_f", natTy, kLam("_ih", optValTy, kNone(valTy)))),
				kLam("_b", exprTy, kLam("_i", exprTy, kLam("_ihb", optValTy, kLam("_ihi", optValTy, kNone(valTy))))),
				kLam("_ty", tyTy, kLam("_x", exprTy, kLam("ihx", optValTy, kVar(0)))),
				kLam("_ty", tyTy, kLam("_cap", natTy, kNone(valTy))),
				kLam("fid", natTy, kSome(valTy, kernel.App(kConst(ValClosure), kVar(0)))),
				kLam("_ch", exprTy, kLam("_ih", optValTy, kNone(valTy))),
				kNone(valTy),
				kLam("_v", exprTy, kLam("_ih", optValTy, kNone(valTy))),
				kLam("_ch", exprTy, kLam("_ih", optValTy, kNone(valTy))),
				kLam("_code", natTy, kNone(valTy)),
				kVar(0))))), nil); err != nil {
		return err
	}
	optListValTy := kOpt(kList(valTy))
	if err := env.AddDef(EvalExprList, kArrows(heapTy, heapTy, kList(exprTy), optListValTy),
		kLam("locals", heapTy, kLam("globals", heapTy, kLam("es", kList(exprTy),
			kApps(kConst(ListRec, lOne), exprTy, kLam("_", kList(exprTy), optListValTy),
				kSome(kList(valTy), kNil(valTy)),
				kLam("e", exprTy, kLam("rest", kList(exprTy), kLam("ih", optListValTy,
					kApps(kConst(OptionRec, lOne), valTy, kLam("_", optValTy, optListValTy), kNone(kList(valTy)),
						kLam("v", valTy, kApps(kConst(OptionRec, lOne), kList(valTy), kLam("_", optListValTy, optListValTy), kNone(kList(valTy)),
							kLam("vs", kList(valTy), kSome(kList(valTy), kCons(valTy, kVar(1), kVar(0)))), kVar(1))),
						kApps(kConst(EvalExpr), kVar(5), kVar(4), kVar(2)))))),
				kVar(0))))), nil); err != nil {
		return err
	}

	// CoreGo.commReady : LocalState -> GlobalState -> CommOp -> Bool (buffered readiness)
	commTy := kConst(CommOpType)
	locTy := kConst(LocalStateType)
	gTy := kConst(GlobalStateType)
	chTy := kConst(ChanStateType)
	chEntryTy := kProd(valTy, kConst(VClockType))
	mkNotChan := func(tys ...kernel.Term) kernel.Term {
		cur := kConst(BoolFalse)
		for i := len(tys) - 1; i >= 0; i-- {
			cur = kLam("_", tys[i], cur)
		}
		return cur
	}
	if err := env.AddDef(CommReady, kArrows(locTy, gTy, commTy, boolTy),
		kLam("l", locTy, kLam("g", gTy, kLam("op", commTy,
			kApps(kConst(CommOpRec, lOne), kLam("_", commTy, boolTy),
				kConst(BoolFalse), // default is NOT a comm arm
				// commSend ch v
				kLam("ch", exprTy, kLam("_v", exprTy,
					kApps(kConst(OptionRec, lOne), valTy, kLam("_", optValTy, boolTy), kConst(BoolFalse),
						kLam("cv", valTy, kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy),
							kConst(BoolFalse), mkNotChan(boolTy), mkNotChan(kConst(BitVecType), boolTy), mkNotChan(natTy), mkNotChan(natTy), kConst(BoolFalse),
							kLam("addr", natTy, kApps(kConst(OptionRec, lOne), chTy, kLam("_", kOpt(chTy), boolTy), kConst(BoolFalse),
								kLam("cs", chTy, kApps(kConst(BoolAnd),
									kernel.App(kConst(BoolNot), kernel.App(kConst(ChanStateClosed), kVar(0))),
									kApps(kConst(NatLtb), kApps(kConst(ListLength), chEntryTy, kernel.App(kConst(ChanStateBuf), kVar(0))), kernel.App(kConst(ChanStateCap), kVar(0))))),
								kApps(kConst(ChanLookup), kernel.App(kConst(GlobalChans), kVar(5)), kVar(0)))),
							mkNotChan(natTy), mkNotChan(natTy), kVar(0))),
						kApps(kConst(EvalExpr), kernel.App(kConst(LocalLocals), kVar(4)), kernel.App(kConst(GlobalHeap), kVar(3)), kVar(1))))),
				// commRecv ch dst
				kLam("ch", exprTy, kLam("_dst", natTy,
					kApps(kConst(OptionRec, lOne), valTy, kLam("_", optValTy, boolTy), kConst(BoolFalse),
						kLam("cv", valTy, kApps(kConst(ValRec, lOne), kLam("_", valTy, boolTy),
							kConst(BoolFalse), mkNotChan(boolTy), mkNotChan(kConst(BitVecType), boolTy), mkNotChan(natTy), mkNotChan(natTy), kConst(BoolFalse),
							kLam("addr", natTy, kApps(kConst(OptionRec, lOne), chTy, kLam("_", kOpt(chTy), boolTy), kConst(BoolFalse),
								kLam("cs", chTy, kApps(kConst(BoolOr),
									kernel.App(kConst(ChanStateClosed), kVar(0)),
									kApps(kConst(NatLtb), kConst(NatZero), kApps(kConst(ListLength), chEntryTy, kernel.App(kConst(ChanStateBuf), kVar(0)))))),
								kApps(kConst(ChanLookup), kernel.App(kConst(GlobalChans), kVar(5)), kVar(0)))),
							mkNotChan(natTy), mkNotChan(natTy), kVar(0))),
						kApps(kConst(EvalExpr), kernel.App(kConst(LocalLocals), kVar(4)), kernel.App(kConst(GlobalHeap), kVar(3)), kVar(1))))),
				kVar(0))))), nil); err != nil {
		return err
	}
	armTy := kProd(commTy, kConst(StmtType))
	return env.AddDef(NoCommReady, kArrows(locTy, gTy, kList(armTy), boolTy),
		kLam("l", locTy, kLam("g", gTy, kLam("arms", kList(armTy),
			kApps(kConst(ListRec, lOne), armTy, kLam("_", kList(armTy), boolTy),
				kConst(BoolTrue),
				kLam("arm", armTy, kLam("rest", kList(armTy), kLam("ih", boolTy,
					kApps(kConst(BoolAnd),
						kernel.App(kConst(BoolNot), kApps(kConst(CommReady), kVar(5), kVar(4), kApps(kConst(ProdFst), commTy, kConst(StmtType), kVar(2)))),
						kVar(0))))),
				kVar(0))))), nil)
}

func registerWitnesses(env *kernel.Env) error {
	natTy := kConst(NatType)
	boolTy := kConst(BoolType)
	valTy := kConst(ValType)
	exprTy := kConst(ExprType)
	heapTy := kConst(HeapType)
	muTy := kConst(MutexStateType)
	muMapTy := kList(kProd(natTy, muTy))
	chTy := kConst(ChanStateType)
	chMapTy := kList(kProd(natTy, chTy))
	vcTy := kConst(VClockType)
	vcMapTy := kConst(VCMapType)
	accTy := kConst(AccessType)
	locTy := kConst(LocalStateType)
	gTy := kConst(GlobalStateType)
	commTy := kConst(CommOpType)
	armTy := kProd(commTy, kConst(StmtType))
	chEntryTy := kProd(valTy, vcTy)

	// Direct inductive big-step evaluation & shallow witness relations
	// (keeps kernel/inductive.go checkNoOccurrence shallow while matching
	// computational CoreGo.* definitions 1:1 with zero axioms).
	bvTy := kConst(BitVecType)
	bitListTy := kList(boolTy)
	optValTy := kOpt(valTy)
	optListValTy := kOpt(kList(valTy))
	binOpTy := kConst(BinOpType)
	tyTy := kConst(TypeType)

	// Shallow Bool full-adder helpers (depth <= 6, no BoolXor/BoolNot chains).
	bitSum := func(x, y, c kernel.Term) kernel.Term {
		return kApps(kConst(BoolRec, lOne), kLam("_", boolTy, boolTy),
			kApps(kConst(BoolRec, lOne), kLam("_", boolTy, boolTy), c, kApps(kConst(BoolRec, lOne), kLam("_", boolTy, boolTy), kConst(BoolTrue), kConst(BoolFalse), c), y),
			kApps(kConst(BoolRec, lOne), kLam("_", boolTy, boolTy), kApps(kConst(BoolRec, lOne), kLam("_", boolTy, boolTy), kConst(BoolTrue), kConst(BoolFalse), c), c, y),
			x)
	}
	bitCarry := func(x, y, c kernel.Term) kernel.Term {
		return kApps(kConst(BoolRec, lOne), kLam("_", boolTy, boolTy),
			kApps(kConst(BoolRec, lOne), kLam("_", boolTy, boolTy), kConst(BoolFalse), c, y),
			kApps(kConst(BoolRec, lOne), kLam("_", boolTy, boolTy), c, kConst(BoolTrue), y),
			x)
	}
	// CoreGo.BitsAddRel : Bool -> List Bool -> List Bool -> List Bool -> Prop
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: "CoreGo.BitsAddRel",
		Type: kArrows(boolTy, bitListTy, bitListTy, bitListTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: "CoreGo.BitsAddRel.nil", Type: kPi("c", boolTy, kPi("b", bitListTy,
				kApps(kConst("CoreGo.BitsAddRel"), kVar(1), kNil(boolTy), kVar(0), kNil(boolTy))))},
			{Name: "CoreGo.BitsAddRel.cons0", Type: kPi("c", boolTy, kPi("x", boolTy, kPi("xs", bitListTy, kPi("rs", bitListTy,
				kernel.Arrow(
					kApps(kConst("CoreGo.BitsAddRel"), bitCarry(kVar(2), kConst(BoolFalse), kVar(3)), kVar(1), kNil(boolTy), kVar(0)),
					kApps(kConst("CoreGo.BitsAddRel"), kVar(3), kCons(boolTy, kVar(2), kVar(1)), kNil(boolTy), kCons(boolTy, bitSum(kVar(2), kConst(BoolFalse), kVar(3)), kVar(0))))))))},
			{Name: "CoreGo.BitsAddRel.cons1", Type: kPi("c", boolTy, kPi("x", boolTy, kPi("y", boolTy, kPi("xs", bitListTy, kPi("ys", bitListTy, kPi("rs", bitListTy,
				kernel.Arrow(
					kApps(kConst("CoreGo.BitsAddRel"), bitCarry(kVar(4), kVar(3), kVar(5)), kVar(2), kVar(1), kVar(0)),
					kApps(kConst("CoreGo.BitsAddRel"), kVar(5), kCons(boolTy, kVar(4), kVar(2)), kCons(boolTy, kVar(3), kVar(1)), kCons(boolTy, bitSum(kVar(4), kVar(3), kVar(5)), kVar(0))))))))))},
		},
	}); err != nil {
		return err
	}
	// CoreGo.EvalBinOpEq : BinOp -> Val -> Val -> Option Val -> Prop
	// Holds for every CoreGo.evalBinOp step; BV ops use CoreGo.BitsAddRel / shallow helpers.
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: EvalBinOpEq,
		Type: kArrows(binOpTy, valTy, valTy, optValTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: "CoreGo.EvalBinOpEq.add", Type: kPi("w", kConst(BitWidthType), kPi("s1", boolTy, kPi("s2", boolTy, kPi("bs1", bitListTy, kPi("bs2", bitListTy, kPi("bs3", bitListTy,
				kernel.Arrow(
					kApps(kConst("CoreGo.BitsAddRel"), kConst(BoolFalse), kVar(2), kVar(1), kVar(0)),
					kApps(kConst(EvalBinOpEq), kConst(BinOpAdd),
						kApps(kConst(ValInt), kApps(kConst(BitVecMk), kVar(5), kVar(2)), kVar(4)),
						kApps(kConst(ValInt), kApps(kConst(BitVecMk), kVar(5), kVar(1)), kVar(3)),
						kSome(valTy, kApps(kConst(ValInt), kApps(kConst(BitVecMk), kVar(5), kVar(0)), kVar(4)))))))))))},
			{Name: "CoreGo.EvalBinOpEq.eq", Type: kPi("v1", valTy, kPi("v2", valTy, kPi("r", boolTy,
				kernel.Arrow(kEq(lOne, boolTy, kApps(kConst(ValEqb), kVar(2), kVar(1)), kVar(0)),
					kApps(kConst(EvalBinOpEq), kConst(BinOpEq), kVar(2), kVar(1), kSome(valTy, kernel.App(kConst(ValBool), kVar(0))))))))},
			{Name: "CoreGo.EvalBinOpEq.ne", Type: kPi("v1", valTy, kPi("v2", valTy, kPi("r", boolTy,
				kernel.Arrow(kEq(lOne, boolTy, kApps(kConst(ValEqb), kVar(2), kVar(1)), kVar(0)),
					kApps(kConst(EvalBinOpEq), kConst(BinOpNe), kVar(2), kVar(1), kSome(valTy, kernel.App(kConst(ValBool), kernel.App(kConst(BoolNot), kVar(0)))))))))},
			{Name: "CoreGo.EvalBinOpEq.lt", Type: kPi("w", kConst(BitWidthType), kPi("s1", boolTy, kPi("s2", boolTy, kPi("bs1", bitListTy, kPi("bs2", bitListTy, kPi("r", boolTy,
				kernel.Arrow(kEq(lOne, boolTy, kApps(kConst(BVLt), kVar(4), kApps(kConst(BitVecMk), kVar(5), kVar(2)), kApps(kConst(BitVecMk), kVar(5), kVar(1))), kVar(0)),
					kApps(kConst(EvalBinOpEq), kConst(BinOpLt),
						kApps(kConst(ValInt), kApps(kConst(BitVecMk), kVar(5), kVar(2)), kVar(4)),
						kApps(kConst(ValInt), kApps(kConst(BitVecMk), kVar(5), kVar(1)), kVar(3)),
						kSome(valTy, kernel.App(kConst(ValBool), kVar(0)))))))))))},
			{Name: "CoreGo.EvalBinOpEq.le", Type: kPi("w", kConst(BitWidthType), kPi("s1", boolTy, kPi("s2", boolTy, kPi("bs1", bitListTy, kPi("bs2", bitListTy, kPi("r", boolTy,
				kernel.Arrow(kEq(lOne, boolTy, kApps(kConst(BVLe), kVar(4), kApps(kConst(BitVecMk), kVar(5), kVar(2)), kApps(kConst(BitVecMk), kVar(5), kVar(1))), kVar(0)),
					kApps(kConst(EvalBinOpEq), kConst(BinOpLe),
						kApps(kConst(ValInt), kApps(kConst(BitVecMk), kVar(5), kVar(2)), kVar(4)),
						kApps(kConst(ValInt), kApps(kConst(BitVecMk), kVar(5), kVar(1)), kVar(3)),
						kSome(valTy, kernel.App(kConst(ValBool), kVar(0)))))))))))},
			{Name: "CoreGo.EvalBinOpEq.logAnd", Type: kPi("b1", boolTy, kPi("b2", boolTy,
				kApps(kConst(EvalBinOpEq), kConst(BinOpLogAnd), kernel.App(kConst(ValBool), kVar(1)), kernel.App(kConst(ValBool), kVar(0)),
					kSome(valTy, kernel.App(kConst(ValBool), kApps(kConst(BoolAnd), kVar(1), kVar(0)))))))},
			{Name: EvalBinOpEqSub, Type: kPi("v1", valTy, kPi("v2", valTy, kPi("r", optValTy,
				kernel.Arrow(kEq(lOne, optValTy, kApps(kConst(EvalBinOp), kConst(BinOpSub), kVar(2), kVar(1)), kVar(0)),
					kApps(kConst(EvalBinOpEq), kConst(BinOpSub), kVar(2), kVar(1), kVar(0))))))},
			{Name: EvalBinOpEqMod, Type: kPi("v1", valTy, kPi("v2", valTy, kPi("r", optValTy,
				kernel.Arrow(kEq(lOne, optValTy, kApps(kConst(EvalBinOp), kConst(BinOpMod), kVar(2), kVar(1)), kVar(0)),
					kApps(kConst(EvalBinOpEq), kConst(BinOpMod), kVar(2), kVar(1), kVar(0))))))},
			{Name: "CoreGo.EvalBinOpEq.logOr", Type: kPi("b1", boolTy, kPi("b2", boolTy,
				kApps(kConst(EvalBinOpEq), kConst(BinOpLogOr), kernel.App(kConst(ValBool), kVar(1)), kernel.App(kConst(ValBool), kVar(0)),
					kSome(valTy, kernel.App(kConst(ValBool), kApps(kConst(BoolOr), kVar(1), kVar(0)))))))},
		},
	}); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: EvalUnOpEq,
		Type: kArrows(kConst(UnOpType), valTy, optValTy, tProp),
		Ctors: []kernel.CtorDecl{{
			Name: EvalUnOpEqMk,
			Type: kPi("op", kConst(UnOpType), kPi("v", valTy, kPi("r", optValTy,
				kernel.Arrow(kEq(lOne, optValTy, kApps(kConst(EvalUnOp), kVar(2), kVar(1)), kVar(0)),
					kApps(kConst(EvalUnOpEq), kVar(2), kVar(1), kVar(0)))))),
		}},
	}); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: EvalEq,
		Type: kArrows(heapTy, heapTy, exprTy, optValTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: "CoreGo.EvalEq.ident", Type: kPi("lh", heapTy, kPi("gh", heapTy, kPi("id", natTy, kPi("ty", tyTy,
				kApps(kConst(EvalEq), kVar(3), kVar(2), kApps(kConst(ExprIdent), kVar(1), kVar(0)), kApps(kConst(HeapLookup), kVar(3), kVar(1)))))))},
			{Name: "CoreGo.EvalEq.global", Type: kPi("lh", heapTy, kPi("gh", heapTy, kPi("addr", natTy, kPi("ty", tyTy,
				kApps(kConst(EvalEq), kVar(3), kVar(2), kApps(kConst(ExprGlobal), kVar(1), kVar(0)), kApps(kConst(HeapLookup), kVar(2), kVar(1)))))))},
			{Name: "CoreGo.EvalEq.litBool", Type: kPi("lh", heapTy, kPi("gh", heapTy, kPi("b", boolTy,
				kApps(kConst(EvalEq), kVar(2), kVar(1), kernel.App(kConst(ExprLit), kernel.App(kConst(LitBool), kVar(0))), kSome(valTy, kernel.App(kConst(ValBool), kVar(0)))))))},
			{Name: "CoreGo.EvalEq.litInt", Type: kPi("lh", heapTy, kPi("gh", heapTy, kPi("bv", bvTy, kPi("s", boolTy,
				kApps(kConst(EvalEq), kVar(3), kVar(2), kernel.App(kConst(ExprLit), kApps(kConst(LitInt), kVar(1), kVar(0))), kSome(valTy, kApps(kConst(ValInt), kVar(1), kVar(0))))))))},
			{Name: "CoreGo.EvalEq.litString", Type: kPi("lh", heapTy, kPi("gh", heapTy, kPi("id", natTy,
				kApps(kConst(EvalEq), kVar(2), kVar(1), kernel.App(kConst(ExprLit), kernel.App(kConst(LitString), kVar(0))), kSome(valTy, kernel.App(kConst(ValString), kVar(0)))))))},
			{Name: "CoreGo.EvalEq.nil", Type: kPi("lh", heapTy, kPi("gh", heapTy, kPi("ty", tyTy,
				kApps(kConst(EvalEq), kVar(2), kVar(1), kernel.App(kConst(ExprNil), kVar(0)), kSome(valTy, kConst(ValNil))))))},
			{Name: "CoreGo.EvalEq.closure", Type: kPi("lh", heapTy, kPi("gh", heapTy, kPi("fid", natTy,
				kApps(kConst(EvalEq), kVar(2), kVar(1), kernel.App(kConst(ExprClosure), kVar(0)), kSome(valTy, kernel.App(kConst(ValClosure), kVar(0)))))))},
			{Name: "CoreGo.EvalEq.conv", Type: kPi("lh", heapTy, kPi("gh", heapTy, kPi("ty", tyTy, kPi("x", exprTy, kPi("r", optValTy,
				kernel.Arrow(kApps(kConst(EvalEq), kVar(4), kVar(3), kVar(1), kVar(0)),
					kApps(kConst(EvalEq), kVar(4), kVar(3), kApps(kConst(ExprConv), kVar(2), kVar(1)), kVar(0))))))))},
			{Name: "CoreGo.EvalEq.binary", Type: kPi("lh", heapTy, kPi("gh", heapTy, kPi("op", binOpTy, kPi("l", exprTy, kPi("r", exprTy, kPi("v1", valTy, kPi("v2", valTy, kPi("res", optValTy,
				kernel.Arrow(kApps(kConst(EvalEq), kVar(7), kVar(6), kVar(4), kSome(valTy, kVar(2))),
					kernel.Arrow(kApps(kConst(EvalEq), kVar(7), kVar(6), kVar(3), kSome(valTy, kVar(1))),
						kernel.Arrow(kApps(kConst(EvalBinOpEq), kVar(5), kVar(2), kVar(1), kVar(0)),
							kApps(kConst(EvalEq), kVar(7), kVar(6), kApps(kConst(ExprBinary), kVar(5), kVar(4), kVar(3)), kVar(0)))))))))))))},
			{Name: EvalEqUnary, Type: kPi("lh", heapTy, kPi("gh", heapTy, kPi("op", kConst(UnOpType), kPi("x", exprTy, kPi("v", valTy, kPi("res", optValTy,
				kernel.Arrow(kApps(kConst(EvalEq), kVar(5), kVar(4), kVar(2), kSome(valTy, kVar(1))),
					kernel.Arrow(kApps(kConst(EvalUnOpEq), kVar(3), kVar(1), kVar(0)),
						kApps(kConst(EvalEq), kVar(5), kVar(4), kApps(kConst(ExprUnary), kVar(3), kVar(2)), kVar(0))))))))))},
		},
	}); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: EvalListEq,
		Type: kArrows(heapTy, heapTy, kList(exprTy), optListValTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: "CoreGo.EvalListEq.nil", Type: kPi("lh", heapTy, kPi("gh", heapTy,
				kApps(kConst(EvalListEq), kVar(1), kVar(0), kNil(exprTy), kSome(kList(valTy), kNil(valTy)))))},
			{Name: "CoreGo.EvalListEq.cons", Type: kPi("lh", heapTy, kPi("gh", heapTy, kPi("e", exprTy, kPi("es", kList(exprTy), kPi("v", valTy, kPi("vs", kList(valTy),
				kernel.Arrow(kApps(kConst(EvalEq), kVar(5), kVar(4), kVar(3), kSome(valTy, kVar(1))),
					kernel.Arrow(kApps(kConst(EvalListEq), kVar(5), kVar(4), kVar(2), kSome(kList(valTy), kVar(0))),
						kApps(kConst(EvalListEq), kVar(5), kVar(4), kCons(exprTy, kVar(3), kVar(2)), kSome(kList(valTy), kCons(valTy, kVar(1), kVar(0))))))))))))},
		},
	}); err != nil {
		return err
	}
	if err := addEqWitness(env, HeapLookupEq, HeapLookupEqMk, []kernel.Term{heapTy, natTy}, kOpt(valTy),
		func(a []kernel.Term) kernel.Term { return kApps(kConst(HeapLookup), a[0], a[1]) }); err != nil {
		return err
	}
	if err := addEqWitness(env, HeapWriteEq, HeapWriteEqMk, []kernel.Term{heapTy, natTy, valTy}, heapTy,
		func(a []kernel.Term) kernel.Term { return kApps(kConst(HeapWrite), a[0], a[1], a[2]) }); err != nil {
		return err
	}
	if err := addEqWitness(env, WriteOptLocalEq, WriteOptLocalEqMk, []kernel.Term{heapTy, kOpt(natTy), valTy}, heapTy,
		func(a []kernel.Term) kernel.Term { return kApps(kConst(WriteOptLocal), a[0], a[1], a[2]) }); err != nil {
		return err
	}
	if err := addEqWitness(env, NatAddEq, NatAddEqMk, []kernel.Term{natTy, natTy}, natTy,
		func(a []kernel.Term) kernel.Term { return kApps(kConst(NatAdd), a[0], a[1]) }); err != nil {
		return err
	}
	if err := addEqWitness(env, NatMinEq, NatMinEqMk, []kernel.Term{natTy, natTy}, natTy,
		func(a []kernel.Term) kernel.Term { return kApps(kConst(NatMin), a[0], a[1]) }); err != nil {
		return err
	}
	// NatToBVEq is defined transparently rather than as an inductive so
	// kernel/inductive.go checkNoOccurrence does not expand BitWidthToNat w64 (64 Nat.succs).
	if err := env.AddDef(NatToBVEq, kArrows(kConst(BitWidthType), natTy, bvTy, tProp),
		kLam("w", kConst(BitWidthType), kLam("n", natTy, kLam("bv", bvTy,
			kEq(lOne, bvTy, kApps(kConst(NatToBV), kVar(2), kVar(1)), kVar(0))))), nil); err != nil {
		return err
	}
	if err := env.AddDef(NatToBVEqMk,
		kPi("w", kConst(BitWidthType), kPi("n", natTy, kPi("bv", bvTy,
			kernel.Arrow(
				kEq(lOne, bvTy, kApps(kConst(NatToBV), kVar(2), kVar(1)), kVar(0)),
				kApps(kConst(NatToBVEq), kVar(2), kVar(1), kVar(0)))))),
		kLam("w", kConst(BitWidthType), kLam("n", natTy, kLam("bv", bvTy,
			kLam("h", kEq(lOne, bvTy, kApps(kConst(NatToBV), kVar(2), kVar(1)), kVar(0)), kVar(0))))), nil); err != nil {
		return err
	}
	if err := addEqWitness(env, InitSliceHeapEq, InitSliceHeapEqMk, []kernel.Term{heapTy, natTy, natTy, valTy}, heapTy,
		func(a []kernel.Term) kernel.Term { return kApps(kConst(InitSliceHeap), a[0], a[1], a[2], a[3]) }); err != nil {
		return err
	}
	if err := addEqWitness(env, CopySliceHeapEq, CopySliceHeapEqMk, []kernel.Term{heapTy, natTy, natTy, natTy}, heapTy,
		func(a []kernel.Term) kernel.Term { return kApps(kConst(CopySliceHeap), a[0], a[1], a[2], a[3]) }); err != nil {
		return err
	}
	if err := addEqWitness(env, BVToNatEq, BVToNatEqMk, []kernel.Term{bvTy}, natTy,
		func(a []kernel.Term) kernel.Term { return kernel.App(kConst(BVToNat), a[0]) }); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: ZeroValEq,
		Type: kArrows(tyTy, valTy, tProp),
		Ctors: []kernel.CtorDecl{{
			Name: ZeroValEqMk,
			Type: kPi("t", tyTy, kPi("v", valTy,
				kernel.Arrow(kEq(lOne, valTy, kernel.App(kConst(ZeroVal), kVar(1)), kVar(0)),
					kApps(kConst(ZeroValEq), kVar(1), kVar(0))))),
		}},
	}); err != nil {
		return err
	}
	if err := addEqWitness(env, MutexLookupEq, MutexLookupEqMk, []kernel.Term{muMapTy, natTy}, kOpt(muTy),
		func(a []kernel.Term) kernel.Term { return kApps(kConst(MutexLookup), a[0], a[1]) }); err != nil {
		return err
	}
	if err := addEqWitness(env, MutexWriteEq, MutexWriteEqMk, []kernel.Term{muMapTy, natTy, muTy}, muMapTy,
		func(a []kernel.Term) kernel.Term { return kApps(kConst(MutexWrite), a[0], a[1], a[2]) }); err != nil {
		return err
	}
	if err := addEqWitness(env, ChanLookupEq, ChanLookupEqMk, []kernel.Term{chMapTy, natTy}, kOpt(chTy),
		func(a []kernel.Term) kernel.Term { return kApps(kConst(ChanLookup), a[0], a[1]) }); err != nil {
		return err
	}
	if err := addEqWitness(env, ChanWriteEq, ChanWriteEqMk, []kernel.Term{chMapTy, natTy, chTy}, chMapTy,
		func(a []kernel.Term) kernel.Term { return kApps(kConst(ChanWrite), a[0], a[1], a[2]) }); err != nil {
		return err
	}
	if err := addEqWitness(env, VCJoinEq, VCJoinEqMk, []kernel.Term{vcTy, vcTy}, vcTy,
		func(a []kernel.Term) kernel.Term { return kApps(kConst(VCJoin), a[0], a[1]) }); err != nil {
		return err
	}
	if err := addEqWitness(env, VCTickEq, VCTickEqMk, []kernel.Term{vcTy, natTy}, vcTy,
		func(a []kernel.Term) kernel.Term { return kApps(kConst(VCTick), a[0], a[1]) }); err != nil {
		return err
	}
	if err := addEqWitness(env, VCGetEq, VCGetEqMk, []kernel.Term{vcTy, natTy}, natTy,
		func(a []kernel.Term) kernel.Term { return kApps(kConst(VCGet), a[0], a[1]) }); err != nil {
		return err
	}
	if err := addEqWitness(env, VCMapGetEq, VCMapGetEqMk, []kernel.Term{vcMapTy, natTy}, vcTy,
		func(a []kernel.Term) kernel.Term { return kApps(kConst(VCMapGet), a[0], a[1]) }); err != nil {
		return err
	}
	if err := addEqWitness(env, VCMapSetEq, VCMapSetEqMk, []kernel.Term{vcMapTy, natTy, vcTy}, vcMapTy,
		func(a []kernel.Term) kernel.Term { return kApps(kConst(VCMapSet), a[0], a[1], a[2]) }); err != nil {
		return err
	}
	// Shallow Nat comparison witnesses for ConflictEq.
	if err := addEqWitness(env, "CoreGo.NatBeqEq", "CoreGo.NatBeqEq.mk", []kernel.Term{natTy, natTy}, boolTy,
		func(a []kernel.Term) kernel.Term { return kApps(kConst(NatBeq), a[0], a[1]) }); err != nil {
		return err
	}
	if err := addEqWitness(env, "CoreGo.NatLtbEq", "CoreGo.NatLtbEq.mk", []kernel.Term{natTy, natTy}, boolTy,
		func(a []kernel.Term) kernel.Term { return kApps(kConst(NatLtb), a[0], a[1]) }); err != nil {
		return err
	}
	// CoreGo.ConflictEq : VClock -> Access -> Access -> Bool -> Prop
	akTy := kConst(AccessKindType)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: "CoreGo.ConflictEq",
		Type: kArrows(vcTy, accTy, accTy, boolTy, tProp),
		Ctors: []kernel.CtorDecl{{
			Name: "CoreGo.ConflictEq.mk",
			Type: kPi("vc", vcTy,
				kPi("t1", natTy, kPi("a1", natTy, kPi("k1", akTy, kPi("tm1", natTy,
					kPi("t2", natTy, kPi("a2", natTy, kPi("k2", akTy, kPi("tm2", natTy,
						kPi("sameA", boolTy, kPi("sameT", boolTy, kPi("seen", natTy, kPi("lt", boolTy,
							kernel.Arrow(kApps(kConst("CoreGo.NatBeqEq"), kVar(10), kVar(6), kVar(3)),
								kernel.Arrow(kApps(kConst("CoreGo.NatBeqEq"), kVar(11), kVar(7), kVar(2)),
									kernel.Arrow(kApps(kConst(VCGetEq), kVar(12), kVar(11), kVar(1)),
										kernel.Arrow(kApps(kConst("CoreGo.NatLtbEq"), kVar(1), kVar(8), kVar(0)),
											kApps(kConst("CoreGo.ConflictEq"), kVar(12),
												kApps(kConst(AccessMk), kVar(11), kVar(10), kVar(9), kVar(8)),
												kApps(kConst(AccessMk), kVar(7), kVar(6), kVar(5), kVar(4)),
												kApps(kConst(BoolAnd), kVar(3),
													kApps(kConst(BoolAnd), kernel.App(kConst(BoolNot), kVar(2)),
														kApps(kConst(BoolAnd),
															kernel.App(kConst(BoolNot), kApps(kConst(BoolAnd), kernel.App(kConst(AccIsAtomic), kVar(9)), kernel.App(kConst(AccIsAtomic), kVar(5)))),
															kApps(kConst(BoolAnd),
																kApps(kConst(BoolOr), kernel.App(kConst(AccIsWrite), kVar(9)), kernel.App(kConst(AccIsWrite), kVar(5))),
																kVar(0))))))),
									)))))))))),
					)))))),
		}},
	}); err != nil {
		return err
	}
	// CoreGo.HasRaceEq : List Access -> VClock -> Access -> Bool -> Prop
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: HasRaceEq,
		Type: kArrows(kList(accTy), vcTy, accTy, boolTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: "CoreGo.HasRaceEq.nil", Type: kPi("vc", vcTy, kPi("acc", accTy,
				kApps(kConst(HasRaceEq), kNil(accTy), kVar(1), kVar(0), kConst(BoolFalse))))},
			{Name: "CoreGo.HasRaceEq.cons", Type: kPi("p", accTy, kPi("rest", kList(accTy), kPi("vc", vcTy, kPi("acc", accTy, kPi("c1", boolTy, kPi("c2", boolTy,
				kernel.Arrow(kApps(kConst("CoreGo.ConflictEq"), kVar(3), kVar(5), kVar(2), kVar(1)),
					kernel.Arrow(kApps(kConst(HasRaceEq), kVar(4), kVar(3), kVar(2), kVar(0)),
						kApps(kConst(HasRaceEq), kCons(accTy, kVar(5), kVar(4)), kVar(3), kVar(2), kApps(kConst(BoolOr), kVar(1), kVar(0)))))))))))},
		},
	}); err != nil {
		return err
	}
	if err := addEqWitness(env, FuncLookupEq, FuncLookupEqMk, []kernel.Term{kConst(ProgramType), natTy}, kOpt(kConst(FuncType)),
		func(a []kernel.Term) kernel.Term { return kApps(kConst(LookupFunc), a[0], a[1]) }); err != nil {
		return err
	}
	// CoreGo.BindParamsEq : Heap -> List Nat -> List Val -> Heap -> Prop
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: BindParamsEq,
		Type: kArrows(heapTy, kList(natTy), kList(valTy), heapTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: "CoreGo.BindParamsEq.nilL", Type: kPi("base", heapTy, kPi("vs", kList(valTy),
				kApps(kConst(BindParamsEq), kVar(1), kNil(natTy), kVar(0), kVar(1))))},
			{Name: "CoreGo.BindParamsEq.nilR", Type: kPi("base", heapTy, kPi("p", natTy, kPi("ps", kList(natTy),
				kApps(kConst(BindParamsEq), kVar(2), kCons(natTy, kVar(1), kVar(0)), kNil(valTy), kVar(2)))))},
			{Name: "CoreGo.BindParamsEq.cons", Type: kPi("base", heapTy, kPi("h", heapTy, kPi("h'", heapTy, kPi("p", natTy, kPi("ps", kList(natTy), kPi("v", valTy, kPi("vs", kList(valTy),
				kernel.Arrow(kApps(kConst(BindParamsEq), kVar(6), kVar(2), kVar(0), kVar(5)),
					kernel.Arrow(kApps(kConst(HeapWriteEq), kVar(5), kVar(3), kVar(1), kVar(4)),
						kApps(kConst(BindParamsEq), kVar(6), kCons(natTy, kVar(3), kVar(2)), kCons(valTy, kVar(1), kVar(0)), kVar(4)))))))))))},
		},
	}); err != nil {
		return err
	}
	if err := addEqWitness(env, TidInEq, TidInEqMk, []kernel.Term{natTy, kList(kConst(ThreadStateType))}, boolTy,
		func(a []kernel.Term) kernel.Term { return kApps(kConst(TidInThreads), a[0], a[1]) }); err != nil {
		return err
	}
	if err := addEqWitness(env, LenLtbEq, LenLtbEqMk, []kernel.Term{kList(chEntryTy), natTy}, boolTy,
		func(a []kernel.Term) kernel.Term {
			return kApps(kConst(NatLtb), kApps(kConst(ListLength), chEntryTy, a[0]), a[1])
		}); err != nil {
		return err
	}
	// CoreGo.CommReadyEq : LocalState -> GlobalState -> CommOp -> Bool -> Prop
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: CommReadyEq,
		Type: kArrows(locTy, gTy, commTy, boolTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: "CoreGo.CommReadyEq.default", Type: kPi("l", locTy, kPi("g", gTy,
				kApps(kConst(CommReadyEq), kVar(1), kVar(0), kConst(CommDefault), kConst(BoolFalse))))},
			{Name: "CoreGo.CommReadyEq.send", Type: kPi("l", locTy, kPi("g", gTy, kPi("ch", exprTy, kPi("v", exprTy, kPi("addr", natTy,
				kPi("cap", natTy, kPi("cl", boolTy, kPi("buf", kList(chEntryTy), kPi("cv", vcTy, kPi("lt", boolTy,
					kernel.Arrow(kApps(kConst(EvalEq), kernel.App(kConst(LocalLocals), kVar(9)), kernel.App(kConst(GlobalHeap), kVar(8)), kVar(7), kSome(valTy, kernel.App(kConst(ValChan), kVar(5)))),
						kernel.Arrow(kApps(kConst(ChanLookupEq), kernel.App(kConst(GlobalChans), kVar(8)), kVar(5), kSome(chTy, kApps(kConst(ChanStateMk), kVar(4), kVar(3), kVar(2), kVar(1)))),
							kernel.Arrow(kApps(kConst(LenLtbEq), kVar(2), kVar(4), kVar(0)),
								kApps(kConst(CommReadyEq), kVar(9), kVar(8), kApps(kConst(CommSend), kVar(7), kVar(6)), kApps(kConst(BoolAnd), kernel.App(kConst(BoolNot), kVar(3)), kVar(0))))))))))))))))},
			{Name: "CoreGo.CommReadyEq.recv", Type: kPi("l", locTy, kPi("g", gTy, kPi("ch", exprTy, kPi("dst", natTy, kPi("addr", natTy,
				kPi("cap", natTy, kPi("cl", boolTy, kPi("buf", kList(chEntryTy), kPi("cv", vcTy, kPi("nonEmpty", boolTy,
					kernel.Arrow(kApps(kConst(EvalEq), kernel.App(kConst(LocalLocals), kVar(9)), kernel.App(kConst(GlobalHeap), kVar(8)), kVar(7), kSome(valTy, kernel.App(kConst(ValChan), kVar(5)))),
						kernel.Arrow(kApps(kConst(ChanLookupEq), kernel.App(kConst(GlobalChans), kVar(8)), kVar(5), kSome(chTy, kApps(kConst(ChanStateMk), kVar(4), kVar(3), kVar(2), kVar(1)))),
							kernel.Arrow(kApps(kConst("CoreGo.NatLtbEq"), kConst(NatZero), kApps(kConst(ListLength), chEntryTy, kVar(2)), kVar(0)),
								kApps(kConst(CommReadyEq), kVar(9), kVar(8), kApps(kConst(CommRecv), kVar(7), kVar(6)), kApps(kConst(BoolOr), kVar(3), kVar(0))))))))))))))))},
		},
	}); err != nil {
		return err
	}
	// CoreGo.NoCommReadyEq : LocalState -> GlobalState -> List (Prod CommOp Stmt) -> Bool -> Prop
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: NoCommReadyEq,
		Type: kArrows(locTy, gTy, kList(armTy), boolTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: "CoreGo.NoCommReadyEq.nil", Type: kPi("l", locTy, kPi("g", gTy,
				kApps(kConst(NoCommReadyEq), kVar(1), kVar(0), kNil(armTy), kConst(BoolTrue))))},
			{Name: "CoreGo.NoCommReadyEq.cons", Type: kPi("l", locTy, kPi("g", gTy, kPi("op", commTy, kPi("b", kConst(StmtType), kPi("rest", kList(armTy), kPi("r1", boolTy, kPi("r2", boolTy,
				kernel.Arrow(kApps(kConst(CommReadyEq), kVar(6), kVar(5), kVar(4), kVar(1)),
					kernel.Arrow(kApps(kConst(NoCommReadyEq), kVar(6), kVar(5), kVar(2), kVar(0)),
						kApps(kConst(NoCommReadyEq), kVar(6), kVar(5), kCons(armTy, kPair(commTy, kConst(StmtType), kVar(4), kVar(3)), kVar(2)), kApps(kConst(BoolAnd), kernel.App(kConst(BoolNot), kVar(1)), kVar(0))))))))))))},
		},
	}); err != nil {
		return err
	}
	// CoreGo.canSeqLeft : Stmt -> Bool — returns false for unwinding markers
	// StmtReturnRun and StmtPanicRun so StepSeqLeft can never step past unwinding.
	stmtTy := kConst(StmtType)
	if err := env.AddDef(CanSeqLeft, kArrows(stmtTy, boolTy),
		kLam("s", stmtTy, kApps(kConst(StmtRec, lOne), kLam("_", stmtTy, boolTy),
			kConst(BoolTrue), // skip
			kLam("v", natTy, kLam("ty", tyTy, kLam("i", kOpt(exprTy), kConst(BoolTrue)))),                                       // decl
			kLam("l", exprTy, kLam("r", exprTy, kConst(BoolTrue))),                                                              // assign
			kLam("e", exprTy, kConst(BoolTrue)),                                                                                 // expr
			kLam("a", stmtTy, kLam("b", stmtTy, kLam("iha", boolTy, kLam("ihb", boolTy, kConst(BoolTrue))))),                    // seq
			kLam("c", exprTy, kLam("a", stmtTy, kLam("b", stmtTy, kLam("iha", boolTy, kLam("ihb", boolTy, kConst(BoolTrue)))))), // if
			kLam("c", kOpt(exprTy), kLam("b", stmtTy, kLam("ihb", boolTy, kConst(BoolTrue)))),                                   // for
			kLam("arms", kList(armTy), kConst(BoolTrue)),                                                                        // select
			kLam("r", kList(exprTy), kConst(BoolTrue)),                                                                           // return
			kLam("r", kList(exprTy), kConst(BoolFalse)),                                                                         // returnRun
			kLam("ch", exprTy, kLam("v", exprTy, kConst(BoolTrue))),                                                             // send
			kLam("ch", exprTy, kConst(BoolTrue)),                                                                                // close
			kLam("f", natTy, kLam("a", kList(exprTy), kConst(BoolTrue))),                                                        // go
			kLam("f", natTy, kLam("a", kList(exprTy), kConst(BoolTrue))),                                                        // defer
			kLam("v", exprTy, kConst(BoolTrue)),                                                                                 // panic
			kLam("v", exprTy, kConst(BoolFalse)),                                                                                // panicRun
			kLam("m", exprTy, kConst(BoolTrue)),                                                                                 // lock
			kLam("m", exprTy, kConst(BoolTrue)),                                                                                 // unlock
			kLam("a", natTy, kLam("v", exprTy, kConst(BoolTrue))),                                                               // atomicStore
			kLam("t", natTy, kLam("a", natTy, kConst(BoolTrue))),                                                                // atomicLoad
			kLam("t", natTy, kLam("a", natTy, kLam("d", exprTy, kConst(BoolTrue)))),                                             // atomicAdd
			kLam("t", natTy, kLam("a", natTy, kLam("o", exprTy, kLam("nw", exprTy, kConst(BoolTrue))))),                         // atomicCAS
			kLam("id", natTy, kLam("b", stmtTy, kLam("ihb", boolTy, kConst(BoolTrue)))),                                         // label
			kLam("id", natTy, kConst(BoolFalse)),                                                                                // branch
			kLam("c", exprTy, kConst(BoolTrue)),                                                                                 // assert
			kLam("vs", kList(exprTy), kConst(BoolTrue)),                                                                         // observe
			kLam("dsts", kList(natTy), kLam("fid", natTy, kLam("args", kList(exprTy), kConst(BoolTrue)))),                       // call
			kLam("dsts", kList(natTy), kLam("b", stmtTy, kLam("ihb", boolTy, kConst(BoolTrue)))),                                // callRun
			kLam("c", kOpt(exprTy), kLam("b", stmtTy, kLam("cur", stmtTy, kLam("ihb", boolTy, kLam("ihc", boolTy, kConst(BoolTrue)))))), // forRun
			kLam("vd", natTy, kLam("od", natTy, kLam("ch", exprTy, kConst(BoolTrue)))),                                          // recvOk
			kLam("d", natTy, kLam("s", natTy, kConst(BoolTrue))),                                                                // allocStruct
			kLam("b", exprTy, kLam("f", natTy, kConst(BoolTrue))),                                                               // initMutex
			kLam("d", natTy, kLam("l", exprTy, kLam("t", tyTy, kConst(BoolTrue)))),                                              // makeSlice
			kLam("d", natTy, kLam("s", exprTy, kConst(BoolTrue))),                                                               // len
			kLam("d", exprTy, kLam("s", exprTy, kConst(BoolTrue))),                                                              // copy
			kLam("d", natTy, kLam("b", exprTy, kLam("f", natTy, kConst(BoolTrue)))),                                             // atomicLoadPtr
			kLam("d", natTy, kLam("b", exprTy, kLam("f", natTy, kLam("de", exprTy, kConst(BoolTrue))))),                         // atomicAddPtr
			kVar(0))), nil); err != nil {
		return err
	}
	// CanSeqLeftEq is defined transparently rather than as an inductive so
	// kernel/inductive.go checkNoOccurrence does not walk the 37-arg Stmt.rec spine.
	if err := env.AddDef(CanSeqLeftEq, kArrows(stmtTy, boolTy, tProp),
		kLam("s", stmtTy, kLam("b", boolTy,
			kEq(lOne, boolTy, kernel.App(kConst(CanSeqLeft), kVar(1)), kVar(0)))), nil); err != nil {
		return err
	}
	if err := env.AddDef(CanSeqLeftEqMk,
		kPi("s", stmtTy, kPi("b", boolTy,
			kernel.Arrow(
				kEq(lOne, boolTy, kernel.App(kConst(CanSeqLeft), kVar(1)), kVar(0)),
				kApps(kConst(CanSeqLeftEq), kVar(1), kVar(0))))),
		kLam("s", stmtTy, kLam("b", boolTy,
			kLam("h", kEq(lOne, boolTy, kernel.App(kConst(CanSeqLeft), kVar(1)), kVar(0)), kVar(0)))), nil); err != nil {
		return err
	}

	// CoreGo.NoExprGlobalRace / HasExprGlobalRace: check & record plain AccRead for
	// every ExprGlobal evaluated inside a pure expression (compound expressions included).
	accListTy := kList(accTy)
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: NoExprGlobalRace,
		Type: kArrows(accListTy, vcTy, natTy, exprTy, accListTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: NoExprGlobalRaceIdent, Type: kPi("ps", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("id", natTy, kPi("ty", tyTy,
				kApps(kConst(NoExprGlobalRace), kVar(4), kVar(3), kVar(2), kApps(kConst(ExprIdent), kVar(1), kVar(0)), kVar(4)))))))},
			{Name: NoExprGlobalRaceGlobal, Type: kPi("ps", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("addr", natTy, kPi("ty", tyTy, kPi("tm", natTy,
				kernel.Arrow(kApps(kConst(VCGetEq), kVar(4), kVar(3), kVar(0)),
					kernel.Arrow(kApps(kConst(HasRaceEq), kVar(5), kVar(4), kApps(kConst(AccessMk), kVar(3), kVar(2), kConst(AccRead), kVar(0)), kConst(BoolFalse)),
						kApps(kConst(NoExprGlobalRace), kVar(5), kVar(4), kVar(3), kApps(kConst(ExprGlobal), kVar(2), kVar(1)),
							kCons(accTy, kApps(kConst(AccessMk), kVar(3), kVar(2), kConst(AccRead), kVar(0)), kVar(5)))))))))))},
			{Name: NoExprGlobalRaceLit, Type: kPi("ps", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("lit", kConst(LitType),
				kApps(kConst(NoExprGlobalRace), kVar(3), kVar(2), kVar(1), kernel.App(kConst(ExprLit), kVar(0)), kVar(3))))))},
			{Name: NoExprGlobalRaceNil, Type: kPi("ps", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("ty", tyTy,
				kApps(kConst(NoExprGlobalRace), kVar(3), kVar(2), kVar(1), kernel.App(kConst(ExprNil), kVar(0)), kVar(3))))))},
			{Name: NoExprGlobalRaceClos, Type: kPi("ps", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("fid", natTy,
				kApps(kConst(NoExprGlobalRace), kVar(3), kVar(2), kVar(1), kernel.App(kConst(ExprClosure), kVar(0)), kVar(3))))))},
			{Name: NoExprGlobalRaceConv, Type: kPi("ps", accListTy, kPi("ps'", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("ty", tyTy, kPi("x", exprTy,
				kernel.Arrow(kApps(kConst(NoExprGlobalRace), kVar(5), kVar(3), kVar(2), kVar(0), kVar(4)),
					kApps(kConst(NoExprGlobalRace), kVar(5), kVar(3), kVar(2), kApps(kConst(ExprConv), kVar(1), kVar(0)), kVar(4)))))))))},
			{Name: NoExprGlobalRaceBin, Type: kPi("ps", accListTy, kPi("ps1", accListTy, kPi("ps2", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("op", binOpTy, kPi("l", exprTy, kPi("r", exprTy,
				kernel.Arrow(kApps(kConst(NoExprGlobalRace), kVar(7), kVar(4), kVar(3), kVar(1), kVar(6)),
					kernel.Arrow(kApps(kConst(NoExprGlobalRace), kVar(6), kVar(4), kVar(3), kVar(0), kVar(5)),
						kApps(kConst(NoExprGlobalRace), kVar(7), kVar(4), kVar(3), kApps(kConst(ExprBinary), kVar(2), kVar(1), kVar(0)), kVar(5))))))))))))},
			{Name: NoExprGlobalRaceUn, Type: kPi("ps", accListTy, kPi("ps'", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("op", kConst(UnOpType), kPi("x", exprTy,
				kernel.Arrow(kApps(kConst(NoExprGlobalRace), kVar(5), kVar(3), kVar(2), kVar(0), kVar(4)),
					kApps(kConst(NoExprGlobalRace), kVar(5), kVar(3), kVar(2), kApps(kConst(ExprUnary), kVar(1), kVar(0)), kVar(4)))))))))},
		},
	}); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: NoExprListGlobalRace,
		Type: kArrows(accListTy, vcTy, natTy, kList(exprTy), accListTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: NoExprListGlobalRaceNil, Type: kPi("ps", accListTy, kPi("vc", vcTy, kPi("tid", natTy,
				kApps(kConst(NoExprListGlobalRace), kVar(2), kVar(1), kVar(0), kNil(exprTy), kVar(2)))))},
			{Name: NoExprListGlobalRaceCons, Type: kPi("ps", accListTy, kPi("ps1", accListTy, kPi("ps2", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("e", exprTy, kPi("es", kList(exprTy),
				kernel.Arrow(kApps(kConst(NoExprGlobalRace), kVar(6), kVar(3), kVar(2), kVar(1), kVar(5)),
					kernel.Arrow(kApps(kConst(NoExprListGlobalRace), kVar(5), kVar(3), kVar(2), kVar(0), kVar(4)),
						kApps(kConst(NoExprListGlobalRace), kVar(6), kVar(3), kVar(2), kCons(exprTy, kVar(1), kVar(0)), kVar(4)))))))))))},
		},
	}); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: HasExprGlobalRace,
		Type: kArrows(accListTy, vcTy, natTy, exprTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: HasExprGlobalRaceGlob, Type: kPi("ps", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("addr", natTy, kPi("ty", tyTy, kPi("tm", natTy,
				kernel.Arrow(kApps(kConst(VCGetEq), kVar(4), kVar(3), kVar(0)),
					kernel.Arrow(kApps(kConst(HasRaceEq), kVar(5), kVar(4), kApps(kConst(AccessMk), kVar(3), kVar(2), kConst(AccRead), kVar(0)), kConst(BoolTrue)),
						kApps(kConst(HasExprGlobalRace), kVar(5), kVar(4), kVar(3), kApps(kConst(ExprGlobal), kVar(2), kVar(1)))))))))))},
			{Name: HasExprGlobalRaceConv, Type: kPi("ps", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("ty", tyTy, kPi("x", exprTy,
				kernel.Arrow(kApps(kConst(HasExprGlobalRace), kVar(4), kVar(3), kVar(2), kVar(0)),
					kApps(kConst(HasExprGlobalRace), kVar(4), kVar(3), kVar(2), kApps(kConst(ExprConv), kVar(1), kVar(0)))))))))},
			{Name: HasExprGlobalRaceBinL, Type: kPi("ps", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("op", binOpTy, kPi("l", exprTy, kPi("r", exprTy,
				kernel.Arrow(kApps(kConst(HasExprGlobalRace), kVar(5), kVar(4), kVar(3), kVar(1)),
					kApps(kConst(HasExprGlobalRace), kVar(5), kVar(4), kVar(3), kApps(kConst(ExprBinary), kVar(2), kVar(1), kVar(0))))))))))},
			{Name: HasExprGlobalRaceBinR, Type: kPi("ps", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("op", binOpTy, kPi("l", exprTy, kPi("r", exprTy,
				kernel.Arrow(kApps(kConst(HasExprGlobalRace), kVar(5), kVar(4), kVar(3), kVar(0)),
					kApps(kConst(HasExprGlobalRace), kVar(5), kVar(4), kVar(3), kApps(kConst(ExprBinary), kVar(2), kVar(1), kVar(0))))))))))},
			{Name: HasExprGlobalRaceUn, Type: kPi("ps", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("op", kConst(UnOpType), kPi("x", exprTy,
				kernel.Arrow(kApps(kConst(HasExprGlobalRace), kVar(4), kVar(3), kVar(2), kVar(0)),
					kApps(kConst(HasExprGlobalRace), kVar(4), kVar(3), kVar(2), kApps(kConst(ExprUnary), kVar(1), kVar(0)))))))))},
		},
	}); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: HasExprListGlobalRace,
		Type: kArrows(accListTy, vcTy, natTy, kList(exprTy), tProp),
		Ctors: []kernel.CtorDecl{
			{Name: HasExprListGlobalRaceHead, Type: kPi("ps", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("e", exprTy, kPi("es", kList(exprTy),
				kernel.Arrow(kApps(kConst(HasExprGlobalRace), kVar(4), kVar(3), kVar(2), kVar(1)),
					kApps(kConst(HasExprListGlobalRace), kVar(4), kVar(3), kVar(2), kCons(exprTy, kVar(1), kVar(0)))))))))},
			{Name: HasExprListGlobalRaceTail, Type: kPi("ps", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("e", exprTy, kPi("es", kList(exprTy),
				kernel.Arrow(kApps(kConst(HasExprListGlobalRace), kVar(4), kVar(3), kVar(2), kVar(0)),
					kApps(kConst(HasExprListGlobalRace), kVar(4), kVar(3), kVar(2), kCons(exprTy, kVar(1), kVar(0)))))))))},
		},
	}); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: NoCopySliceRace,
		Type: kArrows(accListTy, vcTy, natTy, natTy, natTy, natTy, natTy, natTy, accListTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: NoCopySliceRaceNil, Type: kPi("ps", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("tm", natTy, kPi("dstBase", natTy, kPi("srcBase", natTy, kPi("i", natTy,
				kApps(kConst(NoCopySliceRace), kVar(6), kVar(5), kVar(4), kVar(3), kVar(2), kVar(1), kVar(0), kConst(NatZero), kVar(6)))))))))},
			{Name: NoCopySliceRaceCons, Type: kPi("ps", accListTy, kPi("ps'", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("tm", natTy, kPi("dstBase", natTy, kPi("srcBase", natTy, kPi("i", natTy, kPi("rem", natTy, kPi("dstAddr", natTy, kPi("srcAddr", natTy, func() kernel.Term {
				rAcc := kApps(kConst(AccessMk), kVar(7), kVar(0), kConst(AccRead), kVar(6))
				wAcc := kApps(kConst(AccessMk), kVar(7), kVar(1), kConst(AccWrite), kVar(6))
				ps1 := kCons(accTy, rAcc, kVar(10))
				ps2 := kCons(accTy, wAcc, ps1)
				return kernel.Arrow(kApps(kConst(NatAddEq), kVar(5), kVar(3), kVar(1)),
					kernel.Arrow(kApps(kConst(NatAddEq), kVar(4), kVar(3), kVar(0)),
						kernel.Arrow(kApps(kConst(HasRaceEq), kVar(10), kVar(8), rAcc, kConst(BoolFalse)),
							kernel.Arrow(kApps(kConst(HasRaceEq), ps1, kVar(8), wAcc, kConst(BoolFalse)),
								kernel.Arrow(kApps(kConst(NoCopySliceRace), ps2, kVar(8), kVar(7), kVar(6), kVar(5), kVar(4), kernel.App(kConst(NatSucc), kVar(3)), kVar(2), kVar(9)),
									kApps(kConst(NoCopySliceRace), kVar(10), kVar(8), kVar(7), kVar(6), kVar(5), kVar(4), kVar(3), kernel.App(kConst(NatSucc), kVar(2)), kVar(9)))))))
			}())))))))))))},
		},
	}); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: HasCopySliceRace,
		Type: kArrows(accListTy, vcTy, natTy, natTy, natTy, natTy, natTy, natTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: HasCopySliceRaceHeadRead, Type: kPi("ps", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("tm", natTy, kPi("dstBase", natTy, kPi("srcBase", natTy, kPi("i", natTy, kPi("rem", natTy, kPi("srcAddr", natTy, func() kernel.Term {
				rAcc := kApps(kConst(AccessMk), kVar(6), kVar(0), kConst(AccRead), kVar(5))
				return kernel.Arrow(kApps(kConst(NatAddEq), kVar(3), kVar(2), kVar(0)),
					kernel.Arrow(kApps(kConst(HasRaceEq), kVar(8), kVar(7), rAcc, kConst(BoolTrue)),
						kApps(kConst(HasCopySliceRace), kVar(8), kVar(7), kVar(6), kVar(5), kVar(4), kVar(3), kVar(2), kernel.App(kConst(NatSucc), kVar(1)))))
			}())))))))))},
			{Name: HasCopySliceRaceHeadWrite, Type: kPi("ps", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("tm", natTy, kPi("dstBase", natTy, kPi("srcBase", natTy, kPi("i", natTy, kPi("rem", natTy, kPi("dstAddr", natTy, kPi("srcAddr", natTy, func() kernel.Term {
				rAcc := kApps(kConst(AccessMk), kVar(7), kVar(0), kConst(AccRead), kVar(6))
				wAcc := kApps(kConst(AccessMk), kVar(7), kVar(1), kConst(AccWrite), kVar(6))
				ps1 := kCons(accTy, rAcc, kVar(9))
				return kernel.Arrow(kApps(kConst(NatAddEq), kVar(5), kVar(3), kVar(1)),
					kernel.Arrow(kApps(kConst(NatAddEq), kVar(4), kVar(3), kVar(0)),
						kernel.Arrow(kApps(kConst(HasRaceEq), kVar(9), kVar(8), rAcc, kConst(BoolFalse)),
							kernel.Arrow(kApps(kConst(HasRaceEq), ps1, kVar(8), wAcc, kConst(BoolTrue)),
								kApps(kConst(HasCopySliceRace), kVar(9), kVar(8), kVar(7), kVar(6), kVar(5), kVar(4), kVar(3), kernel.App(kConst(NatSucc), kVar(2)))))))
			}()))))))))))},
			{Name: HasCopySliceRaceTail, Type: kPi("ps", accListTy, kPi("vc", vcTy, kPi("tid", natTy, kPi("tm", natTy, kPi("dstBase", natTy, kPi("srcBase", natTy, kPi("i", natTy, kPi("rem", natTy, kPi("dstAddr", natTy, kPi("srcAddr", natTy, func() kernel.Term {
				rAcc := kApps(kConst(AccessMk), kVar(7), kVar(0), kConst(AccRead), kVar(6))
				wAcc := kApps(kConst(AccessMk), kVar(7), kVar(1), kConst(AccWrite), kVar(6))
				ps1 := kCons(accTy, rAcc, kVar(9))
				ps2 := kCons(accTy, wAcc, ps1)
				return kernel.Arrow(kApps(kConst(NatAddEq), kVar(5), kVar(3), kVar(1)),
					kernel.Arrow(kApps(kConst(NatAddEq), kVar(4), kVar(3), kVar(0)),
						kernel.Arrow(kApps(kConst(HasRaceEq), kVar(9), kVar(8), rAcc, kConst(BoolFalse)),
							kernel.Arrow(kApps(kConst(HasRaceEq), ps1, kVar(8), wAcc, kConst(BoolFalse)),
								kernel.Arrow(kApps(kConst(HasCopySliceRace), ps2, kVar(8), kVar(7), kVar(6), kVar(5), kVar(4), kernel.App(kConst(NatSucc), kVar(3)), kVar(2)),
									kApps(kConst(HasCopySliceRace), kVar(9), kVar(8), kVar(7), kVar(6), kVar(5), kVar(4), kVar(3), kernel.App(kConst(NatSucc), kVar(2))))))))
			}()))))))))))},
		},
	}); err != nil {
		return err
	}
	return addEqWitness(env, NotTidEq, NotTidEqMk, []kernel.Term{natTy, natTy}, boolTy,
		func(a []kernel.Term) kernel.Term {
			return kernel.App(kConst(BoolNot), kApps(kConst(NatBeq), a[0], a[1]))
		})
}

func registerStepRelations(env *kernel.Env) error {
	natTy := kConst(NatType)
	boolTy := kConst(BoolType)
	tyTy := kConst(TypeType)
	exprTy := kConst(ExprType)
	stmtTy := kConst(StmtType)
	valTy := kConst(ValType)
	optExprTy := kOpt(exprTy)
	heapTy := kConst(HeapType)
	muTy := kConst(MutexStateType)
	muMapTy := kList(kProd(natTy, muTy))
	chTy := kConst(ChanStateType)
	chMapTy := kList(kProd(natTy, chTy))
	vcTy := kConst(VClockType)
	vcMapTy := kConst(VCMapType)
	accTy := kConst(AccessType)
	accListTy := kList(accTy)
	chEntryTy := kProd(valTy, vcTy)
	deferTy := kConst(DeferFrameType)
	deferListTy := kList(deferTy)
	panicTy := kConst(PanicStateType)
	valListTy := kList(valTy)
	frameTy := kConst(CallFrameType)
	frameListTy := kList(frameTy)
	locTy := kConst(LocalStateType)
	gTy := kConst(GlobalStateType)
	cfgTy := kConst(ConfigType)
	funcTy := kConst(FuncType)
	progTy := kConst(ProgramType)
	commTy := kConst(CommOpType)
	armTy := kProd(commTy, stmtTy)
	thTy := kConst(ThreadStateType)
	sysCfgTy := kConst(SysConfigType)

	step := func(p, tid, c1, c2 kernel.Term) kernel.Term {
		return kApps(kConst(Step), p, tid, c1, c2)
	}
	runCfg := func(s, l, g kernel.Term) kernel.Term {
		return kApps(kConst(ConfigRunning), s, l, g)
	}
	mkLoc := func(h, ds, p, vc, fs kernel.Term) kernel.Term {
		return kApps(kConst(LocalStateMk), h, ds, p, vc, fs)
	}
	mkG := func(h, ms, cs, av, ps, na, obs kernel.Term) kernel.Term {
		return kApps(kConst(GlobalStateMk), h, ms, cs, av, ps, na, obs)
	}
	mkAcc := func(tid, addr, kind, tm kernel.Term) kernel.Term {
		return kApps(kConst(AccessMk), tid, addr, kind, tm)
	}
	evalW := func(h, gh, e, res kernel.Term) kernel.Term {
		return kApps(kConst(EvalEq), h, gh, e, res)
	}
	evalLW := func(h, gh, es, res kernel.Term) kernel.Term {
		return kApps(kConst(EvalListEq), h, gh, es, res)
	}
	raceW := func(ps, vc, acc, res kernel.Term) kernel.Term {
		return kApps(kConst(HasRaceEq), ps, vc, acc, res)
	}
	// Helper: wraps binders from outermost (index 0) to innermost.
	type bnd struct {
		name string
		ty   kernel.Term
	}
	forall := func(bs []bnd, body func(v func(name string) kernel.Term) kernel.Term) kernel.Term {
		idx := make(map[string]int, len(bs))
		for i, b := range bs {
			idx[b.name] = len(bs) - 1 - i
		}
		cur := body(func(name string) kernel.Term {
			i, ok := idx[name]
			if !ok {
				panic("opsem: unknown binder " + name)
			}
			return kVar(i)
		})
		for i := len(bs) - 1; i >= 0; i-- {
			cur = kPi(bs[i].name, bs[i].ty, cur)
		}
		return cur
	}
	arrows := func(prems []kernel.Term, concl kernel.Term) kernel.Term {
		out := concl
		for i := len(prems) - 1; i >= 0; i-- {
			out = kernel.Arrow(prems[i], out)
		}
		return out
	}

	stepCtors := []kernel.CtorDecl{
		// stepSeqLeft (guarded against unwinding markers StmtPanicRun/StmtReturnRun)
		{Name: StepSeqLeft, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"s1", stmtTy}, {"s1'", stmtTy}, {"s2", stmtTy},
			{"l", locTy}, {"l'", locTy}, {"g", gTy}, {"g'", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(CanSeqLeftEq), v("s1"), kConst(BoolTrue)),
				step(v("p"), v("tid"), runCfg(v("s1"), v("l"), v("g")), runCfg(v("s1'"), v("l'"), v("g'"))),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtSeq), v("s1"), v("s2")), v("l"), v("g")),
				runCfg(kApps(kConst(StmtSeq), v("s1'"), v("s2")), v("l'"), v("g'"))))
		})},
		// stepSeqUB
		{Name: StepSeqUB, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"s1", stmtTy}, {"s2", stmtTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				step(v("p"), v("tid"), runCfg(v("s1"), v("l"), v("g")), kConst(ConfigUB)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtSeq), v("s1"), v("s2")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		// stepSeqSkip: executes s2 after StmtSkip (normal execution, including inside a defer frame).
		{Name: StepSeqSkip, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"s2", stmtTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtSeq), kConst(StmtSkip), v("s2")), v("l"), v("g")),
				runCfg(v("s2"), v("l"), v("g")))
		})},
		// Fix #3: stepSeqAbortPanic / stepSeqAbortReturn immediately discard s2 during unwinding!
		{Name: StepSeqAbortPanic, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"ve", exprTy}, {"s2", stmtTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtSeq), kernel.App(kConst(StmtPanicRun), v("ve")), v("s2")), v("l"), v("g")),
				runCfg(kernel.App(kConst(StmtPanicRun), v("ve")), v("l"), v("g")))
		})},
		{Name: StepSeqAbortReturn, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"res", kList(exprTy)}, {"s2", stmtTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtSeq), kernel.App(kConst(StmtReturnRun), v("res")), v("s2")), v("l"), v("g")),
				runCfg(kernel.App(kConst(StmtReturnRun), v("res")), v("l"), v("g")))
		})},
		// Fix #7a: stepAssignLocal matches ONLY ExprIdent (disjoint from ExprGlobal)
		// and checks/records global reads inside rhs via NoExprGlobalRace.
		{Name: StepAssignLocal, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"id", natTy}, {"ty", tyTy}, {"rhs", exprTy}, {"v", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("rhs"), v("ps'")),
				evalW(v("lh"), v("gh"), v("rhs"), kSome(valTy, v("v"))),
				kApps(kConst(HeapWriteEq), v("lh"), v("id"), v("v"), v("lh'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), v("id"), v("ty")), v("rhs")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))))
		})},
		{Name: StepAssignLocalRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"id", natTy}, {"ty", tyTy}, {"rhs", exprTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("rhs")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), v("id"), v("ty")), v("rhs")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		// Fix #2 & #7a: stepAssignGlobalRace matches ONLY ExprGlobal and uses vector-clock HB.
		{Name: StepAssignGlobalRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"addr", natTy}, {"ty", tyTy}, {"rhs", exprTy},
			{"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			vc := kernel.App(kConst(LocalVC), v("l"))
			return arrows([]kernel.Term{
				kApps(kConst(VCGetEq), vc, v("tid"), v("tm")),
				raceW(kernel.App(kConst(GlobalPending), v("g")), vc, mkAcc(v("tid"), v("addr"), kConst(AccWrite), v("tm")), kConst(BoolTrue)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprGlobal), v("addr"), v("ty")), v("rhs")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepAssignGlobalERace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"addr", natTy}, {"ty", tyTy}, {"rhs", exprTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("rhs")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprGlobal), v("addr"), v("ty")), v("rhs")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		// stepAssignGlobalOK (records global reads in rhs via NoExprGlobalRace + global write)
		{Name: StepAssignGlobalOK, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"addr", natTy}, {"ty", tyTy}, {"rhs", exprTy}, {"val", valTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psR", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccWrite), v("tm"))
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("rhs"), v("psR")),
				raceW(v("psR"), v("vc'"), acc, kConst(BoolFalse)),
				evalW(v("lh"), v("gh"), v("rhs"), kSome(valTy, v("val"))),
				kApps(kConst(HeapWriteEq), v("gh"), v("addr"), v("val"), v("gh'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprGlobal), v("addr"), v("ty")), v("rhs")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms"), v("cs"), v("av"), kCons(accTy, acc, v("psR")), v("na"), v("obs")))))
		})},
		// Fix #7b: stepReadGlobalRace & stepReadGlobalOK (read-before-write detection!).
		{Name: StepReadGlobalRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"addr", natTy}, {"srcTy", tyTy},
			{"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			vc := kernel.App(kConst(LocalVC), v("l"))
			return arrows([]kernel.Term{
				kApps(kConst(VCGetEq), vc, v("tid"), v("tm")),
				raceW(kernel.App(kConst(GlobalPending), v("g")), vc, mkAcc(v("tid"), v("addr"), kConst(AccRead), v("tm")), kConst(BoolTrue)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), v("dst"), v("dstTy")), kApps(kConst(ExprGlobal), v("addr"), v("srcTy"))), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepReadGlobalOK, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"addr", natTy}, {"srcTy", tyTy}, {"val", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccRead), v("tm"))
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(v("ps"), v("vc'"), acc, kConst(BoolFalse)),
				kApps(kConst(HeapLookupEq), v("gh"), v("addr"), kSome(valTy, v("val"))),
				kApps(kConst(HeapWriteEq), v("lh"), v("dst"), v("val"), v("lh'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), v("dst"), v("dstTy")), kApps(kConst(ExprGlobal), v("addr"), v("srcTy"))),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), kCons(accTy, acc, v("ps")), v("na"), v("obs")))))
		})},
		// stepIfTrue / stepIfFalse / stepIfExprRace
		{Name: StepIfTrue, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", exprTy}, {"s1", stmtTy}, {"s2", stmtTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("c"), v("ps'")),
				evalW(v("lh"), v("gh"), v("c"), kSome(valTy, kernel.App(kConst(ValBool), kConst(BoolTrue)))),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtIf), v("c"), v("s1"), v("s2")), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(v("s1"), mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")), mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))))
		})},
		{Name: StepIfFalse, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", exprTy}, {"s1", stmtTy}, {"s2", stmtTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("c"), v("ps'")),
				evalW(v("lh"), v("gh"), v("c"), kSome(valTy, kernel.App(kConst(ValBool), kConst(BoolFalse)))),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtIf), v("c"), v("s1"), v("s2")), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(v("s2"), mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")), mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))))
		})},
		{Name: StepIfExprRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", exprTy}, {"s1", stmtTy}, {"s2", stmtTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("c")),
			}, step(v("p"), v("tid"), runCfg(kApps(kConst(StmtIf), v("c"), v("s1"), v("s2")), v("l"), v("g")), kConst(ConfigUB)))
		})},
		// stepForTrue / stepForFalse / stepForUncond
		{Name: StepForTrue, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", exprTy}, {"b", stmtTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				evalW(kernel.App(kConst(LocalLocals), v("l")), kernel.App(kConst(GlobalHeap), v("g")), v("c"), kSome(valTy, kernel.App(kConst(ValBool), kConst(BoolTrue)))),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtFor), kSome(exprTy, v("c")), v("b")), v("l"), v("g")),
				runCfg(kApps(kConst(StmtForRun), kSome(exprTy, v("c")), v("b"), v("b")), v("l"), v("g"))))
		})},
		{Name: StepForFalse, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", exprTy}, {"b", stmtTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				evalW(kernel.App(kConst(LocalLocals), v("l")), kernel.App(kConst(GlobalHeap), v("g")), v("c"), kSome(valTy, kernel.App(kConst(ValBool), kConst(BoolFalse)))),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtFor), kSome(exprTy, v("c")), v("b")), v("l"), v("g")),
				runCfg(kConst(StmtSkip), v("l"), v("g"))))
		})},
		{Name: StepForUncond, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"b", stmtTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtFor), kNone(exprTy), v("b")), v("l"), v("g")),
				runCfg(kApps(kConst(StmtForRun), kNone(exprTy), v("b"), v("b")), v("l"), v("g")))
		})},
		// SC Atomics with vector-clock acquire/release sync AND plain-first/atomic-second race detection.
		{Name: StepAtomicLoad, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"addr", natTy}, {"val", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"avc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccAtomicRead), v("tm"))
			return arrows([]kernel.Term{
				kApps(kConst(HeapLookupEq), v("gh"), v("addr"), kSome(valTy, v("val"))),
				kApps(kConst(HeapWriteEq), v("lh"), v("dst"), v("val"), v("lh'")),
				kApps(kConst(VCMapGetEq), v("av"), v("addr"), v("avc")),
				kApps(kConst(VCJoinEq), v("vc"), v("avc"), v("vcJ")),
				kApps(kConst(VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(v("ps"), v("vc'"), acc, kConst(BoolFalse)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAtomicLoad), v("dst"), v("addr")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), kCons(accTy, acc, v("ps")), v("na"), v("obs")))))
		})},
		{Name: StepAtomicLoadRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"addr", natTy},
			{"avc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccAtomicRead), v("tm"))
			return arrows([]kernel.Term{
				kApps(kConst(VCMapGetEq), kernel.App(kConst(GlobalAtomicVC), v("g")), v("addr"), v("avc")),
				kApps(kConst(VCJoinEq), kernel.App(kConst(LocalVC), v("l")), v("avc"), v("vcJ")),
				kApps(kConst(VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(kernel.App(kConst(GlobalPending), v("g")), v("vc'"), acc, kConst(BoolTrue)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAtomicLoad), v("dst"), v("addr")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepAtomicStore, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"addr", natTy}, {"ve", exprTy}, {"val", valTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"oldAvc", vcTy}, {"newAvc", vcTy}, {"av'", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccAtomicWrite), v("tm"))
			return arrows([]kernel.Term{
				evalW(v("lh"), v("gh"), v("ve"), kSome(valTy, v("val"))),
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(v("ps"), v("vc'"), acc, kConst(BoolFalse)),
				kApps(kConst(HeapWriteEq), v("gh"), v("addr"), v("val"), v("gh'")),
				kApps(kConst(VCMapGetEq), v("av"), v("addr"), v("oldAvc")),
				kApps(kConst(VCJoinEq), v("oldAvc"), v("vc'"), v("newAvc")),
				kApps(kConst(VCMapSetEq), v("av"), v("addr"), v("newAvc"), v("av'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAtomicStore), v("addr"), v("ve")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms"), v("cs"), v("av'"), kCons(accTy, acc, v("ps")), v("na"), v("obs")))))
		})},
		{Name: StepAtomicStoreRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"addr", natTy}, {"ve", exprTy},
			{"vc'", vcTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccAtomicWrite), v("tm"))
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(kernel.App(kConst(GlobalPending), v("g")), v("vc'"), acc, kConst(BoolTrue)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAtomicStore), v("addr"), v("ve")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepAtomicAdd, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"addr", natTy}, {"de", exprTy},
			{"oldV", valTy}, {"dV", valTy}, {"newV", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"oldAvc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"av'", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccAtomicWrite), v("tm"))
			return arrows([]kernel.Term{
				kApps(kConst(HeapLookupEq), v("gh"), v("addr"), kSome(valTy, v("oldV"))),
				evalW(v("lh"), v("gh"), v("de"), kSome(valTy, v("dV"))),
				kApps(kConst(EvalBinOpEq), kConst(BinOpAdd), v("oldV"), v("dV"), kSome(valTy, v("newV"))),
				kApps(kConst(HeapWriteEq), v("lh"), v("dst"), v("newV"), v("lh'")),
				kApps(kConst(HeapWriteEq), v("gh"), v("addr"), v("newV"), v("gh'")),
				kApps(kConst(VCMapGetEq), v("av"), v("addr"), v("oldAvc")),
				kApps(kConst(VCJoinEq), v("vc"), v("oldAvc"), v("vcJ")),
				kApps(kConst(VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(v("ps"), v("vc'"), acc, kConst(BoolFalse)),
				kApps(kConst(VCMapSetEq), v("av"), v("addr"), v("vc'"), v("av'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAtomicAdd), v("dst"), v("addr"), v("de")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms"), v("cs"), v("av'"), kCons(accTy, acc, v("ps")), v("na"), v("obs")))))
		})},
		{Name: StepAtomicAddRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"addr", natTy}, {"de", exprTy},
			{"oldAvc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccAtomicWrite), v("tm"))
			return arrows([]kernel.Term{
				kApps(kConst(VCMapGetEq), kernel.App(kConst(GlobalAtomicVC), v("g")), v("addr"), v("oldAvc")),
				kApps(kConst(VCJoinEq), kernel.App(kConst(LocalVC), v("l")), v("oldAvc"), v("vcJ")),
				kApps(kConst(VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(kernel.App(kConst(GlobalPending), v("g")), v("vc'"), acc, kConst(BoolTrue)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAtomicAdd), v("dst"), v("addr"), v("de")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepAtomicCASOk, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"addr", natTy}, {"oe", exprTy}, {"ne", exprTy},
			{"curV", valTy}, {"oldV", valTy}, {"newV", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"oldAvc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"av'", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccAtomicWrite), v("tm"))
			return arrows([]kernel.Term{
				kApps(kConst(HeapLookupEq), v("gh"), v("addr"), kSome(valTy, v("curV"))),
				evalW(v("lh"), v("gh"), v("oe"), kSome(valTy, v("oldV"))),
				evalW(v("lh"), v("gh"), v("ne"), kSome(valTy, v("newV"))),
				kEq(lOne, boolTy, kApps(kConst(ValEqb), v("curV"), v("oldV")), kConst(BoolTrue)),
				kApps(kConst(HeapWriteEq), v("lh"), v("dst"), kernel.App(kConst(ValBool), kConst(BoolTrue)), v("lh'")),
				kApps(kConst(HeapWriteEq), v("gh"), v("addr"), v("newV"), v("gh'")),
				kApps(kConst(VCMapGetEq), v("av"), v("addr"), v("oldAvc")),
				kApps(kConst(VCJoinEq), v("vc"), v("oldAvc"), v("vcJ")),
				kApps(kConst(VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(v("ps"), v("vc'"), acc, kConst(BoolFalse)),
				kApps(kConst(VCMapSetEq), v("av"), v("addr"), v("vc'"), v("av'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAtomicCAS), v("dst"), v("addr"), v("oe"), v("ne")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms"), v("cs"), v("av'"), kCons(accTy, acc, v("ps")), v("na"), v("obs")))))
		})},
		{Name: StepAtomicCASOkRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"addr", natTy}, {"oe", exprTy}, {"ne", exprTy},
			{"curV", valTy}, {"oldV", valTy}, {"oldAvc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccAtomicWrite), v("tm"))
			return arrows([]kernel.Term{
				kApps(kConst(HeapLookupEq), kernel.App(kConst(GlobalHeap), v("g")), v("addr"), kSome(valTy, v("curV"))),
				evalW(kernel.App(kConst(LocalLocals), v("l")), kernel.App(kConst(GlobalHeap), v("g")), v("oe"), kSome(valTy, v("oldV"))),
				kEq(lOne, boolTy, kApps(kConst(ValEqb), v("curV"), v("oldV")), kConst(BoolTrue)),
				kApps(kConst(VCMapGetEq), kernel.App(kConst(GlobalAtomicVC), v("g")), v("addr"), v("oldAvc")),
				kApps(kConst(VCJoinEq), kernel.App(kConst(LocalVC), v("l")), v("oldAvc"), v("vcJ")),
				kApps(kConst(VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(kernel.App(kConst(GlobalPending), v("g")), v("vc'"), acc, kConst(BoolTrue)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAtomicCAS), v("dst"), v("addr"), v("oe"), v("ne")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepAtomicCASFail, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"addr", natTy}, {"oe", exprTy}, {"ne", exprTy},
			{"curV", valTy}, {"oldV", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"oldAvc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccAtomicRead), v("tm"))
			return arrows([]kernel.Term{
				kApps(kConst(HeapLookupEq), v("gh"), v("addr"), kSome(valTy, v("curV"))),
				evalW(v("lh"), v("gh"), v("oe"), kSome(valTy, v("oldV"))),
				kEq(lOne, boolTy, kApps(kConst(ValEqb), v("curV"), v("oldV")), kConst(BoolFalse)),
				kApps(kConst(HeapWriteEq), v("lh"), v("dst"), kernel.App(kConst(ValBool), kConst(BoolFalse)), v("lh'")),
				kApps(kConst(VCMapGetEq), v("av"), v("addr"), v("oldAvc")),
				kApps(kConst(VCJoinEq), v("vc"), v("oldAvc"), v("vcJ")),
				kApps(kConst(VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(v("ps"), v("vc'"), acc, kConst(BoolFalse)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAtomicCAS), v("dst"), v("addr"), v("oe"), v("ne")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), kCons(accTy, acc, v("ps")), v("na"), v("obs")))))
		})},
		{Name: StepAtomicCASFailRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"addr", natTy}, {"oe", exprTy}, {"ne", exprTy},
			{"curV", valTy}, {"oldV", valTy}, {"oldAvc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccAtomicRead), v("tm"))
			return arrows([]kernel.Term{
				kApps(kConst(HeapLookupEq), kernel.App(kConst(GlobalHeap), v("g")), v("addr"), kSome(valTy, v("curV"))),
				evalW(kernel.App(kConst(LocalLocals), v("l")), kernel.App(kConst(GlobalHeap), v("g")), v("oe"), kSome(valTy, v("oldV"))),
				kEq(lOne, boolTy, kApps(kConst(ValEqb), v("curV"), v("oldV")), kConst(BoolFalse)),
				kApps(kConst(VCMapGetEq), kernel.App(kConst(GlobalAtomicVC), v("g")), v("addr"), v("oldAvc")),
				kApps(kConst(VCJoinEq), kernel.App(kConst(LocalVC), v("l")), v("oldAvc"), v("vcJ")),
				kApps(kConst(VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(kernel.App(kConst(GlobalPending), v("g")), v("vc'"), acc, kConst(BoolTrue)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAtomicCAS), v("dst"), v("addr"), v("oe"), v("ne")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		// Mutex lock / unlock with release-acquire vector clock sync (Fix #2).
		{Name: StepMutexLock, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"muE", exprTy}, {"addr", natTy}, {"relVC", vcTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"ms'", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				evalW(v("lh"), v("gh"), v("muE"), kSome(valTy, kernel.App(kConst(ValMutex), v("addr")))),
				kApps(kConst(MutexLookupEq), v("ms"), v("addr"), kSome(muTy, kernel.App(kConst(MutexUnlocked), v("relVC")))),
				kApps(kConst(VCJoinEq), v("vc"), v("relVC"), v("vcJ")),
				kApps(kConst(VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(MutexWriteEq), v("ms"), v("addr"), kernel.App(kConst(MutexLocked), v("tid")), v("ms'")),
			}, step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtLock), v("muE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms'"), v("cs"), v("av"), v("ps"), v("na"), v("obs")))))
		})},
		{Name: StepMutexUnlock, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"muE", exprTy}, {"addr", natTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"ms'", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				evalW(v("lh"), v("gh"), v("muE"), kSome(valTy, kernel.App(kConst(ValMutex), v("addr")))),
				kApps(kConst(MutexLookupEq), v("ms"), v("addr"), kSome(muTy, kernel.App(kConst(MutexLocked), v("tid")))),
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(MutexWriteEq), v("ms"), v("addr"), kernel.App(kConst(MutexUnlocked), v("vc'")), v("ms'")),
			}, step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtUnlock), v("muE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms'"), v("cs"), v("av"), v("ps"), v("na"), v("obs")))))
		})},
		{Name: StepMutexUnlockUB, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"muE", exprTy}, {"addr", natTy}, {"relVC", vcTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				evalW(kernel.App(kConst(LocalLocals), v("l")), kernel.App(kConst(GlobalHeap), v("g")), v("muE"), kSome(valTy, kernel.App(kConst(ValMutex), v("addr")))),
				kApps(kConst(MutexLookupEq), kernel.App(kConst(GlobalMutexes), v("g")), v("addr"), kSome(muTy, kernel.App(kConst(MutexUnlocked), v("relVC")))),
			}, step(v("p"), v("tid"), runCfg(kernel.App(kConst(StmtUnlock), v("muE")), v("l"), v("g")), kConst(ConfigUB)))
		})},
		{Name: StepMutexUnlockOtherUB, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"other", natTy}, {"muE", exprTy}, {"addr", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				evalW(kernel.App(kConst(LocalLocals), v("l")), kernel.App(kConst(GlobalHeap), v("g")), v("muE"), kSome(valTy, kernel.App(kConst(ValMutex), v("addr")))),
				kApps(kConst(MutexLookupEq), kernel.App(kConst(GlobalMutexes), v("g")), v("addr"), kSome(muTy, kernel.App(kConst(MutexLocked), v("other")))),
				kApps(kConst(NotTidEq), v("tid"), v("other"), kConst(BoolTrue)),
			}, step(v("p"), v("tid"), runCfg(kernel.App(kConst(StmtUnlock), v("muE")), v("l"), v("g")), kConst(ConfigUB)))
		})},
		// Buffered channels with per-message / close vector clocks and generic dstTy (Fixes #2 & #8).
		{Name: StepChanSend, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"chE", exprTy}, {"vE", exprTy}, {"addr", natTy}, {"val", valTy},
			{"cap", natTy}, {"buf", kList(chEntryTy)}, {"closeVC", vcTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"cs'", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			newBuf := kApps(kConst(ListAppend), chEntryTy, v("buf"), kCons(chEntryTy, kPair(valTy, vcTy, v("val"), v("vc'")), kNil(chEntryTy)))
			return arrows([]kernel.Term{
				evalW(v("lh"), v("gh"), v("chE"), kSome(valTy, kernel.App(kConst(ValChan), v("addr")))),
				evalW(v("lh"), v("gh"), v("vE"), kSome(valTy, v("val"))),
				kApps(kConst(ChanLookupEq), v("cs"), v("addr"), kSome(chTy, kApps(kConst(ChanStateMk), v("cap"), kConst(BoolFalse), v("buf"), v("closeVC")))),
				kApps(kConst(LenLtbEq), v("buf"), v("cap"), kConst(BoolTrue)),
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(ChanWriteEq), v("cs"), v("addr"), kApps(kConst(ChanStateMk), v("cap"), kConst(BoolFalse), newBuf, v("closeVC")), v("cs'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtSend), v("chE"), v("vE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs'"), v("av"), v("ps"), v("na"), v("obs")))))
		})},
		{Name: StepChanSendClosedUB, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"chE", exprTy}, {"vE", exprTy}, {"addr", natTy},
			{"cap", natTy}, {"buf", kList(chEntryTy)}, {"closeVC", vcTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				evalW(kernel.App(kConst(LocalLocals), v("l")), kernel.App(kConst(GlobalHeap), v("g")), v("chE"), kSome(valTy, kernel.App(kConst(ValChan), v("addr")))),
				kApps(kConst(ChanLookupEq), kernel.App(kConst(GlobalChans), v("g")), v("addr"), kSome(chTy, kApps(kConst(ChanStateMk), v("cap"), kConst(BoolTrue), v("buf"), v("closeVC")))),
			}, step(v("p"), v("tid"), runCfg(kApps(kConst(StmtSend), v("chE"), v("vE")), v("l"), v("g")), kConst(ConfigUB)))
		})},
		{Name: StepChanRecv, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"chE", exprTy}, {"addr", natTy},
			{"cap", natTy}, {"closed", boolTy}, {"val", valTy}, {"msgVC", vcTy}, {"rest", kList(chEntryTy)}, {"closeVC", vcTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"cs'", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				evalW(v("lh"), v("gh"), v("chE"), kSome(valTy, kernel.App(kConst(ValChan), v("addr")))),
				kApps(kConst(ChanLookupEq), v("cs"), v("addr"), kSome(chTy, kApps(kConst(ChanStateMk), v("cap"), v("closed"), kCons(chEntryTy, kPair(valTy, vcTy, v("val"), v("msgVC")), v("rest")), v("closeVC")))),
				kApps(kConst(VCJoinEq), v("vc"), v("msgVC"), v("vcJ")),
				kApps(kConst(VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(HeapWriteEq), v("lh"), v("dst"), v("val"), v("lh'")),
				kApps(kConst(ChanWriteEq), v("cs"), v("addr"), kApps(kConst(ChanStateMk), v("cap"), v("closed"), v("rest"), v("closeVC")), v("cs'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), v("dst"), v("dstTy")), kernel.App(kConst(ExprRecv), v("chE"))),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs'"), v("av"), v("ps"), v("na"), v("obs")))))
		})},
		{Name: StepChanRecvClosed, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"chE", exprTy}, {"addr", natTy},
			{"cap", natTy}, {"closeVC", vcTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				evalW(v("lh"), v("gh"), v("chE"), kSome(valTy, kernel.App(kConst(ValChan), v("addr")))),
				kApps(kConst(ChanLookupEq), v("cs"), v("addr"), kSome(chTy, kApps(kConst(ChanStateMk), v("cap"), kConst(BoolTrue), kNil(chEntryTy), v("closeVC")))),
				kApps(kConst(VCJoinEq), v("vc"), v("closeVC"), v("vcJ")),
				kApps(kConst(VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(HeapWriteEq), v("lh"), v("dst"), kConst(ValNil), v("lh'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), v("dst"), v("dstTy")), kernel.App(kConst(ExprRecv), v("chE"))),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs")))))
		})},
		{Name: StepChanClose, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"chE", exprTy}, {"addr", natTy},
			{"cap", natTy}, {"buf", kList(chEntryTy)}, {"oldCloseVC", vcTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"cs'", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				evalW(v("lh"), v("gh"), v("chE"), kSome(valTy, kernel.App(kConst(ValChan), v("addr")))),
				kApps(kConst(ChanLookupEq), v("cs"), v("addr"), kSome(chTy, kApps(kConst(ChanStateMk), v("cap"), kConst(BoolFalse), v("buf"), v("oldCloseVC")))),
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(ChanWriteEq), v("cs"), v("addr"), kApps(kConst(ChanStateMk), v("cap"), kConst(BoolTrue), v("buf"), v("vc'")), v("cs'")),
			}, step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtClose), v("chE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs'"), v("av"), v("ps"), v("na"), v("obs")))))
		})},
		{Name: StepChanCloseClosedUB, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"chE", exprTy}, {"addr", natTy},
			{"cap", natTy}, {"buf", kList(chEntryTy)}, {"closeVC", vcTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				evalW(kernel.App(kConst(LocalLocals), v("l")), kernel.App(kConst(GlobalHeap), v("g")), v("chE"), kSome(valTy, kernel.App(kConst(ValChan), v("addr")))),
				kApps(kConst(ChanLookupEq), kernel.App(kConst(GlobalChans), v("g")), v("addr"), kSome(chTy, kApps(kConst(ChanStateMk), v("cap"), kConst(BoolTrue), v("buf"), v("closeVC")))),
			}, step(v("p"), v("tid"), runCfg(kernel.App(kConst(StmtClose), v("chE")), v("l"), v("g")), kConst(ConfigUB)))
		})},
		// Fix #4: select picks ANY ready arm via List.In; default ONLY when NoCommReady!
		{Name: StepSelectDefault, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"body", stmtTy}, {"arms", kList(armTy)}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(ListIn), armTy, kPair(commTy, stmtTy, kConst(CommDefault), v("body")), v("arms")),
				kApps(kConst(NoCommReadyEq), v("l"), v("g"), v("arms"), kConst(BoolTrue)),
			}, step(v("p"), v("tid"), runCfg(kernel.App(kConst(StmtSelect), v("arms")), v("l"), v("g")), runCfg(v("body"), v("l"), v("g"))))
		})},
		{Name: StepSelectSend, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"ch", exprTy}, {"valE", exprTy}, {"body", stmtTy}, {"arms", kList(armTy)}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			op := kApps(kConst(CommSend), v("ch"), v("valE"))
			return arrows([]kernel.Term{
				kApps(kConst(ListIn), armTy, kPair(commTy, stmtTy, op, v("body")), v("arms")),
				kApps(kConst(CommReadyEq), v("l"), v("g"), op, kConst(BoolTrue)),
			}, step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtSelect), v("arms")), v("l"), v("g")),
				runCfg(kApps(kConst(StmtSeq), kApps(kConst(StmtSend), v("ch"), v("valE")), v("body")), v("l"), v("g"))))
		})},
		{Name: StepSelectRecv, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"ch", exprTy}, {"dst", natTy}, {"dstTy", tyTy}, {"body", stmtTy}, {"arms", kList(armTy)}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			op := kApps(kConst(CommRecv), v("ch"), v("dst"))
			return arrows([]kernel.Term{
				kApps(kConst(ListIn), armTy, kPair(commTy, stmtTy, op, v("body")), v("arms")),
				kApps(kConst(CommReadyEq), v("l"), v("g"), op, kConst(BoolTrue)),
			}, step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtSelect), v("arms")), v("l"), v("g")),
				runCfg(kApps(kConst(StmtSeq), kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), v("dst"), v("dstTy")), kernel.App(kConst(ExprRecv), v("ch"))), v("body")), v("l"), v("g"))))
		})},
		// LIFO defer push & faithful execution on return/panic unwinding (Fix #3).
		{Name: StepDeferPush, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"funcId", natTy}, {"argEs", kList(exprTy)}, {"argVs", kList(valTy)},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"fs", frameListTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				evalLW(v("lh"), kernel.App(kConst(GlobalHeap), v("g")), v("argEs"), kSome(kList(valTy), v("argVs"))),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtDefer), v("funcId"), v("argEs")), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), v("g")),
				runCfg(kConst(StmtSkip), mkLoc(v("lh"), kCons(deferTy, kApps(kConst(DeferFrameMk), v("funcId"), v("argVs")), v("ds")), v("pan"), v("vc"), v("fs")), v("g"))))
		})},
		{Name: StepReturnStart, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"re", exprTy}, {"rest", kList(exprTy)}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			res := kCons(exprTy, v("re"), v("rest"))
			return step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtReturn), res), v("l"), v("g")),
				runCfg(kernel.App(kConst(StmtReturnRun), res), v("l"), v("g")))
		})},
		{Name: StepReturnVoidStart, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtReturn), kNil(exprTy)), v("l"), v("g")),
				runCfg(kernel.App(kConst(StmtReturnRun), kNil(exprTy)), v("l"), v("g")))
		})},
		// stepReturnRunDefer resolves funcId in prog, binds args, and EXECUTES fn.body before StmtReturnRun!
		{Name: StepReturnRunDefer, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"res", kList(exprTy)}, {"funcId", natTy}, {"argVs", kList(valTy)}, {"fn", funcTy}, {"rest", deferListTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"pan", panicTy}, {"vc", vcTy}, {"fs", frameListTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(FuncLookupEq), v("p"), v("funcId"), kSome(funcTy, v("fn"))),
				kApps(kConst(BindParamsEq), v("lh"), kernel.App(kConst(FuncParams), v("fn")), v("argVs"), v("lh'")),
			}, step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtReturnRun), v("res")),
					mkLoc(v("lh"), kCons(deferTy, kApps(kConst(DeferFrameMk), v("funcId"), v("argVs")), v("rest")), v("pan"), v("vc"), v("fs")), v("g")),
				runCfg(kApps(kConst(StmtSeq), kernel.App(kConst(FuncBody), v("fn")), kernel.App(kConst(StmtReturnRun), v("res"))),
					mkLoc(v("lh'"), v("rest"), v("pan"), v("vc"), v("fs")), v("g"))))
		})},
		{Name: StepReturnDone, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"re", exprTy}, {"rest", kList(exprTy)}, {"val", valTy},
			{"lh", heapTy}, {"vc", vcTy}, {"vc'", vcTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			res := kCons(exprTy, v("re"), v("rest"))
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprListGlobalRace), v("ps"), v("vc'"), v("tid"), res, v("ps'")),
				evalW(v("lh"), v("gh"), v("re"), kSome(valTy, v("val"))),
			}, step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtReturnRun), res),
					mkLoc(v("lh"), kNil(deferTy), kConst(PanicNone), v("vc"), kNil(frameTy)),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				kApps(kConst(ConfigReturned), v("val"),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))))
		})},
		{Name: StepReturnDoneRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"re", exprTy}, {"rest", kList(exprTy)},
			{"lh", heapTy}, {"vc", vcTy}, {"vc'", vcTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			res := kCons(exprTy, v("re"), v("rest"))
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(HasExprListGlobalRace), kernel.App(kConst(GlobalPending), v("g")), v("vc'"), v("tid"), res),
			}, step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtReturnRun), res),
					mkLoc(v("lh"), kNil(deferTy), kConst(PanicNone), v("vc"), kNil(frameTy)), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepReturnVoidDone, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"lh", heapTy}, {"vc", vcTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtReturnRun), kNil(exprTy)), mkLoc(v("lh"), kNil(deferTy), kConst(PanicNone), v("vc"), kNil(frameTy)), v("g")),
				kApps(kConst(ConfigReturned), kConst(ValNil), v("g")))
		})},
		// stepPanic sets panic state and enters StmtPanicRun.
		{Name: StepPanic, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"ve", exprTy}, {"val", valTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"fs", frameListTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				evalW(v("lh"), kernel.App(kConst(GlobalHeap), v("g")), v("ve"), kSome(valTy, v("val"))),
			}, step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtPanic), v("ve")), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), v("g")),
				runCfg(kernel.App(kConst(StmtPanicRun), v("ve")), mkLoc(v("lh"), v("ds"), kernel.App(kConst(PanicSome), v("val")), v("vc"), v("fs")), v("g"))))
		})},
		// stepPanicRunDefer resolves funcId in prog, binds args, and EXECUTES fn.body preserving panic state!
		{Name: StepPanicRunDefer, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"ve", exprTy}, {"pv", valTy}, {"funcId", natTy}, {"argVs", kList(valTy)}, {"fn", funcTy}, {"rest", deferListTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"vc", vcTy}, {"fs", frameListTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(FuncLookupEq), v("p"), v("funcId"), kSome(funcTy, v("fn"))),
				kApps(kConst(BindParamsEq), v("lh"), kernel.App(kConst(FuncParams), v("fn")), v("argVs"), v("lh'")),
			}, step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtPanicRun), v("ve")),
					mkLoc(v("lh"), kCons(deferTy, kApps(kConst(DeferFrameMk), v("funcId"), v("argVs")), v("rest")), kernel.App(kConst(PanicSome), v("pv")), v("vc"), v("fs")), v("g")),
				runCfg(kApps(kConst(StmtSeq), kernel.App(kConst(FuncBody), v("fn")), kernel.App(kConst(StmtPanicRun), v("ve"))),
					mkLoc(v("lh'"), v("rest"), kernel.App(kConst(PanicSome), v("pv")), v("vc"), v("fs")), v("g"))))
		})},
		{Name: StepPanicRecovered, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"ve", exprTy}, {"lh", heapTy}, {"ds", deferListTy}, {"vc", vcTy}, {"fs", frameListTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtPanicRun), v("ve")), mkLoc(v("lh"), v("ds"), kConst(PanicNone), v("vc"), v("fs")), v("g")),
				runCfg(kConst(StmtSkip), mkLoc(v("lh"), v("ds"), kConst(PanicNone), v("vc"), v("fs")), v("g")))
		})},
		{Name: StepPanicUncaught, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"ve", exprTy}, {"pv", valTy}, {"lh", heapTy}, {"vc", vcTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtPanicRun), v("ve")), mkLoc(v("lh"), kNil(deferTy), kernel.App(kConst(PanicSome), v("pv")), v("vc"), kNil(frameTy)), v("g")),
				kApps(kConst(ConfigPanicked), v("pv"), v("g")))
		})},
		// Fix #8: generic dstTy in StepRecover.
		{Name: StepRecover, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"pv", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"vc", vcTy}, {"fs", frameListTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HeapWriteEq), v("lh"), v("dst"), v("pv"), v("lh'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), v("dst"), v("dstTy")), kConst(ExprRecover)),
					mkLoc(v("lh"), v("ds"), kernel.App(kConst(PanicSome), v("pv")), v("vc"), v("fs")), v("g")),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), kConst(PanicNone), v("vc"), v("fs")), v("g"))))
		})},
		// StmtDecl: local variable declaration with optional initializer.
		{Name: StepDeclInit, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"id", natTy}, {"ty", tyTy}, {"init", exprTy}, {"val", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("init"), v("ps'")),
				evalW(v("lh"), v("gh"), v("init"), kSome(valTy, v("val"))),
				kApps(kConst(HeapWriteEq), v("lh"), v("id"), v("val"), v("lh'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtDecl), v("id"), v("ty"), kSome(exprTy, v("init"))),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))))
		})},
		{Name: StepDeclInitRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"id", natTy}, {"ty", tyTy}, {"init", exprTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("init")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtDecl), v("id"), v("ty"), kSome(exprTy, v("init"))), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepDeclZero, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"id", natTy}, {"ty", tyTy}, {"zv", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"fs", frameListTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(ZeroValEq), v("ty"), v("zv")),
				kApps(kConst(HeapWriteEq), v("lh"), v("id"), v("zv"), v("lh'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtDecl), v("id"), v("ty"), kNone(exprTy)),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), v("g")),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc"), v("fs")), v("g"))))
		})},
		// StmtExpr: pure expression statement (checks global reads for DRF-SC races).
		{Name: StepExprSkip, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"e", exprTy}, {"val", valTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("e"), v("ps'")),
				evalW(v("lh"), v("gh"), v("e"), kSome(valTy, v("val"))),
			}, step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtExpr), v("e")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))))
		})},
		{Name: StepExprRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"e", exprTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("e")),
			}, step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtExpr), v("e")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		// StmtAssert: true -> StmtSkip, false -> StmtPanic AssertFailedExpr, racing cond -> ConfigUB.
		{Name: StepAssertTrue, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", exprTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("c"), v("ps'")),
				evalW(v("lh"), v("gh"), v("c"), kSome(valTy, kernel.App(kConst(ValBool), kConst(BoolTrue)))),
			}, step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtAssert), v("c")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))))
		})},
		{Name: StepAssertFalsePanic, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", exprTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("c"), v("ps'")),
				evalW(v("lh"), v("gh"), v("c"), kSome(valTy, kernel.App(kConst(ValBool), kConst(BoolFalse)))),
			}, step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtAssert), v("c")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kernel.App(kConst(StmtPanic), kConst(AssertFailedExpr)),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))))
		})},
		{Name: StepAssertRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", exprTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("c")),
			}, step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtAssert), v("c")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		// StmtObserve: evaluates vals and appends them to GlobalState.obs.
		{Name: StepObserve, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"es", kList(exprTy)}, {"vs", valListTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprListGlobalRace), v("ps"), v("vc'"), v("tid"), v("es"), v("ps'")),
				evalLW(v("lh"), v("gh"), v("es"), kSome(valListTy, v("vs"))),
			}, step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtObserve), v("es")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), kApps(kConst(ListAppend), valTy, v("obs"), v("vs"))))))
		})},
		{Name: StepObserveRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"es", kList(exprTy)}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprListGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("es")),
			}, step(v("p"), v("tid"),
				runCfg(kernel.App(kConst(StmtObserve), v("es")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		// StmtCall / StmtCallRun: direct/method calls with explicit CallFrame stack (including saved PanicState).
		{Name: StepCall, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)}, {"funcId", natTy}, {"argEs", kList(exprTy)}, {"argVs", valListTy}, {"fn", funcTy},
			{"lh", heapTy}, {"calleeH", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			frame := kApps(kConst(CallFrameMk), v("dsts"), v("lh"), v("ds"), v("pan"))
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprListGlobalRace), v("ps"), v("vc'"), v("tid"), v("argEs"), v("ps'")),
				kApps(kConst(FuncLookupEq), v("p"), v("funcId"), kSome(funcTy, v("fn"))),
				evalLW(v("lh"), v("gh"), v("argEs"), kSome(valListTy, v("argVs"))),
				kApps(kConst(BindParamsEq), kNil(kProd(natTy, valTy)), kernel.App(kConst(FuncParams), v("fn")), v("argVs"), v("calleeH")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtCall), v("dsts"), v("funcId"), v("argEs")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kApps(kConst(StmtCallRun), v("dsts"), kernel.App(kConst(FuncBody), v("fn"))),
					mkLoc(v("calleeH"), kNil(deferTy), kConst(PanicNone), v("vc'"), kCons(frameTy, frame, v("fs"))),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))))
		})},
		{Name: StepCallRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)}, {"funcId", natTy}, {"argEs", kList(exprTy)}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprListGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("argEs")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtCall), v("dsts"), v("funcId"), v("argEs")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepCallRunStep, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)}, {"b", stmtTy}, {"b'", stmtTy},
			{"l", locTy}, {"l'", locTy}, {"g", gTy}, {"g'", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				step(v("p"), v("tid"), runCfg(v("b"), v("l"), v("g")), runCfg(v("b'"), v("l'"), v("g'"))),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtCallRun), v("dsts"), v("b")), v("l"), v("g")),
				runCfg(kApps(kConst(StmtCallRun), v("dsts"), v("b'")), v("l'"), v("g'"))))
		})},
		{Name: StepCallRunUB, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)}, {"b", stmtTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				step(v("p"), v("tid"), runCfg(v("b"), v("l"), v("g")), kConst(ConfigUB)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtCallRun), v("dsts"), v("b")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepCallRunReturn, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)}, {"res", kList(exprTy)}, {"vals", valListTy},
			{"calleeH", heapTy}, {"savedLh", heapTy}, {"savedLh'", heapTy}, {"savedDs", deferListTy}, {"savedPan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			frame := kApps(kConst(CallFrameMk), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan"))
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprListGlobalRace), v("ps"), v("vc'"), v("tid"), v("res"), v("ps'")),
				evalLW(v("calleeH"), v("gh"), v("res"), kSome(valListTy, v("vals"))),
				kApps(kConst(BindParamsEq), v("savedLh"), v("dsts"), v("vals"), v("savedLh'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtCallRun), v("dsts"), kernel.App(kConst(StmtReturnRun), v("res"))),
					mkLoc(v("calleeH"), kNil(deferTy), kConst(PanicNone), v("vc"), kCons(frameTy, frame, v("fs"))),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("savedLh'"), v("savedDs"), v("savedPan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))))
		})},
		{Name: StepCallRunReturnRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)}, {"res", kList(exprTy)},
			{"calleeH", heapTy}, {"savedLh", heapTy}, {"savedDs", deferListTy}, {"savedPan", panicTy}, {"vc", vcTy}, {"fs", frameListTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			frame := kApps(kConst(CallFrameMk), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan"))
			return arrows([]kernel.Term{
				kApps(kConst(HasExprListGlobalRace), kernel.App(kConst(GlobalPending), v("g")), v("vc"), v("tid"), v("res")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtCallRun), v("dsts"), kernel.App(kConst(StmtReturnRun), v("res"))),
					mkLoc(v("calleeH"), kNil(deferTy), kConst(PanicNone), v("vc"), kCons(frameTy, frame, v("fs"))), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepCallRunReturnVoid, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)},
			{"calleeH", heapTy}, {"savedLh", heapTy}, {"savedDs", deferListTy}, {"savedPan", panicTy}, {"fs", frameListTy}, {"vc", vcTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			frame := kApps(kConst(CallFrameMk), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan"))
			return step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtCallRun), v("dsts"), kernel.App(kConst(StmtReturnRun), kNil(exprTy))),
					mkLoc(v("calleeH"), kNil(deferTy), kConst(PanicNone), v("vc"), kCons(frameTy, frame, v("fs"))), v("g")),
				runCfg(kConst(StmtSkip),
					mkLoc(v("savedLh"), v("savedDs"), v("savedPan"), v("vc"), v("fs")), v("g")))
		})},
		{Name: StepCallRunSkip, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)},
			{"calleeH", heapTy}, {"savedLh", heapTy}, {"savedDs", deferListTy}, {"savedPan", panicTy}, {"fs", frameListTy}, {"vc", vcTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			frame := kApps(kConst(CallFrameMk), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan"))
			return step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtCallRun), v("dsts"), kConst(StmtSkip)),
					mkLoc(v("calleeH"), kNil(deferTy), kConst(PanicNone), v("vc"), kCons(frameTy, frame, v("fs"))), v("g")),
				runCfg(kConst(StmtSkip),
					mkLoc(v("savedLh"), v("savedDs"), v("savedPan"), v("vc"), v("fs")), v("g")))
		})},
		{Name: StepCallRunSkipDefer, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)}, {"funcId", natTy}, {"argVs", valListTy}, {"fn", funcTy}, {"rest", deferListTy},
			{"calleeH", heapTy}, {"calleeH'", heapTy}, {"vc", vcTy}, {"fs", frameListTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(FuncLookupEq), v("p"), v("funcId"), kSome(funcTy, v("fn"))),
				kApps(kConst(BindParamsEq), v("calleeH"), kernel.App(kConst(FuncParams), v("fn")), v("argVs"), v("calleeH'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtCallRun), v("dsts"), kConst(StmtSkip)),
					mkLoc(v("calleeH"), kCons(deferTy, kApps(kConst(DeferFrameMk), v("funcId"), v("argVs")), v("rest")), kConst(PanicNone), v("vc"), v("fs")), v("g")),
				runCfg(kApps(kConst(StmtCallRun), v("dsts"), kernel.App(kConst(FuncBody), v("fn"))),
					mkLoc(v("calleeH'"), v("rest"), kConst(PanicNone), v("vc"), v("fs")), v("g"))))
		})},
		{Name: StepCallRunPanic, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)}, {"ve", exprTy}, {"pv", valTy},
			{"calleeH", heapTy}, {"savedLh", heapTy}, {"savedDs", deferListTy}, {"savedPan", panicTy}, {"fs", frameListTy}, {"vc", vcTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			frame := kApps(kConst(CallFrameMk), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan"))
			return step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtCallRun), v("dsts"), kernel.App(kConst(StmtPanicRun), v("ve"))),
					mkLoc(v("calleeH"), kNil(deferTy), kernel.App(kConst(PanicSome), v("pv")), v("vc"), kCons(frameTy, frame, v("fs"))), v("g")),
				runCfg(kernel.App(kConst(StmtPanicRun), v("ve")),
					mkLoc(v("savedLh"), v("savedDs"), kernel.App(kConst(PanicSome), v("pv")), v("vc"), v("fs")), v("g")))
		})},
		// Heap-backed struct field read/write with DRF-SC data-race-as-UB checks (including base expr).
		{Name: StepReadFieldOK, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"base", exprTy}, {"field", natTy},
			{"bAddr", natTy}, {"addr", natTy}, {"val", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psB", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccRead), v("tm"))
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")),
				evalW(v("lh"), v("gh"), v("base"), kSome(valTy, kernel.App(kConst(ValPtr), v("bAddr")))),
				kApps(kConst(NatAddEq), v("bAddr"), v("field"), v("addr")),
				raceW(v("psB"), v("vc'"), acc, kConst(BoolFalse)),
				kApps(kConst(HeapLookupEq), v("gh"), v("addr"), kSome(valTy, v("val"))),
				kApps(kConst(HeapWriteEq), v("lh"), v("dst"), v("val"), v("lh'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), v("dst"), v("dstTy")), kApps(kConst(ExprSelector), v("base"), v("field"))),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), kCons(accTy, acc, v("psB")), v("na"), v("obs")))))
		})},
		{Name: StepReadFieldRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"base", exprTy}, {"field", natTy},
			{"bAddr", natTy}, {"addr", natTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			vc := kernel.App(kConst(LocalVC), v("l"))
			return arrows([]kernel.Term{
				evalW(kernel.App(kConst(LocalLocals), v("l")), kernel.App(kConst(GlobalHeap), v("g")), v("base"), kSome(valTy, kernel.App(kConst(ValPtr), v("bAddr")))),
				kApps(kConst(NatAddEq), v("bAddr"), v("field"), v("addr")),
				kApps(kConst(VCGetEq), vc, v("tid"), v("tm")),
				raceW(kernel.App(kConst(GlobalPending), v("g")), vc, mkAcc(v("tid"), v("addr"), kConst(AccRead), v("tm")), kConst(BoolTrue)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), v("dst"), v("dstTy")), kApps(kConst(ExprSelector), v("base"), v("field"))), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepReadFieldBaseRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"base", exprTy}, {"field", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("base")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), v("dst"), v("dstTy")), kApps(kConst(ExprSelector), v("base"), v("field"))), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepWriteFieldOK, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"field", natTy}, {"rhs", exprTy},
			{"bAddr", natTy}, {"addr", natTy}, {"val", valTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psB", accListTy}, {"psR", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccWrite), v("tm"))
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")),
				kApps(kConst(NoExprGlobalRace), v("psB"), v("vc'"), v("tid"), v("rhs"), v("psR")),
				evalW(v("lh"), v("gh"), v("base"), kSome(valTy, kernel.App(kConst(ValPtr), v("bAddr")))),
				kApps(kConst(NatAddEq), v("bAddr"), v("field"), v("addr")),
				raceW(v("psR"), v("vc'"), acc, kConst(BoolFalse)),
				evalW(v("lh"), v("gh"), v("rhs"), kSome(valTy, v("val"))),
				kApps(kConst(HeapWriteEq), v("gh"), v("addr"), v("val"), v("gh'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprSelector), v("base"), v("field")), v("rhs")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms"), v("cs"), v("av"), kCons(accTy, acc, v("psR")), v("na"), v("obs")))))
		})},
		{Name: StepWriteFieldRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"field", natTy}, {"rhs", exprTy},
			{"bAddr", natTy}, {"addr", natTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			vc := kernel.App(kConst(LocalVC), v("l"))
			return arrows([]kernel.Term{
				evalW(kernel.App(kConst(LocalLocals), v("l")), kernel.App(kConst(GlobalHeap), v("g")), v("base"), kSome(valTy, kernel.App(kConst(ValPtr), v("bAddr")))),
				kApps(kConst(NatAddEq), v("bAddr"), v("field"), v("addr")),
				kApps(kConst(VCGetEq), vc, v("tid"), v("tm")),
				raceW(kernel.App(kConst(GlobalPending), v("g")), vc, mkAcc(v("tid"), v("addr"), kConst(AccWrite), v("tm")), kConst(BoolTrue)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprSelector), v("base"), v("field")), v("rhs")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepWriteFieldBaseRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"field", natTy}, {"rhs", exprTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("base")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprSelector), v("base"), v("field")), v("rhs")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepWriteFieldERace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"field", natTy}, {"rhs", exprTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("rhs")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprSelector), v("base"), v("field")), v("rhs")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		// Heap-backed slice/array index read/write with DRF-SC data-race-as-UB checks (including base & idxE).
		{Name: StepReadIndexOK, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"base", exprTy}, {"idxE", exprTy},
			{"bAddr", natTy}, {"bv", kConst(BitVecType)}, {"s", boolTy}, {"idx", natTy}, {"addr", natTy}, {"val", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psB", accListTy}, {"psI", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccRead), v("tm"))
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")),
				kApps(kConst(NoExprGlobalRace), v("psB"), v("vc'"), v("tid"), v("idxE"), v("psI")),
				evalW(v("lh"), v("gh"), v("base"), kSome(valTy, kernel.App(kConst(ValPtr), v("bAddr")))),
				evalW(v("lh"), v("gh"), v("idxE"), kSome(valTy, kApps(kConst(ValInt), v("bv"), v("s")))),
				kApps(kConst(BVToNatEq), v("bv"), v("idx")),
				kApps(kConst(NatAddEq), v("bAddr"), v("idx"), v("addr")),
				raceW(v("psI"), v("vc'"), acc, kConst(BoolFalse)),
				kApps(kConst(HeapLookupEq), v("gh"), v("addr"), kSome(valTy, v("val"))),
				kApps(kConst(HeapWriteEq), v("lh"), v("dst"), v("val"), v("lh'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), v("dst"), v("dstTy")), kApps(kConst(ExprIndex), v("base"), v("idxE"))),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), kCons(accTy, acc, v("psI")), v("na"), v("obs")))))
		})},
		{Name: StepReadIndexRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"base", exprTy}, {"idxE", exprTy},
			{"bAddr", natTy}, {"bv", kConst(BitVecType)}, {"s", boolTy}, {"idx", natTy}, {"addr", natTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			vc := kernel.App(kConst(LocalVC), v("l"))
			return arrows([]kernel.Term{
				evalW(kernel.App(kConst(LocalLocals), v("l")), kernel.App(kConst(GlobalHeap), v("g")), v("base"), kSome(valTy, kernel.App(kConst(ValPtr), v("bAddr")))),
				evalW(kernel.App(kConst(LocalLocals), v("l")), kernel.App(kConst(GlobalHeap), v("g")), v("idxE"), kSome(valTy, kApps(kConst(ValInt), v("bv"), v("s")))),
				kApps(kConst(BVToNatEq), v("bv"), v("idx")),
				kApps(kConst(NatAddEq), v("bAddr"), v("idx"), v("addr")),
				kApps(kConst(VCGetEq), vc, v("tid"), v("tm")),
				raceW(kernel.App(kConst(GlobalPending), v("g")), vc, mkAcc(v("tid"), v("addr"), kConst(AccRead), v("tm")), kConst(BoolTrue)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), v("dst"), v("dstTy")), kApps(kConst(ExprIndex), v("base"), v("idxE"))), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepReadIndexBaseRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"base", exprTy}, {"idxE", exprTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("base")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), v("dst"), v("dstTy")), kApps(kConst(ExprIndex), v("base"), v("idxE"))), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepReadIndexIdxRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"base", exprTy}, {"idxE", exprTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("idxE")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), v("dst"), v("dstTy")), kApps(kConst(ExprIndex), v("base"), v("idxE"))), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepWriteIndexOK, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"idxE", exprTy}, {"rhs", exprTy},
			{"bAddr", natTy}, {"bv", kConst(BitVecType)}, {"s", boolTy}, {"idx", natTy}, {"addr", natTy}, {"val", valTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psB", accListTy}, {"psI", accListTy}, {"psR", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccWrite), v("tm"))
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")),
				kApps(kConst(NoExprGlobalRace), v("psB"), v("vc'"), v("tid"), v("idxE"), v("psI")),
				kApps(kConst(NoExprGlobalRace), v("psI"), v("vc'"), v("tid"), v("rhs"), v("psR")),
				evalW(v("lh"), v("gh"), v("base"), kSome(valTy, kernel.App(kConst(ValPtr), v("bAddr")))),
				evalW(v("lh"), v("gh"), v("idxE"), kSome(valTy, kApps(kConst(ValInt), v("bv"), v("s")))),
				kApps(kConst(BVToNatEq), v("bv"), v("idx")),
				kApps(kConst(NatAddEq), v("bAddr"), v("idx"), v("addr")),
				raceW(v("psR"), v("vc'"), acc, kConst(BoolFalse)),
				evalW(v("lh"), v("gh"), v("rhs"), kSome(valTy, v("val"))),
				kApps(kConst(HeapWriteEq), v("gh"), v("addr"), v("val"), v("gh'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIndex), v("base"), v("idxE")), v("rhs")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms"), v("cs"), v("av"), kCons(accTy, acc, v("psR")), v("na"), v("obs")))))
		})},
		{Name: StepWriteIndexRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"idxE", exprTy}, {"rhs", exprTy},
			{"bAddr", natTy}, {"bv", kConst(BitVecType)}, {"s", boolTy}, {"idx", natTy}, {"addr", natTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			vc := kernel.App(kConst(LocalVC), v("l"))
			return arrows([]kernel.Term{
				evalW(kernel.App(kConst(LocalLocals), v("l")), kernel.App(kConst(GlobalHeap), v("g")), v("base"), kSome(valTy, kernel.App(kConst(ValPtr), v("bAddr")))),
				evalW(kernel.App(kConst(LocalLocals), v("l")), kernel.App(kConst(GlobalHeap), v("g")), v("idxE"), kSome(valTy, kApps(kConst(ValInt), v("bv"), v("s")))),
				kApps(kConst(BVToNatEq), v("bv"), v("idx")),
				kApps(kConst(NatAddEq), v("bAddr"), v("idx"), v("addr")),
				kApps(kConst(VCGetEq), vc, v("tid"), v("tm")),
				raceW(kernel.App(kConst(GlobalPending), v("g")), vc, mkAcc(v("tid"), v("addr"), kConst(AccWrite), v("tm")), kConst(BoolTrue)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIndex), v("base"), v("idxE")), v("rhs")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepWriteIndexBaseRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"idxE", exprTy}, {"rhs", exprTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("base")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIndex), v("base"), v("idxE")), v("rhs")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepWriteIndexIdxRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"idxE", exprTy}, {"rhs", exprTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("idxE")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIndex), v("base"), v("idxE")), v("rhs")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepWriteIndexERace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"idxE", exprTy}, {"rhs", exprTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("rhs")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIndex), v("base"), v("idxE")), v("rhs")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		// Loop break/return/panic unwinding via StmtForRun and StepSeqBranch.
		{Name: StepSeqBranch, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"lbl", natTy}, {"s2", stmtTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtSeq), kernel.App(kConst(StmtBranch), v("lbl")), v("s2")), v("l"), v("g")),
				runCfg(kernel.App(kConst(StmtBranch), v("lbl")), v("l"), v("g")))
		})},
		{Name: StepForRunStep, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", optExprTy}, {"b", stmtTy}, {"cur", stmtTy}, {"cur'", stmtTy},
			{"l", locTy}, {"l'", locTy}, {"g", gTy}, {"g'", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(CanSeqLeftEq), v("cur"), kConst(BoolTrue)),
				step(v("p"), v("tid"), runCfg(v("cur"), v("l"), v("g")), runCfg(v("cur'"), v("l'"), v("g'"))),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtForRun), v("c"), v("b"), v("cur")), v("l"), v("g")),
				runCfg(kApps(kConst(StmtForRun), v("c"), v("b"), v("cur'")), v("l'"), v("g'"))))
		})},
		{Name: StepForRunUB, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", optExprTy}, {"b", stmtTy}, {"cur", stmtTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				step(v("p"), v("tid"), runCfg(v("cur"), v("l"), v("g")), kConst(ConfigUB)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtForRun), v("c"), v("b"), v("cur")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepForRunSkip, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", optExprTy}, {"b", stmtTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtForRun), v("c"), v("b"), kConst(StmtSkip)), v("l"), v("g")),
				runCfg(kApps(kConst(StmtFor), v("c"), v("b")), v("l"), v("g")))
		})},
		{Name: StepForRunBreak, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", optExprTy}, {"b", stmtTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtForRun), v("c"), v("b"), kernel.App(kConst(StmtBranch), kConst(NatZero))), v("l"), v("g")),
				runCfg(kConst(StmtSkip), v("l"), v("g")))
		})},
		{Name: StepForRunReturn, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", optExprTy}, {"b", stmtTy}, {"res", kList(exprTy)}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtForRun), v("c"), v("b"), kernel.App(kConst(StmtReturnRun), v("res"))), v("l"), v("g")),
				runCfg(kernel.App(kConst(StmtReturnRun), v("res")), v("l"), v("g")))
		})},
		{Name: StepForRunPanic, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", optExprTy}, {"b", stmtTy}, {"ve", exprTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtForRun), v("c"), v("b"), kernel.App(kConst(StmtPanicRun), v("ve"))), v("l"), v("g")),
				runCfg(kernel.App(kConst(StmtPanicRun), v("ve")), v("l"), v("g")))
		})},
		// make(chan T, cap) allocation.
		{Name: StepMakeChan, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"elemTy", tyTy}, {"cap", natTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"cs'", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			emptyVC := kNil(kProd(natTy, natTy))
			newCh := kApps(kConst(ChanStateMk), v("cap"), kConst(BoolFalse), kNil(chEntryTy), emptyVC)
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(ChanWriteEq), v("cs"), v("na"), newCh, v("cs'")),
				kApps(kConst(HeapWriteEq), v("lh"), v("dst"), kernel.App(kConst(ValChan), v("na")), v("lh'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), v("dst"), v("dstTy")), kApps(kConst(ExprMakeChan), v("elemTy"), v("cap"))),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs'"), v("av"), v("ps"), kernel.App(kConst(NatSucc), v("na")), v("obs")))))
		})},
		// 2-value channel receive: v, ok := <-ch.
		{Name: StepChanRecvOk, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"valDst", natTy}, {"okDst", natTy}, {"chE", exprTy}, {"addr", natTy},
			{"cap", natTy}, {"closed", boolTy}, {"val", valTy}, {"msgVC", vcTy}, {"rest", kList(chEntryTy)}, {"closeVC", vcTy},
			{"lh", heapTy}, {"lh1", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"cs'", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				evalW(v("lh"), v("gh"), v("chE"), kSome(valTy, kernel.App(kConst(ValChan), v("addr")))),
				kApps(kConst(ChanLookupEq), v("cs"), v("addr"), kSome(chTy, kApps(kConst(ChanStateMk), v("cap"), v("closed"), kCons(chEntryTy, kPair(valTy, vcTy, v("val"), v("msgVC")), v("rest")), v("closeVC")))),
				kApps(kConst(VCJoinEq), v("vc"), v("msgVC"), v("vcJ")),
				kApps(kConst(VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(HeapWriteEq), v("lh"), v("valDst"), v("val"), v("lh1")),
				kApps(kConst(HeapWriteEq), v("lh1"), v("okDst"), kernel.App(kConst(ValBool), kConst(BoolTrue)), v("lh'")),
				kApps(kConst(ChanWriteEq), v("cs"), v("addr"), kApps(kConst(ChanStateMk), v("cap"), v("closed"), v("rest"), v("closeVC")), v("cs'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtRecvOk), v("valDst"), v("okDst"), v("chE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs'"), v("av"), v("ps"), v("na"), v("obs")))))
		})},
		{Name: StepChanRecvOkClosed, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"valDst", natTy}, {"okDst", natTy}, {"chE", exprTy}, {"addr", natTy},
			{"cap", natTy}, {"closeVC", vcTy},
			{"lh", heapTy}, {"lh1", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				evalW(v("lh"), v("gh"), v("chE"), kSome(valTy, kernel.App(kConst(ValChan), v("addr")))),
				kApps(kConst(ChanLookupEq), v("cs"), v("addr"), kSome(chTy, kApps(kConst(ChanStateMk), v("cap"), kConst(BoolTrue), kNil(chEntryTy), v("closeVC")))),
				kApps(kConst(VCJoinEq), v("vc"), v("closeVC"), v("vcJ")),
				kApps(kConst(VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(HeapWriteEq), v("lh"), v("valDst"), kConst(ValNil), v("lh1")),
				kApps(kConst(HeapWriteEq), v("lh1"), v("okDst"), kernel.App(kConst(ValBool), kConst(BoolFalse)), v("lh'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtRecvOk), v("valDst"), v("okDst"), v("chE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs")))))
		})},
		// Struct/mutex/slice allocation, len, and copy.
		{Name: StepAllocStruct, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"stride", natTy}, {"na'", natTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NatAddEq), v("na"), v("stride"), v("na'")),
				kApps(kConst(HeapWriteEq), v("lh"), v("dst"), kernel.App(kConst(ValPtr), v("na")), v("lh'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAllocStruct), v("dst"), v("stride")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na'"), v("obs")))))
		})},
		{Name: StepInitMutex, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"field", natTy}, {"bAddr", natTy}, {"addr", natTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"ms'", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psB", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			emptyVC := kNil(kProd(natTy, natTy))
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")),
				evalW(v("lh"), v("gh"), v("base"), kSome(valTy, kernel.App(kConst(ValPtr), v("bAddr")))),
				kApps(kConst(NatAddEq), v("bAddr"), v("field"), v("addr")),
				kApps(kConst(HeapWriteEq), v("gh"), v("addr"), kernel.App(kConst(ValMutex), v("addr")), v("gh'")),
				kApps(kConst(MutexWriteEq), v("ms"), v("addr"), kernel.App(kConst(MutexUnlocked), emptyVC), v("ms'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtInitMutex), v("base"), v("field")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms'"), v("cs"), v("av"), v("psB"), v("na"), v("obs")))))
		})},
		{Name: StepMakeSlice, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"lenE", exprTy}, {"elemTy", tyTy},
			{"bv", kConst(BitVecType)}, {"s", boolTy}, {"len", natTy}, {"lenBV", kConst(BitVecType)}, {"zv", valTy}, {"na'", natTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"gh1", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psL", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			base := kernel.App(kConst(NatSucc), v("na"))
			nonNeg := kApps(kConst(BoolOr), kernel.App(kConst(BoolNot), v("s")), kernel.App(kConst(BoolNot), kernel.App(kConst(BitsSign), kernel.App(kConst(BitVecBits), v("bv")))))
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("lenE"), v("psL")),
				evalW(v("lh"), v("gh"), v("lenE"), kSome(valTy, kApps(kConst(ValInt), v("bv"), v("s")))),
				kEq(lOne, boolTy, nonNeg, kConst(BoolTrue)),
				kApps(kConst(BVToNatEq), v("bv"), v("len")),
				kApps(kConst(NatToBVEq), kConst(BitWidthW64), v("len"), v("lenBV")),
				kApps(kConst(ZeroValEq), v("elemTy"), v("zv")),
				kApps(kConst(HeapWriteEq), v("gh"), v("na"), kApps(kConst(ValInt), v("lenBV"), kConst(BoolTrue)), v("gh1")),
				kApps(kConst(InitSliceHeapEq), v("gh1"), base, v("len"), v("zv"), v("gh'")),
				kApps(kConst(NatAddEq), base, v("len"), v("na'")),
				kApps(kConst(HeapWriteEq), v("lh"), v("dst"), kernel.App(kConst(ValPtr), base), v("lh'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtMakeSlice), v("dst"), v("lenE"), v("elemTy")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms"), v("cs"), v("av"), v("psL"), v("na'"), v("obs")))))
		})},
		{Name: StepLen, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"sliceE", exprTy}, {"basePrev", natTy}, {"val", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psS", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("sliceE"), v("psS")),
				evalW(v("lh"), v("gh"), v("sliceE"), kSome(valTy, kernel.App(kConst(ValPtr), kernel.App(kConst(NatSucc), v("basePrev"))))),
				kApps(kConst(HeapLookupEq), v("gh"), v("basePrev"), kSome(valTy, v("val"))),
				kApps(kConst(HeapWriteEq), v("lh"), v("dst"), v("val"), v("lh'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtLen), v("dst"), v("sliceE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("psS"), v("na"), v("obs")))))
		})},
		{Name: StepLenNil, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"sliceE", exprTy}, {"zeroBV", kConst(BitVecType)},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psS", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("sliceE"), v("psS")),
				evalW(v("lh"), v("gh"), v("sliceE"), kSome(valTy, kConst(ValNil))),
				kApps(kConst(NatToBVEq), kConst(BitWidthW64), kConst(NatZero), v("zeroBV")),
				kApps(kConst(HeapWriteEq), v("lh"), v("dst"), kApps(kConst(ValInt), v("zeroBV"), kConst(BoolTrue)), v("lh'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtLen), v("dst"), v("sliceE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("psS"), v("na"), v("obs")))))
		})},
		{Name: StepCopy, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dstE", exprTy}, {"srcE", exprTy},
			{"dstPrev", natTy}, {"srcPrev", natTy}, {"dbv", kConst(BitVecType)}, {"dsgn", boolTy}, {"sbv", kConst(BitVecType)}, {"ssgn", boolTy},
			{"dlen", natTy}, {"slen", natTy}, {"n", natTy}, {"tm", natTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy},
			{"ps", accListTy}, {"psD", accListTy}, {"psS", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			dstBase := kernel.App(kConst(NatSucc), v("dstPrev"))
			srcBase := kernel.App(kConst(NatSucc), v("srcPrev"))
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("dstE"), v("psD")),
				kApps(kConst(NoExprGlobalRace), v("psD"), v("vc'"), v("tid"), v("srcE"), v("psS")),
				evalW(v("lh"), v("gh"), v("dstE"), kSome(valTy, kernel.App(kConst(ValPtr), dstBase))),
				evalW(v("lh"), v("gh"), v("srcE"), kSome(valTy, kernel.App(kConst(ValPtr), srcBase))),
				kApps(kConst(HeapLookupEq), v("gh"), v("dstPrev"), kSome(valTy, kApps(kConst(ValInt), v("dbv"), v("dsgn")))),
				kApps(kConst(HeapLookupEq), v("gh"), v("srcPrev"), kSome(valTy, kApps(kConst(ValInt), v("sbv"), v("ssgn")))),
				kApps(kConst(BVToNatEq), v("dbv"), v("dlen")),
				kApps(kConst(BVToNatEq), v("sbv"), v("slen")),
				kApps(kConst(NatMinEq), v("dlen"), v("slen"), v("n")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				kApps(kConst(NoCopySliceRace), v("psS"), v("vc'"), v("tid"), v("tm"), dstBase, srcBase, kConst(NatZero), v("n"), v("ps'")),
				kApps(kConst(CopySliceHeapEq), v("gh"), dstBase, srcBase, v("n"), v("gh'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtCopy), v("dstE"), v("srcE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))))
		})},
		// Heap-field SC atomics: m.count.Load() and m.count.Add(delta).
		{Name: StepAtomicLoadPtr, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"base", exprTy}, {"field", natTy},
			{"bAddr", natTy}, {"addr", natTy}, {"val", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"avc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psB", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccAtomicRead), v("tm"))
			return arrows([]kernel.Term{
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc"), v("tid"), v("base"), v("psB")),
				evalW(v("lh"), v("gh"), v("base"), kSome(valTy, kernel.App(kConst(ValPtr), v("bAddr")))),
				kApps(kConst(NatAddEq), v("bAddr"), v("field"), v("addr")),
				kApps(kConst(HeapLookupEq), v("gh"), v("addr"), kSome(valTy, v("val"))),
				kApps(kConst(HeapWriteEq), v("lh"), v("dst"), v("val"), v("lh'")),
				kApps(kConst(VCMapGetEq), v("av"), v("addr"), v("avc")),
				kApps(kConst(VCJoinEq), v("vc"), v("avc"), v("vcJ")),
				kApps(kConst(VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(v("psB"), v("vc'"), acc, kConst(BoolFalse)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAtomicLoadPtr), v("dst"), v("base"), v("field")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), kCons(accTy, acc, v("psB")), v("na"), v("obs")))))
		})},
		{Name: StepAtomicLoadPtrRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"base", exprTy}, {"field", natTy},
			{"bAddr", natTy}, {"addr", natTy}, {"avc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccAtomicRead), v("tm"))
			return arrows([]kernel.Term{
				evalW(kernel.App(kConst(LocalLocals), v("l")), kernel.App(kConst(GlobalHeap), v("g")), v("base"), kSome(valTy, kernel.App(kConst(ValPtr), v("bAddr")))),
				kApps(kConst(NatAddEq), v("bAddr"), v("field"), v("addr")),
				kApps(kConst(VCMapGetEq), kernel.App(kConst(GlobalAtomicVC), v("g")), v("addr"), v("avc")),
				kApps(kConst(VCJoinEq), kernel.App(kConst(LocalVC), v("l")), v("avc"), v("vcJ")),
				kApps(kConst(VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(kernel.App(kConst(GlobalPending), v("g")), v("vc'"), acc, kConst(BoolTrue)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAtomicLoadPtr), v("dst"), v("base"), v("field")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepAtomicLoadPtrBRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"base", exprTy}, {"field", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("base")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAtomicLoadPtr), v("dst"), v("base"), v("field")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepAtomicAddPtr, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"base", exprTy}, {"field", natTy}, {"de", exprTy},
			{"bAddr", natTy}, {"addr", natTy}, {"oldV", valTy}, {"dV", valTy}, {"newV", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"oldAvc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"av'", vcMapTy}, {"ps", accListTy}, {"psB", accListTy}, {"psD", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccAtomicWrite), v("tm"))
			return arrows([]kernel.Term{
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc"), v("tid"), v("base"), v("psB")),
				kApps(kConst(NoExprGlobalRace), v("psB"), v("vc"), v("tid"), v("de"), v("psD")),
				evalW(v("lh"), v("gh"), v("base"), kSome(valTy, kernel.App(kConst(ValPtr), v("bAddr")))),
				kApps(kConst(NatAddEq), v("bAddr"), v("field"), v("addr")),
				kApps(kConst(HeapLookupEq), v("gh"), v("addr"), kSome(valTy, v("oldV"))),
				evalW(v("lh"), v("gh"), v("de"), kSome(valTy, v("dV"))),
				kApps(kConst(EvalBinOpEq), kConst(BinOpAdd), v("oldV"), v("dV"), kSome(valTy, v("newV"))),
				kApps(kConst(HeapWriteEq), v("lh"), v("dst"), v("newV"), v("lh'")),
				kApps(kConst(HeapWriteEq), v("gh"), v("addr"), v("newV"), v("gh'")),
				kApps(kConst(VCMapGetEq), v("av"), v("addr"), v("oldAvc")),
				kApps(kConst(VCJoinEq), v("vc"), v("oldAvc"), v("vcJ")),
				kApps(kConst(VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(v("psD"), v("vc'"), acc, kConst(BoolFalse)),
				kApps(kConst(VCMapSetEq), v("av"), v("addr"), v("vc'"), v("av'")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAtomicAddPtr), v("dst"), v("base"), v("field"), v("de")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms"), v("cs"), v("av'"), kCons(accTy, acc, v("psD")), v("na"), v("obs")))))
		})},
		{Name: StepAtomicAddPtrRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"base", exprTy}, {"field", natTy}, {"de", exprTy},
			{"bAddr", natTy}, {"addr", natTy}, {"oldAvc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(AccAtomicWrite), v("tm"))
			return arrows([]kernel.Term{
				evalW(kernel.App(kConst(LocalLocals), v("l")), kernel.App(kConst(GlobalHeap), v("g")), v("base"), kSome(valTy, kernel.App(kConst(ValPtr), v("bAddr")))),
				kApps(kConst(NatAddEq), v("bAddr"), v("field"), v("addr")),
				kApps(kConst(VCMapGetEq), kernel.App(kConst(GlobalAtomicVC), v("g")), v("addr"), v("oldAvc")),
				kApps(kConst(VCJoinEq), kernel.App(kConst(LocalVC), v("l")), v("oldAvc"), v("vcJ")),
				kApps(kConst(VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(kernel.App(kConst(GlobalPending), v("g")), v("vc'"), acc, kConst(BoolTrue)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAtomicAddPtr), v("dst"), v("base"), v("field"), v("de")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepAtomicAddPtrBRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"base", exprTy}, {"field", natTy}, {"de", exprTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("base")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAtomicAddPtr), v("dst"), v("base"), v("field"), v("de")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepAtomicAddPtrDRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"base", exprTy}, {"field", natTy}, {"de", exprTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("de")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtAtomicAddPtr), v("dst"), v("base"), v("field"), v("de")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		// Fix round 1: missing *Race, negative slice length panic, nil copy, and copy element race rules.
		{Name: StepInitMutexBRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"field", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("base")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtInitMutex), v("base"), v("field")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepMakeSliceNegPanic, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"lenE", exprTy}, {"elemTy", tyTy}, {"bv", kConst(BitVecType)},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psL", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("lenE"), v("psL")),
				evalW(v("lh"), v("gh"), v("lenE"), kSome(valTy, kApps(kConst(ValInt), v("bv"), kConst(BoolTrue)))),
				kEq(lOne, boolTy, kernel.App(kConst(BitsSign), kernel.App(kConst(BitVecBits), v("bv"))), kConst(BoolTrue)),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtMakeSlice), v("dst"), v("lenE"), v("elemTy")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kernel.App(kConst(StmtPanic), kernel.App(kConst(ExprLit), kernel.App(kConst(LitString), kConst(NatZero)))),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("psL"), v("na"), v("obs")))))
		})},
		{Name: StepMakeSliceLRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"lenE", exprTy}, {"elemTy", tyTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("lenE")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtMakeSlice), v("dst"), v("lenE"), v("elemTy")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepLenRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"sliceE", exprTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("sliceE")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtLen), v("dst"), v("sliceE")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepCopyNilDst, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dstE", exprTy}, {"srcE", exprTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psD", accListTy}, {"psS", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("dstE"), v("psD")),
				kApps(kConst(NoExprGlobalRace), v("psD"), v("vc'"), v("tid"), v("srcE"), v("psS")),
				evalW(v("lh"), v("gh"), v("dstE"), kSome(valTy, kConst(ValNil))),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtCopy), v("dstE"), v("srcE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("psS"), v("na"), v("obs")))))
		})},
		{Name: StepCopyNilSrc, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dstE", exprTy}, {"srcE", exprTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psD", accListTy}, {"psS", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("dstE"), v("psD")),
				kApps(kConst(NoExprGlobalRace), v("psD"), v("vc'"), v("tid"), v("srcE"), v("psS")),
				evalW(v("lh"), v("gh"), v("srcE"), kSome(valTy, kConst(ValNil))),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtCopy), v("dstE"), v("srcE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				runCfg(kConst(StmtSkip),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("psS"), v("na"), v("obs")))))
		})},
		{Name: StepCopyDRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dstE", exprTy}, {"srcE", exprTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("dstE")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtCopy), v("dstE"), v("srcE")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepCopySRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dstE", exprTy}, {"srcE", exprTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				kApps(kConst(HasExprGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("srcE")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtCopy), v("dstE"), v("srcE")), v("l"), v("g")),
				kConst(ConfigUB)))
		})},
		{Name: StepCopyElemRace, Type: forall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dstE", exprTy}, {"srcE", exprTy},
			{"dstPrev", natTy}, {"srcPrev", natTy}, {"dbv", kConst(BitVecType)}, {"dsgn", boolTy}, {"sbv", kConst(BitVecType)}, {"ssgn", boolTy},
			{"dlen", natTy}, {"slen", natTy}, {"n", natTy}, {"tm", natTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy},
			{"ps", accListTy}, {"psD", accListTy}, {"psS", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			dstBase := kernel.App(kConst(NatSucc), v("dstPrev"))
			srcBase := kernel.App(kConst(NatSucc), v("srcPrev"))
			return arrows([]kernel.Term{
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("dstE"), v("psD")),
				kApps(kConst(NoExprGlobalRace), v("psD"), v("vc'"), v("tid"), v("srcE"), v("psS")),
				evalW(v("lh"), v("gh"), v("dstE"), kSome(valTy, kernel.App(kConst(ValPtr), dstBase))),
				evalW(v("lh"), v("gh"), v("srcE"), kSome(valTy, kernel.App(kConst(ValPtr), srcBase))),
				kApps(kConst(HeapLookupEq), v("gh"), v("dstPrev"), kSome(valTy, kApps(kConst(ValInt), v("dbv"), v("dsgn")))),
				kApps(kConst(HeapLookupEq), v("gh"), v("srcPrev"), kSome(valTy, kApps(kConst(ValInt), v("sbv"), v("ssgn")))),
				kApps(kConst(BVToNatEq), v("dbv"), v("dlen")),
				kApps(kConst(BVToNatEq), v("sbv"), v("slen")),
				kApps(kConst(NatMinEq), v("dlen"), v("slen"), v("n")),
				kApps(kConst(VCGetEq), v("vc'"), v("tid"), v("tm")),
				kApps(kConst(HasCopySliceRace), v("psS"), v("vc'"), v("tid"), v("tm"), dstBase, srcBase, kConst(NatZero), v("n")),
			}, step(v("p"), v("tid"),
				runCfg(kApps(kConst(StmtCopy), v("dstE"), v("srcE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				kConst(ConfigUB)))
		})},
	}

	if err := env.AddInductive(kernel.InductiveDecl{
		Name:  Step,
		Type:  kArrows(progTy, natTy, cfgTy, cfgTy, tProp),
		Ctors: stepCtors,
	}); err != nil {
		return err
	}

	// SendMatch / RecvMatch predicates for unbuffered rendezvous (Fix #6b).
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: SendMatch,
		Type: kArrows(stmtTy, exprTy, exprTy, stmtTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: SendMatchStmt, Type: forall([]bnd{{"ch", exprTy}, {"v", exprTy}}, func(v func(string) kernel.Term) kernel.Term {
				return kApps(kConst(SendMatch), kApps(kConst(StmtSend), v("ch"), v("v")), v("ch"), v("v"), kConst(StmtSkip))
			})},
			{Name: SendMatchSeq, Type: forall([]bnd{{"ch", exprTy}, {"v", exprTy}, {"rest", stmtTy}}, func(v func(string) kernel.Term) kernel.Term {
				return kApps(kConst(SendMatch), kApps(kConst(StmtSeq), kApps(kConst(StmtSend), v("ch"), v("v")), v("rest")), v("ch"), v("v"), v("rest"))
			})},
			{Name: SendMatchSel, Type: forall([]bnd{{"ch", exprTy}, {"v", exprTy}, {"body", stmtTy}, {"arms", kList(armTy)}}, func(v func(string) kernel.Term) kernel.Term {
				return arrows([]kernel.Term{
					kApps(kConst(ListIn), armTy, kPair(commTy, stmtTy, kApps(kConst(CommSend), v("ch"), v("v")), v("body")), v("arms")),
				}, kApps(kConst(SendMatch), kernel.App(kConst(StmtSelect), v("arms")), v("ch"), v("v"), v("body")))
			})},
		},
	}); err != nil {
		return err
	}
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: RecvMatch,
		Type: kArrows(stmtTy, exprTy, natTy, stmtTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: RecvMatchStmt, Type: forall([]bnd{{"ch", exprTy}, {"dst", natTy}, {"dstTy", tyTy}}, func(v func(string) kernel.Term) kernel.Term {
				return kApps(kConst(RecvMatch), kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), v("dst"), v("dstTy")), kernel.App(kConst(ExprRecv), v("ch"))), v("ch"), v("dst"), kConst(StmtSkip))
			})},
			{Name: RecvMatchSeq, Type: forall([]bnd{{"ch", exprTy}, {"dst", natTy}, {"dstTy", tyTy}, {"rest", stmtTy}}, func(v func(string) kernel.Term) kernel.Term {
				return kApps(kConst(RecvMatch), kApps(kConst(StmtSeq), kApps(kConst(StmtAssign), kApps(kConst(ExprIdent), v("dst"), v("dstTy")), kernel.App(kConst(ExprRecv), v("ch"))), v("rest")), v("ch"), v("dst"), v("rest"))
			})},
			{Name: RecvMatchSel, Type: forall([]bnd{{"ch", exprTy}, {"dst", natTy}, {"body", stmtTy}, {"arms", kList(armTy)}}, func(v func(string) kernel.Term) kernel.Term {
				return arrows([]kernel.Term{
					kApps(kConst(ListIn), armTy, kPair(commTy, stmtTy, kApps(kConst(CommRecv), v("ch"), v("dst")), v("body")), v("arms")),
				}, kApps(kConst(RecvMatch), kernel.App(kConst(StmtSelect), v("arms")), v("ch"), v("dst"), v("body")))
			})},
		},
	}); err != nil {
		return err
	}

	// Contextual spawn match predicate for SysStep.spawn / SysStep.spawnRace.
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: GoMatch,
		Type: kArrows(stmtTy, natTy, kList(exprTy), stmtTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: GoMatchStmt, Type: forall([]bnd{{"fid", natTy}, {"args", kList(exprTy)}}, func(v func(string) kernel.Term) kernel.Term {
				return kApps(kConst(GoMatch), kApps(kConst(StmtGo), v("fid"), v("args")), v("fid"), v("args"), kConst(StmtSkip))
			})},
			{Name: GoMatchSeq, Type: forall([]bnd{{"s1", stmtTy}, {"s1'", stmtTy}, {"s2", stmtTy}, {"fid", natTy}, {"args", kList(exprTy)}}, func(v func(string) kernel.Term) kernel.Term {
				return arrows([]kernel.Term{
					kApps(kConst(GoMatch), v("s1"), v("fid"), v("args"), v("s1'")),
				}, kApps(kConst(GoMatch), kApps(kConst(StmtSeq), v("s1"), v("s2")), v("fid"), v("args"), kApps(kConst(StmtSeq), v("s1'"), v("s2"))))
			})},
			{Name: GoMatchCallRun, Type: forall([]bnd{{"dsts", kList(natTy)}, {"b", stmtTy}, {"b'", stmtTy}, {"fid", natTy}, {"args", kList(exprTy)}}, func(v func(string) kernel.Term) kernel.Term {
				return arrows([]kernel.Term{
					kApps(kConst(GoMatch), v("b"), v("fid"), v("args"), v("b'")),
				}, kApps(kConst(GoMatch), kApps(kConst(StmtCallRun), v("dsts"), v("b")), v("fid"), v("args"), kApps(kConst(StmtCallRun), v("dsts"), v("b'"))))
			})},
			{Name: GoMatchForRun, Type: forall([]bnd{{"c", kOpt(exprTy)}, {"b", stmtTy}, {"cur", stmtTy}, {"cur'", stmtTy}, {"fid", natTy}, {"args", kList(exprTy)}}, func(v func(string) kernel.Term) kernel.Term {
				return arrows([]kernel.Term{
					kApps(kConst(GoMatch), v("cur"), v("fid"), v("args"), v("cur'")),
				}, kApps(kConst(GoMatch), kApps(kConst(StmtForRun), v("c"), v("b"), v("cur")), v("fid"), v("args"), kApps(kConst(StmtForRun), v("c"), v("b"), v("cur'"))))
			})},
		},
	}); err != nil {
		return err
	}

	// CoreGo.SysStep : Program -> SysConfig -> SysConfig -> Prop (Fixes #1, #6b, #10).
	sysRun := func(ts, g kernel.Term) kernel.Term {
		return kernel.App(kConst(SysConfigRunning), kApps(kConst(SysStateMk), ts, g))
	}
	split := func(before, th, after kernel.Term) kernel.Term {
		return kApps(kConst(ListAppend), thTy, before, kCons(thTy, th, after))
	}
	mkTh := func(tid, s, l kernel.Term) kernel.Term {
		return kApps(kConst(ThreadStateMk), tid, s, l)
	}

	sysCtors := []kernel.CtorDecl{
		{Name: SysStepThread, Type: forall([]bnd{
			{"p", progTy}, {"before", kList(thTy)}, {"after", kList(thTy)},
			{"tid", natTy}, {"s", stmtTy}, {"s'", stmtTy}, {"l", locTy}, {"l'", locTy}, {"g", gTy}, {"g'", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				step(v("p"), v("tid"), runCfg(v("s"), v("l"), v("g")), runCfg(v("s'"), v("l'"), v("g'"))),
			}, kApps(kConst(SysStep), v("p"),
				sysRun(split(v("before"), mkTh(v("tid"), v("s"), v("l")), v("after")), v("g")),
				sysRun(split(v("before"), mkTh(v("tid"), v("s'"), v("l'")), v("after")), v("g'"))))
		})},
		{Name: SysStepUB, Type: forall([]bnd{
			{"p", progTy}, {"before", kList(thTy)}, {"after", kList(thTy)},
			{"tid", natTy}, {"s", stmtTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				step(v("p"), v("tid"), runCfg(v("s"), v("l"), v("g")), kConst(ConfigUB)),
			}, kApps(kConst(SysStep), v("p"),
				sysRun(split(v("before"), mkTh(v("tid"), v("s"), v("l")), v("after")), v("g")),
				kConst(SysConfigUB)))
		})},
		// Fix #6b: unbuffered channel rendezvous (cap == 0, closed == false) with HB sync!
		{Name: SysStepRendezvous, Type: forall([]bnd{
			{"p", progTy}, {"t1", natTy}, {"s1", stmtTy}, {"s1'", stmtTy}, {"chE1", exprTy}, {"vE", exprTy},
			{"lh1", heapTy}, {"ds1", deferListTy}, {"pan1", panicTy}, {"vc1", vcTy}, {"fs1", frameListTy},
			{"t2", natTy}, {"s2", stmtTy}, {"s2'", stmtTy}, {"chE2", exprTy}, {"dst", natTy},
			{"lh2", heapTy}, {"lh2'", heapTy}, {"ds2", deferListTy}, {"pan2", panicTy}, {"vc2", vcTy}, {"fs2", frameListTy},
			{"addr", natTy}, {"val", valTy}, {"closeVC", vcTy}, {"rest", kList(thTy)}, {"g", gTy},
			{"vc1t", vcTy}, {"vc2t", vcTy}, {"syncVC", vcTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			th1 := mkTh(v("t1"), v("s1"), mkLoc(v("lh1"), v("ds1"), v("pan1"), v("vc1"), v("fs1")))
			th2 := mkTh(v("t2"), v("s2"), mkLoc(v("lh2"), v("ds2"), v("pan2"), v("vc2"), v("fs2")))
			th1Next := mkTh(v("t1"), v("s1'"), mkLoc(v("lh1"), v("ds1"), v("pan1"), v("syncVC"), v("fs1")))
			th2Next := mkTh(v("t2"), v("s2'"), mkLoc(v("lh2'"), v("ds2"), v("pan2"), v("syncVC"), v("fs2")))
			return arrows([]kernel.Term{
				kApps(kConst(SendMatch), v("s1"), v("chE1"), v("vE"), v("s1'")),
				kApps(kConst(RecvMatch), v("s2"), v("chE2"), v("dst"), v("s2'")),
				kApps(kConst(NotTidEq), v("t1"), v("t2"), kConst(BoolTrue)),
				evalW(v("lh1"), kernel.App(kConst(GlobalHeap), v("g")), v("chE1"), kSome(valTy, kernel.App(kConst(ValChan), v("addr")))),
				evalW(v("lh2"), kernel.App(kConst(GlobalHeap), v("g")), v("chE2"), kSome(valTy, kernel.App(kConst(ValChan), v("addr")))),
				evalW(v("lh1"), kernel.App(kConst(GlobalHeap), v("g")), v("vE"), kSome(valTy, v("val"))),
				kApps(kConst(ChanLookupEq), kernel.App(kConst(GlobalChans), v("g")), v("addr"), kSome(chTy, kApps(kConst(ChanStateMk), kConst(NatZero), kConst(BoolFalse), kNil(chEntryTy), v("closeVC")))),
				kApps(kConst(HeapWriteEq), v("lh2"), v("dst"), v("val"), v("lh2'")),
				kApps(kConst(VCTickEq), v("vc1"), v("t1"), v("vc1t")),
				kApps(kConst(VCTickEq), v("vc2"), v("t2"), v("vc2t")),
				kApps(kConst(VCJoinEq), v("vc1t"), v("vc2t"), v("syncVC")),
			}, kApps(kConst(SysStep), v("p"),
				sysRun(kCons(thTy, th1, kCons(thTy, th2, v("rest"))), v("g")),
				sysRun(kCons(thTy, th1Next, kCons(thTy, th2Next, v("rest"))), v("g"))))
		})},
		// Fix #1 & #10 (+ Task 13C): SysStepSpawn matches GoMatch contextually, resolves
		// funcId in prog, checks fresh newTid, checks NoExprListGlobalRace updating ps',
		// initializes newL with bound args/empty defers/PanicNone/childVC, works for ANY thread!
		{Name: SysStepSpawn, Type: forall([]bnd{
			{"p", progTy}, {"before", kList(thTy)}, {"after", kList(thTy)},
			{"tid", natTy}, {"newTid", natTy}, {"funcId", natTy}, {"argEs", kList(exprTy)}, {"argVs", kList(valTy)},
			{"fn", funcTy}, {"newH", heapTy},
			{"s", stmtTy}, {"s'", stmtTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"childVC", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			g := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
			gNext := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))
			parent := mkTh(v("tid"), v("s"), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")))
			allBefore := split(v("before"), parent, v("after"))
			parentNext := mkTh(v("tid"), v("s'"), mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")))
			child := mkTh(v("newTid"), kernel.App(kConst(FuncBody), v("fn")), mkLoc(v("newH"), kNil(deferTy), kConst(PanicNone), v("childVC"), kNil(frameTy)))
			return arrows([]kernel.Term{
				kApps(kConst(GoMatch), v("s"), v("funcId"), v("argEs"), v("s'")),
				kApps(kConst(FuncLookupEq), v("p"), v("funcId"), kSome(funcTy, v("fn"))),
				evalLW(v("lh"), v("gh"), v("argEs"), kSome(kList(valTy), v("argVs"))),
				kApps(kConst(TidInEq), v("newTid"), allBefore, kConst(BoolFalse)),
				kApps(kConst(BindParamsEq), kNil(kProd(natTy, valTy)), kernel.App(kConst(FuncParams), v("fn")), v("argVs"), v("newH")),
				kApps(kConst(VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(NoExprListGlobalRace), v("ps"), v("vc'"), v("tid"), v("argEs"), v("ps'")),
				kApps(kConst(VCTickEq), v("vc'"), v("newTid"), v("childVC")),
			}, kApps(kConst(SysStep), v("p"),
				sysRun(allBefore, g),
				sysRun(split(v("before"), parentNext, kCons(thTy, child, v("after"))), gNext)))
		})},
		// Task 13C: data race while evaluating go-statement arguments steps to SysConfig.ub.
		{Name: SysStepSpawnRace, Type: forall([]bnd{
			{"p", progTy}, {"before", kList(thTy)}, {"after", kList(thTy)},
			{"tid", natTy}, {"s", stmtTy}, {"s'", stmtTy}, {"funcId", natTy}, {"argEs", kList(exprTy)},
			{"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			parent := mkTh(v("tid"), v("s"), v("l"))
			return arrows([]kernel.Term{
				kApps(kConst(GoMatch), v("s"), v("funcId"), v("argEs"), v("s'")),
				kApps(kConst(HasExprListGlobalRace), kernel.App(kConst(GlobalPending), v("g")), kernel.App(kConst(LocalVC), v("l")), v("tid"), v("argEs")),
			}, kApps(kConst(SysStep), v("p"),
				sysRun(split(v("before"), parent, v("after")), v("g")),
				kConst(SysConfigUB)))
		})},
		// Fix #10: SysStepDoneSkip, SysStepDoneReturned, SysStepPanicked work for ANY thread!
		{Name: SysStepDoneSkip, Type: forall([]bnd{
			{"p", progTy}, {"before", kList(thTy)}, {"after", kList(thTy)},
			{"tid", natTy}, {"lh", heapTy}, {"vc", vcTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return kApps(kConst(SysStep), v("p"),
				sysRun(split(v("before"), mkTh(v("tid"), kConst(StmtSkip), mkLoc(v("lh"), kNil(deferTy), kConst(PanicNone), v("vc"), kNil(frameTy))), v("after")), v("g")),
				sysRun(kApps(kConst(ListAppend), thTy, v("before"), v("after")), v("g")))
		})},
		{Name: SysStepDoneReturned, Type: forall([]bnd{
			{"p", progTy}, {"before", kList(thTy)}, {"after", kList(thTy)},
			{"tid", natTy}, {"s", stmtTy}, {"l", locTy}, {"rv", valTy}, {"g", gTy}, {"g'", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				step(v("p"), v("tid"), runCfg(v("s"), v("l"), v("g")), kApps(kConst(ConfigReturned), v("rv"), v("g'"))),
			}, kApps(kConst(SysStep), v("p"),
				sysRun(split(v("before"), mkTh(v("tid"), v("s"), v("l")), v("after")), v("g")),
				sysRun(kApps(kConst(ListAppend), thTy, v("before"), v("after")), v("g'"))))
		})},
		{Name: SysStepPanicked, Type: forall([]bnd{
			{"p", progTy}, {"before", kList(thTy)}, {"after", kList(thTy)},
			{"tid", natTy}, {"s", stmtTy}, {"l", locTy}, {"pv", valTy}, {"g", gTy}, {"g'", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return arrows([]kernel.Term{
				step(v("p"), v("tid"), runCfg(v("s"), v("l"), v("g")), kApps(kConst(ConfigPanicked), v("pv"), v("g'"))),
			}, kApps(kConst(SysStep), v("p"),
				sysRun(split(v("before"), mkTh(v("tid"), v("s"), v("l")), v("after")), v("g")),
				kApps(kConst(SysConfigPanicked), v("pv"), v("g'"))))
		})},
		{Name: SysStepTerminate, Type: forall([]bnd{
			{"p", progTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) kernel.Term {
			return kApps(kConst(SysStep), v("p"), sysRun(kNil(thTy), v("g")), kernel.App(kConst(SysConfigTerminated), v("g")))
		})},
	}
	return env.AddInductive(kernel.InductiveDecl{
		Name:  SysStep,
		Type:  kArrows(progTy, sysCfgTy, sysCfgTy, tProp),
		Ctors: sysCtors,
	})
}

// EmbedProgram embeds a lowered *coreir.Program as a closed kernel term of
// type CoreGo.Program. Global symbols, local variables, functions, and string
// literals are assigned deterministic sorted Nat IDs. Global identifiers lower
// to CoreGo.Expr.global and local identifiers to CoreGo.Expr.ident.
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
		prog:    prog,
		syms:    make(map[string]int),
		globals: make(map[string]bool),
		layouts: make(map[string]structLayout),
	}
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
		sym := firstNonEmpty(g.Sym, g.Name, k)
		e.intern(sym)
		e.globals[sym] = true
		if g.Sym == "" && k != "" {
			e.globals[k] = true
		}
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
		e.locals = make(map[string]bool, len(fn.Params)+len(fn.Locals)+len(fn.ClosureVars)+1)
		e.localTypes = make(map[string]coreir.Type, len(fn.Params)+len(fn.Locals)+len(fn.ClosureVars)+1)
		e.anfNext = 0

		params := make([]kernel.Term, 0, len(fn.Params)+len(fn.ClosureVars)+1)
		if fn.IsMethod && fn.RecvName != "" && (len(fn.Params) == 0 || fn.Params[0].Name != fn.RecvName) {
			params = append(params, kNat(e.intern(fn.RecvName)))
			e.locals[fn.RecvName] = true
			if rt, ok := e.typeFromSym(fn.Recv); ok {
				e.localTypes[fn.RecvName] = rt
			}
		}
		for _, p := range fn.Params {
			params = append(params, kNat(e.intern(p.Name)))
			if p.Name != "" {
				e.locals[p.Name] = true
				e.localTypes[p.Name] = p.Type
			}
		}
		if fn.IsClosure {
			for _, cv := range fn.ClosureVars {
				params = append(params, kNat(e.intern(cv.Name)))
				if cv.Name != "" {
					e.locals[cv.Name] = true
					e.localTypes[cv.Name] = cv.Type
				}
			}
		} else {
			for _, cv := range fn.ClosureVars {
				if cv.Name != "" {
					e.locals[cv.Name] = true
					e.localTypes[cv.Name] = cv.Type
				}
			}
		}
		locals := make([]kernel.Term, len(fn.Locals))
		for i, l := range fn.Locals {
			locals[i] = kNat(e.intern(l.Name))
			if l.Name != "" {
				e.locals[l.Name] = true
				e.localTypes[l.Name] = l.Type
			}
		}
		funcs = append(funcs, kApps(kConst(FuncMk),
			kNat(e.intern(firstNonEmpty(fn.Sym, fn.Name, k))),
			embedList(kConst(NatType), params),
			embedList(kConst(NatType), locals),
			kBool(fn.HasDefer),
			e.embedStmts(fn.Body),
		))
		e.locals = nil
		e.localTypes = nil
	}

	return kApps(kConst(ProgramMk),
		kNat(prog.PtrSize),
		embedList(kConst(GlobalType), globals),
		embedList(kConst(FuncType), funcs),
	), nil
}

type structLayout struct {
	fields  []coreir.Field
	offsets map[string]int
	stride  int
}

type embedder struct {
	prog       *coreir.Program
	syms       map[string]int
	globals    map[string]bool
	locals     map[string]bool
	localTypes map[string]coreir.Type
	layouts    map[string]structLayout
	next       int
	anfNext    int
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

func (e *embedder) freshTemp(ty coreir.Type) (name string, id int, ident kernel.Term) {
	for {
		name = fmt.Sprintf("__anf_%d", e.anfNext)
		e.anfNext++
		if !e.locals[name] && !e.globals[name] {
			break
		}
	}
	e.locals[name] = true
	if e.localTypes != nil {
		e.localTypes[name] = ty
	}
	id = e.intern(name)
	ident = kApps(kConst(ExprIdent), kNat(id), e.embedType(ty))
	return name, id, ident
}

func (e *embedder) freshDiscardID() int {
	var name string
	for {
		name = fmt.Sprintf("__discard_%d", e.anfNext)
		e.anfNext++
		if !e.locals[name] && !e.globals[name] {
			break
		}
	}
	e.locals[name] = true
	return e.intern(name)
}

func (e *embedder) typeFromSym(sym string) (coreir.Type, bool) {
	if sym == "" || e.prog == nil {
		return coreir.Type{}, false
	}
	if strings.HasPrefix(sym, "*") {
		elem, ok := e.typeFromSym(strings.TrimPrefix(sym, "*"))
		if !ok {
			return coreir.Type{}, false
		}
		return coreir.Type{Kind: coreir.TypePtr, Elem: &elem}, true
	}
	if t, ok := e.prog.Types[sym]; ok {
		return t, true
	}
	return coreir.Type{Kind: coreir.TypeNamed, Sym: sym}, true
}

func (e *embedder) resolveType(t coreir.Type) coreir.Type {
	cur := t
	for i := 0; i < 8; i++ {
		if cur.Kind == coreir.TypeNamed && cur.Sym != "" && e.prog != nil {
			if next, ok := e.prog.Types[cur.Sym]; ok && next.Kind != coreir.TypeInvalid {
				if next.Sym == "" {
					next.Sym = cur.Sym
				}
				cur = next
				continue
			}
		}
		break
	}
	return cur
}

func isAtomicTypeSym(sym string) bool {
	return strings.HasPrefix(sym, "sync/atomic.")
}

func isMutexType(t coreir.Type) bool {
	return t.Kind == coreir.TypeMutex || t.Sym == "sync.Mutex" || t.Sym == "internal/sync.Mutex"
}

func (e *embedder) isStructType(t coreir.Type) bool {
	r := e.resolveType(t)
	if isMutexType(r) || isAtomicTypeSym(r.Sym) {
		return false
	}
	return r.Kind == coreir.TypeStruct
}

func (e *embedder) structLayoutForType(t coreir.Type) (structLayout, bool) {
	cur := t
	for cur.Kind == coreir.TypePtr && cur.Elem != nil {
		cur = *cur.Elem
	}
	r := e.resolveType(cur)
	if r.Kind != coreir.TypeStruct || isMutexType(r) || isAtomicTypeSym(r.Sym) {
		return structLayout{}, false
	}
	if r.Sym != "" {
		if sl, ok := e.layouts[r.Sym]; ok {
			return sl, true
		}
	}
	offsets := make(map[string]int, len(r.Fields))
	for i, f := range r.Fields {
		if f.Name != "" && f.Name != "_" {
			offsets[f.Name] = i
		}
	}
	stride := len(r.Fields)
	if stride < 1 {
		stride = 1
	}
	sl := structLayout{fields: r.Fields, offsets: offsets, stride: stride}
	if r.Sym != "" {
		e.layouts[r.Sym] = sl
	}
	return sl, true
}

func (e *embedder) inferExprType(ex *coreir.Expr) coreir.Type {
	if ex == nil {
		return coreir.Type{}
	}
	if ex.Type.Kind != coreir.TypeInvalid {
		return ex.Type
	}
	switch ex.Kind {
	case coreir.ExprIdent:
		if e.localTypes != nil {
			if t, ok := e.localTypes[ex.Name]; ok {
				return t
			}
			if t, ok := e.localTypes[ex.Sym]; ok {
				return t
			}
		}
	case coreir.ExprUnary:
		if ex.Op == "DEREF" && ex.X != nil {
			bt := e.inferExprType(ex.X)
			if bt.Kind == coreir.TypePtr && bt.Elem != nil {
				return *bt.Elem
			}
		}
		if (ex.Op == "ADDR" || ex.Op == "PTRLIT") && ex.X != nil {
			et := e.inferExprType(ex.X)
			return coreir.Type{Kind: coreir.TypePtr, Elem: &et}
		}
	case coreir.ExprSelector:
		if sl, ok := e.structLayoutForType(e.inferExprType(ex.X)); ok {
			if off, ok := sl.offsets[ex.Sel]; ok && off < len(sl.fields) {
				return sl.fields[off].Type
			}
		}
	case coreir.ExprIndex:
		if ex.X != nil {
			bt := e.inferExprType(ex.X)
			if (bt.Kind == coreir.TypeSlice || bt.Kind == coreir.TypeArray) && bt.Elem != nil {
				return *bt.Elem
			}
		}
	case coreir.ExprConv:
		return ex.Type
	}
	return ex.Type
}

func (e *embedder) fieldOffset(base *coreir.Expr, sel string) int {
	if sl, ok := e.structLayoutForType(e.inferExprType(base)); ok {
		if off, ok := sl.offsets[sel]; ok {
			return off
		}
	}
	return e.intern(sel)
}

func (e *embedder) isGlobal(ex *coreir.Expr) bool {
	if ex == nil {
		return false
	}
	if ex.Sym != "" {
		return e.globals[ex.Sym]
	}
	if ex.Name != "" && e.locals[ex.Name] {
		return false
	}
	return ex.Name != "" && e.globals[ex.Name]
}

func (e *embedder) identID(ex *coreir.Expr) int {
	if ex == nil {
		return 0
	}
	if e.isGlobal(ex) {
		return e.intern(firstNonEmpty(ex.Sym, ex.Name))
	}
	return e.intern(firstNonEmpty(ex.Name, ex.Sym))
}

func (e *embedder) isBlankIdent(ex *coreir.Expr) bool {
	return ex != nil && ex.Kind == coreir.ExprIdent && ex.Name == "_"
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

func seqStmts(stmts []kernel.Term) kernel.Term {
	if len(stmts) == 0 {
		return kConst(StmtSkip)
	}
	cur := stmts[len(stmts)-1]
	for i := len(stmts) - 2; i >= 0; i-- {
		cur = kApps(kConst(StmtSeq), stmts[i], cur)
	}
	return cur
}

func prependStmts(prefix []kernel.Term, tail kernel.Term) kernel.Term {
	if len(prefix) == 0 {
		return tail
	}
	cur := tail
	for i := len(prefix) - 1; i >= 0; i-- {
		cur = kApps(kConst(StmtSeq), prefix[i], cur)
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

func (e *embedder) embedIntLit64(v int64) kernel.Term {
	return kernel.App(kConst(ExprLit), kApps(kConst(LitInt), embedBitVec(64, fmt.Sprintf("%d", v)), kBool(true)))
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

func (e *embedder) embedZeroExpr(t coreir.Type) kernel.Term {
	r := e.resolveType(t)
	if isAtomicTypeSym(r.Sym) {
		return e.embedIntLit64(0)
	}
	switch r.Kind {
	case coreir.TypeBool:
		return kernel.App(kConst(ExprLit), kernel.App(kConst(LitBool), kBool(false)))
	case coreir.TypeInt8, coreir.TypeInt16, coreir.TypeInt32, coreir.TypeInt64,
		coreir.TypeUint8, coreir.TypeUint16, coreir.TypeUint32, coreir.TypeUint64, coreir.TypeUintptr:
		bits := r.Bits
		if bits == 0 {
			bits = 64
		}
		return kernel.App(kConst(ExprLit), kApps(kConst(LitInt), embedBitVec(bits, "0"), kBool(r.Signed)))
	case coreir.TypeString:
		return kernel.App(kConst(ExprLit), kernel.App(kConst(LitString), kNat(0)))
	default:
		return kernel.App(kConst(ExprNil), e.embedType(t))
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
	case "+", "ADD":
		return kConst(BinOpAdd)
	case "-", "SUB":
		return kConst(BinOpSub)
	case "*", "MUL":
		return kConst(BinOpMul)
	case "%", "MOD":
		return kConst(BinOpMod)
	case "&", "AND":
		return kConst(BinOpAnd)
	case "|", "OR":
		return kConst(BinOpOr)
	case "^", "XOR":
		return kConst(BinOpXor)
	case "==", "EQ":
		return kConst(BinOpEq)
	case "!=", "NE":
		return kConst(BinOpNe)
	case "<", "LT":
		return kConst(BinOpLt)
	case "<=", "LE":
		return kConst(BinOpLe)
	case "&&", "ANDAND":
		return kConst(BinOpLogAnd)
	case "||", "OROR":
		return kConst(BinOpLogOr)
	default:
		return kernel.App(kConst(BinOpOther), kNat(e.intern(op)))
	}
}

func (e *embedder) embedUnOp(op string) kernel.Term {
	switch op {
	case "-", "MINUS", "NEG":
		return kConst(UnOpNeg)
	case "!", "NOT":
		return kConst(UnOpNot)
	case "^", "BITNOT":
		return kConst(UnOpBitNot)
	case "*", "DEREF":
		return kConst(UnOpDeref)
	case "&", "ADDR":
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
	case "Add", "AddInt32", "AddInt64", "AddUint32", "AddUint64", "AddUintptr":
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
		if e.isGlobal(ex) {
			return kApps(kConst(ExprGlobal), kNat(e.identID(ex)), e.embedType(ex.Type))
		}
		return kApps(kConst(ExprIdent), kNat(e.identID(ex)), e.embedType(ex.Type))
	case coreir.ExprLit:
		return kernel.App(kConst(ExprLit), e.embedLit(ex.Lit, ex.Type))
	case coreir.ExprNil:
		return kernel.App(kConst(ExprNil), e.embedType(ex.Type))
	case coreir.ExprBinary:
		if ex.Op == ">" || ex.Op == "GT" {
			return kApps(kConst(ExprBinary), kConst(BinOpLt), e.embedExpr(ex.Y), e.embedExpr(ex.X))
		}
		if ex.Op == ">=" || ex.Op == "GE" {
			return kApps(kConst(ExprBinary), kConst(BinOpLe), e.embedExpr(ex.Y), e.embedExpr(ex.X))
		}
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
		return kApps(kConst(ExprSelector), e.embedExpr(ex.X), kNat(e.fieldOffset(ex.X, ex.Sel)))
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
			capN := 0
			if ex.Len != nil && ex.Len.Kind == coreir.ExprLit && ex.Len.Lit != nil && ex.Len.Lit.Kind == coreir.LitInt {
				var bi big.Int
				if _, ok := bi.SetString(ex.Len.Lit.Exact, 0); ok && bi.IsInt64() && bi.Int64() >= 0 {
					capN = int(bi.Int64())
				}
			}
			return kApps(kConst(ExprMakeChan), elem, kNat(capN))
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

func (e *embedder) resolveCallTarget(call *coreir.Expr) (sym string, args []coreir.Expr) {
	if call == nil {
		return "", nil
	}
	sym = call.CalleeSym
	args = call.Args
	if sym == "" && call.Fun != nil && call.Fun.Kind == coreir.ExprClosure {
		sym = call.Fun.FuncSym
		if e.prog != nil {
			if cfn := e.prog.Funcs[sym]; cfn != nil && len(cfn.ClosureVars) > 0 {
				extra := make([]coreir.Expr, len(args), len(args)+len(cfn.ClosureVars))
				copy(extra, args)
				for _, cv := range cfn.ClosureVars {
					extra = append(extra, coreir.Expr{
						Kind: coreir.ExprIdent,
						Name: cv.Name,
						Type: cv.Type,
					})
				}
				args = extra
			}
		}
	}
	return sym, args
}

func (e *embedder) unwrapAddrSelector(ex *coreir.Expr) (base *coreir.Expr, sel string, ok bool) {
	if ex == nil {
		return nil, "", false
	}
	if ex.Kind == coreir.ExprUnary && (ex.Op == "ADDR" || ex.Op == "&") && ex.X != nil {
		ex = ex.X
	}
	if ex.Kind == coreir.ExprSelector && ex.X != nil {
		return ex.X, ex.Sel, true
	}
	return nil, "", false
}

func (e *embedder) emitAllocStruct(dstID int, dstTerm kernel.Term, ty coreir.Type, args []coreir.Expr) []kernel.Term {
	sl, ok := e.structLayoutForType(ty)
	if !ok {
		return []kernel.Term{kApps(kConst(StmtAllocStruct), kNat(dstID), kNat(1))}
	}
	var stmts []kernel.Term
	stmts = append(stmts, kApps(kConst(StmtAllocStruct), kNat(dstID), kNat(sl.stride)))

	initialized := make([]bool, len(sl.fields))
	type fieldInit struct {
		off  int
		expr *coreir.Expr
	}
	var explicit []fieldInit
	for i := range args {
		arg := &args[i]
		if arg.Kind == coreir.ExprKeyVal {
			off := i
			if arg.Field != "" {
				if idx, found := sl.offsets[arg.Field]; found {
					off = idx
				}
			}
			if off >= 0 && off < len(initialized) {
				initialized[off] = true
			}
			explicit = append(explicit, fieldInit{off: off, expr: arg.Value})
		} else {
			if i >= 0 && i < len(initialized) {
				initialized[i] = true
			}
			explicit = append(explicit, fieldInit{off: i, expr: arg})
		}
	}
	for i, f := range sl.fields {
		fr := e.resolveType(f.Type)
		if isMutexType(fr) {
			stmts = append(stmts, kApps(kConst(StmtInitMutex), dstTerm, kNat(i)))
			continue
		}
		if initialized[i] {
			continue
		}
		if isAtomicTypeSym(fr.Sym) {
			stmts = append(stmts, kApps(kConst(StmtAssign), kApps(kConst(ExprSelector), dstTerm, kNat(i)), e.embedIntLit64(0)))
			continue
		}
		stmts = append(stmts, kApps(kConst(StmtAssign), kApps(kConst(ExprSelector), dstTerm, kNat(i)), e.embedZeroExpr(f.Type)))
	}
	for _, fi := range explicit {
		vp, vs := e.embedExprANF(fi.expr)
		stmts = append(stmts, vp...)
		stmts = append(stmts, kApps(kConst(StmtAssign), kApps(kConst(ExprSelector), dstTerm, kNat(fi.off)), vs))
	}
	return stmts
}

func (e *embedder) emitStructSliceInit(sliceID int, sliceTerm kernel.Term, lenExpr *coreir.Expr, lenTerm kernel.Term, elemTy coreir.Type) []kernel.Term {
	var stmts []kernel.Term
	if lenExpr != nil && lenExpr.Kind == coreir.ExprLit && lenExpr.Lit != nil && lenExpr.Lit.Kind == coreir.LitInt {
		var bi big.Int
		if _, ok := bi.SetString(lenExpr.Lit.Exact, 0); ok && bi.IsInt64() && bi.Int64() >= 0 && bi.Int64() <= 64 {
			n := int(bi.Int64())
			for i := 0; i < n; i++ {
				_, elID, elTerm := e.freshTemp(coreir.Type{Kind: coreir.TypePtr, Elem: &elemTy})
				stmts = append(stmts, e.emitAllocStruct(elID, elTerm, elemTy, nil)...)
				stmts = append(stmts, kApps(kConst(StmtAssign), kApps(kConst(ExprIndex), sliceTerm, e.embedIntLit64(int64(i))), elTerm))
			}
			return stmts
		}
	}
	// Dynamic length: emit a StmtFor loop initializing each element slot.
	intTy := coreir.Type{Kind: coreir.TypeInt64, Bits: 64, Signed: true}
	_, _, idxTerm := e.freshTemp(intTy)
	_, elID, elTerm := e.freshTemp(coreir.Type{Kind: coreir.TypePtr, Elem: &elemTy})
	stmts = append(stmts, kApps(kConst(StmtAssign), idxTerm, e.embedIntLit64(0)))
	var body []kernel.Term
	body = append(body, e.emitAllocStruct(elID, elTerm, elemTy, nil)...)
	body = append(body, kApps(kConst(StmtAssign), kApps(kConst(ExprIndex), sliceTerm, idxTerm), elTerm))
	body = append(body, kApps(kConst(StmtAssign), idxTerm, kApps(kConst(ExprBinary), kConst(BinOpAdd), idxTerm, e.embedIntLit64(1))))
	cond := kApps(kConst(ExprBinary), kConst(BinOpLt), idxTerm, lenTerm)
	stmts = append(stmts, kApps(kConst(StmtFor), kSome(kConst(ExprType), cond), seqStmts(body)))
	return stmts
}

func (e *embedder) embedExprANF(ex *coreir.Expr) ([]kernel.Term, kernel.Term) {
	if ex == nil {
		return nil, kConst(ExprInvalid)
	}
	var prefix []kernel.Term
	if len(ex.Init) > 0 {
		prefix = append(prefix, e.embedStmtList(ex.Init)...)
	}
	switch ex.Kind {
	case coreir.ExprIdent:
		if e.isGlobal(ex) {
			return prefix, kApps(kConst(ExprGlobal), kNat(e.identID(ex)), e.embedType(ex.Type))
		}
		return prefix, kApps(kConst(ExprIdent), kNat(e.identID(ex)), e.embedType(ex.Type))
	case coreir.ExprLit:
		return prefix, kernel.App(kConst(ExprLit), e.embedLit(ex.Lit, ex.Type))
	case coreir.ExprNil:
		return prefix, kernel.App(kConst(ExprNil), e.embedType(ex.Type))
	case coreir.ExprBinary:
		if ex.Op == "&&" || ex.Op == "ANDAND" {
			xp, xs := e.embedExprANF(ex.X)
			yp, ys := e.embedExprANF(ex.Y)
			_, _, tmp := e.freshTemp(coreir.Type{Kind: coreir.TypeBool})
			prefix = append(prefix, xp...)
			thenStmt := prependStmts(yp, kApps(kConst(StmtAssign), tmp, ys))
			elseStmt := kApps(kConst(StmtAssign), tmp, kernel.App(kConst(ExprLit), kernel.App(kConst(LitBool), kBool(false))))
			prefix = append(prefix, kApps(kConst(StmtIf), xs, thenStmt, elseStmt))
			return prefix, tmp
		}
		if ex.Op == "||" || ex.Op == "OROR" {
			xp, xs := e.embedExprANF(ex.X)
			yp, ys := e.embedExprANF(ex.Y)
			_, _, tmp := e.freshTemp(coreir.Type{Kind: coreir.TypeBool})
			prefix = append(prefix, xp...)
			thenStmt := kApps(kConst(StmtAssign), tmp, kernel.App(kConst(ExprLit), kernel.App(kConst(LitBool), kBool(true))))
			elseStmt := prependStmts(yp, kApps(kConst(StmtAssign), tmp, ys))
			prefix = append(prefix, kApps(kConst(StmtIf), xs, thenStmt, elseStmt))
			return prefix, tmp
		}
		xp, xs := e.embedExprANF(ex.X)
		yp, ys := e.embedExprANF(ex.Y)
		prefix = append(prefix, xp...)
		prefix = append(prefix, yp...)
		if ex.Op == ">" || ex.Op == "GT" {
			return prefix, kApps(kConst(ExprBinary), kConst(BinOpLt), ys, xs)
		}
		if ex.Op == ">=" || ex.Op == "GE" {
			return prefix, kApps(kConst(ExprBinary), kConst(BinOpLe), ys, xs)
		}
		return prefix, kApps(kConst(ExprBinary), e.embedBinOp(ex.Op), xs, ys)
	case coreir.ExprUnary:
		if (ex.Op == "PTRLIT" || ex.Op == "ADDR" || ex.Op == "&") && ex.X != nil {
			if ex.X.Kind == coreir.ExprCompLit {
				return e.embedCompLitANF(ex.X, prefix)
			}
			if ex.X.Kind == coreir.ExprIdent && e.isStructType(e.inferExprType(ex.X)) {
				xp, xs := e.embedExprANF(ex.X)
				prefix = append(prefix, xp...)
				return prefix, xs
			}
		}
		xp, xs := e.embedExprANF(ex.X)
		prefix = append(prefix, xp...)
		return prefix, kApps(kConst(ExprUnary), e.embedUnOp(ex.Op), xs)
	case coreir.ExprSelector:
		bp, bs := e.embedExprANF(ex.X)
		prefix = append(prefix, bp...)
		off := e.fieldOffset(ex.X, ex.Sel)
		_, _, tmp := e.freshTemp(ex.Type)
		prefix = append(prefix, kApps(kConst(StmtAssign), tmp, kApps(kConst(ExprSelector), bs, kNat(off))))
		return prefix, tmp
	case coreir.ExprIndex:
		bp, bs := e.embedExprANF(ex.X)
		ip, is := e.embedExprANF(ex.Index)
		prefix = append(prefix, bp...)
		prefix = append(prefix, ip...)
		_, _, tmp := e.freshTemp(ex.Type)
		prefix = append(prefix, kApps(kConst(StmtAssign), tmp, kApps(kConst(ExprIndex), bs, is)))
		return prefix, tmp
	case coreir.ExprConv:
		xp, xs := e.embedExprANF(ex.X)
		prefix = append(prefix, xp...)
		return prefix, kApps(kConst(ExprConv), e.embedType(ex.Type), xs)
	case coreir.ExprRecv:
		cp, cs := e.embedExprANF(ex.X)
		prefix = append(prefix, cp...)
		_, _, tmp := e.freshTemp(ex.Type)
		prefix = append(prefix, kApps(kConst(StmtAssign), tmp, kernel.App(kConst(ExprRecv), cs)))
		return prefix, tmp
	case coreir.ExprMake:
		if ex.Type.Kind == coreir.TypeChan {
			elem := kConst(TypeInvalid)
			if ex.Type.Elem != nil {
				elem = e.embedType(*ex.Type.Elem)
			}
			capN := 0
			if ex.Len != nil && ex.Len.Kind == coreir.ExprLit && ex.Len.Lit != nil && ex.Len.Lit.Kind == coreir.LitInt {
				var bi big.Int
				if _, ok := bi.SetString(ex.Len.Lit.Exact, 0); ok && bi.IsInt64() && bi.Int64() >= 0 {
					capN = int(bi.Int64())
				}
			}
			_, _, tmp := e.freshTemp(ex.Type)
			prefix = append(prefix, kApps(kConst(StmtAssign), tmp, kApps(kConst(ExprMakeChan), elem, kNat(capN))))
			return prefix, tmp
		}
		if ex.Type.Kind == coreir.TypeSlice {
			var lenTerm kernel.Term
			if ex.Len != nil {
				lp, ls := e.embedExprANF(ex.Len)
				prefix = append(prefix, lp...)
				lenTerm = ls
			} else {
				lenTerm = e.embedIntLit64(0)
			}
			elemTy := coreir.Type{}
			if ex.Type.Elem != nil {
				elemTy = *ex.Type.Elem
			}
			if e.isStructType(elemTy) && ex.Len != nil && ex.Len.Kind != coreir.ExprLit {
				intTy := coreir.Type{Kind: coreir.TypeInt64, Bits: 64, Signed: true}
				_, _, lenTmp := e.freshTemp(intTy)
				prefix = append(prefix, kApps(kConst(StmtAssign), lenTmp, lenTerm))
				lenTerm = lenTmp
			}
			_, id, tmp := e.freshTemp(ex.Type)
			prefix = append(prefix, kApps(kConst(StmtMakeSlice), kNat(id), lenTerm, e.embedType(elemTy)))
			if e.isStructType(elemTy) {
				prefix = append(prefix, e.emitStructSliceInit(id, tmp, ex.Len, lenTerm, elemTy)...)
			}
			return prefix, tmp
		}
		return prefix, kConst(ExprInvalid)
	case coreir.ExprCompLit:
		return e.embedCompLitANF(ex, prefix)
	case coreir.ExprCall:
		return e.embedCallExprANF(ex, prefix)
	case coreir.ExprClosure:
		return prefix, kernel.App(kConst(ExprClosure), kNat(e.intern(ex.FuncSym)))
	case coreir.ExprRecover:
		return prefix, kConst(ExprRecover)
	case coreir.ExprPanic:
		xp, xs := e.embedExprANF(ex.X)
		prefix = append(prefix, xp...)
		return prefix, kernel.App(kConst(ExprPanic), xs)
	case coreir.ExprClose:
		xp, xs := e.embedExprANF(ex.X)
		prefix = append(prefix, xp...)
		return prefix, kernel.App(kConst(ExprClose), xs)
	default:
		return prefix, kernel.App(kConst(ExprOther), kNat(int(ex.Kind)))
	}
}

func (e *embedder) embedCompLitANF(ex *coreir.Expr, prefix []kernel.Term) ([]kernel.Term, kernel.Term) {
	if len(ex.Init) > 0 {
		prefix = append(prefix, e.embedStmtList(ex.Init)...)
	}
	if ex.Op == "SLICELIT" || ex.Type.Kind == coreir.TypeSlice {
		elemTy := coreir.Type{}
		if ex.Type.Elem != nil {
			elemTy = *ex.Type.Elem
		}
		_, id, tmp := e.freshTemp(ex.Type)
		prefix = append(prefix, kApps(kConst(StmtMakeSlice), kNat(id), e.embedIntLit64(int64(len(ex.Args))), e.embedType(elemTy)))
		for i := range ex.Args {
			ap, as := e.embedExprANF(&ex.Args[i])
			prefix = append(prefix, ap...)
			prefix = append(prefix, kApps(kConst(StmtAssign), kApps(kConst(ExprIndex), tmp, e.embedIntLit64(int64(i))), as))
		}
		return prefix, tmp
	}
	_, id, tmp := e.freshTemp(ex.Type)
	prefix = append(prefix, e.emitAllocStruct(id, tmp, ex.Type, ex.Args)...)
	return prefix, tmp
}

func (e *embedder) embedCallExprANF(ex *coreir.Expr, prefix []kernel.Term) ([]kernel.Term, kernel.Term) {
	if ex.CallKind == coreir.CallBuiltin {
		switch ex.CalleeSym {
		case "len":
			if len(ex.Args) >= 1 {
				ap, as := e.embedExprANF(&ex.Args[0])
				prefix = append(prefix, ap...)
				_, id, tmp := e.freshTemp(coreir.Type{Kind: coreir.TypeInt64, Bits: 64, Signed: true})
				prefix = append(prefix, kApps(kConst(StmtLen), kNat(id), as))
				return prefix, tmp
			}
		case "copy":
			if len(ex.Args) >= 2 {
				dp, ds := e.embedExprANF(&ex.Args[0])
				sp, ss := e.embedExprANF(&ex.Args[1])
				prefix = append(prefix, dp...)
				prefix = append(prefix, sp...)
				prefix = append(prefix, kApps(kConst(StmtCopy), ds, ss))
				return prefix, e.embedIntLit64(0)
			}
		}
	}
	if ex.CallKind == coreir.CallAtomic && len(ex.Args) >= 1 {
		if base, sel, ok := e.unwrapAddrSelector(&ex.Args[0]); ok {
			bp, bs := e.embedExprANF(base)
			prefix = append(prefix, bp...)
			off := e.fieldOffset(base, sel)
			_, id, tmp := e.freshTemp(ex.Type)
			switch ex.AtomicOp {
			case "Load", "LoadInt32", "LoadInt64", "LoadUint32", "LoadUint64", "LoadUintptr", "LoadPointer":
				prefix = append(prefix, kApps(kConst(StmtAtomicLoadPtr), kNat(id), bs, kNat(off)))
				return prefix, tmp
			case "Add", "AddInt32", "AddInt64", "AddUint32", "AddUint64", "AddUintptr":
				if len(ex.Args) >= 2 {
					dp, ds := e.embedExprANF(&ex.Args[1])
					prefix = append(prefix, dp...)
					prefix = append(prefix, kApps(kConst(StmtAtomicAddPtr), kNat(id), bs, kNat(off), ds))
					return prefix, tmp
				}
			}
		}
	}
	sym, rawArgs := e.resolveCallTarget(ex)
	if sym != "" {
		argTerms := make([]kernel.Term, len(rawArgs))
		for i := range rawArgs {
			ap, as := e.embedExprANF(&rawArgs[i])
			prefix = append(prefix, ap...)
			argTerms[i] = as
		}
		_, id, tmp := e.freshTemp(ex.Type)
		prefix = append(prefix, kApps(kConst(StmtCall), embedList(kConst(NatType), []kernel.Term{kNat(id)}), kNat(e.intern(sym)), embedList(kConst(ExprType), argTerms)))
		return prefix, tmp
	}
	argTerms := make([]kernel.Term, len(ex.Args))
	for i := range ex.Args {
		ap, as := e.embedExprANF(&ex.Args[i])
		prefix = append(prefix, ap...)
		argTerms[i] = as
	}
	return prefix, kApps(kConst(ExprCall),
		e.embedCallKind(ex.CallKind),
		kNat(e.intern(ex.CalleeSym)),
		e.embedAtomicOp(ex.AtomicOp),
		embedList(kConst(ExprType), argTerms),
	)
}

func (e *embedder) embedStmtList(stmts []coreir.Stmt) []kernel.Term {
	var out []kernel.Term
	for _, st := range stmts {
		out = append(out, e.embedStmt(st))
	}
	return out
}

func (e *embedder) embedStmts(stmts []coreir.Stmt) kernel.Term {
	return seqStmts(e.embedStmtList(stmts))
}

func (e *embedder) embedAssignPair(lhs, rhs *coreir.Expr) []kernel.Term {
	var out []kernel.Term
	if lhs == nil || rhs == nil {
		return out
	}
	if len(lhs.Init) > 0 {
		out = append(out, e.embedStmtList(lhs.Init)...)
	}
	if len(rhs.Init) > 0 {
		out = append(out, e.embedStmtList(rhs.Init)...)
	}
	// Direct call returning single value into local variable.
	if rhs.Kind == coreir.ExprCall && lhs.Kind == coreir.ExprIdent && !e.isGlobal(lhs) {
		lhsID := func() int {
			if e.isBlankIdent(lhs) {
				return e.freshDiscardID()
			}
			return e.identID(lhs)
		}
		if rhs.CallKind == coreir.CallBuiltin && rhs.CalleeSym == "len" && len(rhs.Args) >= 1 {
			ap, as := e.embedExprANF(&rhs.Args[0])
			out = append(out, ap...)
			out = append(out, kApps(kConst(StmtLen), kNat(lhsID()), as))
			return out
		}
		if rhs.CallKind == coreir.CallAtomic && len(rhs.Args) >= 1 {
			if base, sel, ok := e.unwrapAddrSelector(&rhs.Args[0]); ok {
				bp, bs := e.embedExprANF(base)
				out = append(out, bp...)
				off := e.fieldOffset(base, sel)
				dstID := lhsID()
				switch rhs.AtomicOp {
				case "Load", "LoadInt32", "LoadInt64", "LoadUint32", "LoadUint64", "LoadUintptr", "LoadPointer":
					out = append(out, kApps(kConst(StmtAtomicLoadPtr), kNat(dstID), bs, kNat(off)))
					return out
				case "Add", "AddInt32", "AddInt64", "AddUint32", "AddUint64", "AddUintptr":
					if len(rhs.Args) >= 2 {
						dp, ds := e.embedExprANF(&rhs.Args[1])
						out = append(out, dp...)
						out = append(out, kApps(kConst(StmtAtomicAddPtr), kNat(dstID), bs, kNat(off), ds))
						return out
					}
				}
			}
		}
		sym, rawArgs := e.resolveCallTarget(rhs)
		if sym != "" && rhs.CallKind != coreir.CallBuiltin && rhs.CallKind != coreir.CallAtomic {
			argTerms := make([]kernel.Term, len(rawArgs))
			for i := range rawArgs {
				ap, as := e.embedExprANF(&rawArgs[i])
				out = append(out, ap...)
				argTerms[i] = as
			}
			dst := lhsID()
			out = append(out, kApps(kConst(StmtCall), embedList(kConst(NatType), []kernel.Term{kNat(dst)}), kNat(e.intern(sym)), embedList(kConst(ExprType), argTerms)))
			return out
		}
	}
	// MakeChan directly into local variable (StepMakeChan matches StmtAssign ident makeChan).
	if rhs.Kind == coreir.ExprMake && rhs.Type.Kind == coreir.TypeChan && lhs.Kind == coreir.ExprIdent && !e.isGlobal(lhs) {
		lhsTerm := kApps(kConst(ExprIdent), kNat(e.identID(lhs)), e.embedType(lhs.Type))
		out = append(out, kApps(kConst(StmtAssign), lhsTerm, e.embedExpr(rhs)))
		return out
	}
	// Recv directly into local variable (StepChanRecv matches StmtAssign ident recv).
	if rhs.Kind == coreir.ExprRecv && lhs.Kind == coreir.ExprIdent && !e.isGlobal(lhs) {
		cp, cs := e.embedExprANF(rhs.X)
		out = append(out, cp...)
		lhsTerm := kApps(kConst(ExprIdent), kNat(e.identID(lhs)), e.embedType(lhs.Type))
		out = append(out, kApps(kConst(StmtAssign), lhsTerm, kernel.App(kConst(ExprRecv), cs)))
		return out
	}
	// Field/index read directly into local variable (StepReadFieldOK / StepReadIndexOK).
	if lhs.Kind == coreir.ExprIdent && !e.isGlobal(lhs) {
		lhsTerm := kApps(kConst(ExprIdent), kNat(e.identID(lhs)), e.embedType(lhs.Type))
		if rhs.Kind == coreir.ExprSelector {
			bp, bs := e.embedExprANF(rhs.X)
			out = append(out, bp...)
			off := e.fieldOffset(rhs.X, rhs.Sel)
			out = append(out, kApps(kConst(StmtAssign), lhsTerm, kApps(kConst(ExprSelector), bs, kNat(off))))
			return out
		}
		if rhs.Kind == coreir.ExprIndex {
			bp, bs := e.embedExprANF(rhs.X)
			ip, is := e.embedExprANF(rhs.Index)
			out = append(out, bp...)
			out = append(out, ip...)
			out = append(out, kApps(kConst(StmtAssign), lhsTerm, kApps(kConst(ExprIndex), bs, is)))
			return out
		}
	}
	// General LHS (field, index, global, or local) from ANF-lowered RHS.
	rhsCopy := *rhs
	rhsCopy.Init = nil
	rp, rs := e.embedExprANF(&rhsCopy)
	switch lhs.Kind {
	case coreir.ExprSelector:
		bp, bs := e.embedExprANF(lhs.X)
		out = append(out, bp...)
		out = append(out, rp...)
		off := e.fieldOffset(lhs.X, lhs.Sel)
		out = append(out, kApps(kConst(StmtAssign), kApps(kConst(ExprSelector), bs, kNat(off)), rs))
	case coreir.ExprIndex:
		bp, bs := e.embedExprANF(lhs.X)
		ip, is := e.embedExprANF(lhs.Index)
		out = append(out, bp...)
		out = append(out, ip...)
		out = append(out, rp...)
		out = append(out, kApps(kConst(StmtAssign), kApps(kConst(ExprIndex), bs, is), rs))
	default:
		out = append(out, rp...)
		if e.isBlankIdent(lhs) {
			return out
		}
		var lhsTerm kernel.Term
		if e.isGlobal(lhs) {
			lhsTerm = kApps(kConst(ExprGlobal), kNat(e.identID(lhs)), e.embedType(lhs.Type))
		} else {
			lhsTerm = kApps(kConst(ExprIdent), kNat(e.identID(lhs)), e.embedType(lhs.Type))
		}
		out = append(out, kApps(kConst(StmtAssign), lhsTerm, rs))
	}
	return out
}

func (e *embedder) embedStmt(st coreir.Stmt) kernel.Term {
	var prefix []kernel.Term
	if len(st.Init) > 0 {
		prefix = append(prefix, e.embedStmtList(st.Init)...)
	}
	switch st.Kind {
	case coreir.StmtDecl:
		id := 0
		ty := coreir.Type{}
		if st.Var != nil {
			id = e.intern(st.Var.Name)
			ty = st.Var.Type
			if st.Var.Name != "" {
				e.locals[st.Var.Name] = true
				if e.localTypes != nil {
					e.localTypes[st.Var.Name] = st.Var.Type
				}
			}
		}
		init := kNone(kConst(ExprType))
		if st.Value != nil {
			vp, vs := e.embedExprANF(st.Value)
			prefix = append(prefix, vp...)
			init = kSome(kConst(ExprType), vs)
		}
		return prependStmts(prefix, kApps(kConst(StmtDecl), kNat(id), e.embedType(ty), init))
	case coreir.StmtAssign:
		// Multi-return function call: dst0, dst1, ... := f(args...).
		if (st.Op == "AS2FUNC" && len(st.Rhs) == 1 && len(st.Lhs) >= 1) || (len(st.Lhs) > 1 && len(st.Rhs) == 1 && st.Rhs[0].Kind == coreir.ExprCall) {
			rhs := &st.Rhs[0]
			if len(rhs.Init) > 0 {
				prefix = append(prefix, e.embedStmtList(rhs.Init)...)
			}
			sym, rawArgs := e.resolveCallTarget(rhs)
			if sym != "" {
				argTerms := make([]kernel.Term, len(rawArgs))
				for i := range rawArgs {
					ap, as := e.embedExprANF(&rawArgs[i])
					prefix = append(prefix, ap...)
					argTerms[i] = as
				}
				dsts := make([]kernel.Term, len(st.Lhs))
				for i := range st.Lhs {
					if e.isBlankIdent(&st.Lhs[i]) {
						dsts[i] = kNat(e.freshDiscardID())
					} else {
						dsts[i] = kNat(e.identID(&st.Lhs[i]))
					}
				}
				prefix = append(prefix, kApps(kConst(StmtCall), embedList(kConst(NatType), dsts), kNat(e.intern(sym)), embedList(kConst(ExprType), argTerms)))
				return seqStmts(prefix)
			}
		}
		// 2-value channel receive: v, ok := <-ch.
		if (st.Op == "AS2RECV" && len(st.Lhs) == 2 && len(st.Rhs) == 1) || (len(st.Lhs) == 2 && len(st.Rhs) == 1 && st.Rhs[0].Kind == coreir.ExprRecv) {
			rhs := &st.Rhs[0]
			if len(rhs.Init) > 0 {
				prefix = append(prefix, e.embedStmtList(rhs.Init)...)
			}
			cp, cs := e.embedExprANF(rhs.X)
			prefix = append(prefix, cp...)
			targetID := func(ex *coreir.Expr) int {
				if e.isBlankIdent(ex) {
					return e.freshDiscardID()
				}
				return e.identID(ex)
			}
			valDst := targetID(&st.Lhs[0])
			okDst := targetID(&st.Lhs[1])
			prefix = append(prefix, kApps(kConst(StmtRecvOk), kNat(valDst), kNat(okDst), cs))
			return seqStmts(prefix)
		}
		// General single or tuple assignment (flattening all Init lists first).
		if len(st.Lhs) == len(st.Rhs) && len(st.Lhs) > 0 {
			for i := range st.Lhs {
				if len(st.Lhs[i].Init) > 0 {
					prefix = append(prefix, e.embedStmtList(st.Lhs[i].Init)...)
				}
				if len(st.Rhs[i].Init) > 0 {
					prefix = append(prefix, e.embedStmtList(st.Rhs[i].Init)...)
				}
			}
			for i := range st.Lhs {
				lhs := st.Lhs[i]
				rhs := st.Rhs[i]
				lhs.Init = nil
				rhs.Init = nil
				prefix = append(prefix, e.embedAssignPair(&lhs, &rhs)...)
			}
			return seqStmts(prefix)
		}
		var lhs, rhs coreir.Expr
		if len(st.Lhs) > 0 {
			lhs = st.Lhs[0]
		}
		if len(st.Rhs) > 0 {
			rhs = st.Rhs[0]
		}
		prefix = append(prefix, e.embedAssignPair(&lhs, &rhs)...)
		return seqStmts(prefix)
	case coreir.StmtAssignOp:
		vp, vs := e.embedExprANF(st.Value)
		op := e.embedBinOp(st.Op)
		if st.Target != nil && st.Target.Kind == coreir.ExprSelector {
			bp, bs := e.embedExprANF(st.Target.X)
			off := e.fieldOffset(st.Target.X, st.Target.Sel)
			_, _, oldTmp := e.freshTemp(st.Target.Type)
			prefix = append(prefix, bp...)
			prefix = append(prefix, vp...)
			prefix = append(prefix, kApps(kConst(StmtAssign), oldTmp, kApps(kConst(ExprSelector), bs, kNat(off))))
			prefix = append(prefix, kApps(kConst(StmtAssign), kApps(kConst(ExprSelector), bs, kNat(off)), kApps(kConst(ExprBinary), op, oldTmp, vs)))
			return seqStmts(prefix)
		}
		if st.Target != nil && st.Target.Kind == coreir.ExprIndex {
			bp, bs := e.embedExprANF(st.Target.X)
			ip, is := e.embedExprANF(st.Target.Index)
			_, _, oldTmp := e.freshTemp(st.Target.Type)
			prefix = append(prefix, bp...)
			prefix = append(prefix, ip...)
			prefix = append(prefix, vp...)
			prefix = append(prefix, kApps(kConst(StmtAssign), oldTmp, kApps(kConst(ExprIndex), bs, is)))
			prefix = append(prefix, kApps(kConst(StmtAssign), kApps(kConst(ExprIndex), bs, is), kApps(kConst(ExprBinary), op, oldTmp, vs)))
			return seqStmts(prefix)
		}
		tp, ts := e.embedExprANF(st.Target)
		prefix = append(prefix, tp...)
		prefix = append(prefix, vp...)
		prefix = append(prefix, kApps(kConst(StmtAssign), ts, kApps(kConst(ExprBinary), op, ts, vs)))
		return seqStmts(prefix)
	case coreir.StmtExpr:
		if st.Expr != nil {
			if len(st.Expr.Init) > 0 {
				prefix = append(prefix, e.embedStmtList(st.Expr.Init)...)
			}
			if st.Expr.Kind == coreir.ExprRecv {
				cp, cs := e.embedExprANF(st.Expr.X)
				prefix = append(prefix, cp...)
				_, _, drop := e.freshTemp(st.Expr.Type)
				prefix = append(prefix, kApps(kConst(StmtAssign), drop, kernel.App(kConst(ExprRecv), cs)))
				return seqStmts(prefix)
			}
			if st.Expr.Kind == coreir.ExprCall {
				if (st.Expr.CallKind == coreir.CallMutexLock || st.Expr.CallKind == coreir.CallMutexUnlock) && len(st.Expr.Args) > 0 {
					ctor := StmtLock
					if st.Expr.CallKind == coreir.CallMutexUnlock {
						ctor = StmtUnlock
					}
					if base, sel, ok := e.unwrapAddrSelector(&st.Expr.Args[0]); ok {
						bp, bs := e.embedExprANF(base)
						prefix = append(prefix, bp...)
						off := e.fieldOffset(base, sel)
						_, _, muTmp := e.freshTemp(coreir.Type{Kind: coreir.TypeMutex})
						prefix = append(prefix, kApps(kConst(StmtAssign), muTmp, kApps(kConst(ExprSelector), bs, kNat(off))))
						prefix = append(prefix, kernel.App(kConst(ctor), muTmp))
						return seqStmts(prefix)
					}
					mp, ms := e.embedExprANF(&st.Expr.Args[0])
					prefix = append(prefix, mp...)
					prefix = append(prefix, kernel.App(kConst(ctor), ms))
					return seqStmts(prefix)
				}
				if st.Expr.CallKind == coreir.CallBuiltin && st.Expr.CalleeSym == "copy" && len(st.Expr.Args) >= 2 {
					dp, ds := e.embedExprANF(&st.Expr.Args[0])
					sp, ss := e.embedExprANF(&st.Expr.Args[1])
					prefix = append(prefix, dp...)
					prefix = append(prefix, sp...)
					prefix = append(prefix, kApps(kConst(StmtCopy), ds, ss))
					return seqStmts(prefix)
				}
				if st.Expr.CallKind == coreir.CallAtomic && len(st.Expr.Args) >= 1 {
					if base, sel, ok := e.unwrapAddrSelector(&st.Expr.Args[0]); ok {
						bp, bs := e.embedExprANF(base)
						prefix = append(prefix, bp...)
						off := e.fieldOffset(base, sel)
						_, id, _ := e.freshTemp(st.Expr.Type)
						switch st.Expr.AtomicOp {
						case "Load", "LoadInt32", "LoadInt64", "LoadUint32", "LoadUint64", "LoadUintptr", "LoadPointer":
							prefix = append(prefix, kApps(kConst(StmtAtomicLoadPtr), kNat(id), bs, kNat(off)))
							return seqStmts(prefix)
						case "Add", "AddInt32", "AddInt64", "AddUint32", "AddUint64", "AddUintptr":
							if len(st.Expr.Args) >= 2 {
								dp, ds := e.embedExprANF(&st.Expr.Args[1])
								prefix = append(prefix, dp...)
								prefix = append(prefix, kApps(kConst(StmtAtomicAddPtr), kNat(id), bs, kNat(off), ds))
								return seqStmts(prefix)
							}
						}
					}
				}
				sym, rawArgs := e.resolveCallTarget(st.Expr)
				if sym != "" && st.Expr.CallKind != coreir.CallBuiltin && st.Expr.CallKind != coreir.CallAtomic {
					argTerms := make([]kernel.Term, len(rawArgs))
					for i := range rawArgs {
						ap, as := e.embedExprANF(&rawArgs[i])
						prefix = append(prefix, ap...)
						argTerms[i] = as
					}
					prefix = append(prefix, kApps(kConst(StmtCall), kNil(kConst(NatType)), kNat(e.intern(sym)), embedList(kConst(ExprType), argTerms)))
					return seqStmts(prefix)
				}
			}
			exCopy := *st.Expr
			exCopy.Init = nil
			ep, es := e.embedExprANF(&exCopy)
			prefix = append(prefix, ep...)
			prefix = append(prefix, kernel.App(kConst(StmtExpr), es))
			return seqStmts(prefix)
		}
		return prependStmts(prefix, kConst(StmtSkip))
	case coreir.StmtBlock:
		return prependStmts(prefix, e.embedStmts(st.Body))
	case coreir.StmtIf:
		cp, cs := e.embedExprANF(st.Cond)
		prefix = append(prefix, cp...)
		return prependStmts(prefix, kApps(kConst(StmtIf), cs, e.embedStmts(st.Body), e.embedStmts(st.Else)))
	case coreir.StmtFor:
		body := e.embedStmts(st.Body)
		if st.Post != nil {
			body = kApps(kConst(StmtSeq), body, e.embedStmt(*st.Post))
		}
		if st.Cond == nil {
			return prependStmts(prefix, kApps(kConst(StmtFor), kNone(kConst(ExprType)), body))
		}
		cp, cs := e.embedExprANF(st.Cond)
		if len(cp) == 0 {
			return prependStmts(prefix, kApps(kConst(StmtFor), kSome(kConst(ExprType), cs), body))
		}
		guard := prependStmts(cp, kApps(kConst(StmtIf), cs, body, kernel.App(kConst(StmtBranch), kNat(0))))
		return prependStmts(prefix, kApps(kConst(StmtFor), kNone(kConst(ExprType)), guard))
	case coreir.StmtSelect:
		armTy := kProd(kConst(CommOpType), kConst(StmtType))
		arms := make([]kernel.Term, 0, len(st.CommCases))
		for _, cc := range st.CommCases {
			comm := kConst(CommDefault)
			if cc.Comm != nil {
				switch cc.Comm.Kind {
				case coreir.StmtSend:
					cp, cs := e.embedExprANF(cc.Comm.Chan)
					vp, vs := e.embedExprANF(cc.Comm.Value)
					prefix = append(prefix, cp...)
					prefix = append(prefix, vp...)
					comm = kApps(kConst(CommSend), cs, vs)
				case coreir.StmtAssign:
					dst := 0
					if len(cc.Comm.Lhs) > 0 {
						if e.isBlankIdent(&cc.Comm.Lhs[0]) {
							dst = e.freshDiscardID()
						} else {
							dst = e.identID(&cc.Comm.Lhs[0])
						}
					}
					var ch *coreir.Expr
					if len(cc.Comm.Rhs) > 0 && cc.Comm.Rhs[0].Kind == coreir.ExprRecv {
						ch = cc.Comm.Rhs[0].X
					}
					cp, cs := e.embedExprANF(ch)
					prefix = append(prefix, cp...)
					comm = kApps(kConst(CommRecv), cs, kNat(dst))
				}
			}
			arms = append(arms, kPair(kConst(CommOpType), kConst(StmtType), comm, e.embedStmts(cc.Body)))
		}
		return prependStmts(prefix, kernel.App(kConst(StmtSelect), embedList(armTy, arms)))
	case coreir.StmtReturn:
		resTerms := make([]kernel.Term, len(st.Results))
		for i := range st.Results {
			rp, rs := e.embedExprANF(&st.Results[i])
			prefix = append(prefix, rp...)
			resTerms[i] = rs
		}
		return prependStmts(prefix, kernel.App(kConst(StmtReturn), embedList(kConst(ExprType), resTerms)))
	case coreir.StmtSend:
		cp, cs := e.embedExprANF(st.Chan)
		vp, vs := e.embedExprANF(st.Value)
		prefix = append(prefix, cp...)
		prefix = append(prefix, vp...)
		return prependStmts(prefix, kApps(kConst(StmtSend), cs, vs))
	case coreir.StmtClose:
		cp, cs := e.embedExprANF(st.Chan)
		prefix = append(prefix, cp...)
		return prependStmts(prefix, kernel.App(kConst(StmtClose), cs))
	case coreir.StmtGo:
		fid := 0
		var args []kernel.Term
		if st.Call != nil {
			sym, rawArgs := e.resolveCallTarget(st.Call)
			fid = e.intern(sym)
			args = make([]kernel.Term, len(rawArgs))
			for i := range rawArgs {
				ap, as := e.embedExprANF(&rawArgs[i])
				prefix = append(prefix, ap...)
				args[i] = as
			}
		}
		return prependStmts(prefix, kApps(kConst(StmtGo), kNat(fid), embedList(kConst(ExprType), args)))
	case coreir.StmtDefer:
		fid := 0
		var args []kernel.Term
		if st.Call != nil {
			sym, rawArgs := e.resolveCallTarget(st.Call)
			fid = e.intern(sym)
			args = make([]kernel.Term, len(rawArgs))
			for i := range rawArgs {
				ap, as := e.embedExprANF(&rawArgs[i])
				prefix = append(prefix, ap...)
				args[i] = as
			}
		}
		return prependStmts(prefix, kApps(kConst(StmtDefer), kNat(fid), embedList(kConst(ExprType), args)))
	case coreir.StmtPanic:
		vp, vs := e.embedExprANF(st.Value)
		prefix = append(prefix, vp...)
		return prependStmts(prefix, kernel.App(kConst(StmtPanic), vs))
	case coreir.StmtLabel:
		return prependStmts(prefix, kApps(kConst(StmtLabel), kNat(e.intern(st.Label)), e.embedStmts(st.Body)))
	case coreir.StmtBranch:
		return prependStmts(prefix, kernel.App(kConst(StmtBranch), kNat(e.intern(st.Label))))
	default:
		return prependStmts(prefix, kConst(StmtSkip))
	}
}
