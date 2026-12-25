// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package opsem

import "cmd/verify/internal/kernel"

// Exported trace and fairness kernel declaration names registered by Register.
const (
	InfTraceType = "CoreGo.InfTrace"
	FinTraceType = "CoreGo.FinTrace"
	ActionType   = "CoreGo.Action"

	Enabled          = "CoreGo.Enabled"
	Taken            = "CoreGo.Taken"
	Always           = "CoreGo.Always"
	Eventually       = "CoreGo.Eventually"
	InfinitelyOften  = "CoreGo.InfinitelyOften"
	EventuallyAlways = "CoreGo.EventuallyAlways"

	FairnessType   = "CoreGo.Fairness"
	FairnessNo     = "CoreGo.Fairness.noFairness"
	FairnessWeak   = "CoreGo.Fairness.weakFair"
	FairnessStrong = "CoreGo.Fairness.strongFair"
	FairnessRec    = "CoreGo.Fairness.rec"

	WeakFair   = "CoreGo.WeakFair"
	StrongFair = "CoreGo.StrongFair"
	Fair       = "CoreGo.Fair"

	StepOrStutter  = "CoreGo.StepOrStutter"
	ValidInfTrace  = "CoreGo.ValidInfTrace"
	ValidFinTrace  = "CoreGo.ValidFinTrace"
	FinTraceNil    = "CoreGo.ValidFinTrace.nil"
	FinTraceSingle = "CoreGo.ValidFinTrace.single"
	FinTraceCons   = "CoreGo.ValidFinTrace.cons"
	FairInfTrace   = "CoreGo.FairInfTrace"

	InitGlobals         = "CoreGo.initGlobals"
	NextAddrFromGlobals = "CoreGo.nextAddrFromGlobals"
	EntryBody           = "CoreGo.entryBody"
	InitSysConfig       = "CoreGo.InitSysConfig"
)

func registerTraceSemantics(env *kernel.Env) error {
	natTy := kConst(NatType)
	progTy := kConst(ProgramType)
	sysCfgTy := kConst(SysConfigType)

	// CoreGo.InfTrace := Nat -> SysConfig
	if err := env.AddDef(InfTraceType, tType, kernel.Arrow(natTy, sysCfgTy), nil); err != nil {
		return err
	}
	infTraceTy := kConst(InfTraceType)

	// CoreGo.FinTrace := List SysConfig
	if err := env.AddDef(FinTraceType, tType, kList(sysCfgTy), nil); err != nil {
		return err
	}
	finTraceTy := kConst(FinTraceType)

	// CoreGo.Action := SysConfig -> SysConfig -> Prop
	if err := env.AddDef(ActionType, tType, kArrows(sysCfgTy, sysCfgTy, tProp), nil); err != nil {
		return err
	}
	actionTy := kConst(ActionType)

	// CoreGo.Enabled (A : Action) (s : SysConfig) : Prop := Exists s', A s s'
	if err := env.AddDef(Enabled, kArrows(actionTy, sysCfgTy, tProp),
		kLam("A", actionTy, kLam("s", sysCfgTy,
			kApps(kConst(Exists, lOne),
				sysCfgTy,
				kLam("s'", sysCfgTy, kApps(kVar(2), kVar(1), kVar(0))),
			),
		)), nil); err != nil {
		return err
	}

	// CoreGo.Taken (A : Action) (tr : InfTrace) (n : Nat) : Prop := A (tr n) (tr (succ n))
	if err := env.AddDef(Taken, kArrows(actionTy, infTraceTy, natTy, tProp),
		kLam("A", actionTy, kLam("tr", infTraceTy, kLam("n", natTy,
			kApps(kVar(2),
				kernel.App(kVar(1), kVar(0)),
				kernel.App(kVar(1), kernel.App(kConst(NatSucc), kVar(0))),
			),
		))), nil); err != nil {
		return err
	}

	predTy := kernel.Arrow(natTy, tProp)

	// CoreGo.Always (P : Nat -> Prop) (i : Nat) : Prop := ∀ n, i <= n -> P n
	if err := env.AddDef(Always, kArrows(predTy, natTy, tProp),
		kLam("P", predTy, kLam("i", natTy,
			kPi("n", natTy,
				kernel.Arrow(kApps(kConst(NatLe), kVar(1), kVar(0)), kernel.App(kVar(2), kVar(0))),
			),
		)), nil); err != nil {
		return err
	}

	// CoreGo.Eventually (P : Nat -> Prop) (i : Nat) : Prop := ∃ n, i <= n ∧ P n
	if err := env.AddDef(Eventually, kArrows(predTy, natTy, tProp),
		kLam("P", predTy, kLam("i", natTy,
			kApps(kConst(Exists, lOne),
				natTy,
				kLam("n", natTy,
					kApps(kConst(And),
						kApps(kConst(NatLe), kVar(1), kVar(0)),
						kernel.App(kVar(2), kVar(0)),
					),
				),
			),
		)), nil); err != nil {
		return err
	}

	// CoreGo.InfinitelyOften (P : Nat -> Prop) : Prop := ∀ i, Eventually P i
	if err := env.AddDef(InfinitelyOften, kArrows(predTy, tProp),
		kLam("P", predTy,
			kPi("i", natTy, kApps(kConst(Eventually), kVar(1), kVar(0))),
		), nil); err != nil {
		return err
	}

	// CoreGo.EventuallyAlways (P : Nat -> Prop) : Prop := ∃ i, Always P i
	if err := env.AddDef(EventuallyAlways, kArrows(predTy, tProp),
		kLam("P", predTy,
			kApps(kConst(Exists, lOne),
				natTy,
				kLam("i", natTy, kApps(kConst(Always), kVar(1), kVar(0))),
			),
		), nil); err != nil {
		return err
	}

	// CoreGo.Fairness : Type 0
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: FairnessType,
		Type: tType,
		Ctors: []kernel.CtorDecl{
			{Name: FairnessNo, Type: kConst(FairnessType)},
			{Name: FairnessWeak, Type: kConst(FairnessType)},
			{Name: FairnessStrong, Type: kConst(FairnessType)},
		},
	}); err != nil {
		return err
	}
	fairTy := kConst(FairnessType)

	// CoreGo.WeakFair (A : Action) (tr : InfTrace) : Prop
	if err := env.AddDef(WeakFair, kArrows(actionTy, infTraceTy, tProp),
		kLam("A", actionTy, kLam("tr", infTraceTy,
			kernel.Arrow(
				kernel.App(kConst(EventuallyAlways), kLam("n", natTy, kApps(kConst(Enabled), kVar(2), kernel.App(kVar(1), kVar(0))))),
				kernel.App(kConst(InfinitelyOften), kApps(kConst(Taken), kVar(1), kVar(0))),
			),
		)), nil); err != nil {
		return err
	}

	// CoreGo.StrongFair (A : Action) (tr : InfTrace) : Prop
	if err := env.AddDef(StrongFair, kArrows(actionTy, infTraceTy, tProp),
		kLam("A", actionTy, kLam("tr", infTraceTy,
			kernel.Arrow(
				kernel.App(kConst(InfinitelyOften), kLam("n", natTy, kApps(kConst(Enabled), kVar(2), kernel.App(kVar(1), kVar(0))))),
				kernel.App(kConst(InfinitelyOften), kApps(kConst(Taken), kVar(1), kVar(0))),
			),
		)), nil); err != nil {
		return err
	}

	// CoreGo.Fair (f : Fairness) (A : Action) (tr : InfTrace) : Prop
	if err := env.AddDef(Fair, kArrows(fairTy, actionTy, infTraceTy, tProp),
		kLam("f", fairTy, kLam("A", actionTy, kLam("tr", infTraceTy,
			kApps(kConst(FairnessRec, lOne),
				kLam("_", fairTy, tProp),
				kConst(TrueType),
				kApps(kConst(WeakFair), kVar(1), kVar(0)),
				kApps(kConst(StrongFair), kVar(1), kVar(0)),
				kVar(2),
			),
		))), nil); err != nil {
		return err
	}

	// CoreGo.StepOrStutter (prog : Program) (c1 c2 : SysConfig) : Prop :=
	//   Or (SysStep prog c1 c2) (Eq c1 c2)
	if err := env.AddDef(StepOrStutter, kArrows(progTy, sysCfgTy, sysCfgTy, tProp),
		kLam("p", progTy, kLam("c1", sysCfgTy, kLam("c2", sysCfgTy,
			kApps(kConst(Or),
				kApps(kConst(SysStep), kVar(2), kVar(1), kVar(0)),
				kEq(lOne, sysCfgTy, kVar(1), kVar(0)),
			),
		))), nil); err != nil {
		return err
	}

	// CoreGo.ValidInfTrace (prog : Program) (tr : InfTrace) : Prop :=
	//   ∀ n, StepOrStutter prog (tr n) (tr (succ n))
	if err := env.AddDef(ValidInfTrace, kArrows(progTy, infTraceTy, tProp),
		kLam("p", progTy, kLam("tr", infTraceTy,
			kPi("n", natTy,
				kApps(kConst(StepOrStutter),
					kVar(2),
					kernel.App(kVar(1), kVar(0)),
					kernel.App(kVar(1), kernel.App(kConst(NatSucc), kVar(0))),
				),
			),
		)), nil); err != nil {
		return err
	}

	// CoreGo.ValidFinTrace : Program -> FinTrace -> Prop
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      ValidFinTrace,
		NumParams: 1,
		Type:      kArrows(progTy, finTraceTy, tProp),
		Ctors: []kernel.CtorDecl{
			{
				Name: FinTraceNil,
				Type: kPi("p", progTy, kApps(kConst(ValidFinTrace), kVar(0), kNil(sysCfgTy))),
			},
			{
				Name: FinTraceSingle,
				Type: kPi("p", progTy, kPi("c", sysCfgTy,
					kApps(kConst(ValidFinTrace), kVar(1), kCons(sysCfgTy, kVar(0), kNil(sysCfgTy))))),
			},
			{
				Name: FinTraceCons,
				Type: kPi("p", progTy, kPi("c1", sysCfgTy, kPi("c2", sysCfgTy, kPi("rest", finTraceTy,
					kernel.Arrow(
						kApps(kConst(SysStep), kVar(3), kVar(2), kVar(1)),
						kernel.Arrow(
							kApps(kConst(ValidFinTrace), kVar(3), kCons(sysCfgTy, kVar(1), kVar(0))),
							kApps(kConst(ValidFinTrace), kVar(3), kCons(sysCfgTy, kVar(2), kCons(sysCfgTy, kVar(1), kVar(0)))),
						),
					),
				)))),
			},
		},
	}); err != nil {
		return err
	}

	// CoreGo.FairInfTrace (prog : Program) (f : Fairness) (A : Action) (tr : InfTrace) : Prop
	if err := env.AddDef(FairInfTrace, kArrows(progTy, fairTy, actionTy, infTraceTy, tProp),
		kLam("p", progTy, kLam("f", fairTy, kLam("A", actionTy, kLam("tr", infTraceTy,
			kApps(kConst(And),
				kApps(kConst(ValidInfTrace), kVar(3), kVar(0)),
				kApps(kConst(Fair), kVar(2), kVar(1), kVar(0)),
			),
		)))), nil); err != nil {
		return err
	}

	globalTy := kConst(GlobalType)
	valTy := kConst(ValType)
	litTy := kConst(LitType)
	heapEntryTy := kProd(natTy, valTy)
	heapTy := kConst(HeapType)
	funcTy := kConst(FuncType)
	stmtTy := kConst(StmtType)
	muEntryTy := kProd(natTy, kConst(MutexStateType))
	chEntryTy := kProd(natTy, kConst(ChanStateType))
	vcPairTy := kProd(natTy, natTy)
	vcMapEntryTy := kProd(natTy, kConst(VClockType))
	accTy := kConst(AccessType)
	deferTy := kConst(DeferFrameType)
	frameTy := kConst(CallFrameType)
	thTy := kConst(ThreadStateType)

	// CoreGo.initGlobals (gs : List Global) : Heap
	if err := env.AddDef(InitGlobals, kArrows(kList(globalTy), heapTy),
		kLam("gs", kList(globalTy),
			kApps(kConst(ListRec, lOne), globalTy, kLam("_", kList(globalTy), heapTy),
				kNil(heapEntryTy),
				kLam("g", globalTy, kLam("rest", kList(globalTy), kLam("ih", heapTy,
					kCons(heapEntryTy,
						kPair(natTy, valTy,
							kernel.App(kConst(GlobalSymId), kVar(2)),
							kApps(kConst(OptionRec, lOne), litTy, kLam("_", kOpt(litTy), valTy),
								kernel.App(kConst(ZeroVal), kernel.App(kConst(GlobalTy), kVar(2))),
								kLam("l", litTy, kernel.App(kConst(LitToVal), kVar(0))),
								kernel.App(kConst(GlobalInit), kVar(2)))),
						kVar(0))))),
				kVar(0))), nil); err != nil {
		return err
	}

	// CoreGo.nextAddrFromGlobals (gs : List Global) : Nat
	if err := env.AddDef(NextAddrFromGlobals, kArrows(kList(globalTy), natTy),
		kLam("gs", kList(globalTy),
			kApps(kConst(ListRec, lOne), globalTy, kLam("_", kList(globalTy), natTy),
				kConst(NatZero),
				kLam("g", globalTy, kLam("rest", kList(globalTy), kLam("ih", natTy,
					kApps(kConst(NatMax),
						kernel.App(kConst(NatSucc), kernel.App(kConst(GlobalSymId), kVar(2))),
						kVar(0))))),
				kVar(0))), nil); err != nil {
		return err
	}

	// CoreGo.entryBody (p : Program) (entryId : Nat) : Stmt
	if err := env.AddDef(EntryBody, kArrows(progTy, natTy, stmtTy),
		kLam("p", progTy, kLam("entryId", natTy,
			kApps(kConst(OptionRec, lOne), funcTy, kLam("_", kOpt(funcTy), stmtTy),
				kConst(StmtSkip),
				kLam("fn", funcTy, kernel.App(kConst(FuncBody), kVar(0))),
				kApps(kConst(LookupFunc), kVar(1), kVar(0))))), nil); err != nil {
		return err
	}

	// CoreGo.InitSysConfig (p : Program) (entryId : Nat) : SysConfig
	if err := env.AddDef(InitSysConfig, kArrows(progTy, natTy, sysCfgTy),
		kLam("p", progTy, kLam("entryId", natTy,
			kernel.App(kConst(SysConfigRunning),
				kApps(kConst(SysStateMk),
					kCons(thTy,
						kApps(kConst(ThreadStateMk),
							kConst(NatZero),
							kApps(kConst(EntryBody), kVar(1), kVar(0)),
							kApps(kConst(LocalStateMk),
								kNil(heapEntryTy),
								kNil(deferTy),
								kConst(PanicNone),
								kNil(vcPairTy),
								kNil(frameTy))),
						kNil(thTy)),
					kApps(kConst(GlobalStateMk),
						kernel.App(kConst(InitGlobals), kernel.App(kConst(ProgramGlobals), kVar(1))),
						kNil(muEntryTy),
						kNil(chEntryTy),
						kNil(vcMapEntryTy),
						kNil(accTy),
						kernel.App(kConst(NextAddrFromGlobals), kernel.App(kConst(ProgramGlobals), kVar(1))),
						kNil(valTy)),
				)))), nil); err != nil {
		return err
	}
	return nil
}
