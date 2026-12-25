// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package csl formalizes a direct, stratified Phase 1 Concurrent Separation
// Logic (PtsTo, Sep, Wand, LockInv, ChanInv, Hoare triples, lock/atomic/channel
// rules, and global multi-goroutine AdequacyTheorem/AdequacyInfTrace/
// AdequacyModular) strictly from opsem inside cmd/verify's DTT kernel with
// zero logic axioms.
package csl

import (
	"fmt"

	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/opsem"
)

// Exported kernel declaration names registered by Register.
const (
	MaskType      = "CSL.Mask"
	AssertionType = "CSL.Assertion"

	Disjoint   = "CSL.Disjoint"
	Union      = "CSL.Union"
	EmptyMask  = "CSL.EmptyMask"
	SingleMask = "CSL.SingleMask"
	MaskAgree  = "CSL.MaskAgree"
	Framed     = "CSL.Framed"

	Emp     = "CSL.Emp"
	Pure    = "CSL.Pure"
	PtsTo   = "CSL.PtsTo"
	Sep     = "CSL.Sep"
	Wand    = "CSL.Wand"
	LockInv = "CSL.LockInv"
	ChanInv = "CSL.ChanInv"

	SysGlobal     = "CSL.SysGlobal"
	Reachable     = "CSL.Reachable"
	ReachableRefl = "CSL.Reachable.refl"
	ReachableStep = "CSL.Reachable.step"
	ReachableRec  = "CSL.Reachable.rec"

	IsSafe    = "CSL.IsSafe"
	InvHolds  = "CSL.InvHolds"
	CfgStepOK = "CSL.CfgStepOK"
	Hoare     = "CSL.Hoare"

	// Step inversion view inductives (proved once via CoreGo.Step.rec).
	LockStepView          = "CSL.LockStepView"
	LockStepViewMk        = "CSL.LockStepView.mk"
	LockStepViewRec       = "CSL.LockStepView.rec"
	UnlockStepView        = "CSL.UnlockStepView"
	UnlockStepViewOk      = "CSL.UnlockStepView.ok"
	UnlockStepViewUB      = "CSL.UnlockStepView.ubUnlocked"
	UnlockStepViewOther   = "CSL.UnlockStepView.ubOther"
	UnlockStepViewRec     = "CSL.UnlockStepView.rec"
	AtomicLoadStepView    = "CSL.AtomicLoadStepView"
	AtomicLoadStepViewOk  = "CSL.AtomicLoadStepView.ok"
	AtomicLoadStepViewR   = "CSL.AtomicLoadStepView.race"
	AtomicLoadStepViewRec = "CSL.AtomicLoadStepView.rec"
	AtomicStoreStepView   = "CSL.AtomicStoreStepView"
	AtomicStoreStepViewOk = "CSL.AtomicStoreStepView.ok"
	AtomicStoreStepViewR  = "CSL.AtomicStoreStepView.race"
	AtomicStoreStepViewRc = "CSL.AtomicStoreStepView.rec"
	ChanSendStepView      = "CSL.ChanSendStepView"
	ChanSendStepViewOk    = "CSL.ChanSendStepView.ok"
	ChanSendStepViewUB    = "CSL.ChanSendStepView.closedUB"
	ChanSendStepViewRec   = "CSL.ChanSendStepView.rec"
	ChanRecvStepView      = "CSL.ChanRecvStepView"
	ChanRecvStepViewRecv  = "CSL.ChanRecvStepView.recv"
	ChanRecvStepViewClos  = "CSL.ChanRecvStepView.recvClosed"
	ChanRecvStepViewLoc   = "CSL.ChanRecvStepView.otherLocal"
	ChanRecvStepViewRace  = "CSL.ChanRecvStepView.otherRace"
	ChanRecvStepViewRec   = "CSL.ChanRecvStepView.rec"
	StepShape             = "CSL.StepShape"

	// Exported theorems (all proved strictly from opsem, zero logic axioms).
	PtsToExclusive    = "CSL.PtsToExclusive"
	SepComm           = "CSL.SepComm"
	LockInvDuplicable = "CSL.LockInvDuplicable"
	StepSoundShape    = "CSL.StepSoundShape"
	SkipNoStep        = "CSL.SkipNoStep"
	HoareSkip         = "CSL.HoareSkip"
	HoareConseq       = "CSL.HoareConseq"
	HoareFrame        = "CSL.HoareFrame"
	HoareLock         = "CSL.HoareLock"
	HoareUnlock       = "CSL.HoareUnlock"
	HoareAtomicLoad   = "CSL.HoareAtomicLoad"
	HoareAtomicStore  = "CSL.HoareAtomicStore"
	HoareChanSend     = "CSL.HoareChanSend"
	HoareChanRecv     = "CSL.HoareChanRecv"
	AdequacyTheorem   = "CSL.AdequacyTheorem"
	AdequacyInfTrace  = "CSL.AdequacyInfTrace"
	AdequacyModular   = "CSL.AdequacyModular"
)

type thmSpec struct {
	name string
	prop func() kernel.Term
}

var theoremSpecs []thmSpec

func init() {
	theoremSpecs = []thmSpec{
		{PtsToExclusive, ptsToExclusiveProp},
		{SepComm, sepCommProp},
		{LockInvDuplicable, lockInvDuplicableProp},
		{StepSoundShape, stepSoundShapeProp},
		{SkipNoStep, skipNoStepProp},
		{HoareSkip, hoareSkipProp},
		{HoareConseq, hoareConseqProp},
		{HoareFrame, hoareFrameProp},
		{HoareLock, hoareLockProp},
		{HoareUnlock, hoareUnlockProp},
		{HoareAtomicLoad, hoareAtomicLoadProp},
		{HoareAtomicStore, hoareAtomicStoreProp},
		{HoareChanSend, hoareChanSendProp},
		{HoareChanRecv, hoareChanRecvProp},
		{AdequacyTheorem, adequacyTheoremProp},
		{AdequacyInfTrace, adequacyInfTraceProp},
		{AdequacyModular, adequacyModularProp},
	}
}

// ExportedTheorems returns the names of all exported theorems proved by Register.
func ExportedTheorems() []string {
	out := make([]string, len(theoremSpecs))
	for i, s := range theoremSpecs {
		out[i] = s.name
	}
	return out
}

// VerifyTheorems re-checks every exported theorem against env via LCF Prove and
// returns the resulting Theorem values (with exact transitive axiom sets).
func VerifyTheorems(env *kernel.Env) ([]kernel.Theorem, error) {
	out := make([]kernel.Theorem, len(theoremSpecs))
	for i, s := range theoremSpecs {
		thm, err := env.Prove(s.name, s.prop(), kConst(s.name))
		if err != nil {
			return nil, fmt.Errorf("csl.VerifyTheorems %s: %w", s.name, err)
		}
		out[i] = thm
	}
	return out, nil
}

var (
	tProp = kernel.Prop()
	tType = kernel.Type(kernel.Zero())
	lZero = kernel.Zero()
	lOne  = kernel.Succ(kernel.Zero())
)

func kConst(name string, lvls ...kernel.Level) kernel.Term {
	return kernel.Const(name, lvls...)
}

func kVar(i int) kernel.Term { return kernel.Var(i) }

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

func kPi(name string, ty, body kernel.Term) kernel.Term  { return kernel.Pi(name, ty, body) }
func kLam(name string, ty, body kernel.Term) kernel.Term { return kernel.Lam(name, ty, body) }

func kEq(ty, a, b kernel.Term) kernel.Term {
	return kApps(kConst("Eq", lOne), ty, a, b)
}

func kEqRefl(ty, a kernel.Term) kernel.Term {
	return kApps(kConst("Eq.refl", lOne), ty, a)
}

func kEqSymm(ty, a, b, h kernel.Term) kernel.Term {
	return kApps(kConst("Eq.rec", lOne, lZero),
		ty, a,
		kLam("y", ty, kLam("_", kEq(ty, kShift(a, 1), kVar(0)), kEq(ty, kVar(1), kShift(a, 2)))),
		kEqRefl(ty, a),
		b, h)
}

func kAnd(a, b kernel.Term) kernel.Term { return kApps(kConst(opsem.And), a, b) }
func kOr(a, b kernel.Term) kernel.Term  { return kApps(kConst(opsem.Or), a, b) }
func kNot(a kernel.Term) kernel.Term    { return kernel.App(kConst(opsem.Not), a) }

func kAndIntro(a, b, ha, hb kernel.Term) kernel.Term {
	return kApps(kConst(opsem.AndIntro), a, b, ha, hb)
}

func kAndLeft(a, b, h kernel.Term) kernel.Term {
	return kApps(kConst(opsem.AndRec, lZero), a, b,
		kLam("_", kAnd(a, b), kShift(a, 1)),
		kLam("ha", a, kLam("_hb", kShift(b, 1), kVar(1))),
		h)
}

func kAndRight(a, b, h kernel.Term) kernel.Term {
	return kApps(kConst(opsem.AndRec, lZero), a, b,
		kLam("_", kAnd(a, b), kShift(b, 1)),
		kLam("_ha", a, kLam("hb", kShift(b, 1), kVar(0))),
		h)
}

func kExists(ty, pred kernel.Term) kernel.Term {
	return kApps(kConst(opsem.Exists, lOne), ty, pred)
}

func kExistsIntro(ty, pred, witness, pf kernel.Term) kernel.Term {
	return kApps(kConst(opsem.ExistsMk, lOne), ty, pred, witness, pf)
}

func kExistsRec(ty, pred, target, elimFn, ex kernel.Term) kernel.Term {
	return kApps(kConst(opsem.ExistsRec, lOne), ty, pred, kLam("_", kExists(ty, pred), kShift(target, 1)), elimFn, ex)
}

func kList(ty kernel.Term) kernel.Term {
	return kernel.App(kConst(opsem.ListType), ty)
}

func kProd(a, b kernel.Term) kernel.Term {
	return kApps(kConst(opsem.ProdType), a, b)
}

func kOpt(ty kernel.Term) kernel.Term {
	return kernel.App(kConst(opsem.OptionType), ty)
}

func kSome(ty, val kernel.Term) kernel.Term {
	return kApps(kConst(opsem.OptionSome), ty, val)
}

func kNone(ty kernel.Term) kernel.Term {
	return kernel.App(kConst(opsem.OptionNone), ty)
}

func kNil(ty kernel.Term) kernel.Term {
	return kernel.App(kConst(opsem.ListNil), ty)
}

func kCons(ty, h, tl kernel.Term) kernel.Term {
	return kApps(kConst(opsem.ListCons), ty, h, tl)
}

func kPair(aTy, bTy, a, b kernel.Term) kernel.Term {
	return kApps(kConst(opsem.ProdMk), aTy, bTy, a, b)
}

func kShift(t kernel.Term, by int) kernel.Term {
	return kShiftAux(t, by, 0)
}

func kShiftAux(t kernel.Term, by, cutoff int) kernel.Term {
	switch x := t.(type) {
	case kernel.VarTerm:
		if x.Index >= cutoff {
			return kernel.Var(x.Index + by)
		}
		return x
	case kernel.AppTerm:
		return kernel.App(kShiftAux(x.Fn, by, cutoff), kShiftAux(x.Arg, by, cutoff))
	case kernel.LamTerm:
		return kernel.Lam(x.Name, kShiftAux(x.Type, by, cutoff), kShiftAux(x.Body, by, cutoff+1))
	case kernel.PiTerm:
		return kernel.Pi(x.Name, kShiftAux(x.Type, by, cutoff), kShiftAux(x.Body, by, cutoff+1))
	default:
		return t
	}
}

type bnd struct {
	name string
	ty   kernel.Term
}

func forall(bs []bnd, body func(v func(name string) kernel.Term) kernel.Term) kernel.Term {
	idx := make(map[string]int, len(bs))
	for i, b := range bs {
		idx[b.name] = len(bs) - 1 - i
	}
	cur := body(func(name string) kernel.Term {
		i, ok := idx[name]
		if !ok {
			panic("csl: unknown binder " + name)
		}
		return kVar(i)
	})
	for i := len(bs) - 1; i >= 0; i-- {
		cur = kPi(bs[i].name, bs[i].ty, cur)
	}
	return cur
}

func lamForall(bs []bnd, prems func(v func(string) kernel.Term) []kernel.Term, body func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term) kernel.Term {
	idx := make(map[string]int, len(bs))
	for i, b := range bs {
		idx[b.name] = i
	}
	vRaw := func(name string) kernel.Term {
		i, ok := idx[name]
		if !ok {
			panic("csl: unknown binder " + name)
		}
		return kVar(len(bs) - 1 - i)
	}
	ps := prems(vRaw)
	total := len(bs) + len(ps)
	v := func(name string) kernel.Term {
		i, ok := idx[name]
		if !ok {
			panic("csl: unknown binder " + name)
		}
		return kVar(total - 1 - i)
	}
	p := func(k int) kernel.Term {
		return kVar(len(ps) - 1 - k)
	}
	cur := body(v, p)
	for i := len(ps) - 1; i >= 0; i-- {
		// Premise i was written at depth len(bs), shift it by i to match its binder position.
		cur = kLam(fmt.Sprintf("_h%d", i), kShift(ps[i], i), cur)
	}
	for i := len(bs) - 1; i >= 0; i-- {
		cur = kLam(bs[i].name, bs[i].ty, cur)
	}
	return cur
}

func arrows(prems []kernel.Term, concl kernel.Term) kernel.Term {
	out := concl
	for i := len(prems) - 1; i >= 0; i-- {
		out = kernel.Arrow(prems[i], out)
	}
	return out
}

func proveAndAdd(env *kernel.Env, name string, prop, proof kernel.Term) error {
	if _, err := env.Prove(name, prop, proof); err != nil {
		return fmt.Errorf("csl: prove %s: %w", name, err)
	}
	if err := env.AddDef(name, prop, proof, nil); err != nil {
		return fmt.Errorf("csl: add %s: %w", name, err)
	}
	return nil
}

// Register defines the Phase 1 direct/stratified CSL library strictly from
// opsem definitions inside env. Zero logic axioms are registered.
func Register(env *kernel.Env) error {
	if env == nil {
		return fmt.Errorf("csl: nil kernel environment")
	}

	natTy := kConst(opsem.NatType)
	boolTy := kConst(opsem.BoolType)
	valTy := kConst(opsem.ValType)
	gTy := kConst(opsem.GlobalStateType)
	locTy := kConst(opsem.LocalStateType)
	stmtTy := kConst(opsem.StmtType)
	exprTy := kConst(opsem.ExprType)
	cfgTy := kConst(opsem.ConfigType)
	thTy := kConst(opsem.ThreadStateType)
	sysTy := kConst(opsem.SysStateType)
	sysCfgTy := kConst(opsem.SysConfigType)
	progTy := kConst(opsem.ProgramType)
	vcTy := kConst(opsem.VClockType)
	muTy := kConst(opsem.MutexStateType)
	chTy := kConst(opsem.ChanStateType)
	heapTy := kConst(opsem.HeapType)
	muMapTy := kList(kProd(natTy, muTy))
	chMapTy := kList(kProd(natTy, chTy))
	vcMapTy := kConst(opsem.VCMapType)
	accTy := kConst(opsem.AccessType)
	accListTy := kList(accTy)
	chEntryTy := kProd(valTy, vcTy)
	deferTy := kConst(opsem.DeferFrameType)
	deferListTy := kList(deferTy)
	panicTy := kConst(opsem.PanicStateType)
	tyTy := kConst(opsem.TypeType)
	optExprTy := kOpt(exprTy)
	commTy := kConst(opsem.CommOpType)
	armTy := kProd(commTy, stmtTy)
	funcTy := kConst(opsem.FuncType)

	// CSL.Mask := Nat -> Bool
	if err := env.AddDef(MaskType, tType, kernel.Arrow(natTy, boolTy), nil); err != nil {
		return err
	}
	maskTy := kConst(MaskType)

	// CSL.Assertion := GlobalState -> Mask -> Prop
	if err := env.AddDef(AssertionType, tType, kArrows(gTy, maskTy, tProp), nil); err != nil {
		return err
	}
	assnTy := kConst(AssertionType)

	// CSL.Disjoint (m1 m2 : Mask) : Prop := ∀ a, Not (And (m1 a = true) (m2 a = true))
	if err := env.AddDef(Disjoint, kArrows(maskTy, maskTy, tProp),
		kLam("m1", maskTy, kLam("m2", maskTy,
			kPi("a", natTy, kNot(kAnd(
				kEq(boolTy, kernel.App(kVar(2), kVar(0)), kConst(opsem.BoolTrue)),
				kEq(boolTy, kernel.App(kVar(1), kVar(0)), kConst(opsem.BoolTrue)),
			))),
		)), nil); err != nil {
		return err
	}

	// CSL.Union (m1 m2 : Mask) : Mask := fun a => Bool.or (m1 a) (m2 a)
	if err := env.AddDef(Union, kArrows(maskTy, maskTy, maskTy),
		kLam("m1", maskTy, kLam("m2", maskTy, kLam("a", natTy,
			kApps(kConst(opsem.BoolOr), kernel.App(kVar(2), kVar(0)), kernel.App(kVar(1), kVar(0))),
		))), nil); err != nil {
		return err
	}

	// CSL.EmptyMask : Mask := fun _ => Bool.false
	if err := env.AddDef(EmptyMask, maskTy, kLam("_", natTy, kConst(opsem.BoolFalse)), nil); err != nil {
		return err
	}

	// CSL.SingleMask (addr : Nat) : Mask := fun a => Nat.beq a addr
	if err := env.AddDef(SingleMask, kernel.Arrow(natTy, maskTy),
		kLam("addr", natTy, kLam("a", natTy, kApps(kConst(opsem.NatBeq), kVar(0), kVar(1)))),
		nil); err != nil {
		return err
	}

	// CSL.MaskAgree (g1 g2 : GlobalState) (m : Mask) : Prop
	if err := env.AddDef(MaskAgree, kArrows(gTy, gTy, maskTy, tProp),
		kLam("g1", gTy, kLam("g2", gTy, kLam("m", maskTy,
			kPi("a", natTy, kernel.Arrow(
				kEq(boolTy, kernel.App(kVar(1), kVar(0)), kConst(opsem.BoolTrue)),
				kEq(kOpt(valTy),
					kApps(kConst(opsem.HeapLookup), kernel.App(kConst(opsem.GlobalHeap), kVar(3)), kVar(0)),
					kApps(kConst(opsem.HeapLookup), kernel.App(kConst(opsem.GlobalHeap), kVar(2)), kVar(0)),
				),
			)),
		))), nil); err != nil {
		return err
	}

	// CSL.Framed (P : Assertion) : Prop
	if err := env.AddDef(Framed, kernel.Arrow(assnTy, tProp),
		kLam("P", assnTy,
			kPi("g1", gTy, kPi("g2", gTy, kPi("m", maskTy,
				kArrows(
					kApps(kConst(MaskAgree), kVar(2), kVar(1), kVar(0)),
					kApps(kVar(3), kVar(2), kVar(0)),
					kApps(kVar(3), kVar(1), kVar(0)),
				),
			))),
		), nil); err != nil {
		return err
	}

	// CSL.Emp : Assertion := fun _ m => ∀ a, m a = false
	if err := env.AddDef(Emp, assnTy,
		kLam("_", gTy, kLam("m", maskTy,
			kPi("a", natTy, kEq(boolTy, kernel.App(kVar(1), kVar(0)), kConst(opsem.BoolFalse))),
		)), nil); err != nil {
		return err
	}

	// CSL.Pure (φ : Prop) : Assertion := fun _ m => And φ (∀ a, m a = false)
	if err := env.AddDef(Pure, kernel.Arrow(tProp, assnTy),
		kLam("phi", tProp, kLam("_", gTy, kLam("m", maskTy,
			kAnd(kVar(2), kPi("a", natTy, kEq(boolTy, kernel.App(kVar(1), kVar(0)), kConst(opsem.BoolFalse)))),
		))), nil); err != nil {
		return err
	}

	// CSL.PtsTo (addr : Nat) (v : Val) : Assertion :=
	//   fun g m => heapLookup g.heap addr = Some v ∧ m addr = true ∧ ∀ a, a ≠ addr -> m a = false
	if err := env.AddDef(PtsTo, kArrows(natTy, valTy, assnTy),
		kLam("addr", natTy, kLam("v", valTy, kLam("g", gTy, kLam("m", maskTy,
			kAnd(
				kEq(kOpt(valTy),
					kApps(kConst(opsem.HeapLookup), kernel.App(kConst(opsem.GlobalHeap), kVar(1)), kVar(3)),
					kSome(valTy, kVar(2))),
				kAnd(
					kEq(boolTy, kernel.App(kVar(0), kVar(3)), kConst(opsem.BoolTrue)),
					kPi("a", natTy, kernel.Arrow(
						kApps(kConst(opsem.Ne, lOne), natTy, kVar(0), kVar(4)),
						kEq(boolTy, kernel.App(kVar(1), kVar(0)), kConst(opsem.BoolFalse)),
					)),
				),
			),
		)))), nil); err != nil {
		return err
	}

	// CSL.Sep (P Q : Assertion) : Assertion :=
	//   fun g m => ∃ m1 m2, Disjoint m1 m2 ∧ (∀ a, m a = Union m1 m2 a) ∧ P g m1 ∧ Q g m2
	if err := env.AddDef(Sep, kArrows(assnTy, assnTy, assnTy),
		kLam("P", assnTy, kLam("Q", assnTy, kLam("g", gTy, kLam("m", maskTy,
			kExists(maskTy, kLam("m1", maskTy,
				kExists(maskTy, kLam("m2", maskTy,
					kAnd(
						kApps(kConst(Disjoint), kVar(1), kVar(0)),
						kAnd(
							kPi("a", natTy, kEq(boolTy, kernel.App(kVar(3), kVar(0)), kApps(kConst(Union), kVar(2), kVar(1), kVar(0)))),
							kAnd(kApps(kVar(5), kVar(3), kVar(1)), kApps(kVar(4), kVar(3), kVar(0))),
						),
					),
				)),
			)),
		)))), nil); err != nil {
		return err
	}

	// CSL.Wand (P Q : Assertion) : Assertion :=
	//   fun g m => ∀ m', Disjoint m m' -> P g m' -> Q g (Union m m')
	if err := env.AddDef(Wand, kArrows(assnTy, assnTy, assnTy),
		kLam("P", assnTy, kLam("Q", assnTy, kLam("g", gTy, kLam("m", maskTy,
			kPi("m'", maskTy, kArrows(
				kApps(kConst(Disjoint), kVar(1), kVar(0)),
				kApps(kVar(4), kVar(2), kVar(0)),
				kApps(kVar(3), kVar(2), kApps(kConst(Union), kVar(1), kVar(0))),
			)),
		)))), nil); err != nil {
		return err
	}

	// CSL.LockInv (muAddr : Nat) (R : Assertion) : Assertion :=
	//   fun g _ => ∀ relVC, mutexLookup g.mutexes muAddr = Some (unlocked relVC) -> ∃ mR, R g mR
	if err := env.AddDef(LockInv, kArrows(natTy, assnTy, assnTy),
		kLam("mu", natTy, kLam("R", assnTy, kLam("g", gTy, kLam("_m", maskTy,
			kPi("relVC", vcTy, kernel.Arrow(
				kEq(kOpt(muTy),
					kApps(kConst(opsem.MutexLookup), kernel.App(kConst(opsem.GlobalMutexes), kVar(2)), kVar(4)),
					kSome(muTy, kernel.App(kConst(opsem.MutexUnlocked), kVar(0)))),
				kExists(maskTy, kLam("mR", maskTy, kApps(kVar(4), kVar(3), kVar(0)))),
			)),
		)))), nil); err != nil {
		return err
	}

	// CSL.ChanInv (chAddr : Nat) (Φ : Val -> Prop) : Assertion :=
	//   fun g _ => ∀ cs, chanLookup g.chans chAddr = Some cs -> ∀ p, List.In p cs.buf -> Φ (Prod.fst p)
	valPredTy := kernel.Arrow(valTy, tProp)
	if err := env.AddDef(ChanInv, kArrows(natTy, valPredTy, assnTy),
		kLam("ch", natTy, kLam("Phi", valPredTy, kLam("g", gTy, kLam("_m", maskTy,
			kPi("cs", chTy, kernel.Arrow(
				kEq(kOpt(chTy),
					kApps(kConst(opsem.ChanLookup), kernel.App(kConst(opsem.GlobalChans), kVar(2)), kVar(4)),
					kSome(chTy, kVar(0))),
				kPi("p", chEntryTy, kernel.Arrow(
					kApps(kConst(opsem.ListIn), chEntryTy, kVar(0), kernel.App(kConst(opsem.ChanStateBuf), kVar(1))),
					kernel.App(kVar(4), kApps(kConst(opsem.ProdFst), valTy, vcTy, kVar(0))),
				)),
			)),
		)))), nil); err != nil {
		return err
	}

	// CSL.SysGlobal (st : SysState) : GlobalState
	if err := env.AddDef(SysGlobal, kernel.Arrow(sysTy, gTy),
		kLam("st", sysTy,
			kApps(kConst(opsem.SysStateRec, lOne),
				kLam("_", sysTy, gTy),
				kLam("_ts", kList(thTy), kLam("g", gTy, kVar(0))),
				kVar(0),
			),
		), nil); err != nil {
		return err
	}

	// CSL.Reachable (prog : Program) : SysConfig -> SysConfig -> Prop
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      Reachable,
		NumParams: 1,
		Type:      kArrows(progTy, sysCfgTy, sysCfgTy, tProp),
		Ctors: []kernel.CtorDecl{
			{
				Name: ReachableRefl,
				Type: kPi("p", progTy, kPi("c", sysCfgTy, kApps(kConst(Reachable), kVar(1), kVar(0), kVar(0)))),
			},
			{
				Name: ReachableStep,
				Type: kPi("p", progTy, kPi("c1", sysCfgTy, kPi("c2", sysCfgTy, kPi("c3", sysCfgTy,
					kArrows(
						kApps(kConst(opsem.SysStep), kVar(3), kVar(2), kVar(1)),
						kApps(kConst(Reachable), kVar(3), kVar(1), kVar(0)),
						kApps(kConst(Reachable), kVar(3), kVar(2), kVar(0)),
					),
				)))),
			},
		},
	}); err != nil {
		return err
	}

	// CSL.IsSafe (c : SysConfig) : Prop
	if err := env.AddDef(IsSafe, kernel.Arrow(sysCfgTy, tProp),
		kLam("c", sysCfgTy,
			kApps(kConst(opsem.SysConfigRec, lOne),
				kLam("_", sysCfgTy, tProp),
				kLam("_st", sysTy, kConst(opsem.TrueType)),
				kConst(opsem.FalseType),
				kLam("_g", gTy, kConst(opsem.TrueType)),
				kLam("_pv", valTy, kLam("_g", gTy, kConst(opsem.FalseType))),
				kVar(0),
			),
		), nil); err != nil {
		return err
	}

	// CSL.InvHolds (I : GlobalState -> Prop) (c : SysConfig) : Prop
	gPredTy := kernel.Arrow(gTy, tProp)
	if err := env.AddDef(InvHolds, kArrows(gPredTy, sysCfgTy, tProp),
		kLam("I", gPredTy, kLam("c", sysCfgTy,
			kApps(kConst(opsem.SysConfigRec, lOne),
				kLam("_", sysCfgTy, tProp),
				kLam("st", sysTy, kernel.App(kVar(2), kernel.App(kConst(SysGlobal), kVar(0)))),
				kConst(opsem.FalseType),
				kLam("g", gTy, kernel.App(kVar(2), kVar(0))),
				kLam("_pv", valTy, kLam("_g", gTy, kConst(opsem.FalseType))),
				kVar(0),
			),
		)), nil); err != nil {
		return err
	}

	// CSL.CfgStepOK (I : GlobalState -> Prop) (Q : Assertion) (c' : Config) : Prop
	if err := env.AddDef(CfgStepOK, kArrows(gPredTy, assnTy, cfgTy, tProp),
		kLam("I", gPredTy, kLam("Q", assnTy, kLam("c'", cfgTy,
			kApps(kConst(opsem.ConfigType+".rec", lOne),
				kLam("_", cfgTy, tProp),
				kLam("s'", stmtTy, kLam("_l'", locTy, kLam("g'", gTy,
					kAnd(
						kernel.App(kVar(5), kVar(0)),
						kernel.Arrow(
							kEq(stmtTy, kVar(2), kConst(opsem.StmtSkip)),
							kExists(maskTy, kLam("m'", maskTy, kApps(kVar(5), kVar(1), kVar(0)))),
						),
					),
				))),
				kConst(opsem.FalseType),
				kLam("_rv", valTy, kLam("g'", gTy,
					kAnd(
						kernel.App(kVar(4), kVar(0)),
						kExists(maskTy, kLam("m'", maskTy, kApps(kVar(4), kVar(1), kVar(0)))),
					),
				)),
				kLam("_pv", valTy, kLam("_g'", gTy, kConst(opsem.FalseType))),
				kVar(0),
			),
		))), nil); err != nil {
		return err
	}

	// CSL.Hoare (prog : Program) (I : GlobalState -> Prop) (P : Assertion) (s : Stmt) (Q : Assertion) : Prop
	if err := env.AddDef(Hoare, kArrows(progTy, gPredTy, assnTy, stmtTy, assnTy, tProp),
		kLam("p", progTy, kLam("I", gPredTy, kLam("P", assnTy, kLam("s", stmtTy, kLam("Q", assnTy,
			kPi("tid", natTy, kPi("l", locTy, kPi("g", gTy, kPi("m", maskTy,
				kArrows(
					kernel.App(kVar(7), kVar(1)),
					kApps(kVar(6), kVar(1), kVar(0)),
					kPi("c'", cfgTy, kernel.Arrow(
						kApps(kConst(opsem.Step), kVar(9), kVar(4), kApps(kConst(opsem.ConfigRunning), kVar(6), kVar(3), kVar(2)), kVar(0)),
						kApps(kConst(CfgStepOK), kVar(8), kVar(5), kVar(0)),
					)),
				),
			)))),
		))))), nil); err != nil {
		return err
	}

	// Helper constructors for StepView inductives.
	runCfg := func(s, l, g kernel.Term) kernel.Term {
		return kApps(kConst(opsem.ConfigRunning), s, l, g)
	}
	valListTy := kList(valTy)
	frameTy := kConst(opsem.CallFrameType)
	frameListTy := kList(frameTy)
	_ = valListTy
	_ = frameListTy
	mkLoc := func(h, ds, p, vc, fs kernel.Term) kernel.Term {
		return kApps(kConst(opsem.LocalStateMk), h, ds, p, vc, fs)
	}
	mkG := func(h, ms, cs, av, ps, na, obs kernel.Term) kernel.Term {
		return kApps(kConst(opsem.GlobalStateMk), h, ms, cs, av, ps, na, obs)
	}
	mkAcc := func(tid, addr, kind, tm kernel.Term) kernel.Term {
		return kApps(kConst(opsem.AccessMk), tid, addr, kind, tm)
	}
	evalW := func(h, gh, e, res kernel.Term) kernel.Term {
		return kApps(kConst(opsem.EvalEq), h, gh, e, res)
	}
	evalLW := func(h, gh, es, res kernel.Term) kernel.Term {
		return kApps(kConst(opsem.EvalListEq), h, gh, es, res)
	}
	raceW := func(ps, vc, acc, res kernel.Term) kernel.Term {
		return kApps(kConst(opsem.HasRaceEq), ps, vc, acc, res)
	}

	// 1. CSL.LockStepView
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: LockStepView,
		Type: kArrows(natTy, exprTy, locTy, gTy, cfgTy, tProp),
		Ctors: []kernel.CtorDecl{{
			Name: LockStepViewMk,
			Type: forall([]bnd{
				{"tid", natTy}, {"muE", exprTy}, {"addr", natTy}, {"relVC", vcTy},
				{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
				{"gh", heapTy}, {"ms", muMapTy}, {"ms'", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
			}, func(v func(string) kernel.Term) kernel.Term {
				return arrows([]kernel.Term{
					evalW(v("lh"), v("gh"), v("muE"), kSome(valTy, kernel.App(kConst(opsem.ValMutex), v("addr")))),
					kApps(kConst(opsem.MutexLookupEq), v("ms"), v("addr"), kSome(muTy, kernel.App(kConst(opsem.MutexUnlocked), v("relVC")))),
					kApps(kConst(opsem.VCJoinEq), v("vc"), v("relVC"), v("vcJ")),
					kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
					kApps(kConst(opsem.MutexWriteEq), v("ms"), v("addr"), kernel.App(kConst(opsem.MutexLocked), v("tid")), v("ms'")),
				}, kApps(kConst(LockStepView), v("tid"), v("muE"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs")),
					runCfg(kConst(opsem.StmtSkip), mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")), mkG(v("gh"), v("ms'"), v("cs"), v("av"), v("ps"), v("na"), v("obs")))))
			}),
		}},
	}); err != nil {
		return err
	}

	// 2. CSL.UnlockStepView
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: UnlockStepView,
		Type: kArrows(natTy, exprTy, locTy, gTy, cfgTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: UnlockStepViewOk, Type: forall([]bnd{
				{"tid", natTy}, {"muE", exprTy}, {"addr", natTy},
				{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
				{"gh", heapTy}, {"ms", muMapTy}, {"ms'", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
			}, func(v func(string) kernel.Term) kernel.Term {
				return arrows([]kernel.Term{
					evalW(v("lh"), v("gh"), v("muE"), kSome(valTy, kernel.App(kConst(opsem.ValMutex), v("addr")))),
					kApps(kConst(opsem.MutexLookupEq), v("ms"), v("addr"), kSome(muTy, kernel.App(kConst(opsem.MutexLocked), v("tid")))),
					kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
					kApps(kConst(opsem.MutexWriteEq), v("ms"), v("addr"), kernel.App(kConst(opsem.MutexUnlocked), v("vc'")), v("ms'")),
				}, kApps(kConst(UnlockStepView), v("tid"), v("muE"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs")),
					runCfg(kConst(opsem.StmtSkip), mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")), mkG(v("gh"), v("ms'"), v("cs"), v("av"), v("ps"), v("na"), v("obs")))))
			})},
			{Name: UnlockStepViewUB, Type: forall([]bnd{
				{"tid", natTy}, {"muE", exprTy}, {"addr", natTy}, {"relVC", vcTy}, {"l", locTy}, {"g", gTy},
			}, func(v func(string) kernel.Term) kernel.Term {
				return arrows([]kernel.Term{
					evalW(kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("muE"), kSome(valTy, kernel.App(kConst(opsem.ValMutex), v("addr")))),
					kApps(kConst(opsem.MutexLookupEq), kernel.App(kConst(opsem.GlobalMutexes), v("g")), v("addr"), kSome(muTy, kernel.App(kConst(opsem.MutexUnlocked), v("relVC")))),
				}, kApps(kConst(UnlockStepView), v("tid"), v("muE"), v("l"), v("g"), kConst(opsem.ConfigUB)))
			})},
			{Name: UnlockStepViewOther, Type: forall([]bnd{
				{"tid", natTy}, {"other", natTy}, {"muE", exprTy}, {"addr", natTy}, {"l", locTy}, {"g", gTy},
			}, func(v func(string) kernel.Term) kernel.Term {
				return arrows([]kernel.Term{
					evalW(kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("muE"), kSome(valTy, kernel.App(kConst(opsem.ValMutex), v("addr")))),
					kApps(kConst(opsem.MutexLookupEq), kernel.App(kConst(opsem.GlobalMutexes), v("g")), v("addr"), kSome(muTy, kernel.App(kConst(opsem.MutexLocked), v("other")))),
					kApps(kConst(opsem.NotTidEq), v("tid"), v("other"), kConst(opsem.BoolTrue)),
				}, kApps(kConst(UnlockStepView), v("tid"), v("muE"), v("l"), v("g"), kConst(opsem.ConfigUB)))
			})},
		},
	}); err != nil {
		return err
	}

	// 3. CSL.AtomicLoadStepView
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: AtomicLoadStepView,
		Type: kArrows(natTy, natTy, natTy, locTy, gTy, cfgTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: AtomicLoadStepViewOk, Type: forall([]bnd{
				{"tid", natTy}, {"dst", natTy}, {"addr", natTy}, {"val", valTy},
				{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"avc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
				{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
			}, func(v func(string) kernel.Term) kernel.Term {
				acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccAtomicRead), v("tm"))
				return arrows([]kernel.Term{
					kApps(kConst(opsem.HeapLookupEq), v("gh"), v("addr"), kSome(valTy, v("val"))),
					kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), v("val"), v("lh'")),
					kApps(kConst(opsem.VCMapGetEq), v("av"), v("addr"), v("avc")),
					kApps(kConst(opsem.VCJoinEq), v("vc"), v("avc"), v("vcJ")),
					kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
					kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
					raceW(v("ps"), v("vc'"), acc, kConst(opsem.BoolFalse)),
				}, kApps(kConst(AtomicLoadStepView), v("tid"), v("dst"), v("addr"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs")),
					runCfg(kConst(opsem.StmtSkip), mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")), mkG(v("gh"), v("ms"), v("cs"), v("av"), kCons(accTy, acc, v("ps")), v("na"), v("obs")))))
			})},
			{Name: AtomicLoadStepViewR, Type: forall([]bnd{
				{"tid", natTy}, {"dst", natTy}, {"addr", natTy},
				{"avc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
			}, func(v func(string) kernel.Term) kernel.Term {
				acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccAtomicRead), v("tm"))
				return arrows([]kernel.Term{
					kApps(kConst(opsem.VCMapGetEq), kernel.App(kConst(opsem.GlobalAtomicVC), v("g")), v("addr"), v("avc")),
					kApps(kConst(opsem.VCJoinEq), kernel.App(kConst(opsem.LocalVC), v("l")), v("avc"), v("vcJ")),
					kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
					kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
					raceW(kernel.App(kConst(opsem.GlobalPending), v("g")), v("vc'"), acc, kConst(opsem.BoolTrue)),
				}, kApps(kConst(AtomicLoadStepView), v("tid"), v("dst"), v("addr"), v("l"), v("g"), kConst(opsem.ConfigUB)))
			})},
		},
	}); err != nil {
		return err
	}

	// 4. CSL.AtomicStoreStepView
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: AtomicStoreStepView,
		Type: kArrows(natTy, natTy, exprTy, locTy, gTy, cfgTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: AtomicStoreStepViewOk, Type: forall([]bnd{
				{"tid", natTy}, {"addr", natTy}, {"ve", exprTy}, {"val", valTy},
				{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
				{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"oldAvc", vcTy}, {"newAvc", vcTy}, {"av'", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
			}, func(v func(string) kernel.Term) kernel.Term {
				acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccAtomicWrite), v("tm"))
				return arrows([]kernel.Term{
					evalW(v("lh"), v("gh"), v("ve"), kSome(valTy, v("val"))),
					kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
					kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
					raceW(v("ps"), v("vc'"), acc, kConst(opsem.BoolFalse)),
					kApps(kConst(opsem.HeapWriteEq), v("gh"), v("addr"), v("val"), v("gh'")),
					kApps(kConst(opsem.VCMapGetEq), v("av"), v("addr"), v("oldAvc")),
					kApps(kConst(opsem.VCJoinEq), v("oldAvc"), v("vc'"), v("newAvc")),
					kApps(kConst(opsem.VCMapSetEq), v("av"), v("addr"), v("newAvc"), v("av'")),
				}, kApps(kConst(AtomicStoreStepView), v("tid"), v("addr"), v("ve"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs")),
					runCfg(kConst(opsem.StmtSkip), mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")), mkG(v("gh'"), v("ms"), v("cs"), v("av'"), kCons(accTy, acc, v("ps")), v("na"), v("obs")))))
			})},
			{Name: AtomicStoreStepViewR, Type: forall([]bnd{
				{"tid", natTy}, {"addr", natTy}, {"ve", exprTy}, {"vc'", vcTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
			}, func(v func(string) kernel.Term) kernel.Term {
				acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccAtomicWrite), v("tm"))
				return arrows([]kernel.Term{
					kApps(kConst(opsem.VCTickEq), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("vc'")),
					kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
					raceW(kernel.App(kConst(opsem.GlobalPending), v("g")), v("vc'"), acc, kConst(opsem.BoolTrue)),
				}, kApps(kConst(AtomicStoreStepView), v("tid"), v("addr"), v("ve"), v("l"), v("g"), kConst(opsem.ConfigUB)))
			})},
		},
	}); err != nil {
		return err
	}

	// 5. CSL.ChanSendStepView
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: ChanSendStepView,
		Type: kArrows(natTy, exprTy, exprTy, locTy, gTy, cfgTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: ChanSendStepViewOk, Type: forall([]bnd{
				{"tid", natTy}, {"chE", exprTy}, {"vE", exprTy}, {"addr", natTy}, {"val", valTy},
				{"cap", natTy}, {"buf", kList(chEntryTy)}, {"closeVC", vcTy},
				{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
				{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"cs'", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
			}, func(v func(string) kernel.Term) kernel.Term {
				newBuf := kApps(kConst(opsem.ListAppend), chEntryTy, v("buf"), kCons(chEntryTy, kPair(valTy, vcTy, v("val"), v("vc'")), kNil(chEntryTy)))
				return arrows([]kernel.Term{
					evalW(v("lh"), v("gh"), v("chE"), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
					evalW(v("lh"), v("gh"), v("vE"), kSome(valTy, v("val"))),
					kApps(kConst(opsem.ChanLookupEq), v("cs"), v("addr"), kSome(chTy, kApps(kConst(opsem.ChanStateMk), v("cap"), kConst(opsem.BoolFalse), v("buf"), v("closeVC")))),
					kApps(kConst(opsem.LenLtbEq), v("buf"), v("cap"), kConst(opsem.BoolTrue)),
					kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
					kApps(kConst(opsem.ChanWriteEq), v("cs"), v("addr"), kApps(kConst(opsem.ChanStateMk), v("cap"), kConst(opsem.BoolFalse), newBuf, v("closeVC")), v("cs'")),
				}, kApps(kConst(ChanSendStepView), v("tid"), v("chE"), v("vE"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs")),
					runCfg(kConst(opsem.StmtSkip), mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")), mkG(v("gh"), v("ms"), v("cs'"), v("av"), v("ps"), v("na"), v("obs")))))
			})},
			{Name: ChanSendStepViewUB, Type: forall([]bnd{
				{"tid", natTy}, {"chE", exprTy}, {"vE", exprTy}, {"addr", natTy},
				{"cap", natTy}, {"buf", kList(chEntryTy)}, {"closeVC", vcTy}, {"l", locTy}, {"g", gTy},
			}, func(v func(string) kernel.Term) kernel.Term {
				return arrows([]kernel.Term{
					evalW(kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("chE"), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
					kApps(kConst(opsem.ChanLookupEq), kernel.App(kConst(opsem.GlobalChans), v("g")), v("addr"), kSome(chTy, kApps(kConst(opsem.ChanStateMk), v("cap"), kConst(opsem.BoolTrue), v("buf"), v("closeVC")))),
				}, kApps(kConst(ChanSendStepView), v("tid"), v("chE"), v("vE"), v("l"), v("g"), kConst(opsem.ConfigUB)))
			})},
		},
	}); err != nil {
		return err
	}

	// 6. CSL.ChanRecvStepView
	if err := env.AddInductive(kernel.InductiveDecl{
		Name: ChanRecvStepView,
		Type: kArrows(natTy, natTy, tyTy, exprTy, locTy, gTy, cfgTy, tProp),
		Ctors: []kernel.CtorDecl{
			{Name: ChanRecvStepViewRecv, Type: forall([]bnd{
				{"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"chE", exprTy}, {"addr", natTy},
				{"cap", natTy}, {"closed", boolTy}, {"val", valTy}, {"msgVC", vcTy}, {"rest", kList(chEntryTy)}, {"closeVC", vcTy},
				{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
				{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"cs'", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
			}, func(v func(string) kernel.Term) kernel.Term {
				return arrows([]kernel.Term{
					evalW(v("lh"), v("gh"), v("chE"), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
					kApps(kConst(opsem.ChanLookupEq), v("cs"), v("addr"), kSome(chTy, kApps(kConst(opsem.ChanStateMk), v("cap"), v("closed"), kCons(chEntryTy, kPair(valTy, vcTy, v("val"), v("msgVC")), v("rest")), v("closeVC")))),
					kApps(kConst(opsem.VCJoinEq), v("vc"), v("msgVC"), v("vcJ")),
					kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
					kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), v("val"), v("lh'")),
					kApps(kConst(opsem.ChanWriteEq), v("cs"), v("addr"), kApps(kConst(opsem.ChanStateMk), v("cap"), v("closed"), v("rest"), v("closeVC")), v("cs'")),
				}, kApps(kConst(ChanRecvStepView), v("tid"), v("dst"), v("dstTy"), v("chE"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs")),
					runCfg(kConst(opsem.StmtSkip), mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")), mkG(v("gh"), v("ms"), v("cs'"), v("av"), v("ps"), v("na"), v("obs")))))
			})},
			{Name: ChanRecvStepViewClos, Type: forall([]bnd{
				{"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"chE", exprTy}, {"addr", natTy},
				{"cap", natTy}, {"closeVC", vcTy},
				{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
				{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
			}, func(v func(string) kernel.Term) kernel.Term {
				return arrows([]kernel.Term{
					evalW(v("lh"), v("gh"), v("chE"), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
					kApps(kConst(opsem.ChanLookupEq), v("cs"), v("addr"), kSome(chTy, kApps(kConst(opsem.ChanStateMk), v("cap"), kConst(opsem.BoolTrue), kNil(chEntryTy), v("closeVC")))),
					kApps(kConst(opsem.VCJoinEq), v("vc"), v("closeVC"), v("vcJ")),
					kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
					kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), kConst(opsem.ValNil), v("lh'")),
				}, kApps(kConst(ChanRecvStepView), v("tid"), v("dst"), v("dstTy"), v("chE"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs")),
					runCfg(kConst(opsem.StmtSkip), mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")), mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs")))))
			})},
			{Name: ChanRecvStepViewLoc, Type: forall([]bnd{
				{"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"chE", exprTy}, {"v", valTy},
				{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
				{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
			}, func(v func(string) kernel.Term) kernel.Term {
				rhs := kernel.App(kConst(opsem.ExprRecv), v("chE"))
				return arrows([]kernel.Term{
					kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
					kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), rhs, v("ps'")),
					evalW(v("lh"), v("gh"), rhs, kSome(valTy, v("v"))),
					kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), v("v"), v("lh'")),
				}, kApps(kConst(ChanRecvStepView), v("tid"), v("dst"), v("dstTy"), v("chE"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs")),
					runCfg(kConst(opsem.StmtSkip), mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")), mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))))
			})},
			{Name: ChanRecvStepViewRace, Type: forall([]bnd{
				{"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"chE", exprTy}, {"l", locTy}, {"g", gTy},
			}, func(v func(string) kernel.Term) kernel.Term {
				rhs := kernel.App(kConst(opsem.ExprRecv), v("chE"))
				return arrows([]kernel.Term{
					kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), rhs),
				}, kApps(kConst(ChanRecvStepView), v("tid"), v("dst"), v("dstTy"), v("chE"), v("l"), v("g"), kConst(opsem.ConfigUB)))
			})},
		},
	}); err != nil {
		return err
	}

	// Build AssignRecvShape helper (lhs = Expr.ident dst dstTy && rhs = Expr.recv chE => ChanRecvStepView, else True).
	// Expr constructors (18):
	//   0 invalid, 1 ident(nat,ty), 2 global(nat,ty), 3 lit(lit), 4 nil(ty),
	//   5 binary(op,e1,e2), 6 unary(op,e), 7 call(ck,nat,ao,list e),
	//   8 selector(e,nat), 9 index(e1,e2), 10 conv(ty,e), 11 makeChan(ty,nat),
	//   12 closure(nat), 13 recv(e), 14 recover, 15 panic(e), 16 close(e), 17 other(nat).
	const assignRecvShape = "CSL.AssignRecvShape"
	litTy := kConst(opsem.LitType)
	binOpTy := kConst(opsem.BinOpType)
	unOpTy := kConst(opsem.UnOpType)
	ckTy := kConst(opsem.CallKindType)
	aoTy := kConst(opsem.AtomicOpType)
	tTrue := kConst(opsem.TrueType)
	exprRec := func(target kernel.Term, onIdent, onRecv func(v func(string) kernel.Term) kernel.Term) kernel.Term {
		// Wait: onIdent and onRecv are mutually exclusive across the two uses below.
		motive := kLam("_", exprTy, tProp)
		args := []kernel.Term{motive}
		// 0 invalid
		args = append(args, tTrue)
		// 1 ident (id : Nat) (ty : Type)
		if onIdent != nil {
			args = append(args, kLam("id", natTy, kLam("ty", tyTy, onIdent(func(n string) kernel.Term {
				if n == "id" {
					return kVar(1)
				}
				return kVar(0)
			}))))
		} else {
			args = append(args, kLam("_", natTy, kLam("_", tyTy, tTrue)))
		}
		// 2 global
		args = append(args, kLam("_", natTy, kLam("_", tyTy, tTrue)))
		// 3 lit
		args = append(args, kLam("_", litTy, tTrue))
		// 4 nil
		args = append(args, kLam("_", tyTy, tTrue))
		// 5 binary (op e1 e2 ih1 ih2)
		args = append(args, kLam("_", binOpTy, kLam("_", exprTy, kLam("_", exprTy, kLam("_", tProp, kLam("_", tProp, tTrue))))))
		// 6 unary (op e ih)
		args = append(args, kLam("_", unOpTy, kLam("_", exprTy, kLam("_", tProp, tTrue))))
		// 7 call (ck id ao args)
		args = append(args, kLam("_", ckTy, kLam("_", natTy, kLam("_", aoTy, kLam("_", kList(exprTy), tTrue)))))
		// 8 selector (e id ih)
		args = append(args, kLam("_", exprTy, kLam("_", natTy, kLam("_", tProp, tTrue))))
		// 9 index (e1 e2 ih1 ih2)
		args = append(args, kLam("_", exprTy, kLam("_", exprTy, kLam("_", tProp, kLam("_", tProp, tTrue)))))
		// 10 conv (ty e ih)
		args = append(args, kLam("_", tyTy, kLam("_", exprTy, kLam("_", tProp, tTrue))))
		// 11 makeChan (ty cap)
		args = append(args, kLam("_", tyTy, kLam("_", natTy, tTrue)))
		// 12 closure (id)
		args = append(args, kLam("_", natTy, tTrue))
		// 13 recv (chE ih)
		if onRecv != nil {
			args = append(args, kLam("chE", exprTy, kLam("_ih", tProp, onRecv(func(n string) kernel.Term {
				return kVar(1)
			}))))
		} else {
			args = append(args, kLam("_", exprTy, kLam("_", tProp, tTrue)))
		}
		// 14 recover
		args = append(args, tTrue)
		// 15 panic (e ih)
		args = append(args, kLam("_", exprTy, kLam("_", tProp, tTrue)))
		// 16 close (e ih)
		args = append(args, kLam("_", exprTy, kLam("_", tProp, tTrue)))
		// 17 other (id)
		args = append(args, kLam("_", natTy, tTrue))
		args = append(args, target)
		return kApps(kConst(opsem.ExprRec, lOne), args...)
	}
	if err := env.AddDef(assignRecvShape, kArrows(natTy, exprTy, exprTy, locTy, gTy, cfgTy, tProp),
		kLam("tid", natTy, kLam("lhs", exprTy, kLam("rhs", exprTy, kLam("l", locTy, kLam("g", gTy, kLam("c2", cfgTy,
			// 0=c2, 1=g, 2=l, 3=rhs, 4=lhs, 5=tid
			exprRec(kVar(4),
				// onIdent adds (id, ty) -> +2: 0=ty, 1=id, 2=c2, 3=g, 4=l, 5=rhs, 6=lhs, 7=tid
				func(vi func(string) kernel.Term) kernel.Term {
					return exprRec(kVar(5), nil,
						// onRecv adds (chE, ih) -> +2: 0=ih, 1=chE, 2=ty, 3=id, 4=c2, 5=g, 6=l, 7=rhs, 8=lhs, 9=tid
						func(vr func(string) kernel.Term) kernel.Term {
							return kApps(kConst(ChanRecvStepView), kVar(9), kVar(3), kVar(2), vr("chE"), kVar(6), kVar(5), kVar(4))
						})
				},
				nil),
		)))))), nil); err != nil {
		return err
	}

	// CSL.StepShape (tid : Nat) (c1 c2 : Config) : Prop
	// Stmt constructors (24):
	//   0 skip, 1 decl(nat,ty,opt e), 2 assign(e1,e2), 3 expr(e), 4 seq(s1,s2),
	//   5 if(e,s1,s2), 6 for(opt e,s), 7 select(arms), 8 return(opt e), 9 returnRun(opt e),
	//   10 send(e1,e2), 11 close(e), 12 go(nat,list e), 13 defer(nat,list e),
	//   14 panic(e), 15 panicRun(e), 16 lock(e), 17 unlock(e),
	//   18 atomicStore(nat,e), 19 atomicLoad(nat,nat), 20 atomicAdd(nat,nat,e),
	//   21 atomicCAS(nat,nat,e1,e2), 22 label(nat,s), 23 branch(nat).
	stmtRec := func(target kernel.Term, handlers map[int]kernel.Term) kernel.Term {
		motive := kLam("_", stmtTy, tProp)
		defaults := []kernel.Term{
			/* 0 skip */ kConst(opsem.FalseType),
			/* 1 decl */ kLam("_", natTy, kLam("_", tyTy, kLam("_", optExprTy, tTrue))),
			/* 2 assign */ kLam("_", exprTy, kLam("_", exprTy, tTrue)),
			/* 3 expr */ kLam("_", exprTy, tTrue),
			/* 4 seq */ kLam("_", stmtTy, kLam("_", stmtTy, kLam("_", tProp, kLam("_", tProp, tTrue)))),
			/* 5 if */ kLam("_", exprTy, kLam("_", stmtTy, kLam("_", stmtTy, kLam("_", tProp, kLam("_", tProp, tTrue))))),
			/* 6 for */ kLam("_", optExprTy, kLam("_", stmtTy, kLam("_", tProp, tTrue))),
			/* 7 select */ kLam("_", kList(armTy), tTrue),
			/* 8 return */ kLam("_", kList(exprTy), tTrue),
			/* 9 returnRun */ kLam("_", kList(exprTy), tTrue),
			/* 10 send */ kLam("_", exprTy, kLam("_", exprTy, tTrue)),
			/* 11 close */ kLam("_", exprTy, tTrue),
			/* 12 go */ kLam("_", natTy, kLam("_", kList(exprTy), tTrue)),
			/* 13 defer */ kLam("_", natTy, kLam("_", kList(exprTy), tTrue)),
			/* 14 panic */ kLam("_", exprTy, tTrue),
			/* 15 panicRun */ kLam("_", exprTy, tTrue),
			/* 16 lock */ kLam("_", exprTy, tTrue),
			/* 17 unlock */ kLam("_", exprTy, tTrue),
			/* 18 atomicStore */ kLam("_", natTy, kLam("_", exprTy, tTrue)),
			/* 19 atomicLoad */ kLam("_", natTy, kLam("_", natTy, tTrue)),
			/* 20 atomicAdd */ kLam("_", natTy, kLam("_", natTy, kLam("_", exprTy, tTrue))),
			/* 21 atomicCAS */ kLam("_", natTy, kLam("_", natTy, kLam("_", exprTy, kLam("_", exprTy, tTrue)))),
			/* 22 label */ kLam("_", natTy, kLam("_", stmtTy, kLam("_", tProp, tTrue))),
			/* 23 branch */ kLam("_", natTy, tTrue),
			/* 24 assert */ kLam("_", exprTy, tTrue),
			/* 25 observe */ kLam("_", kList(exprTy), tTrue),
			/* 26 call */ kLam("_", kList(natTy), kLam("_", natTy, kLam("_", kList(exprTy), tTrue))),
			/* 27 callRun */ kLam("_", kList(natTy), kLam("_", stmtTy, kLam("_", tProp, tTrue))),
			/* 28 forRun */ kLam("_", optExprTy, kLam("_", stmtTy, kLam("_", stmtTy, kLam("_", tProp, kLam("_", tProp, tTrue))))),
			/* 29 recvOk */ kLam("_", natTy, kLam("_", natTy, kLam("_", exprTy, tTrue))),
			/* 30 allocStruct */ kLam("_", natTy, kLam("_", natTy, tTrue)),
			/* 31 initMutex */ kLam("_", exprTy, kLam("_", natTy, tTrue)),
			/* 32 makeSlice */ kLam("_", natTy, kLam("_", exprTy, kLam("_", tyTy, tTrue))),
			/* 33 len */ kLam("_", natTy, kLam("_", exprTy, tTrue)),
			/* 34 copy */ kLam("_", exprTy, kLam("_", exprTy, tTrue)),
			/* 35 atomicLoadPtr */ kLam("_", natTy, kLam("_", exprTy, kLam("_", natTy, tTrue))),
			/* 36 atomicAddPtr */ kLam("_", natTy, kLam("_", exprTy, kLam("_", natTy, kLam("_", exprTy, tTrue)))),
		}
		for i, h := range handlers {
			defaults[i] = h
		}
		args := make([]kernel.Term, 0, len(defaults)+2)
		args = append(args, motive)
		args = append(args, defaults...)
		args = append(args, target)
		return kApps(kConst(opsem.StmtRec, lOne), args...)
	}
	if err := env.AddDef(StepShape, kArrows(natTy, cfgTy, cfgTy, tProp),
		kLam("tid", natTy, kLam("c1", cfgTy, kLam("c2", cfgTy,
			kApps(kConst(opsem.ConfigType+".rec", lOne),
				kLam("_", cfgTy, tProp),
				// running s l g: 0=g, 1=l, 2=s, 3=c2, 4=c1, 5=tid
				kLam("s", stmtTy, kLam("l", locTy, kLam("g", gTy,
					stmtRec(kVar(2), map[int]kernel.Term{
						// 2 assign lhs rhs -> +2: 0=rhs, 1=lhs, 2=g, 3=l, 4=s, 5=c2, 6=c1, 7=tid
						2: kLam("lhs", exprTy, kLam("rhs", exprTy,
							kApps(kConst(assignRecvShape), kVar(7), kVar(1), kVar(0), kVar(3), kVar(2), kVar(5)))),
						// 10 send chE vE -> +2
						10: kLam("chE", exprTy, kLam("vE", exprTy,
							kApps(kConst(ChanSendStepView), kVar(7), kVar(1), kVar(0), kVar(3), kVar(2), kVar(5)))),
						// 16 lock muE -> +1
						16: kLam("muE", exprTy,
							kApps(kConst(LockStepView), kVar(6), kVar(0), kVar(2), kVar(1), kVar(4))),
						// 17 unlock muE -> +1
						17: kLam("muE", exprTy,
							kApps(kConst(UnlockStepView), kVar(6), kVar(0), kVar(2), kVar(1), kVar(4))),
						// 18 atomicStore addr ve -> +2
						18: kLam("addr", natTy, kLam("ve", exprTy,
							kApps(kConst(AtomicStoreStepView), kVar(7), kVar(1), kVar(0), kVar(3), kVar(2), kVar(5)))),
						// 19 atomicLoad dst addr -> +2
						19: kLam("dst", natTy, kLam("addr", natTy,
							kApps(kConst(AtomicLoadStepView), kVar(7), kVar(1), kVar(0), kVar(3), kVar(2), kVar(5)))),
					}),
				))),
				tTrue,
				kLam("_", valTy, kLam("_", gTy, tTrue)),
				kLam("_", valTy, kLam("_", gTy, tTrue)),
				kVar(1),
			),
		))), nil); err != nil {
		return err
	}

	// Prove pure separation logic theorems!
	if err := proveCSLPureTheorems(env, natTy, boolTy, valTy, gTy, maskTy, assnTy, muTy, vcTy); err != nil {
		return err
	}

	// Prove CSL.StepSoundShape via CoreGo.Step.rec (once!).
	if err := proveStepSoundShape(env, natTy, boolTy, tyTy, exprTy, stmtTy, valTy, optExprTy, heapTy, muTy, muMapTy, chTy, chMapTy, vcTy, vcMapTy, accTy, accListTy, chEntryTy, deferTy, deferListTy, panicTy, locTy, gTy, cfgTy, funcTy, progTy, armTy, runCfg, mkLoc, mkG, mkAcc, evalW, evalLW, raceW); err != nil {
		return err
	}

	// Prove CSL.SkipNoStep, CSL.HoareSkip, CSL.HoareConseq, CSL.HoareFrame,
	// CSL.HoareLock, CSL.HoareUnlock, CSL.HoareAtomicLoad, CSL.HoareAtomicStore,
	// CSL.HoareChanSend, CSL.HoareChanRecv!
	if err := proveHoareRules(env, natTy, boolTy, tyTy, exprTy, stmtTy, valTy, gTy, locTy, cfgTy, progTy, gPredTy, maskTy, assnTy, vcTy, muTy, chTy, heapTy, muMapTy, chMapTy, vcMapTy, accTy, accListTy, chEntryTy, deferListTy, panicTy, valPredTy, runCfg, mkLoc, mkG, mkAcc, evalW, raceW); err != nil {
		return err
	}

	// Prove CSL.AdequacyTheorem, CSL.AdequacyInfTrace, CSL.AdequacyModular!
	if err := proveAdequacyTheorems(env, natTy, valTy, gTy, locTy, stmtTy, exprTy, cfgTy, thTy, sysTy, sysCfgTy, progTy, gPredTy, maskTy, assnTy, vcTy, deferListTy, panicTy, heapTy); err != nil {
		return err
	}

	return nil
}

func proveCSLPureTheorems(env *kernel.Env, natTy, boolTy, valTy, gTy, maskTy, assnTy, muTy, vcTy kernel.Term) error {
	// Helper: true ≠ false
	trueNeFalse := kLam("h", kEq(boolTy, kConst(opsem.BoolTrue), kConst(opsem.BoolFalse)),
		kApps(kConst("Eq.rec", lOne, lZero), boolTy, kConst(opsem.BoolTrue),
			kLam("x", boolTy, kLam("_", kEq(boolTy, kConst(opsem.BoolTrue), kVar(0)),
				kApps(kConst(opsem.BoolRec, lOne), kLam("_", boolTy, tProp), kConst(opsem.FalseType), kConst(opsem.TrueType), kVar(1)))),
			kConst(opsem.TrueIntro), kConst(opsem.BoolFalse), kVar(0)))

	sepBody := func(P, Q, g, m, m1, m2 kernel.Term) kernel.Term {
		return kAnd(
			kApps(kConst(Disjoint), m1, m2),
			kAnd(
				kPi("a", natTy, kEq(boolTy, kernel.App(kShift(m, 1), kVar(0)), kApps(kConst(Union), kShift(m1, 1), kShift(m2, 1), kVar(0)))),
				kAnd(kApps(P, g, m1), kApps(Q, g, m2)),
			),
		)
	}
	ptsToRest := func(addr, m kernel.Term) kernel.Term {
		return kAnd(
			kEq(boolTy, kernel.App(m, addr), kConst(opsem.BoolTrue)),
			kPi("a", natTy, kernel.Arrow(
				kApps(kConst(opsem.Ne, lOne), natTy, kVar(0), kShift(addr, 1)),
				kEq(boolTy, kernel.App(kShift(m, 1), kVar(0)), kConst(opsem.BoolFalse)),
			)),
		)
	}

	// 1. CSL.PtsToExclusive
	if err := proveAndAdd(env, PtsToExclusive, ptsToExclusiveProp(),
		kLam("g", gTy, kLam("m", maskTy, kLam("addr", natTy, kLam("v1", valTy, kLam("v2", valTy,
			kLam("h", kApps(kConst(Sep), kApps(kConst(PtsTo), kVar(2), kVar(1)), kApps(kConst(PtsTo), kVar(2), kVar(0)), kVar(4), kVar(3)),
				// 0=h, 1=v2, 2=v1, 3=addr, 4=m, 5=g
				func() kernel.Term {
					// Inside m1Body: 0=hm1 (type uses +0 relative to m1), then inside body +1 relative to m1!
					mkM2 := func(sh int) kernel.Term {
						// Relative to 0=h: v2=1, v1=2, addr=3, m=4, g=5; +1 for m1; +1 for m2
						return kLam("m2", maskTy,
							sepBody(kApps(kConst(PtsTo), kVar(5+sh), kVar(4+sh)), kApps(kConst(PtsTo), kVar(5+sh), kVar(3+sh)), kVar(7+sh), kVar(6+sh), kVar(1+sh), kVar(0)))
					}
					m1Pred := kLam("m1", maskTy, kExists(maskTy, mkM2(0)))
					m2Body := kLam("m2", maskTy, kLam("hPair",
						sepBody(kApps(kConst(PtsTo), kVar(6), kVar(5)), kApps(kConst(PtsTo), kVar(6), kVar(4)), kVar(8), kVar(7), kVar(2), kVar(0)),
						// 0=hPair, 1=m2, 2=hm1, 3=m1, 4=h, 5=v2, 6=v1, 7=addr, 8=m, 9=g
						func() kernel.Term {
							P1 := kApps(kConst(PtsTo), kVar(7), kVar(6))
							P2 := kApps(kConst(PtsTo), kVar(7), kVar(5))
							uEq := kPi("a", natTy, kEq(boolTy, kernel.App(kVar(9), kVar(0)), kApps(kConst(Union), kVar(4), kVar(2), kVar(0))))
							pq := kAnd(kApps(P1, kVar(9), kVar(3)), kApps(P2, kVar(9), kVar(1)))
							hDisj := kAndLeft(kApps(kConst(Disjoint), kVar(3), kVar(1)), kAnd(uEq, pq), kVar(0))
							hPQ := kAndRight(uEq, pq, kAndRight(kApps(kConst(Disjoint), kVar(3), kVar(1)), kAnd(uEq, pq), kVar(0)))
							hP1 := kAndLeft(kApps(P1, kVar(9), kVar(3)), kApps(P2, kVar(9), kVar(1)), hPQ)
							hP2 := kAndRight(kApps(P1, kVar(9), kVar(3)), kApps(P2, kVar(9), kVar(1)), hPQ)
							lk1 := kEq(kOpt(valTy), kApps(kConst(opsem.HeapLookup), kernel.App(kConst(opsem.GlobalHeap), kVar(9)), kVar(7)), kSome(valTy, kVar(6)))
							lk2 := kEq(kOpt(valTy), kApps(kConst(opsem.HeapLookup), kernel.App(kConst(opsem.GlobalHeap), kVar(9)), kVar(7)), kSome(valTy, kVar(5)))
							m1t := kEq(boolTy, kernel.App(kVar(3), kVar(7)), kConst(opsem.BoolTrue))
							m2t := kEq(boolTy, kernel.App(kVar(1), kVar(7)), kConst(opsem.BoolTrue))
							tail1 := kPi("a", natTy, kernel.Arrow(kApps(kConst(opsem.Ne, lOne), natTy, kVar(0), kVar(8)), kEq(boolTy, kernel.App(kVar(4), kVar(0)), kConst(opsem.BoolFalse))))
							tail2 := kPi("a", natTy, kernel.Arrow(kApps(kConst(opsem.Ne, lOne), natTy, kVar(0), kVar(8)), kEq(boolTy, kernel.App(kVar(2), kVar(0)), kConst(opsem.BoolFalse))))
							_ = ptsToRest
							hm1t := kAndLeft(m1t, tail1, kAndRight(lk1, kAnd(m1t, tail1), hP1))
							hm2t := kAndLeft(m2t, tail2, kAndRight(lk2, kAnd(m2t, tail2), hP2))
							return kApps(hDisj, kVar(7), kAndIntro(m1t, m2t, hm1t, hm2t))
						}()))
					m1Body := kLam("m1", maskTy, kLam("hm1", kExists(maskTy, mkM2(0)),
						kExistsRec(maskTy, mkM2(1), kConst(opsem.FalseType), m2Body, kVar(0))))
					return kExistsRec(maskTy, m1Pred, kConst(opsem.FalseType), m1Body, kVar(0))
				}(),
			),
		))))),
	); err != nil {
		return err
	}

	// 2. CSL.SepComm
	if err := proveAndAdd(env, SepComm, sepCommProp(),
		kLam("P", assnTy, kLam("Q", assnTy, kLam("g", gTy, kLam("m", maskTy,
			kLam("h", kApps(kConst(Sep), kVar(3), kVar(2), kVar(1), kVar(0)),
				// 0=h, 1=m, 2=g, 3=Q, 4=P
				func() kernel.Term {
					mkM2 := func(sh int) kernel.Term {
						// Relative to 0=h: m=1, g=2, Q=3, P=4; +1 for m1; +1 for m2
						return kLam("m2", maskTy, sepBody(kVar(6+sh), kVar(5+sh), kVar(4+sh), kVar(3+sh), kVar(1+sh), kVar(0)))
					}
					m1Pred := kLam("m1", maskTy, kExists(maskTy, mkM2(0)))
					m2Body := kLam("m2", maskTy, kLam("hp", sepBody(kVar(7), kVar(6), kVar(5), kVar(4), kVar(2), kVar(0)),
						// 0=hp, 1=m2, 2=hm1, 3=m1, 4=h, 5=m, 6=g, 7=Q, 8=P
						func() kernel.Term {
							P, Q, g, m, m1, m2 := kVar(8), kVar(7), kVar(6), kVar(5), kVar(3), kVar(1)
							disj := kApps(kConst(Disjoint), m1, m2)
							uEq := kPi("a", natTy, kEq(boolTy, kernel.App(kVar(6), kVar(0)), kApps(kConst(Union), kVar(4), kVar(2), kVar(0))))
							pq := kAnd(kApps(P, g, m1), kApps(Q, g, m2))
							hDisj := kAndLeft(disj, kAnd(uEq, pq), kVar(0))
							hRest := kAndRight(disj, kAnd(uEq, pq), kVar(0))
							hUEq := kAndLeft(uEq, pq, hRest)
							hPQ := kAndRight(uEq, pq, hRest)
							hP := kAndLeft(kApps(P, g, m1), kApps(Q, g, m2), hPQ)
							hQ := kAndRight(kApps(P, g, m1), kApps(Q, g, m2), hPQ)
							disjSw := kLam("a", natTy, kLam("hab",
								kAnd(kEq(boolTy, kernel.App(kShift(m2, 1), kVar(0)), kConst(opsem.BoolTrue)), kEq(boolTy, kernel.App(kShift(m1, 1), kVar(0)), kConst(opsem.BoolTrue))),
								kApps(kShift(hDisj, 2), kVar(1),
									kAndIntro(
										kEq(boolTy, kernel.App(kShift(m1, 2), kVar(1)), kConst(opsem.BoolTrue)),
										kEq(boolTy, kernel.App(kShift(m2, 2), kVar(1)), kConst(opsem.BoolTrue)),
										kAndRight(kEq(boolTy, kernel.App(kShift(m2, 2), kVar(1)), kConst(opsem.BoolTrue)), kEq(boolTy, kernel.App(kShift(m1, 2), kVar(1)), kConst(opsem.BoolTrue)), kVar(0)),
										kAndLeft(kEq(boolTy, kernel.App(kShift(m2, 2), kVar(1)), kConst(opsem.BoolTrue)), kEq(boolTy, kernel.App(kShift(m1, 2), kVar(1)), kConst(opsem.BoolTrue)), kVar(0))))))
							orComm := func(x, y kernel.Term) kernel.Term {
								return kApps(kConst(opsem.BoolRec, lZero),
									kLam("bx", boolTy, kEq(boolTy, kApps(kConst(opsem.BoolOr), kVar(0), kShift(y, 1)), kApps(kConst(opsem.BoolOr), kShift(y, 1), kVar(0)))),
									kApps(kConst(opsem.BoolRec, lZero),
										kLam("by", boolTy, kEq(boolTy, kApps(kConst(opsem.BoolOr), kConst(opsem.BoolFalse), kVar(0)), kApps(kConst(opsem.BoolOr), kVar(0), kConst(opsem.BoolFalse)))),
										kEqRefl(boolTy, kConst(opsem.BoolFalse)), kEqRefl(boolTy, kConst(opsem.BoolTrue)), y),
									kApps(kConst(opsem.BoolRec, lZero),
										kLam("by", boolTy, kEq(boolTy, kApps(kConst(opsem.BoolOr), kConst(opsem.BoolTrue), kVar(0)), kApps(kConst(opsem.BoolOr), kVar(0), kConst(opsem.BoolTrue)))),
										kEqRefl(boolTy, kConst(opsem.BoolTrue)), kEqRefl(boolTy, kConst(opsem.BoolTrue)), y),
									x)
							}
							uEqSw := kLam("a", natTy,
								kApps(kConst("Eq.rec", lOne, lZero), boolTy,
									kApps(kConst(opsem.BoolOr), kernel.App(kShift(m1, 1), kVar(0)), kernel.App(kShift(m2, 1), kVar(0))),
									kLam("bx", boolTy, kLam("_", kEq(boolTy, kApps(kConst(opsem.BoolOr), kernel.App(kShift(m1, 2), kVar(1)), kernel.App(kShift(m2, 2), kVar(1))), kVar(0)),
										kEq(boolTy, kernel.App(kShift(m, 3), kVar(2)), kVar(1)))),
									kApps(kShift(hUEq, 1), kVar(0)),
									kApps(kConst(opsem.BoolOr), kernel.App(kShift(m2, 1), kVar(0)), kernel.App(kShift(m1, 1), kVar(0))),
									orComm(kernel.App(kShift(m1, 1), kVar(0)), kernel.App(kShift(m2, 1), kVar(0)))))
							uEqSwTy := kPi("a", natTy, kEq(boolTy, kernel.App(kVar(6), kVar(0)), kApps(kConst(Union), kVar(2), kVar(4), kVar(0))))
							qp := kAnd(kApps(Q, g, m2), kApps(P, g, m1))
							swBody := kAndIntro(kApps(kConst(Disjoint), m2, m1), kAnd(uEqSwTy, qp),
								disjSw, kAndIntro(uEqSwTy, qp, uEqSw, kAndIntro(kApps(Q, g, m2), kApps(P, g, m1), hQ, hP)))
							return kExistsIntro(maskTy,
								kLam("a1", maskTy, kExists(maskTy, kLam("a2", maskTy, sepBody(kVar(9), kVar(10), kVar(8), kVar(7), kVar(1), kVar(0))))),
								m2,
								kExistsIntro(maskTy,
									kLam("a2", maskTy, sepBody(kVar(8), kVar(9), kVar(7), kVar(6), kVar(2), kVar(0))),
									m1, swBody))
						}()))
					m1Body := kLam("m1", maskTy, kLam("hm1", kExists(maskTy, mkM2(0)),
						kExistsRec(maskTy, mkM2(1), kApps(kConst(Sep), kVar(5), kVar(6), kVar(4), kVar(3)), m2Body, kVar(0))))
					return kExistsRec(maskTy, m1Pred, kApps(kConst(Sep), kVar(3), kVar(4), kVar(2), kVar(1)), m1Body, kVar(0))
				}(),
			),
		)))),
	); err != nil {
		return err
	}
	_ = muTy
	_ = vcTy

	// 3. CSL.LockInvDuplicable
	emptyM := kConst(EmptyMask)
	if err := proveAndAdd(env, LockInvDuplicable, lockInvDuplicableProp(),
		kLam("mu", natTy, kLam("R", assnTy, kLam("g", gTy, kLam("m", maskTy,
			kLam("h", kApps(kConst(LockInv), kVar(3), kVar(2), kVar(1), kVar(0)),
				func() kernel.Term {
					LI := kApps(kConst(LockInv), kVar(4), kVar(3))
					g := kVar(2)
					uEq := kPi("a", natTy, kEq(boolTy, kConst(opsem.BoolFalse), kConst(opsem.BoolFalse)))
					duplBody := kAndIntro(
						kApps(kConst(Disjoint), emptyM, emptyM),
						kAnd(uEq, kAnd(kApps(LI, g, emptyM), kApps(LI, g, emptyM))),
						kLam("a", natTy, kLam("hf", kAnd(kEq(boolTy, kConst(opsem.BoolFalse), kConst(opsem.BoolTrue)), kEq(boolTy, kConst(opsem.BoolFalse), kConst(opsem.BoolTrue))),
							kernel.App(trueNeFalse, kEqSymm(boolTy, kConst(opsem.BoolFalse), kConst(opsem.BoolTrue),
								kAndLeft(kEq(boolTy, kConst(opsem.BoolFalse), kConst(opsem.BoolTrue)), kEq(boolTy, kConst(opsem.BoolFalse), kConst(opsem.BoolTrue)), kVar(0)))))),
						kAndIntro(uEq, kAnd(kApps(LI, g, emptyM), kApps(LI, g, emptyM)),
							kLam("a", natTy, kEqRefl(boolTy, kConst(opsem.BoolFalse))),
							kAndIntro(kApps(LI, g, emptyM), kApps(LI, g, emptyM), kVar(0), kVar(0))))
					return kExistsIntro(maskTy,
						kLam("m1", maskTy, kExists(maskTy, kLam("m2", maskTy,
							sepBody(kApps(kConst(LockInv), kVar(6), kVar(5)), kApps(kConst(LockInv), kVar(6), kVar(5)), kVar(4), emptyM, kVar(1), kVar(0))))),
						emptyM,
						kExistsIntro(maskTy,
							kLam("m2", maskTy, sepBody(kApps(kConst(LockInv), kVar(5), kVar(4)), kApps(kConst(LockInv), kVar(5), kVar(4)), kVar(3), emptyM, emptyM, kVar(0))),
							emptyM, duplBody))
				}(),
			),
		)))),
	); err != nil {
		return err
	}
	return nil
}

func proveStepSoundShape(env *kernel.Env,
	natTy, boolTy, tyTy, exprTy, stmtTy, valTy, optExprTy, heapTy, muTy, muMapTy, chTy, chMapTy, vcTy, vcMapTy, accTy, accListTy, chEntryTy, deferTy, deferListTy, panicTy, locTy, gTy, cfgTy, funcTy, progTy, armTy kernel.Term,
	runCfg func(s, l, g kernel.Term) kernel.Term,
	mkLoc func(h, ds, p, vc, fs kernel.Term) kernel.Term,
	mkG func(h, ms, cs, av, ps, na, obs kernel.Term) kernel.Term,
	mkAcc func(tid, addr, kind, tm kernel.Term) kernel.Term,
	evalW func(h, gh, e, res kernel.Term) kernel.Term,
	evalLW func(h, gh, es, res kernel.Term) kernel.Term,
	raceW func(ps, vc, acc, res kernel.Term) kernel.Term,
) error {
	valListTy := kList(kConst(opsem.ValType))
	frameTy := kConst(opsem.CallFrameType)
	frameListTy := kList(frameTy)
	_, _, _ = valListTy, frameTy, frameListTy
	tTrue := kConst(opsem.TrueIntro)
	triv := func(bs []bnd, prems func(v func(string) kernel.Term) []kernel.Term) kernel.Term {
		return lamForall(bs, prems, func(_ func(string) kernel.Term, _ func(int) kernel.Term) kernel.Term {
			return tTrue
		})
	}
	step := func(p, tid, c1, c2 kernel.Term) kernel.Term {
		return kApps(kConst(opsem.Step), p, tid, c1, c2)
	}
	motive := kLam("p", progTy, kLam("tid", natTy, kLam("c1", cfgTy, kLam("c2", cfgTy,
		kLam("_h", step(kVar(3), kVar(2), kVar(1), kVar(0)),
			kApps(kConst(StepShape), kVar(3), kVar(2), kVar(1))),
	))))
	// All 52 minor premises of CoreGo.Step.rec in exact declaration order!
	minors := []kernel.Term{
		// 0 StepSeqLeft (recursive: 1 IH after its 2 premises)
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"s1", stmtTy}, {"s1'", stmtTy}, {"s2", stmtTy},
			{"l", locTy}, {"l'", locTy}, {"g", gTy}, {"g'", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.CanSeqLeftEq), v("s1"), kConst(opsem.BoolTrue)),
				step(v("p"), v("tid"), runCfg(v("s1"), v("l"), v("g")), runCfg(v("s1'"), v("l'"), v("g'"))),
				kApps(kConst(StepShape), v("tid"), runCfg(v("s1"), v("l"), v("g")), runCfg(v("s1'"), v("l'"), v("g'"))),
			}
		}, func(_ func(string) kernel.Term, _ func(int) kernel.Term) kernel.Term { return tTrue }),
		// 1 StepSeqUB (recursive: 1 IH after its 1 premise)
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"s1", stmtTy}, {"s2", stmtTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				step(v("p"), v("tid"), runCfg(v("s1"), v("l"), v("g")), kConst(opsem.ConfigUB)),
				kApps(kConst(StepShape), v("tid"), runCfg(v("s1"), v("l"), v("g")), kConst(opsem.ConfigUB)),
			}
		}, func(_ func(string) kernel.Term, _ func(int) kernel.Term) kernel.Term { return tTrue }),
		// 2 StepSeqSkip
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"s2", stmtTy}, {"l", locTy}, {"g", gTy}}, func(_ func(string) kernel.Term) []kernel.Term { return nil }),
		// 3 StepSeqAbortPanic
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"ve", exprTy}, {"s2", stmtTy}, {"l", locTy}, {"g", gTy}}, func(_ func(string) kernel.Term) []kernel.Term { return nil }),
		// 4 StepSeqAbortReturn
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"res", kList(exprTy)}, {"s2", stmtTy}, {"l", locTy}, {"g", gTy}}, func(_ func(string) kernel.Term) []kernel.Term { return nil }),
		// 5 StepAssignLocal: if rhs = Expr.recv chE, return ChanRecvStepView.otherLocal; else True!
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"id", natTy}, {"ty", tyTy}, {"rhs", exprTy}, {"v", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("rhs"), v("ps'")),
				evalW(v("lh"), v("gh"), v("rhs"), kSome(valTy, v("v"))),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("id"), v("v"), v("lh'")),
			}
		}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
			// Dispatch on rhs via Expr.rec.{0} with motive fun r => (all premises for r) -> AssignRecvShape tid (ExprIdent id ty) r l g c2!
			l := mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs"))
			g := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
			c2 := runCfg(kConst(opsem.StmtSkip), mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")), mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs")))
			lhs := kApps(kConst(opsem.ExprIdent), v("id"), v("ty"))
			litTy := kConst(opsem.LitType)
			binOpTy := kConst(opsem.BinOpType)
			unOpTy := kConst(opsem.UnOpType)
			ckTy := kConst(opsem.CallKindType)
			aoTy := kConst(opsem.AtomicOpType)
			motiveR := kLam("r", exprTy, kArrows(
				kApps(kConst(opsem.NoExprGlobalRace), kShift(v("ps"), 1), kShift(v("vc'"), 1), kShift(v("tid"), 1), kVar(0), kShift(v("ps'"), 1)),
				evalW(kShift(v("lh"), 1), kShift(v("gh"), 1), kVar(0), kSome(valTy, kShift(v("v"), 1))),
				kApps(kConst("CSL.AssignRecvShape"), kShift(v("tid"), 1), kShift(lhs, 1), kVar(0), kShift(l, 1), kShift(g, 1), kShift(c2, 1)),
			))
			// Default branch returns True.intro
			trivR := func(tys ...kernel.Term) kernel.Term {
				extra := len(tys)
				cur := kLam("_hNo", kApps(kConst(opsem.NoExprGlobalRace), kShift(v("ps"), extra), kShift(v("vc'"), extra), kShift(v("tid"), extra), kConst(opsem.ExprInvalid), kShift(v("ps'"), extra)),
					tTrue)
				_ = cur
				// Just build via bnds:
				return nil
			}
			_ = trivR
			wrapTriv := func(bs []bnd, mkR func(rv func(string) kernel.Term) kernel.Term) kernel.Term {
				n := len(bs)
				mkRSh := func(sh int, rv func(string) kernel.Term) kernel.Term {
					return mkR(func(name string) kernel.Term { return kShift(rv(name), sh) })
				}
				return lamForall(bs, func(rv func(string) kernel.Term) []kernel.Term {
					r := mkRSh(0, rv)
					return []kernel.Term{
						kApps(kConst(opsem.NoExprGlobalRace), kShift(v("ps"), n), kShift(v("vc'"), n), kShift(v("tid"), n), r, kShift(v("ps'"), n)),
						evalW(kShift(v("lh"), n), kShift(v("gh"), n), r, kSome(valTy, kShift(v("v"), n))),
					}
				}, func(_ func(string) kernel.Term, _ func(int) kernel.Term) kernel.Term { return tTrue })
			}
			recvCase := lamForall([]bnd{{"chE", exprTy}, {"_ih", tProp}}, func(rv func(string) kernel.Term) []kernel.Term {
				r := kernel.App(kConst(opsem.ExprRecv), rv("chE"))
				return []kernel.Term{
					kApps(kConst(opsem.NoExprGlobalRace), kShift(v("ps"), 2), kShift(v("vc'"), 2), kShift(v("tid"), 2), r, kShift(v("ps'"), 2)),
					evalW(kShift(v("lh"), 2), kShift(v("gh"), 2), r, kSome(valTy, kShift(v("v"), 2))),
				}
			}, func(rv func(string) kernel.Term, rp func(int) kernel.Term) kernel.Term {
				sh := 4
				return kApps(kConst(ChanRecvStepViewLoc),
					kShift(v("tid"), sh), kShift(v("id"), sh), kShift(v("ty"), sh), rv("chE"), kShift(v("v"), sh),
					kShift(v("lh"), sh), kShift(v("lh'"), sh), kShift(v("ds"), sh), kShift(v("pan"), sh), kShift(v("vc"), sh), kShift(v("vc'"), sh), kShift(v("fs"), sh),
					kShift(v("gh"), sh), kShift(v("ms"), sh), kShift(v("cs"), sh), kShift(v("av"), sh), kShift(v("ps"), sh), kShift(v("ps'"), sh), kShift(v("na"), sh), kShift(v("obs"), sh),
					kShift(p(0), sh), rp(0), rp(1), kShift(p(3), sh))
			})
			_ = wrapTriv
			// Build each Expr case with exact non-recursive/recursive Expr.rec types:
			mkCase := func(bs []bnd, mkR func(rv func(string) kernel.Term) kernel.Term, body func(rv func(string) kernel.Term, rp func(int) kernel.Term) kernel.Term) kernel.Term {
				n := len(bs)
				return lamForall(bs, func(rv func(string) kernel.Term) []kernel.Term {
					r := mkR(rv)
					return []kernel.Term{
						kApps(kConst(opsem.NoExprGlobalRace), kShift(v("ps"), n), kShift(v("vc'"), n), kShift(v("tid"), n), r, kShift(v("ps'"), n)),
						evalW(kShift(v("lh"), n), kShift(v("gh"), n), r, kSome(valTy, kShift(v("v"), n))),
					}
				}, body)
			}
			// Notice Expr.rec.{0} supplies IH of type `motiveR e` for each recursive Expr field!
			mkMotiveAt := func(e kernel.Term, sh int) kernel.Term {
				return kArrows(
					kApps(kConst(opsem.NoExprGlobalRace), kShift(v("ps"), sh), kShift(v("vc'"), sh), kShift(v("tid"), sh), e, kShift(v("ps'"), sh)),
					evalW(kShift(v("lh"), sh), kShift(v("gh"), sh), e, kSome(valTy, kShift(v("v"), sh))),
					kApps(kConst("CSL.AssignRecvShape"), kShift(v("tid"), sh), kShift(lhs, sh), e, kShift(l, sh), kShift(g, sh), kShift(c2, sh)),
				)
			}
			tFn := func(_ func(string) kernel.Term, _ func(int) kernel.Term) kernel.Term { return tTrue }
			return kApps(kConst(opsem.ExprRec, lZero), motiveR,
				/* 0 invalid */ mkCase(nil, func(_ func(string) kernel.Term) kernel.Term { return kConst(opsem.ExprInvalid) }, tFn),
				/* 1 ident */ mkCase([]bnd{{"a", natTy}, {"b", tyTy}}, func(rv func(string) kernel.Term) kernel.Term { return kApps(kConst(opsem.ExprIdent), rv("a"), rv("b")) }, tFn),
				/* 2 global */ mkCase([]bnd{{"a", natTy}, {"b", tyTy}}, func(rv func(string) kernel.Term) kernel.Term {
					return kApps(kConst(opsem.ExprGlobal), rv("a"), rv("b"))
				}, tFn),
				/* 3 lit */ mkCase([]bnd{{"a", litTy}}, func(rv func(string) kernel.Term) kernel.Term { return kernel.App(kConst(opsem.ExprLit), rv("a")) }, tFn),
				/* 4 nil */ mkCase([]bnd{{"a", tyTy}}, func(rv func(string) kernel.Term) kernel.Term { return kernel.App(kConst(opsem.ExprNil), rv("a")) }, tFn),
				/* 5 binary */ mkCase([]bnd{{"op", binOpTy}, {"e1", exprTy}, {"e2", exprTy}, {"_i1", mkMotiveAt(kVar(1), 3)}, {"_i2", mkMotiveAt(kVar(1), 4)}}, func(rv func(string) kernel.Term) kernel.Term {
					return kApps(kConst(opsem.ExprBinary), rv("op"), rv("e1"), rv("e2"))
				}, tFn),
				/* 6 unary */ mkCase([]bnd{{"op", unOpTy}, {"e", exprTy}, {"_i", mkMotiveAt(kVar(0), 2)}}, func(rv func(string) kernel.Term) kernel.Term {
					return kApps(kConst(opsem.ExprUnary), rv("op"), rv("e"))
				}, tFn),
				/* 7 call */ mkCase([]bnd{{"ck", ckTy}, {"id", natTy}, {"ao", aoTy}, {"es", kList(exprTy)}}, func(rv func(string) kernel.Term) kernel.Term {
					return kApps(kConst(opsem.ExprCall), rv("ck"), rv("id"), rv("ao"), rv("es"))
				}, tFn),
				/* 8 selector */ mkCase([]bnd{{"e", exprTy}, {"id", natTy}, {"_i", mkMotiveAt(kVar(1), 2)}}, func(rv func(string) kernel.Term) kernel.Term {
					return kApps(kConst(opsem.ExprSelector), rv("e"), rv("id"))
				}, tFn),
				/* 9 index */ mkCase([]bnd{{"e1", exprTy}, {"e2", exprTy}, {"_i1", mkMotiveAt(kVar(1), 2)}, {"_i2", mkMotiveAt(kVar(1), 3)}}, func(rv func(string) kernel.Term) kernel.Term {
					return kApps(kConst(opsem.ExprIndex), rv("e1"), rv("e2"))
				}, tFn),
				/* 10 conv */ mkCase([]bnd{{"ty", tyTy}, {"e", exprTy}, {"_i", mkMotiveAt(kVar(0), 2)}}, func(rv func(string) kernel.Term) kernel.Term {
					return kApps(kConst(opsem.ExprConv), rv("ty"), rv("e"))
				}, tFn),
				/* 11 makeChan */ mkCase([]bnd{{"ty", tyTy}, {"cap", natTy}}, func(rv func(string) kernel.Term) kernel.Term {
					return kApps(kConst(opsem.ExprMakeChan), rv("ty"), rv("cap"))
				}, tFn),
				/* 12 closure */ mkCase([]bnd{{"id", natTy}}, func(rv func(string) kernel.Term) kernel.Term {
					return kernel.App(kConst(opsem.ExprClosure), rv("id"))
				}, tFn),
				/* 13 recv */ func() kernel.Term {
					_ = recvCase
					return mkCase([]bnd{{"chE", exprTy}, {"_ih", mkMotiveAt(kVar(0), 1)}}, func(rv func(string) kernel.Term) kernel.Term {
						return kernel.App(kConst(opsem.ExprRecv), rv("chE"))
					}, func(rv func(string) kernel.Term, rp func(int) kernel.Term) kernel.Term {
						sh := 4
						return kApps(kConst(ChanRecvStepViewLoc),
							kShift(v("tid"), sh), kShift(v("id"), sh), kShift(v("ty"), sh), rv("chE"), kShift(v("v"), sh),
							kShift(v("lh"), sh), kShift(v("lh'"), sh), kShift(v("ds"), sh), kShift(v("pan"), sh), kShift(v("vc"), sh), kShift(v("vc'"), sh), kShift(v("fs"), sh),
							kShift(v("gh"), sh), kShift(v("ms"), sh), kShift(v("cs"), sh), kShift(v("av"), sh), kShift(v("ps"), sh), kShift(v("ps'"), sh), kShift(v("na"), sh), kShift(v("obs"), sh),
							kShift(p(0), sh), rp(0), rp(1), kShift(p(3), sh))
					})
				}(),
				/* 14 recover */ mkCase(nil, func(_ func(string) kernel.Term) kernel.Term { return kConst(opsem.ExprRecover) }, tFn),
				/* 15 panic */ mkCase([]bnd{{"e", exprTy}, {"_i", mkMotiveAt(kVar(0), 1)}}, func(rv func(string) kernel.Term) kernel.Term {
					return kernel.App(kConst(opsem.ExprPanic), rv("e"))
				}, tFn),
				/* 16 close */ mkCase([]bnd{{"e", exprTy}, {"_i", mkMotiveAt(kVar(0), 1)}}, func(rv func(string) kernel.Term) kernel.Term {
					return kernel.App(kConst(opsem.ExprClose), rv("e"))
				}, tFn),
				/* 17 other */ mkCase([]bnd{{"id", natTy}}, func(rv func(string) kernel.Term) kernel.Term {
					return kernel.App(kConst(opsem.ExprOther), rv("id"))
				}, tFn),
				v("rhs"), p(1), p(2),
			)
		}),
		// 6 StepAssignLocalRace: dispatch on rhs via Expr.rec.{0} -> ChanRecvStepView.otherRace!
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"id", natTy}, {"ty", tyTy}, {"rhs", exprTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("rhs")),
			}
		}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
			lhs := kApps(kConst(opsem.ExprIdent), v("id"), v("ty"))
			litTy := kConst(opsem.LitType)
			binOpTy := kConst(opsem.BinOpType)
			unOpTy := kConst(opsem.UnOpType)
			ckTy := kConst(opsem.CallKindType)
			aoTy := kConst(opsem.AtomicOpType)
			mkMotiveAt := func(e kernel.Term, sh int) kernel.Term {
				return kernel.Arrow(
					kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), kShift(v("g"), sh)), kernel.App(kConst(opsem.LocalVC), kShift(v("l"), sh)), kShift(v("tid"), sh), e),
					kApps(kConst("CSL.AssignRecvShape"), kShift(v("tid"), sh), kShift(lhs, sh), e, kShift(v("l"), sh), kShift(v("g"), sh), kConst(opsem.ConfigUB)),
				)
			}
			motiveR := kLam("r", exprTy, mkMotiveAt(kVar(0), 1))
			mkCase := func(bs []bnd, mkR func(rv func(string) kernel.Term) kernel.Term, body func(rv func(string) kernel.Term, rp func(int) kernel.Term) kernel.Term) kernel.Term {
				n := len(bs)
				return lamForall(bs, func(rv func(string) kernel.Term) []kernel.Term {
					return []kernel.Term{
						kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), kShift(v("g"), n)), kernel.App(kConst(opsem.LocalVC), kShift(v("l"), n)), kShift(v("tid"), n), mkR(rv)),
					}
				}, body)
			}
			tFn := func(_ func(string) kernel.Term, _ func(int) kernel.Term) kernel.Term { return tTrue }
			return kApps(kConst(opsem.ExprRec, lZero), motiveR,
				/* 0 invalid */ mkCase(nil, func(_ func(string) kernel.Term) kernel.Term { return kConst(opsem.ExprInvalid) }, tFn),
				/* 1 ident */ mkCase([]bnd{{"a", natTy}, {"b", tyTy}}, func(rv func(string) kernel.Term) kernel.Term { return kApps(kConst(opsem.ExprIdent), rv("a"), rv("b")) }, tFn),
				/* 2 global */ mkCase([]bnd{{"a", natTy}, {"b", tyTy}}, func(rv func(string) kernel.Term) kernel.Term {
					return kApps(kConst(opsem.ExprGlobal), rv("a"), rv("b"))
				}, tFn),
				/* 3 lit */ mkCase([]bnd{{"a", litTy}}, func(rv func(string) kernel.Term) kernel.Term { return kernel.App(kConst(opsem.ExprLit), rv("a")) }, tFn),
				/* 4 nil */ mkCase([]bnd{{"a", tyTy}}, func(rv func(string) kernel.Term) kernel.Term { return kernel.App(kConst(opsem.ExprNil), rv("a")) }, tFn),
				/* 5 binary */ mkCase([]bnd{{"op", binOpTy}, {"e1", exprTy}, {"e2", exprTy}, {"_i1", mkMotiveAt(kVar(1), 3)}, {"_i2", mkMotiveAt(kVar(1), 4)}}, func(rv func(string) kernel.Term) kernel.Term {
					return kApps(kConst(opsem.ExprBinary), rv("op"), rv("e1"), rv("e2"))
				}, tFn),
				/* 6 unary */ mkCase([]bnd{{"op", unOpTy}, {"e", exprTy}, {"_i", mkMotiveAt(kVar(0), 2)}}, func(rv func(string) kernel.Term) kernel.Term {
					return kApps(kConst(opsem.ExprUnary), rv("op"), rv("e"))
				}, tFn),
				/* 7 call */ mkCase([]bnd{{"ck", ckTy}, {"id", natTy}, {"ao", aoTy}, {"es", kList(exprTy)}}, func(rv func(string) kernel.Term) kernel.Term {
					return kApps(kConst(opsem.ExprCall), rv("ck"), rv("id"), rv("ao"), rv("es"))
				}, tFn),
				/* 8 selector */ mkCase([]bnd{{"e", exprTy}, {"id", natTy}, {"_i", mkMotiveAt(kVar(1), 2)}}, func(rv func(string) kernel.Term) kernel.Term {
					return kApps(kConst(opsem.ExprSelector), rv("e"), rv("id"))
				}, tFn),
				/* 9 index */ mkCase([]bnd{{"e1", exprTy}, {"e2", exprTy}, {"_i1", mkMotiveAt(kVar(1), 2)}, {"_i2", mkMotiveAt(kVar(1), 3)}}, func(rv func(string) kernel.Term) kernel.Term {
					return kApps(kConst(opsem.ExprIndex), rv("e1"), rv("e2"))
				}, tFn),
				/* 10 conv */ mkCase([]bnd{{"ty", tyTy}, {"e", exprTy}, {"_i", mkMotiveAt(kVar(0), 2)}}, func(rv func(string) kernel.Term) kernel.Term {
					return kApps(kConst(opsem.ExprConv), rv("ty"), rv("e"))
				}, tFn),
				/* 11 makeChan */ mkCase([]bnd{{"ty", tyTy}, {"cap", natTy}}, func(rv func(string) kernel.Term) kernel.Term {
					return kApps(kConst(opsem.ExprMakeChan), rv("ty"), rv("cap"))
				}, tFn),
				/* 12 closure */ mkCase([]bnd{{"id", natTy}}, func(rv func(string) kernel.Term) kernel.Term {
					return kernel.App(kConst(opsem.ExprClosure), rv("id"))
				}, tFn),
				/* 13 recv */ mkCase([]bnd{{"chE", exprTy}, {"_ih", mkMotiveAt(kVar(0), 1)}}, func(rv func(string) kernel.Term) kernel.Term {
					return kernel.App(kConst(opsem.ExprRecv), rv("chE"))
				}, func(rv func(string) kernel.Term, rp func(int) kernel.Term) kernel.Term {
					sh := 3
					return kApps(kConst(ChanRecvStepViewRace),
						kShift(v("tid"), sh), kShift(v("id"), sh), kShift(v("ty"), sh), rv("chE"), kShift(v("l"), sh), kShift(v("g"), sh), rp(0))
				}),
				/* 14 recover */ mkCase(nil, func(_ func(string) kernel.Term) kernel.Term { return kConst(opsem.ExprRecover) }, tFn),
				/* 15 panic */ mkCase([]bnd{{"e", exprTy}, {"_i", mkMotiveAt(kVar(0), 1)}}, func(rv func(string) kernel.Term) kernel.Term {
					return kernel.App(kConst(opsem.ExprPanic), rv("e"))
				}, tFn),
				/* 16 close */ mkCase([]bnd{{"e", exprTy}, {"_i", mkMotiveAt(kVar(0), 1)}}, func(rv func(string) kernel.Term) kernel.Term {
					return kernel.App(kConst(opsem.ExprClose), rv("e"))
				}, tFn),
				/* 17 other */ mkCase([]bnd{{"id", natTy}}, func(rv func(string) kernel.Term) kernel.Term {
					return kernel.App(kConst(opsem.ExprOther), rv("id"))
				}, tFn),
				v("rhs"), p(0),
			)
		}),
		// 7 StepAssignGlobalRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"addr", natTy}, {"ty", tyTy}, {"rhs", exprTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			vc := kernel.App(kConst(opsem.LocalVC), v("l"))
			return []kernel.Term{
				kApps(kConst(opsem.VCGetEq), vc, v("tid"), v("tm")),
				raceW(kernel.App(kConst(opsem.GlobalPending), v("g")), vc, mkAcc(v("tid"), v("addr"), kConst(opsem.AccWrite), v("tm")), kConst(opsem.BoolTrue)),
			}
		}),
		// 8 StepAssignGlobalERace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"addr", natTy}, {"ty", tyTy}, {"rhs", exprTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("rhs")),
			}
		}),
		// 9 StepAssignGlobalOK
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"addr", natTy}, {"ty", tyTy}, {"rhs", exprTy}, {"val", valTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psR", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccWrite), v("tm"))
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("rhs"), v("psR")),
				raceW(v("psR"), v("vc'"), acc, kConst(opsem.BoolFalse)),
				evalW(v("lh"), v("gh"), v("rhs"), kSome(valTy, v("val"))),
				kApps(kConst(opsem.HeapWriteEq), v("gh"), v("addr"), v("val"), v("gh'")),
			}
		}),
		// 10 StepReadGlobalRace
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"addr", natTy}, {"srcTy", tyTy},
			{"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			vc := kernel.App(kConst(opsem.LocalVC), v("l"))
			return []kernel.Term{
				kApps(kConst(opsem.VCGetEq), vc, v("tid"), v("tm")),
				raceW(kernel.App(kConst(opsem.GlobalPending), v("g")), vc, mkAcc(v("tid"), v("addr"), kConst(opsem.AccRead), v("tm")), kConst(opsem.BoolTrue)),
			}
		}),
		// 11 StepReadGlobalOK
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"addr", natTy}, {"srcTy", tyTy}, {"val", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccRead), v("tm"))
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(v("ps"), v("vc'"), acc, kConst(opsem.BoolFalse)),
				kApps(kConst(opsem.HeapLookupEq), v("gh"), v("addr"), kSome(valTy, v("val"))),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), v("val"), v("lh'")),
			}
		}),
		// 12 StepIfTrue
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", exprTy}, {"s1", stmtTy}, {"s2", stmtTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("c"), v("ps'")),
				evalW(v("lh"), v("gh"), v("c"), kSome(valTy, kernel.App(kConst(opsem.ValBool), kConst(opsem.BoolTrue)))),
			}
		}),
		// 13 StepIfFalse
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", exprTy}, {"s1", stmtTy}, {"s2", stmtTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("c"), v("ps'")),
				evalW(v("lh"), v("gh"), v("c"), kSome(valTy, kernel.App(kConst(opsem.ValBool), kConst(opsem.BoolFalse)))),
			}
		}),
		// 14 StepIfExprRace
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", exprTy}, {"s1", stmtTy}, {"s2", stmtTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("c")),
			}
		}),
		// 15 StepForTrue
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"c", exprTy}, {"b", stmtTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				evalW(kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("c"), kSome(valTy, kernel.App(kConst(opsem.ValBool), kConst(opsem.BoolTrue)))),
			}
		}),
		// 16 StepForFalse
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"c", exprTy}, {"b", stmtTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				evalW(kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("c"), kSome(valTy, kernel.App(kConst(opsem.ValBool), kConst(opsem.BoolFalse)))),
			}
		}),
		// 17 StepForUncond
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"b", stmtTy}, {"l", locTy}, {"g", gTy}}, func(_ func(string) kernel.Term) []kernel.Term { return nil }),
		// 18 StepAtomicLoad -> AtomicLoadStepView.ok
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"addr", natTy}, {"val", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"avc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccAtomicRead), v("tm"))
			return []kernel.Term{
				kApps(kConst(opsem.HeapLookupEq), v("gh"), v("addr"), kSome(valTy, v("val"))),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), v("val"), v("lh'")),
				kApps(kConst(opsem.VCMapGetEq), v("av"), v("addr"), v("avc")),
				kApps(kConst(opsem.VCJoinEq), v("vc"), v("avc"), v("vcJ")),
				kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(v("ps"), v("vc'"), acc, kConst(opsem.BoolFalse)),
			}
		}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
			return kApps(kConst(AtomicLoadStepViewOk),
				v("tid"), v("dst"), v("addr"), v("val"),
				v("lh"), v("lh'"), v("ds"), v("pan"), v("vc"), v("avc"), v("vcJ"), v("vc'"), v("fs"), v("tm"),
				v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"),
				p(0), p(1), p(2), p(3), p(4), p(5), p(6))
		}),
		// 19 StepAtomicLoadRace -> AtomicLoadStepView.race
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"addr", natTy},
			{"avc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccAtomicRead), v("tm"))
			return []kernel.Term{
				kApps(kConst(opsem.VCMapGetEq), kernel.App(kConst(opsem.GlobalAtomicVC), v("g")), v("addr"), v("avc")),
				kApps(kConst(opsem.VCJoinEq), kernel.App(kConst(opsem.LocalVC), v("l")), v("avc"), v("vcJ")),
				kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(kernel.App(kConst(opsem.GlobalPending), v("g")), v("vc'"), acc, kConst(opsem.BoolTrue)),
			}
		}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
			return kApps(kConst(AtomicLoadStepViewR),
				v("tid"), v("dst"), v("addr"), v("avc"), v("vcJ"), v("vc'"), v("tm"), v("l"), v("g"),
				p(0), p(1), p(2), p(3), p(4))
		}),
		// 20 StepAtomicStore -> AtomicStoreStepView.ok
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"addr", natTy}, {"ve", exprTy}, {"val", valTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"oldAvc", vcTy}, {"newAvc", vcTy}, {"av'", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccAtomicWrite), v("tm"))
			return []kernel.Term{
				evalW(v("lh"), v("gh"), v("ve"), kSome(valTy, v("val"))),
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(v("ps"), v("vc'"), acc, kConst(opsem.BoolFalse)),
				kApps(kConst(opsem.HeapWriteEq), v("gh"), v("addr"), v("val"), v("gh'")),
				kApps(kConst(opsem.VCMapGetEq), v("av"), v("addr"), v("oldAvc")),
				kApps(kConst(opsem.VCJoinEq), v("oldAvc"), v("vc'"), v("newAvc")),
				kApps(kConst(opsem.VCMapSetEq), v("av"), v("addr"), v("newAvc"), v("av'")),
			}
		}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
			return kApps(kConst(AtomicStoreStepViewOk),
				v("tid"), v("addr"), v("ve"), v("val"),
				v("lh"), v("ds"), v("pan"), v("vc"), v("vc'"), v("fs"), v("tm"),
				v("gh"), v("gh'"), v("ms"), v("cs"), v("av"), v("oldAvc"), v("newAvc"), v("av'"), v("ps"), v("na"), v("obs"),
				p(0), p(1), p(2), p(3), p(4), p(5), p(6), p(7))
		}),
		// 21 StepAtomicStoreRace -> AtomicStoreStepView.race
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"addr", natTy}, {"ve", exprTy},
			{"vc'", vcTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccAtomicWrite), v("tm"))
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(kernel.App(kConst(opsem.GlobalPending), v("g")), v("vc'"), acc, kConst(opsem.BoolTrue)),
			}
		}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
			return kApps(kConst(AtomicStoreStepViewR),
				v("tid"), v("addr"), v("ve"), v("vc'"), v("tm"), v("l"), v("g"),
				p(0), p(1), p(2))
		}),
		// 22 StepAtomicAdd
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"addr", natTy}, {"de", exprTy},
			{"oldV", valTy}, {"dV", valTy}, {"newV", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"oldAvc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"av'", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccAtomicWrite), v("tm"))
			return []kernel.Term{
				kApps(kConst(opsem.HeapLookupEq), v("gh"), v("addr"), kSome(valTy, v("oldV"))),
				evalW(v("lh"), v("gh"), v("de"), kSome(valTy, v("dV"))),
				kApps(kConst(opsem.EvalBinOpEq), kConst(opsem.BinOpAdd), v("oldV"), v("dV"), kSome(valTy, v("newV"))),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), v("newV"), v("lh'")),
				kApps(kConst(opsem.HeapWriteEq), v("gh"), v("addr"), v("newV"), v("gh'")),
				kApps(kConst(opsem.VCMapGetEq), v("av"), v("addr"), v("oldAvc")),
				kApps(kConst(opsem.VCJoinEq), v("vc"), v("oldAvc"), v("vcJ")),
				kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(v("ps"), v("vc'"), acc, kConst(opsem.BoolFalse)),
				kApps(kConst(opsem.VCMapSetEq), v("av"), v("addr"), v("vc'"), v("av'")),
			}
		}),
		// 23 StepAtomicAddRace
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"addr", natTy}, {"de", exprTy},
			{"oldAvc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccAtomicWrite), v("tm"))
			return []kernel.Term{
				kApps(kConst(opsem.VCMapGetEq), kernel.App(kConst(opsem.GlobalAtomicVC), v("g")), v("addr"), v("oldAvc")),
				kApps(kConst(opsem.VCJoinEq), kernel.App(kConst(opsem.LocalVC), v("l")), v("oldAvc"), v("vcJ")),
				kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(kernel.App(kConst(opsem.GlobalPending), v("g")), v("vc'"), acc, kConst(opsem.BoolTrue)),
			}
		}),
		// 24 StepAtomicCASOk
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"addr", natTy}, {"oe", exprTy}, {"ne", exprTy},
			{"curV", valTy}, {"oldV", valTy}, {"newV", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"oldAvc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"av'", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccAtomicWrite), v("tm"))
			return []kernel.Term{
				kApps(kConst(opsem.HeapLookupEq), v("gh"), v("addr"), kSome(valTy, v("curV"))),
				evalW(v("lh"), v("gh"), v("oe"), kSome(valTy, v("oldV"))),
				evalW(v("lh"), v("gh"), v("ne"), kSome(valTy, v("newV"))),
				kEq(boolTy, kApps(kConst(opsem.ValEqb), v("curV"), v("oldV")), kConst(opsem.BoolTrue)),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), kernel.App(kConst(opsem.ValBool), kConst(opsem.BoolTrue)), v("lh'")),
				kApps(kConst(opsem.HeapWriteEq), v("gh"), v("addr"), v("newV"), v("gh'")),
				kApps(kConst(opsem.VCMapGetEq), v("av"), v("addr"), v("oldAvc")),
				kApps(kConst(opsem.VCJoinEq), v("vc"), v("oldAvc"), v("vcJ")),
				kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(v("ps"), v("vc'"), acc, kConst(opsem.BoolFalse)),
				kApps(kConst(opsem.VCMapSetEq), v("av"), v("addr"), v("vc'"), v("av'")),
			}
		}),
		// 25 StepAtomicCASOkRace
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"addr", natTy}, {"oe", exprTy}, {"ne", exprTy},
			{"curV", valTy}, {"oldV", valTy}, {"oldAvc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccAtomicWrite), v("tm"))
			return []kernel.Term{
				kApps(kConst(opsem.HeapLookupEq), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("addr"), kSome(valTy, v("curV"))),
				evalW(kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("oe"), kSome(valTy, v("oldV"))),
				kEq(boolTy, kApps(kConst(opsem.ValEqb), v("curV"), v("oldV")), kConst(opsem.BoolTrue)),
				kApps(kConst(opsem.VCMapGetEq), kernel.App(kConst(opsem.GlobalAtomicVC), v("g")), v("addr"), v("oldAvc")),
				kApps(kConst(opsem.VCJoinEq), kernel.App(kConst(opsem.LocalVC), v("l")), v("oldAvc"), v("vcJ")),
				kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(kernel.App(kConst(opsem.GlobalPending), v("g")), v("vc'"), acc, kConst(opsem.BoolTrue)),
			}
		}),
		// 26 StepAtomicCASFail
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"addr", natTy}, {"oe", exprTy}, {"ne", exprTy},
			{"curV", valTy}, {"oldV", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"oldAvc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccAtomicRead), v("tm"))
			return []kernel.Term{
				kApps(kConst(opsem.HeapLookupEq), v("gh"), v("addr"), kSome(valTy, v("curV"))),
				evalW(v("lh"), v("gh"), v("oe"), kSome(valTy, v("oldV"))),
				kEq(boolTy, kApps(kConst(opsem.ValEqb), v("curV"), v("oldV")), kConst(opsem.BoolFalse)),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), kernel.App(kConst(opsem.ValBool), kConst(opsem.BoolFalse)), v("lh'")),
				kApps(kConst(opsem.VCMapGetEq), v("av"), v("addr"), v("oldAvc")),
				kApps(kConst(opsem.VCJoinEq), v("vc"), v("oldAvc"), v("vcJ")),
				kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(v("ps"), v("vc'"), acc, kConst(opsem.BoolFalse)),
			}
		}),
		// 27 StepAtomicCASFailRace
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"addr", natTy}, {"oe", exprTy}, {"ne", exprTy},
			{"curV", valTy}, {"oldV", valTy}, {"oldAvc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccAtomicRead), v("tm"))
			return []kernel.Term{
				kApps(kConst(opsem.HeapLookupEq), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("addr"), kSome(valTy, v("curV"))),
				evalW(kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("oe"), kSome(valTy, v("oldV"))),
				kEq(boolTy, kApps(kConst(opsem.ValEqb), v("curV"), v("oldV")), kConst(opsem.BoolFalse)),
				kApps(kConst(opsem.VCMapGetEq), kernel.App(kConst(opsem.GlobalAtomicVC), v("g")), v("addr"), v("oldAvc")),
				kApps(kConst(opsem.VCJoinEq), kernel.App(kConst(opsem.LocalVC), v("l")), v("oldAvc"), v("vcJ")),
				kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(kernel.App(kConst(opsem.GlobalPending), v("g")), v("vc'"), acc, kConst(opsem.BoolTrue)),
			}
		}),
		// 28 StepMutexLock -> LockStepView.mk
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"muE", exprTy}, {"addr", natTy}, {"relVC", vcTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"ms'", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				evalW(v("lh"), v("gh"), v("muE"), kSome(valTy, kernel.App(kConst(opsem.ValMutex), v("addr")))),
				kApps(kConst(opsem.MutexLookupEq), v("ms"), v("addr"), kSome(muTy, kernel.App(kConst(opsem.MutexUnlocked), v("relVC")))),
				kApps(kConst(opsem.VCJoinEq), v("vc"), v("relVC"), v("vcJ")),
				kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(opsem.MutexWriteEq), v("ms"), v("addr"), kernel.App(kConst(opsem.MutexLocked), v("tid")), v("ms'")),
			}
		}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
			return kApps(kConst(LockStepViewMk),
				v("tid"), v("muE"), v("addr"), v("relVC"),
				v("lh"), v("ds"), v("pan"), v("vc"), v("vcJ"), v("vc'"), v("fs"),
				v("gh"), v("ms"), v("ms'"), v("cs"), v("av"), v("ps"), v("na"), v("obs"),
				p(0), p(1), p(2), p(3), p(4))
		}),
		// 29 StepMutexUnlock -> UnlockStepView.ok
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"muE", exprTy}, {"addr", natTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"ms'", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				evalW(v("lh"), v("gh"), v("muE"), kSome(valTy, kernel.App(kConst(opsem.ValMutex), v("addr")))),
				kApps(kConst(opsem.MutexLookupEq), v("ms"), v("addr"), kSome(muTy, kernel.App(kConst(opsem.MutexLocked), v("tid")))),
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.MutexWriteEq), v("ms"), v("addr"), kernel.App(kConst(opsem.MutexUnlocked), v("vc'")), v("ms'")),
			}
		}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
			return kApps(kConst(UnlockStepViewOk),
				v("tid"), v("muE"), v("addr"),
				v("lh"), v("ds"), v("pan"), v("vc"), v("vc'"), v("fs"),
				v("gh"), v("ms"), v("ms'"), v("cs"), v("av"), v("ps"), v("na"), v("obs"),
				p(0), p(1), p(2), p(3))
		}),
		// 30 StepMutexUnlockUB -> UnlockStepView.ubUnlocked
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"muE", exprTy}, {"addr", natTy}, {"relVC", vcTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				evalW(kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("muE"), kSome(valTy, kernel.App(kConst(opsem.ValMutex), v("addr")))),
				kApps(kConst(opsem.MutexLookupEq), kernel.App(kConst(opsem.GlobalMutexes), v("g")), v("addr"), kSome(muTy, kernel.App(kConst(opsem.MutexUnlocked), v("relVC")))),
			}
		}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
			return kApps(kConst(UnlockStepViewUB), v("tid"), v("muE"), v("addr"), v("relVC"), v("l"), v("g"), p(0), p(1))
		}),
		// 31 StepMutexUnlockOtherUB -> UnlockStepView.ubOther
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"other", natTy}, {"muE", exprTy}, {"addr", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				evalW(kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("muE"), kSome(valTy, kernel.App(kConst(opsem.ValMutex), v("addr")))),
				kApps(kConst(opsem.MutexLookupEq), kernel.App(kConst(opsem.GlobalMutexes), v("g")), v("addr"), kSome(muTy, kernel.App(kConst(opsem.MutexLocked), v("other")))),
				kApps(kConst(opsem.NotTidEq), v("tid"), v("other"), kConst(opsem.BoolTrue)),
			}
		}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
			return kApps(kConst(UnlockStepViewOther), v("tid"), v("other"), v("muE"), v("addr"), v("l"), v("g"), p(0), p(1), p(2))
		}),
		// 32 StepChanSend -> ChanSendStepView.ok
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"chE", exprTy}, {"vE", exprTy}, {"addr", natTy}, {"val", valTy},
			{"cap", natTy}, {"buf", kList(chEntryTy)}, {"closeVC", vcTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"cs'", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			newBuf := kApps(kConst(opsem.ListAppend), chEntryTy, v("buf"), kCons(chEntryTy, kPair(valTy, vcTy, v("val"), v("vc'")), kNil(chEntryTy)))
			return []kernel.Term{
				evalW(v("lh"), v("gh"), v("chE"), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
				evalW(v("lh"), v("gh"), v("vE"), kSome(valTy, v("val"))),
				kApps(kConst(opsem.ChanLookupEq), v("cs"), v("addr"), kSome(chTy, kApps(kConst(opsem.ChanStateMk), v("cap"), kConst(opsem.BoolFalse), v("buf"), v("closeVC")))),
				kApps(kConst(opsem.LenLtbEq), v("buf"), v("cap"), kConst(opsem.BoolTrue)),
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.ChanWriteEq), v("cs"), v("addr"), kApps(kConst(opsem.ChanStateMk), v("cap"), kConst(opsem.BoolFalse), newBuf, v("closeVC")), v("cs'")),
			}
		}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
			return kApps(kConst(ChanSendStepViewOk),
				v("tid"), v("chE"), v("vE"), v("addr"), v("val"),
				v("cap"), v("buf"), v("closeVC"),
				v("lh"), v("ds"), v("pan"), v("vc"), v("vc'"), v("fs"),
				v("gh"), v("ms"), v("cs"), v("cs'"), v("av"), v("ps"), v("na"), v("obs"),
				p(0), p(1), p(2), p(3), p(4), p(5))
		}),
		// 33 StepChanSendClosedUB -> ChanSendStepView.closedUB
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"chE", exprTy}, {"vE", exprTy}, {"addr", natTy},
			{"cap", natTy}, {"buf", kList(chEntryTy)}, {"closeVC", vcTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				evalW(kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("chE"), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
				kApps(kConst(opsem.ChanLookupEq), kernel.App(kConst(opsem.GlobalChans), v("g")), v("addr"), kSome(chTy, kApps(kConst(opsem.ChanStateMk), v("cap"), kConst(opsem.BoolTrue), v("buf"), v("closeVC")))),
			}
		}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
			return kApps(kConst(ChanSendStepViewUB), v("tid"), v("chE"), v("vE"), v("addr"), v("cap"), v("buf"), v("closeVC"), v("l"), v("g"), p(0), p(1))
		}),
		// 34 StepChanRecv -> ChanRecvStepView.recv
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"chE", exprTy}, {"addr", natTy},
			{"cap", natTy}, {"closed", boolTy}, {"val", valTy}, {"msgVC", vcTy}, {"rest", kList(chEntryTy)}, {"closeVC", vcTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"cs'", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				evalW(v("lh"), v("gh"), v("chE"), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
				kApps(kConst(opsem.ChanLookupEq), v("cs"), v("addr"), kSome(chTy, kApps(kConst(opsem.ChanStateMk), v("cap"), v("closed"), kCons(chEntryTy, kPair(valTy, vcTy, v("val"), v("msgVC")), v("rest")), v("closeVC")))),
				kApps(kConst(opsem.VCJoinEq), v("vc"), v("msgVC"), v("vcJ")),
				kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), v("val"), v("lh'")),
				kApps(kConst(opsem.ChanWriteEq), v("cs"), v("addr"), kApps(kConst(opsem.ChanStateMk), v("cap"), v("closed"), v("rest"), v("closeVC")), v("cs'")),
			}
		}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
			return kApps(kConst(ChanRecvStepViewRecv),
				v("tid"), v("dst"), v("dstTy"), v("chE"), v("addr"),
				v("cap"), v("closed"), v("val"), v("msgVC"), v("rest"), v("closeVC"),
				v("lh"), v("lh'"), v("ds"), v("pan"), v("vc"), v("vcJ"), v("vc'"), v("fs"),
				v("gh"), v("ms"), v("cs"), v("cs'"), v("av"), v("ps"), v("na"), v("obs"),
				p(0), p(1), p(2), p(3), p(4), p(5))
		}),
		// 35 StepChanRecvClosed -> ChanRecvStepView.recvClosed
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"chE", exprTy}, {"addr", natTy},
			{"cap", natTy}, {"closeVC", vcTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				evalW(v("lh"), v("gh"), v("chE"), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
				kApps(kConst(opsem.ChanLookupEq), v("cs"), v("addr"), kSome(chTy, kApps(kConst(opsem.ChanStateMk), v("cap"), kConst(opsem.BoolTrue), kNil(chEntryTy), v("closeVC")))),
				kApps(kConst(opsem.VCJoinEq), v("vc"), v("closeVC"), v("vcJ")),
				kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), kConst(opsem.ValNil), v("lh'")),
			}
		}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
			return kApps(kConst(ChanRecvStepViewClos),
				v("tid"), v("dst"), v("dstTy"), v("chE"), v("addr"),
				v("cap"), v("closeVC"),
				v("lh"), v("lh'"), v("ds"), v("pan"), v("vc"), v("vcJ"), v("vc'"), v("fs"),
				v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"),
				p(0), p(1), p(2), p(3), p(4))
		}),
		// 36 StepChanClose
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"chE", exprTy}, {"addr", natTy},
			{"cap", natTy}, {"buf", kList(chEntryTy)}, {"oldCloseVC", vcTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"cs'", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				evalW(v("lh"), v("gh"), v("chE"), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
				kApps(kConst(opsem.ChanLookupEq), v("cs"), v("addr"), kSome(chTy, kApps(kConst(opsem.ChanStateMk), v("cap"), kConst(opsem.BoolFalse), v("buf"), v("oldCloseVC")))),
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.ChanWriteEq), v("cs"), v("addr"), kApps(kConst(opsem.ChanStateMk), v("cap"), kConst(opsem.BoolTrue), v("buf"), v("vc'")), v("cs'")),
			}
		}),
		// 37 StepChanCloseClosedUB
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"chE", exprTy}, {"addr", natTy},
			{"cap", natTy}, {"buf", kList(chEntryTy)}, {"closeVC", vcTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				evalW(kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("chE"), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
				kApps(kConst(opsem.ChanLookupEq), kernel.App(kConst(opsem.GlobalChans), v("g")), v("addr"), kSome(chTy, kApps(kConst(opsem.ChanStateMk), v("cap"), kConst(opsem.BoolTrue), v("buf"), v("closeVC")))),
			}
		}),
		// 38 StepSelectDefault
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"body", stmtTy}, {"arms", kList(armTy)}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.ListIn), armTy, kPair(kConst(opsem.CommOpType), stmtTy, kConst(opsem.CommDefault), v("body")), v("arms")),
				kApps(kConst(opsem.NoCommReadyEq), v("l"), v("g"), v("arms"), kConst(opsem.BoolTrue)),
			}
		}),
		// 39 StepSelectSend
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"ch", exprTy}, {"valE", exprTy}, {"body", stmtTy}, {"arms", kList(armTy)}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			op := kApps(kConst(opsem.CommSend), v("ch"), v("valE"))
			return []kernel.Term{
				kApps(kConst(opsem.ListIn), armTy, kPair(kConst(opsem.CommOpType), stmtTy, op, v("body")), v("arms")),
				kApps(kConst(opsem.CommReadyEq), v("l"), v("g"), op, kConst(opsem.BoolTrue)),
			}
		}),
		// 40 StepSelectRecv
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"ch", exprTy}, {"dst", natTy}, {"dstTy", tyTy}, {"body", stmtTy}, {"arms", kList(armTy)}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			op := kApps(kConst(opsem.CommRecv), v("ch"), v("dst"))
			return []kernel.Term{
				kApps(kConst(opsem.ListIn), armTy, kPair(kConst(opsem.CommOpType), stmtTy, op, v("body")), v("arms")),
				kApps(kConst(opsem.CommReadyEq), v("l"), v("g"), op, kConst(opsem.BoolTrue)),
			}
		}),
		// 41 StepDeferPush
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"funcId", natTy}, {"argEs", kList(exprTy)}, {"argVs", kList(valTy)},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"fs", frameListTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				evalLW(v("lh"), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("argEs"), kSome(kList(valTy), v("argVs"))),
			}
		}),
		// 42 StepReturnStart
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"re", exprTy}, {"rest", kList(exprTy)}, {"l", locTy}, {"g", gTy}}, func(_ func(string) kernel.Term) []kernel.Term { return nil }),
		// 43 StepReturnVoidStart
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"l", locTy}, {"g", gTy}}, func(_ func(string) kernel.Term) []kernel.Term { return nil }),
		// 44 StepReturnRunDefer
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"res", kList(exprTy)}, {"funcId", natTy}, {"argVs", kList(valTy)}, {"fn", funcTy}, {"rest", deferListTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"pan", panicTy}, {"vc", vcTy}, {"fs", frameListTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.FuncLookupEq), v("p"), v("funcId"), kSome(funcTy, v("fn"))),
				kApps(kConst(opsem.BindParamsEq), v("lh"), kernel.App(kConst(opsem.FuncParams), v("fn")), v("argVs"), v("lh'")),
			}
		}),
		// 45 StepReturnDone
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"re", exprTy}, {"rest", kList(exprTy)}, {"val", valTy},
			{"lh", heapTy}, {"vc", vcTy}, {"vc'", vcTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			res := kCons(exprTy, v("re"), v("rest"))
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprListGlobalRace), v("ps"), v("vc'"), v("tid"), res, v("ps'")),
				evalW(v("lh"), v("gh"), v("re"), kSome(valTy, v("val"))),
			}
		}),
		// 46 StepReturnDoneRace
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"re", exprTy}, {"rest", kList(exprTy)},
			{"lh", heapTy}, {"vc", vcTy}, {"vc'", vcTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			res := kCons(exprTy, v("re"), v("rest"))
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.HasExprListGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), v("vc'"), v("tid"), res),
			}
		}),
		// 46 StepReturnVoidDone
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"lh", heapTy}, {"vc", vcTy}, {"g", gTy}}, func(_ func(string) kernel.Term) []kernel.Term { return nil }),
		// 47 StepPanic
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"ve", exprTy}, {"val", valTy}, {"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"fs", frameListTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				evalW(v("lh"), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("ve"), kSome(valTy, v("val"))),
			}
		}),
		// 48 StepPanicRunDefer
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"ve", exprTy}, {"pv", valTy}, {"funcId", natTy}, {"argVs", kList(valTy)}, {"fn", funcTy}, {"rest", deferListTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"vc", vcTy}, {"fs", frameListTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.FuncLookupEq), v("p"), v("funcId"), kSome(funcTy, v("fn"))),
				kApps(kConst(opsem.BindParamsEq), v("lh"), kernel.App(kConst(opsem.FuncParams), v("fn")), v("argVs"), v("lh'")),
			}
		}),
		// 49 StepPanicRecovered
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"ve", exprTy}, {"lh", heapTy}, {"ds", deferListTy}, {"vc", vcTy}, {"fs", frameListTy}, {"g", gTy}}, func(_ func(string) kernel.Term) []kernel.Term { return nil }),
		// 50 StepPanicUncaught
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"ve", exprTy}, {"pv", valTy}, {"lh", heapTy}, {"vc", vcTy}, {"g", gTy}}, func(_ func(string) kernel.Term) []kernel.Term { return nil }),
		// 51 StepRecover
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"pv", valTy}, {"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"vc", vcTy}, {"fs", frameListTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), v("pv"), v("lh'")),
			}
		}),

		// 52 StepDeclInit
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"id", natTy}, {"ty", tyTy}, {"init", exprTy}, {"val", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("init"), v("ps'")),
				evalW(v("lh"), v("gh"), v("init"), kSome(valTy, v("val"))),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("id"), v("val"), v("lh'")),
			}
		}),
		// 53 StepDeclInitRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"id", natTy}, {"ty", tyTy}, {"init", exprTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("init"))}
		}),
		// 54 StepDeclZero
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"id", natTy}, {"ty", tyTy}, {"zv", valTy}, {"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"fs", frameListTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.ZeroValEq), v("ty"), v("zv")),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("id"), v("zv"), v("lh'")),
			}
		}),
		// 55 StepExprSkip
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"e", exprTy}, {"val", valTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("e"), v("ps'")),
				evalW(v("lh"), v("gh"), v("e"), kSome(valTy, v("val"))),
			}
		}),
		// 56 StepExprRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"e", exprTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("e"))}
		}),
		// 57 StepAssertTrue
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", exprTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("c"), v("ps'")),
				evalW(v("lh"), v("gh"), v("c"), kSome(valTy, kernel.App(kConst(opsem.ValBool), kConst(opsem.BoolTrue)))),
			}
		}),
		// 58 StepAssertFalsePanic
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", exprTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("c"), v("ps'")),
				evalW(v("lh"), v("gh"), v("c"), kSome(valTy, kernel.App(kConst(opsem.ValBool), kConst(opsem.BoolFalse)))),
			}
		}),
		// 59 StepAssertRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"c", exprTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("c"))}
		}),
		// 60 StepObserve
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"es", kList(exprTy)}, {"vs", valListTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprListGlobalRace), v("ps"), v("vc'"), v("tid"), v("es"), v("ps'")),
				evalLW(v("lh"), v("gh"), v("es"), kSome(valListTy, v("vs"))),
			}
		}),
		// 61 StepObserveRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"es", kList(exprTy)}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprListGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("es"))}
		}),
		// 62 StepCall
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)}, {"funcId", natTy}, {"argEs", kList(exprTy)}, {"argVs", valListTy}, {"fn", funcTy},
			{"lh", heapTy}, {"calleeH", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprListGlobalRace), v("ps"), v("vc'"), v("tid"), v("argEs"), v("ps'")),
				kApps(kConst(opsem.FuncLookupEq), v("p"), v("funcId"), kSome(funcTy, v("fn"))),
				evalLW(v("lh"), v("gh"), v("argEs"), kSome(valListTy, v("argVs"))),
				kApps(kConst(opsem.BindParamsEq), kNil(kProd(natTy, valTy)), kernel.App(kConst(opsem.FuncParams), v("fn")), v("argVs"), v("calleeH")),
			}
		}),
		// 63 StepCallRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)}, {"funcId", natTy}, {"argEs", kList(exprTy)}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprListGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("argEs"))}
		}),
		// 64 StepCallRunStep (recursive: 1 IH)
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)}, {"b", stmtTy}, {"b'", stmtTy},
			{"l", locTy}, {"l'", locTy}, {"g", gTy}, {"g'", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				step(v("p"), v("tid"), runCfg(v("b"), v("l"), v("g")), runCfg(v("b'"), v("l'"), v("g'"))),
				kApps(kConst(StepShape), v("tid"), runCfg(v("b"), v("l"), v("g")), runCfg(v("b'"), v("l'"), v("g'"))),
			}
		}, func(_ func(string) kernel.Term, _ func(int) kernel.Term) kernel.Term { return tTrue }),
		// 65 StepCallRunUB (recursive: 1 IH)
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)}, {"b", stmtTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				step(v("p"), v("tid"), runCfg(v("b"), v("l"), v("g")), kConst(opsem.ConfigUB)),
				kApps(kConst(StepShape), v("tid"), runCfg(v("b"), v("l"), v("g")), kConst(opsem.ConfigUB)),
			}
		}, func(_ func(string) kernel.Term, _ func(int) kernel.Term) kernel.Term { return tTrue }),
		// 66 StepCallRunReturn
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)}, {"res", kList(exprTy)}, {"vals", valListTy},
			{"calleeH", heapTy}, {"savedLh", heapTy}, {"savedLh'", heapTy}, {"savedDs", deferListTy}, {"savedPan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprListGlobalRace), v("ps"), v("vc'"), v("tid"), v("res"), v("ps'")),
				evalLW(v("calleeH"), v("gh"), v("res"), kSome(valListTy, v("vals"))),
				kApps(kConst(opsem.BindParamsEq), v("savedLh"), v("dsts"), v("vals"), v("savedLh'")),
			}
		}),
		// 67 StepCallRunReturnRace
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)}, {"res", kList(exprTy)},
			{"calleeH", heapTy}, {"savedLh", heapTy}, {"savedDs", deferListTy}, {"savedPan", panicTy}, {"vc", vcTy}, {"fs", frameListTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.HasExprListGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), v("vc"), v("tid"), v("res")),
			}
		}),
		// 68 StepCallRunReturnVoid
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)},
			{"calleeH", heapTy}, {"savedLh", heapTy}, {"savedDs", deferListTy}, {"savedPan", panicTy}, {"fs", frameListTy}, {"vc", vcTy}, {"g", gTy},
		}, func(_ func(string) kernel.Term) []kernel.Term { return nil }),
		// 69 StepCallRunSkip
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)},
			{"calleeH", heapTy}, {"savedLh", heapTy}, {"savedDs", deferListTy}, {"savedPan", panicTy}, {"fs", frameListTy}, {"vc", vcTy}, {"g", gTy},
		}, func(_ func(string) kernel.Term) []kernel.Term { return nil }),
		// 70 StepCallRunSkipDefer
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)}, {"funcId", natTy}, {"argVs", valListTy}, {"fn", funcTy}, {"rest", deferListTy},
			{"calleeH", heapTy}, {"calleeH'", heapTy}, {"vc", vcTy}, {"fs", frameListTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.FuncLookupEq), v("p"), v("funcId"), kSome(funcTy, v("fn"))),
				kApps(kConst(opsem.BindParamsEq), v("calleeH"), kernel.App(kConst(opsem.FuncParams), v("fn")), v("argVs"), v("calleeH'")),
			}
		}),
		// 71 StepCallRunPanic
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dsts", kList(natTy)}, {"ve", exprTy}, {"pv", valTy},
			{"calleeH", heapTy}, {"savedLh", heapTy}, {"savedDs", deferListTy}, {"savedPan", panicTy}, {"fs", frameListTy}, {"vc", vcTy}, {"g", gTy},
		}, func(_ func(string) kernel.Term) []kernel.Term { return nil }),
		// 72 StepReadFieldOK
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"base", exprTy}, {"field", natTy},
			{"bAddr", natTy}, {"addr", natTy}, {"val", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psB", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccRead), v("tm"))
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")),
				evalW(v("lh"), v("gh"), v("base"), kSome(valTy, kernel.App(kConst(opsem.ValPtr), v("bAddr")))),
				kApps(kConst(opsem.NatAddEq), v("bAddr"), v("field"), v("addr")),
				raceW(v("psB"), v("vc'"), acc, kConst(opsem.BoolFalse)),
				kApps(kConst(opsem.HeapLookupEq), v("gh"), v("addr"), kSome(valTy, v("val"))),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), v("val"), v("lh'")),
			}
		}),
		// 73 StepReadFieldRace
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"base", exprTy}, {"field", natTy},
			{"bAddr", natTy}, {"addr", natTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			vc := kernel.App(kConst(opsem.LocalVC), v("l"))
			return []kernel.Term{
				evalW(kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("base"), kSome(valTy, kernel.App(kConst(opsem.ValPtr), v("bAddr")))),
				kApps(kConst(opsem.NatAddEq), v("bAddr"), v("field"), v("addr")),
				kApps(kConst(opsem.VCGetEq), vc, v("tid"), v("tm")),
				raceW(kernel.App(kConst(opsem.GlobalPending), v("g")), vc, mkAcc(v("tid"), v("addr"), kConst(opsem.AccRead), v("tm")), kConst(opsem.BoolTrue)),
			}
		}),
		// 74 StepReadFieldBaseRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"base", exprTy}, {"field", natTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("base"))}
		}),
		// 75 StepWriteFieldOK
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"field", natTy}, {"rhs", exprTy},
			{"bAddr", natTy}, {"addr", natTy}, {"val", valTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psB", accListTy}, {"psR", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccWrite), v("tm"))
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")),
				kApps(kConst(opsem.NoExprGlobalRace), v("psB"), v("vc'"), v("tid"), v("rhs"), v("psR")),
				evalW(v("lh"), v("gh"), v("base"), kSome(valTy, kernel.App(kConst(opsem.ValPtr), v("bAddr")))),
				kApps(kConst(opsem.NatAddEq), v("bAddr"), v("field"), v("addr")),
				raceW(v("psR"), v("vc'"), acc, kConst(opsem.BoolFalse)),
				evalW(v("lh"), v("gh"), v("rhs"), kSome(valTy, v("val"))),
				kApps(kConst(opsem.HeapWriteEq), v("gh"), v("addr"), v("val"), v("gh'")),
			}
		}),
		// 76 StepWriteFieldRace
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"field", natTy}, {"rhs", exprTy},
			{"bAddr", natTy}, {"addr", natTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			vc := kernel.App(kConst(opsem.LocalVC), v("l"))
			return []kernel.Term{
				evalW(kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("base"), kSome(valTy, kernel.App(kConst(opsem.ValPtr), v("bAddr")))),
				kApps(kConst(opsem.NatAddEq), v("bAddr"), v("field"), v("addr")),
				kApps(kConst(opsem.VCGetEq), vc, v("tid"), v("tm")),
				raceW(kernel.App(kConst(opsem.GlobalPending), v("g")), vc, mkAcc(v("tid"), v("addr"), kConst(opsem.AccWrite), v("tm")), kConst(opsem.BoolTrue)),
			}
		}),
		// 77 StepWriteFieldBaseRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"field", natTy}, {"rhs", exprTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("base"))}
		}),
		// 78 StepWriteFieldERace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"field", natTy}, {"rhs", exprTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("rhs"))}
		}),
		// 79 StepReadIndexOK
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"base", exprTy}, {"idxE", exprTy},
			{"bAddr", natTy}, {"bv", kConst(opsem.BitVecType)}, {"s", boolTy}, {"idx", natTy}, {"addr", natTy}, {"val", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psB", accListTy}, {"psI", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccRead), v("tm"))
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")),
				kApps(kConst(opsem.NoExprGlobalRace), v("psB"), v("vc'"), v("tid"), v("idxE"), v("psI")),
				evalW(v("lh"), v("gh"), v("base"), kSome(valTy, kernel.App(kConst(opsem.ValPtr), v("bAddr")))),
				evalW(v("lh"), v("gh"), v("idxE"), kSome(valTy, kApps(kConst(opsem.ValInt), v("bv"), v("s")))),
				kApps(kConst(opsem.BVToNatEq), v("bv"), v("idx")),
				kApps(kConst(opsem.NatAddEq), v("bAddr"), v("idx"), v("addr")),
				raceW(v("psI"), v("vc'"), acc, kConst(opsem.BoolFalse)),
				kApps(kConst(opsem.HeapLookupEq), v("gh"), v("addr"), kSome(valTy, v("val"))),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), v("val"), v("lh'")),
			}
		}),
		// 80 StepReadIndexRace
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"base", exprTy}, {"idxE", exprTy},
			{"bAddr", natTy}, {"bv", kConst(opsem.BitVecType)}, {"s", boolTy}, {"idx", natTy}, {"addr", natTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			vc := kernel.App(kConst(opsem.LocalVC), v("l"))
			return []kernel.Term{
				evalW(kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("base"), kSome(valTy, kernel.App(kConst(opsem.ValPtr), v("bAddr")))),
				evalW(kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("idxE"), kSome(valTy, kApps(kConst(opsem.ValInt), v("bv"), v("s")))),
				kApps(kConst(opsem.BVToNatEq), v("bv"), v("idx")),
				kApps(kConst(opsem.NatAddEq), v("bAddr"), v("idx"), v("addr")),
				kApps(kConst(opsem.VCGetEq), vc, v("tid"), v("tm")),
				raceW(kernel.App(kConst(opsem.GlobalPending), v("g")), vc, mkAcc(v("tid"), v("addr"), kConst(opsem.AccRead), v("tm")), kConst(opsem.BoolTrue)),
			}
		}),
		// 81 StepReadIndexBaseRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"base", exprTy}, {"idxE", exprTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("base"))}
		}),
		// 82 StepReadIndexIdxRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"base", exprTy}, {"idxE", exprTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("idxE"))}
		}),
		// 83 StepWriteIndexOK
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"idxE", exprTy}, {"rhs", exprTy},
			{"bAddr", natTy}, {"bv", kConst(opsem.BitVecType)}, {"s", boolTy}, {"idx", natTy}, {"addr", natTy}, {"val", valTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psB", accListTy}, {"psI", accListTy}, {"psR", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccWrite), v("tm"))
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")),
				kApps(kConst(opsem.NoExprGlobalRace), v("psB"), v("vc'"), v("tid"), v("idxE"), v("psI")),
				kApps(kConst(opsem.NoExprGlobalRace), v("psI"), v("vc'"), v("tid"), v("rhs"), v("psR")),
				evalW(v("lh"), v("gh"), v("base"), kSome(valTy, kernel.App(kConst(opsem.ValPtr), v("bAddr")))),
				evalW(v("lh"), v("gh"), v("idxE"), kSome(valTy, kApps(kConst(opsem.ValInt), v("bv"), v("s")))),
				kApps(kConst(opsem.BVToNatEq), v("bv"), v("idx")),
				kApps(kConst(opsem.NatAddEq), v("bAddr"), v("idx"), v("addr")),
				raceW(v("psR"), v("vc'"), acc, kConst(opsem.BoolFalse)),
				evalW(v("lh"), v("gh"), v("rhs"), kSome(valTy, v("val"))),
				kApps(kConst(opsem.HeapWriteEq), v("gh"), v("addr"), v("val"), v("gh'")),
			}
		}),
		// 84 StepWriteIndexRace
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"idxE", exprTy}, {"rhs", exprTy},
			{"bAddr", natTy}, {"bv", kConst(opsem.BitVecType)}, {"s", boolTy}, {"idx", natTy}, {"addr", natTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			vc := kernel.App(kConst(opsem.LocalVC), v("l"))
			return []kernel.Term{
				evalW(kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("base"), kSome(valTy, kernel.App(kConst(opsem.ValPtr), v("bAddr")))),
				evalW(kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("idxE"), kSome(valTy, kApps(kConst(opsem.ValInt), v("bv"), v("s")))),
				kApps(kConst(opsem.BVToNatEq), v("bv"), v("idx")),
				kApps(kConst(opsem.NatAddEq), v("bAddr"), v("idx"), v("addr")),
				kApps(kConst(opsem.VCGetEq), vc, v("tid"), v("tm")),
				raceW(kernel.App(kConst(opsem.GlobalPending), v("g")), vc, mkAcc(v("tid"), v("addr"), kConst(opsem.AccWrite), v("tm")), kConst(opsem.BoolTrue)),
			}
		}),
		// 85 StepWriteIndexBaseRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"idxE", exprTy}, {"rhs", exprTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("base"))}
		}),
		// 86 StepWriteIndexIdxRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"idxE", exprTy}, {"rhs", exprTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("idxE"))}
		}),
		// 87 StepWriteIndexERace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"idxE", exprTy}, {"rhs", exprTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("rhs"))}
		}),
		// 88 StepSeqBranch
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"lbl", natTy}, {"s2", stmtTy}, {"l", locTy}, {"g", gTy}}, func(_ func(string) kernel.Term) []kernel.Term { return nil }),
		// 89 StepForRunStep (recursive: 1 IH)
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", optExprTy}, {"b", stmtTy}, {"cur", stmtTy}, {"cur'", stmtTy},
			{"l", locTy}, {"l'", locTy}, {"g", gTy}, {"g'", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.CanSeqLeftEq), v("cur"), kConst(opsem.BoolTrue)),
				step(v("p"), v("tid"), runCfg(v("cur"), v("l"), v("g")), runCfg(v("cur'"), v("l'"), v("g'"))),
				kApps(kConst(StepShape), v("tid"), runCfg(v("cur"), v("l"), v("g")), runCfg(v("cur'"), v("l'"), v("g'"))),
			}
		}, func(_ func(string) kernel.Term, _ func(int) kernel.Term) kernel.Term { return tTrue }),
		// 90 StepForRunUB (recursive: 1 IH)
		lamForall([]bnd{
			{"p", progTy}, {"tid", natTy}, {"c", optExprTy}, {"b", stmtTy}, {"cur", stmtTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				step(v("p"), v("tid"), runCfg(v("cur"), v("l"), v("g")), kConst(opsem.ConfigUB)),
				kApps(kConst(StepShape), v("tid"), runCfg(v("cur"), v("l"), v("g")), kConst(opsem.ConfigUB)),
			}
		}, func(_ func(string) kernel.Term, _ func(int) kernel.Term) kernel.Term { return tTrue }),
		// 91 StepForRunSkip
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"c", optExprTy}, {"b", stmtTy}, {"l", locTy}, {"g", gTy}}, func(_ func(string) kernel.Term) []kernel.Term { return nil }),
		// StepForRunBreak
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"c", optExprTy}, {"b", stmtTy}, {"l", locTy}, {"g", gTy}}, func(_ func(string) kernel.Term) []kernel.Term { return nil }),
		// 93 StepForRunReturn
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"c", optExprTy}, {"b", stmtTy}, {"res", kList(exprTy)}, {"l", locTy}, {"g", gTy}}, func(_ func(string) kernel.Term) []kernel.Term { return nil }),
		// 94 StepForRunPanic
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"c", optExprTy}, {"b", stmtTy}, {"ve", exprTy}, {"l", locTy}, {"g", gTy}}, func(_ func(string) kernel.Term) []kernel.Term { return nil }),
		// 95 StepMakeChan
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"dstTy", tyTy}, {"elemTy", tyTy}, {"cap", natTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"cs'", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			emptyVC := kNil(kProd(natTy, natTy))
			newCh := kApps(kConst(opsem.ChanStateMk), v("cap"), kConst(opsem.BoolFalse), kNil(chEntryTy), emptyVC)
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.ChanWriteEq), v("cs"), v("na"), newCh, v("cs'")),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), kernel.App(kConst(opsem.ValChan), v("na")), v("lh'")),
			}
		}),
		// 96 StepChanRecvOk
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"valDst", natTy}, {"okDst", natTy}, {"chE", exprTy}, {"addr", natTy},
			{"cap", natTy}, {"closed", boolTy}, {"val", valTy}, {"msgVC", vcTy}, {"rest", kList(chEntryTy)}, {"closeVC", vcTy},
			{"lh", heapTy}, {"lh1", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"cs'", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				evalW(v("lh"), v("gh"), v("chE"), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
				kApps(kConst(opsem.ChanLookupEq), v("cs"), v("addr"), kSome(chTy, kApps(kConst(opsem.ChanStateMk), v("cap"), v("closed"), kCons(chEntryTy, kPair(valTy, vcTy, v("val"), v("msgVC")), v("rest")), v("closeVC")))),
				kApps(kConst(opsem.VCJoinEq), v("vc"), v("msgVC"), v("vcJ")),
				kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("valDst"), v("val"), v("lh1")),
				kApps(kConst(opsem.HeapWriteEq), v("lh1"), v("okDst"), kernel.App(kConst(opsem.ValBool), kConst(opsem.BoolTrue)), v("lh'")),
				kApps(kConst(opsem.ChanWriteEq), v("cs"), v("addr"), kApps(kConst(opsem.ChanStateMk), v("cap"), v("closed"), v("rest"), v("closeVC")), v("cs'")),
			}
		}),
		// 97 StepChanRecvOkClosed
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"valDst", natTy}, {"okDst", natTy}, {"chE", exprTy}, {"addr", natTy},
			{"cap", natTy}, {"closeVC", vcTy},
			{"lh", heapTy}, {"lh1", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				evalW(v("lh"), v("gh"), v("chE"), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
				kApps(kConst(opsem.ChanLookupEq), v("cs"), v("addr"), kSome(chTy, kApps(kConst(opsem.ChanStateMk), v("cap"), kConst(opsem.BoolTrue), kNil(chEntryTy), v("closeVC")))),
				kApps(kConst(opsem.VCJoinEq), v("vc"), v("closeVC"), v("vcJ")),
				kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("valDst"), kConst(opsem.ValNil), v("lh1")),
				kApps(kConst(opsem.HeapWriteEq), v("lh1"), v("okDst"), kernel.App(kConst(opsem.ValBool), kConst(opsem.BoolFalse)), v("lh'")),
			}
		}),
		// 98 StepAllocStruct
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"stride", natTy}, {"na'", natTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NatAddEq), v("na"), v("stride"), v("na'")),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), kernel.App(kConst(opsem.ValPtr), v("na")), v("lh'")),
			}
		}),
		// 99 StepInitMutex
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"field", natTy}, {"bAddr", natTy}, {"addr", natTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"ms'", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psB", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			emptyVC := kNil(kProd(natTy, natTy))
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")),
				evalW(v("lh"), v("gh"), v("base"), kSome(valTy, kernel.App(kConst(opsem.ValPtr), v("bAddr")))),
				kApps(kConst(opsem.NatAddEq), v("bAddr"), v("field"), v("addr")),
				kApps(kConst(opsem.HeapWriteEq), v("gh"), v("addr"), kernel.App(kConst(opsem.ValMutex), v("addr")), v("gh'")),
				kApps(kConst(opsem.MutexWriteEq), v("ms"), v("addr"), kernel.App(kConst(opsem.MutexUnlocked), emptyVC), v("ms'")),
			}
		}),
		// StepMakeSlice
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"lenE", exprTy}, {"elemTy", tyTy},
			{"bv", kConst(opsem.BitVecType)}, {"s", boolTy}, {"len", natTy}, {"lenBV", kConst(opsem.BitVecType)}, {"zv", valTy}, {"na'", natTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"gh1", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psL", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			base := kernel.App(kConst(opsem.NatSucc), v("na"))
			nonNeg := kApps(kConst(opsem.BoolOr), kernel.App(kConst(opsem.BoolNot), v("s")), kernel.App(kConst(opsem.BoolNot), kernel.App(kConst(opsem.BitsSign), kernel.App(kConst(opsem.BitVecBits), v("bv")))))
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("lenE"), v("psL")),
				evalW(v("lh"), v("gh"), v("lenE"), kSome(valTy, kApps(kConst(opsem.ValInt), v("bv"), v("s")))),
				kEq(boolTy, nonNeg, kConst(opsem.BoolTrue)),
				kApps(kConst(opsem.BVToNatEq), v("bv"), v("len")),
				kApps(kConst(opsem.NatToBVEq), kConst(opsem.BitWidthW64), v("len"), v("lenBV")),
				kApps(kConst(opsem.ZeroValEq), v("elemTy"), v("zv")),
				kApps(kConst(opsem.HeapWriteEq), v("gh"), v("na"), kApps(kConst(opsem.ValInt), v("lenBV"), kConst(opsem.BoolTrue)), v("gh1")),
				kApps(kConst(opsem.InitSliceHeapEq), v("gh1"), base, v("len"), v("zv"), v("gh'")),
				kApps(kConst(opsem.NatAddEq), base, v("len"), v("na'")),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), kernel.App(kConst(opsem.ValPtr), base), v("lh'")),
			}
		}),
		// 101 StepLen
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"sliceE", exprTy}, {"basePrev", natTy}, {"val", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psS", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("sliceE"), v("psS")),
				evalW(v("lh"), v("gh"), v("sliceE"), kSome(valTy, kernel.App(kConst(opsem.ValPtr), kernel.App(kConst(opsem.NatSucc), v("basePrev"))))),
				kApps(kConst(opsem.HeapLookupEq), v("gh"), v("basePrev"), kSome(valTy, v("val"))),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), v("val"), v("lh'")),
			}
		}),
		// 102 StepLenNil
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"sliceE", exprTy}, {"zeroBV", kConst(opsem.BitVecType)},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psS", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("sliceE"), v("psS")),
				evalW(v("lh"), v("gh"), v("sliceE"), kSome(valTy, kConst(opsem.ValNil))),
				kApps(kConst(opsem.NatToBVEq), kConst(opsem.BitWidthW64), kConst(opsem.NatZero), v("zeroBV")),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), kApps(kConst(opsem.ValInt), v("zeroBV"), kConst(opsem.BoolTrue)), v("lh'")),
			}
		}),
		// StepCopy
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dstE", exprTy}, {"srcE", exprTy},
			{"dstPrev", natTy}, {"srcPrev", natTy}, {"dbv", kConst(opsem.BitVecType)}, {"dsgn", boolTy}, {"sbv", kConst(opsem.BitVecType)}, {"ssgn", boolTy},
			{"dlen", natTy}, {"slen", natTy}, {"n", natTy}, {"tm", natTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy},
			{"ps", accListTy}, {"psD", accListTy}, {"psS", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			dstBase := kernel.App(kConst(opsem.NatSucc), v("dstPrev"))
			srcBase := kernel.App(kConst(opsem.NatSucc), v("srcPrev"))
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("dstE"), v("psD")),
				kApps(kConst(opsem.NoExprGlobalRace), v("psD"), v("vc'"), v("tid"), v("srcE"), v("psS")),
				evalW(v("lh"), v("gh"), v("dstE"), kSome(valTy, kernel.App(kConst(opsem.ValPtr), dstBase))),
				evalW(v("lh"), v("gh"), v("srcE"), kSome(valTy, kernel.App(kConst(opsem.ValPtr), srcBase))),
				kApps(kConst(opsem.HeapLookupEq), v("gh"), v("dstPrev"), kSome(valTy, kApps(kConst(opsem.ValInt), v("dbv"), v("dsgn")))),
				kApps(kConst(opsem.HeapLookupEq), v("gh"), v("srcPrev"), kSome(valTy, kApps(kConst(opsem.ValInt), v("sbv"), v("ssgn")))),
				kApps(kConst(opsem.BVToNatEq), v("dbv"), v("dlen")),
				kApps(kConst(opsem.BVToNatEq), v("sbv"), v("slen")),
				kApps(kConst(opsem.NatMinEq), v("dlen"), v("slen"), v("n")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				kApps(kConst(opsem.NoCopySliceRace), v("psS"), v("vc'"), v("tid"), v("tm"), dstBase, srcBase, kConst(opsem.NatZero), v("n"), v("ps'")),
				kApps(kConst(opsem.CopySliceHeapEq), v("gh"), dstBase, srcBase, v("n"), v("gh'")),
			}
		}),
		// 104 StepAtomicLoadPtr
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"base", exprTy}, {"field", natTy},
			{"bAddr", natTy}, {"addr", natTy}, {"val", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"avc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psB", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccAtomicRead), v("tm"))
			return []kernel.Term{
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc"), v("tid"), v("base"), v("psB")),
				evalW(v("lh"), v("gh"), v("base"), kSome(valTy, kernel.App(kConst(opsem.ValPtr), v("bAddr")))),
				kApps(kConst(opsem.NatAddEq), v("bAddr"), v("field"), v("addr")),
				kApps(kConst(opsem.HeapLookupEq), v("gh"), v("addr"), kSome(valTy, v("val"))),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), v("val"), v("lh'")),
				kApps(kConst(opsem.VCMapGetEq), v("av"), v("addr"), v("avc")),
				kApps(kConst(opsem.VCJoinEq), v("vc"), v("avc"), v("vcJ")),
				kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(v("psB"), v("vc'"), acc, kConst(opsem.BoolFalse)),
			}
		}),
		// 105 StepAtomicLoadPtrRace
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"base", exprTy}, {"field", natTy},
			{"bAddr", natTy}, {"addr", natTy}, {"avc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccAtomicRead), v("tm"))
			return []kernel.Term{
				evalW(kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("base"), kSome(valTy, kernel.App(kConst(opsem.ValPtr), v("bAddr")))),
				kApps(kConst(opsem.NatAddEq), v("bAddr"), v("field"), v("addr")),
				kApps(kConst(opsem.VCMapGetEq), kernel.App(kConst(opsem.GlobalAtomicVC), v("g")), v("addr"), v("avc")),
				kApps(kConst(opsem.VCJoinEq), kernel.App(kConst(opsem.LocalVC), v("l")), v("avc"), v("vcJ")),
				kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(kernel.App(kConst(opsem.GlobalPending), v("g")), v("vc'"), acc, kConst(opsem.BoolTrue)),
			}
		}),
		// 106 StepAtomicLoadPtrBRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"base", exprTy}, {"field", natTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("base"))}
		}),
		// 107 StepAtomicAddPtr
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"base", exprTy}, {"field", natTy}, {"de", exprTy},
			{"bAddr", natTy}, {"addr", natTy}, {"oldV", valTy}, {"dV", valTy}, {"newV", valTy},
			{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"oldAvc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
			{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"av'", vcMapTy}, {"ps", accListTy}, {"psB", accListTy}, {"psD", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccAtomicWrite), v("tm"))
			return []kernel.Term{
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc"), v("tid"), v("base"), v("psB")),
				kApps(kConst(opsem.NoExprGlobalRace), v("psB"), v("vc"), v("tid"), v("de"), v("psD")),
				evalW(v("lh"), v("gh"), v("base"), kSome(valTy, kernel.App(kConst(opsem.ValPtr), v("bAddr")))),
				kApps(kConst(opsem.NatAddEq), v("bAddr"), v("field"), v("addr")),
				kApps(kConst(opsem.HeapLookupEq), v("gh"), v("addr"), kSome(valTy, v("oldV"))),
				evalW(v("lh"), v("gh"), v("de"), kSome(valTy, v("dV"))),
				kApps(kConst(opsem.EvalBinOpEq), kConst(opsem.BinOpAdd), v("oldV"), v("dV"), kSome(valTy, v("newV"))),
				kApps(kConst(opsem.HeapWriteEq), v("lh"), v("dst"), v("newV"), v("lh'")),
				kApps(kConst(opsem.HeapWriteEq), v("gh"), v("addr"), v("newV"), v("gh'")),
				kApps(kConst(opsem.VCMapGetEq), v("av"), v("addr"), v("oldAvc")),
				kApps(kConst(opsem.VCJoinEq), v("vc"), v("oldAvc"), v("vcJ")),
				kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(v("psD"), v("vc'"), acc, kConst(opsem.BoolFalse)),
				kApps(kConst(opsem.VCMapSetEq), v("av"), v("addr"), v("vc'"), v("av'")),
			}
		}),
		// 108 StepAtomicAddPtrRace
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"base", exprTy}, {"field", natTy}, {"de", exprTy},
			{"bAddr", natTy}, {"addr", natTy}, {"oldAvc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			acc := mkAcc(v("tid"), v("addr"), kConst(opsem.AccAtomicWrite), v("tm"))
			return []kernel.Term{
				evalW(kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("base"), kSome(valTy, kernel.App(kConst(opsem.ValPtr), v("bAddr")))),
				kApps(kConst(opsem.NatAddEq), v("bAddr"), v("field"), v("addr")),
				kApps(kConst(opsem.VCMapGetEq), kernel.App(kConst(opsem.GlobalAtomicVC), v("g")), v("addr"), v("oldAvc")),
				kApps(kConst(opsem.VCJoinEq), kernel.App(kConst(opsem.LocalVC), v("l")), v("oldAvc"), v("vcJ")),
				kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				raceW(kernel.App(kConst(opsem.GlobalPending), v("g")), v("vc'"), acc, kConst(opsem.BoolTrue)),
			}
		}),
		// 109 StepAtomicAddPtrBRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"base", exprTy}, {"field", natTy}, {"de", exprTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("base"))}
		}),
		// 110 StepAtomicAddPtrDRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"base", exprTy}, {"field", natTy}, {"de", exprTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("de"))}
		}),
		// StepInitMutexBRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"base", exprTy}, {"field", natTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("base"))}
		}),
		// StepMakeSliceNegPanic
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"lenE", exprTy}, {"elemTy", tyTy}, {"bv", kConst(opsem.BitVecType)},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psL", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("lenE"), v("psL")),
				evalW(v("lh"), v("gh"), v("lenE"), kSome(valTy, kApps(kConst(opsem.ValInt), v("bv"), kConst(opsem.BoolTrue)))),
				kEq(boolTy, kernel.App(kConst(opsem.BitsSign), kernel.App(kConst(opsem.BitVecBits), v("bv"))), kConst(opsem.BoolTrue)),
			}
		}),
		// StepMakeSliceLRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"lenE", exprTy}, {"elemTy", tyTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("lenE"))}
		}),
		// StepLenRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"dst", natTy}, {"sliceE", exprTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("sliceE"))}
		}),
		// StepCopyNilDst
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dstE", exprTy}, {"srcE", exprTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psD", accListTy}, {"psS", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("dstE"), v("psD")),
				kApps(kConst(opsem.NoExprGlobalRace), v("psD"), v("vc'"), v("tid"), v("srcE"), v("psS")),
				evalW(v("lh"), v("gh"), v("dstE"), kSome(valTy, kConst(opsem.ValNil))),
			}
		}),
		// StepCopyNilSrc
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dstE", exprTy}, {"srcE", exprTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"psD", accListTy}, {"psS", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("dstE"), v("psD")),
				kApps(kConst(opsem.NoExprGlobalRace), v("psD"), v("vc'"), v("tid"), v("srcE"), v("psS")),
				evalW(v("lh"), v("gh"), v("srcE"), kSome(valTy, kConst(opsem.ValNil))),
			}
		}),
		// StepCopyDRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"dstE", exprTy}, {"srcE", exprTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("dstE"))}
		}),
		// StepCopySRace
		triv([]bnd{{"p", progTy}, {"tid", natTy}, {"dstE", exprTy}, {"srcE", exprTy}, {"l", locTy}, {"g", gTy}}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("srcE"))}
		}),
		// StepCopyElemRace
		triv([]bnd{
			{"p", progTy}, {"tid", natTy}, {"dstE", exprTy}, {"srcE", exprTy},
			{"dstPrev", natTy}, {"srcPrev", natTy}, {"dbv", kConst(opsem.BitVecType)}, {"dsgn", boolTy}, {"sbv", kConst(opsem.BitVecType)}, {"ssgn", boolTy},
			{"dlen", natTy}, {"slen", natTy}, {"n", natTy}, {"tm", natTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy},
			{"ps", accListTy}, {"psD", accListTy}, {"psS", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			dstBase := kernel.App(kConst(opsem.NatSucc), v("dstPrev"))
			srcBase := kernel.App(kConst(opsem.NatSucc), v("srcPrev"))
			return []kernel.Term{
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("tid"), v("dstE"), v("psD")),
				kApps(kConst(opsem.NoExprGlobalRace), v("psD"), v("vc'"), v("tid"), v("srcE"), v("psS")),
				evalW(v("lh"), v("gh"), v("dstE"), kSome(valTy, kernel.App(kConst(opsem.ValPtr), dstBase))),
				evalW(v("lh"), v("gh"), v("srcE"), kSome(valTy, kernel.App(kConst(opsem.ValPtr), srcBase))),
				kApps(kConst(opsem.HeapLookupEq), v("gh"), v("dstPrev"), kSome(valTy, kApps(kConst(opsem.ValInt), v("dbv"), v("dsgn")))),
				kApps(kConst(opsem.HeapLookupEq), v("gh"), v("srcPrev"), kSome(valTy, kApps(kConst(opsem.ValInt), v("sbv"), v("ssgn")))),
				kApps(kConst(opsem.BVToNatEq), v("dbv"), v("dlen")),
				kApps(kConst(opsem.BVToNatEq), v("sbv"), v("slen")),
				kApps(kConst(opsem.NatMinEq), v("dlen"), v("slen"), v("n")),
				kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
				kApps(kConst(opsem.HasCopySliceRace), v("psS"), v("vc'"), v("tid"), v("tm"), dstBase, srcBase, kConst(opsem.NatZero), v("n")),
			}
		}),
	}

	args := make([]kernel.Term, 0, len(minors)+6)
	args = append(args, motive)
	args = append(args, minors...)
	args = append(args, kVar(4), kVar(3), kVar(2), kVar(1), kVar(0))
	proof := kLam("p", progTy, kLam("tid", natTy, kLam("c1", cfgTy, kLam("c2", cfgTy,
		kLam("h", step(kVar(3), kVar(2), kVar(1), kVar(0)),
			kApps(kConst(opsem.Step+".rec"), args...)),
	))))
	return proveAndAdd(env, StepSoundShape, stepSoundShapeProp(), proof)
}

func proveHoareRules(env *kernel.Env,
	natTy, boolTy, tyTy, exprTy, stmtTy, valTy, gTy, locTy, cfgTy, progTy, gPredTy, maskTy, assnTy, vcTy, muTy, chTy, heapTy, muMapTy, chMapTy, vcMapTy, accTy, accListTy, chEntryTy, deferListTy, panicTy, valPredTy kernel.Term,
	runCfg func(s, l, g kernel.Term) kernel.Term,
	mkLoc func(h, ds, p, vc, fs kernel.Term) kernel.Term,
	mkG func(h, ms, cs, av, ps, na, obs kernel.Term) kernel.Term,
	mkAcc func(tid, addr, kind, tm kernel.Term) kernel.Term,
	evalW func(h, gh, e, res kernel.Term) kernel.Term,
	raceW func(ps, vc, acc, res kernel.Term) kernel.Term,
) error {
	// Helper: prove Bool.true ≠ Bool.false and Option.some x = Option.some y -> x = y and MutexState.locked ≠ unlocked.
	boolTag := kLam("b", boolTy, kApps(kConst(opsem.BoolRec, lOne), kLam("_", boolTy, tProp), kConst(opsem.FalseType), kConst(opsem.TrueType), kVar(0)))
	trueNeFalse := kLam("h", kEq(boolTy, kConst(opsem.BoolTrue), kConst(opsem.BoolFalse)),
		kApps(kConst("Eq.rec", lOne, lZero), boolTy, kConst(opsem.BoolTrue),
			kLam("x", boolTy, kLam("_", kEq(boolTy, kConst(opsem.BoolTrue), kVar(0)), kernel.App(boolTag, kVar(1)))),
			kConst(opsem.TrueIntro), kConst(opsem.BoolFalse), kVar(0)))

	// 1. CSL.SkipNoStep
	if err := proveAndAdd(env, SkipNoStep, skipNoStepProp(),
		kLam("p", progTy, kLam("tid", natTy, kLam("l", locTy, kLam("g", gTy, kLam("c'", cfgTy,
			kLam("h", kApps(kConst(opsem.Step), kVar(4), kVar(3), runCfg(kConst(opsem.StmtSkip), kVar(2), kVar(1)), kVar(0)),
				kApps(kConst(StepSoundShape), kVar(5), kVar(4), runCfg(kConst(opsem.StmtSkip), kVar(3), kVar(2)), kVar(1), kVar(0))),
		))))),
	); err != nil {
		return err
	}

	// 2. CSL.HoareSkip
	if err := proveAndAdd(env, HoareSkip, hoareSkipProp(),
		kLam("p", progTy, kLam("I", gPredTy, kLam("P", assnTy, kLam("Q", assnTy,
			kLam("tid", natTy, kLam("l", locTy, kLam("g", gTy, kLam("m", maskTy,
				kLam("_hI", kernel.App(kVar(6), kVar(1)),
					kLam("_hP", kApps(kVar(6), kVar(2), kVar(1)),
						kLam("c'", cfgTy,
							kLam("hS", kApps(kConst(opsem.Step), kVar(10), kVar(6), runCfg(kConst(opsem.StmtSkip), kVar(5), kVar(4)), kVar(0)),
								kApps(kConst("False.rec", lZero),
									kLam("_f", kConst(opsem.FalseType), kApps(kConst(CfgStepOK), kVar(11), kVar(9), kVar(2))),
									kApps(kConst(SkipNoStep), kVar(11), kVar(7), kVar(6), kVar(5), kVar(1), kVar(0)))),
						)),
				),
			)))),
		)))),
	); err != nil {
		return err
	}

	// 3. CSL.HoareConseq
	if err := proveAndAdd(env, HoareConseq, hoareConseqProp(),
		kLam("p", progTy, kLam("I", gPredTy, kLam("P", assnTy, kLam("P'", assnTy, kLam("Q", assnTy, kLam("Q'", assnTy, kLam("s", stmtTy,
			kLam("hP", kPi("g", gTy, kPi("m", maskTy, kernel.Arrow(kApps(kVar(5), kVar(1), kVar(0)), kApps(kVar(6), kVar(1), kVar(0))))),
				kLam("hQ", kPi("g", gTy, kPi("m", maskTy, kernel.Arrow(kApps(kVar(5), kVar(1), kVar(0)), kApps(kVar(4), kVar(1), kVar(0))))),
					kLam("hH", kApps(kConst(Hoare), kVar(8), kVar(7), kVar(6), kVar(2), kVar(4)),
						kLam("tid", natTy, kLam("l", locTy, kLam("g", gTy, kLam("m", maskTy,
							kLam("hI", kernel.App(kVar(12), kVar(1)),
								kLam("hPm", kApps(kVar(11), kVar(2), kVar(1)),
									kLam("c'", cfgTy, kLam("hS", kApps(kConst(opsem.Step), kVar(16), kVar(6), runCfg(kVar(10), kVar(5), kVar(4)), kVar(0)),
										// From hH tid l g m hI (hP g m hPm) c' hS : CfgStepOK I Q c' -> lift to CfgStepOK I Q' c'
										kApps(kConst(opsem.ConfigType+".rec", lZero),
											kLam("c", cfgTy, kernel.Arrow(
												kApps(kConst(CfgStepOK), kVar(17), kVar(14), kVar(0)),
												kApps(kConst(CfgStepOK), kVar(17), kVar(13), kVar(0)),
											)),
											// running s' l' g'
											kLam("s'", stmtTy, kLam("_l'", locTy, kLam("g'", gTy,
												kLam("hok", kAnd(kernel.App(kVar(19), kVar(0)),
													kernel.Arrow(kEq(stmtTy, kVar(2), kConst(opsem.StmtSkip)),
														kExists(maskTy, kLam("m'", maskTy, kApps(kVar(17), kVar(1), kVar(0)))))),
													kAndIntro(kernel.App(kVar(20), kVar(1)),
														kernel.Arrow(kEq(stmtTy, kVar(3), kConst(opsem.StmtSkip)),
															kExists(maskTy, kLam("m'", maskTy, kApps(kVar(17), kVar(2), kVar(0))))),
														kAndLeft(kernel.App(kVar(20), kVar(1)),
															kernel.Arrow(kEq(stmtTy, kVar(3), kConst(opsem.StmtSkip)),
																kExists(maskTy, kLam("m'", maskTy, kApps(kVar(18), kVar(2), kVar(0))))),
															kVar(0)),
														kLam("hskip", kEq(stmtTy, kVar(3), kConst(opsem.StmtSkip)),
															kExistsRec(maskTy,
																kLam("m'", maskTy, kApps(kVar(19), kVar(3), kVar(0))),
																kExists(maskTy, kLam("m'", maskTy, kApps(kVar(18), kVar(3), kVar(0)))),
																kLam("m'", maskTy, kLam("hq", kApps(kVar(19), kVar(3), kVar(0)),
																	kExistsIntro(maskTy, kLam("m2", maskTy, kApps(kVar(20), kVar(5), kVar(0))),
																		kVar(1), kApps(kVar(16), kVar(4), kVar(1), kVar(0))))),
																kApps(kAndRight(kernel.App(kVar(21), kVar(2)),
																	kernel.Arrow(kEq(stmtTy, kVar(4), kConst(opsem.StmtSkip)),
																		kExists(maskTy, kLam("m'", maskTy, kApps(kVar(19), kVar(3), kVar(0))))),
																	kVar(1)), kVar(0)),
															)),
													),
												),
											))),
											// ub
											kLam("hf", kConst(opsem.FalseType), kVar(0)),
											// returned rv g'
											kLam("_rv", valTy, kLam("g'", gTy,
												kLam("hok", kAnd(kernel.App(kVar(18), kVar(0)),
													kExists(maskTy, kLam("m'", maskTy, kApps(kVar(16), kVar(1), kVar(0))))),
													kAndIntro(kernel.App(kVar(19), kVar(1)),
														kExists(maskTy, kLam("m'", maskTy, kApps(kVar(16), kVar(2), kVar(0)))),
														kAndLeft(kernel.App(kVar(19), kVar(1)),
															kExists(maskTy, kLam("m'", maskTy, kApps(kVar(17), kVar(2), kVar(0)))),
															kVar(0)),
														kExistsRec(maskTy,
															kLam("m'", maskTy, kApps(kVar(17), kVar(2), kVar(0))),
															kExists(maskTy, kLam("m'", maskTy, kApps(kVar(16), kVar(2), kVar(0)))),
															kLam("m'", maskTy, kLam("hq", kApps(kVar(17), kVar(2), kVar(0)),
																kExistsIntro(maskTy, kLam("m2", maskTy, kApps(kVar(18), kVar(4), kVar(0))),
																	kVar(1), kApps(kVar(14), kVar(3), kVar(1), kVar(0))))),
															kAndRight(kernel.App(kVar(19), kVar(1)),
																kExists(maskTy, kLam("m'", maskTy, kApps(kVar(17), kVar(2), kVar(0)))),
																kVar(0)),
														),
													),
												),
											)),
											// panicked pv g'
											kLam("_pv", valTy, kLam("_g'", gTy, kLam("hf", kConst(opsem.FalseType), kVar(0)))),
											kVar(1),
											kApps(kVar(8), kVar(7), kVar(6), kVar(5), kVar(4), kVar(3), kApps(kVar(10), kVar(5), kVar(4), kVar(2)), kVar(1), kVar(0)),
										),
									)),
								),
							),
						)))),
					),
				),
			),
		))))))),
	); err != nil {
		return err
	}

	// 4. CSL.HoareFrame
	// Given:
	//   Hoare p I P s Q
	//   hFrame : ∀ tid l g mP mF c', I g -> Disjoint mP mF -> P g mP -> F g mF ->
	//            Step p tid (Config.running s l g) c' ->
	//            ∀ s' l' g', (c' = running s' l' g' ∧ s' = skip) ∨ (∃ rv, c' = returned rv g') ->
	//            ∀ mQ, Q g' mQ -> ∃ m', Sep Q F g' m'
	// (Explicit frame-preservation premise ensures soundness for global shared state!)
	sepPairAt := func(P, F, g, m, m1, m2 kernel.Term) kernel.Term {
		eqTy := kPi("a", natTy, kEq(boolTy, kernel.App(kShift(m, 1), kVar(0)), kApps(kConst(Union), kShift(m1, 1), kShift(m2, 1), kVar(0))))
		return kAnd(kApps(kConst(Disjoint), m1, m2), kAnd(eqTy, kAnd(kApps(P, g, m1), kApps(F, g, m2))))
	}
	sepM1At := func(P, F, g, m, m1 kernel.Term) kernel.Term {
		return kExists(maskTy, kLam("m2", maskTy, sepPairAt(kShift(P, 1), kShift(F, 1), kShift(g, 1), kShift(m, 1), kShift(m1, 1), kVar(0))))
	}
	if err := proveAndAdd(env, HoareFrame, hoareFrameProp(),
		kLam("p", progTy, kLam("I", gPredTy, kLam("P", assnTy, kLam("Q", assnTy, kLam("F", assnTy, kLam("s", stmtTy,
			kLam("hH", kApps(kConst(Hoare), kVar(5), kVar(4), kVar(3), kVar(0), kVar(2)),
				kLam("hFr", framePreservePremise(kVar(6), kVar(5), kVar(4), kVar(3), kVar(2), kVar(1)),
					kLam("tid", natTy, kLam("l", locTy, kLam("g", gTy, kLam("m", maskTy,
						kLam("hI", kernel.App(kVar(10), kVar(1)),
							kLam("hSep", kApps(kConst(Sep), kVar(10), kVar(8), kVar(2), kVar(1)),
								kLam("c'", cfgTy, kLam("hS", kApps(kConst(opsem.Step), kVar(14), kVar(6), runCfg(kVar(9), kVar(5), kVar(4)), kVar(0)),
									// 0=hS, 1=c', 2=hSep, 3=hI, 4=m, 5=g, 6=l, 7=tid, 8=hFr, 9=hH, 10=s, 11=F, 12=Q, 13=P, 14=I, 15=p
									kExistsRec(maskTy,
										kLam("m1", maskTy, sepM1At(kVar(14), kVar(12), kVar(6), kVar(5), kVar(0))),
										kApps(kConst(CfgStepOK), kVar(14), kApps(kConst(Sep), kVar(12), kVar(11)), kVar(1)),
										kLam("m1", maskTy, kLam("hm1", sepM1At(kVar(14), kVar(12), kVar(6), kVar(5), kVar(0)),
											// +2: 0=hm1, 1=m1, 2=hS, 3=c', 4=hSep, 5=hI, 6=m, 7=g, 8=l, 9=tid, 10=hFr, 11=hH, 12=s, 13=F, 14=Q, 15=P, 16=I, 17=p
											kExistsRec(maskTy,
												kLam("m2", maskTy, sepPairAt(kVar(16), kVar(14), kVar(8), kVar(7), kVar(2), kVar(0))),
												kApps(kConst(CfgStepOK), kVar(16), kApps(kConst(Sep), kVar(14), kVar(13)), kVar(3)),
												kLam("m2", maskTy, kLam("hPair", sepPairAt(kVar(16), kVar(14), kVar(8), kVar(7), kVar(2), kVar(0)),
													// +4: 0=hPair, 1=m2, 2=hm1, 3=m1, 4=hS, 5=c', 6=hSep, 7=hI, 8=m, 9=g, 10=l, 11=tid, 12=hFr, 13=hH, 14=s, 15=F, 16=Q, 17=P, 18=I, 19=p
													func() kernel.Term {
														eqTy0 := kPi("a", natTy, kEq(boolTy, kernel.App(kVar(9), kVar(0)), kApps(kConst(Union), kVar(4), kVar(2), kVar(0))))
														eqTy1 := kShift(eqTy0, 1)
														eqTy2 := kShift(eqTy0, 2)
														return kernel.Let("hDisj", kApps(kConst(Disjoint), kVar(3), kVar(1)),
															kAndLeft(kApps(kConst(Disjoint), kVar(3), kVar(1)),
																kAnd(eqTy0, kAnd(kApps(kVar(17), kVar(9), kVar(3)), kApps(kVar(15), kVar(9), kVar(1)))), kVar(0)),
															kernel.Let("hPF", kAnd(kApps(kVar(18), kVar(10), kVar(4)), kApps(kVar(16), kVar(10), kVar(2))),
																kAndRight(eqTy1, kAnd(kApps(kVar(18), kVar(10), kVar(4)), kApps(kVar(16), kVar(10), kVar(2))),
																	kAndRight(kApps(kConst(Disjoint), kVar(4), kVar(2)),
																		kAnd(eqTy1, kAnd(kApps(kVar(18), kVar(10), kVar(4)), kApps(kVar(16), kVar(10), kVar(2)))), kVar(1))),
																kernel.Let("hP1", kApps(kVar(19), kVar(11), kVar(5)),
																	kAndLeft(kApps(kVar(19), kVar(11), kVar(5)), kApps(kVar(17), kVar(11), kVar(3)), kVar(0)),
																	kernel.Let("hF2", kApps(kVar(18), kVar(12), kVar(4)),
																		kAndRight(kApps(kVar(20), kVar(12), kVar(6)), kApps(kVar(18), kVar(12), kVar(4)), kVar(1)),
																		// +8: 0=hF2, 1=hP1, 2=hPF, 3=hDisj, 4=hPair, 5=m2, 6=hm1, 7=m1, 8=hS, 9=c', 10=hSep, 11=hI, 12=m, 13=g, 14=l, 15=tid, 16=hFr, 17=hH, 18=s, 19=F, 20=Q, 21=P, 22=I, 23=p
																		func() kernel.Term {
																			_ = eqTy2
																			matchAt := func(c, gTgt kernel.Term) kernel.Term {
																				return kApps(kConst(opsem.ConfigType+".rec", lOne),
																					kLam("_", cfgTy, tProp),
																					kLam("_", stmtTy, kLam("_", locTy, kLam("g''", gTy, kEq(gTy, kVar(0), kShift(gTgt, 3))))),
																					kConst(opsem.FalseType),
																					kLam("_", valTy, kLam("g''", gTy, kEq(gTy, kVar(0), kShift(gTgt, 2)))),
																					kLam("_", valTy, kLam("_", gTy, kConst(opsem.FalseType))),
																					c)
																			}
																			return kApps(kConst(opsem.ConfigType+".rec", lZero),
																				kLam("c", cfgTy, kArrows(
																					kEq(cfgTy, kVar(10), kVar(0)),
																					kApps(kConst(CfgStepOK), kVar(23), kVar(21), kVar(0)),
																					kApps(kConst(CfgStepOK), kVar(23), kApps(kConst(Sep), kVar(21), kVar(20)), kVar(0)),
																				)),
																				// running s' l' g': +3 (g'=0, l'=1, s'=2)
																				kLam("s'", stmtTy, kLam("l'", locTy, kLam("g'", gTy,
																					// heq: +4 (heq=0, g'=1, l'=2, s'=3)
																					kLam("heq", kEq(cfgTy, kVar(12), runCfg(kVar(2), kVar(1), kVar(0))),
																						// hok: +5 (hok=0, heq=1, g'=2, l'=3, s'=4)
																						kLam("hok", kAnd(kernel.App(kVar(26), kVar(1)),
																							kernel.Arrow(kEq(stmtTy, kVar(3), kConst(opsem.StmtSkip)),
																								kExists(maskTy, kLam("m'", maskTy, kApps(kVar(25), kVar(2), kVar(0)))))),
																							// Base at hok=0: hF2=5, hP1=6, hDisj=8, m2=10, m1=12, hS=13, c'=14, hI=16, g=18, l=19, tid=20, hFr=21, F=24, Q=25, I=27
																							kAndIntro(kernel.App(kVar(27), kVar(2)),
																								kernel.Arrow(kEq(stmtTy, kVar(4), kConst(opsem.StmtSkip)),
																									kExists(maskTy, kLam("m'", maskTy, kApps(kConst(Sep), kVar(26), kVar(25), kVar(3), kVar(0))))),
																								kAndLeft(kernel.App(kVar(27), kVar(2)),
																									kernel.Arrow(kEq(stmtTy, kVar(4), kConst(opsem.StmtSkip)),
																										kExists(maskTy, kLam("m'", maskTy, kApps(kVar(26), kVar(3), kVar(0))))),
																									kVar(0)),
																								// hskip: +6 (hskip=0, hok=1, heq=2, g'=3, l'=4, s'=5)
																								kLam("hskip", kEq(stmtTy, kVar(4), kConst(opsem.StmtSkip)),
																									kExistsRec(maskTy,
																										kLam("mQ", maskTy, kApps(kVar(27), kVar(4), kVar(0))),
																										kExists(maskTy, kLam("m'", maskTy, kApps(kConst(Sep), kVar(27), kVar(26), kVar(4), kVar(0)))),
																										// mQ=1, hQ=0: +8
																										// hF2=8, hP1=9, hDisj=11, m2=13, m1=15, hS=16, c'=17, hI=19, g=21, l=22, tid=23, hFr=24, F=27, Q=28, I=30
																										kLam("mQ", maskTy, kLam("hQ", kApps(kVar(27), kVar(4), kVar(0)),
																											kApps(kVar(24), kVar(23), kVar(22), kVar(21), kVar(15), kVar(13), kVar(17),
																												kVar(19), kVar(11), kVar(9), kVar(8), kVar(16),
																												kVar(5), kVar(1),
																												kApps(kConst("Eq.rec", lOne, lZero), cfgTy, runCfg(kVar(7), kVar(6), kVar(5)),
																													kLam("x", cfgTy, kLam("_", kEq(cfgTy, runCfg(kVar(8), kVar(7), kVar(6)), kVar(0)), matchAt(kVar(1), kVar(7)))),
																													kEqRefl(gTy, kVar(5)),
																													kVar(17),
																													kEqSymm(cfgTy, kVar(17), runCfg(kVar(7), kVar(6), kVar(5)), kVar(4))),
																												kVar(0)))),
																										kApps(kAndRight(kernel.App(kVar(28), kVar(3)),
																											kernel.Arrow(kEq(stmtTy, kVar(5), kConst(opsem.StmtSkip)),
																												kExists(maskTy, kLam("m'", maskTy, kApps(kVar(27), kVar(4), kVar(0))))),
																											kVar(1)), kVar(0)),
																									)),
																							),
																						),
																					),
																				))),
																				// ub
																				kLam("_", kEq(cfgTy, kVar(9), kConst(opsem.ConfigUB)), kLam("hf", kConst(opsem.FalseType), kVar(0))),
																				// returned rv g': +2 (g'=0, rv=1)
																				kLam("rv", valTy, kLam("g'", gTy,
																					// heq: +3 (heq=0, g'=1, rv=2)
																					kLam("heq", kEq(cfgTy, kVar(11), kApps(kConst(opsem.ConfigReturned), kVar(1), kVar(0))),
																						// hok: +4 (hok=0, heq=1, g'=2, rv=3)
																						kLam("hok", kAnd(kernel.App(kVar(25), kVar(1)),
																							kExists(maskTy, kLam("m'", maskTy, kApps(kVar(24), kVar(2), kVar(0))))),
																							// Base at hok=0: hF2=4, hP1=5, hDisj=7, m2=9, m1=11, hS=12, c'=13, hI=15, g=17, l=18, tid=19, hFr=20, F=23, Q=24, I=26
																							kAndIntro(kernel.App(kVar(26), kVar(2)),
																								kExists(maskTy, kLam("m'", maskTy, kApps(kConst(Sep), kVar(25), kVar(24), kVar(3), kVar(0)))),
																								kAndLeft(kernel.App(kVar(26), kVar(2)),
																									kExists(maskTy, kLam("m'", maskTy, kApps(kVar(25), kVar(3), kVar(0)))),
																									kVar(0)),
																								kExistsRec(maskTy,
																									kLam("mQ", maskTy, kApps(kVar(25), kVar(3), kVar(0))),
																									kExists(maskTy, kLam("m'", maskTy, kApps(kConst(Sep), kVar(25), kVar(24), kVar(3), kVar(0)))),
																									// mQ=1, hQ=0: +6
																									// hF2=6, hP1=7, hDisj=9, m2=11, m1=13, hS=14, c'=15, hI=17, g=19, l=20, tid=21, hFr=22, F=25, Q=26, I=28
																									kLam("mQ", maskTy, kLam("hQ", kApps(kVar(25), kVar(3), kVar(0)),
																										kApps(kVar(22), kVar(21), kVar(20), kVar(19), kVar(13), kVar(11), kVar(15),
																											kVar(17), kVar(9), kVar(7), kVar(6), kVar(14),
																											kVar(4), kVar(1),
																											kApps(kConst("Eq.rec", lOne, lZero), cfgTy, kApps(kConst(opsem.ConfigReturned), kVar(5), kVar(4)),
																												kLam("x", cfgTy, kLam("_", kEq(cfgTy, kApps(kConst(opsem.ConfigReturned), kVar(6), kVar(5)), kVar(0)), matchAt(kVar(1), kVar(6)))),
																												kEqRefl(gTy, kVar(4)),
																												kVar(15),
																												kEqSymm(cfgTy, kVar(15), kApps(kConst(opsem.ConfigReturned), kVar(5), kVar(4)), kVar(3))),
																											kVar(0)))),
																									kAndRight(kernel.App(kVar(26), kVar(2)),
																										kExists(maskTy, kLam("m'", maskTy, kApps(kVar(25), kVar(3), kVar(0)))),
																										kVar(0)),
																								),
																							),
																						),
																					),
																				)),
																				// panicked
																				kLam("_pv", valTy, kLam("_g'", gTy, kLam("_", kEq(cfgTy, kVar(11), kApps(kConst(opsem.ConfigPanicked), kVar(1), kVar(0))), kLam("hf", kConst(opsem.FalseType), kVar(0))))),
																				kVar(9),
																				kEqRefl(cfgTy, kVar(9)),
																				kApps(kVar(17), kVar(15), kVar(14), kVar(13), kVar(7), kVar(11), kVar(1), kVar(9), kVar(8)),
																			)
																		}(),
																	),
																),
															),
														)
													}(),
												)),
												kVar(0),
											),
										)),
										kVar(2),
									),
								)),
							),
						),
					)))),
				),
			),
		)))))),
	); err != nil {
		return err
	}

	// 5. CSL.HoareLock (via StepSoundShape -> LockStepView.rec)
	if err := proveHoareLock(env, natTy, exprTy, stmtTy, valTy, gTy, locTy, cfgTy, progTy, gPredTy, maskTy, assnTy, vcTy, muTy, heapTy, muMapTy, chMapTy, vcMapTy, accListTy, deferListTy, panicTy, mkLoc, mkG, evalW); err != nil {
		return err
	}

	// 6. CSL.HoareUnlock (via StepSoundShape -> UnlockStepView.rec; UB ctors eliminated!)
	if err := proveHoareUnlock(env, natTy, exprTy, stmtTy, valTy, gTy, locTy, cfgTy, progTy, gPredTy, maskTy, assnTy, vcTy, muTy, heapTy, muMapTy, chMapTy, vcMapTy, accListTy, deferListTy, panicTy, mkLoc, mkG, evalW); err != nil {
		return err
	}

	// 7. CSL.HoareAtomicLoad (via StepSoundShape -> AtomicLoadStepView.rec; race eliminated!)
	if err := proveHoareAtomicLoad(env, natTy, boolTy, stmtTy, valTy, gTy, locTy, cfgTy, progTy, gPredTy, maskTy, assnTy, vcTy, heapTy, muMapTy, chMapTy, vcMapTy, accTy, accListTy, deferListTy, panicTy, mkLoc, mkG, mkAcc, raceW, trueNeFalse); err != nil {
		return err
	}

	// 8. CSL.HoareAtomicStore (via StepSoundShape -> AtomicStoreStepView.rec; race eliminated!)
	if err := proveHoareAtomicStore(env, natTy, boolTy, exprTy, stmtTy, valTy, gTy, locTy, cfgTy, progTy, gPredTy, maskTy, assnTy, vcTy, heapTy, muMapTy, chMapTy, vcMapTy, accTy, accListTy, deferListTy, panicTy, mkLoc, mkG, mkAcc, evalW, raceW, trueNeFalse); err != nil {
		return err
	}

	// 9. CSL.HoareChanSend (via StepSoundShape -> ChanSendStepView.rec; closedUB eliminated!)
	if err := proveHoareChanSend(env, natTy, boolTy, exprTy, stmtTy, valTy, gTy, locTy, cfgTy, progTy, gPredTy, maskTy, assnTy, vcTy, chTy, heapTy, muMapTy, chMapTy, vcMapTy, accListTy, chEntryTy, deferListTy, panicTy, valPredTy, mkLoc, mkG, evalW, trueNeFalse); err != nil {
		return err
	}

	// 10. CSL.HoareChanRecv (via StepSoundShape -> ChanRecvStepView.rec; race eliminated!)
	if err := proveHoareChanRecv(env, natTy, tyTy, exprTy, stmtTy, valTy, gTy, locTy, cfgTy, progTy, gPredTy, maskTy, assnTy, vcTy, chTy, heapTy, muMapTy, chMapTy, vcMapTy, accListTy, chEntryTy, deferListTy, panicTy, mkLoc, mkG, evalW); err != nil {
		return err
	}

	return nil
}

func framePreservePremise(p, I, P, Q, F, s kernel.Term) kernel.Term {
	natTy := kConst(opsem.NatType)
	locTy := kConst(opsem.LocalStateType)
	gTy := kConst(opsem.GlobalStateType)
	maskTy := kConst(MaskType)
	cfgTy := kConst(opsem.ConfigType)
	stmtTy := kConst(opsem.StmtType)
	valTy := kConst(opsem.ValType)
	// ∀ tid l g mP mF c', I g -> Disjoint mP mF -> P g mP -> F g mF ->
	//   Step p tid (Config.running s l g) c' ->
	//   ∀ g' mQ, (match c' with running _ _ g'' => g'' = g' | returned _ g'' => g'' = g' | _ => False) ->
	//     Q g' mQ -> ∃ m', Sep Q F g' m'
	return kPi("tid", natTy, kPi("l", locTy, kPi("g", gTy, kPi("mP", maskTy, kPi("mF", maskTy, kPi("c'", cfgTy,
		kArrows(
			kernel.App(kShift(I, 6), kVar(3)),
			kApps(kConst(Disjoint), kVar(2), kVar(1)),
			kApps(kShift(P, 6), kVar(3), kVar(2)),
			kApps(kShift(F, 6), kVar(3), kVar(1)),
			kApps(kConst(opsem.Step), kShift(p, 6), kVar(5), kApps(kConst(opsem.ConfigRunning), kShift(s, 6), kVar(4), kVar(3)), kVar(0)),
			kPi("g'", gTy, kPi("mQ", maskTy, kArrows(
				kApps(kConst(opsem.ConfigType+".rec", lOne),
					kLam("_", cfgTy, tProp),
					kLam("_", stmtTy, kLam("_", locTy, kLam("g''", gTy, kEq(gTy, kVar(0), kVar(4))))),
					kConst(opsem.FalseType),
					kLam("_", valTy, kLam("g''", gTy, kEq(gTy, kVar(0), kVar(3)))),
					kLam("_", valTy, kLam("_", gTy, kConst(opsem.FalseType))),
					kVar(2)),
				kApps(kShift(Q, 8), kVar(1), kVar(0)),
				kExists(maskTy, kLam("m'", maskTy, kApps(kConst(Sep), kShift(Q, 9), kShift(F, 9), kVar(2), kVar(0)))),
			))),
		),
	))))))
}

func cfgOKSkip(I, Q, gNext, hPair kernel.Term) kernel.Term {
	stmtTy := kConst(opsem.StmtType)
	maskTy := kConst(MaskType)
	exQ := kExists(maskTy, kLam("m'", maskTy, kApps(kShift(Q, 1), kShift(gNext, 1), kVar(0))))
	return kAndIntro(
		kernel.App(I, gNext),
		kernel.Arrow(kEq(stmtTy, kConst(opsem.StmtSkip), kConst(opsem.StmtSkip)), exQ),
		kAndLeft(kernel.App(I, gNext), exQ, hPair),
		kLam("_hs", kEq(stmtTy, kConst(opsem.StmtSkip), kConst(opsem.StmtSkip)),
			kAndRight(kernel.App(kShift(I, 1), kShift(gNext, 1)), kShift(exQ, 1), kShift(hPair, 1))),
	)
}

func proveHoareLock(env *kernel.Env, natTy, exprTy, stmtTy, valTy, gTy, locTy, cfgTy, progTy, gPredTy, maskTy, assnTy, vcTy, muTy, heapTy, muMapTy, chMapTy, vcMapTy, accListTy, deferListTy, panicTy kernel.Term,
	mkLoc func(h, ds, p, vc, fs kernel.Term) kernel.Term,
	mkG func(h, ms, cs, av, ps, na, obs kernel.Term) kernel.Term,
	evalW func(h, gh, e, res kernel.Term) kernel.Term,
) error {
	valListTy := kList(kConst(opsem.ValType))
	frameTy := kConst(opsem.CallFrameType)
	frameListTy := kList(frameTy)
	_, _, _ = valListTy, frameTy, frameListTy
	_ = stmtTy
	// Outer: 0=hS, 1=c', 2=hP, 3=hI, 4=m, 5=g, 6=l, 7=tid, 8=hOk, 9=muE, 10=Q, 11=P, 12=I, 13=p
	// Inside LockStepView.rec motive:
	//   0=_hv, 1=cc, 2=gg, 3=ll, 4=me, 5=t, then +6 relative to outer
	//   hOk(14), muE(15), Q(16), P(17), I(18), p(19)
	motive := kLam("t", natTy, kLam("me", exprTy, kLam("ll", locTy, kLam("gg", gTy, kLam("cc", cfgTy,
		kLam("_hv", kApps(kConst(LockStepView), kVar(4), kVar(3), kVar(2), kVar(1), kVar(0)),
			kArrows(
				kEq(exprTy, kVar(4), kVar(15)),
				kernel.App(kVar(18), kVar(2)),
				kPi("mm", maskTy, kernel.Arrow(kApps(kVar(18), kVar(3), kVar(0)),
					kApps(kConst(CfgStepOK), kVar(19), kVar(17), kVar(2)))),
			)),
	)))))
	minor := lamForall([]bnd{
		{"t", natTy}, {"me", exprTy}, {"addr", natTy}, {"relVC", vcTy},
		{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
		{"gh", heapTy}, {"ms", muMapTy}, {"ms'", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
	}, func(v func(string) kernel.Term) []kernel.Term {
		return []kernel.Term{
			evalW(v("lh"), v("gh"), v("me"), kSome(valTy, kernel.App(kConst(opsem.ValMutex), v("addr")))),
			kApps(kConst(opsem.MutexLookupEq), v("ms"), v("addr"), kSome(muTy, kernel.App(kConst(opsem.MutexUnlocked), v("relVC")))),
			kApps(kConst(opsem.VCJoinEq), v("vc"), v("relVC"), v("vcJ")),
			kApps(kConst(opsem.VCTickEq), v("vcJ"), v("t"), v("vc'")),
			kApps(kConst(opsem.MutexWriteEq), v("ms"), v("addr"), kernel.App(kConst(opsem.MutexLocked), v("t")), v("ms'")),
		}
	}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
		// 22 binders inside minor relative to outer (hOk=30, muE=31, Q=32, P=33, I=34)
		sh := 24
		g0 := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
		g1 := mkG(v("gh"), v("ms'"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
		return kLam("hme", kEq(exprTy, v("me"), kVar(9+sh)),
			kLam("hIg", kernel.App(kVar(12+sh+1), kShift(g0, 1)),
				kLam("mm", maskTy, kLam("hPm", kApps(kVar(11+sh+3), kShift(g0, 3), kVar(0)),
					// +4: 0=hPm, 1=mm, 2=hIg, 3=hme
					func() kernel.Term {
						e := 4
						hEvMu := kApps(kConst("Eq.rec", lOne, lZero),
							exprTy, kShift(v("me"), e),
							kLam("x", exprTy, kLam("_", kEq(exprTy, kShift(v("me"), e+1), kVar(0)),
								evalW(kShift(v("lh"), e+2), kShift(v("gh"), e+2), kVar(1), kSome(valTy, kernel.App(kConst(opsem.ValMutex), kShift(v("addr"), e+2)))))),
							kShift(p(0), e), kVar(9+sh+e), kVar(3))
						hPair := kApps(kVar(8+sh+e),
							kShift(v("t"), e), kShift(v("addr"), e), kShift(v("relVC"), e),
							kShift(v("lh"), e), kShift(v("ds"), e), kShift(v("pan"), e), kShift(v("vc"), e), kShift(v("vcJ"), e), kShift(v("vc'"), e), kShift(v("fs"), e),
							kShift(v("gh"), e), kShift(v("ms"), e), kShift(v("ms'"), e), kShift(v("cs"), e), kShift(v("av"), e), kShift(v("ps"), e), kShift(v("na"), e), kShift(v("obs"), e),
							kVar(1), kVar(2), kVar(0), hEvMu, kShift(p(1), e), kShift(p(2), e), kShift(p(3), e), kShift(p(4), e))
						return cfgOKSkip(kVar(12+sh+e), kVar(10+sh+e), kShift(g1, e), hPair)
					}(),
				)),
			),
		)
	})
	proof := kLam("p", progTy, kLam("I", gPredTy, kLam("P", assnTy, kLam("Q", assnTy, kLam("muE", exprTy,
		kLam("hOk", lockOkPremise(kVar(3), kVar(2), kVar(1), kVar(0)),
			kLam("tid", natTy, kLam("l", locTy, kLam("g", gTy, kLam("m", maskTy,
				kLam("hI", kernel.App(kVar(8), kVar(1)),
					kLam("hP", kApps(kVar(8), kVar(2), kVar(1)),
						kLam("c'", cfgTy, kLam("hS", kApps(kConst(opsem.Step), kVar(12), kVar(6), kApps(kConst(opsem.ConfigRunning), kernel.App(kConst(opsem.StmtLock), kVar(8)), kVar(5), kVar(4)), kVar(0)),
							kApps(kConst(LockStepViewRec), motive, minor,
								kVar(7), kVar(9), kVar(6), kVar(5), kVar(1),
								kApps(kConst(StepSoundShape), kVar(13), kVar(7), kApps(kConst(opsem.ConfigRunning), kernel.App(kConst(opsem.StmtLock), kVar(9)), kVar(6), kVar(5)), kVar(1), kVar(0)),
								kEqRefl(exprTy, kVar(9)), kVar(3), kVar(4), kVar(2)),
						)),
					),
				),
			)))),
		),
	)))))
	return proveAndAdd(env, HoareLock, hoareLockProp(), proof)
}

func proveHoareUnlock(env *kernel.Env, natTy, exprTy, stmtTy, valTy, gTy, locTy, cfgTy, progTy, gPredTy, maskTy, assnTy, vcTy, muTy, heapTy, muMapTy, chMapTy, vcMapTy, accListTy, deferListTy, panicTy kernel.Term,
	mkLoc func(h, ds, p, vc, fs kernel.Term) kernel.Term,
	mkG func(h, ms, cs, av, ps, na, obs kernel.Term) kernel.Term,
	evalW func(h, gh, e, res kernel.Term) kernel.Term,
) error {
	valListTy := kList(kConst(opsem.ValType))
	frameTy := kConst(opsem.CallFrameType)
	frameListTy := kList(frameTy)
	_, _, _ = valListTy, frameTy, frameListTy
	_ = stmtTy
	_ = mkLoc
	// Outer: 0=hS, 1=c', 2=hP, 3=hI, 4=m, 5=g, 6=l, 7=tid, 8=hOk, 9=hOwn, 10=muE, 11=Q, 12=P, 13=I, 14=p
	motive := kLam("t", natTy, kLam("me", exprTy, kLam("ll", locTy, kLam("gg", gTy, kLam("cc", cfgTy,
		kLam("_hv", kApps(kConst(UnlockStepView), kVar(4), kVar(3), kVar(2), kVar(1), kVar(0)),
			kArrows(
				kEq(exprTy, kVar(4), kVar(16)),
				kernel.App(kVar(19), kVar(2)),
				kPi("mm", maskTy, kernel.Arrow(kApps(kVar(19), kVar(3), kVar(0)),
					kApps(kConst(CfgStepOK), kVar(20), kVar(18), kVar(2)))),
			)),
	)))))
	minorOk := lamForall([]bnd{
		{"t", natTy}, {"me", exprTy}, {"addr", natTy},
		{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
		{"gh", heapTy}, {"ms", muMapTy}, {"ms'", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
	}, func(v func(string) kernel.Term) []kernel.Term {
		return []kernel.Term{
			evalW(v("lh"), v("gh"), v("me"), kSome(valTy, kernel.App(kConst(opsem.ValMutex), v("addr")))),
			kApps(kConst(opsem.MutexLookupEq), v("ms"), v("addr"), kSome(muTy, kernel.App(kConst(opsem.MutexLocked), v("t")))),
			kApps(kConst(opsem.VCTickEq), v("vc"), v("t"), v("vc'")),
			kApps(kConst(opsem.MutexWriteEq), v("ms"), v("addr"), kernel.App(kConst(opsem.MutexUnlocked), v("vc'")), v("ms'")),
		}
	}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
		sh := 21
		g0 := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
		g1 := mkG(v("gh"), v("ms'"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
		return kLam("hme", kEq(exprTy, v("me"), kVar(10+sh)),
			kLam("hIg", kernel.App(kVar(13+sh+1), kShift(g0, 1)),
				kLam("mm", maskTy, kLam("hPm", kApps(kVar(12+sh+3), kShift(g0, 3), kVar(0)),
					func() kernel.Term {
						e := 4
						hEvMu := kApps(kConst("Eq.rec", lOne, lZero),
							exprTy, kShift(v("me"), e),
							kLam("x", exprTy, kLam("_", kEq(exprTy, kShift(v("me"), e+1), kVar(0)),
								evalW(kShift(v("lh"), e+2), kShift(v("gh"), e+2), kVar(1), kSome(valTy, kernel.App(kConst(opsem.ValMutex), kShift(v("addr"), e+2)))))),
							kShift(p(0), e), kVar(10+sh+e), kVar(3))
						hPair := kApps(kVar(8+sh+e),
							kShift(v("t"), e), kShift(v("addr"), e),
							kShift(v("lh"), e), kShift(v("ds"), e), kShift(v("pan"), e), kShift(v("vc"), e), kShift(v("vc'"), e), kShift(v("fs"), e),
							kShift(v("gh"), e), kShift(v("ms"), e), kShift(v("ms'"), e), kShift(v("cs"), e), kShift(v("av"), e), kShift(v("ps"), e), kShift(v("na"), e), kShift(v("obs"), e),
							kVar(1), kVar(2), kVar(0), hEvMu, kShift(p(1), e), kShift(p(2), e), kShift(p(3), e))
						return cfgOKSkip(kVar(13+sh+e), kVar(11+sh+e), kShift(g1, e), hPair)
					}(),
				)),
			),
		)
	})
	minorUB := lamForall([]bnd{
		{"t", natTy}, {"me", exprTy}, {"addr", natTy}, {"relVC", vcTy}, {"ll", locTy}, {"gg", gTy},
	}, func(v func(string) kernel.Term) []kernel.Term {
		return []kernel.Term{
			evalW(kernel.App(kConst(opsem.LocalLocals), v("ll")), kernel.App(kConst(opsem.GlobalHeap), v("gg")), v("me"), kSome(valTy, kernel.App(kConst(opsem.ValMutex), v("addr")))),
			kApps(kConst(opsem.MutexLookupEq), kernel.App(kConst(opsem.GlobalMutexes), v("gg")), v("addr"), kSome(muTy, kernel.App(kConst(opsem.MutexUnlocked), v("relVC")))),
		}
	}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
		sh := 8
		return kLam("hme", kEq(exprTy, v("me"), kVar(10+sh)),
			kLam("_hIg", kernel.App(kVar(13+sh+1), kShift(v("gg"), 1)),
				kLam("mm", maskTy, kLam("hPm", kApps(kVar(12+sh+3), kShift(v("gg"), 3), kVar(0)),
					func() kernel.Term {
						e := 4
						hEvMu := kApps(kConst("Eq.rec", lOne, lZero),
							exprTy, kShift(v("me"), e),
							kLam("x", exprTy, kLam("_", kEq(exprTy, kShift(v("me"), e+1), kVar(0)),
								evalW(kernel.App(kConst(opsem.LocalLocals), kShift(v("ll"), e+2)), kernel.App(kConst(opsem.GlobalHeap), kShift(v("gg"), e+2)), kVar(1), kSome(valTy, kernel.App(kConst(opsem.ValMutex), kShift(v("addr"), e+2)))))),
							kShift(p(0), e), kVar(10+sh+e), kVar(3))
						// hOwn gives MutexLookupEq (locked t), p(1) gives MutexLookupEq (unlocked relVC) -> Eq (locked t) (unlocked relVC) -> False!
						hLock := kApps(kVar(9+sh+e), kShift(v("t"), e), kShift(v("addr"), e), kShift(v("ll"), e), kShift(v("gg"), e), kVar(1), kVar(0), hEvMu)
						eqLock := kApps(kConst(opsem.MutexLookupEq+".rec", lZero),
							kLam("ms", muMapTy, kLam("a", natTy, kLam("res", kOpt(muTy),
								kLam("_", kApps(kConst(opsem.MutexLookupEq), kVar(2), kVar(1), kVar(0)),
									kEq(kOpt(muTy), kApps(kConst(opsem.MutexLookup), kVar(3), kVar(2)), kVar(1)))))),
							kLam("ms", muMapTy, kLam("a", natTy, kEqRefl(kOpt(muTy), kApps(kConst(opsem.MutexLookup), kVar(1), kVar(0))))),
							kernel.App(kConst(opsem.GlobalMutexes), kShift(v("gg"), e)), kShift(v("addr"), e), kSome(muTy, kernel.App(kConst(opsem.MutexLocked), kShift(v("t"), e))), hLock)
						eqUnl := kApps(kConst(opsem.MutexLookupEq+".rec", lZero),
							kLam("ms", muMapTy, kLam("a", natTy, kLam("res", kOpt(muTy),
								kLam("_", kApps(kConst(opsem.MutexLookupEq), kVar(2), kVar(1), kVar(0)),
									kEq(kOpt(muTy), kApps(kConst(opsem.MutexLookup), kVar(3), kVar(2)), kVar(1)))))),
							kLam("ms", muMapTy, kLam("a", natTy, kEqRefl(kOpt(muTy), kApps(kConst(opsem.MutexLookup), kVar(1), kVar(0))))),
							kernel.App(kConst(opsem.GlobalMutexes), kShift(v("gg"), e)), kShift(v("addr"), e), kSome(muTy, kernel.App(kConst(opsem.MutexUnlocked), kShift(v("relVC"), e))), kShift(p(1), e))
						// Combine to Eq (Some (locked t)) (Some (unlocked relVC))
						eqSome := kApps(kConst("Eq.rec", lOne, lZero), kOpt(muTy),
							kApps(kConst(opsem.MutexLookup), kernel.App(kConst(opsem.GlobalMutexes), kShift(v("gg"), e)), kShift(v("addr"), e)),
							kLam("x", kOpt(muTy), kLam("_", kEq(kOpt(muTy), kApps(kConst(opsem.MutexLookup), kernel.App(kConst(opsem.GlobalMutexes), kShift(v("gg"), e+1)), kShift(v("addr"), e+1)), kVar(0)),
								kEq(kOpt(muTy), kVar(1), kSome(muTy, kernel.App(kConst(opsem.MutexUnlocked), kShift(v("relVC"), e+2)))))),
							eqUnl, kSome(muTy, kernel.App(kConst(opsem.MutexLocked), kShift(v("t"), e))), eqLock)
						tag := kLam("opt", kOpt(muTy),
							kApps(kConst(opsem.OptionRec, lOne), muTy, kLam("_", kOpt(muTy), tProp),
								kConst(opsem.FalseType),
								kLam("ms", muTy, kApps(kConst(opsem.MutexStateType+".rec", lOne), kLam("_", muTy, tProp),
									kLam("_vc", vcTy, kConst(opsem.FalseType)),
									kLam("_o", natTy, kConst(opsem.TrueType)),
									kVar(0))),
								kVar(0)))
						return kApps(kConst("False.rec", lZero), kLam("_f", kConst(opsem.FalseType), kConst(opsem.FalseType)),
							kApps(kConst("Eq.rec", lOne, lZero), kOpt(muTy),
								kSome(muTy, kernel.App(kConst(opsem.MutexLocked), kShift(v("t"), e))),
								kLam("x", kOpt(muTy), kLam("_", kEq(kOpt(muTy), kSome(muTy, kernel.App(kConst(opsem.MutexLocked), kShift(v("t"), e+1))), kVar(0)), kernel.App(tag, kVar(1)))),
								kConst(opsem.TrueIntro), kSome(muTy, kernel.App(kConst(opsem.MutexUnlocked), kShift(v("relVC"), e))), eqSome))
					}(),
				)),
			),
		)
	})
	minorOther := lamForall([]bnd{
		{"t", natTy}, {"other", natTy}, {"me", exprTy}, {"addr", natTy}, {"ll", locTy}, {"gg", gTy},
	}, func(v func(string) kernel.Term) []kernel.Term {
		return []kernel.Term{
			evalW(kernel.App(kConst(opsem.LocalLocals), v("ll")), kernel.App(kConst(opsem.GlobalHeap), v("gg")), v("me"), kSome(valTy, kernel.App(kConst(opsem.ValMutex), v("addr")))),
			kApps(kConst(opsem.MutexLookupEq), kernel.App(kConst(opsem.GlobalMutexes), v("gg")), v("addr"), kSome(muTy, kernel.App(kConst(opsem.MutexLocked), v("other")))),
			kApps(kConst(opsem.NotTidEq), v("t"), v("other"), kConst(opsem.BoolTrue)),
		}
	}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
		sh := 9
		return kLam("hme", kEq(exprTy, v("me"), kVar(10+sh)),
			kLam("_hIg", kernel.App(kVar(13+sh+1), kShift(v("gg"), 1)),
				kLam("mm", maskTy, kLam("hPm", kApps(kVar(12+sh+3), kShift(v("gg"), 3), kVar(0)),
					func() kernel.Term {
						e := 4
						hEvMu := kApps(kConst("Eq.rec", lOne, lZero),
							exprTy, kShift(v("me"), e),
							kLam("x", exprTy, kLam("_", kEq(exprTy, kShift(v("me"), e+1), kVar(0)),
								evalW(kernel.App(kConst(opsem.LocalLocals), kShift(v("ll"), e+2)), kernel.App(kConst(opsem.GlobalHeap), kShift(v("gg"), e+2)), kVar(1), kSome(valTy, kernel.App(kConst(opsem.ValMutex), kShift(v("addr"), e+2)))))),
							kShift(p(0), e), kVar(10+sh+e), kVar(3))
						hLock := kApps(kVar(9+sh+e), kShift(v("t"), e), kShift(v("addr"), e), kShift(v("ll"), e), kShift(v("gg"), e), kVar(1), kVar(0), hEvMu)
						eqLock := kApps(kConst(opsem.MutexLookupEq+".rec", lZero),
							kLam("ms", muMapTy, kLam("a", natTy, kLam("res", kOpt(muTy),
								kLam("_", kApps(kConst(opsem.MutexLookupEq), kVar(2), kVar(1), kVar(0)),
									kEq(kOpt(muTy), kApps(kConst(opsem.MutexLookup), kVar(3), kVar(2)), kVar(1)))))),
							kLam("ms", muMapTy, kLam("a", natTy, kEqRefl(kOpt(muTy), kApps(kConst(opsem.MutexLookup), kVar(1), kVar(0))))),
							kernel.App(kConst(opsem.GlobalMutexes), kShift(v("gg"), e)), kShift(v("addr"), e), kSome(muTy, kernel.App(kConst(opsem.MutexLocked), kShift(v("t"), e))), hLock)
						eqOth := kApps(kConst(opsem.MutexLookupEq+".rec", lZero),
							kLam("ms", muMapTy, kLam("a", natTy, kLam("res", kOpt(muTy),
								kLam("_", kApps(kConst(opsem.MutexLookupEq), kVar(2), kVar(1), kVar(0)),
									kEq(kOpt(muTy), kApps(kConst(opsem.MutexLookup), kVar(3), kVar(2)), kVar(1)))))),
							kLam("ms", muMapTy, kLam("a", natTy, kEqRefl(kOpt(muTy), kApps(kConst(opsem.MutexLookup), kVar(1), kVar(0))))),
							kernel.App(kConst(opsem.GlobalMutexes), kShift(v("gg"), e)), kShift(v("addr"), e), kSome(muTy, kernel.App(kConst(opsem.MutexLocked), kShift(v("other"), e))), kShift(p(1), e))
						eqSome := kApps(kConst("Eq.rec", lOne, lZero), kOpt(muTy),
							kApps(kConst(opsem.MutexLookup), kernel.App(kConst(opsem.GlobalMutexes), kShift(v("gg"), e)), kShift(v("addr"), e)),
							kLam("x", kOpt(muTy), kLam("_", kEq(kOpt(muTy), kApps(kConst(opsem.MutexLookup), kernel.App(kConst(opsem.GlobalMutexes), kShift(v("gg"), e+1)), kShift(v("addr"), e+1)), kVar(0)),
								kEq(kOpt(muTy), kVar(1), kSome(muTy, kernel.App(kConst(opsem.MutexLocked), kShift(v("other"), e+2)))))),
							eqOth, kSome(muTy, kernel.App(kConst(opsem.MutexLocked), kShift(v("t"), e))), eqLock)
						// Project owner Nat from Option MutexState (defaulting to t) to get t = other!
						getOwner := kLam("opt", kOpt(muTy),
							kApps(kConst(opsem.OptionRec, lOne), muTy, kLam("_", kOpt(muTy), natTy),
								kShift(v("t"), e+1),
								kLam("ms", muTy, kApps(kConst(opsem.MutexStateType+".rec", lOne), kLam("_", muTy, natTy),
									kLam("_vc", vcTy, kShift(v("t"), e+3)),
									kLam("o", natTy, kVar(0)),
									kVar(0))),
								kVar(0)))
						tEqOth := kApps(kConst("Eq.rec", lOne, lZero), kOpt(muTy),
							kSome(muTy, kernel.App(kConst(opsem.MutexLocked), kShift(v("t"), e))),
							kLam("x", kOpt(muTy), kLam("_", kEq(kOpt(muTy), kSome(muTy, kernel.App(kConst(opsem.MutexLocked), kShift(v("t"), e+1))), kVar(0)),
								kEq(natTy, kShift(v("t"), e+2), kernel.App(kShift(getOwner, 2), kVar(1))))),
							kEqRefl(natTy, kShift(v("t"), e)), kSome(muTy, kernel.App(kConst(opsem.MutexLocked), kShift(v("other"), e))), eqSome)
						// NotTidEq t other true => Bool.not (Nat.beq t other) = true; rewriting other -> t gives false = true!
						notEq := kApps(kConst(opsem.NotTidEq+".rec", lZero),
							kLam("a", natTy, kLam("b", natTy, kLam("r", kConst(opsem.BoolType),
								kLam("_", kApps(kConst(opsem.NotTidEq), kVar(2), kVar(1), kVar(0)),
									kEq(kConst(opsem.BoolType), kernel.App(kConst(opsem.BoolNot), kApps(kConst(opsem.NatBeq), kVar(3), kVar(2))), kVar(1)))))),
							kLam("a", natTy, kLam("b", natTy, kEqRefl(kConst(opsem.BoolType), kernel.App(kConst(opsem.BoolNot), kApps(kConst(opsem.NatBeq), kVar(1), kVar(0)))))),
							kShift(v("t"), e), kShift(v("other"), e), kConst(opsem.BoolTrue), kShift(p(2), e))
						// Prove Nat.beq t t = true by Nat.rec!
						beqRefl := kApps(kConst(opsem.NatRec, lZero),
							kLam("n", natTy, kEq(kConst(opsem.BoolType), kApps(kConst(opsem.NatBeq), kVar(0), kVar(0)), kConst(opsem.BoolTrue))),
							kEqRefl(kConst(opsem.BoolType), kConst(opsem.BoolTrue)),
							kLam("k", natTy, kLam("ih", kEq(kConst(opsem.BoolType), kApps(kConst(opsem.NatBeq), kVar(0), kVar(0)), kConst(opsem.BoolTrue)), kVar(0))),
							kShift(v("t"), e))
						// Rewrite other -> t in notEq: Bool.not (Nat.beq t t) = true
						notRefl := kApps(kConst("Eq.rec", lOne, lZero), natTy, kShift(v("other"), e),
							kLam("x", natTy, kLam("_", kEq(natTy, kShift(v("other"), e+1), kVar(0)),
								kEq(kConst(opsem.BoolType), kernel.App(kConst(opsem.BoolNot), kApps(kConst(opsem.NatBeq), kShift(v("t"), e+2), kVar(1))), kConst(opsem.BoolTrue)))),
							notEq, kShift(v("t"), e), kEqSymm(natTy, kShift(v("t"), e), kShift(v("other"), e), tEqOth))
						// Rewrite Nat.beq t t -> true in notRefl: false = true -> False!
						fEqT := kApps(kConst("Eq.rec", lOne, lZero), kConst(opsem.BoolType), kApps(kConst(opsem.NatBeq), kShift(v("t"), e), kShift(v("t"), e)),
							kLam("b", kConst(opsem.BoolType), kLam("_", kEq(kConst(opsem.BoolType), kApps(kConst(opsem.NatBeq), kShift(v("t"), e+1), kShift(v("t"), e+1)), kVar(0)),
								kEq(kConst(opsem.BoolType), kernel.App(kConst(opsem.BoolNot), kVar(1)), kConst(opsem.BoolTrue)))),
							notRefl, kConst(opsem.BoolTrue), beqRefl)
						return kApps(kConst("Eq.rec", lOne, lZero), kConst(opsem.BoolType), kConst(opsem.BoolFalse),
							kLam("b", kConst(opsem.BoolType), kLam("_", kEq(kConst(opsem.BoolType), kConst(opsem.BoolFalse), kVar(0)),
								kApps(kConst(opsem.BoolRec, lOne), kLam("_", kConst(opsem.BoolType), tProp), kConst(opsem.TrueType), kConst(opsem.FalseType), kVar(1)))),
							kConst(opsem.TrueIntro), kConst(opsem.BoolTrue), fEqT)
					}(),
				)),
			),
		)
	})
	return proveAndAdd(env, HoareUnlock, hoareUnlockProp(),
		kLam("p", progTy, kLam("I", gPredTy, kLam("P", assnTy, kLam("Q", assnTy, kLam("muE", exprTy,
			kLam("hOwn", unlockOwnPremise(kVar(2), kVar(0)),
				kLam("hOk", unlockOkPremise(kVar(4), kVar(3), kVar(2), kVar(1)),
					kLam("tid", natTy, kLam("l", locTy, kLam("g", gTy, kLam("m", maskTy,
						kLam("hI", kernel.App(kVar(9), kVar(1)),
							kLam("hP", kApps(kVar(9), kVar(2), kVar(1)),
								kLam("c'", cfgTy, kLam("hS", kApps(kConst(opsem.Step), kVar(13), kVar(6), kApps(kConst(opsem.ConfigRunning), kernel.App(kConst(opsem.StmtUnlock), kVar(9)), kVar(5), kVar(4)), kVar(0)),
									kApps(kConst(UnlockStepViewRec), motive, minorOk, minorUB, minorOther,
										kVar(7), kVar(10), kVar(6), kVar(5), kVar(1),
										kApps(kConst(StepSoundShape), kVar(14), kVar(7), kApps(kConst(opsem.ConfigRunning), kernel.App(kConst(opsem.StmtUnlock), kVar(10)), kVar(6), kVar(5)), kVar(1), kVar(0)),
										kEqRefl(exprTy, kVar(10)), kVar(3), kVar(4), kVar(2)),
								)),
							),
						),
					)))),
				),
			),
		))))),
	)
}

func proveHoareAtomicLoad(env *kernel.Env, natTy, boolTy, stmtTy, valTy, gTy, locTy, cfgTy, progTy, gPredTy, maskTy, assnTy, vcTy, heapTy, muMapTy, chMapTy, vcMapTy, accTy, accListTy, deferListTy, panicTy kernel.Term,
	mkLoc func(h, ds, p, vc, fs kernel.Term) kernel.Term,
	mkG func(h, ms, cs, av, ps, na, obs kernel.Term) kernel.Term,
	mkAcc func(tid, addr, kind, tm kernel.Term) kernel.Term,
	raceW func(ps, vc, acc, res kernel.Term) kernel.Term,
	trueNeFalse kernel.Term,
) error {
	valListTy := kList(kConst(opsem.ValType))
	frameTy := kConst(opsem.CallFrameType)
	frameListTy := kList(frameTy)
	_, _, _ = valListTy, frameTy, frameListTy
	_ = boolTy
	_ = stmtTy
	_ = mkLoc
	_ = trueNeFalse
	// Outer: 0=hS, 1=c', 2=hP, 3=hI, 4=m, 5=g, 6=l, 7=tid, 8=hOk, 9=hNoRace, 10=addr, 11=dst, 12=Q, 13=P, 14=I, 15=p
	motive := kLam("t", natTy, kLam("d", natTy, kLam("a", natTy, kLam("ll", locTy, kLam("gg", gTy, kLam("cc", cfgTy,
		kLam("_hv", kApps(kConst(AtomicLoadStepView), kVar(5), kVar(4), kVar(3), kVar(2), kVar(1), kVar(0)),
			kArrows(
				kEq(natTy, kVar(5), kVar(18)),
				kEq(natTy, kVar(4), kVar(17)),
				kernel.App(kVar(21), kVar(2)),
				kPi("mm", maskTy, kernel.Arrow(kApps(kVar(21), kVar(3), kVar(0)),
					kApps(kConst(CfgStepOK), kVar(22), kVar(20), kVar(2)))),
			)),
	))))))
	minorOk := lamForall([]bnd{
		{"t", natTy}, {"d", natTy}, {"a", natTy}, {"val", valTy},
		{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"avc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
		{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
	}, func(v func(string) kernel.Term) []kernel.Term {
		acc := mkAcc(v("t"), v("a"), kConst(opsem.AccAtomicRead), v("tm"))
		return []kernel.Term{
			kApps(kConst(opsem.HeapLookupEq), v("gh"), v("a"), kSome(valTy, v("val"))),
			kApps(kConst(opsem.HeapWriteEq), v("lh"), v("d"), v("val"), v("lh'")),
			kApps(kConst(opsem.VCMapGetEq), v("av"), v("a"), v("avc")),
			kApps(kConst(opsem.VCJoinEq), v("vc"), v("avc"), v("vcJ")),
			kApps(kConst(opsem.VCTickEq), v("vcJ"), v("t"), v("vc'")),
			kApps(kConst(opsem.VCGetEq), v("vc'"), v("t"), v("tm")),
			raceW(v("ps"), v("vc'"), acc, kConst(opsem.BoolFalse)),
		}
	}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
		sh := 28
		g0 := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
		return kLam("hd", kEq(natTy, v("d"), kVar(11+sh)),
			kLam("ha", kEq(natTy, kShift(v("a"), 1), kVar(10+sh+1)),
				kLam("hIg", kernel.App(kVar(14+sh+2), kShift(g0, 2)),
					kLam("mm", maskTy, kLam("hPm", kApps(kVar(13+sh+4), kShift(g0, 4), kVar(0)),
						func() kernel.Term {
							e := 5
							acc := mkAcc(kShift(v("t"), e), kShift(v("a"), e), kConst(opsem.AccAtomicRead), kShift(v("tm"), e))
							g1 := mkG(kShift(v("gh"), e), kShift(v("ms"), e), kShift(v("cs"), e), kShift(v("av"), e), kCons(accTy, acc, kShift(v("ps"), e)), kShift(v("na"), e), kShift(v("obs"), e))
							// Rewrite d -> dst and a -> addr using Eq.rec
							accGoal := mkAcc(kShift(v("t"), e), kVar(10+sh+e), kConst(opsem.AccAtomicRead), kShift(v("tm"), e))
							gGoal := mkG(kShift(v("gh"), e), kShift(v("ms"), e), kShift(v("cs"), e), kShift(v("av"), e), kCons(accTy, accGoal, kShift(v("ps"), e)), kShift(v("na"), e), kShift(v("obs"), e))
							_ = g1
							hLk := kApps(kConst("Eq.rec", lOne, lZero), natTy, kShift(v("a"), e),
								kLam("x", natTy, kLam("_", kEq(natTy, kShift(v("a"), e+1), kVar(0)), kApps(kConst(opsem.HeapLookupEq), kShift(v("gh"), e+2), kVar(1), kSome(valTy, kShift(v("val"), e+2))))),
								kShift(p(0), e), kVar(10+sh+e), kVar(3))
							hWr := kApps(kConst("Eq.rec", lOne, lZero), natTy, kShift(v("d"), e),
								kLam("x", natTy, kLam("_", kEq(natTy, kShift(v("d"), e+1), kVar(0)), kApps(kConst(opsem.HeapWriteEq), kShift(v("lh"), e+2), kVar(1), kShift(v("val"), e+2), kShift(v("lh'"), e+2)))),
								kShift(p(1), e), kVar(11+sh+e), kVar(4))
							hPair := kApps(kVar(8+sh+e),
								kShift(v("t"), e), kShift(v("val"), e),
								kShift(v("lh"), e), kShift(v("lh'"), e), kShift(v("ds"), e), kShift(v("pan"), e), kShift(v("vc"), e), kShift(v("avc"), e), kShift(v("vcJ"), e), kShift(v("vc'"), e), kShift(v("fs"), e), kShift(v("tm"), e),
								kShift(v("gh"), e), kShift(v("ms"), e), kShift(v("cs"), e), kShift(v("av"), e), kShift(v("ps"), e), kShift(v("na"), e), kShift(v("obs"), e),
								kVar(1), kVar(2), kVar(0), hLk, hWr)
							// Rewrite addr -> a inside hPair so gGoal matches g1!
							hPairA := kApps(kConst("Eq.rec", lOne, lZero), natTy, kVar(10+sh+e),
								kLam("x", natTy, kLam("_", kEq(natTy, kVar(10+sh+e+1), kVar(0)),
									kAnd(kernel.App(kVar(14+sh+e+2), mkG(kShift(v("gh"), e+2), kShift(v("ms"), e+2), kShift(v("cs"), e+2), kShift(v("av"), e+2), kCons(accTy, mkAcc(kShift(v("t"), e+2), kVar(1), kConst(opsem.AccAtomicRead), kShift(v("tm"), e+2)), kShift(v("ps"), e+2)), kShift(v("na"), e+2), kShift(v("obs"), e+2))),
										kExists(maskTy, kLam("m'", maskTy, kApps(kVar(12+sh+e+3), mkG(kShift(v("gh"), e+3), kShift(v("ms"), e+3), kShift(v("cs"), e+3), kShift(v("av"), e+3), kCons(accTy, mkAcc(kShift(v("t"), e+3), kVar(2), kConst(opsem.AccAtomicRead), kShift(v("tm"), e+3)), kShift(v("ps"), e+3)), kShift(v("na"), e+3), kShift(v("obs"), e+3)), kVar(0))))))),
								hPair, kShift(v("a"), e), kEqSymm(natTy, kShift(v("a"), e), kVar(10+sh+e), kVar(3)))
							_ = gGoal
							return cfgOKSkip(kVar(14+sh+e), kVar(12+sh+e), g1, hPairA)
						}(),
					)),
				),
			),
		)
	})
	minorRace := lamForall([]bnd{
		{"t", natTy}, {"d", natTy}, {"a", natTy},
		{"avc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"tm", natTy}, {"ll", locTy}, {"gg", gTy},
	}, func(v func(string) kernel.Term) []kernel.Term {
		acc := mkAcc(v("t"), v("a"), kConst(opsem.AccAtomicRead), v("tm"))
		return []kernel.Term{
			kApps(kConst(opsem.VCMapGetEq), kernel.App(kConst(opsem.GlobalAtomicVC), v("gg")), v("a"), v("avc")),
			kApps(kConst(opsem.VCJoinEq), kernel.App(kConst(opsem.LocalVC), v("ll")), v("avc"), v("vcJ")),
			kApps(kConst(opsem.VCTickEq), v("vcJ"), v("t"), v("vc'")),
			kApps(kConst(opsem.VCGetEq), v("vc'"), v("t"), v("tm")),
			raceW(kernel.App(kConst(opsem.GlobalPending), v("gg")), v("vc'"), acc, kConst(opsem.BoolTrue)),
		}
	}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
		sh := 14
		return kLam("_hd", kEq(natTy, v("d"), kVar(11+sh)),
			kLam("ha", kEq(natTy, kShift(v("a"), 1), kVar(10+sh+1)),
				kLam("_hIg", kernel.App(kVar(14+sh+2), kShift(v("gg"), 2)),
					kLam("mm", maskTy, kLam("hPm", kApps(kVar(13+sh+4), kShift(v("gg"), 4), kVar(0)),
						func() kernel.Term {
							e := 5
							hMap := kApps(kConst("Eq.rec", lOne, lZero), natTy, kShift(v("a"), e),
								kLam("x", natTy, kLam("_", kEq(natTy, kShift(v("a"), e+1), kVar(0)),
									kApps(kConst(opsem.VCMapGetEq), kernel.App(kConst(opsem.GlobalAtomicVC), kShift(v("gg"), e+2)), kVar(1), kShift(v("avc"), e+2)))),
								kShift(p(0), e), kVar(10+sh+e), kVar(3))
							hR := kApps(kConst("Eq.rec", lOne, lZero), natTy, kShift(v("a"), e),
								kLam("x", natTy, kLam("_", kEq(natTy, kShift(v("a"), e+1), kVar(0)),
									raceW(kernel.App(kConst(opsem.GlobalPending), kShift(v("gg"), e+2)), kShift(v("vc'"), e+2),
										mkAcc(kShift(v("t"), e+2), kVar(1), kConst(opsem.AccAtomicRead), kShift(v("tm"), e+2)), kConst(opsem.BoolTrue)))),
								kShift(p(4), e), kVar(10+sh+e), kVar(3))
							return kApps(kVar(9+sh+e), kShift(v("t"), e), kShift(v("avc"), e), kShift(v("vcJ"), e), kShift(v("vc'"), e), kShift(v("tm"), e), kShift(v("ll"), e), kShift(v("gg"), e), kVar(1),
								kVar(0), hMap, kShift(p(1), e), kShift(p(2), e), kShift(p(3), e), hR)
						}(),
					)),
				),
			),
		)
	})
	return proveAndAdd(env, HoareAtomicLoad, hoareAtomicLoadProp(),
		kLam("p", progTy, kLam("I", gPredTy, kLam("P", assnTy, kLam("Q", assnTy, kLam("dst", natTy, kLam("addr", natTy,
			kLam("hNoRace", atomicLoadNoRacePremise(kVar(3), kVar(0)),
				kLam("hOk", atomicLoadOkPremise(kVar(5), kVar(4), kVar(3), kVar(2), kVar(1)),
					kLam("tid", natTy, kLam("l", locTy, kLam("g", gTy, kLam("m", maskTy,
						kLam("hI", kernel.App(kVar(10), kVar(1)),
							kLam("hP", kApps(kVar(10), kVar(2), kVar(1)),
								kLam("c'", cfgTy, kLam("hS", kApps(kConst(opsem.Step), kVar(14), kVar(6), kApps(kConst(opsem.ConfigRunning), kApps(kConst(opsem.StmtAtomicLoad), kVar(10), kVar(9)), kVar(5), kVar(4)), kVar(0)),
									kApps(kConst(AtomicLoadStepViewRec), motive, minorOk, minorRace,
										kVar(7), kVar(11), kVar(10), kVar(6), kVar(5), kVar(1),
										kApps(kConst(StepSoundShape), kVar(15), kVar(7), kApps(kConst(opsem.ConfigRunning), kApps(kConst(opsem.StmtAtomicLoad), kVar(11), kVar(10)), kVar(6), kVar(5)), kVar(1), kVar(0)),
										kEqRefl(natTy, kVar(11)), kEqRefl(natTy, kVar(10)), kVar(3), kVar(4), kVar(2)),
								)),
							),
						),
					)))),
				),
			),
		)))))),
	)
}

func proveHoareAtomicStore(env *kernel.Env, natTy, boolTy, exprTy, stmtTy, valTy, gTy, locTy, cfgTy, progTy, gPredTy, maskTy, assnTy, vcTy, heapTy, muMapTy, chMapTy, vcMapTy, accTy, accListTy, deferListTy, panicTy kernel.Term,
	mkLoc func(h, ds, p, vc, fs kernel.Term) kernel.Term,
	mkG func(h, ms, cs, av, ps, na, obs kernel.Term) kernel.Term,
	mkAcc func(tid, addr, kind, tm kernel.Term) kernel.Term,
	evalW func(h, gh, e, res kernel.Term) kernel.Term,
	raceW func(ps, vc, acc, res kernel.Term) kernel.Term,
	trueNeFalse kernel.Term,
) error {
	valListTy := kList(kConst(opsem.ValType))
	frameTy := kConst(opsem.CallFrameType)
	frameListTy := kList(frameTy)
	_, _, _ = valListTy, frameTy, frameListTy
	_ = boolTy
	_ = stmtTy
	_ = mkLoc
	_ = trueNeFalse
	// Outer: 0=hS, 1=c', 2=hP, 3=hI, 4=m, 5=g, 6=l, 7=tid, 8=hOk, 9=hNoRace, 10=ve, 11=addr, 12=Q, 13=P, 14=I, 15=p
	motive := kLam("t", natTy, kLam("a", natTy, kLam("vexp", exprTy, kLam("ll", locTy, kLam("gg", gTy, kLam("cc", cfgTy,
		kLam("_hv", kApps(kConst(AtomicStoreStepView), kVar(5), kVar(4), kVar(3), kVar(2), kVar(1), kVar(0)),
			kArrows(
				kEq(natTy, kVar(5), kVar(18)),
				kEq(exprTy, kVar(4), kVar(17)),
				kernel.App(kVar(21), kVar(2)),
				kPi("mm", maskTy, kernel.Arrow(kApps(kVar(21), kVar(3), kVar(0)),
					kApps(kConst(CfgStepOK), kVar(22), kVar(20), kVar(2)))),
			)),
	))))))
	minorOk := lamForall([]bnd{
		{"t", natTy}, {"a", natTy}, {"vexp", exprTy}, {"val", valTy},
		{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
		{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"oldAvc", vcTy}, {"newAvc", vcTy}, {"av'", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
	}, func(v func(string) kernel.Term) []kernel.Term {
		acc := mkAcc(v("t"), v("a"), kConst(opsem.AccAtomicWrite), v("tm"))
		return []kernel.Term{
			evalW(v("lh"), v("gh"), v("vexp"), kSome(valTy, v("val"))),
			kApps(kConst(opsem.VCTickEq), v("vc"), v("t"), v("vc'")),
			kApps(kConst(opsem.VCGetEq), v("vc'"), v("t"), v("tm")),
			raceW(v("ps"), v("vc'"), acc, kConst(opsem.BoolFalse)),
			kApps(kConst(opsem.HeapWriteEq), v("gh"), v("a"), v("val"), v("gh'")),
			kApps(kConst(opsem.VCMapGetEq), v("av"), v("a"), v("oldAvc")),
			kApps(kConst(opsem.VCJoinEq), v("oldAvc"), v("vc'"), v("newAvc")),
			kApps(kConst(opsem.VCMapSetEq), v("av"), v("a"), v("newAvc"), v("av'")),
		}
	}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
		sh := 30
		g0 := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
		return kLam("ha", kEq(natTy, v("a"), kVar(11+sh)),
			kLam("hv", kEq(exprTy, kShift(v("vexp"), 1), kVar(10+sh+1)),
				kLam("hIg", kernel.App(kVar(14+sh+2), kShift(g0, 2)),
					kLam("mm", maskTy, kLam("hPm", kApps(kVar(13+sh+4), kShift(g0, 4), kVar(0)),
						func() kernel.Term {
							e := 5
							acc := mkAcc(kShift(v("t"), e), kShift(v("a"), e), kConst(opsem.AccAtomicWrite), kShift(v("tm"), e))
							g1 := mkG(kShift(v("gh'"), e), kShift(v("ms"), e), kShift(v("cs"), e), kShift(v("av'"), e), kCons(accTy, acc, kShift(v("ps"), e)), kShift(v("na"), e), kShift(v("obs"), e))
							hEv := kApps(kConst("Eq.rec", lOne, lZero), exprTy, kShift(v("vexp"), e),
								kLam("x", exprTy, kLam("_", kEq(exprTy, kShift(v("vexp"), e+1), kVar(0)), evalW(kShift(v("lh"), e+2), kShift(v("gh"), e+2), kVar(1), kSome(valTy, kShift(v("val"), e+2))))),
								kShift(p(0), e), kVar(10+sh+e), kVar(3))
							hWr := kApps(kConst("Eq.rec", lOne, lZero), natTy, kShift(v("a"), e),
								kLam("x", natTy, kLam("_", kEq(natTy, kShift(v("a"), e+1), kVar(0)), kApps(kConst(opsem.HeapWriteEq), kShift(v("gh"), e+2), kVar(1), kShift(v("val"), e+2), kShift(v("gh'"), e+2)))),
								kShift(p(4), e), kVar(11+sh+e), kVar(4))
							hPair := kApps(kVar(8+sh+e),
								kShift(v("t"), e), kShift(v("val"), e),
								kShift(v("lh"), e), kShift(v("ds"), e), kShift(v("pan"), e), kShift(v("vc"), e), kShift(v("vc'"), e), kShift(v("fs"), e), kShift(v("tm"), e),
								kShift(v("gh"), e), kShift(v("gh'"), e), kShift(v("ms"), e), kShift(v("cs"), e), kShift(v("av"), e), kShift(v("oldAvc"), e), kShift(v("newAvc"), e), kShift(v("av'"), e), kShift(v("ps"), e), kShift(v("na"), e), kShift(v("obs"), e),
								kVar(1), kVar(2), kVar(0), hEv, hWr)
							hPairA := kApps(kConst("Eq.rec", lOne, lZero), natTy, kVar(11+sh+e),
								kLam("x", natTy, kLam("_", kEq(natTy, kVar(11+sh+e+1), kVar(0)),
									kAnd(kernel.App(kVar(14+sh+e+2), mkG(kShift(v("gh'"), e+2), kShift(v("ms"), e+2), kShift(v("cs"), e+2), kShift(v("av'"), e+2), kCons(accTy, mkAcc(kShift(v("t"), e+2), kVar(1), kConst(opsem.AccAtomicWrite), kShift(v("tm"), e+2)), kShift(v("ps"), e+2)), kShift(v("na"), e+2), kShift(v("obs"), e+2))),
										kExists(maskTy, kLam("m'", maskTy, kApps(kVar(12+sh+e+3), mkG(kShift(v("gh'"), e+3), kShift(v("ms"), e+3), kShift(v("cs"), e+3), kShift(v("av'"), e+3), kCons(accTy, mkAcc(kShift(v("t"), e+3), kVar(2), kConst(opsem.AccAtomicWrite), kShift(v("tm"), e+3)), kShift(v("ps"), e+3)), kShift(v("na"), e+3), kShift(v("obs"), e+3)), kVar(0))))))),
								hPair, kShift(v("a"), e), kEqSymm(natTy, kShift(v("a"), e), kVar(11+sh+e), kVar(4)))
							return cfgOKSkip(kVar(14+sh+e), kVar(12+sh+e), g1, hPairA)
						}(),
					)),
				),
			),
		)
	})
	minorRace := lamForall([]bnd{
		{"t", natTy}, {"a", natTy}, {"vexp", exprTy}, {"vc'", vcTy}, {"tm", natTy}, {"ll", locTy}, {"gg", gTy},
	}, func(v func(string) kernel.Term) []kernel.Term {
		acc := mkAcc(v("t"), v("a"), kConst(opsem.AccAtomicWrite), v("tm"))
		return []kernel.Term{
			kApps(kConst(opsem.VCTickEq), kernel.App(kConst(opsem.LocalVC), v("ll")), v("t"), v("vc'")),
			kApps(kConst(opsem.VCGetEq), v("vc'"), v("t"), v("tm")),
			raceW(kernel.App(kConst(opsem.GlobalPending), v("gg")), v("vc'"), acc, kConst(opsem.BoolTrue)),
		}
	}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
		sh := 10
		return kLam("ha", kEq(natTy, v("a"), kVar(11+sh)),
			kLam("_hv", kEq(exprTy, kShift(v("vexp"), 1), kVar(10+sh+1)),
				kLam("_hIg", kernel.App(kVar(14+sh+2), kShift(v("gg"), 2)),
					kLam("mm", maskTy, kLam("hPm", kApps(kVar(13+sh+4), kShift(v("gg"), 4), kVar(0)),
						func() kernel.Term {
							e := 5
							hR := kApps(kConst("Eq.rec", lOne, lZero), natTy, kShift(v("a"), e),
								kLam("x", natTy, kLam("_", kEq(natTy, kShift(v("a"), e+1), kVar(0)),
									raceW(kernel.App(kConst(opsem.GlobalPending), kShift(v("gg"), e+2)), kShift(v("vc'"), e+2),
										mkAcc(kShift(v("t"), e+2), kVar(1), kConst(opsem.AccAtomicWrite), kShift(v("tm"), e+2)), kConst(opsem.BoolTrue)))),
								kShift(p(2), e), kVar(11+sh+e), kVar(4))
							return kApps(kVar(9+sh+e), kShift(v("t"), e), kShift(v("vc'"), e), kShift(v("tm"), e), kShift(v("ll"), e), kShift(v("gg"), e), kVar(1),
								kVar(0), kShift(p(0), e), kShift(p(1), e), hR)
						}(),
					)),
				),
			),
		)
	})
	return proveAndAdd(env, HoareAtomicStore, hoareAtomicStoreProp(),
		kLam("p", progTy, kLam("I", gPredTy, kLam("P", assnTy, kLam("Q", assnTy, kLam("addr", natTy, kLam("ve", exprTy,
			kLam("hNoRace", atomicStoreNoRacePremise(kVar(3), kVar(1)),
				kLam("hOk", atomicStoreOkPremise(kVar(5), kVar(4), kVar(3), kVar(2), kVar(1)),
					kLam("tid", natTy, kLam("l", locTy, kLam("g", gTy, kLam("m", maskTy,
						kLam("hI", kernel.App(kVar(10), kVar(1)),
							kLam("hP", kApps(kVar(10), kVar(2), kVar(1)),
								kLam("c'", cfgTy, kLam("hS", kApps(kConst(opsem.Step), kVar(14), kVar(6), kApps(kConst(opsem.ConfigRunning), kApps(kConst(opsem.StmtAtomicStore), kVar(10), kVar(9)), kVar(5), kVar(4)), kVar(0)),
									kApps(kConst(AtomicStoreStepViewRc), motive, minorOk, minorRace,
										kVar(7), kVar(11), kVar(10), kVar(6), kVar(5), kVar(1),
										kApps(kConst(StepSoundShape), kVar(15), kVar(7), kApps(kConst(opsem.ConfigRunning), kApps(kConst(opsem.StmtAtomicStore), kVar(11), kVar(10)), kVar(6), kVar(5)), kVar(1), kVar(0)),
										kEqRefl(natTy, kVar(11)), kEqRefl(exprTy, kVar(10)), kVar(3), kVar(4), kVar(2)),
								)),
							),
						),
					)))),
				),
			),
		)))))),
	)
}

func proveHoareChanSend(env *kernel.Env, natTy, boolTy, exprTy, stmtTy, valTy, gTy, locTy, cfgTy, progTy, gPredTy, maskTy, assnTy, vcTy, chTy, heapTy, muMapTy, chMapTy, vcMapTy, accListTy, chEntryTy, deferListTy, panicTy, valPredTy kernel.Term,
	mkLoc func(h, ds, p, vc, fs kernel.Term) kernel.Term,
	mkG func(h, ms, cs, av, ps, na, obs kernel.Term) kernel.Term,
	evalW func(h, gh, e, res kernel.Term) kernel.Term,
	trueNeFalse kernel.Term,
) error {
	valListTy := kList(kConst(opsem.ValType))
	frameTy := kConst(opsem.CallFrameType)
	frameListTy := kList(frameTy)
	_, _, _ = valListTy, frameTy, frameListTy
	_ = boolTy
	_ = stmtTy
	_ = mkLoc
	_ = trueNeFalse
	_ = valPredTy
	// Outer: 0=hS, 1=c', 2=hP, 3=hI, 4=m, 5=g, 6=l, 7=tid, 8=hOk, 9=hOpen, 10=vE, 11=chE, 12=Q, 13=P, 14=I, 15=p
	motive := kLam("t", natTy, kLam("ce", exprTy, kLam("ve", exprTy, kLam("ll", locTy, kLam("gg", gTy, kLam("cc", cfgTy,
		kLam("_hv", kApps(kConst(ChanSendStepView), kVar(5), kVar(4), kVar(3), kVar(2), kVar(1), kVar(0)),
			kArrows(
				kEq(exprTy, kVar(5), kVar(18)),
				kEq(exprTy, kVar(4), kVar(17)),
				kernel.App(kVar(21), kVar(2)),
				kPi("mm", maskTy, kernel.Arrow(kApps(kVar(21), kVar(3), kVar(0)),
					kApps(kConst(CfgStepOK), kVar(22), kVar(20), kVar(2)))),
			)),
	))))))
	minorOk := lamForall([]bnd{
		{"t", natTy}, {"ce", exprTy}, {"ve", exprTy}, {"addr", natTy}, {"val", valTy},
		{"cap", natTy}, {"buf", kList(chEntryTy)}, {"closeVC", vcTy},
		{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
		{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"cs'", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
	}, func(v func(string) kernel.Term) []kernel.Term {
		newBuf := kApps(kConst(opsem.ListAppend), chEntryTy, v("buf"), kCons(chEntryTy, kPair(valTy, vcTy, v("val"), v("vc'")), kNil(chEntryTy)))
		return []kernel.Term{
			evalW(v("lh"), v("gh"), v("ce"), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
			evalW(v("lh"), v("gh"), v("ve"), kSome(valTy, v("val"))),
			kApps(kConst(opsem.ChanLookupEq), v("cs"), v("addr"), kSome(chTy, kApps(kConst(opsem.ChanStateMk), v("cap"), kConst(opsem.BoolFalse), v("buf"), v("closeVC")))),
			kApps(kConst(opsem.LenLtbEq), v("buf"), v("cap"), kConst(opsem.BoolTrue)),
			kApps(kConst(opsem.VCTickEq), v("vc"), v("t"), v("vc'")),
			kApps(kConst(opsem.ChanWriteEq), v("cs"), v("addr"), kApps(kConst(opsem.ChanStateMk), v("cap"), kConst(opsem.BoolFalse), newBuf, v("closeVC")), v("cs'")),
		}
	}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
		sh := 28
		g0 := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
		return kLam("hce", kEq(exprTy, v("ce"), kVar(11+sh)),
			kLam("hve", kEq(exprTy, kShift(v("ve"), 1), kVar(10+sh+1)),
				kLam("hIg", kernel.App(kVar(14+sh+2), kShift(g0, 2)),
					kLam("mm", maskTy, kLam("hPm", kApps(kVar(13+sh+4), kShift(g0, 4), kVar(0)),
						func() kernel.Term {
							e := 5
							g1 := mkG(kShift(v("gh"), e), kShift(v("ms"), e), kShift(v("cs'"), e), kShift(v("av"), e), kShift(v("ps"), e), kShift(v("na"), e), kShift(v("obs"), e))
							hEvC := kApps(kConst("Eq.rec", lOne, lZero), exprTy, kShift(v("ce"), e),
								kLam("x", exprTy, kLam("_", kEq(exprTy, kShift(v("ce"), e+1), kVar(0)), evalW(kShift(v("lh"), e+2), kShift(v("gh"), e+2), kVar(1), kSome(valTy, kernel.App(kConst(opsem.ValChan), kShift(v("addr"), e+2)))))),
								kShift(p(0), e), kVar(11+sh+e), kVar(4))
							hEvV := kApps(kConst("Eq.rec", lOne, lZero), exprTy, kShift(v("ve"), e),
								kLam("x", exprTy, kLam("_", kEq(exprTy, kShift(v("ve"), e+1), kVar(0)), evalW(kShift(v("lh"), e+2), kShift(v("gh"), e+2), kVar(1), kSome(valTy, kShift(v("val"), e+2))))),
								kShift(p(1), e), kVar(10+sh+e), kVar(3))
							hPair := kApps(kVar(8+sh+e),
								kShift(v("t"), e), kShift(v("addr"), e), kShift(v("val"), e), kShift(v("cap"), e), kShift(v("buf"), e), kShift(v("closeVC"), e),
								kShift(v("lh"), e), kShift(v("ds"), e), kShift(v("pan"), e), kShift(v("vc"), e), kShift(v("vc'"), e), kShift(v("fs"), e),
								kShift(v("gh"), e), kShift(v("ms"), e), kShift(v("cs"), e), kShift(v("cs'"), e), kShift(v("av"), e), kShift(v("ps"), e), kShift(v("na"), e), kShift(v("obs"), e),
								kVar(1), kVar(2), kVar(0), hEvC, hEvV, kShift(p(5), e))
							return cfgOKSkip(kVar(14+sh+e), kVar(12+sh+e), g1, hPair)
						}(),
					)),
				),
			),
		)
	})
	minorUB := lamForall([]bnd{
		{"t", natTy}, {"ce", exprTy}, {"ve", exprTy}, {"addr", natTy},
		{"cap", natTy}, {"buf", kList(chEntryTy)}, {"closeVC", vcTy}, {"ll", locTy}, {"gg", gTy},
	}, func(v func(string) kernel.Term) []kernel.Term {
		return []kernel.Term{
			evalW(kernel.App(kConst(opsem.LocalLocals), v("ll")), kernel.App(kConst(opsem.GlobalHeap), v("gg")), v("ce"), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
			kApps(kConst(opsem.ChanLookupEq), kernel.App(kConst(opsem.GlobalChans), v("gg")), v("addr"), kSome(chTy, kApps(kConst(opsem.ChanStateMk), v("cap"), kConst(opsem.BoolTrue), v("buf"), v("closeVC")))),
		}
	}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
		sh := 11
		return kLam("hce", kEq(exprTy, v("ce"), kVar(11+sh)),
			kLam("_hve", kEq(exprTy, kShift(v("ve"), 1), kVar(10+sh+1)),
				kLam("_hIg", kernel.App(kVar(14+sh+2), kShift(v("gg"), 2)),
					kLam("mm", maskTy, kLam("hPm", kApps(kVar(13+sh+4), kShift(v("gg"), 4), kVar(0)),
						func() kernel.Term {
							e := 5
							hEvC := kApps(kConst("Eq.rec", lOne, lZero), exprTy, kShift(v("ce"), e),
								kLam("x", exprTy, kLam("_", kEq(exprTy, kShift(v("ce"), e+1), kVar(0)),
									evalW(kernel.App(kConst(opsem.LocalLocals), kShift(v("ll"), e+2)), kernel.App(kConst(opsem.GlobalHeap), kShift(v("gg"), e+2)), kVar(1), kSome(valTy, kernel.App(kConst(opsem.ValChan), kShift(v("addr"), e+2)))))),
								kShift(p(0), e), kVar(11+sh+e), kVar(4))
							return kApps(kVar(9+sh+e), kShift(v("addr"), e), kShift(v("cap"), e), kShift(v("buf"), e), kShift(v("closeVC"), e), kShift(v("ll"), e), kShift(v("gg"), e), kVar(1),
								kVar(0), hEvC, kShift(p(1), e))
						}(),
					)),
				),
			),
		)
	})
	return proveAndAdd(env, HoareChanSend, hoareChanSendProp(),
		kLam("p", progTy, kLam("I", gPredTy, kLam("P", assnTy, kLam("Q", assnTy, kLam("chE", exprTy, kLam("vE", exprTy,
			kLam("hOpen", chanOpenPremise(kVar(3), kVar(1)),
				kLam("hOk", chanSendOkPremise(kVar(5), kVar(4), kVar(3), kVar(2), kVar(1)),
					kLam("tid", natTy, kLam("l", locTy, kLam("g", gTy, kLam("m", maskTy,
						kLam("hI", kernel.App(kVar(10), kVar(1)),
							kLam("hP", kApps(kVar(10), kVar(2), kVar(1)),
								kLam("c'", cfgTy, kLam("hS", kApps(kConst(opsem.Step), kVar(14), kVar(6), kApps(kConst(opsem.ConfigRunning), kApps(kConst(opsem.StmtSend), kVar(10), kVar(9)), kVar(5), kVar(4)), kVar(0)),
									kApps(kConst(ChanSendStepViewRec), motive, minorOk, minorUB,
										kVar(7), kVar(11), kVar(10), kVar(6), kVar(5), kVar(1),
										kApps(kConst(StepSoundShape), kVar(15), kVar(7), kApps(kConst(opsem.ConfigRunning), kApps(kConst(opsem.StmtSend), kVar(11), kVar(10)), kVar(6), kVar(5)), kVar(1), kVar(0)),
										kEqRefl(exprTy, kVar(11)), kEqRefl(exprTy, kVar(10)), kVar(3), kVar(4), kVar(2)),
								)),
							),
						),
					)))),
				),
			),
		)))))),
	)
}

func proveHoareChanRecv(env *kernel.Env, natTy, tyTy, exprTy, stmtTy, valTy, gTy, locTy, cfgTy, progTy, gPredTy, maskTy, assnTy, vcTy, chTy, heapTy, muMapTy, chMapTy, vcMapTy, accListTy, chEntryTy, deferListTy, panicTy kernel.Term,
	mkLoc func(h, ds, p, vc, fs kernel.Term) kernel.Term,
	mkG func(h, ms, cs, av, ps, na, obs kernel.Term) kernel.Term,
	evalW func(h, gh, e, res kernel.Term) kernel.Term,
) error {
	valListTy := kList(kConst(opsem.ValType))
	frameTy := kConst(opsem.CallFrameType)
	frameListTy := kList(frameTy)
	_, _, _ = valListTy, frameTy, frameListTy
	_ = stmtTy
	_ = mkLoc
	boolTy := kConst(opsem.BoolType)
	// Outer: 0=hS, 1=c', 2=hP, 3=hI, 4=m, 5=g, 6=l, 7=tid, 8=hOk, 9=hNoRace, 10=chE, 11=dstTy, 12=dst, 13=Q, 14=P, 15=I, 16=p
	motive := kLam("t", natTy, kLam("d", natTy, kLam("dt", tyTy, kLam("ce", exprTy, kLam("ll", locTy, kLam("gg", gTy, kLam("cc", cfgTy,
		kLam("_hv", kApps(kConst(ChanRecvStepView), kVar(6), kVar(5), kVar(4), kVar(3), kVar(2), kVar(1), kVar(0)),
			kArrows(
				kEq(exprTy, kVar(4), kVar(18)),
				kernel.App(kVar(23), kVar(2)),
				kPi("mm", maskTy, kernel.Arrow(kApps(kVar(23), kVar(3), kVar(0)),
					kApps(kConst(CfgStepOK), kVar(24), kVar(22), kVar(2)))),
			)),
	)))))))
	minorRecv := lamForall([]bnd{
		{"t", natTy}, {"d", natTy}, {"dt", tyTy}, {"ce", exprTy}, {"addr", natTy},
		{"cap", natTy}, {"closed", boolTy}, {"val", valTy}, {"msgVC", vcTy}, {"rest", kList(chEntryTy)}, {"closeVC", vcTy},
		{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
		{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"cs'", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
	}, func(v func(string) kernel.Term) []kernel.Term {
		return []kernel.Term{
			evalW(v("lh"), v("gh"), v("ce"), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
			kApps(kConst(opsem.ChanLookupEq), v("cs"), v("addr"), kSome(chTy, kApps(kConst(opsem.ChanStateMk), v("cap"), v("closed"), kCons(chEntryTy, kPair(valTy, vcTy, v("val"), v("msgVC")), v("rest")), v("closeVC")))),
			kApps(kConst(opsem.VCJoinEq), v("vc"), v("msgVC"), v("vcJ")),
			kApps(kConst(opsem.VCTickEq), v("vcJ"), v("t"), v("vc'")),
			kApps(kConst(opsem.HeapWriteEq), v("lh"), v("d"), v("val"), v("lh'")),
			kApps(kConst(opsem.ChanWriteEq), v("cs"), v("addr"), kApps(kConst(opsem.ChanStateMk), v("cap"), v("closed"), v("rest"), v("closeVC")), v("cs'")),
		}
	}, func(v func(string) kernel.Term, _ func(int) kernel.Term) kernel.Term {
		sh := 33
		g0 := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
		g1 := mkG(v("gh"), v("ms"), v("cs'"), v("av"), v("ps"), v("na"), v("obs"))
		return kLam("_hce", kEq(exprTy, v("ce"), kVar(10+sh)),
			kLam("hIg", kernel.App(kVar(15+sh+1), kShift(g0, 1)),
				kLam("mm", maskTy, kLam("hPm", kApps(kVar(14+sh+3), kShift(g0, 3), kVar(0)),
					cfgOKSkip(kVar(15+sh+4), kVar(13+sh+4), kShift(g1, 4),
						kApps(kVar(8+sh+4), kShift(v("gh"), 4), kShift(v("ms"), 4), kShift(v("cs"), 4), kShift(v("cs'"), 4), kShift(v("av"), 4), kShift(v("ps"), 4), kShift(v("ps"), 4), kShift(v("na"), 4), kShift(v("obs"), 4), kVar(1), kVar(2), kVar(0))))),
			))
	})
	minorClos := lamForall([]bnd{
		{"t", natTy}, {"d", natTy}, {"dt", tyTy}, {"ce", exprTy}, {"addr", natTy},
		{"cap", natTy}, {"closeVC", vcTy},
		{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
		{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
	}, func(v func(string) kernel.Term) []kernel.Term {
		return []kernel.Term{
			evalW(v("lh"), v("gh"), v("ce"), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
			kApps(kConst(opsem.ChanLookupEq), v("cs"), v("addr"), kSome(chTy, kApps(kConst(opsem.ChanStateMk), v("cap"), kConst(opsem.BoolTrue), kNil(chEntryTy), v("closeVC")))),
			kApps(kConst(opsem.VCJoinEq), v("vc"), v("closeVC"), v("vcJ")),
			kApps(kConst(opsem.VCTickEq), v("vcJ"), v("t"), v("vc'")),
			kApps(kConst(opsem.HeapWriteEq), v("lh"), v("d"), kConst(opsem.ValNil), v("lh'")),
		}
	}, func(v func(string) kernel.Term, _ func(int) kernel.Term) kernel.Term {
		sh := 27
		g0 := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
		return kLam("_hce", kEq(exprTy, v("ce"), kVar(10+sh)),
			kLam("hIg", kernel.App(kVar(15+sh+1), kShift(g0, 1)),
				kLam("mm", maskTy, kLam("hPm", kApps(kVar(14+sh+3), kShift(g0, 3), kVar(0)),
					cfgOKSkip(kVar(15+sh+4), kVar(13+sh+4), kShift(g0, 4),
						kApps(kVar(8+sh+4), kShift(v("gh"), 4), kShift(v("ms"), 4), kShift(v("cs"), 4), kShift(v("cs"), 4), kShift(v("av"), 4), kShift(v("ps"), 4), kShift(v("ps"), 4), kShift(v("na"), 4), kShift(v("obs"), 4), kVar(1), kVar(2), kVar(0))))),
			))
	})
	minorLoc := lamForall([]bnd{
		{"t", natTy}, {"d", natTy}, {"dt", tyTy}, {"ce", exprTy}, {"v", valTy},
		{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
		{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
	}, func(v func(string) kernel.Term) []kernel.Term {
		rhs := kernel.App(kConst(opsem.ExprRecv), v("ce"))
		return []kernel.Term{
			kApps(kConst(opsem.VCTickEq), v("vc"), v("t"), v("vc'")),
			kApps(kConst(opsem.NoExprGlobalRace), v("ps"), v("vc'"), v("t"), rhs, v("ps'")),
			evalW(v("lh"), v("gh"), rhs, kSome(valTy, v("v"))),
			kApps(kConst(opsem.HeapWriteEq), v("lh"), v("d"), v("v"), v("lh'")),
		}
	}, func(v func(string) kernel.Term, _ func(int) kernel.Term) kernel.Term {
		sh := 24
		g0 := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
		g1 := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))
		return kLam("_hce", kEq(exprTy, v("ce"), kVar(10+sh)),
			kLam("hIg", kernel.App(kVar(15+sh+1), kShift(g0, 1)),
				kLam("mm", maskTy, kLam("hPm", kApps(kVar(14+sh+3), kShift(g0, 3), kVar(0)),
					cfgOKSkip(kVar(15+sh+4), kVar(13+sh+4), kShift(g1, 4),
						kApps(kVar(8+sh+4), kShift(v("gh"), 4), kShift(v("ms"), 4), kShift(v("cs"), 4), kShift(v("cs"), 4), kShift(v("av"), 4), kShift(v("ps"), 4), kShift(v("ps'"), 4), kShift(v("na"), 4), kShift(v("obs"), 4), kVar(1), kVar(2), kVar(0))))),
			))
	})
	minorRace := lamForall([]bnd{
		{"t", natTy}, {"d", natTy}, {"dt", tyTy}, {"ce", exprTy}, {"ll", locTy}, {"gg", gTy},
	}, func(v func(string) kernel.Term) []kernel.Term {
		return []kernel.Term{
			kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("gg")), kernel.App(kConst(opsem.LocalVC), v("ll")), v("t"), kernel.App(kConst(opsem.ExprRecv), v("ce"))),
		}
	}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
		sh := 7
		return kLam("hce", kEq(exprTy, v("ce"), kVar(10+sh)),
			kLam("_hIg", kernel.App(kVar(15+sh+1), kShift(v("gg"), 1)),
				kLam("mm", maskTy, kLam("hPm", kApps(kVar(14+sh+3), kShift(v("gg"), 3), kVar(0)),
					func() kernel.Term {
						e := 4
						hR := kApps(kConst("Eq.rec", lOne, lZero), exprTy, kShift(v("ce"), e),
							kLam("x", exprTy, kLam("_", kEq(exprTy, kShift(v("ce"), e+1), kVar(0)),
								kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), kShift(v("gg"), e+2)), kernel.App(kConst(opsem.LocalVC), kShift(v("ll"), e+2)), kShift(v("t"), e+2), kernel.App(kConst(opsem.ExprRecv), kVar(1))))),
							kShift(p(0), e), kVar(10+sh+e), kVar(3))
						return kApps(kVar(9+sh+e), kShift(v("t"), e), kShift(v("ll"), e), kShift(v("gg"), e), kVar(1), kVar(0), hR)
					}(),
				)),
			))
	})
	return proveAndAdd(env, HoareChanRecv, hoareChanRecvProp(),
		kLam("p", progTy, kLam("I", gPredTy, kLam("P", assnTy, kLam("Q", assnTy, kLam("dst", natTy, kLam("dstTy", tyTy, kLam("chE", exprTy,
			kLam("hNoRace", chanRecvNoRacePremise(kVar(4), kVar(0)),
				kLam("hOk", chanRecvOkPremise(kVar(6), kVar(5), kVar(4), kVar(1), kVar(3)),
					kLam("tid", natTy, kLam("l", locTy, kLam("g", gTy, kLam("m", maskTy,
						kLam("hI", kernel.App(kVar(11), kVar(1)),
							kLam("hP", kApps(kVar(11), kVar(2), kVar(1)),
								kLam("c'", cfgTy, kLam("hS", kApps(kConst(opsem.Step), kVar(15), kVar(6), kApps(kConst(opsem.ConfigRunning), kApps(kConst(opsem.StmtAssign), kApps(kConst(opsem.ExprIdent), kVar(11), kVar(10)), kernel.App(kConst(opsem.ExprRecv), kVar(9))), kVar(5), kVar(4)), kVar(0)),
									kApps(kConst(ChanRecvStepViewRec), motive, minorRecv, minorClos, minorLoc, minorRace,
										kVar(7), kVar(12), kVar(11), kVar(10), kVar(6), kVar(5), kVar(1),
										kApps(kConst(StepSoundShape), kVar(16), kVar(7), kApps(kConst(opsem.ConfigRunning), kApps(kConst(opsem.StmtAssign), kApps(kConst(opsem.ExprIdent), kVar(12), kVar(11)), kernel.App(kConst(opsem.ExprRecv), kVar(10))), kVar(6), kVar(5)), kVar(1), kVar(0)),
										kEqRefl(exprTy, kVar(10)), kVar(3), kVar(4), kVar(2)),
								)),
							),
						),
					)))),
				),
			),
		))))))),
	)
}

func proveAdequacyTheorems(env *kernel.Env,
	natTy, valTy, gTy, locTy, stmtTy, exprTy, cfgTy, thTy, sysTy, sysCfgTy, progTy, gPredTy, maskTy, assnTy, vcTy, deferListTy, panicTy, heapTy kernel.Term,
) error {
	frameTy := kConst(opsem.CallFrameType)
	frameListTy := kList(frameTy)
	_ = frameListTy
	sysPredTy := kernel.Arrow(sysCfgTy, tProp)
	ubTerm := kConst(opsem.SysConfigUB)

	// Helper: InvHolds I c -> (c ≠ UB) ∧ (∀ pv g, c ≠ panicked pv g) ∧ InvHolds I c
	mkSafetyFromInv := func(I, c, hInv kernel.Term) kernel.Term {
		notUB := kLam("h", kEq(sysCfgTy, kShift(c, 0), ubTerm),
			kApps(kConst("Eq.rec", lOne, lZero), sysCfgTy, kShift(c, 1),
				kLam("x", sysCfgTy, kLam("_", kEq(sysCfgTy, kShift(c, 2), kVar(0)), kApps(kConst(InvHolds), kShift(I, 3), kVar(1)))),
				kShift(hInv, 1), ubTerm, kVar(0)))
		notPan := kLam("pv", valTy, kLam("g", gTy,
			kLam("h", kEq(sysCfgTy, kShift(c, 2), kApps(kConst(opsem.SysConfigPanicked), kVar(1), kVar(0))),
				kApps(kConst("Eq.rec", lOne, lZero), sysCfgTy, kShift(c, 3),
					kLam("x", sysCfgTy, kLam("_", kEq(sysCfgTy, kShift(c, 4), kVar(0)), kApps(kConst(InvHolds), kShift(I, 5), kVar(1)))),
					kShift(hInv, 3), kApps(kConst(opsem.SysConfigPanicked), kVar(2), kVar(1)), kVar(0)))))
		panProp := kPi("pv", valTy, kPi("g", gTy, kNot(kEq(sysCfgTy, kShift(c, 2), kApps(kConst(opsem.SysConfigPanicked), kVar(1), kVar(0))))))
		return kAndIntro(
			kNot(kEq(sysCfgTy, c, ubTerm)),
			kAnd(panProp, kApps(kConst(InvHolds), I, c)),
			notUB,
			kAndIntro(panProp, kApps(kConst(InvHolds), I, c), notPan, hInv),
		)
	}

	// 1. CSL.AdequacyTheorem (proved strictly by Reachable.rec!)
	if err := proveAndAdd(env, AdequacyTheorem, adequacyTheoremProp(),
		kLam("p", progTy, kLam("I", gPredTy, kLam("Inv", sysPredTy, kLam("c0", sysCfgTy,
			kLam("hInv0", kernel.App(kVar(1), kVar(0)),
				kLam("hToHolds", kPi("c", sysCfgTy, kernel.Arrow(kernel.App(kVar(3), kVar(0)), kApps(kConst(InvHolds), kVar(4), kVar(0)))),
					kLam("hPres", kPi("c", sysCfgTy, kPi("c'", sysCfgTy, kArrows(
						kernel.App(kVar(5), kVar(1)),
						kApps(kConst(opsem.SysStep), kVar(7), kVar(1), kVar(0)),
						kernel.App(kVar(5), kVar(0)),
					))),
						kLam("c", sysCfgTy, kLam("hReach", kApps(kConst(Reachable), kVar(7), kVar(4), kVar(0)),
							// Prove Inv c by Reachable.rec!
							kernel.Let("hInvC", kernel.App(kVar(6), kVar(1)),
								kApps(kConst(ReachableRec),
									kVar(8),
									kLam("x", sysCfgTy, kLam("y", sysCfgTy,
										kLam("_r", kApps(kConst(Reachable), kVar(10), kVar(1), kVar(0)),
											kernel.Arrow(kernel.App(kVar(9), kVar(2)), kernel.App(kVar(9), kVar(1)))))),
									kLam("x", sysCfgTy, kLam("hx", kernel.App(kVar(7), kVar(0)), kVar(0))),
									kLam("x", sysCfgTy, kLam("y", sysCfgTy, kLam("z", sysCfgTy,
										kLam("hxy", kApps(kConst(opsem.SysStep), kVar(11), kVar(2), kVar(1)),
											kLam("_hr", kApps(kConst(Reachable), kVar(12), kVar(2), kVar(1)),
												kLam("ih", kernel.Arrow(kernel.App(kVar(11), kVar(3)), kernel.App(kVar(11), kVar(2))),
													kLam("hx", kernel.App(kVar(12), kVar(5)),
														kernel.App(kVar(1), kApps(kVar(9), kVar(6), kVar(5), kVar(0), kVar(3)))))))))),
									kVar(5), kVar(1), kVar(0), kVar(4)),
								mkSafetyFromInv(kVar(8), kVar(2), kApps(kVar(4), kVar(2), kVar(0))),
							),
						)),
					),
				),
			),
		)))),
	); err != nil {
		return err
	}

	// 2. CSL.AdequacyInfTrace (proved strictly by Nat.rec over ValidInfTrace!)
	infTrTy := kConst(opsem.InfTraceType)
	if err := proveAndAdd(env, AdequacyInfTrace, adequacyInfTraceProp(),
		kLam("p", progTy, kLam("I", gPredTy, kLam("Inv", sysPredTy, kLam("tr", infTrTy,
			kLam("hValid", kApps(kConst(opsem.ValidInfTrace), kVar(3), kVar(0)),
				kLam("hInv0", kernel.App(kVar(2), kernel.App(kVar(1), kConst(opsem.NatZero))),
					kLam("hToHolds", kPi("c", sysCfgTy, kernel.Arrow(kernel.App(kVar(4), kVar(0)), kApps(kConst(InvHolds), kVar(5), kVar(0)))),
						kLam("hPres", kPi("c", sysCfgTy, kPi("c'", sysCfgTy, kArrows(
							kernel.App(kVar(6), kVar(1)),
							kApps(kConst(opsem.SysStep), kVar(8), kVar(1), kVar(0)),
							kernel.App(kVar(6), kVar(0)),
						))),
							kLam("n", natTy,
								kernel.Let("hInvN", kernel.App(kVar(6), kernel.App(kVar(5), kVar(0))),
									kApps(kConst(opsem.NatRec, lZero),
										kLam("k", natTy, kernel.App(kVar(7), kernel.App(kVar(6), kVar(0)))),
										kVar(3),
										kLam("k", natTy, kLam("ih", kernel.App(kVar(7), kernel.App(kVar(6), kVar(0))),
											// StepOrStutter p (tr k) (tr (succ k)) = Or (SysStep ...) (Eq ...)
											kApps(kConst(opsem.OrRec),
												kApps(kConst(opsem.SysStep), kVar(10), kernel.App(kVar(7), kVar(1)), kernel.App(kVar(7), kernel.App(kConst(opsem.NatSucc), kVar(1)))),
												kEq(sysCfgTy, kernel.App(kVar(7), kVar(1)), kernel.App(kVar(7), kernel.App(kConst(opsem.NatSucc), kVar(1)))),
												kLam("_", kOr(
													kApps(kConst(opsem.SysStep), kVar(10), kernel.App(kVar(7), kVar(1)), kernel.App(kVar(7), kernel.App(kConst(opsem.NatSucc), kVar(1)))),
													kEq(sysCfgTy, kernel.App(kVar(7), kVar(1)), kernel.App(kVar(7), kernel.App(kConst(opsem.NatSucc), kVar(1))))),
													kernel.App(kVar(9), kernel.App(kVar(8), kernel.App(kConst(opsem.NatSucc), kVar(2))))),
												kLam("hs", kApps(kConst(opsem.SysStep), kVar(10), kernel.App(kVar(7), kVar(1)), kernel.App(kVar(7), kernel.App(kConst(opsem.NatSucc), kVar(1)))),
													kApps(kVar(4), kernel.App(kVar(8), kVar(2)), kernel.App(kVar(8), kernel.App(kConst(opsem.NatSucc), kVar(2))), kVar(1), kVar(0))),
												kLam("heq", kEq(sysCfgTy, kernel.App(kVar(7), kVar(1)), kernel.App(kVar(7), kernel.App(kConst(opsem.NatSucc), kVar(1)))),
													kApps(kConst("Eq.rec", lOne, lZero),
														sysCfgTy, kernel.App(kVar(8), kVar(2)),
														kLam("x", sysCfgTy, kLam("_", kEq(sysCfgTy, kernel.App(kVar(9), kVar(3)), kVar(0)), kernel.App(kVar(11), kVar(1)))),
														kVar(1),
														kernel.App(kVar(8), kernel.App(kConst(opsem.NatSucc), kVar(2))),
														kVar(0))),
												kernel.App(kVar(6), kVar(1)),
											),
										)),
										kVar(0)),
									mkSafetyFromInv(kVar(8), kernel.App(kVar(6), kVar(1)), kApps(kVar(3), kernel.App(kVar(6), kVar(1)), kVar(0))),
								),
							),
						),
					),
				),
			),
		)))),
	); err != nil {
		return err
	}

	// 3. CSL.AdequacyModular (proved strictly by CoreGo.SysStep.rec!)
	// Lifts per-thread CSL.Hoare triples directly to InvHolds I c' (no UB, no panic, I preserved)
	// for EVERY CoreGo.SysStep p c c'!
	const (
		thSafeDef  = "CSL.ThSafe"
		cfgSafeDef = "CSL.CfgSafe"
		inSplitLem = "CSL.InSplit"
		useThLem   = "CSL.UseThSafe"
	)
	thSafeBody := kLam("p", progTy, kLam("I", gPredTy, kLam("g", gTy, kLam("th", thTy,
		kApps(kConst(opsem.ThreadStateRec, lOne),
			kLam("_", thTy, tProp),
			kLam("_tid", natTy, kLam("s", stmtTy, kLam("_l", locTy,
				kExists(assnTy, kLam("P", assnTy,
					kExists(assnTy, kLam("Q", assnTy,
						kExists(maskTy, kLam("m", maskTy,
							kAnd(
								kApps(kVar(2), kShift(kVar(1), 6), kVar(0)),
								kApps(kConst(Hoare), kShift(kVar(3), 6), kShift(kVar(2), 6), kVar(2), kVar(4), kVar(1)),
							),
						)),
					)),
				)),
			))),
			kVar(0))))))
	if err := env.AddDef(thSafeDef, kArrows(progTy, gPredTy, gTy, thTy, tProp), thSafeBody, nil); err != nil {
		return err
	}
	thSafe := func(p, I, g, th kernel.Term) kernel.Term {
		return kApps(kConst(thSafeDef), p, I, g, th)
	}
	allInType := func(p, I, ts, g kernel.Term) kernel.Term {
		return kPi("th", thTy, kernel.Arrow(kApps(kConst(opsem.ListIn), thTy, kVar(0), kShift(ts, 1)), thSafe(kShift(p, 1), kShift(I, 1), kShift(g, 1), kVar(0))))
	}
	cfgSafeBody := kLam("p", progTy, kLam("I", gPredTy, kLam("c", sysCfgTy,
		kApps(kConst(opsem.SysConfigRec, lOne),
			kLam("_", sysCfgTy, tProp),
			kLam("st", sysTy,
				kApps(kConst(opsem.SysStateRec, lOne),
					kLam("_", sysTy, tProp),
					kLam("ts", kList(thTy), kLam("g", gTy,
						kAnd(
							kernel.App(kVar(4), kVar(0)),
							allInType(kVar(5), kVar(4), kVar(1), kVar(0)),
						))),
					kVar(0))),
			kConst(opsem.FalseType),
			kLam("g", gTy, kernel.App(kVar(2), kVar(0))),
			kLam("_pv", valTy, kLam("_g", gTy, kConst(opsem.FalseType))),
			kVar(0)))))
	if err := env.AddDef(cfgSafeDef, kArrows(progTy, gPredTy, sysCfgTy, tProp), cfgSafeBody, nil); err != nil {
		return err
	}
	cfgSafe := func(p, I, c kernel.Term) kernel.Term {
		return kApps(kConst(cfgSafeDef), p, I, c)
	}
	sysRun := func(ts, g kernel.Term) kernel.Term {
		return kernel.App(kConst(opsem.SysConfigRunning), kApps(kConst(opsem.SysStateMk), ts, g))
	}
	split := func(before, th, after kernel.Term) kernel.Term {
		return kApps(kConst(opsem.ListAppend), thTy, before, kCons(thTy, th, after))
	}
	mkTh := func(tid, s, l kernel.Term) kernel.Term {
		return kApps(kConst(opsem.ThreadStateMk), tid, s, l)
	}
	// CSL.InSplit : ∀ before th after, List.In th (before ++ th :: after)
	inSplitProp := kPi("before", kList(thTy), kPi("th", thTy, kPi("after", kList(thTy),
		kApps(kConst(opsem.ListIn), thTy, kVar(1), split(kVar(2), kVar(1), kVar(0))))))
	inSplitProof := kLam("before", kList(thTy), kLam("th", thTy, kLam("after", kList(thTy),
		kApps(kConst(opsem.ListRec, lZero), thTy,
			kLam("bs", kList(thTy), kApps(kConst(opsem.ListIn), thTy, kVar(2), split(kVar(0), kVar(2), kVar(1)))),
			kApps(kConst(opsem.ListInHere), thTy, kVar(1), kVar(0)),
			kLam("hd", thTy, kLam("tl", kList(thTy),
				kLam("ih", kApps(kConst(opsem.ListIn), thTy, kVar(3), split(kVar(0), kVar(3), kVar(2))),
					kApps(kConst(opsem.ListInThere), thTy, kVar(4), kVar(2), split(kVar(1), kVar(4), kVar(3)), kVar(0))))),
			kVar(2)))))
	if err := proveAndAdd(env, inSplitLem, inSplitProp, inSplitProof); err != nil {
		return err
	}
	inSplit := func(before, th, after kernel.Term) kernel.Term {
		return kApps(kConst(inSplitLem), before, th, after)
	}
	// CSL.UseThSafe : ∀ p I tid s l g cNext, I g -> Step p tid (running s l g) cNext -> ThSafe p I g (mk tid s l) -> cfgNextSafe I cNext
	cfgNextSafe := func(I, cNext kernel.Term) kernel.Term {
		return kApps(kConst(opsem.ConfigType+".rec", lOne),
			kLam("_", cfgTy, tProp),
			kLam("_s", stmtTy, kLam("_l", locTy, kLam("g'", gTy, kernel.App(kShift(I, 3), kVar(0))))),
			kConst(opsem.FalseType),
			kLam("_rv", valTy, kLam("g'", gTy, kernel.App(kShift(I, 2), kVar(0)))),
			kLam("_pv", valTy, kLam("_g'", gTy, kConst(opsem.FalseType))),
			cNext)
	}
	useThProp := kPi("p", progTy, kPi("I", gPredTy, kPi("tid", natTy, kPi("s", stmtTy, kPi("l", locTy, kPi("g", gTy, kPi("cNext", cfgTy,
		kArrows(
			kernel.App(kVar(5), kVar(1)),
			kApps(kConst(opsem.Step), kVar(6), kVar(4), kApps(kConst(opsem.ConfigRunning), kVar(3), kVar(2), kVar(1)), kVar(0)),
			thSafe(kVar(6), kVar(5), kVar(1), mkTh(kVar(4), kVar(3), kVar(2))),
			cfgNextSafe(kVar(5), kVar(0)),
		))))))))
	useThProof := kLam("p", progTy, kLam("I", gPredTy, kLam("tid", natTy, kLam("s", stmtTy, kLam("l", locTy, kLam("g", gTy, kLam("cNext", cfgTy,
		kLam("hIg", kernel.App(kVar(5), kVar(1)),
			kLam("hStep", kApps(kConst(opsem.Step), kVar(7), kVar(5), kApps(kConst(opsem.ConfigRunning), kVar(4), kVar(3), kVar(2)), kVar(1)),
				kLam("hSafe", thSafe(kVar(8), kVar(7), kVar(3), mkTh(kVar(6), kVar(5), kVar(4))),
					// 0=hSafe, 1=hStep, 2=hIg, 3=cNext, 4=g, 5=l, 6=s, 7=tid, 8=I, 9=p
					func() kernel.Term {
						target := cfgNextSafe(kVar(8), kVar(3))
						pPred := kLam("P", assnTy, kExists(assnTy, kLam("Q", assnTy, kExists(maskTy, kLam("m", maskTy,
							kAnd(kApps(kVar(2), kVar(7), kVar(0)),
								kApps(kConst(Hoare), kVar(12), kVar(11), kVar(2), kVar(9), kVar(1))))))))
						qPredAt := func(sh, idxP int) kernel.Term {
							return kLam("Q", assnTy, kExists(maskTy, kLam("m", maskTy,
								kAnd(kApps(kVar(idxP+2), kVar(4+sh+2), kVar(0)),
									kApps(kConst(Hoare), kVar(9+sh+2), kVar(8+sh+2), kVar(idxP+2), kVar(6+sh+2), kVar(1))))))
						}
						mPredAt := func(sh, idxP, idxQ int) kernel.Term {
							return kLam("m", maskTy,
								kAnd(kApps(kVar(idxP), kVar(4+sh+1), kVar(0)),
									kApps(kConst(Hoare), kVar(9+sh+1), kVar(8+sh+1), kVar(idxP), kVar(6+sh+1), kVar(idxQ))))
						}
						mBody := kLam("m", maskTy, kLam("hPair",
							kAnd(kApps(kVar(4), kVar(9), kVar(0)),
								kApps(kConst(Hoare), kVar(14), kVar(13), kVar(4), kVar(11), kVar(2))),
							func() kernel.Term {
								// +6: 0=hPair, 1=m, 2=hQex, 3=Q, 4=hPex, 5=P, 6=hSafe, 7=hStep, 8=hIg, 9=cNext, 10=g, 11=l, 12=s, 13=tid, 14=I, 15=p
								hPm := kAndLeft(kApps(kVar(5), kVar(10), kVar(1)),
									kApps(kConst(Hoare), kVar(15), kVar(14), kVar(5), kVar(12), kVar(3)), kVar(0))
								hH := kAndRight(kApps(kVar(5), kVar(10), kVar(1)),
									kApps(kConst(Hoare), kVar(15), kVar(14), kVar(5), kVar(12), kVar(3)), kVar(0))
								hok := kApps(hH, kVar(13), kVar(11), kVar(10), kVar(1), kVar(8), hPm, kVar(9), kVar(7))
								return kApps(kConst(opsem.ConfigType+".rec", lZero),
									kLam("c", cfgTy, kernel.Arrow(kApps(kConst(CfgStepOK), kVar(15), kVar(4), kVar(0)), cfgNextSafe(kVar(15), kVar(0)))),
									kLam("s'", stmtTy, kLam("_l'", locTy, kLam("g'", gTy,
										kLam("hk", kAnd(kernel.App(kVar(17), kVar(0)),
											kernel.Arrow(kEq(stmtTy, kVar(2), kConst(opsem.StmtSkip)),
												kExists(maskTy, kLam("m'", maskTy, kApps(kVar(7), kVar(1), kVar(0)))))),
											kAndLeft(kernel.App(kVar(18), kVar(1)),
												kernel.Arrow(kEq(stmtTy, kVar(3), kConst(opsem.StmtSkip)),
													kExists(maskTy, kLam("m'", maskTy, kApps(kVar(8), kVar(2), kVar(0))))),
												kVar(0)))))),
									kLam("hf", kConst(opsem.FalseType), kVar(0)),
									kLam("_rv", valTy, kLam("g'", gTy,
										kLam("hk", kAnd(kernel.App(kVar(16), kVar(0)),
											kExists(maskTy, kLam("m'", maskTy, kApps(kVar(6), kVar(1), kVar(0))))),
											kAndLeft(kernel.App(kVar(17), kVar(1)),
												kExists(maskTy, kLam("m'", maskTy, kApps(kVar(7), kVar(2), kVar(0)))),
												kVar(0))))),
									kLam("_pv", valTy, kLam("_g'", gTy, kLam("hf", kConst(opsem.FalseType), kVar(0)))),
									kVar(9), hok)
							}()))
						qBody := kLam("Q", assnTy, kLam("hQex", kExists(maskTy, mPredAt(3, 3, 1)),
							kExistsRec(maskTy, mPredAt(4, 4, 2), kShift(target, 4), mBody, kVar(0))))
						pBody := kLam("P", assnTy, kLam("hPex", kExists(assnTy, qPredAt(1, 0)),
							kExistsRec(assnTy, qPredAt(2, 1), kShift(target, 2), qBody, kVar(0))))
						return kExistsRec(assnTy, pPred, target, pBody, kVar(0))
					}(),
				),
			),
		),
	)))))))
	if err := proveAndAdd(env, useThLem, useThProp, useThProof); err != nil {
		return err
	}
	useThSafe := func(p, I, tid, s, l, g, cNext, hIg, hStep, hSafe kernel.Term) kernel.Term {
		return kApps(kConst(useThLem), p, I, tid, s, l, g, cNext, hIg, hStep, hSafe)
	}

	// Build SysStep.rec proof of AdequacyModular!
	muMapTy := kList(kProd(natTy, kConst(opsem.MutexStateType)))
	chMapTy := kList(kProd(natTy, kConst(opsem.ChanStateType)))
	vcMapTy := kList(kProd(natTy, vcTy))
	accListTy := kList(kConst(opsem.AccessType))
	valListTy := kList(valTy)
	mkG := func(h, ms, cs, av, ps, na, obs kernel.Term) kernel.Term {
		return kApps(kConst(opsem.GlobalStateMk), h, ms, cs, av, ps, na, obs)
	}
	invPendTy := func(I kernel.Term) kernel.Term {
		return kPi("gh", heapTy, kPi("ms", muMapTy, kPi("cs", chMapTy, kPi("av", vcMapTy,
			kPi("ps", accListTy, kPi("ps'", accListTy, kPi("na", natTy, kPi("obs", valListTy,
				kernel.Arrow(
					kernel.App(kShift(I, 8), mkG(kVar(7), kVar(6), kVar(5), kVar(4), kVar(3), kVar(1), kVar(0))),
					kernel.App(kShift(I, 8), mkG(kVar(7), kVar(6), kVar(5), kVar(4), kVar(2), kVar(1), kVar(0))),
				)))))))))
	}
	const spawnDRFDef = "CSL.SpawnDRF"
	spawnDRFBody := kLam("c", sysCfgTy,
		kApps(kConst(opsem.SysConfigRec, lOne),
			kLam("_", sysCfgTy, tProp),
			kLam("st", sysTy,
				kApps(kConst(opsem.SysStateRec, lOne),
					kLam("_", sysTy, tProp),
					kLam("ts", kList(thTy), kLam("g", gTy,
						kPi("tid", natTy, kPi("s", stmtTy, kPi("l", locTy, kPi("s'", stmtTy, kPi("fid", natTy, kPi("argEs", kList(exprTy),
							kArrows(
								kApps(kConst(opsem.ListIn), thTy, mkTh(kVar(5), kVar(4), kVar(3)), kVar(7)),
								kApps(kConst(opsem.GoMatch), kVar(4), kVar(1), kVar(0), kVar(2)),
								kNot(kApps(kConst(opsem.HasExprListGlobalRace), kernel.App(kConst(opsem.GlobalPending), kVar(6)), kernel.App(kConst(opsem.LocalVC), kVar(3)), kVar(5), kVar(0))),
							))))))))),
					kVar(0))),
			kConst(opsem.TrueType),
			kLam("_g", gTy, kConst(opsem.TrueType)),
			kLam("_pv", valTy, kLam("_g", gTy, kConst(opsem.TrueType))),
			kVar(0)))
	if err := env.AddDef(spawnDRFDef, kernel.Arrow(sysCfgTy, tProp), spawnDRFBody, nil); err != nil {
		return err
	}
	spawnDRF := func(c kernel.Term) kernel.Term {
		return kernel.App(kConst(spawnDRFDef), c)
	}
	motive := kLam("p", progTy, kLam("c", sysCfgTy, kLam("c'", sysCfgTy,
		kLam("_hs", kApps(kConst(opsem.SysStep), kVar(2), kVar(1), kVar(0)),
			kPi("I", gPredTy, kArrows(
				cfgSafe(kVar(4), kVar(0), kVar(3)),
				invPendTy(kVar(0)),
				spawnDRF(kVar(3)),
				kApps(kConst(InvHolds), kVar(0), kVar(2)),
			))),
	)))
	sysCtors := []kernel.Term{
		// 0 SysStepThread
		lamForall([]bnd{
			{"p", progTy}, {"before", kList(thTy)}, {"after", kList(thTy)},
			{"tid", natTy}, {"s", stmtTy}, {"s'", stmtTy}, {"l", locTy}, {"l'", locTy}, {"g", gTy}, {"g'", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.Step), v("p"), v("tid"), kApps(kConst(opsem.ConfigRunning), v("s"), v("l"), v("g")), kApps(kConst(opsem.ConfigRunning), v("s'"), v("l'"), v("g'"))),
			}
		}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
			ts := split(v("before"), mkTh(v("tid"), v("s"), v("l")), v("after"))
			return kLam("I", gPredTy, kLam("hcs", kAnd(kernel.App(kVar(0), kShift(v("g"), 1)), allInType(kShift(v("p"), 1), kVar(0), kShift(ts, 1), kShift(v("g"), 1))),
				kLam("_hp", invPendTy(kVar(1)),
					kLam("_hsd", spawnDRF(sysRun(kShift(ts, 3), kShift(v("g"), 3))),
						func() kernel.Term {
							sh := 4
							hIg := kAndLeft(kernel.App(kVar(3), kShift(v("g"), sh)), allInType(kShift(v("p"), sh), kVar(3), kShift(ts, sh), kShift(v("g"), sh)), kVar(2))
							hAll := kAndRight(kernel.App(kVar(3), kShift(v("g"), sh)), allInType(kShift(v("p"), sh), kVar(3), kShift(ts, sh), kShift(v("g"), sh)), kVar(2))
							th := mkTh(kShift(v("tid"), sh), kShift(v("s"), sh), kShift(v("l"), sh))
							hTh := kApps(hAll, th, inSplit(kShift(v("before"), sh), th, kShift(v("after"), sh)))
							cNext := kApps(kConst(opsem.ConfigRunning), kShift(v("s'"), sh), kShift(v("l'"), sh), kShift(v("g'"), sh))
							return useThSafe(kShift(v("p"), sh), kVar(3), kShift(v("tid"), sh), kShift(v("s"), sh), kShift(v("l"), sh), kShift(v("g"), sh), cNext, hIg, kShift(p(0), sh), hTh)
						}()))))
		}),
		// 1 SysStepUB
		lamForall([]bnd{
			{"p", progTy}, {"before", kList(thTy)}, {"after", kList(thTy)},
			{"tid", natTy}, {"s", stmtTy}, {"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.Step), v("p"), v("tid"), kApps(kConst(opsem.ConfigRunning), v("s"), v("l"), v("g")), kConst(opsem.ConfigUB)),
			}
		}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
			ts := split(v("before"), mkTh(v("tid"), v("s"), v("l")), v("after"))
			return kLam("I", gPredTy, kLam("hcs", kAnd(kernel.App(kVar(0), kShift(v("g"), 1)), allInType(kShift(v("p"), 1), kVar(0), kShift(ts, 1), kShift(v("g"), 1))),
				kLam("_hp", invPendTy(kVar(1)),
					kLam("_hsd", spawnDRF(sysRun(kShift(ts, 3), kShift(v("g"), 3))),
						func() kernel.Term {
							sh := 4
							hIg := kAndLeft(kernel.App(kVar(3), kShift(v("g"), sh)), allInType(kShift(v("p"), sh), kVar(3), kShift(ts, sh), kShift(v("g"), sh)), kVar(2))
							hAll := kAndRight(kernel.App(kVar(3), kShift(v("g"), sh)), allInType(kShift(v("p"), sh), kVar(3), kShift(ts, sh), kShift(v("g"), sh)), kVar(2))
							th := mkTh(kShift(v("tid"), sh), kShift(v("s"), sh), kShift(v("l"), sh))
							hTh := kApps(hAll, th, inSplit(kShift(v("before"), sh), th, kShift(v("after"), sh)))
							return useThSafe(kShift(v("p"), sh), kVar(3), kShift(v("tid"), sh), kShift(v("s"), sh), kShift(v("l"), sh), kShift(v("g"), sh), kConst(opsem.ConfigUB), hIg, kShift(p(0), sh), hTh)
						}()))))
		}),
		// 2 SysStepRendezvous (g unchanged!)
		lamForall([]bnd{
			{"p", progTy}, {"t1", natTy}, {"s1", stmtTy}, {"s1'", stmtTy}, {"chE1", exprTy}, {"vE", exprTy},
			{"lh1", heapTy}, {"ds1", deferListTy}, {"pan1", panicTy}, {"vc1", vcTy}, {"fs1", frameListTy},
			{"t2", natTy}, {"s2", stmtTy}, {"s2'", stmtTy}, {"chE2", exprTy}, {"dst", natTy},
			{"lh2", heapTy}, {"lh2'", heapTy}, {"ds2", deferListTy}, {"pan2", panicTy}, {"vc2", vcTy}, {"fs2", frameListTy},
			{"addr", natTy}, {"val", valTy}, {"closeVC", vcTy}, {"rest", kList(thTy)}, {"g", gTy},
			{"vc1t", vcTy}, {"vc2t", vcTy}, {"syncVC", vcTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			chTy := kConst(opsem.ChanStateType)
			chEntryTy := kProd(valTy, vcTy)
			return []kernel.Term{
				kApps(kConst(opsem.SendMatch), v("s1"), v("chE1"), v("vE"), v("s1'")),
				kApps(kConst(opsem.RecvMatch), v("s2"), v("chE2"), v("dst"), v("s2'")),
				kApps(kConst(opsem.NotTidEq), v("t1"), v("t2"), kConst(opsem.BoolTrue)),
				kApps(kConst(opsem.EvalEq), v("lh1"), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("chE1"), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
				kApps(kConst(opsem.EvalEq), v("lh2"), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("chE2"), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
				kApps(kConst(opsem.EvalEq), v("lh1"), kernel.App(kConst(opsem.GlobalHeap), v("g")), v("vE"), kSome(valTy, v("val"))),
				kApps(kConst(opsem.ChanLookupEq), kernel.App(kConst(opsem.GlobalChans), v("g")), v("addr"), kSome(chTy, kApps(kConst(opsem.ChanStateMk), kConst(opsem.NatZero), kConst(opsem.BoolFalse), kNil(chEntryTy), v("closeVC")))),
				kApps(kConst(opsem.HeapWriteEq), v("lh2"), v("dst"), v("val"), v("lh2'")),
				kApps(kConst(opsem.VCTickEq), v("vc1"), v("t1"), v("vc1t")),
				kApps(kConst(opsem.VCTickEq), v("vc2"), v("t2"), v("vc2t")),
				kApps(kConst(opsem.VCJoinEq), v("vc1t"), v("vc2t"), v("syncVC")),
			}
		}, func(v func(string) kernel.Term, _ func(int) kernel.Term) kernel.Term {
			th1 := mkTh(v("t1"), v("s1"), kApps(kConst(opsem.LocalStateMk), v("lh1"), v("ds1"), v("pan1"), v("vc1"), v("fs1")))
			th2 := mkTh(v("t2"), v("s2"), kApps(kConst(opsem.LocalStateMk), v("lh2"), v("ds2"), v("pan2"), v("vc2"), v("fs2")))
			ts := kCons(thTy, th1, kCons(thTy, th2, v("rest")))
			return kLam("I", gPredTy, kLam("hcs", kAnd(kernel.App(kVar(0), kShift(v("g"), 1)), allInType(kShift(v("p"), 1), kVar(0), kShift(ts, 1), kShift(v("g"), 1))),
				kLam("_hp", invPendTy(kVar(1)),
					kLam("_hsd", spawnDRF(sysRun(kShift(ts, 3), kShift(v("g"), 3))),
						kAndLeft(kernel.App(kVar(3), kShift(v("g"), 4)), allInType(kShift(v("p"), 4), kVar(3), kShift(ts, 4), kShift(v("g"), 4)), kVar(2))))))
		}),
		// 3 SysStepSpawn (only pending changes ps -> ps'; preserved by hPend!)
		lamForall([]bnd{
			{"p", progTy}, {"before", kList(thTy)}, {"after", kList(thTy)},
			{"tid", natTy}, {"newTid", natTy}, {"funcId", natTy}, {"argEs", kList(exprTy)}, {"argVs", kList(valTy)},
			{"fn", kConst(opsem.FuncType)}, {"newH", heapTy},
			{"s", stmtTy}, {"s'", stmtTy},
			{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"childVC", vcTy}, {"fs", frameListTy},
			{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			parent := mkTh(v("tid"), v("s"), kApps(kConst(opsem.LocalStateMk), v("lh"), v("ds"), v("pan"), v("vc"), v("fs")))
			allBefore := split(v("before"), parent, v("after"))
			return []kernel.Term{
				kApps(kConst(opsem.GoMatch), v("s"), v("funcId"), v("argEs"), v("s'")),
				kApps(kConst(opsem.FuncLookupEq), v("p"), v("funcId"), kSome(kConst(opsem.FuncType), v("fn"))),
				kApps(kConst(opsem.EvalListEq), v("lh"), v("gh"), v("argEs"), kSome(kList(valTy), v("argVs"))),
				kApps(kConst(opsem.TidInEq), v("newTid"), allBefore, kConst(opsem.BoolFalse)),
				kApps(kConst(opsem.BindParamsEq), kNil(kProd(natTy, valTy)), kernel.App(kConst(opsem.FuncParams), v("fn")), v("argVs"), v("newH")),
				kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
				kApps(kConst(opsem.NoExprListGlobalRace), v("ps"), v("vc'"), v("tid"), v("argEs"), v("ps'")),
				kApps(kConst(opsem.VCTickEq), v("vc'"), v("newTid"), v("childVC")),
			}
		}, func(v func(string) kernel.Term, _ func(int) kernel.Term) kernel.Term {
			g := mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
			parent := mkTh(v("tid"), v("s"), kApps(kConst(opsem.LocalStateMk), v("lh"), v("ds"), v("pan"), v("vc"), v("fs")))
			ts := split(v("before"), parent, v("after"))
			return kLam("I", gPredTy, kLam("hcs", kAnd(kernel.App(kVar(0), kShift(g, 1)), allInType(kShift(v("p"), 1), kVar(0), kShift(ts, 1), kShift(g, 1))),
				kLam("hp", invPendTy(kVar(1)),
					kLam("_hsd", spawnDRF(sysRun(kShift(ts, 3), kShift(g, 3))),
						func() kernel.Term {
							sh := 4
							hIg := kAndLeft(kernel.App(kVar(3), kShift(g, sh)), allInType(kShift(v("p"), sh), kVar(3), kShift(ts, sh), kShift(g, sh)), kVar(2))
							return kApps(kVar(1),
								kShift(v("gh"), sh), kShift(v("ms"), sh), kShift(v("cs"), sh), kShift(v("av"), sh),
								kShift(v("ps"), sh), kShift(v("ps'"), sh), kShift(v("na"), sh), kShift(v("obs"), sh),
								hIg)
						}()))))
		}),
		// 4 SysStepSpawnRace (ruled out by hSpawnDRF!)
		lamForall([]bnd{
			{"p", progTy}, {"before", kList(thTy)}, {"after", kList(thTy)},
			{"tid", natTy}, {"s", stmtTy}, {"s'", stmtTy}, {"funcId", natTy}, {"argEs", kList(exprTy)},
			{"l", locTy}, {"g", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.GoMatch), v("s"), v("funcId"), v("argEs"), v("s'")),
				kApps(kConst(opsem.HasExprListGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("argEs")),
			}
		}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
			th := mkTh(v("tid"), v("s"), v("l"))
			ts := split(v("before"), th, v("after"))
			return kLam("I", gPredTy, kLam("hcs", kAnd(kernel.App(kVar(0), kShift(v("g"), 1)), allInType(kShift(v("p"), 1), kVar(0), kShift(ts, 1), kShift(v("g"), 1))),
				kLam("_hp", invPendTy(kVar(1)),
					kLam("hsd", spawnDRF(sysRun(kShift(ts, 3), kShift(v("g"), 3))),
						func() kernel.Term {
							sh := 4
							return kApps(kVar(0),
								kShift(v("tid"), sh), kShift(v("s"), sh), kShift(v("l"), sh),
								kShift(v("s'"), sh), kShift(v("funcId"), sh), kShift(v("argEs"), sh),
								inSplit(kShift(v("before"), sh), kShift(th, sh), kShift(v("after"), sh)),
								kShift(p(0), sh), kShift(p(1), sh))
						}()))))
		}),
		// 5 SysStepDoneSkip (g unchanged!)
		lamForall([]bnd{
			{"p", progTy}, {"before", kList(thTy)}, {"after", kList(thTy)},
			{"tid", natTy}, {"lh", heapTy}, {"vc", vcTy}, {"g", gTy},
		}, func(_ func(string) kernel.Term) []kernel.Term { return nil },
			func(v func(string) kernel.Term, _ func(int) kernel.Term) kernel.Term {
				ts := split(v("before"), mkTh(v("tid"), kConst(opsem.StmtSkip), kApps(kConst(opsem.LocalStateMk), v("lh"), kNil(kConst(opsem.DeferFrameType)), kConst(opsem.PanicNone), v("vc"), kNil(frameTy))), v("after"))
				return kLam("I", gPredTy, kLam("hcs", kAnd(kernel.App(kVar(0), kShift(v("g"), 1)), allInType(kShift(v("p"), 1), kVar(0), kShift(ts, 1), kShift(v("g"), 1))),
					kLam("_hp", invPendTy(kVar(1)),
						kLam("_hsd", spawnDRF(sysRun(kShift(ts, 3), kShift(v("g"), 3))),
							kAndLeft(kernel.App(kVar(3), kShift(v("g"), 4)), allInType(kShift(v("p"), 4), kVar(3), kShift(ts, 4), kShift(v("g"), 4)), kVar(2))))))
			}),
		// 6 SysStepDoneReturned
		lamForall([]bnd{
			{"p", progTy}, {"before", kList(thTy)}, {"after", kList(thTy)},
			{"tid", natTy}, {"s", stmtTy}, {"l", locTy}, {"rv", valTy}, {"g", gTy}, {"g'", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.Step), v("p"), v("tid"), kApps(kConst(opsem.ConfigRunning), v("s"), v("l"), v("g")), kApps(kConst(opsem.ConfigReturned), v("rv"), v("g'"))),
			}
		}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
			ts := split(v("before"), mkTh(v("tid"), v("s"), v("l")), v("after"))
			return kLam("I", gPredTy, kLam("hcs", kAnd(kernel.App(kVar(0), kShift(v("g"), 1)), allInType(kShift(v("p"), 1), kVar(0), kShift(ts, 1), kShift(v("g"), 1))),
				kLam("_hp", invPendTy(kVar(1)),
					kLam("_hsd", spawnDRF(sysRun(kShift(ts, 3), kShift(v("g"), 3))),
						func() kernel.Term {
							sh := 4
							hIg := kAndLeft(kernel.App(kVar(3), kShift(v("g"), sh)), allInType(kShift(v("p"), sh), kVar(3), kShift(ts, sh), kShift(v("g"), sh)), kVar(2))
							hAll := kAndRight(kernel.App(kVar(3), kShift(v("g"), sh)), allInType(kShift(v("p"), sh), kVar(3), kShift(ts, sh), kShift(v("g"), sh)), kVar(2))
							th := mkTh(kShift(v("tid"), sh), kShift(v("s"), sh), kShift(v("l"), sh))
							hTh := kApps(hAll, th, inSplit(kShift(v("before"), sh), th, kShift(v("after"), sh)))
							cNext := kApps(kConst(opsem.ConfigReturned), kShift(v("rv"), sh), kShift(v("g'"), sh))
							return useThSafe(kShift(v("p"), sh), kVar(3), kShift(v("tid"), sh), kShift(v("s"), sh), kShift(v("l"), sh), kShift(v("g"), sh), cNext, hIg, kShift(p(0), sh), hTh)
						}()))))
		}),
		// 7 SysStepPanicked
		lamForall([]bnd{
			{"p", progTy}, {"before", kList(thTy)}, {"after", kList(thTy)},
			{"tid", natTy}, {"s", stmtTy}, {"l", locTy}, {"pv", valTy}, {"g", gTy}, {"g'", gTy},
		}, func(v func(string) kernel.Term) []kernel.Term {
			return []kernel.Term{
				kApps(kConst(opsem.Step), v("p"), v("tid"), kApps(kConst(opsem.ConfigRunning), v("s"), v("l"), v("g")), kApps(kConst(opsem.ConfigPanicked), v("pv"), v("g'"))),
			}
		}, func(v func(string) kernel.Term, p func(int) kernel.Term) kernel.Term {
			ts := split(v("before"), mkTh(v("tid"), v("s"), v("l")), v("after"))
			return kLam("I", gPredTy, kLam("hcs", kAnd(kernel.App(kVar(0), kShift(v("g"), 1)), allInType(kShift(v("p"), 1), kVar(0), kShift(ts, 1), kShift(v("g"), 1))),
				kLam("_hp", invPendTy(kVar(1)),
					kLam("_hsd", spawnDRF(sysRun(kShift(ts, 3), kShift(v("g"), 3))),
						func() kernel.Term {
							sh := 4
							hIg := kAndLeft(kernel.App(kVar(3), kShift(v("g"), sh)), allInType(kShift(v("p"), sh), kVar(3), kShift(ts, sh), kShift(v("g"), sh)), kVar(2))
							hAll := kAndRight(kernel.App(kVar(3), kShift(v("g"), sh)), allInType(kShift(v("p"), sh), kVar(3), kShift(ts, sh), kShift(v("g"), sh)), kVar(2))
							th := mkTh(kShift(v("tid"), sh), kShift(v("s"), sh), kShift(v("l"), sh))
							hTh := kApps(hAll, th, inSplit(kShift(v("before"), sh), th, kShift(v("after"), sh)))
							cNext := kApps(kConst(opsem.ConfigPanicked), kShift(v("pv"), sh), kShift(v("g'"), sh))
							return useThSafe(kShift(v("p"), sh), kVar(3), kShift(v("tid"), sh), kShift(v("s"), sh), kShift(v("l"), sh), kShift(v("g"), sh), cNext, hIg, kShift(p(0), sh), hTh)
						}()))))
		}),
		// 8 SysStepTerminate (g unchanged!)
		lamForall([]bnd{{"p", progTy}, {"g", gTy}},
			func(_ func(string) kernel.Term) []kernel.Term { return nil },
			func(v func(string) kernel.Term, _ func(int) kernel.Term) kernel.Term {
				ts := kNil(thTy)
				return kLam("I", gPredTy, kLam("hcs", kAnd(kernel.App(kVar(0), kShift(v("g"), 1)), allInType(kShift(v("p"), 1), kVar(0), ts, kShift(v("g"), 1))),
					kLam("_hp", invPendTy(kVar(1)),
						kLam("_hsd", spawnDRF(sysRun(ts, kShift(v("g"), 3))),
							kAndLeft(kernel.App(kVar(3), kShift(v("g"), 4)), allInType(kShift(v("p"), 4), kVar(3), ts, kShift(v("g"), 4)), kVar(2))))))
			}),
	}
	modProof := kLam("p", progTy, kLam("I", gPredTy, kLam("ts", kList(thTy), kLam("g", gTy, kLam("c'", sysCfgTy,
		kLam("hIg", kernel.App(kVar(3), kVar(1)),
			kLam("hAll", allInType(kVar(5), kVar(4), kVar(3), kVar(2)),
				kLam("hPend", invPendTy(kVar(5)),
					kLam("hSpawnDRF", spawnDRF(sysRun(kVar(5), kVar(4))),
						kLam("hStep", kApps(kConst(opsem.SysStep), kVar(8), sysRun(kVar(6), kVar(5)), kVar(4)),
							// 0=hStep, 1=hSpawnDRF, 2=hPend, 3=hAll, 4=hIg, 5=c', 6=g, 7=ts, 8=I, 9=p
							mkSafetyFromInv(kVar(8), kVar(5),
								kApps(kConst(opsem.SysStep+".rec"),
									append([]kernel.Term{motive}, append(sysCtors,
										kVar(9), sysRun(kVar(7), kVar(6)), kVar(5), kVar(0), kVar(8),
										kAndIntro(kernel.App(kVar(8), kVar(6)), allInType(kVar(9), kVar(8), kVar(7), kVar(6)), kVar(4), kVar(3)),
										kVar(2), kVar(1))...)...)),
						),
					),
				),
			),
		),
	)))))
	return proveAndAdd(env, AdequacyModular, adequacyModularProp(), modProof)
}

// --- Theorem statement builders ---

func ptsToExclusiveProp() kernel.Term {
	gTy := kConst(opsem.GlobalStateType)
	maskTy := kConst(MaskType)
	natTy := kConst(opsem.NatType)
	valTy := kConst(opsem.ValType)
	return kPi("g", gTy, kPi("m", maskTy, kPi("addr", natTy, kPi("v1", valTy, kPi("v2", valTy,
		kNot(kApps(kConst(Sep), kApps(kConst(PtsTo), kVar(2), kVar(1)), kApps(kConst(PtsTo), kVar(2), kVar(0)), kVar(4), kVar(3))),
	)))))
}

func sepCommProp() kernel.Term {
	assnTy := kConst(AssertionType)
	gTy := kConst(opsem.GlobalStateType)
	maskTy := kConst(MaskType)
	return kPi("P", assnTy, kPi("Q", assnTy, kPi("g", gTy, kPi("m", maskTy,
		kernel.Arrow(
			kApps(kConst(Sep), kVar(3), kVar(2), kVar(1), kVar(0)),
			kApps(kConst(Sep), kVar(2), kVar(3), kVar(1), kVar(0)),
		),
	))))
}

func lockInvDuplicableProp() kernel.Term {
	natTy := kConst(opsem.NatType)
	assnTy := kConst(AssertionType)
	gTy := kConst(opsem.GlobalStateType)
	maskTy := kConst(MaskType)
	return kPi("mu", natTy, kPi("R", assnTy, kPi("g", gTy, kPi("m", maskTy,
		kernel.Arrow(
			kApps(kConst(LockInv), kVar(3), kVar(2), kVar(1), kVar(0)),
			kApps(kConst(Sep), kApps(kConst(LockInv), kVar(3), kVar(2)), kApps(kConst(LockInv), kVar(3), kVar(2)), kVar(1), kConst(EmptyMask)),
		),
	))))
}

func stepSoundShapeProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	natTy := kConst(opsem.NatType)
	cfgTy := kConst(opsem.ConfigType)
	return kPi("p", progTy, kPi("tid", natTy, kPi("c1", cfgTy, kPi("c2", cfgTy,
		kernel.Arrow(
			kApps(kConst(opsem.Step), kVar(3), kVar(2), kVar(1), kVar(0)),
			kApps(kConst(StepShape), kVar(2), kVar(1), kVar(0)),
		),
	))))
}

func skipNoStepProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	natTy := kConst(opsem.NatType)
	locTy := kConst(opsem.LocalStateType)
	gTy := kConst(opsem.GlobalStateType)
	cfgTy := kConst(opsem.ConfigType)
	return kPi("p", progTy, kPi("tid", natTy, kPi("l", locTy, kPi("g", gTy, kPi("c'", cfgTy,
		kNot(kApps(kConst(opsem.Step), kVar(4), kVar(3), kApps(kConst(opsem.ConfigRunning), kConst(opsem.StmtSkip), kVar(2), kVar(1)), kVar(0))),
	)))))
}

func hoareSkipProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	gPredTy := kernel.Arrow(kConst(opsem.GlobalStateType), tProp)
	assnTy := kConst(AssertionType)
	return kPi("p", progTy, kPi("I", gPredTy, kPi("P", assnTy, kPi("Q", assnTy,
		kApps(kConst(Hoare), kVar(3), kVar(2), kVar(1), kConst(opsem.StmtSkip), kVar(0)),
	))))
}

func hoareConseqProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	gTy := kConst(opsem.GlobalStateType)
	gPredTy := kernel.Arrow(gTy, tProp)
	maskTy := kConst(MaskType)
	assnTy := kConst(AssertionType)
	stmtTy := kConst(opsem.StmtType)
	// 0=s, 1=Q', 2=Q, 3=P', 4=P, 5=I, 6=p
	return kPi("p", progTy, kPi("I", gPredTy, kPi("P", assnTy, kPi("P'", assnTy, kPi("Q", assnTy, kPi("Q'", assnTy, kPi("s", stmtTy,
		kArrows(
			kPi("g", gTy, kPi("m", maskTy, kernel.Arrow(kApps(kVar(5), kVar(1), kVar(0)), kApps(kVar(6), kVar(1), kVar(0))))),
			kPi("g", gTy, kPi("m", maskTy, kernel.Arrow(kApps(kVar(4), kVar(1), kVar(0)), kApps(kVar(3), kVar(1), kVar(0))))),
			kApps(kConst(Hoare), kVar(6), kVar(5), kVar(4), kVar(0), kVar(2)),
			kApps(kConst(Hoare), kVar(6), kVar(5), kVar(3), kVar(0), kVar(1)),
		),
	)))))))
}

func hoareFrameProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	gPredTy := kernel.Arrow(kConst(opsem.GlobalStateType), tProp)
	assnTy := kConst(AssertionType)
	stmtTy := kConst(opsem.StmtType)
	// 0=s, 1=F, 2=Q, 3=P, 4=I, 5=p
	return kPi("p", progTy, kPi("I", gPredTy, kPi("P", assnTy, kPi("Q", assnTy, kPi("F", assnTy, kPi("s", stmtTy,
		kArrows(
			kApps(kConst(Hoare), kVar(5), kVar(4), kVar(3), kVar(0), kVar(2)),
			framePreservePremise(kVar(5), kVar(4), kVar(3), kVar(2), kVar(1), kVar(0)),
			kApps(kConst(Hoare), kVar(5), kVar(4), kApps(kConst(Sep), kVar(3), kVar(1)), kVar(0), kApps(kConst(Sep), kVar(2), kVar(1))),
		),
	))))))
}

func lockOkPremise(I, P, Q, muE kernel.Term) kernel.Term {
	valListTy := kList(kConst(opsem.ValType))
	frameTy := kConst(opsem.CallFrameType)
	frameListTy := kList(frameTy)
	_, _, _ = valListTy, frameTy, frameListTy
	natTy := kConst(opsem.NatType)
	valTy := kConst(opsem.ValType)
	vcTy := kConst(opsem.VClockType)
	muTy := kConst(opsem.MutexStateType)
	heapTy := kConst(opsem.HeapType)
	muMapTy := kList(kProd(natTy, muTy))
	chMapTy := kList(kProd(natTy, kConst(opsem.ChanStateType)))
	vcMapTy := kConst(opsem.VCMapType)
	accListTy := kList(kConst(opsem.AccessType))
	deferListTy := kList(kConst(opsem.DeferFrameType))
	panicTy := kConst(opsem.PanicStateType)
	maskTy := kConst(MaskType)
	bs := []bnd{
		{"tid", natTy}, {"addr", natTy}, {"relVC", vcTy},
		{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
		{"gh", heapTy}, {"ms", muMapTy}, {"ms'", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		{"m", maskTy},
	}
	n := len(bs)
	return forall(bs, func(v func(string) kernel.Term) kernel.Term {
		g := kApps(kConst(opsem.GlobalStateMk), v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
		gNext := kApps(kConst(opsem.GlobalStateMk), v("gh"), v("ms'"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
		return arrows([]kernel.Term{
			kernel.App(kShift(I, n), g),
			kApps(kShift(P, n), g, v("m")),
			kApps(kConst(opsem.EvalEq), v("lh"), v("gh"), kShift(muE, n), kSome(valTy, kernel.App(kConst(opsem.ValMutex), v("addr")))),
			kApps(kConst(opsem.MutexLookupEq), v("ms"), v("addr"), kSome(muTy, kernel.App(kConst(opsem.MutexUnlocked), v("relVC")))),
			kApps(kConst(opsem.VCJoinEq), v("vc"), v("relVC"), v("vcJ")),
			kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
			kApps(kConst(opsem.MutexWriteEq), v("ms"), v("addr"), kernel.App(kConst(opsem.MutexLocked), v("tid")), v("ms'")),
		}, kAnd(kernel.App(kShift(I, n), gNext), kExists(maskTy, kLam("m'", maskTy, kApps(kShift(Q, n+1), kShift(gNext, 1), kVar(0))))))
	})
}

func unlockOwnPremise(P, muE kernel.Term) kernel.Term {
	natTy := kConst(opsem.NatType)
	valTy := kConst(opsem.ValType)
	muTy := kConst(opsem.MutexStateType)
	locTy := kConst(opsem.LocalStateType)
	gTy := kConst(opsem.GlobalStateType)
	maskTy := kConst(MaskType)
	bs := []bnd{{"tid", natTy}, {"addr", natTy}, {"l", locTy}, {"g", gTy}, {"m", maskTy}}
	n := len(bs)
	return forall(bs, func(v func(string) kernel.Term) kernel.Term {
		return arrows([]kernel.Term{
			kApps(kShift(P, n), v("g"), v("m")),
			kApps(kConst(opsem.EvalEq), kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), kShift(muE, n), kSome(valTy, kernel.App(kConst(opsem.ValMutex), v("addr")))),
		}, kApps(kConst(opsem.MutexLookupEq), kernel.App(kConst(opsem.GlobalMutexes), v("g")), v("addr"), kSome(muTy, kernel.App(kConst(opsem.MutexLocked), v("tid")))))
	})
}

func unlockOkPremise(I, P, Q, muE kernel.Term) kernel.Term {
	valListTy := kList(kConst(opsem.ValType))
	frameTy := kConst(opsem.CallFrameType)
	frameListTy := kList(frameTy)
	_, _, _ = valListTy, frameTy, frameListTy
	natTy := kConst(opsem.NatType)
	valTy := kConst(opsem.ValType)
	vcTy := kConst(opsem.VClockType)
	muTy := kConst(opsem.MutexStateType)
	heapTy := kConst(opsem.HeapType)
	muMapTy := kList(kProd(natTy, muTy))
	chMapTy := kList(kProd(natTy, kConst(opsem.ChanStateType)))
	vcMapTy := kConst(opsem.VCMapType)
	accListTy := kList(kConst(opsem.AccessType))
	deferListTy := kList(kConst(opsem.DeferFrameType))
	panicTy := kConst(opsem.PanicStateType)
	maskTy := kConst(MaskType)
	bs := []bnd{
		{"tid", natTy}, {"addr", natTy},
		{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
		{"gh", heapTy}, {"ms", muMapTy}, {"ms'", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy},
		{"m", maskTy},
	}
	n := len(bs)
	return forall(bs, func(v func(string) kernel.Term) kernel.Term {
		g := kApps(kConst(opsem.GlobalStateMk), v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
		gNext := kApps(kConst(opsem.GlobalStateMk), v("gh"), v("ms'"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
		return arrows([]kernel.Term{
			kernel.App(kShift(I, n), g),
			kApps(kShift(P, n), g, v("m")),
			kApps(kConst(opsem.EvalEq), v("lh"), v("gh"), kShift(muE, n), kSome(valTy, kernel.App(kConst(opsem.ValMutex), v("addr")))),
			kApps(kConst(opsem.MutexLookupEq), v("ms"), v("addr"), kSome(muTy, kernel.App(kConst(opsem.MutexLocked), v("tid")))),
			kApps(kConst(opsem.VCTickEq), v("vc"), v("tid"), v("vc'")),
			kApps(kConst(opsem.MutexWriteEq), v("ms"), v("addr"), kernel.App(kConst(opsem.MutexUnlocked), v("vc'")), v("ms'")),
		}, kAnd(kernel.App(kShift(I, n), gNext), kExists(maskTy, kLam("m'", maskTy, kApps(kShift(Q, n+1), kShift(gNext, 1), kVar(0))))))
	})
}

func atomicLoadNoRacePremise(P, addr kernel.Term) kernel.Term {
	natTy := kConst(opsem.NatType)
	vcTy := kConst(opsem.VClockType)
	locTy := kConst(opsem.LocalStateType)
	gTy := kConst(opsem.GlobalStateType)
	maskTy := kConst(MaskType)
	bs := []bnd{{"tid", natTy}, {"avc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy}, {"m", maskTy}}
	n := len(bs)
	return forall(bs, func(v func(string) kernel.Term) kernel.Term {
		acc := kApps(kConst(opsem.AccessMk), v("tid"), kShift(addr, n), kConst(opsem.AccAtomicRead), v("tm"))
		return arrows([]kernel.Term{
			kApps(kShift(P, n), v("g"), v("m")),
			kApps(kConst(opsem.VCMapGetEq), kernel.App(kConst(opsem.GlobalAtomicVC), v("g")), kShift(addr, n), v("avc")),
			kApps(kConst(opsem.VCJoinEq), kernel.App(kConst(opsem.LocalVC), v("l")), v("avc"), v("vcJ")),
			kApps(kConst(opsem.VCTickEq), v("vcJ"), v("tid"), v("vc'")),
			kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
			kApps(kConst(opsem.HasRaceEq), kernel.App(kConst(opsem.GlobalPending), v("g")), v("vc'"), acc, kConst(opsem.BoolTrue)),
		}, kConst(opsem.FalseType))
	})
}

func atomicLoadOkPremise(I, P, Q, dst, addr kernel.Term) kernel.Term {
	valListTy := kList(kConst(opsem.ValType))
	frameTy := kConst(opsem.CallFrameType)
	frameListTy := kList(frameTy)
	_, _, _ = valListTy, frameTy, frameListTy
	natTy := kConst(opsem.NatType)
	valTy := kConst(opsem.ValType)
	vcTy := kConst(opsem.VClockType)
	heapTy := kConst(opsem.HeapType)
	muMapTy := kList(kProd(natTy, kConst(opsem.MutexStateType)))
	chMapTy := kList(kProd(natTy, kConst(opsem.ChanStateType)))
	vcMapTy := kConst(opsem.VCMapType)
	accTy := kConst(opsem.AccessType)
	accListTy := kList(accTy)
	deferListTy := kList(kConst(opsem.DeferFrameType))
	panicTy := kConst(opsem.PanicStateType)
	maskTy := kConst(MaskType)
	bs := []bnd{
		{"tid", natTy}, {"val", valTy},
		{"lh", heapTy}, {"lh'", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"avc", vcTy}, {"vcJ", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
		{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy}, {"m", maskTy},
	}
	n := len(bs)
	return forall(bs, func(v func(string) kernel.Term) kernel.Term {
		acc := kApps(kConst(opsem.AccessMk), v("tid"), kShift(addr, n), kConst(opsem.AccAtomicRead), v("tm"))
		g := kApps(kConst(opsem.GlobalStateMk), v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
		gNext := kApps(kConst(opsem.GlobalStateMk), v("gh"), v("ms"), v("cs"), v("av"), kCons(accTy, acc, v("ps")), v("na"), v("obs"))
		return arrows([]kernel.Term{
			kernel.App(kShift(I, n), g),
			kApps(kShift(P, n), g, v("m")),
			kApps(kConst(opsem.HeapLookupEq), v("gh"), kShift(addr, n), kSome(valTy, v("val"))),
			kApps(kConst(opsem.HeapWriteEq), v("lh"), kShift(dst, n), v("val"), v("lh'")),
		}, kAnd(kernel.App(kShift(I, n), gNext), kExists(maskTy, kLam("m'", maskTy, kApps(kShift(Q, n+1), kShift(gNext, 1), kVar(0))))))
	})
}

func atomicStoreNoRacePremise(P, addr kernel.Term) kernel.Term {
	natTy := kConst(opsem.NatType)
	vcTy := kConst(opsem.VClockType)
	locTy := kConst(opsem.LocalStateType)
	gTy := kConst(opsem.GlobalStateType)
	maskTy := kConst(MaskType)
	bs := []bnd{{"tid", natTy}, {"vc'", vcTy}, {"tm", natTy}, {"l", locTy}, {"g", gTy}, {"m", maskTy}}
	n := len(bs)
	return forall(bs, func(v func(string) kernel.Term) kernel.Term {
		acc := kApps(kConst(opsem.AccessMk), v("tid"), kShift(addr, n), kConst(opsem.AccAtomicWrite), v("tm"))
		return arrows([]kernel.Term{
			kApps(kShift(P, n), v("g"), v("m")),
			kApps(kConst(opsem.VCTickEq), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), v("vc'")),
			kApps(kConst(opsem.VCGetEq), v("vc'"), v("tid"), v("tm")),
			kApps(kConst(opsem.HasRaceEq), kernel.App(kConst(opsem.GlobalPending), v("g")), v("vc'"), acc, kConst(opsem.BoolTrue)),
		}, kConst(opsem.FalseType))
	})
}

func atomicStoreOkPremise(I, P, Q, addr, ve kernel.Term) kernel.Term {
	valListTy := kList(kConst(opsem.ValType))
	frameTy := kConst(opsem.CallFrameType)
	frameListTy := kList(frameTy)
	_, _, _ = valListTy, frameTy, frameListTy
	natTy := kConst(opsem.NatType)
	valTy := kConst(opsem.ValType)
	vcTy := kConst(opsem.VClockType)
	heapTy := kConst(opsem.HeapType)
	muMapTy := kList(kProd(natTy, kConst(opsem.MutexStateType)))
	chMapTy := kList(kProd(natTy, kConst(opsem.ChanStateType)))
	vcMapTy := kConst(opsem.VCMapType)
	accTy := kConst(opsem.AccessType)
	accListTy := kList(accTy)
	deferListTy := kList(kConst(opsem.DeferFrameType))
	panicTy := kConst(opsem.PanicStateType)
	maskTy := kConst(MaskType)
	bs := []bnd{
		{"tid", natTy}, {"val", valTy},
		{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy}, {"tm", natTy},
		{"gh", heapTy}, {"gh'", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"av", vcMapTy}, {"oldAvc", vcTy}, {"newAvc", vcTy}, {"av'", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy}, {"m", maskTy},
	}
	n := len(bs)
	return forall(bs, func(v func(string) kernel.Term) kernel.Term {
		acc := kApps(kConst(opsem.AccessMk), v("tid"), kShift(addr, n), kConst(opsem.AccAtomicWrite), v("tm"))
		g := kApps(kConst(opsem.GlobalStateMk), v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
		gNext := kApps(kConst(opsem.GlobalStateMk), v("gh'"), v("ms"), v("cs"), v("av'"), kCons(accTy, acc, v("ps")), v("na"), v("obs"))
		return arrows([]kernel.Term{
			kernel.App(kShift(I, n), g),
			kApps(kShift(P, n), g, v("m")),
			kApps(kConst(opsem.EvalEq), v("lh"), v("gh"), kShift(ve, n), kSome(valTy, v("val"))),
			kApps(kConst(opsem.HeapWriteEq), v("gh"), kShift(addr, n), v("val"), v("gh'")),
		}, kAnd(kernel.App(kShift(I, n), gNext), kExists(maskTy, kLam("m'", maskTy, kApps(kShift(Q, n+1), kShift(gNext, 1), kVar(0))))))
	})
}

func chanOpenPremise(P, chE kernel.Term) kernel.Term {
	natTy := kConst(opsem.NatType)
	valTy := kConst(opsem.ValType)
	vcTy := kConst(opsem.VClockType)
	chTy := kConst(opsem.ChanStateType)
	chEntryTy := kProd(valTy, vcTy)
	locTy := kConst(opsem.LocalStateType)
	gTy := kConst(opsem.GlobalStateType)
	maskTy := kConst(MaskType)
	bs := []bnd{{"addr", natTy}, {"cap", natTy}, {"buf", kList(chEntryTy)}, {"closeVC", vcTy}, {"l", locTy}, {"g", gTy}, {"m", maskTy}}
	n := len(bs)
	return forall(bs, func(v func(string) kernel.Term) kernel.Term {
		return arrows([]kernel.Term{
			kApps(kShift(P, n), v("g"), v("m")),
			kApps(kConst(opsem.EvalEq), kernel.App(kConst(opsem.LocalLocals), v("l")), kernel.App(kConst(opsem.GlobalHeap), v("g")), kShift(chE, n), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
			kApps(kConst(opsem.ChanLookupEq), kernel.App(kConst(opsem.GlobalChans), v("g")), v("addr"), kSome(chTy, kApps(kConst(opsem.ChanStateMk), v("cap"), kConst(opsem.BoolTrue), v("buf"), v("closeVC")))),
		}, kConst(opsem.FalseType))
	})
}

func chanSendOkPremise(I, P, Q, chE, vE kernel.Term) kernel.Term {
	valListTy := kList(kConst(opsem.ValType))
	frameTy := kConst(opsem.CallFrameType)
	frameListTy := kList(frameTy)
	_, _, _ = valListTy, frameTy, frameListTy
	natTy := kConst(opsem.NatType)
	valTy := kConst(opsem.ValType)
	vcTy := kConst(opsem.VClockType)
	chTy := kConst(opsem.ChanStateType)
	chEntryTy := kProd(valTy, vcTy)
	heapTy := kConst(opsem.HeapType)
	muMapTy := kList(kProd(natTy, kConst(opsem.MutexStateType)))
	chMapTy := kList(kProd(natTy, chTy))
	vcMapTy := kConst(opsem.VCMapType)
	accListTy := kList(kConst(opsem.AccessType))
	deferListTy := kList(kConst(opsem.DeferFrameType))
	panicTy := kConst(opsem.PanicStateType)
	maskTy := kConst(MaskType)
	bs := []bnd{
		{"tid", natTy}, {"addr", natTy}, {"val", valTy}, {"cap", natTy}, {"buf", kList(chEntryTy)}, {"closeVC", vcTy},
		{"lh", heapTy}, {"ds", deferListTy}, {"pan", panicTy}, {"vc", vcTy}, {"vc'", vcTy}, {"fs", frameListTy},
		{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"cs'", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"na", natTy}, {"obs", valListTy}, {"m", maskTy},
	}
	n := len(bs)
	return forall(bs, func(v func(string) kernel.Term) kernel.Term {
		newBuf := kApps(kConst(opsem.ListAppend), chEntryTy, v("buf"), kCons(chEntryTy, kPair(valTy, vcTy, v("val"), v("vc'")), kNil(chEntryTy)))
		g := kApps(kConst(opsem.GlobalStateMk), v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
		gNext := kApps(kConst(opsem.GlobalStateMk), v("gh"), v("ms"), v("cs'"), v("av"), v("ps"), v("na"), v("obs"))
		return arrows([]kernel.Term{
			kernel.App(kShift(I, n), g),
			kApps(kShift(P, n), g, v("m")),
			kApps(kConst(opsem.EvalEq), v("lh"), v("gh"), kShift(chE, n), kSome(valTy, kernel.App(kConst(opsem.ValChan), v("addr")))),
			kApps(kConst(opsem.EvalEq), v("lh"), v("gh"), kShift(vE, n), kSome(valTy, v("val"))),
			kApps(kConst(opsem.ChanWriteEq), v("cs"), v("addr"), kApps(kConst(opsem.ChanStateMk), v("cap"), kConst(opsem.BoolFalse), newBuf, v("closeVC")), v("cs'")),
		}, kAnd(kernel.App(kShift(I, n), gNext), kExists(maskTy, kLam("m'", maskTy, kApps(kShift(Q, n+1), kShift(gNext, 1), kVar(0))))))
	})
}

func chanRecvNoRacePremise(P, chE kernel.Term) kernel.Term {
	natTy := kConst(opsem.NatType)
	locTy := kConst(opsem.LocalStateType)
	gTy := kConst(opsem.GlobalStateType)
	maskTy := kConst(MaskType)
	bs := []bnd{{"tid", natTy}, {"l", locTy}, {"g", gTy}, {"m", maskTy}}
	n := len(bs)
	return forall(bs, func(v func(string) kernel.Term) kernel.Term {
		return arrows([]kernel.Term{
			kApps(kShift(P, n), v("g"), v("m")),
			kApps(kConst(opsem.HasExprGlobalRace), kernel.App(kConst(opsem.GlobalPending), v("g")), kernel.App(kConst(opsem.LocalVC), v("l")), v("tid"), kernel.App(kConst(opsem.ExprRecv), kShift(chE, n))),
		}, kConst(opsem.FalseType))
	})
}

func chanRecvOkPremise(I, P, Q, chE, dst kernel.Term) kernel.Term {
	valListTy := kList(kConst(opsem.ValType))
	frameTy := kConst(opsem.CallFrameType)
	frameListTy := kList(frameTy)
	_, _, _ = valListTy, frameTy, frameListTy
	natTy := kConst(opsem.NatType)
	boolTy := kConst(opsem.BoolType)
	valTy := kConst(opsem.ValType)
	vcTy := kConst(opsem.VClockType)
	chTy := kConst(opsem.ChanStateType)
	_ = kProd(valTy, vcTy)
	heapTy := kConst(opsem.HeapType)
	muMapTy := kList(kProd(natTy, kConst(opsem.MutexStateType)))
	chMapTy := kList(kProd(natTy, chTy))
	vcMapTy := kConst(opsem.VCMapType)
	accListTy := kList(kConst(opsem.AccessType))
	maskTy := kConst(MaskType)
	_ = boolTy
	_ = chE
	_ = kProd(valTy, vcTy)
	_ = dst
	bs := []bnd{
		{"gh", heapTy}, {"ms", muMapTy}, {"cs", chMapTy}, {"cs'", chMapTy}, {"av", vcMapTy}, {"ps", accListTy}, {"ps'", accListTy}, {"na", natTy}, {"obs", valListTy}, {"m", maskTy},
	}
	n := len(bs)
	return forall(bs, func(v func(string) kernel.Term) kernel.Term {
		g := kApps(kConst(opsem.GlobalStateMk), v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))
		gNext := kApps(kConst(opsem.GlobalStateMk), v("gh"), v("ms"), v("cs'"), v("av"), v("ps'"), v("na"), v("obs"))
		return arrows([]kernel.Term{
			kernel.App(kShift(I, n), g),
			kApps(kShift(P, n), g, v("m")),
		}, kAnd(kernel.App(kShift(I, n), gNext), kExists(maskTy, kLam("m'", maskTy, kApps(kShift(Q, n+1), kShift(gNext, 1), kVar(0))))))
	})
}

func hoareLockProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	gPredTy := kernel.Arrow(kConst(opsem.GlobalStateType), tProp)
	assnTy := kConst(AssertionType)
	exprTy := kConst(opsem.ExprType)
	return kPi("p", progTy, kPi("I", gPredTy, kPi("P", assnTy, kPi("Q", assnTy, kPi("muE", exprTy,
		kernel.Arrow(
			lockOkPremise(kVar(3), kVar(2), kVar(1), kVar(0)),
			kApps(kConst(Hoare), kVar(4), kVar(3), kVar(2), kernel.App(kConst(opsem.StmtLock), kVar(0)), kVar(1)),
		),
	)))))
}

func hoareUnlockProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	gPredTy := kernel.Arrow(kConst(opsem.GlobalStateType), tProp)
	assnTy := kConst(AssertionType)
	exprTy := kConst(opsem.ExprType)
	// 0=muE, 1=Q, 2=P, 3=I, 4=p
	return kPi("p", progTy, kPi("I", gPredTy, kPi("P", assnTy, kPi("Q", assnTy, kPi("muE", exprTy,
		kArrows(
			unlockOwnPremise(kVar(2), kVar(0)),
			unlockOkPremise(kVar(3), kVar(2), kVar(1), kVar(0)),
			kApps(kConst(Hoare), kVar(4), kVar(3), kVar(2), kernel.App(kConst(opsem.StmtUnlock), kVar(0)), kVar(1)),
		),
	)))))
}

func hoareAtomicLoadProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	gPredTy := kernel.Arrow(kConst(opsem.GlobalStateType), tProp)
	assnTy := kConst(AssertionType)
	natTy := kConst(opsem.NatType)
	// 0=addr, 1=dst, 2=Q, 3=P, 4=I, 5=p
	return kPi("p", progTy, kPi("I", gPredTy, kPi("P", assnTy, kPi("Q", assnTy, kPi("dst", natTy, kPi("addr", natTy,
		kArrows(
			atomicLoadNoRacePremise(kVar(3), kVar(0)),
			atomicLoadOkPremise(kVar(4), kVar(3), kVar(2), kVar(1), kVar(0)),
			kApps(kConst(Hoare), kVar(5), kVar(4), kVar(3), kApps(kConst(opsem.StmtAtomicLoad), kVar(1), kVar(0)), kVar(2)),
		),
	))))))
}

func hoareAtomicStoreProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	gPredTy := kernel.Arrow(kConst(opsem.GlobalStateType), tProp)
	assnTy := kConst(AssertionType)
	natTy := kConst(opsem.NatType)
	exprTy := kConst(opsem.ExprType)
	// 0=ve, 1=addr, 2=Q, 3=P, 4=I, 5=p
	return kPi("p", progTy, kPi("I", gPredTy, kPi("P", assnTy, kPi("Q", assnTy, kPi("addr", natTy, kPi("ve", exprTy,
		kArrows(
			atomicStoreNoRacePremise(kVar(3), kVar(1)),
			atomicStoreOkPremise(kVar(4), kVar(3), kVar(2), kVar(1), kVar(0)),
			kApps(kConst(Hoare), kVar(5), kVar(4), kVar(3), kApps(kConst(opsem.StmtAtomicStore), kVar(1), kVar(0)), kVar(2)),
		),
	))))))
}

func hoareChanSendProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	gPredTy := kernel.Arrow(kConst(opsem.GlobalStateType), tProp)
	assnTy := kConst(AssertionType)
	exprTy := kConst(opsem.ExprType)
	// 0=vE, 1=chE, 2=Q, 3=P, 4=I, 5=p
	return kPi("p", progTy, kPi("I", gPredTy, kPi("P", assnTy, kPi("Q", assnTy, kPi("chE", exprTy, kPi("vE", exprTy,
		kArrows(
			chanOpenPremise(kVar(3), kVar(1)),
			chanSendOkPremise(kVar(4), kVar(3), kVar(2), kVar(1), kVar(0)),
			kApps(kConst(Hoare), kVar(5), kVar(4), kVar(3), kApps(kConst(opsem.StmtSend), kVar(1), kVar(0)), kVar(2)),
		),
	))))))
}

func hoareChanRecvProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	gPredTy := kernel.Arrow(kConst(opsem.GlobalStateType), tProp)
	assnTy := kConst(AssertionType)
	natTy := kConst(opsem.NatType)
	tyTy := kConst(opsem.TypeType)
	exprTy := kConst(opsem.ExprType)
	// 0=chE, 1=dstTy, 2=dst, 3=Q, 4=P, 5=I, 6=p
	return kPi("p", progTy, kPi("I", gPredTy, kPi("P", assnTy, kPi("Q", assnTy, kPi("dst", natTy, kPi("dstTy", tyTy, kPi("chE", exprTy,
		kArrows(
			chanRecvNoRacePremise(kVar(4), kVar(0)),
			chanRecvOkPremise(kVar(5), kVar(4), kVar(3), kVar(0), kVar(2)),
			kApps(kConst(Hoare), kVar(6), kVar(5), kVar(4),
				kApps(kConst(opsem.StmtAssign), kApps(kConst(opsem.ExprIdent), kVar(2), kVar(1)), kernel.App(kConst(opsem.ExprRecv), kVar(0))),
				kVar(3)),
		),
	)))))))
}

func adequacyTheoremProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	gTy := kConst(opsem.GlobalStateType)
	gPredTy := kernel.Arrow(gTy, tProp)
	valTy := kConst(opsem.ValType)
	sysCfgTy := kConst(opsem.SysConfigType)
	sysPredTy := kernel.Arrow(sysCfgTy, tProp)
	// 0=c0, 1=Inv, 2=I, 3=p
	return kPi("p", progTy, kPi("I", gPredTy, kPi("Inv", sysPredTy, kPi("c0", sysCfgTy,
		kArrows(
			kernel.App(kVar(1), kVar(0)),
			kPi("c", sysCfgTy, kernel.Arrow(kernel.App(kVar(2), kVar(0)), kApps(kConst(InvHolds), kVar(3), kVar(0)))),
			kPi("c", sysCfgTy, kPi("c'", sysCfgTy, kArrows(
				kernel.App(kVar(3), kVar(1)),
				kApps(kConst(opsem.SysStep), kVar(5), kVar(1), kVar(0)),
				kernel.App(kVar(3), kVar(0)),
			))),
			kPi("c", sysCfgTy, kernel.Arrow(
				kApps(kConst(Reachable), kVar(4), kVar(1), kVar(0)),
				kAnd(
					kNot(kEq(sysCfgTy, kVar(0), kConst(opsem.SysConfigUB))),
					kAnd(
						kPi("pv", valTy, kPi("g", gTy, kNot(kEq(sysCfgTy, kVar(2), kApps(kConst(opsem.SysConfigPanicked), kVar(1), kVar(0)))))),
						kApps(kConst(InvHolds), kVar(3), kVar(0)),
					),
				),
			)),
		),
	))))
}

func adequacyInfTraceProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	natTy := kConst(opsem.NatType)
	gTy := kConst(opsem.GlobalStateType)
	gPredTy := kernel.Arrow(gTy, tProp)
	valTy := kConst(opsem.ValType)
	sysCfgTy := kConst(opsem.SysConfigType)
	sysPredTy := kernel.Arrow(sysCfgTy, tProp)
	infTrTy := kConst(opsem.InfTraceType)
	// 0=tr, 1=Inv, 2=I, 3=p
	return kPi("p", progTy, kPi("I", gPredTy, kPi("Inv", sysPredTy, kPi("tr", infTrTy,
		kArrows(
			kApps(kConst(opsem.ValidInfTrace), kVar(3), kVar(0)),
			kernel.App(kVar(1), kernel.App(kVar(0), kConst(opsem.NatZero))),
			kPi("c", sysCfgTy, kernel.Arrow(kernel.App(kVar(2), kVar(0)), kApps(kConst(InvHolds), kVar(3), kVar(0)))),
			kPi("c", sysCfgTy, kPi("c'", sysCfgTy, kArrows(
				kernel.App(kVar(3), kVar(1)),
				kApps(kConst(opsem.SysStep), kVar(5), kVar(1), kVar(0)),
				kernel.App(kVar(3), kVar(0)),
			))),
			kPi("n", natTy,
				kAnd(
					kNot(kEq(sysCfgTy, kernel.App(kVar(1), kVar(0)), kConst(opsem.SysConfigUB))),
					kAnd(
						kPi("pv", valTy, kPi("g", gTy, kNot(kEq(sysCfgTy, kernel.App(kVar(3), kVar(2)), kApps(kConst(opsem.SysConfigPanicked), kVar(1), kVar(0)))))),
						kApps(kConst(InvHolds), kVar(3), kernel.App(kVar(1), kVar(0))),
					),
				),
			),
		),
	))))
}

func adequacyModularProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	natTy := kConst(opsem.NatType)
	valTy := kConst(opsem.ValType)
	gTy := kConst(opsem.GlobalStateType)
	gPredTy := kernel.Arrow(gTy, tProp)
	locTy := kConst(opsem.LocalStateType)
	stmtTy := kConst(opsem.StmtType)
	thTy := kConst(opsem.ThreadStateType)
	sysCfgTy := kConst(opsem.SysConfigType)
	assnTy := kConst(AssertionType)
	maskTy := kConst(MaskType)
	thSafe := func(p, I, g, th kernel.Term) kernel.Term {
		return kApps(kConst(opsem.ThreadStateRec, lOne),
			kLam("_", thTy, tProp),
			kLam("_tid", natTy, kLam("s", stmtTy, kLam("_l", locTy,
				kExists(assnTy, kLam("P", assnTy,
					kExists(assnTy, kLam("Q", assnTy,
						kExists(maskTy, kLam("m", maskTy,
							kAnd(
								kApps(kVar(2), kShift(g, 6), kVar(0)),
								kApps(kConst(Hoare), kShift(p, 6), kShift(I, 6), kVar(2), kVar(4), kVar(1)),
							),
						)),
					)),
				)),
			))),
			th)
	}
	sysRun := func(ts, g kernel.Term) kernel.Term {
		return kernel.App(kConst(opsem.SysConfigRunning), kApps(kConst(opsem.SysStateMk), ts, g))
	}
	vcTy := kConst(opsem.VClockType)
	heapTy := kConst(opsem.HeapType)
	muMapTy := kList(kProd(natTy, kConst(opsem.MutexStateType)))
	chMapTy := kList(kProd(natTy, kConst(opsem.ChanStateType)))
	vcMapTy := kList(kProd(natTy, vcTy))
	accListTy := kList(kConst(opsem.AccessType))
	valListTy := kList(valTy)
	mkG := func(h, ms, cs, av, ps, na, obs kernel.Term) kernel.Term {
		return kApps(kConst(opsem.GlobalStateMk), h, ms, cs, av, ps, na, obs)
	}
	invPendTy := func(I kernel.Term) kernel.Term {
		return kPi("gh", heapTy, kPi("ms", muMapTy, kPi("cs", chMapTy, kPi("av", vcMapTy,
			kPi("ps", accListTy, kPi("ps'", accListTy, kPi("na", natTy, kPi("obs", valListTy,
				kernel.Arrow(
					kernel.App(kShift(I, 8), mkG(kVar(7), kVar(6), kVar(5), kVar(4), kVar(3), kVar(1), kVar(0))),
					kernel.App(kShift(I, 8), mkG(kVar(7), kVar(6), kVar(5), kVar(4), kVar(2), kVar(1), kVar(0))),
				)))))))))
	}
	// 0=c', 1=g, 2=ts, 3=I, 4=p
	return kPi("p", progTy, kPi("I", gPredTy, kPi("ts", kList(thTy), kPi("g", gTy, kPi("c'", sysCfgTy,
		kArrows(
			kernel.App(kVar(3), kVar(1)),
			kPi("th", thTy, kernel.Arrow(
				kApps(kConst(opsem.ListIn), thTy, kVar(0), kVar(3)),
				thSafe(kVar(5), kVar(4), kVar(2), kVar(0)))),
			invPendTy(kVar(3)),
			kernel.App(kConst("CSL.SpawnDRF"), sysRun(kVar(2), kVar(1))),
			kApps(kConst(opsem.SysStep), kVar(4), sysRun(kVar(2), kVar(1)), kVar(0)),
			kAnd(
				kNot(kEq(sysCfgTy, kVar(0), kConst(opsem.SysConfigUB))),
				kAnd(
					kPi("pv", valTy, kPi("g'", gTy, kNot(kEq(sysCfgTy, kVar(2), kApps(kConst(opsem.SysConfigPanicked), kVar(1), kVar(0)))))),
					kApps(kConst(InvHolds), kVar(3), kVar(0)),
				),
			),
		),
	)))))
}
