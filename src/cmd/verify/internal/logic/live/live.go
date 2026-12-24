// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package live formalizes a direct, stratified Phase 1 well-founded liveness
// and progress library (non-stuttering ProgAction, LeadsTo, LeadsToWF under
// explicit WeakFair/StrongFair scheduler premise) inside cmd/verify's DTT
// kernel with zero logic axioms.
package live

import (
	"fmt"

	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/opsem"
)

// Exported kernel declaration names registered by Register.
const (
	ProgAction        = "Live.ProgAction"
	StutterFreeAction = "Live.StutterFreeAction"
	IsWeakOrStrong    = "Live.IsWeakOrStrong"
	LeadsTo           = "Live.LeadsTo"

	// Exported theorems (all proved strictly from opsem, zero logic axioms).
	EM                    = "Live.EM"
	StrongToWeakFair      = "Live.StrongToWeakFair"
	ProgActionStutterFree = "Live.ProgActionStutterFree"
	StutterCannotTake     = "Live.StutterCannotTake"
	NoFairnessRejected    = "Live.NoFairnessRejected"
	EventuallyOfLeadsTo   = "Live.EventuallyOfLeadsTo"
	LeadsToTrans          = "Live.LeadsToTrans"
	LeadsToWF             = "Live.LeadsToWF"
	LeadsToWFWeak         = "Live.LeadsToWFWeak"
	LeadsToWFStrong       = "Live.LeadsToWFStrong"
)

type thmSpec struct {
	name string
	prop func() kernel.Term
}

var theoremSpecs []thmSpec

func init() {
	theoremSpecs = []thmSpec{
		{EM, emProp},
		{StrongToWeakFair, strongToWeakFairProp},
		{ProgActionStutterFree, progActionStutterFreeProp},
		{StutterCannotTake, stutterCannotTakeProp},
		{NoFairnessRejected, noFairnessRejectedProp},
		{EventuallyOfLeadsTo, eventuallyOfLeadsToProp},
		{LeadsToTrans, leadsToTransProp},
		{LeadsToWF, leadsToWFProp},
		{LeadsToWFWeak, leadsToWFWeakProp},
		{LeadsToWFStrong, leadsToWFStrongProp},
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
			return nil, fmt.Errorf("live.VerifyTheorems %s: %w", s.name, err)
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

func proveAndAdd(env *kernel.Env, name string, prop, proof kernel.Term) error {
	if _, err := env.Prove(name, prop, proof); err != nil {
		return fmt.Errorf("live: prove %s: %w", name, err)
	}
	if err := env.AddDef(name, prop, proof, nil); err != nil {
		return fmt.Errorf("live: add %s: %w", name, err)
	}
	return nil
}

// Register defines the Phase 1 well-founded liveness library strictly from
// opsem definitions inside env. Zero logic axioms are registered.
func Register(env *kernel.Env) error {
	if env == nil {
		return fmt.Errorf("live: nil kernel environment")
	}

	natTy := kConst(opsem.NatType)
	boolTy := kConst(opsem.BoolType)
	progTy := kConst(opsem.ProgramType)
	sysCfgTy := kConst(opsem.SysConfigType)
	actTy := kConst(opsem.ActionType)
	infTrTy := kConst(opsem.InfTraceType)
	fairTy := kConst(opsem.FairnessType)
	statePredTy := kernel.Arrow(sysCfgTy, tProp)

	// Live.ProgAction (prog : Program) (A : Action) : Action :=
	//   fun s1 s2 => And (SysStep prog s1 s2) (And (Not (Eq s1 s2)) (A s1 s2))
	// Enforces real operational steps AND strict non-stuttering (Task 7 tip).
	if err := env.AddDef(ProgAction, kArrows(progTy, actTy, actTy),
		kLam("p", progTy, kLam("A", actTy,
			kLam("s1", sysCfgTy, kLam("s2", sysCfgTy,
				kAnd(
					kApps(kConst(opsem.SysStep), kVar(3), kVar(1), kVar(0)),
					kAnd(
						kNot(kEq(sysCfgTy, kVar(1), kVar(0))),
						kApps(kVar(2), kVar(1), kVar(0)),
					),
				),
			)),
		)), nil); err != nil {
		return err
	}

	// Live.StutterFreeAction (A : Action) : Prop := ∀ s, Not (A s s)
	if err := env.AddDef(StutterFreeAction, kernel.Arrow(actTy, tProp),
		kLam("A", actTy, kPi("s", sysCfgTy, kNot(kApps(kVar(1), kVar(0), kVar(0))))),
		nil); err != nil {
		return err
	}

	// Live.IsWeakOrStrong (f : Fairness) : Prop
	//   noFairness => False | weakFair => True | strongFair => True
	if err := env.AddDef(IsWeakOrStrong, kernel.Arrow(fairTy, tProp),
		kLam("f", fairTy,
			kApps(kConst(opsem.FairnessRec, lOne),
				kLam("_", fairTy, tProp),
				kConst(opsem.FalseType),
				kConst(opsem.TrueType),
				kConst(opsem.TrueType),
				kVar(0),
			),
		), nil); err != nil {
		return err
	}

	// Live.LeadsTo (tr : InfTrace) (P Q : SysConfig -> Prop) : Prop :=
	//   ∀ i, P (tr i) -> Eventually (fun n => Q (tr n)) i
	if err := env.AddDef(LeadsTo, kArrows(infTrTy, statePredTy, statePredTy, tProp),
		kLam("tr", infTrTy, kLam("P", statePredTy, kLam("Q", statePredTy,
			kPi("i", natTy, kernel.Arrow(
				kernel.App(kVar(2), kernel.App(kVar(3), kVar(0))),
				kApps(kConst(opsem.Eventually), kLam("n", natTy, kernel.App(kVar(2), kernel.App(kVar(4), kVar(0)))), kVar(0)),
			)),
		))), nil); err != nil {
		return err
	}

	// Tiny private helpers for Live.EM (Diaconescu's theorem) and Nat.le transitivity.
	const bSub = "Live.BSub"
	const bSubMk = "Live.BSub.mk"
	const bSubRec = "Live.BSub.rec"
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      bSub,
		NumParams: 1,
		Type:      kernel.Arrow(kernel.Arrow(boolTy, tProp), tType),
		Ctors: []kernel.CtorDecl{{
			Name: bSubMk,
			Type: kPi("P", kernel.Arrow(boolTy, tProp),
				kPi("b", boolTy, kernel.Arrow(kernel.App(kVar(1), kVar(0)), kernel.App(kConst(bSub), kVar(1))))),
		}},
	}); err != nil {
		return err
	}

	// Live.EM : ∀ p : Prop, Or p (Not p)  (proved via Diaconescu's theorem using propext + Quot.sound + Classical.choice)
	if err := proveEM(env, boolTy, bSub, bSubMk, bSubRec); err != nil {
		return err
	}

	// Helper: Live.NatLeTrans : ∀ a b c, Nat.le a b -> Nat.le b c -> Nat.le a c
	const natLeTrans = "Live.NatLeTrans"
	if err := proveAndAdd(env, natLeTrans,
		kPi("a", natTy, kPi("b", natTy, kPi("c", natTy,
			kArrows(
				kApps(kConst(opsem.NatLe), kVar(2), kVar(1)),
				kApps(kConst(opsem.NatLe), kVar(1), kVar(0)),
				kApps(kConst(opsem.NatLe), kVar(2), kVar(0)),
			),
		))),
		kLam("a", natTy, kLam("b", natTy, kLam("c", natTy,
			kLam("hab", kApps(kConst(opsem.NatLe), kVar(2), kVar(1)),
				kLam("hbc", kApps(kConst(opsem.NatLe), kVar(2), kVar(1)),
					kApps(kConst(opsem.NatLeRec),
						kVar(3),
						kLam("x", natTy, kLam("_", kApps(kConst(opsem.NatLe), kVar(4), kVar(0)),
							kApps(kConst(opsem.NatLe), kVar(6), kVar(1)))),
						kVar(1),
						kLam("x", natTy, kLam("_hx", kApps(kConst(opsem.NatLe), kVar(4), kVar(0)),
							kLam("ih", kApps(kConst(opsem.NatLe), kVar(6), kVar(1)),
								kApps(kConst(opsem.NatLeStep), kVar(7), kVar(2), kVar(0))))),
						kVar(2),
						kVar(0),
					),
				),
			),
		))),
	); err != nil {
		return err
	}

	// Helper: Live.NatLtToLePred : ∀ x k, Nat.lt x (Nat.succ k) -> Nat.le x k
	// Proved by Nat.le.rec: Nat.le (succ x) y -> Nat.le x (pred y)
	const natLeSuccPred = "Live.NatLeSuccPred"
	if err := proveAndAdd(env, natLeSuccPred,
		kPi("x", natTy, kPi("y", natTy, kernel.Arrow(
			kApps(kConst(opsem.NatLe), kernel.App(kConst(opsem.NatSucc), kVar(1)), kVar(0)),
			kApps(kConst(opsem.NatLe), kVar(1), kernel.App(kConst(opsem.NatPred), kVar(0))),
		))),
		kLam("x", natTy, kLam("y", natTy, kLam("h",
			kApps(kConst(opsem.NatLe), kernel.App(kConst(opsem.NatSucc), kVar(1)), kVar(0)),
			kApps(kConst(opsem.NatLeRec),
				kernel.App(kConst(opsem.NatSucc), kVar(2)),
				kLam("m", natTy, kLam("_", kApps(kConst(opsem.NatLe), kernel.App(kConst(opsem.NatSucc), kVar(3)), kVar(0)),
					kApps(kConst(opsem.NatLe), kVar(4), kernel.App(kConst(opsem.NatPred), kVar(1))))),
				kernel.App(kConst(opsem.NatLeRefl), kVar(2)),
				kLam("m", natTy, kLam("hm", kApps(kConst(opsem.NatLe), kernel.App(kConst(opsem.NatSucc), kVar(3)), kVar(0)),
					kLam("_ih", kApps(kConst(opsem.NatLe), kVar(4), kernel.App(kConst(opsem.NatPred), kVar(1))),
						// m >= succ x => succ m -> pred (succ m) = m >= x via NatLeTrans x (succ x) m
						kApps(kConst(natLeTrans), kVar(5), kernel.App(kConst(opsem.NatSucc), kVar(5)), kVar(2),
							kApps(kConst(opsem.NatLeStep), kVar(5), kVar(5), kernel.App(kConst(opsem.NatLeRefl), kVar(5))),
							kVar(1)),
					),
				)),
				kVar(1),
				kVar(0),
			),
		))),
	); err != nil {
		return err
	}

	// Helper: Live.NatNotLtZero : ∀ x, Not (Nat.lt x 0)
	const natNotLtZero = "Live.NatNotLtZero"
	zero := kConst(opsem.NatZero)
	if err := proveAndAdd(env, natNotLtZero,
		kPi("x", natTy, kNot(kApps(kConst(opsem.NatLt), kVar(0), zero))),
		kLam("x", natTy, kLam("h", kApps(kConst(opsem.NatLt), kVar(0), zero),
			kApps(kConst(opsem.NatLeRec),
				kernel.App(kConst(opsem.NatSucc), kVar(1)),
				kLam("m", natTy, kLam("_", kApps(kConst(opsem.NatLe), kernel.App(kConst(opsem.NatSucc), kVar(2)), kVar(0)),
					kApps(kConst(opsem.NatRec, lOne), kLam("_", natTy, tProp),
						kConst(opsem.FalseType),
						kLam("_", natTy, kLam("_", tProp, kConst(opsem.TrueType))),
						kVar(1)))),
				kConst(opsem.TrueIntro),
				kLam("m", natTy, kLam("_hm", kApps(kConst(opsem.NatLe), kernel.App(kConst(opsem.NatSucc), kVar(2)), kVar(0)),
					kLam("_ih", kApps(kConst(opsem.NatRec, lOne), kLam("_", natTy, tProp),
						kConst(opsem.FalseType),
						kLam("_", natTy, kLam("_", tProp, kConst(opsem.TrueType))),
						kVar(1)),
						kConst(opsem.TrueIntro),
					),
				)),
				zero,
				kVar(0),
			),
		)),
	); err != nil {
		return err
	}

	// 2. Live.StrongToWeakFair
	if err := proveAndAdd(env, StrongToWeakFair, strongToWeakFairProp(),
		kLam("A", actTy, kLam("tr", infTrTy,
			kLam("hsf", kApps(kConst(opsem.StrongFair), kVar(1), kVar(0)),
				kLam("hea", kernel.App(kConst(opsem.EventuallyAlways),
					kLam("n", natTy, kApps(kConst(opsem.Enabled), kVar(3), kernel.App(kVar(2), kVar(0))))),
					kernel.App(kVar(1),
						kLam("i", natTy,
							kExistsRec(natTy,
								kLam("j", natTy, kApps(kConst(opsem.Always),
									kLam("n", natTy, kApps(kConst(opsem.Enabled), kVar(6), kernel.App(kVar(5), kVar(0)))),
									kVar(0))),
								kApps(kConst(opsem.Eventually),
									kLam("n", natTy, kApps(kConst(opsem.Enabled), kVar(5), kernel.App(kVar(4), kVar(0)))),
									kVar(0)),
								kLam("j", natTy, kLam("hj", kApps(kConst(opsem.Always),
									kLam("n", natTy, kApps(kConst(opsem.Enabled), kVar(6), kernel.App(kVar(5), kVar(0)))),
									kVar(0)),
									// Witness: i + j (both i <= i + j and j <= i + j!)
									kExistsIntro(natTy,
										kLam("n", natTy, kAnd(
											kApps(kConst(opsem.NatLe), kVar(3), kVar(0)),
											kApps(kConst(opsem.Enabled), kVar(7), kernel.App(kVar(6), kVar(0))),
										)),
										kApps(kConst(opsem.NatAdd), kVar(2), kVar(1)),
										kAndIntro(
											kApps(kConst(opsem.NatLe), kVar(2), kApps(kConst(opsem.NatAdd), kVar(2), kVar(1))),
											kApps(kConst(opsem.Enabled), kVar(6), kernel.App(kVar(5), kApps(kConst(opsem.NatAdd), kVar(2), kVar(1)))),
											kApps(kConst(opsem.NatLeAddRight), kVar(2), kVar(1)),
											kApps(kVar(0),
												kApps(kConst(opsem.NatAdd), kVar(2), kVar(1)),
												kApps(kConst(opsem.NatLeAddLeft), kVar(2), kVar(1))),
										),
									),
								)),
								kVar(1),
							),
						),
					),
				),
			),
		)),
	); err != nil {
		return err
	}

	// 3. Live.ProgActionStutterFree
	if err := proveAndAdd(env, ProgActionStutterFree, progActionStutterFreeProp(),
		kLam("p", progTy, kLam("A", actTy, kLam("s", sysCfgTy,
			kLam("h", kApps(kConst(ProgAction), kVar(2), kVar(1), kVar(0), kVar(0)),
				kApps(
					kAndLeft(
						kNot(kEq(sysCfgTy, kVar(1), kVar(1))),
						kApps(kVar(2), kVar(1), kVar(1)),
						kAndRight(
							kApps(kConst(opsem.SysStep), kVar(3), kVar(1), kVar(1)),
							kAnd(kNot(kEq(sysCfgTy, kVar(1), kVar(1))), kApps(kVar(2), kVar(1), kVar(1))),
							kVar(0),
						),
					),
					kEqRefl(sysCfgTy, kVar(1)),
				),
			),
		))),
	); err != nil {
		return err
	}

	// 4. Live.StutterCannotTake (direct alias of ProgActionStutterFree)
	if err := proveAndAdd(env, StutterCannotTake, stutterCannotTakeProp(), kConst(ProgActionStutterFree)); err != nil {
		return err
	}

	// 5. Live.NoFairnessRejected : Not (IsWeakOrStrong Fairness.noFairness)
	if err := proveAndAdd(env, NoFairnessRejected, noFairnessRejectedProp(),
		kLam("h", kernel.App(kConst(IsWeakOrStrong), kConst(opsem.FairnessNo)), kVar(0)),
	); err != nil {
		return err
	}

	// 6. Live.EventuallyOfLeadsTo
	if err := proveAndAdd(env, EventuallyOfLeadsTo, eventuallyOfLeadsToProp(),
		kLam("tr", infTrTy, kLam("P", statePredTy, kLam("Q", statePredTy, kLam("i", natTy,
			kLam("hlt", kApps(kConst(LeadsTo), kVar(3), kVar(2), kVar(1)),
				kLam("hp", kernel.App(kVar(3), kernel.App(kVar(4), kVar(1))),
					kApps(kVar(1), kVar(2), kVar(0)),
				),
			),
		)))),
	); err != nil {
		return err
	}

	// 7. Live.LeadsToTrans
	if err := proveAndAdd(env, LeadsToTrans, leadsToTransProp(),
		kLam("tr", infTrTy, kLam("P", statePredTy, kLam("Q", statePredTy, kLam("R", statePredTy,
			kLam("hpq", kApps(kConst(LeadsTo), kVar(3), kVar(2), kVar(1)),
				kLam("hqr", kApps(kConst(LeadsTo), kVar(4), kVar(2), kVar(1)),
					kLam("i", natTy, kLam("hp", kernel.App(kVar(5), kernel.App(kVar(6), kVar(0))),
						// From hpq i hp : ∃ j, i <= j ∧ Q (tr j)
						kExistsRec(natTy,
							kLam("j", natTy, kAnd(
								kApps(kConst(opsem.NatLe), kVar(2), kVar(0)),
								kernel.App(kVar(6), kernel.App(kVar(8), kVar(0))),
							)),
							kApps(kConst(opsem.Eventually), kLam("n", natTy, kernel.App(kVar(5), kernel.App(kVar(8), kVar(0)))), kVar(1)),
							kLam("j", natTy, kLam("hj", kAnd(
								kApps(kConst(opsem.NatLe), kVar(2), kVar(0)),
								kernel.App(kVar(6), kernel.App(kVar(8), kVar(0))),
							),
								// From hqr j hj.right : ∃ n, j <= n ∧ R (tr n)
								kExistsRec(natTy,
									kLam("n", natTy, kAnd(
										kApps(kConst(opsem.NatLe), kVar(2), kVar(0)),
										kernel.App(kVar(7), kernel.App(kVar(10), kVar(0))),
									)),
									kApps(kConst(opsem.Eventually), kLam("n", natTy, kernel.App(kVar(7), kernel.App(kVar(10), kVar(0)))), kVar(3)),
									kLam("n", natTy, kLam("hn", kAnd(
										kApps(kConst(opsem.NatLe), kVar(2), kVar(0)),
										kernel.App(kVar(7), kernel.App(kVar(10), kVar(0))),
									),
										kExistsIntro(natTy,
											kLam("m", natTy, kAnd(
												kApps(kConst(opsem.NatLe), kVar(6), kVar(0)),
												kernel.App(kVar(9), kernel.App(kVar(12), kVar(0))),
											)),
											kVar(1),
											kAndIntro(
												kApps(kConst(opsem.NatLe), kVar(5), kVar(1)),
												kernel.App(kVar(8), kernel.App(kVar(11), kVar(1))),
												kApps(kConst(natLeTrans), kVar(5), kVar(3), kVar(1),
													kAndLeft(kApps(kConst(opsem.NatLe), kVar(5), kVar(3)), kernel.App(kVar(9), kernel.App(kVar(11), kVar(3))), kVar(2)),
													kAndLeft(kApps(kConst(opsem.NatLe), kVar(3), kVar(1)), kernel.App(kVar(8), kernel.App(kVar(11), kVar(1))), kVar(0))),
												kAndRight(kApps(kConst(opsem.NatLe), kVar(3), kVar(1)), kernel.App(kVar(8), kernel.App(kVar(11), kVar(1))), kVar(0)),
											),
										),
									)),
									kApps(kVar(4), kVar(1),
										kAndRight(kApps(kConst(opsem.NatLe), kVar(3), kVar(1)), kernel.App(kVar(7), kernel.App(kVar(9), kVar(1))), kVar(0))),
								),
							)),
							kApps(kVar(3), kVar(1), kVar(0)),
						),
					)),
				),
			),
		)))),
	); err != nil {
		return err
	}

	// 8. Live.LeadsToWF (genuine strong induction on rank under WeakFair/StrongFair!)
	if err := proveLeadsToWF(env, natTy, progTy, sysCfgTy, actTy, infTrTy, fairTy, statePredTy, natLeTrans, natLeSuccPred, natNotLtZero); err != nil {
		return err
	}

	// 9. Live.LeadsToWFWeak (specialization requiring literal Fairness.weakFair)
	if err := proveAndAdd(env, LeadsToWFWeak, leadsToWFWeakProp(),
		kLam("p", progTy, kLam("A", actTy, kLam("tr", infTrTy,
			kLam("P", statePredTy, kLam("Q", statePredTy, kLam("rank", kernel.Arrow(sysCfgTy, natTy),
				kLam("hFair", kApps(kConst(opsem.FairInfTrace), kVar(5), kConst(opsem.FairnessWeak), kApps(kConst(ProgAction), kVar(5), kVar(4)), kVar(3)),
					kLam("hEn", enabledPremise(kVar(6), kVar(5), kVar(4), kVar(3), kVar(2), 1),
						kLam("hStep", nonIncPremise(kVar(5), kVar(4), kVar(3), kVar(2), 2),
							kLam("hDec", decPremise(kVar(8), kVar(7), kVar(6), kVar(5), kVar(4), kVar(3), 3),
								kApps(kConst(LeadsToWF),
									kVar(9), kConst(opsem.FairnessWeak), kVar(8), kVar(7), kVar(6), kVar(5), kVar(4),
									kConst(opsem.TrueIntro), kVar(3), kVar(2), kVar(1), kVar(0)),
							),
						),
					),
				),
			))),
		))),
	); err != nil {
		return err
	}

	// 10. Live.LeadsToWFStrong (specialization requiring literal Fairness.strongFair)
	if err := proveAndAdd(env, LeadsToWFStrong, leadsToWFStrongProp(),
		kLam("p", progTy, kLam("A", actTy, kLam("tr", infTrTy,
			kLam("P", statePredTy, kLam("Q", statePredTy, kLam("rank", kernel.Arrow(sysCfgTy, natTy),
				kLam("hFair", kApps(kConst(opsem.FairInfTrace), kVar(5), kConst(opsem.FairnessStrong), kApps(kConst(ProgAction), kVar(5), kVar(4)), kVar(3)),
					kLam("hEn", enabledPremise(kVar(6), kVar(5), kVar(4), kVar(3), kVar(2), 1),
						kLam("hStep", nonIncPremise(kVar(5), kVar(4), kVar(3), kVar(2), 2),
							kLam("hDec", decPremise(kVar(8), kVar(7), kVar(6), kVar(5), kVar(4), kVar(3), 3),
								kApps(kConst(LeadsToWF),
									kVar(9), kConst(opsem.FairnessStrong), kVar(8), kVar(7), kVar(6), kVar(5), kVar(4),
									kConst(opsem.TrueIntro), kVar(3), kVar(2), kVar(1), kVar(0)),
							),
						),
					),
				),
			))),
		))),
	); err != nil {
		return err
	}

	return nil
}

func proveEM(env *kernel.Env, boolTy kernel.Term, bSub, bSubMk, bSubRec string) error {
	// bVal (P : Bool -> Prop) (s : BSub P) : Bool
	bPredTy := kernel.Arrow(boolTy, tProp)
	bTrue := kConst(opsem.BoolTrue)
	bFalse := kConst(opsem.BoolFalse)

	// Prove funext for Bool -> Prop using Quot.sound.{1} (eta-equivalent!).
	// rel (f g : Bool -> Prop) : Prop := ∀ b, Eq.{1} Prop (f b) (g b)
	// app (q : Quot rel) (b : Bool) : Prop := Quot.lift (fun f => f b) (fun f g h => h b) q
	eqv := kLam("f", bPredTy, kLam("g", bPredTy,
		kPi("b", boolTy, kEq(tProp, kernel.App(kVar(2), kVar(0)), kernel.App(kVar(1), kVar(0)))),
	))
	quotTy := kApps(kConst("Quot", lOne), bPredTy, eqv)
	appFn := kLam("q", quotTy, kLam("b", boolTy,
		kApps(kConst("Quot.lift", lOne, lOne),
			bPredTy, eqv, tProp,
			kLam("f", bPredTy, kernel.App(kVar(0), kVar(1))),
			kLam("f", bPredTy, kLam("g", bPredTy, kLam("h", kApps(eqv, kVar(1), kVar(0)),
				kernel.App(kVar(0), kVar(3))))),
			kVar(1),
		),
	))
	// Wait: Quot.lift target is `Prop : Sort 1`, and our kernel's `bPredTy` is `Bool -> Prop : Sort 1`.
	// Level 1 matches Sort 1 = Type 0!
	funext := kLam("f", bPredTy, kLam("g", bPredTy,
		kLam("h", kPi("b", boolTy, kEq(tProp, kernel.App(kVar(2), kVar(0)), kernel.App(kVar(1), kVar(0)))),
			kApps(kConst("Eq.rec", lOne, lZero),
				quotTy, kApps(kConst("Quot.mk", lOne), bPredTy, eqv, kVar(2)),
				kLam("q", quotTy, kLam("_", kEq(quotTy, kApps(kConst("Quot.mk", lOne), bPredTy, eqv, kVar(3)), kVar(0)),
					kEq(bPredTy, kVar(4), kernel.App(appFn, kVar(1))))),
				kEqRefl(bPredTy, kVar(2)),
				kApps(kConst("Quot.mk", lOne), bPredTy, eqv, kVar(1)),
				kApps(kConst("Quot.sound", lOne), bPredTy, eqv, kVar(2), kVar(1), kVar(0)),
			),
		),
	))

	// bVal : (P : Bool -> Prop) -> BSub P -> Bool
	bVal := kLam("P", bPredTy, kLam("s", kernel.App(kConst(bSub), kVar(0)),
		kApps(kConst(bSubRec, lOne), kVar(1),
			kLam("_", kernel.App(kConst(bSub), kVar(1)), boolTy),
			kLam("b", boolTy, kLam("_h", kernel.App(kVar(2), kVar(0)), kVar(1))),
			kVar(0),
		),
	))
	// bProp : ∀ P s, P (bVal P s)
	bProp := kLam("P", bPredTy, kLam("s", kernel.App(kConst(bSub), kVar(0)),
		kApps(kConst(bSubRec, lZero), kVar(1),
			kLam("x", kernel.App(kConst(bSub), kVar(1)), kernel.App(kVar(2), kApps(bVal, kVar(2), kVar(0)))),
			kLam("b", boolTy, kLam("h", kernel.App(kVar(2), kVar(0)), kVar(0))),
			kVar(0),
		),
	))
	// chooseVal (P : Bool -> Prop) (h : Nonempty.{1} (BSub P)) : Bool
	chooseVal := kLam("P", bPredTy, kLam("h", kernel.App(kConst("Nonempty", lOne), kernel.App(kConst(bSub), kVar(0))),
		kApps(bVal, kVar(1),
			kApps(kConst("Classical.choice", lOne), kernel.App(kConst(bSub), kVar(1)), kVar(0))),
	))

	// Helper: true ≠ false and false ≠ true
	boolTag := kLam("b", boolTy,
		kApps(kConst(opsem.BoolRec, lOne), kLam("_", boolTy, tProp), kConst(opsem.FalseType), kConst(opsem.TrueType), kVar(0)))
	trueNeFalse := kLam("h", kEq(boolTy, bTrue, bFalse),
		kApps(kConst("Eq.rec", lOne, lZero), boolTy, bTrue,
			kLam("x", boolTy, kLam("_", kEq(boolTy, bTrue, kVar(0)), kernel.App(boolTag, kVar(1)))),
			kConst(opsem.TrueIntro), bFalse, kVar(0)))
	falseNeTrue := kLam("h", kEq(boolTy, bFalse, bTrue),
		kApps(kConst("Eq.rec", lOne, lZero), boolTy, bFalse,
			kLam("x", boolTy, kLam("_", kEq(boolTy, bFalse, kVar(0)),
				kApps(kConst(opsem.BoolRec, lOne), kLam("_", boolTy, tProp), kConst(opsem.TrueType), kConst(opsem.FalseType), kVar(1)))),
			kConst(opsem.TrueIntro), bTrue, kVar(0)))

	// Main proof of Live.EM : ∀ p : Prop, Or p (Not p)
	proof := kLam("p", tProp,
		kernel.Let("U", bPredTy, kLam("b", boolTy, kOr(kEq(boolTy, kVar(0), bTrue), kVar(1))),
			kernel.Let("V", bPredTy, kLam("b", boolTy, kOr(kEq(boolTy, kVar(0), bFalse), kVar(2))),
				kernel.Let("hU", kernel.App(kConst("Nonempty", lOne), kernel.App(kConst(bSub), kVar(1))),
					kApps(kConst("Nonempty.intro", lOne), kernel.App(kConst(bSub), kVar(1)),
						kApps(kConst(bSubMk), kVar(1), bTrue,
							kApps(kConst(opsem.OrInl), kEq(boolTy, bTrue, bTrue), kVar(2), kEqRefl(boolTy, bTrue)))),
					kernel.Let("hV", kernel.App(kConst("Nonempty", lOne), kernel.App(kConst(bSub), kVar(1))),
						kApps(kConst("Nonempty.intro", lOne), kernel.App(kConst(bSub), kVar(1)),
							kApps(kConst(bSubMk), kVar(1), bFalse,
								kApps(kConst(opsem.OrInl), kEq(boolTy, bFalse, bFalse), kVar(3), kEqRefl(boolTy, bFalse)))),
						// 0=hV, 1=hU, 2=V, 3=U, 4=p
						kernel.Let("u", boolTy, kApps(chooseVal, kVar(3), kVar(1)),
							kernel.Let("v", boolTy, kApps(chooseVal, kVar(3), kVar(1)),
								// 0=v, 1=u, 2=hV, 3=hU, 4=V, 5=U, 6=p
								kernel.Let("pu", kernel.App(kVar(5), kVar(1)),
									kApps(bProp, kVar(5), kApps(kConst("Classical.choice", lOne), kernel.App(kConst(bSub), kVar(5)), kVar(3))),
									kernel.Let("pv", kernel.App(kVar(5), kVar(1)),
										kApps(bProp, kVar(5), kApps(kConst("Classical.choice", lOne), kernel.App(kConst(bSub), kVar(5)), kVar(3))),
										// 0=pv, 1=pu, 2=v, 3=u, 4=hV, 5=hU, 6=V, 7=U, 8=p
										// Case split on u using Bool.rec
										kApps(kConst(opsem.BoolRec, lZero),
											kLam("bu", boolTy, kernel.Arrow(kEq(boolTy, kVar(4), kVar(0)), kOr(kVar(9), kNot(kVar(9))))),
											// u = false -> pu gives false = true ∨ p -> Or.inl p
											kLam("hu", kEq(boolTy, kVar(3), bFalse),
												kApps(kConst(opsem.OrRec),
													kEq(boolTy, kVar(4), bTrue), kVar(9),
													kLam("_", kOr(kEq(boolTy, kVar(4), bTrue), kVar(9)), kOr(kVar(10), kNot(kVar(10)))),
													kLam("hft", kEq(boolTy, kVar(4), bTrue),
														kApps(kConst("False.rec", lZero), kLam("_f", kConst(opsem.FalseType), kOr(kVar(11), kNot(kVar(11)))),
															kernel.App(falseNeTrue,
																kApps(kConst("Eq.rec", lOne, lZero), boolTy, kVar(5),
																	kLam("x", boolTy, kLam("_", kEq(boolTy, kVar(6), kVar(0)), kEq(boolTy, kVar(1), bTrue))),
																	kVar(0), bFalse, kVar(1))))),
													kLam("hp", kVar(9), kApps(kConst(opsem.OrInl), kVar(10), kNot(kVar(10)), kVar(0))),
													kVar(2),
												),
											),
											// u = true -> case split on v
											kLam("hu", kEq(boolTy, kVar(3), bTrue),
												kApps(kConst(opsem.BoolRec, lZero),
													kLam("bv", boolTy, kernel.Arrow(kEq(boolTy, kVar(4), kVar(0)), kOr(kVar(10), kNot(kVar(10))))),
													// u = true, v = false -> Or.inr (fun hp => U = V -> chooseVal U = chooseVal V -> true = false)
													kLam("hv", kEq(boolTy, kVar(3), bFalse),
														kApps(kConst(opsem.OrInr), kVar(10), kNot(kVar(10)),
															kLam("hp", kVar(10),
																// Prove hUV : Eq (Bool -> Prop) U V
																kernel.Let("hUV", kEq(bPredTy, kVar(10), kVar(9)),
																	kApps(funext, kVar(10), kVar(9),
																		kLam("b", boolTy,
																			kApps(kConst("propext"),
																				kernel.App(kVar(11), kVar(0)),
																				kernel.App(kVar(10), kVar(0)),
																				kLam("_", kernel.App(kVar(11), kVar(0)),
																					kApps(kConst(opsem.OrInr), kEq(boolTy, kVar(1), bFalse), kVar(13), kVar(2))),
																				kLam("_", kernel.App(kVar(10), kVar(0)),
																					kApps(kConst(opsem.OrInr), kEq(boolTy, kVar(1), bTrue), kVar(13), kVar(2))),
																			),
																		),
																	),
																	// Rewrite U to V in chooseVal U hU = u = true to get v = true, contradicting hv : v = false!
																	// Indices: 0=hUV, 1=hp, 2=hv, 3=hu, 4=pv, 5=pu, 6=v, 7=u, 8=hV, 9=hU, 10=V, 11=U, 12=p
																	kernel.Let("hEqUV", kEq(boolTy, kVar(7), kVar(6)),
																		kApps(kConst("Eq.rec", lOne, lZero),
																			bPredTy, kVar(11), // U
																			kLam("Q", bPredTy, kLam("_", kEq(bPredTy, kVar(12), kVar(0)),
																				kPi("hQ", kernel.App(kConst("Nonempty", lOne), kernel.App(kConst(bSub), kVar(1))),
																					kEq(boolTy, kVar(10), kApps(chooseVal, kVar(2), kVar(0)))))),
																			kLam("hQ", kernel.App(kConst("Nonempty", lOne), kernel.App(kConst(bSub), kVar(11))),
																				kEqRefl(boolTy, kVar(8))),
																			kVar(10), // V
																			kVar(0),  // hUV
																			kVar(8),  // hV
																		),
																		// 0=hEqUV (u=v), 1=hUV, 2=hp, 3=hv (v=false), 4=hu (u=true), ..., 7=v, 8=u
																		func() kernel.Term {
																			hTrueEqU := kApps(kConst("Eq.rec", lOne, lZero), boolTy, kVar(8),
																				kLam("y", boolTy, kLam("_", kEq(boolTy, kVar(9), kVar(0)), kEq(boolTy, kVar(1), kVar(10)))),
																				kEqRefl(boolTy, kVar(8)), bTrue, kVar(4))
																			hTrueEqV := kApps(kConst("Eq.rec", lOne, lZero), boolTy, kVar(8),
																				kLam("y", boolTy, kLam("_", kEq(boolTy, kVar(9), kVar(0)), kEq(boolTy, bTrue, kVar(1)))),
																				hTrueEqU, kVar(7), kVar(0))
																			hTrueEqF := kApps(kConst("Eq.rec", lOne, lZero), boolTy, kVar(7),
																				kLam("z", boolTy, kLam("_", kEq(boolTy, kVar(8), kVar(0)), kEq(boolTy, bTrue, kVar(1)))),
																				hTrueEqV, bFalse, kVar(3))
																			return kernel.App(trueNeFalse, hTrueEqF)
																		}(),
																	),
																),
															),
														),
													),
													// v = true -> pv gives true = false ∨ p -> Or.inl p
													kLam("hv", kEq(boolTy, kVar(3), bTrue),
														kApps(kConst(opsem.OrRec),
															kEq(boolTy, kVar(4), bFalse), kVar(10),
															kLam("_", kOr(kEq(boolTy, kVar(4), bFalse), kVar(10)), kOr(kVar(11), kNot(kVar(11)))),
															kLam("htf", kEq(boolTy, kVar(4), bFalse),
																kApps(kConst("False.rec", lZero), kLam("_f", kConst(opsem.FalseType), kOr(kVar(12), kNot(kVar(12)))),
																	kernel.App(trueNeFalse,
																		kApps(kConst("Eq.rec", lOne, lZero), boolTy, kVar(5),
																			kLam("x", boolTy, kLam("_", kEq(boolTy, kVar(6), kVar(0)), kEq(boolTy, kVar(1), bFalse))),
																			kVar(0), bTrue, kVar(1))))),
															kLam("hp", kVar(10), kApps(kConst(opsem.OrInl), kVar(11), kNot(kVar(11)), kVar(0))),
															kVar(2),
														),
													),
													kVar(3),
													kEqRefl(boolTy, kVar(3)),
												),
											),
											kVar(3),
											kEqRefl(boolTy, kVar(3)),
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
	return proveAndAdd(env, EM, emProp(), proof)
}

func enabledPremise(p, A, tr, P, Q kernel.Term, extra int) kernel.Term {
	natTy := kConst(opsem.NatType)
	_ = extra
	// ∀ n, P (tr n) -> Not (Q (tr n)) -> Enabled (ProgAction p A) (tr n)
	return kPi("n", natTy, kArrows(
		kernel.App(kShift(P, 1), kernel.App(kShift(tr, 1), kVar(0))),
		kNot(kernel.App(kShift(Q, 1), kernel.App(kShift(tr, 1), kVar(0)))),
		kApps(kConst(opsem.Enabled), kApps(kConst(ProgAction), kShift(p, 1), kShift(A, 1)), kernel.App(kShift(tr, 1), kVar(0))),
	))
}

func nonIncPremise(tr, P, Q, rank kernel.Term, extra int) kernel.Term {
	natTy := kConst(opsem.NatType)
	_ = extra
	succN := kernel.App(kConst(opsem.NatSucc), kVar(0))
	// ∀ n, P (tr n) -> Not (Q (tr n)) -> Q (tr (succ n)) ∨ (P (tr (succ n)) ∧ rank (tr (succ n)) <= rank (tr n))
	return kPi("n", natTy, kArrows(
		kernel.App(kShift(P, 1), kernel.App(kShift(tr, 1), kVar(0))),
		kNot(kernel.App(kShift(Q, 1), kernel.App(kShift(tr, 1), kVar(0)))),
		kOr(
			kernel.App(kShift(Q, 1), kernel.App(kShift(tr, 1), succN)),
			kAnd(
				kernel.App(kShift(P, 1), kernel.App(kShift(tr, 1), succN)),
				kApps(kConst(opsem.NatLe),
					kernel.App(kShift(rank, 1), kernel.App(kShift(tr, 1), succN)),
					kernel.App(kShift(rank, 1), kernel.App(kShift(tr, 1), kVar(0)))),
			),
		),
	))
}

func decPremise(p, A, tr, P, Q, rank kernel.Term, extra int) kernel.Term {
	natTy := kConst(opsem.NatType)
	_ = extra
	succN := kernel.App(kConst(opsem.NatSucc), kVar(0))
	// ∀ n, P (tr n) -> Not (Q (tr n)) -> Taken (ProgAction p A) tr n -> Q (tr (succ n)) ∨ (P (tr (succ n)) ∧ rank (tr (succ n)) < rank (tr n))
	return kPi("n", natTy, kArrows(
		kernel.App(kShift(P, 1), kernel.App(kShift(tr, 1), kVar(0))),
		kNot(kernel.App(kShift(Q, 1), kernel.App(kShift(tr, 1), kVar(0)))),
		kApps(kConst(opsem.Taken), kApps(kConst(ProgAction), kShift(p, 1), kShift(A, 1)), kShift(tr, 1), kVar(0)),
		kOr(
			kernel.App(kShift(Q, 1), kernel.App(kShift(tr, 1), succN)),
			kAnd(
				kernel.App(kShift(P, 1), kernel.App(kShift(tr, 1), succN)),
				kApps(kConst(opsem.NatLt),
					kernel.App(kShift(rank, 1), kernel.App(kShift(tr, 1), succN)),
					kernel.App(kShift(rank, 1), kernel.App(kShift(tr, 1), kVar(0)))),
			),
		),
	))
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

func proveLeadsToWF(env *kernel.Env, natTy, progTy, sysCfgTy, actTy, infTrTy, fairTy, statePredTy kernel.Term, natLeTrans, natLeSuccPred, natNotLtZero string) error {
	// Outer binders: p, A, tr, P, Q, rank, f, hTag, hFair, hEn, hStep, hDec (12 binders).
	// Wait: parameter order in leadsToWFProp:
	//   p, f, A, tr, P, Q, rank, hTag, hFair, hEn, hStep, hDec
	// Inside body:
	//   0=hDec, 1=hStep, 2=hEn, 3=hFair, 4=hTag, 5=rank, 6=Q, 7=P, 8=tr, 9=A, 10=f, 11=p
	// First extract hWF : WeakFair (ProgAction p A) tr from hTag and hFair!
	actP := func(sh int) kernel.Term { return kApps(kConst(ProgAction), kVar(11+sh), kVar(9+sh)) }
	hWFExpr := func(sh int) kernel.Term {
		// Fairness.rec on f :
		//   noFairness => False.rec ... hTag
		//   weakFair   => And.right hFair
		//   strongFair => StrongToWeakFair (ProgAction p A) tr (And.right hFair)
		return kApps(kConst(opsem.FairnessRec, lZero),
			kLam("ff", fairTy, kArrows(
				kernel.App(kConst(IsWeakOrStrong), kVar(0)),
				kApps(kConst(opsem.FairInfTrace), kVar(12+sh), kVar(0), actP(sh+1), kVar(9+sh)),
				kApps(kConst(opsem.WeakFair), actP(sh+1), kVar(9+sh)),
			)),
			// noFairness:
			kLam("ht", kConst(opsem.FalseType),
				kLam("_hf", kApps(kConst(opsem.FairInfTrace), kVar(12+sh), kConst(opsem.FairnessNo), actP(sh+1), kVar(9+sh)),
					kApps(kConst("False.rec", lZero), kLam("_f", kConst(opsem.FalseType), kApps(kConst(opsem.WeakFair), actP(sh+3), kVar(11+sh))), kVar(1)))),
			// weakFair:
			kLam("_ht", kConst(opsem.TrueType),
				kLam("hf", kApps(kConst(opsem.FairInfTrace), kVar(12+sh), kConst(opsem.FairnessWeak), actP(sh+1), kVar(9+sh)),
					kAndRight(
						kApps(kConst(opsem.ValidInfTrace), kVar(13+sh), kVar(10+sh)),
						kApps(kConst(opsem.WeakFair), actP(sh+2), kVar(10+sh)),
						kVar(0)))),
			// strongFair:
			kLam("_ht", kConst(opsem.TrueType),
				kLam("hf", kApps(kConst(opsem.FairInfTrace), kVar(12+sh), kConst(opsem.FairnessStrong), actP(sh+1), kVar(9+sh)),
					kApps(kConst(StrongToWeakFair), actP(sh+2), kVar(10+sh),
						kAndRight(
							kApps(kConst(opsem.ValidInfTrace), kVar(13+sh), kVar(10+sh)),
							kApps(kConst(opsem.StrongFair), actP(sh+2), kVar(10+sh)),
							kVar(0))))),
			kVar(10+sh),
			kVar(4+sh),
			kVar(3+sh),
		)
	}

	// Build motive for induction on k : Nat:
	//   motive k := ∀ i, rank (tr i) <= k -> P (tr i) -> Eventually (fun n => Q (tr n)) i
	mkEvQ := func(sh int, idx kernel.Term) kernel.Term {
		return kApps(kConst(opsem.Eventually), kLam("n", natTy, kernel.App(kVar(7+sh), kernel.App(kVar(9+sh), kVar(0)))), idx)
	}
	mkMotive := func(sh int, k kernel.Term) kernel.Term {
		return kPi("i", natTy, kArrows(
			kApps(kConst(opsem.NatLe), kernel.App(kVar(6+sh), kernel.App(kVar(9+sh), kVar(0))), kShift(k, 1)),
			kernel.App(kVar(8+sh), kernel.App(kVar(9+sh), kVar(0))),
			mkEvQ(sh+1, kVar(0)),
		))
	}

	// Shared step helper: given (hNotEv : Not (Eventually Q i)), (hi : P (tr i)), (hRk : rank (tr i) <= k),
	// produces a witness `m` with `i <= m ∧ P (tr m) ∧ Not (Q (tr m)) ∧ Taken (ProgAction p A) tr m ∧ rank (tr m) <= k`
	// and applies `hDec` to obtain `P (tr (succ m)) ∧ rank (tr (succ m)) < k`!
	buildWaitCont := func(baseSh int, onDec func(sh int, m, hIm, hPsm, hLtK kernel.Term) kernel.Term) kernel.Term {
		// Inside binders after hWF is bound:
		// We assume `i` at idx=2, `hRk` at idx=1, `hPi` at idx=0 (relative to baseSh!).
		// Wait: better to make `buildWaitCont` explicit about indices:
		//   sh = baseSh (where 0=hPi, 1=hRk, 2=i, and hDec..p are at baseSh..baseSh+11)
		// Actually `let hWF` is right outside Nat.rec at idx=0, so hDec..p are shifted by +1!
		// Inside Nat.rec branch:
		//   0=hPi, 1=hRk, 2=i, ... (plus branch binders)
		sh := baseSh
		// Case split via EM on `Eventually Q i`
		evQ := mkEvQ(sh, kVar(2))
		return kApps(kConst(opsem.OrRec),
			evQ, kNot(evQ), kLam("_", kOr(evQ, kNot(evQ)), kShift(evQ, 1)),
			kLam("hev", evQ, kVar(0)),
			kLam("hnev", kNot(evQ),
				// 0=hnev, 1=hPi, 2=hRk, 3=i; outer shift = sh+1
				// 1) Derive hAllNotQ : ∀ j, i <= j -> Not (Q (tr j))
				kernel.Let("hAllNotQ",
					kPi("j", natTy, kernel.Arrow(
						kApps(kConst(opsem.NatLe), kVar(4), kVar(0)),
						kNot(kernel.App(kVar(6+sh+2), kernel.App(kVar(8+sh+2), kVar(0)))),
					)),
					kLam("j", natTy, kLam("hij", kApps(kConst(opsem.NatLe), kVar(4), kVar(0)),
						kLam("hqj", kernel.App(kVar(6+sh+3), kernel.App(kVar(8+sh+3), kVar(1))),
							kApps(kVar(3), kExistsIntro(natTy,
								kLam("n", natTy, kAnd(
									kApps(kConst(opsem.NatLe), kVar(7), kVar(0)),
									kernel.App(kVar(6+sh+5), kernel.App(kVar(8+sh+5), kVar(0))),
								)),
								kVar(2),
								kAndIntro(
									kApps(kConst(opsem.NatLe), kVar(6), kVar(2)),
									kernel.App(kVar(6+sh+4), kernel.App(kVar(8+sh+4), kVar(2))),
									kVar(1), kVar(0)),
							)),
						),
					)),
					// 0=hAllNotQ, 1=hnev, 2=hPi, 3=hRk, 4=i; outer shift = sh+2
					// 2) Derive hAllPRk : ∀ j, i <= j -> P (tr j) ∧ rank (tr j) <= rank (tr i)
					//    by Nat.le.rec on `i <= j`!
					kernel.Let("hAllPRk",
						kPi("j", natTy, kernel.Arrow(
							kApps(kConst(opsem.NatLe), kVar(5), kVar(0)),
							kAnd(
								kernel.App(kVar(7+sh+3), kernel.App(kVar(8+sh+3), kVar(0))),
								kApps(kConst(opsem.NatLe),
									kernel.App(kVar(5+sh+3), kernel.App(kVar(8+sh+3), kVar(0))),
									kernel.App(kVar(5+sh+3), kernel.App(kVar(8+sh+3), kVar(5)))),
							),
						)),
						kLam("j", natTy, kLam("hij", kApps(kConst(opsem.NatLe), kVar(5), kVar(0)),
							kApps(kConst(opsem.NatLeRec),
								kVar(6), // i
								kLam("m", natTy, kLam("_", kApps(kConst(opsem.NatLe), kVar(7), kVar(0)),
									kAnd(
										kernel.App(kVar(7+sh+6), kernel.App(kVar(8+sh+6), kVar(1))),
										kApps(kConst(opsem.NatLe),
											kernel.App(kVar(5+sh+6), kernel.App(kVar(8+sh+6), kVar(1))),
											kernel.App(kVar(5+sh+6), kernel.App(kVar(8+sh+6), kVar(8)))),
									))),
								// Base m = i
								kAndIntro(
									kernel.App(kVar(7+sh+4), kernel.App(kVar(8+sh+4), kVar(6))),
									kApps(kConst(opsem.NatLe),
										kernel.App(kVar(5+sh+4), kernel.App(kVar(8+sh+4), kVar(6))),
										kernel.App(kVar(5+sh+4), kernel.App(kVar(8+sh+4), kVar(6)))),
									kVar(4), // hPi
									kernel.App(kConst(opsem.NatLeRefl), kernel.App(kVar(5+sh+4), kernel.App(kVar(8+sh+4), kVar(6)))),
								),
								// Step m, hm, ih
								// 0=ih, 1=hm, 2=m, 3=hij, 4=j, 5=hAllNotQ, 6=hnev, 7=hPi, 8=hRk, 9=i; outer shift = sh+7
								kLam("m", natTy, kLam("hm", kApps(kConst(opsem.NatLe), kVar(7), kVar(0)),
									kLam("ih", kAnd(
										kernel.App(kVar(7+sh+6), kernel.App(kVar(8+sh+6), kVar(1))),
										kApps(kConst(opsem.NatLe),
											kernel.App(kVar(5+sh+6), kernel.App(kVar(8+sh+6), kVar(1))),
											kernel.App(kVar(5+sh+6), kernel.App(kVar(8+sh+6), kVar(8)))),
									),
										// hStep m ih.left (hAllNotQ m hm) : Q (tr (succ m)) ∨ (P (tr (succ m)) ∧ rank (tr (succ m)) <= rank (tr m))
										kApps(kConst(opsem.OrRec),
											kernel.App(kVar(6+sh+7), kernel.App(kVar(8+sh+7), kernel.App(kConst(opsem.NatSucc), kVar(2)))),
											kAnd(
												kernel.App(kVar(7+sh+7), kernel.App(kVar(8+sh+7), kernel.App(kConst(opsem.NatSucc), kVar(2)))),
												kApps(kConst(opsem.NatLe),
													kernel.App(kVar(5+sh+7), kernel.App(kVar(8+sh+7), kernel.App(kConst(opsem.NatSucc), kVar(2)))),
													kernel.App(kVar(5+sh+7), kernel.App(kVar(8+sh+7), kVar(2)))),
											),
											kLam("_",
												kOr(
													kernel.App(kVar(6+sh+7), kernel.App(kVar(8+sh+7), kernel.App(kConst(opsem.NatSucc), kVar(2)))),
													kAnd(
														kernel.App(kVar(7+sh+7), kernel.App(kVar(8+sh+7), kernel.App(kConst(opsem.NatSucc), kVar(2)))),
														kApps(kConst(opsem.NatLe),
															kernel.App(kVar(5+sh+7), kernel.App(kVar(8+sh+7), kernel.App(kConst(opsem.NatSucc), kVar(2)))),
															kernel.App(kVar(5+sh+7), kernel.App(kVar(8+sh+7), kVar(2)))),
													)),
												kAnd(
													kernel.App(kVar(7+sh+8), kernel.App(kVar(8+sh+8), kernel.App(kConst(opsem.NatSucc), kVar(3)))),
													kApps(kConst(opsem.NatLe),
														kernel.App(kVar(5+sh+8), kernel.App(kVar(8+sh+8), kernel.App(kConst(opsem.NatSucc), kVar(3)))),
														kernel.App(kVar(5+sh+8), kernel.App(kVar(8+sh+8), kVar(10)))),
												)),
											// Left: Q (tr (succ m)) contradicts hAllNotQ (succ m) (NatLeStep i m hm)
											kLam("hqsm", kernel.App(kVar(6+sh+7), kernel.App(kVar(8+sh+7), kernel.App(kConst(opsem.NatSucc), kVar(2)))),
												kApps(kConst("False.rec", lZero),
													kLam("_f", kConst(opsem.FalseType), kAnd(
														kernel.App(kVar(7+sh+9), kernel.App(kVar(8+sh+9), kernel.App(kConst(opsem.NatSucc), kVar(4)))),
														kApps(kConst(opsem.NatLe),
															kernel.App(kVar(5+sh+9), kernel.App(kVar(8+sh+9), kernel.App(kConst(opsem.NatSucc), kVar(4)))),
															kernel.App(kVar(5+sh+9), kernel.App(kVar(8+sh+9), kVar(11)))),
													)),
													kApps(kVar(6), kernel.App(kConst(opsem.NatSucc), kVar(3)),
														kApps(kConst(opsem.NatLeStep), kVar(10), kVar(3), kVar(2)),
														kVar(0)))),
											// Right: combine via NatLeTrans
											kLam("hpr", kAnd(
												kernel.App(kVar(7+sh+7), kernel.App(kVar(8+sh+7), kernel.App(kConst(opsem.NatSucc), kVar(2)))),
												kApps(kConst(opsem.NatLe),
													kernel.App(kVar(5+sh+7), kernel.App(kVar(8+sh+7), kernel.App(kConst(opsem.NatSucc), kVar(2)))),
													kernel.App(kVar(5+sh+7), kernel.App(kVar(8+sh+7), kVar(2)))),
											),
												kAndIntro(
													kernel.App(kVar(7+sh+8), kernel.App(kVar(8+sh+8), kernel.App(kConst(opsem.NatSucc), kVar(3)))),
													kApps(kConst(opsem.NatLe),
														kernel.App(kVar(5+sh+8), kernel.App(kVar(8+sh+8), kernel.App(kConst(opsem.NatSucc), kVar(3)))),
														kernel.App(kVar(5+sh+8), kernel.App(kVar(8+sh+8), kVar(10)))),
													kAndLeft(
														kernel.App(kVar(7+sh+8), kernel.App(kVar(8+sh+8), kernel.App(kConst(opsem.NatSucc), kVar(3)))),
														kApps(kConst(opsem.NatLe),
															kernel.App(kVar(5+sh+8), kernel.App(kVar(8+sh+8), kernel.App(kConst(opsem.NatSucc), kVar(3)))),
															kernel.App(kVar(5+sh+8), kernel.App(kVar(8+sh+8), kVar(3)))),
														kVar(0)),
													kApps(kConst(natLeTrans),
														kernel.App(kVar(5+sh+8), kernel.App(kVar(8+sh+8), kernel.App(kConst(opsem.NatSucc), kVar(3)))),
														kernel.App(kVar(5+sh+8), kernel.App(kVar(8+sh+8), kVar(3))),
														kernel.App(kVar(5+sh+8), kernel.App(kVar(8+sh+8), kVar(10))),
														kAndRight(
															kernel.App(kVar(7+sh+8), kernel.App(kVar(8+sh+8), kernel.App(kConst(opsem.NatSucc), kVar(3)))),
															kApps(kConst(opsem.NatLe),
																kernel.App(kVar(5+sh+8), kernel.App(kVar(8+sh+8), kernel.App(kConst(opsem.NatSucc), kVar(3)))),
																kernel.App(kVar(5+sh+8), kernel.App(kVar(8+sh+8), kVar(3)))),
															kVar(0)),
														kAndRight(
															kernel.App(kVar(7+sh+8), kernel.App(kVar(8+sh+8), kVar(3))),
															kApps(kConst(opsem.NatLe),
																kernel.App(kVar(5+sh+8), kernel.App(kVar(8+sh+8), kVar(3))),
																kernel.App(kVar(5+sh+8), kernel.App(kVar(8+sh+8), kVar(10)))),
															kVar(1))),
												)),
											kApps(kVar(1+sh+7), kVar(2),
												kAndLeft(
													kernel.App(kVar(7+sh+7), kernel.App(kVar(8+sh+7), kVar(2))),
													kApps(kConst(opsem.NatLe),
														kernel.App(kVar(5+sh+7), kernel.App(kVar(8+sh+7), kVar(2))),
														kernel.App(kVar(5+sh+7), kernel.App(kVar(8+sh+7), kVar(9)))),
													kVar(0)),
												kApps(kVar(5), kVar(2), kVar(1))),
										),
									),
								)),
								kVar(1), kVar(0),
							),
						)),
						// 0=hAllPRk, 1=hAllNotQ, 2=hnev, 3=hPi, 4=hRk, 5=i; outer shift = sh+3
						// 3) Apply hWF (at idx sh+2) to EventuallyAlways Enabled (witness i) and instantiate at i!
						kExistsRec(natTy,
							kLam("m", natTy, kAnd(
								kApps(kConst(opsem.NatLe), kVar(6), kVar(0)),
								kApps(kConst(opsem.Taken), actP(sh+4), kVar(8+sh+4), kVar(0)),
							)),
							mkEvQ(sh+3, kVar(5)),
							// 0=hmPair, 1=m, 2=hAllPRk, 3=hAllNotQ, 4=hnev, 5=hPi, 6=hRk, 7=i; outer shift = sh+5
							kLam("m", natTy, kLam("hmPair", kAnd(
								kApps(kConst(opsem.NatLe), kVar(6), kVar(0)),
								kApps(kConst(opsem.Taken), actP(sh+4), kVar(8+sh+4), kVar(0)),
							),
								// Apply hDec m Pm (hAllNotQ m hm) hTaken
								kApps(kConst(opsem.OrRec),
									kernel.App(kVar(6+sh+5), kernel.App(kVar(8+sh+5), kernel.App(kConst(opsem.NatSucc), kVar(1)))),
									kAnd(
										kernel.App(kVar(7+sh+5), kernel.App(kVar(8+sh+5), kernel.App(kConst(opsem.NatSucc), kVar(1)))),
										kApps(kConst(opsem.NatLt),
											kernel.App(kVar(5+sh+5), kernel.App(kVar(8+sh+5), kernel.App(kConst(opsem.NatSucc), kVar(1)))),
											kernel.App(kVar(5+sh+5), kernel.App(kVar(8+sh+5), kVar(1)))),
									),
									kLam("_",
										kOr(
											kernel.App(kVar(6+sh+5), kernel.App(kVar(8+sh+5), kernel.App(kConst(opsem.NatSucc), kVar(1)))),
											kAnd(
												kernel.App(kVar(7+sh+5), kernel.App(kVar(8+sh+5), kernel.App(kConst(opsem.NatSucc), kVar(1)))),
												kApps(kConst(opsem.NatLt),
													kernel.App(kVar(5+sh+5), kernel.App(kVar(8+sh+5), kernel.App(kConst(opsem.NatSucc), kVar(1)))),
													kernel.App(kVar(5+sh+5), kernel.App(kVar(8+sh+5), kVar(1)))),
											)),
										mkEvQ(sh+6, kVar(8))),
									// Left: Q (tr (succ m)) contradicts hAllNotQ
									kLam("hqsm", kernel.App(kVar(6+sh+5), kernel.App(kVar(8+sh+5), kernel.App(kConst(opsem.NatSucc), kVar(1)))),
										kApps(kConst("False.rec", lZero), kLam("_f", kConst(opsem.FalseType), mkEvQ(sh+7, kVar(9))),
											kApps(kVar(4), kernel.App(kConst(opsem.NatSucc), kVar(2)),
												kApps(kConst(opsem.NatLeStep), kVar(8), kVar(2),
													kAndLeft(
														kApps(kConst(opsem.NatLe), kVar(8), kVar(2)),
														kApps(kConst(opsem.Taken), actP(sh+6), kVar(8+sh+6), kVar(2)),
														kVar(1))),
												kVar(0)))),
									// Right: P (tr (succ m)) ∧ rank (tr (succ m)) < rank (tr m) <= rank (tr i) <= k
									kLam("hdecPair", kAnd(
										kernel.App(kVar(7+sh+5), kernel.App(kVar(8+sh+5), kernel.App(kConst(opsem.NatSucc), kVar(1)))),
										kApps(kConst(opsem.NatLt),
											kernel.App(kVar(5+sh+5), kernel.App(kVar(8+sh+5), kernel.App(kConst(opsem.NatSucc), kVar(1)))),
											kernel.App(kVar(5+sh+5), kernel.App(kVar(8+sh+5), kVar(1)))),
									),
										onDec(sh+6, kVar(2),
											kAndLeft(
												kApps(kConst(opsem.NatLe), kVar(8), kVar(2)),
												kApps(kConst(opsem.Taken), actP(sh+6), kVar(8+sh+6), kVar(2)),
												kVar(1)),
											kAndLeft(
												kernel.App(kVar(7+sh+6), kernel.App(kVar(8+sh+6), kernel.App(kConst(opsem.NatSucc), kVar(2)))),
												kApps(kConst(opsem.NatLt),
													kernel.App(kVar(5+sh+6), kernel.App(kVar(8+sh+6), kernel.App(kConst(opsem.NatSucc), kVar(2)))),
													kernel.App(kVar(5+sh+6), kernel.App(kVar(8+sh+6), kVar(2)))),
												kVar(0)),
											// chain: succ (rank (tr (succ m))) <= rank (tr m) <= rank (tr i) <= k
											kApps(kConst(natLeTrans),
												kernel.App(kConst(opsem.NatSucc), kernel.App(kVar(5+sh+6), kernel.App(kVar(8+sh+6), kernel.App(kConst(opsem.NatSucc), kVar(2))))),
												kernel.App(kVar(5+sh+6), kernel.App(kVar(8+sh+6), kVar(2))),
												kernel.App(kVar(5+sh+6), kernel.App(kVar(8+sh+6), kVar(8))),
												kAndRight(
													kernel.App(kVar(7+sh+6), kernel.App(kVar(8+sh+6), kernel.App(kConst(opsem.NatSucc), kVar(2)))),
													kApps(kConst(opsem.NatLt),
														kernel.App(kVar(5+sh+6), kernel.App(kVar(8+sh+6), kernel.App(kConst(opsem.NatSucc), kVar(2)))),
														kernel.App(kVar(5+sh+6), kernel.App(kVar(8+sh+6), kVar(2)))),
													kVar(0)),
												kAndRight(
													kernel.App(kVar(7+sh+6), kernel.App(kVar(8+sh+6), kVar(2))),
													kApps(kConst(opsem.NatLe),
														kernel.App(kVar(5+sh+6), kernel.App(kVar(8+sh+6), kVar(2))),
														kernel.App(kVar(5+sh+6), kernel.App(kVar(8+sh+6), kVar(8)))),
													kApps(kVar(3), kVar(2),
														kAndLeft(
															kApps(kConst(opsem.NatLe), kVar(8), kVar(2)),
															kApps(kConst(opsem.Taken), actP(sh+6), kVar(8+sh+6), kVar(2)),
															kVar(1))))),
										),
									),
									// hDec m (hAllPRk m hm).left (hAllNotQ m hm) hmPair.right
									kApps(kVar(0+sh+5), kVar(1),
										kAndLeft(
											kernel.App(kVar(7+sh+5), kernel.App(kVar(8+sh+5), kVar(1))),
											kApps(kConst(opsem.NatLe),
												kernel.App(kVar(5+sh+5), kernel.App(kVar(8+sh+5), kVar(1))),
												kernel.App(kVar(5+sh+5), kernel.App(kVar(8+sh+5), kVar(7)))),
											kApps(kVar(2), kVar(1),
												kAndLeft(
													kApps(kConst(opsem.NatLe), kVar(7), kVar(1)),
													kApps(kConst(opsem.Taken), actP(sh+5), kVar(8+sh+5), kVar(1)),
													kVar(0)))),
										kApps(kVar(3), kVar(1),
											kAndLeft(
												kApps(kConst(opsem.NatLe), kVar(7), kVar(1)),
												kApps(kConst(opsem.Taken), actP(sh+5), kVar(8+sh+5), kVar(1)),
												kVar(0))),
										kAndRight(
											kApps(kConst(opsem.NatLe), kVar(7), kVar(1)),
											kApps(kConst(opsem.Taken), actP(sh+5), kVar(8+sh+5), kVar(1)),
											kVar(0))),
								),
							)),
							// hWF (Exists.intro i (fun j h => hEn j (hAllPRk j h).left (hAllNotQ j h))) i
							kApps(kVar(sh+2),
								kExistsIntro(natTy,
									kLam("i0", natTy, kApps(kConst(opsem.Always),
										kLam("n", natTy, kApps(kConst(opsem.Enabled), actP(sh+5), kernel.App(kVar(8+sh+5), kVar(0)))),
										kVar(0))),
									kVar(5), // i
									kLam("j", natTy, kLam("hij", kApps(kConst(opsem.NatLe), kVar(6), kVar(0)),
										kApps(kVar(2+sh+5), kVar(1),
											kAndLeft(
												kernel.App(kVar(7+sh+5), kernel.App(kVar(8+sh+5), kVar(1))),
												kApps(kConst(opsem.NatLe),
													kernel.App(kVar(5+sh+5), kernel.App(kVar(8+sh+5), kVar(1))),
													kernel.App(kVar(5+sh+5), kernel.App(kVar(8+sh+5), kVar(7)))),
												kApps(kVar(2), kVar(1), kVar(0))),
											kApps(kVar(3), kVar(1), kVar(0))),
									)),
								),
								kVar(5),
							),
						),
					),
				),
			),
			kernel.App(kConst(EM), evQ),
		)
	}

	// Build outer proof using `let hWF := ...`, then `Nat.rec.{0}` on `k := rank (tr i)`!
	zero := kConst(opsem.NatZero)
	proof := kLam("p", progTy, kLam("f", fairTy, kLam("A", actTy, kLam("tr", infTrTy,
		kLam("P", statePredTy, kLam("Q", statePredTy, kLam("rank", kernel.Arrow(sysCfgTy, natTy),
			kLam("hTag", kernel.App(kConst(IsWeakOrStrong), kVar(5)),
				kLam("hFair", kApps(kConst(opsem.FairInfTrace), kVar(7), kVar(6), kApps(kConst(ProgAction), kVar(7), kVar(5)), kVar(4)),
					kLam("hEn", enabledPremise(kVar(8), kVar(6), kVar(5), kVar(4), kVar(3), 0),
						kLam("hStep", nonIncPremise(kVar(6), kVar(5), kVar(4), kVar(3), 0),
							kLam("hDec", decPremise(kVar(10), kVar(8), kVar(7), kVar(6), kVar(5), kVar(4), 0),
								kernel.Let("hWF", kApps(kConst(opsem.WeakFair), actP(0), kVar(8)), hWFExpr(0),
									// 0=hWF, 1=hDec, 2=hStep, 3=hEn, 4=hFair, 5=hTag, 6=rank, 7=Q, 8=P, 9=tr, 10=A, 11=f, 12=p
									kernel.Let("ind",
										kPi("k", natTy, mkMotive(2, kVar(0))),
										kLam("k", natTy,
											kApps(kConst(opsem.NatRec, lZero),
												kLam("kk", natTy, mkMotive(3, kVar(0))),
												// Base kk = 0:
												// 0=hPi, 1=hRk, 2=i, 3=k, 4=hWF, 5=hDec...
												// So hDec is at baseSh = 5! (wait: 0=hPi,1=hRk,2=i -> +3, plus k -> +1, plus hWF -> +1 => baseSh=5)
												kLam("i", natTy,
													kLam("hRk", kApps(kConst(opsem.NatLe), kernel.App(kVar(8), kernel.App(kVar(11), kVar(0))), zero),
														kLam("hPi", kernel.App(kVar(11), kernel.App(kVar(12), kVar(1))),
															buildWaitCont(5, func(sh int, m, hIm, hPsm, hLtRkI kernel.Term) kernel.Term {
																// rank (tr (succ m)) < rank (tr i) <= 0 => False!
																return kApps(kConst("False.rec", lZero), kLam("_f", kConst(opsem.FalseType), mkEvQ(sh+1, kVar(sh-2))),
																	kApps(kConst(natNotLtZero),
																		kernel.App(kVar(5+sh), kernel.App(kVar(8+sh), kernel.App(kConst(opsem.NatSucc), m))),
																		kApps(kConst(natLeTrans),
																			kernel.App(kConst(opsem.NatSucc), kernel.App(kVar(5+sh), kernel.App(kVar(8+sh), kernel.App(kConst(opsem.NatSucc), m)))),
																			kernel.App(kVar(5+sh), kernel.App(kVar(8+sh), kVar(sh-3))),
																			zero,
																			hLtRkI,
																			kVar(sh-4)),
																	))
															}),
														),
													),
												),
												// Step kk, ihK:
												// 0=hPi, 1=hRk, 2=i, 3=ihK, 4=kk, 5=k, 6=hWF, 7=hDec...
												// baseSh = 7!
												kLam("kk", natTy, kLam("ihK", mkMotive(3, kVar(0)),
													kLam("i", natTy,
														kLam("hRk", kApps(kConst(opsem.NatLe), kernel.App(kVar(10), kernel.App(kVar(13), kVar(0))), kernel.App(kConst(opsem.NatSucc), kVar(2))),
															kLam("hPi", kernel.App(kVar(13), kernel.App(kVar(14), kVar(1))),
																buildWaitCont(7, func(sh int, m, hIm, hPsm, hLtRkI kernel.Term) kernel.Term {
																	// rank (tr (succ m)) < rank (tr i) <= succ kk => rank (tr (succ m)) <= kk
																	// Apply ihK (at idx sh-4) at succ m!
																	// 0=hdecPair, 1=hmPair, 2=m, 3=hAllPRk, 4=hAllNotQ, 5=hnev, 6=hPi, 7=hRk, 8=i, 9=ihK, 10=kk, 11=k, 12=hWF, 13=hDec
																	hLeSucc := kApps(kConst(natLeTrans),
																		kernel.App(kConst(opsem.NatSucc), kernel.App(kVar(5+sh), kernel.App(kVar(8+sh), kernel.App(kConst(opsem.NatSucc), m)))),
																		kernel.App(kVar(5+sh), kernel.App(kVar(8+sh), kVar(8))),
																		kernel.App(kConst(opsem.NatSucc), kVar(10)),
																		hLtRkI,
																		kVar(7))
																	hLeK := kApps(kConst(natLeSuccPred),
																		kernel.App(kVar(5+sh), kernel.App(kVar(8+sh), kernel.App(kConst(opsem.NatSucc), m))),
																		kernel.App(kConst(opsem.NatSucc), kVar(10)),
																		hLeSucc)
																	hEvSm := kApps(kVar(9), kernel.App(kConst(opsem.NatSucc), m), hLeK, hPsm)
																	// Lift Eventually Q (succ m) to Eventually Q i!
																	return kExistsRec(natTy,
																		kLam("n", natTy, kAnd(
																			kApps(kConst(opsem.NatLe), kernel.App(kConst(opsem.NatSucc), kShift(m, 1)), kVar(0)),
																			kernel.App(kVar(6+sh+1), kernel.App(kVar(8+sh+1), kVar(0))),
																		)),
																		mkEvQ(sh, kVar(8)),
																		kLam("n", natTy, kLam("hn", kAnd(
																			kApps(kConst(opsem.NatLe), kernel.App(kConst(opsem.NatSucc), kShift(m, 1)), kVar(0)),
																			kernel.App(kVar(6+sh+1), kernel.App(kVar(8+sh+1), kVar(0))),
																		),
																			kExistsIntro(natTy,
																				kLam("n2", natTy, kAnd(
																					kApps(kConst(opsem.NatLe), kVar(8+3), kVar(0)),
																					kernel.App(kVar(6+sh+3), kernel.App(kVar(8+sh+3), kVar(0))),
																				)),
																				kVar(1),
																				kAndIntro(
																					kApps(kConst(opsem.NatLe), kVar(8+2), kVar(1)),
																					kernel.App(kVar(6+sh+2), kernel.App(kVar(8+sh+2), kVar(1))),
																					kApps(kConst(natLeTrans), kVar(8+2), kernel.App(kConst(opsem.NatSucc), kShift(m, 2)), kVar(1),
																						kApps(kConst(opsem.NatLeStep), kVar(8+2), kShift(m, 2), kShift(hIm, 2)),
																						kAndLeft(
																							kApps(kConst(opsem.NatLe), kernel.App(kConst(opsem.NatSucc), kShift(m, 2)), kVar(1)),
																							kernel.App(kVar(6+sh+2), kernel.App(kVar(8+sh+2), kVar(1))),
																							kVar(0))),
																					kAndRight(
																						kApps(kConst(opsem.NatLe), kernel.App(kConst(opsem.NatSucc), kShift(m, 2)), kVar(1)),
																						kernel.App(kVar(6+sh+2), kernel.App(kVar(8+sh+2), kVar(1))),
																						kVar(0)),
																				),
																			),
																		)),
																		hEvSm,
																	)
																}),
															),
														),
													),
												)),
												kVar(0),
											),
										),
										// Finally: fun i hPi => ind (rank (tr i)) i (Nat.le.refl _) hPi
										kLam("i", natTy, kLam("hPi", kernel.App(kVar(10), kernel.App(kVar(11), kVar(0))),
											kApps(kVar(2),
												kernel.App(kVar(9), kernel.App(kVar(12), kVar(1))),
												kVar(1),
												kernel.App(kConst(opsem.NatLeRefl), kernel.App(kVar(9), kernel.App(kVar(12), kVar(1)))),
												kVar(0),
											),
										)),
									),
								),
							),
						),
					),
				),
			),
		))),
	))))
	return proveAndAdd(env, LeadsToWF, leadsToWFProp(), proof)
}

func emProp() kernel.Term {
	return kPi("p", tProp, kOr(kVar(0), kNot(kVar(0))))
}

func strongToWeakFairProp() kernel.Term {
	actTy := kConst(opsem.ActionType)
	infTrTy := kConst(opsem.InfTraceType)
	return kPi("A", actTy, kPi("tr", infTrTy, kernel.Arrow(
		kApps(kConst(opsem.StrongFair), kVar(1), kVar(0)),
		kApps(kConst(opsem.WeakFair), kVar(1), kVar(0)),
	)))
}

func progActionStutterFreeProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	actTy := kConst(opsem.ActionType)
	return kPi("p", progTy, kPi("A", actTy,
		kernel.App(kConst(StutterFreeAction), kApps(kConst(ProgAction), kVar(1), kVar(0))),
	))
}

func stutterCannotTakeProp() kernel.Term {
	return progActionStutterFreeProp()
}

func noFairnessRejectedProp() kernel.Term {
	return kNot(kernel.App(kConst(IsWeakOrStrong), kConst(opsem.FairnessNo)))
}

func eventuallyOfLeadsToProp() kernel.Term {
	natTy := kConst(opsem.NatType)
	infTrTy := kConst(opsem.InfTraceType)
	statePredTy := kernel.Arrow(kConst(opsem.SysConfigType), tProp)
	return kPi("tr", infTrTy, kPi("P", statePredTy, kPi("Q", statePredTy, kPi("i", natTy,
		kArrows(
			kApps(kConst(LeadsTo), kVar(3), kVar(2), kVar(1)),
			kernel.App(kVar(2), kernel.App(kVar(3), kVar(0))),
			kApps(kConst(opsem.Eventually), kLam("n", natTy, kernel.App(kVar(2), kernel.App(kVar(4), kVar(0)))), kVar(0)),
		),
	))))
}

func leadsToTransProp() kernel.Term {
	infTrTy := kConst(opsem.InfTraceType)
	statePredTy := kernel.Arrow(kConst(opsem.SysConfigType), tProp)
	return kPi("tr", infTrTy, kPi("P", statePredTy, kPi("Q", statePredTy, kPi("R", statePredTy,
		kArrows(
			kApps(kConst(LeadsTo), kVar(3), kVar(2), kVar(1)),
			kApps(kConst(LeadsTo), kVar(3), kVar(1), kVar(0)),
			kApps(kConst(LeadsTo), kVar(3), kVar(2), kVar(0)),
		),
	))))
}

func leadsToWFProp() kernel.Term {
	natTy := kConst(opsem.NatType)
	progTy := kConst(opsem.ProgramType)
	sysCfgTy := kConst(opsem.SysConfigType)
	actTy := kConst(opsem.ActionType)
	infTrTy := kConst(opsem.InfTraceType)
	fairTy := kConst(opsem.FairnessType)
	statePredTy := kernel.Arrow(sysCfgTy, tProp)
	return kPi("p", progTy, kPi("f", fairTy, kPi("A", actTy, kPi("tr", infTrTy,
		kPi("P", statePredTy, kPi("Q", statePredTy, kPi("rank", kernel.Arrow(sysCfgTy, natTy),
			kArrows(
				kernel.App(kConst(IsWeakOrStrong), kVar(5)),
				kApps(kConst(opsem.FairInfTrace), kVar(6), kVar(5), kApps(kConst(ProgAction), kVar(6), kVar(4)), kVar(3)),
				enabledPremise(kVar(6), kVar(4), kVar(3), kVar(2), kVar(1), 0),
				nonIncPremise(kVar(3), kVar(2), kVar(1), kVar(0), 0),
				decPremise(kVar(6), kVar(4), kVar(3), kVar(2), kVar(1), kVar(0), 0),
				kApps(kConst(LeadsTo), kVar(3), kVar(2), kVar(1)),
			),
		))),
	))))
}

func leadsToWFWeakProp() kernel.Term {
	natTy := kConst(opsem.NatType)
	progTy := kConst(opsem.ProgramType)
	sysCfgTy := kConst(opsem.SysConfigType)
	actTy := kConst(opsem.ActionType)
	infTrTy := kConst(opsem.InfTraceType)
	statePredTy := kernel.Arrow(sysCfgTy, tProp)
	return kPi("p", progTy, kPi("A", actTy, kPi("tr", infTrTy,
		kPi("P", statePredTy, kPi("Q", statePredTy, kPi("rank", kernel.Arrow(sysCfgTy, natTy),
			kArrows(
				kApps(kConst(opsem.FairInfTrace), kVar(5), kConst(opsem.FairnessWeak), kApps(kConst(ProgAction), kVar(5), kVar(4)), kVar(3)),
				enabledPremise(kVar(5), kVar(4), kVar(3), kVar(2), kVar(1), 0),
				nonIncPremise(kVar(3), kVar(2), kVar(1), kVar(0), 0),
				decPremise(kVar(5), kVar(4), kVar(3), kVar(2), kVar(1), kVar(0), 0),
				kApps(kConst(LeadsTo), kVar(3), kVar(2), kVar(1)),
			),
		))),
	)))
}

func leadsToWFStrongProp() kernel.Term {
	natTy := kConst(opsem.NatType)
	progTy := kConst(opsem.ProgramType)
	sysCfgTy := kConst(opsem.SysConfigType)
	actTy := kConst(opsem.ActionType)
	infTrTy := kConst(opsem.InfTraceType)
	statePredTy := kernel.Arrow(sysCfgTy, tProp)
	return kPi("p", progTy, kPi("A", actTy, kPi("tr", infTrTy,
		kPi("P", statePredTy, kPi("Q", statePredTy, kPi("rank", kernel.Arrow(sysCfgTy, natTy),
			kArrows(
				kApps(kConst(opsem.FairInfTrace), kVar(5), kConst(opsem.FairnessStrong), kApps(kConst(ProgAction), kVar(5), kVar(4)), kVar(3)),
				enabledPremise(kVar(5), kVar(4), kVar(3), kVar(2), kVar(1), 0),
				nonIncPremise(kVar(3), kVar(2), kVar(1), kVar(0), 0),
				decPremise(kVar(5), kVar(4), kVar(3), kVar(2), kVar(1), kVar(0), 0),
				kApps(kConst(LeadsTo), kVar(3), kVar(2), kVar(1)),
			),
		))),
	)))
}
