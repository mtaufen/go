// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package rel formalizes a direct, stratified Phase 1 relational verification
// logic (2-trace and k-trace RelHoare, Declassify weakening, simulation-based
// RefinesSim/RefinesFinSim, and nominally distinct Assume1Contract vs
// AssumeRelContract preventing Trap #8 / the Refinement Paradox) inside
// cmd/verify's DTT kernel with zero logic axioms.
package rel

import (
	"fmt"

	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/opsem"
)

// Exported kernel declaration names registered by Register.
const (
	RelPredType  = "Rel.RelPred"
	KRelPredType = "Rel.KRelPred"
	KTracesType  = "Rel.KTraces"

	RelAnd    = "Rel.RelAnd"
	RelHoare  = "Rel.RelHoare"
	RelHoareK = "Rel.RelHoareK"
	UnarySafe = "Rel.UnarySafe"

	// Nominally distinct inductive contract types (Trap #8 safeguard):
	// Assume1Contract CANNOT unify with AssumeRelContract in the DTT kernel.
	Assume1Contract       = "Rel.Assume1Contract"
	Assume1ContractMk     = "Rel.Assume1Contract.mk"
	Assume1ContractRec    = "Rel.Assume1Contract.rec"
	AssumeRelContract     = "Rel.AssumeRelContract"
	AssumeRelContractMk   = "Rel.AssumeRelContract.mk"
	AssumeRelContractRec  = "Rel.AssumeRelContract.rec"
	AssumeRelKContract    = "Rel.AssumeRelKContract"
	AssumeRelKContractMk  = "Rel.AssumeRelKContract.mk"
	AssumeRelKContractRec = "Rel.AssumeRelKContract.rec"

	// Simulation predicates and Subtype witness wrapper.
	Subtype      = "Rel.Subtype"
	SubtypeMk    = "Rel.Subtype.mk"
	SubtypeRec   = "Rel.Subtype.rec"
	SubtypeVal   = "Rel.Subtype.val"
	SubtypeProp  = "Rel.Subtype.prop"
	Simulates    = "Rel.Simulates"
	SimulatesFin = "Rel.SimulatesFin"

	// Exported theorems (all proved strictly from opsem, zero logic axioms).
	Apply1Contract       = "Rel.Apply1Contract"
	ApplyRelContract     = "Rel.ApplyRelContract"
	ApplyRelKContract    = "Rel.ApplyRelKContract"
	RelWeaken            = "Rel.RelWeaken"
	Declassify           = "Rel.Declassify"
	RelHoareK2ToRelHoare = "Rel.RelHoareK2ToRelHoare"
	RefinesFinSim        = "Rel.RefinesFinSim"
	RefinesSim           = "Rel.RefinesSim"
)

type thmSpec struct {
	name string
	prop func() kernel.Term
}

var theoremSpecs []thmSpec

func init() {
	theoremSpecs = []thmSpec{
		{Apply1Contract, apply1ContractProp},
		{ApplyRelContract, applyRelContractProp},
		{ApplyRelKContract, applyRelKContractProp},
		{RelWeaken, relWeakenProp},
		{Declassify, declassifyProp},
		{RelHoareK2ToRelHoare, relHoareK2ToRelHoareProp},
		{RefinesFinSim, refinesFinSimProp},
		{RefinesSim, refinesSimProp},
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
			return nil, fmt.Errorf("rel.VerifyTheorems %s: %w", s.name, err)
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

func kAnd(a, b kernel.Term) kernel.Term {
	return kApps(kConst(opsem.And), a, b)
}

func kAndIntro(a, b, ha, hb kernel.Term) kernel.Term {
	return kApps(kConst(opsem.AndIntro), a, b, ha, hb)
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

func kEqSymm(ty, a, b, h kernel.Term) kernel.Term {
	return kApps(kConst("Eq.rec", lOne, lZero),
		ty, a,
		kLam("y", ty, kLam("_", kEq(ty, kShift(a, 1), kVar(0)), kEq(ty, kVar(1), kShift(a, 2)))),
		kEqRefl(ty, a),
		b, h)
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
		return fmt.Errorf("rel: prove %s: %w", name, err)
	}
	if err := env.AddDef(name, prop, proof, nil); err != nil {
		return fmt.Errorf("rel: add %s: %w", name, err)
	}
	return nil
}

// Register defines the Phase 1 relational verification logic strictly from
// opsem definitions inside env. Zero logic axioms are registered.
func Register(env *kernel.Env) error {
	if env == nil {
		return fmt.Errorf("rel: nil kernel environment")
	}

	progTy := kConst(opsem.ProgramType)
	natTy := kConst(opsem.NatType)
	valTy := kConst(opsem.ValType)
	sysCfgTy := kConst(opsem.SysConfigType)
	infTrTy := kConst(opsem.InfTraceType)
	finTrTy := kConst(opsem.FinTraceType)

	// Rel.RelPred := InfTrace -> InfTrace -> Prop
	if err := env.AddDef(RelPredType, tType, kArrows(infTrTy, infTrTy, tProp), nil); err != nil {
		return err
	}
	relPredTy := kConst(RelPredType)

	// Rel.KTraces := Nat -> InfTrace
	if err := env.AddDef(KTracesType, tType, kernel.Arrow(natTy, infTrTy), nil); err != nil {
		return err
	}
	kTracesTy := kConst(KTracesType)

	// Rel.KRelPred := KTraces -> Prop
	if err := env.AddDef(KRelPredType, tType, kernel.Arrow(kTracesTy, tProp), nil); err != nil {
		return err
	}
	kRelPredTy := kConst(KRelPredType)

	// Rel.RelAnd (P Q : RelPred) : RelPred := fun t1 t2 => And (P t1 t2) (Q t1 t2)
	if err := env.AddDef(RelAnd, kArrows(relPredTy, relPredTy, relPredTy),
		kLam("P", relPredTy, kLam("Q", relPredTy,
			kLam("t1", infTrTy, kLam("t2", infTrTy,
				kAnd(kApps(kVar(3), kVar(1), kVar(0)), kApps(kVar(2), kVar(1), kVar(0))),
			)),
		)), nil); err != nil {
		return err
	}

	// Rel.UnarySafe (prog : Program) (P Q : SysConfig -> Prop) : Prop :=
	//   ∀ tr, ValidInfTrace prog tr -> P (tr 0) -> ∀ n, Q (tr n)
	unaryPredTy := kernel.Arrow(sysCfgTy, tProp)
	if err := env.AddDef(UnarySafe, kArrows(progTy, unaryPredTy, unaryPredTy, tProp),
		kLam("p", progTy, kLam("P", unaryPredTy, kLam("Q", unaryPredTy,
			kPi("tr", infTrTy,
				kArrows(
					kApps(kConst(opsem.ValidInfTrace), kVar(3), kVar(0)),
					kernel.App(kVar(2), kernel.App(kVar(0), kConst(opsem.NatZero))),
					kPi("n", natTy, kernel.App(kVar(2), kernel.App(kVar(1), kVar(0)))),
				),
			),
		))), nil); err != nil {
		return err
	}

	// Rel.RelHoare (prog : Program) (P Q : RelPred) : Prop :=
	//   ∀ t1 t2, ValidInfTrace prog t1 -> ValidInfTrace prog t2 -> P t1 t2 -> Q t1 t2
	if err := env.AddDef(RelHoare, kArrows(progTy, relPredTy, relPredTy, tProp),
		kLam("p", progTy, kLam("P", relPredTy, kLam("Q", relPredTy,
			kPi("t1", infTrTy, kPi("t2", infTrTy,
				kArrows(
					kApps(kConst(opsem.ValidInfTrace), kVar(4), kVar(1)),
					kApps(kConst(opsem.ValidInfTrace), kVar(4), kVar(0)),
					kApps(kVar(3), kVar(1), kVar(0)),
					kApps(kVar(2), kVar(1), kVar(0)),
				),
			)),
		))), nil); err != nil {
		return err
	}

	// Rel.RelHoareK (k : Nat) (prog : Program) (P Q : KRelPred) : Prop :=
	//   ∀ trs, (∀ i, Nat.lt i k -> ValidInfTrace prog (trs i)) -> P trs -> Q trs
	if err := env.AddDef(RelHoareK, kArrows(natTy, progTy, kRelPredTy, kRelPredTy, tProp),
		kLam("k", natTy, kLam("p", progTy, kLam("P", kRelPredTy, kLam("Q", kRelPredTy,
			kPi("trs", kTracesTy,
				kArrows(
					kPi("i", natTy, kernel.Arrow(
						kApps(kConst(opsem.NatLt), kVar(0), kVar(5)),
						kApps(kConst(opsem.ValidInfTrace), kVar(4), kernel.App(kVar(1), kVar(0))),
					)),
					kernel.App(kVar(2), kVar(0)),
					kernel.App(kVar(1), kVar(0)),
				),
			),
		)))), nil); err != nil {
		return err
	}

	// Nominally distinct inductive contract types (Trap #8 / Refinement Paradox safeguard).
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      Assume1Contract,
		NumParams: 3,
		Type:      kArrows(progTy, unaryPredTy, unaryPredTy, tProp),
		Ctors: []kernel.CtorDecl{{
			Name: Assume1ContractMk,
			Type: kPi("p", progTy, kPi("P", unaryPredTy, kPi("Q", unaryPredTy,
				kernel.Arrow(
					kApps(kConst(UnarySafe), kVar(2), kVar(1), kVar(0)),
					kApps(kConst(Assume1Contract), kVar(2), kVar(1), kVar(0)),
				),
			))),
		}},
	}); err != nil {
		return err
	}

	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      AssumeRelContract,
		NumParams: 3,
		Type:      kArrows(progTy, relPredTy, relPredTy, tProp),
		Ctors: []kernel.CtorDecl{{
			Name: AssumeRelContractMk,
			Type: kPi("p", progTy, kPi("P", relPredTy, kPi("Q", relPredTy,
				kernel.Arrow(
					kApps(kConst(RelHoare), kVar(2), kVar(1), kVar(0)),
					kApps(kConst(AssumeRelContract), kVar(2), kVar(1), kVar(0)),
				),
			))),
		}},
	}); err != nil {
		return err
	}

	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      AssumeRelKContract,
		NumParams: 4,
		Type:      kArrows(natTy, progTy, kRelPredTy, kRelPredTy, tProp),
		Ctors: []kernel.CtorDecl{{
			Name: AssumeRelKContractMk,
			Type: kPi("k", natTy, kPi("p", progTy, kPi("P", kRelPredTy, kPi("Q", kRelPredTy,
				kernel.Arrow(
					kApps(kConst(RelHoareK), kVar(3), kVar(2), kVar(1), kVar(0)),
					kApps(kConst(AssumeRelKContract), kVar(3), kVar(2), kVar(1), kVar(0)),
				),
			)))),
		}},
	}); err != nil {
		return err
	}

	// Rel.Subtype (α : Type 0) (P : α -> Prop) : Type 0
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      Subtype,
		NumParams: 2,
		Type:      kPi("α", tType, kPi("P", kernel.Arrow(kVar(0), tProp), tType)),
		Ctors: []kernel.CtorDecl{{
			Name: SubtypeMk,
			Type: kPi("α", tType, kPi("P", kernel.Arrow(kVar(0), tProp),
				kPi("val", kVar(1),
					kernel.Arrow(kernel.App(kVar(1), kVar(0)),
						kApps(kConst(Subtype), kVar(2), kVar(1))),
				),
			)),
		}},
	}); err != nil {
		return err
	}

	// Rel.Subtype.val (α : Type 0) (P : α -> Prop) (s : Subtype α P) : α
	if err := env.AddDef(SubtypeVal,
		kPi("α", tType, kPi("P", kernel.Arrow(kVar(0), tProp),
			kernel.Arrow(kApps(kConst(Subtype), kVar(1), kVar(0)), kVar(1)),
		)),
		kLam("α", tType, kLam("P", kernel.Arrow(kVar(0), tProp),
			kLam("s", kApps(kConst(Subtype), kVar(1), kVar(0)),
				kApps(kConst(SubtypeRec, lOne),
					kVar(2), kVar(1),
					kLam("_", kApps(kConst(Subtype), kVar(2), kVar(1)), kVar(3)),
					kLam("v", kVar(2), kLam("_h", kernel.App(kVar(2), kVar(0)), kVar(1))),
					kVar(0),
				),
			),
		)), nil); err != nil {
		return err
	}

	// Rel.Subtype.prop (α : Type 0) (P : α -> Prop) (s : Subtype α P) : P (Subtype.val α P s)
	if err := env.AddDef(SubtypeProp,
		kPi("α", tType, kPi("P", kernel.Arrow(kVar(0), tProp),
			kPi("s", kApps(kConst(Subtype), kVar(1), kVar(0)),
				kernel.App(kVar(1), kApps(kConst(SubtypeVal), kVar(2), kVar(1), kVar(0))),
			),
		)),
		kLam("α", tType, kLam("P", kernel.Arrow(kVar(0), tProp),
			kLam("s", kApps(kConst(Subtype), kVar(1), kVar(0)),
				kApps(kConst(SubtypeRec, lZero),
					kVar(2), kVar(1),
					kLam("x", kApps(kConst(Subtype), kVar(2), kVar(1)),
						kernel.App(kVar(2), kApps(kConst(SubtypeVal), kVar(3), kVar(2), kVar(0)))),
					kLam("v", kVar(2), kLam("h", kernel.App(kVar(2), kVar(0)), kVar(0))),
					kVar(0),
				),
			),
		)), nil); err != nil {
		return err
	}

	// Rel.Simulates (pI pS : Program) (R : SysConfig -> SysConfig -> Prop) : Prop :=
	//   ∀ ci ci' cs, R ci cs -> StepOrStutter pI ci ci' ->
	//     ∃ cs', StepOrStutter pS cs cs' ∧ R ci' cs'
	simRelTy := kArrows(sysCfgTy, sysCfgTy, tProp)
	if err := env.AddDef(Simulates, kArrows(progTy, progTy, simRelTy, tProp),
		kLam("pI", progTy, kLam("pS", progTy, kLam("R", simRelTy,
			kPi("ci", sysCfgTy, kPi("ci'", sysCfgTy, kPi("cs", sysCfgTy,
				kArrows(
					kApps(kVar(3), kVar(2), kVar(0)),
					kApps(kConst(opsem.StepOrStutter), kVar(5), kVar(2), kVar(1)),
					kExists(sysCfgTy, kLam("cs'", sysCfgTy,
						kAnd(
							kApps(kConst(opsem.StepOrStutter), kVar(5), kVar(1), kVar(0)),
							kApps(kVar(4), kVar(2), kVar(0)),
						),
					)),
				),
			))),
		))), nil); err != nil {
		return err
	}

	// Rel.SimulatesFin (pI pS : Program) (R : SysConfig -> SysConfig -> Prop) : Prop :=
	//   ∀ ci ci' cs, R ci cs -> SysStep pI ci ci' ->
	//     ∃ cs', SysStep pS cs cs' ∧ R ci' cs'
	if err := env.AddDef(SimulatesFin, kArrows(progTy, progTy, simRelTy, tProp),
		kLam("pI", progTy, kLam("pS", progTy, kLam("R", simRelTy,
			kPi("ci", sysCfgTy, kPi("ci'", sysCfgTy, kPi("cs", sysCfgTy,
				kArrows(
					kApps(kVar(3), kVar(2), kVar(0)),
					kApps(kConst(opsem.SysStep), kVar(5), kVar(2), kVar(1)),
					kExists(sysCfgTy, kLam("cs'", sysCfgTy,
						kAnd(
							kApps(kConst(opsem.SysStep), kVar(5), kVar(1), kVar(0)),
							kApps(kVar(4), kVar(2), kVar(0)),
						),
					)),
				),
			))),
		))), nil); err != nil {
		return err
	}

	// --- Theorems (all zero-axiom, proved directly from opsem) ---

	// 1. Rel.Apply1Contract
	if err := proveAndAdd(env, Apply1Contract, apply1ContractProp(),
		kLam("p", progTy, kLam("P", unaryPredTy, kLam("Q", unaryPredTy,
			kLam("c", kApps(kConst(Assume1Contract), kVar(2), kVar(1), kVar(0)),
				kApps(kConst(Assume1ContractRec, lZero),
					kVar(3), kVar(2), kVar(1),
					kLam("_", kApps(kConst(Assume1Contract), kVar(3), kVar(2), kVar(1)),
						kApps(kConst(UnarySafe), kVar(4), kVar(3), kVar(2))),
					kLam("h", kApps(kConst(UnarySafe), kVar(3), kVar(2), kVar(1)), kVar(0)),
					kVar(0),
				),
			),
		))),
	); err != nil {
		return err
	}

	// 2. Rel.ApplyRelContract
	if err := proveAndAdd(env, ApplyRelContract, applyRelContractProp(),
		kLam("p", progTy, kLam("P", relPredTy, kLam("Q", relPredTy,
			kLam("c", kApps(kConst(AssumeRelContract), kVar(2), kVar(1), kVar(0)),
				kApps(kConst(AssumeRelContractRec, lZero),
					kVar(3), kVar(2), kVar(1),
					kLam("_", kApps(kConst(AssumeRelContract), kVar(3), kVar(2), kVar(1)),
						kApps(kConst(RelHoare), kVar(4), kVar(3), kVar(2))),
					kLam("h", kApps(kConst(RelHoare), kVar(3), kVar(2), kVar(1)), kVar(0)),
					kVar(0),
				),
			),
		))),
	); err != nil {
		return err
	}

	// 3. Rel.ApplyRelKContract
	if err := proveAndAdd(env, ApplyRelKContract, applyRelKContractProp(),
		kLam("k", natTy, kLam("p", progTy, kLam("P", kRelPredTy, kLam("Q", kRelPredTy,
			kLam("c", kApps(kConst(AssumeRelKContract), kVar(3), kVar(2), kVar(1), kVar(0)),
				kApps(kConst(AssumeRelKContractRec, lZero),
					kVar(4), kVar(3), kVar(2), kVar(1),
					kLam("_", kApps(kConst(AssumeRelKContract), kVar(4), kVar(3), kVar(2), kVar(1)),
						kApps(kConst(RelHoareK), kVar(5), kVar(4), kVar(3), kVar(2))),
					kLam("h", kApps(kConst(RelHoareK), kVar(4), kVar(3), kVar(2), kVar(1)), kVar(0)),
					kVar(0),
				),
			),
		)))),
	); err != nil {
		return err
	}

	// 4. Rel.RelWeaken
	if err := proveAndAdd(env, RelWeaken, relWeakenProp(),
		kLam("p", progTy, kLam("P", relPredTy, kLam("P'", relPredTy, kLam("Q", relPredTy, kLam("Q'", relPredTy,
			kLam("hP", kPi("t1", infTrTy, kPi("t2", infTrTy, kernel.Arrow(kApps(kVar(4), kVar(1), kVar(0)), kApps(kVar(5), kVar(1), kVar(0))))),
				kLam("hQ", kPi("t1", infTrTy, kPi("t2", infTrTy, kernel.Arrow(kApps(kVar(4), kVar(1), kVar(0)), kApps(kVar(3), kVar(1), kVar(0))))),
					kLam("hH", kApps(kConst(RelHoare), kVar(6), kVar(5), kVar(3)),
						kLam("t1", infTrTy, kLam("t2", infTrTy,
							kLam("hv1", kApps(kConst(opsem.ValidInfTrace), kVar(9), kVar(1)),
								kLam("hv2", kApps(kConst(opsem.ValidInfTrace), kVar(10), kVar(1)),
									kLam("hp'", kApps(kVar(9), kVar(3), kVar(2)),
										kApps(kVar(6), kVar(4), kVar(3),
											kApps(kVar(5), kVar(4), kVar(3), kVar(2), kVar(1),
												kApps(kVar(7), kVar(4), kVar(3), kVar(0)))),
									),
								),
							),
						)),
					),
				),
			),
		))))),
	); err != nil {
		return err
	}

	// 5. Rel.Declassify
	obsTy := kernel.Arrow(infTrTy, valTy)
	if err := proveAndAdd(env, Declassify, declassifyProp(),
		kLam("p", progTy, kLam("P", relPredTy, kLam("Q", relPredTy, kLam("obs", obsTy,
			kLam("hH", kApps(kConst(RelHoare), kVar(3),
				kLam("t1", infTrTy, kLam("t2", infTrTy,
					kAnd(kApps(kVar(4), kVar(1), kVar(0)), kEq(valTy, kernel.App(kVar(2), kVar(1)), kernel.App(kVar(2), kVar(0)))))),
				kVar(1)),
				kLam("t1", infTrTy, kLam("t2", infTrTy,
					kLam("hv1", kApps(kConst(opsem.ValidInfTrace), kVar(6), kVar(1)),
						kLam("hv2", kApps(kConst(opsem.ValidInfTrace), kVar(7), kVar(1)),
							kLam("hp", kApps(kVar(7), kVar(3), kVar(2)),
								kLam("heq", kEq(valTy, kernel.App(kVar(6), kVar(4)), kernel.App(kVar(6), kVar(3))),
									kApps(kVar(6), kVar(5), kVar(4), kVar(3), kVar(2),
										kAndIntro(
											kApps(kVar(9), kVar(5), kVar(4)),
											kEq(valTy, kernel.App(kVar(7), kVar(5)), kernel.App(kVar(7), kVar(4))),
											kVar(1), kVar(0),
										)),
								),
							),
						),
					),
				)),
			),
		)))),
	); err != nil {
		return err
	}

	// 6. Rel.RelHoareK2ToRelHoare
	two := kernel.App(kConst(opsem.NatSucc), kernel.App(kConst(opsem.NatSucc), kConst(opsem.NatZero)))
	one := kernel.App(kConst(opsem.NatSucc), kConst(opsem.NatZero))
	zero := kConst(opsem.NatZero)
	// pairTraces t1 t2 : Nat -> InfTrace := fun i => Nat.rec (fun _ => InfTrace) t1 (fun _ _ => t2) i
	pairTraces := func(t1, t2 kernel.Term) kernel.Term {
		return kLam("i", natTy,
			kApps(kConst(opsem.NatRec, lOne),
				kLam("_", natTy, infTrTy),
				kernel.App(kernel.Lam("_", tType, t1), tProp), // placeholder? No, shift t1/t2 inside kLam
			),
		)
	}
	_ = pairTraces
	// Cleanly build pairTraces with exact shifts: inside kLam("i", natTy, ...), t1/t2 are at +1,
	// and inside the step lambda kLam("_", natTy, kLam("_", infTrTy, ...)), t2 is at +3.
	shift1 := func(idx int) kernel.Term { return kVar(idx + 1) }
	// Build RelHoareK2ToRelHoare directly with explicit binder tracking.
	k2Proof := kLam("p", progTy, kLam("P", relPredTy, kLam("Q", relPredTy,
		kLam("hK", kApps(kConst(RelHoareK), two, kVar(2),
			kLam("trs", kTracesTy, kApps(kVar(2), kernel.App(kVar(0), zero), kernel.App(kVar(0), one))),
			kLam("trs", kTracesTy, kApps(kVar(1), kernel.App(kVar(0), zero), kernel.App(kVar(0), one))),
		),
			kLam("t1", infTrTy, kLam("t2", infTrTy,
				kLam("hv1", kApps(kConst(opsem.ValidInfTrace), kVar(5), kVar(1)),
					kLam("hv2", kApps(kConst(opsem.ValidInfTrace), kVar(6), kVar(1)),
						kLam("hp", kApps(kVar(6), kVar(3), kVar(2)),
							// trs := fun i => Nat.rec (fun _ => InfTrace) t1 (fun _ _ => t2) i
							// Here: 0=hp, 1=hv2, 2=hv1, 3=t2, 4=t1, 5=hK, 6=Q, 7=P, 8=p.
							kApps(kVar(5),
								kLam("i", natTy,
									kApps(kConst(opsem.NatRec, lOne),
										kLam("_", natTy, infTrTy),
										kVar(5), // t1
										kLam("_", natTy, kLam("_", infTrTy, kVar(6))), // t2
										kVar(0),
									),
								),
								// ∀ i, Nat.lt i 2 -> ValidInfTrace p (trs i)
								kLam("i", natTy,
									kApps(kConst(opsem.NatRec, lZero),
										kLam("j", natTy, kernel.Arrow(
											kApps(kConst(opsem.NatLt), kVar(0), two),
											kApps(kConst(opsem.ValidInfTrace), kVar(10),
												kApps(kConst(opsem.NatRec, lOne),
													kLam("_", natTy, infTrTy),
													kVar(6),
													kLam("_", natTy, kLam("_", infTrTy, kVar(7))),
													kVar(0))),
										)),
										// j = 0 -> hv1
										kLam("_hlt0", kApps(kConst(opsem.NatLt), zero, two), kVar(4)),
										// j = succ m -> case split on m
										kLam("m", natTy, kLam("_ih",
											kernel.Arrow(
												kApps(kConst(opsem.NatLt), kVar(0), two),
												kApps(kConst(opsem.ValidInfTrace), kVar(10),
													kApps(kConst(opsem.NatRec, lOne),
														kLam("_", natTy, infTrTy),
														kVar(6),
														kLam("_", natTy, kLam("_", infTrTy, kVar(7))),
														kVar(0))),
											),
											kLam("hltS", kApps(kConst(opsem.NatLt), kernel.App(kConst(opsem.NatSucc), kVar(1)), two),
												// Goal: ValidInfTrace p t2 (since trs (succ m) = t2 definitionally!)
												// Notice `hv2` is already at index 4 (0=hltS, 1=_ih, 2=m, 3=i, 4=hp, 5=hv2)!
												kVar(5),
											),
										)),
										kVar(0),
									),
								),
								kVar(0), // hp : P t1 t2 = P (trs 0) (trs 1)
							),
						),
					),
				),
			)),
		),
	)))
	_ = shift1
	if err := proveAndAdd(env, RelHoareK2ToRelHoare, relHoareK2ToRelHoareProp(), k2Proof); err != nil {
		return err
	}

	// 7. Rel.RefinesFinSim (completely constructive, induction on ValidFinTrace.rec!)
	// For any valid finite trace tr of pI, if tr = c :: rest and R c c0s, then there exists
	// a valid finite trace trs of pS with head c0s matching tr pointwise via R!
	if err := proveRefinesFinSim(env, progTy, sysCfgTy, finTrTy, simRelTy); err != nil {
		return err
	}

	// 8. Rel.RefinesSim (infinite-trace forward simulation via Nat.rec + Classical.choice)
	if err := proveRefinesSim(env, progTy, natTy, sysCfgTy, infTrTy, simRelTy); err != nil {
		return err
	}

	return nil
}

func proveRefinesFinSim(env *kernel.Env, progTy, sysCfgTy, finTrTy, simRelTy kernel.Term) error {
	// Helper predicate Rel.FinMatch R tr trs : Prop :=
	//   match tr, trs with nil, nil => True | c1::r1, c2::r2 => R c1 c2 ∧ FinMatch R r1 r2 | _ => False
	// Simpler: define an inductive Rel.ListRel2 (R : SysConfig -> SysConfig -> Prop) : FinTrace -> FinTrace -> Prop
	const listRel2 = "Rel.ListRel2"
	const listRel2Nil = "Rel.ListRel2.nil"
	const listRel2Cons = "Rel.ListRel2.cons"
	if err := env.AddInductive(kernel.InductiveDecl{
		Name:      listRel2,
		NumParams: 1,
		Type:      kArrows(simRelTy, finTrTy, finTrTy, tProp),
		Ctors: []kernel.CtorDecl{
			{
				Name: listRel2Nil,
				Type: kPi("R", simRelTy, kApps(kConst(listRel2), kVar(0), kernel.App(kConst(opsem.ListNil), sysCfgTy), kernel.App(kConst(opsem.ListNil), sysCfgTy))),
			},
			{
				Name: listRel2Cons,
				Type: kPi("R", simRelTy, kPi("ci", sysCfgTy, kPi("cs", sysCfgTy, kPi("ri", finTrTy, kPi("rs", finTrTy,
					kArrows(
						kApps(kVar(4), kVar(3), kVar(2)),
						kApps(kConst(listRel2), kVar(4), kVar(1), kVar(0)),
						kApps(kConst(listRel2), kVar(4),
							kApps(kConst(opsem.ListCons), sysCfgTy, kVar(3), kVar(1)),
							kApps(kConst(opsem.ListCons), sysCfgTy, kVar(2), kVar(0))),
					),
				))))),
			},
		},
	}); err != nil {
		return err
	}

	// HeadRel (R : SysConfig -> SysConfig -> Prop) (tr : FinTrace) (cs : SysConfig) : Prop
	//   match tr with nil => True | ci :: _ => R ci cs
	headRel := func(R, tr, cs kernel.Term) kernel.Term {
		return kApps(kConst(opsem.ListRec, lOne),
			sysCfgTy,
			kLam("_", finTrTy, tProp),
			kConst(opsem.TrueType),
			kLam("ci", sysCfgTy, kLam("_rest", finTrTy, kLam("_ih", tProp, kApps(R, kVar(2), cs)))),
			tr,
		)
	}
	// wait: HeadRel above shifts R and cs? Use a def so shifts are automatic!
	const finHeadMatch = "Rel.FinHeadMatch"
	if err := env.AddDef(finHeadMatch, kArrows(simRelTy, finTrTy, sysCfgTy, tProp),
		kLam("R", simRelTy, kLam("tr", finTrTy, kLam("cs", sysCfgTy,
			kApps(kConst(opsem.ListRec, lOne),
				sysCfgTy,
				kLam("_", finTrTy, tProp),
				kConst(opsem.TrueType),
				kLam("ci", sysCfgTy, kLam("_rest", finTrTy, kLam("_ih", tProp, kApps(kVar(5), kVar(2), kVar(3))))),
				kVar(1),
			),
		))), nil); err != nil {
		return err
	}
	_ = headRel

	// Helper: prove motive over ValidFinTrace.rec:
	//   ∀ cs, FinHeadMatch R tr cs -> ∃ trs, ValidFinTrace pS trs ∧ FinHeadMatch R trs cs ...
	// Actually simpler: keep the theorem statement in refinesFinSimProp clean using ListRel2 & FinHeadMatch:
	//   ∀ pI pS R tr, SimulatesFin pI pS R -> ValidFinTrace pI tr ->
	//     ∀ cs, FinHeadMatch R tr cs -> ∃ trs, ValidFinTrace pS trs ∧ ListRel2 R tr trs ∧ FinHeadMatch Eq trs cs
	// Note: FinHeadMatch (Eq.{1} SysConfig) trs cs says if trs = h :: _, then h = cs!
	eqRel := kLam("a", sysCfgTy, kLam("b", sysCfgTy, kEq(sysCfgTy, kVar(1), kVar(0))))
	nilSys := kernel.App(kConst(opsem.ListNil), sysCfgTy)
	consSys := func(h, tl kernel.Term) kernel.Term {
		return kApps(kConst(opsem.ListCons), sysCfgTy, h, tl)
	}
	// Helper lemma: ListRel2 R (c :: r) [] -> False (zero axioms, proved by ListRel2.rec).
	const consNilFalse = "Rel.ListRel2ConsNilFalse"
	consNilProp := kPi("R", simRelTy, kPi("c", sysCfgTy, kPi("r", finTrTy,
		kernel.Arrow(kApps(kConst(listRel2), kVar(2), consSys(kVar(1), kVar(0)), nilSys), kConst(opsem.FalseType)))))
	isNilTag := func(xs kernel.Term) kernel.Term {
		return kApps(kConst(opsem.ListRec, lOne), sysCfgTy,
			kLam("_", finTrTy, tProp),
			kConst(opsem.TrueType),
			kLam("_", sysCfgTy, kLam("_", finTrTy, kLam("_", tProp, kConst(opsem.FalseType)))),
			xs)
	}
	isConsTag := func(xs kernel.Term) kernel.Term {
		return kApps(kConst(opsem.ListRec, lOne), sysCfgTy,
			kLam("_", finTrTy, tProp),
			kConst(opsem.FalseType),
			kLam("_", sysCfgTy, kLam("_", finTrTy, kLam("_", tProp, kConst(opsem.TrueType)))),
			xs)
	}
	consNilProof := kLam("R", simRelTy, kLam("c", sysCfgTy, kLam("r", finTrTy,
		kLam("h", kApps(kConst(listRel2), kVar(2), consSys(kVar(1), kVar(0)), nilSys),
			// 0=h, 1=r, 2=c, 3=R
			kApps(kConst("Rel.ListRel2.rec"),
				kVar(3),
				kLam("a", finTrTy, kLam("b", finTrTy,
					kLam("_", kApps(kConst(listRel2), kVar(5), kVar(1), kVar(0)),
						kArrows(
							kEq(finTrTy, kVar(2), consSys(kVar(5), kVar(4))),
							kEq(finTrTy, kVar(1), nilSys),
							kConst(opsem.FalseType),
						),
					),
				)),
				// nil case: heq1 : [] = c :: r -> False
				kLam("heq1", kEq(finTrTy, nilSys, consSys(kVar(2), kVar(1))),
					kLam("_heq2", kEq(finTrTy, nilSys, nilSys),
						kApps(kConst("Eq.rec", lOne, lZero), finTrTy, nilSys,
							kLam("x", finTrTy, kLam("_", kEq(finTrTy, nilSys, kVar(0)), isNilTag(kVar(1)))),
							kConst(opsem.TrueIntro), consSys(kVar(4), kVar(3)), kVar(1)))),
				// cons case: heq2 : cs :: rs = [] -> False
				kLam("_ci", sysCfgTy, kLam("_cs", sysCfgTy, kLam("_ri", finTrTy, kLam("_rs", finTrTy,
					kLam("_hr", kApps(kVar(7), kVar(3), kVar(2)),
						kLam("_hl", kApps(kConst(listRel2), kVar(8), kVar(2), kVar(1)),
							kLam("_ih", kArrows(
								kEq(finTrTy, kVar(3), consSys(kVar(8), kVar(7))),
								kEq(finTrTy, kVar(2), nilSys),
								kConst(opsem.FalseType),
							),
								kLam("_heq1", kEq(finTrTy, consSys(kVar(6), kVar(4)), consSys(kVar(9), kVar(8))),
									kLam("heq2", kEq(finTrTy, consSys(kVar(6), kVar(4)), nilSys),
										kApps(kConst("Eq.rec", lOne, lZero), finTrTy, consSys(kVar(7), kVar(5)),
											kLam("x", finTrTy, kLam("_", kEq(finTrTy, consSys(kVar(8), kVar(6)), kVar(0)), isConsTag(kVar(1)))),
											kConst(opsem.TrueIntro), nilSys, kVar(0))))))))))),
				consSys(kVar(2), kVar(1)), nilSys, kVar(0),
				kEqRefl(finTrTy, consSys(kVar(2), kVar(1))),
				kEqRefl(finTrTy, nilSys),
			),
		),
	)))
	if err := proveAndAdd(env, consNilFalse, consNilProp, consNilProof); err != nil {
		return err
	}

	prop := refinesFinSimProp()
	// Outer proof context (6 binders): 0=hv, 1=hSim, 2=tr, 3=R, 4=pS, 5=pI.
	// Motive takes (tr : FinTrace) (_h : ValidFinTrace pI tr) -> ∀ cs, FinHeadMatch R tr cs -> ∃ trs, ...
	motiveBody := func(pI, pS, R, tr, cs kernel.Term) kernel.Term {
		return kernel.Arrow(
			kApps(kConst(finHeadMatch), R, tr, cs),
			kExists(finTrTy, kLam("trs", finTrTy,
				kAnd(
					kApps(kConst(opsem.ValidFinTrace), kShift(pS, 1), kVar(0)),
					kAnd(
						kApps(kConst(listRel2), kShift(R, 1), kShift(tr, 1), kVar(0)),
						kApps(kConst(finHeadMatch), eqRel, kVar(0), kShift(cs, 1)),
					),
				),
			)),
		)
	}
	motive := kLam("tr", finTrTy, kLam("_h", kApps(kConst(opsem.ValidFinTrace), kVar(6), kVar(0)),
		kPi("cs", sysCfgTy, motiveBody(kVar(8), kVar(7), kVar(6), kVar(2), kVar(0)))))

	// Case nil: 0=hv, 1=hSim, 2=tr, 3=R, 4=pS, 5=pI
	caseNil := kLam("cs", sysCfgTy, kLam("_hh", kApps(kConst(finHeadMatch), kVar(4), nilSys, kVar(0)),
		// 0=_hh, 1=cs, 2=hv, 3=hSim, 4=tr, 5=R, 6=pS, 7=pI
		kExistsIntro(finTrTy,
			kLam("trs", finTrTy, kAnd(
				kApps(kConst(opsem.ValidFinTrace), kVar(7), kVar(0)),
				kAnd(
					kApps(kConst(listRel2), kVar(6), nilSys, kVar(0)),
					kApps(kConst(finHeadMatch), eqRel, kVar(0), kVar(2)),
				),
			)),
			nilSys,
			kAndIntro(
				kApps(kConst(opsem.ValidFinTrace), kVar(6), nilSys),
				kAnd(
					kApps(kConst(listRel2), kVar(5), nilSys, nilSys),
					kApps(kConst(finHeadMatch), eqRel, nilSys, kVar(1)),
				),
				kernel.App(kConst(opsem.FinTraceNil), kVar(6)),
				kAndIntro(
					kApps(kConst(listRel2), kVar(5), nilSys, nilSys),
					kApps(kConst(finHeadMatch), eqRel, nilSys, kVar(1)),
					kernel.App(kConst(listRel2Nil), kVar(5)),
					kConst(opsem.TrueIntro),
				),
			),
		),
	))

	// Case single c: 0=hr, 1=cs, 2=c, 3=hv, 4=hSim, 5=tr, 6=R, 7=pS, 8=pI
	caseSingle := kLam("c", sysCfgTy, kLam("cs", sysCfgTy, kLam("hr", kApps(kVar(5), kVar(1), kVar(0)),
		kExistsIntro(finTrTy,
			kLam("trs", finTrTy, kAnd(
				kApps(kConst(opsem.ValidFinTrace), kVar(8), kVar(0)),
				kAnd(
					kApps(kConst(listRel2), kVar(7), consSys(kVar(3), nilSys), kVar(0)),
					kApps(kConst(finHeadMatch), eqRel, kVar(0), kVar(2)),
				),
			)),
			consSys(kVar(1), nilSys),
			kAndIntro(
				kApps(kConst(opsem.ValidFinTrace), kVar(7), consSys(kVar(1), nilSys)),
				kAnd(
					kApps(kConst(listRel2), kVar(6), consSys(kVar(2), nilSys), consSys(kVar(1), nilSys)),
					kApps(kConst(finHeadMatch), eqRel, consSys(kVar(1), nilSys), kVar(1)),
				),
				kApps(kConst(opsem.FinTraceSingle), kVar(7), kVar(1)),
				kAndIntro(
					kApps(kConst(listRel2), kVar(6), consSys(kVar(2), nilSys), consSys(kVar(1), nilSys)),
					kApps(kConst(finHeadMatch), eqRel, consSys(kVar(1), nilSys), kVar(1)),
					kApps(kConst(listRel2Cons), kVar(6), kVar(2), kVar(1), nilSys, nilSys, kVar(0), kernel.App(kConst(listRel2Nil), kVar(6))),
					kEqRefl(sysCfgTy, kVar(1)),
				),
			),
		),
	)))

	// Case cons c1 c2 rest hStep _hRest ih:
	//   After ih: 0=ih, 1=_hRest, 2=hStep, 3=rest, 4=c2, 5=c1, 6=hv, 7=hSim, 8=tr, 9=R, 10=pS, 11=pI
	//   After cs1, hr1: 0=hr1, 1=cs1, 2=ih, 3=_hRest, 4=hStep, 5=rest, 6=c2, 7=c1, 8=hv, 9=hSim, 10=tr, 11=R, 12=pS, 13=pI
	mkGoal := func(sh int) kernel.Term {
		return kExists(finTrTy, kLam("trs", finTrTy,
			kAnd(
				kApps(kConst(opsem.ValidFinTrace), kVar(13+sh), kVar(0)),
				kAnd(
					kApps(kConst(listRel2), kVar(12+sh), consSys(kVar(8+sh), consSys(kVar(7+sh), kVar(6+sh))), kVar(0)),
					kApps(kConst(finHeadMatch), eqRel, kVar(0), kVar(2+sh)),
				),
			),
		))
	}
	caseCons := kLam("c1", sysCfgTy, kLam("c2", sysCfgTy, kLam("rest", finTrTy,
		kLam("hStep", kApps(kConst(opsem.SysStep), kVar(8), kVar(2), kVar(1)),
			kLam("_hRest", kApps(kConst(opsem.ValidFinTrace), kVar(9), consSys(kVar(2), kVar(1))),
				kLam("ih", kPi("cs2", sysCfgTy, motiveBody(kVar(11), kVar(10), kVar(9), consSys(kVar(4), kVar(3)), kVar(0))),
					kLam("cs1", sysCfgTy, kLam("hr1", kApps(kVar(10), kVar(6), kVar(0)),
						kExistsRec(sysCfgTy,
							kLam("cs2", sysCfgTy, kAnd(
								kApps(kConst(opsem.SysStep), kVar(13), kVar(2), kVar(0)),
								kApps(kVar(12), kVar(7), kVar(0)),
							)),
							mkGoal(0),
							kLam("cs2", sysCfgTy, kLam("hPair", kAnd(
								kApps(kConst(opsem.SysStep), kVar(13), kVar(2), kVar(0)),
								kApps(kVar(12), kVar(7), kVar(0)),
							),
								// +2: 0=hPair, 1=cs2, 2=hr1, 3=cs1, 4=ih, 5=_hRest, 6=hStep, 7=rest, 8=c2, 9=c1, 10=hv, 11=hSim, 12=tr, 13=R, 14=pS, 15=pI
								func() kernel.Term {
									pairA := kApps(kConst(opsem.SysStep), kVar(14), kVar(3), kVar(1))
									pairB := kApps(kVar(13), kVar(8), kVar(1))
									hsStep := kAndLeft(pairA, pairB, kVar(0))
									hr2 := kAndRight(pairA, pairB, kVar(0))
									ihApp := kApps(kVar(4), kVar(1), hr2)
									trs2Pred := kLam("trs2", finTrTy, kAnd(
										kApps(kConst(opsem.ValidFinTrace), kVar(15), kVar(0)),
										kAnd(
											kApps(kConst(listRel2), kVar(14), consSys(kVar(9), kVar(8)), kVar(0)),
											kApps(kConst(finHeadMatch), eqRel, kVar(0), kVar(2)),
										),
									))
									return kExistsRec(finTrTy, trs2Pred, mkGoal(2),
										kLam("trs2", finTrTy, kLam("hT2", kAnd(
											kApps(kConst(opsem.ValidFinTrace), kVar(15), kVar(0)),
											kAnd(
												kApps(kConst(listRel2), kVar(14), consSys(kVar(9), kVar(8)), kVar(0)),
												kApps(kConst(finHeadMatch), eqRel, kVar(0), kVar(2)),
											),
										),
											// +4: 0=hT2, 1=trs2, 2=hPair, 3=cs2, 4=hr1, 5=cs1, 6=ih, 7=_hRest, 8=hStep, 9=rest, 10=c2, 11=c1, 12=hv, 13=hSim, 14=tr, 15=R, 16=pS, 17=pI
											func() kernel.Term {
												hvf := kAndLeft(
													kApps(kConst(opsem.ValidFinTrace), kVar(16), kVar(1)),
													kAnd(kApps(kConst(listRel2), kVar(15), consSys(kVar(10), kVar(9)), kVar(1)), kApps(kConst(finHeadMatch), eqRel, kVar(1), kVar(3))),
													kVar(0))
												hrest2 := kAndRight(
													kApps(kConst(opsem.ValidFinTrace), kVar(16), kVar(1)),
													kAnd(kApps(kConst(listRel2), kVar(15), consSys(kVar(10), kVar(9)), kVar(1)), kApps(kConst(finHeadMatch), eqRel, kVar(1), kVar(3))),
													kVar(0))
												hlr := kAndLeft(
													kApps(kConst(listRel2), kVar(15), consSys(kVar(10), kVar(9)), kVar(1)),
													kApps(kConst(finHeadMatch), eqRel, kVar(1), kVar(3)),
													hrest2)
												hhh := kAndRight(
													kApps(kConst(listRel2), kVar(15), consSys(kVar(10), kVar(9)), kVar(1)),
													kApps(kConst(finHeadMatch), eqRel, kVar(1), kVar(3)),
													hrest2)
												_ = hsStep
												return kApps(kConst(opsem.ListRec, lZero), sysCfgTy,
													kLam("l2", finTrTy, kArrows(
														kApps(kConst(opsem.ValidFinTrace), kVar(17), kVar(0)),
														kApps(kConst(listRel2), kVar(16), consSys(kVar(11), kVar(10)), kVar(0)),
														kApps(kConst(finHeadMatch), eqRel, kVar(0), kVar(4)),
														mkGoal(5),
													)),
													// nil case: contradiction via Rel.ListRel2ConsNilFalse
													kLam("_hvNil", kApps(kConst(opsem.ValidFinTrace), kVar(16), nilSys),
														kLam("hBad", kApps(kConst(listRel2), kVar(16), consSys(kVar(11), kVar(10)), nilSys),
															kLam("_hhNil", kApps(kConst(finHeadMatch), eqRel, nilSys, kVar(5)),
																kApps(kConst("False.rec", lZero),
																	kLam("_f", kConst(opsem.FalseType), mkGoal(8)),
																	kApps(kConst(consNilFalse), kVar(18), kVar(13), kVar(12), kVar(1)))))),
													// cons case: l2 = hd :: tl
													// +7: 0=hhHd, 1=hlHd, 2=hvHd, 3=_ihl, 4=tl, 5=hd, 6=hT2, 7=trs2, 8=hPair, 9=cs2, 10=hr1, 11=cs1, 12=ih, 13=_hRest, 14=hStep, 15=rest, 16=c2, 17=c1, 18=hv, 19=hSim, 20=tr, 21=R, 22=pS, 23=pI
													kLam("hd", sysCfgTy, kLam("tl", finTrTy,
														kLam("_ihl", kArrows(
															kApps(kConst(opsem.ValidFinTrace), kVar(18), kVar(0)),
															kApps(kConst(listRel2), kVar(17), consSys(kVar(12), kVar(11)), kVar(0)),
															kApps(kConst(finHeadMatch), eqRel, kVar(0), kVar(5)),
															mkGoal(6),
														),
															kLam("hvHd", kApps(kConst(opsem.ValidFinTrace), kVar(19), consSys(kVar(2), kVar(1))),
																kLam("hlHd", kApps(kConst(listRel2), kVar(19), consSys(kVar(14), kVar(13)), consSys(kVar(3), kVar(2))),
																	kLam("hhHd", kEq(sysCfgTy, kVar(4), kVar(8)),
																		// +7: 0=hhHd, 1=hlHd, 2=hvHd, 3=_ihl, 4=tl, 5=hd, 6=hT2, 7=trs2, 8=hPair, 9=cs2, 10=hr1, 11=cs1, 12=ih, 13=_hRest, 14=hStep, 15=rest, 16=c2, 17=c1, 18=hv, 19=hSim, 20=tr, 21=R, 22=pS, 23=pI
																		// hss : SysStep pS cs1 cs2; rewrite cs2 -> hd via symm hhHd!
																		func() kernel.Term {
																			hss := kAndLeft(kApps(kConst(opsem.SysStep), kVar(22), kVar(11), kVar(9)), kApps(kVar(21), kVar(16), kVar(9)), kVar(8))
																			hssHd := kApps(kConst("Eq.rec", lOne, lZero), sysCfgTy, kVar(9),
																				kLam("y", sysCfgTy, kLam("_", kEq(sysCfgTy, kVar(10), kVar(0)),
																					kApps(kConst(opsem.SysStep), kVar(24), kVar(13), kVar(1)))),
																				hss, kVar(5), kEqSymm(sysCfgTy, kVar(5), kVar(9), kVar(0)))
																			resTr := consSys(kVar(11), consSys(kVar(5), kVar(4)))
																			origTr := consSys(kVar(17), consSys(kVar(16), kVar(15)))
																			return kExistsIntro(finTrTy,
																				kLam("trs", finTrTy, kAnd(
																					kApps(kConst(opsem.ValidFinTrace), kVar(23), kVar(0)),
																					kAnd(
																						kApps(kConst(listRel2), kVar(22), consSys(kVar(18), consSys(kVar(17), kVar(16))), kVar(0)),
																						kApps(kConst(finHeadMatch), eqRel, kVar(0), kVar(12)),
																					),
																				)),
																				resTr,
																				kAndIntro(
																					kApps(kConst(opsem.ValidFinTrace), kVar(22), resTr),
																					kAnd(
																						kApps(kConst(listRel2), kVar(21), origTr, resTr),
																						kApps(kConst(finHeadMatch), eqRel, resTr, kVar(11)),
																					),
																					kApps(kConst(opsem.FinTraceCons), kVar(22), kVar(11), kVar(5), kVar(4), hssHd, kVar(2)),
																					kAndIntro(
																						kApps(kConst(listRel2), kVar(21), origTr, resTr),
																						kApps(kConst(finHeadMatch), eqRel, resTr, kVar(11)),
																						kApps(kConst(listRel2Cons), kVar(21), kVar(17), kVar(11), consSys(kVar(16), kVar(15)), consSys(kVar(5), kVar(4)), kVar(10), kVar(1)),
																						kEqRefl(sysCfgTy, kVar(11)),
																					),
																				),
																			)
																		}(),
																	)))))),
													kVar(1), hvf, hlr, hhh)
											}())),
										ihApp)
								}())),
							kApps(kVar(9), kVar(7), kVar(6), kVar(1), kVar(0), kVar(4)),
						),
					)),
				),
			),
		),
	)))

	proof := kLam("pI", progTy, kLam("pS", progTy, kLam("R", simRelTy, kLam("tr", finTrTy,
		kLam("hSim", kApps(kConst(SimulatesFin), kVar(3), kVar(2), kVar(1)),
			kLam("hv", kApps(kConst(opsem.ValidFinTrace), kVar(4), kVar(1)),
				kApps(kConst("CoreGo.ValidFinTrace.rec"),
					kVar(5), motive, caseNil, caseSingle, caseCons, kVar(2), kVar(0)),
			),
		),
	))))
	return proveAndAdd(env, RefinesFinSim, prop, proof)
}

func proveRefinesSim(env *kernel.Env, progTy, natTy, sysCfgTy, infTrTy, simRelTy kernel.Term) error {
	// For clean, readable de Bruijn indices, build the choice helper:
	//   stepChoice pI pS R tri n cur : Subtype SysConfig (fun cs' => StepOrStutter pS cur.val cs' ∧ R (tri (succ n)) cs')
	// directly inside the proof of RefinesSim.
	proof := kLam("pI", progTy, kLam("pS", progTy, kLam("R", simRelTy,
		kLam("c0i", sysCfgTy, kLam("c0s", sysCfgTy,
			kLam("hSim", kApps(kConst(Simulates), kVar(4), kVar(3), kVar(2)),
				kLam("hR0", kApps(kVar(3), kVar(2), kVar(1)),
					kLam("tri", infTrTy,
						kLam("hValid", kApps(kConst(opsem.ValidInfTrace), kVar(7), kVar(0)),
							kLam("hInit", kEq(sysCfgTy, kernel.App(kVar(1), kConst(opsem.NatZero)), kVar(5)),
								// Context (10 binders):
								// 0=hInit, 1=hValid, 2=tri, 3=hR0, 4=hSim, 5=c0s, 6=c0i, 7=R, 8=pS, 9=pI
								// Build seq using Nat.rec.{1}:
								//   motive (n : Nat) := Subtype SysConfig (fun cs => R (tri n) cs)
								kernel.Let("seq",
									kPi("n", natTy, kApps(kConst(Subtype), sysCfgTy,
										kLam("cs", sysCfgTy, kApps(kVar(9), kernel.App(kVar(4), kVar(1)), kVar(0))))),
									kLam("n", natTy,
										kApps(kConst(opsem.NatRec, lOne),
											kLam("k", natTy, kApps(kConst(Subtype), sysCfgTy,
												kLam("cs", sysCfgTy, kApps(kVar(10), kernel.App(kVar(5), kVar(1)), kVar(0))))),
											// Base k = 0: Subtype.mk SysConfig _ c0s (rewrite c0i -> tri 0 using symm hInit)
											kApps(kConst(SubtypeMk),
												sysCfgTy,
												kLam("cs", sysCfgTy, kApps(kVar(9), kernel.App(kVar(4), kConst(opsem.NatZero)), kVar(0))),
												kVar(6), // c0s
												kApps(kConst("Eq.rec", lOne, lZero),
													sysCfgTy, kVar(7), // c0i
													kLam("x", sysCfgTy, kLam("_", kEq(sysCfgTy, kVar(8), kVar(0)),
														kApps(kVar(10), kVar(1), kVar(8)))),
													kVar(4), // hR0
													kernel.App(kVar(3), kConst(opsem.NatZero)), // tri 0
													kEqSymm(sysCfgTy, kernel.App(kVar(3), kConst(opsem.NatZero)), kVar(7), kVar(1)),
												),
											),
											// Step k, cur:
											//   0=cur, 1=k, 2=n, 3=hInit, 4=hValid, 5=tri, 6=hR0, 7=hSim, 8=c0s, 9=c0i, 10=R, 11=pS, 12=pI
											kLam("k", natTy, kLam("cur", kApps(kConst(Subtype), sysCfgTy,
												kLam("cs", sysCfgTy, kApps(kVar(10), kernel.App(kVar(5), kVar(1)), kVar(0)))),
												// nx : Subtype SysConfig (fun cs' => StepOrStutter pS cur.val cs' ∧ R (tri (succ k)) cs')
												kernel.Let("curVal", sysCfgTy,
													kApps(kConst(SubtypeVal), sysCfgTy,
														kLam("cs", sysCfgTy, kApps(kVar(11), kernel.App(kVar(6), kVar(2)), kVar(0))),
														kVar(0)),
													// 0=curVal, 1=cur, 2=k, 3=n, 4=hInit, 5=hValid, 6=tri, 7=hR0, 8=hSim, 9=c0s, 10=c0i, 11=R, 12=pS, 13=pI
													kernel.Let("nxTy", tType,
														kApps(kConst(Subtype), sysCfgTy,
															kLam("cs'", sysCfgTy, kAnd(
																kApps(kConst(opsem.StepOrStutter), kVar(13), kVar(1), kVar(0)),
																kApps(kVar(12), kernel.App(kVar(7), kernel.App(kConst(opsem.NatSucc), kVar(3))), kVar(0)),
															))),
														// 0=nxTy, 1=curVal, 2=cur, 3=k, 4=n, 5=hInit, 6=hValid, 7=tri, 8=hR0, 9=hSim, 10=c0s, 11=c0i, 12=R, 13=pS, 14=pI
														kernel.Let("nx", kVar(0),
															kApps(kConst("Classical.choice", lOne),
																kVar(0),
																kExistsRec(sysCfgTy,
																	kLam("cs'", sysCfgTy, kAnd(
																		kApps(kConst(opsem.StepOrStutter), kVar(14), kVar(2), kVar(0)),
																		kApps(kVar(13), kernel.App(kVar(8), kernel.App(kConst(opsem.NatSucc), kVar(4))), kVar(0)),
																	)),
																	kernel.App(kConst("Nonempty", lOne), kVar(0)),
																	kLam("cs'", sysCfgTy, kLam("hp", kAnd(
																		kApps(kConst(opsem.StepOrStutter), kVar(14), kVar(2), kVar(0)),
																		kApps(kVar(13), kernel.App(kVar(8), kernel.App(kConst(opsem.NatSucc), kVar(4))), kVar(0)),
																	),
																		kApps(kConst("Nonempty.intro", lOne),
																			kVar(2),
																			kApps(kConst(SubtypeMk),
																				sysCfgTy,
																				kLam("y", sysCfgTy, kAnd(
																					kApps(kConst(opsem.StepOrStutter), kVar(16), kVar(4), kVar(0)),
																					kApps(kVar(15), kernel.App(kVar(10), kernel.App(kConst(opsem.NatSucc), kVar(6))), kVar(0)),
																				)),
																				kVar(1),
																				kVar(0),
																			),
																		),
																	)),
																	// hSim (tri k) (tri (succ k)) curVal cur.prop (hValid k)
																	kApps(kVar(9),
																		kernel.App(kVar(7), kVar(3)),
																		kernel.App(kVar(7), kernel.App(kConst(opsem.NatSucc), kVar(3))),
																		kVar(1),
																		kApps(kConst(SubtypeProp), sysCfgTy,
																			kLam("cs", sysCfgTy, kApps(kVar(13), kernel.App(kVar(8), kVar(4)), kVar(0))),
																			kVar(2)),
																		kernel.App(kVar(6), kVar(3)),
																	),
																),
															),
															// 0=nx, 1=nxTy, 2=curVal, 3=cur, 4=k, 5=n, 6=hInit, 7=hValid, 8=tri, 9=hR0, 10=hSim, 11=c0s, 12=c0i, 13=R, 14=pS, 15=pI
															// Return Subtype.mk nx.val (And.right nx.prop)
															kApps(kConst(SubtypeMk),
																sysCfgTy,
																kLam("cs", sysCfgTy, kApps(kVar(14), kernel.App(kVar(9), kernel.App(kConst(opsem.NatSucc), kVar(5))), kVar(0))),
																kApps(kConst(SubtypeVal), sysCfgTy,
																	kLam("cs'", sysCfgTy, kAnd(
																		kApps(kConst(opsem.StepOrStutter), kVar(15), kVar(3), kVar(0)),
																		kApps(kVar(14), kernel.App(kVar(9), kernel.App(kConst(opsem.NatSucc), kVar(5))), kVar(0)),
																	)),
																	kVar(0)),
																kAndRight(
																	kApps(kConst(opsem.StepOrStutter), kVar(14), kVar(2),
																		kApps(kConst(SubtypeVal), sysCfgTy,
																			kLam("cs'", sysCfgTy, kAnd(
																				kApps(kConst(opsem.StepOrStutter), kVar(15), kVar(3), kVar(0)),
																				kApps(kVar(14), kernel.App(kVar(9), kernel.App(kConst(opsem.NatSucc), kVar(5))), kVar(0)),
																			)),
																			kVar(0))),
																	kApps(kVar(13), kernel.App(kVar(8), kernel.App(kConst(opsem.NatSucc), kVar(4))),
																		kApps(kConst(SubtypeVal), sysCfgTy,
																			kLam("cs'", sysCfgTy, kAnd(
																				kApps(kConst(opsem.StepOrStutter), kVar(15), kVar(3), kVar(0)),
																				kApps(kVar(14), kernel.App(kVar(9), kernel.App(kConst(opsem.NatSucc), kVar(5))), kVar(0)),
																			)),
																			kVar(0))),
																	kApps(kConst(SubtypeProp), sysCfgTy,
																		kLam("cs'", sysCfgTy, kAnd(
																			kApps(kConst(opsem.StepOrStutter), kVar(15), kVar(3), kVar(0)),
																			kApps(kVar(14), kernel.App(kVar(9), kernel.App(kConst(opsem.NatSucc), kVar(5))), kVar(0)),
																		)),
																		kVar(0)),
																),
															),
														),
													),
												),
											)),
											kVar(0),
										),
									),
									// Wait: for `ValidInfTrace pS trs` to be proved easily via `And.left nx.prop`,
									// we can just define `seq` with `next` factored via a single `let` so `seq (succ n)`
									// is literally `next n (seq n)`. Even better: extract the body of `StepOrStutter`
									// directly using `Nat.rec` — wait, `trs (succ n)` reduces directly to `nx.val`,
									// so `And.left (SubtypeProp ... nx)` has type `StepOrStutter pS (trs n) (trs (succ n))`!
									// Wait: let's extract `hStep` with a tiny `stepPred` inside the body:
									// Actually inside `let seq := ...`, `seq` is a zeta-reducible definition, so
									// `seq (succ n)` reduces automatically to the exact `Subtype.mk ... nx.val ...` term!
									// Let's write trs and the 3 conjuncts cleanly:
									// 0=seq, 1=hInit, 2=hValid, 3=tri, 4=hR0, 5=hSim, 6=c0s, 7=c0i, 8=R, 9=pS, 10=pI
									kExistsIntro(infTrTy,
										kLam("trs", infTrTy, kAnd(
											kApps(kConst(opsem.ValidInfTrace), kVar(10), kVar(0)),
											kAnd(
												kEq(sysCfgTy, kernel.App(kVar(0), kConst(opsem.NatZero)), kVar(7)),
												kPi("n", natTy, kApps(kVar(10), kernel.App(kVar(5), kVar(0)), kernel.App(kVar(1), kVar(0)))),
											),
										)),
										// trs := fun n => Subtype.val SysConfig _ (seq n)
										kLam("n", natTy, kApps(kConst(SubtypeVal), sysCfgTy,
											kLam("cs", sysCfgTy, kApps(kVar(10), kernel.App(kVar(5), kVar(1)), kVar(0))),
											kernel.App(kVar(1), kVar(0)))),
										kAndIntro(
											kApps(kConst(opsem.ValidInfTrace), kVar(9),
												kLam("n", natTy, kApps(kConst(SubtypeVal), sysCfgTy,
													kLam("cs", sysCfgTy, kApps(kVar(10), kernel.App(kVar(5), kVar(1)), kVar(0))),
													kernel.App(kVar(1), kVar(0))))),
											kAnd(
												kEq(sysCfgTy, kApps(kConst(SubtypeVal), sysCfgTy,
													kLam("cs", sysCfgTy, kApps(kVar(9), kernel.App(kVar(4), kConst(opsem.NatZero)), kVar(0))),
													kernel.App(kVar(0), kConst(opsem.NatZero))), kVar(6)),
												kPi("n", natTy, kApps(kVar(9), kernel.App(kVar(4), kVar(0)),
													kApps(kConst(SubtypeVal), sysCfgTy,
														kLam("cs", sysCfgTy, kApps(kVar(10), kernel.App(kVar(5), kVar(1)), kVar(0))),
														kernel.App(kVar(1), kVar(0))))),
											),
											// ValidInfTrace pS trs: for each n, apply Classical.choice proof's And.left!
											kLam("n", natTy,
												// 0=n, 1=seq, 2=hInit, 3=hValid, 4=tri, 5=hR0, 6=hSim, 7=c0s, 8=c0i, 9=R, 10=pS, 11=pI
												// We get `And.left` of `Subtype.prop` of the exact `nx` computed at step `n`!
												kernel.Let("cur", kApps(kConst(Subtype), sysCfgTy,
													kLam("cs", sysCfgTy, kApps(kVar(10), kernel.App(kVar(5), kVar(1)), kVar(0)))),
													kernel.App(kVar(1), kVar(0)),
													kernel.Let("curVal", sysCfgTy,
														kApps(kConst(SubtypeVal), sysCfgTy,
															kLam("cs", sysCfgTy, kApps(kVar(11), kernel.App(kVar(6), kVar(2)), kVar(0))),
															kVar(0)),
														kernel.Let("nxTy", tType,
															kApps(kConst(Subtype), sysCfgTy,
																kLam("cs'", sysCfgTy, kAnd(
																	kApps(kConst(opsem.StepOrStutter), kVar(13), kVar(1), kVar(0)),
																	kApps(kVar(12), kernel.App(kVar(7), kernel.App(kConst(opsem.NatSucc), kVar(3))), kVar(0)),
																))),
															kernel.Let("nx", kVar(0),
																kApps(kConst("Classical.choice", lOne),
																	kVar(0),
																	kExistsRec(sysCfgTy,
																		kLam("cs'", sysCfgTy, kAnd(
																			kApps(kConst(opsem.StepOrStutter), kVar(14), kVar(2), kVar(0)),
																			kApps(kVar(13), kernel.App(kVar(8), kernel.App(kConst(opsem.NatSucc), kVar(4))), kVar(0)),
																		)),
																		kernel.App(kConst("Nonempty", lOne), kVar(0)),
																		kLam("cs'", sysCfgTy, kLam("hp", kAnd(
																			kApps(kConst(opsem.StepOrStutter), kVar(14), kVar(2), kVar(0)),
																			kApps(kVar(13), kernel.App(kVar(8), kernel.App(kConst(opsem.NatSucc), kVar(4))), kVar(0)),
																		),
																			kApps(kConst("Nonempty.intro", lOne),
																				kVar(2),
																				kApps(kConst(SubtypeMk),
																					sysCfgTy,
																					kLam("y", sysCfgTy, kAnd(
																						kApps(kConst(opsem.StepOrStutter), kVar(16), kVar(4), kVar(0)),
																						kApps(kVar(15), kernel.App(kVar(10), kernel.App(kConst(opsem.NatSucc), kVar(6))), kVar(0)),
																					)),
																					kVar(1),
																					kVar(0),
																				),
																			),
																		)),
																		kApps(kVar(9),
																			kernel.App(kVar(7), kVar(3)),
																			kernel.App(kVar(7), kernel.App(kConst(opsem.NatSucc), kVar(3))),
																			kVar(1),
																			kApps(kConst(SubtypeProp), sysCfgTy,
																				kLam("cs", sysCfgTy, kApps(kVar(13), kernel.App(kVar(8), kVar(4)), kVar(0))),
																				kVar(2)),
																			kernel.App(kVar(6), kVar(3)),
																		),
																	),
																),
																// 0=nx, 1=nxTy, 2=curVal, 3=cur, 4=n, 5=seq, 6=hInit, 7=hValid, 8=tri, 9=hR0, 10=hSim, 11=c0s, 12=c0i, 13=R, 14=pS, 15=pI
																kAndLeft(
																	kApps(kConst(opsem.StepOrStutter), kVar(14), kVar(2),
																		kApps(kConst(SubtypeVal), sysCfgTy,
																			kLam("cs'", sysCfgTy, kAnd(
																				kApps(kConst(opsem.StepOrStutter), kVar(15), kVar(3), kVar(0)),
																				kApps(kVar(14), kernel.App(kVar(9), kernel.App(kConst(opsem.NatSucc), kVar(5))), kVar(0)),
																			)),
																			kVar(0))),
																	kApps(kVar(13), kernel.App(kVar(8), kernel.App(kConst(opsem.NatSucc), kVar(4))),
																		kApps(kConst(SubtypeVal), sysCfgTy,
																			kLam("cs'", sysCfgTy, kAnd(
																				kApps(kConst(opsem.StepOrStutter), kVar(15), kVar(3), kVar(0)),
																				kApps(kVar(14), kernel.App(kVar(9), kernel.App(kConst(opsem.NatSucc), kVar(5))), kVar(0)),
																			)),
																			kVar(0))),
																	kApps(kConst(SubtypeProp), sysCfgTy,
																		kLam("cs'", sysCfgTy, kAnd(
																			kApps(kConst(opsem.StepOrStutter), kVar(15), kVar(3), kVar(0)),
																			kApps(kVar(14), kernel.App(kVar(9), kernel.App(kConst(opsem.NatSucc), kVar(5))), kVar(0)),
																		)),
																		kVar(0)),
																),
															),
														),
													),
												),
											),
											kAndIntro(
												kEq(sysCfgTy, kApps(kConst(SubtypeVal), sysCfgTy,
													kLam("cs", sysCfgTy, kApps(kVar(9), kernel.App(kVar(4), kConst(opsem.NatZero)), kVar(0))),
													kernel.App(kVar(0), kConst(opsem.NatZero))), kVar(6)),
												kPi("n", natTy, kApps(kVar(9), kernel.App(kVar(4), kVar(0)),
													kApps(kConst(SubtypeVal), sysCfgTy,
														kLam("cs", sysCfgTy, kApps(kVar(10), kernel.App(kVar(5), kVar(1)), kVar(0))),
														kernel.App(kVar(1), kVar(0))))),
												kEqRefl(sysCfgTy, kVar(6)),
												kLam("n", natTy,
													kApps(kConst(SubtypeProp), sysCfgTy,
														kLam("cs", sysCfgTy, kApps(kVar(10), kernel.App(kVar(5), kVar(1)), kVar(0))),
														kernel.App(kVar(1), kVar(0)))),
											),
										),
									),
								),
							),
						),
					),
				),
			),
		)),
	)))
	return proveAndAdd(env, RefinesSim, refinesSimProp(), proof)
}

func apply1ContractProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	unaryPredTy := kernel.Arrow(kConst(opsem.SysConfigType), tProp)
	return kPi("p", progTy, kPi("P", unaryPredTy, kPi("Q", unaryPredTy,
		kernel.Arrow(
			kApps(kConst(Assume1Contract), kVar(2), kVar(1), kVar(0)),
			kApps(kConst(UnarySafe), kVar(2), kVar(1), kVar(0)),
		),
	)))
}

func applyRelContractProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	relPredTy := kConst(RelPredType)
	return kPi("p", progTy, kPi("P", relPredTy, kPi("Q", relPredTy,
		kernel.Arrow(
			kApps(kConst(AssumeRelContract), kVar(2), kVar(1), kVar(0)),
			kApps(kConst(RelHoare), kVar(2), kVar(1), kVar(0)),
		),
	)))
}

func applyRelKContractProp() kernel.Term {
	natTy := kConst(opsem.NatType)
	progTy := kConst(opsem.ProgramType)
	kRelPredTy := kConst(KRelPredType)
	return kPi("k", natTy, kPi("p", progTy, kPi("P", kRelPredTy, kPi("Q", kRelPredTy,
		kernel.Arrow(
			kApps(kConst(AssumeRelKContract), kVar(3), kVar(2), kVar(1), kVar(0)),
			kApps(kConst(RelHoareK), kVar(3), kVar(2), kVar(1), kVar(0)),
		),
	))))
}

func relWeakenProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	infTrTy := kConst(opsem.InfTraceType)
	relPredTy := kConst(RelPredType)
	return kPi("p", progTy, kPi("P", relPredTy, kPi("P'", relPredTy, kPi("Q", relPredTy, kPi("Q'", relPredTy,
		kArrows(
			kPi("t1", infTrTy, kPi("t2", infTrTy, kernel.Arrow(kApps(kVar(4), kVar(1), kVar(0)), kApps(kVar(5), kVar(1), kVar(0))))),
			kPi("t1", infTrTy, kPi("t2", infTrTy, kernel.Arrow(kApps(kVar(3), kVar(1), kVar(0)), kApps(kVar(2), kVar(1), kVar(0))))),
			kApps(kConst(RelHoare), kVar(4), kVar(3), kVar(1)),
			kApps(kConst(RelHoare), kVar(4), kVar(2), kVar(0)),
		),
	)))))
}

func declassifyProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	infTrTy := kConst(opsem.InfTraceType)
	valTy := kConst(opsem.ValType)
	relPredTy := kConst(RelPredType)
	obsTy := kernel.Arrow(infTrTy, valTy)
	return kPi("p", progTy, kPi("P", relPredTy, kPi("Q", relPredTy, kPi("obs", obsTy,
		kernel.Arrow(
			kApps(kConst(RelHoare), kVar(3),
				kLam("t1", infTrTy, kLam("t2", infTrTy,
					kAnd(kApps(kVar(4), kVar(1), kVar(0)), kEq(valTy, kernel.App(kVar(2), kVar(1)), kernel.App(kVar(2), kVar(0)))))),
				kVar(1)),
			kApps(kConst(RelHoare), kVar(3), kVar(2),
				kLam("t1", infTrTy, kLam("t2", infTrTy,
					kernel.Arrow(
						kEq(valTy, kernel.App(kVar(2), kVar(1)), kernel.App(kVar(2), kVar(0))),
						kApps(kVar(3), kVar(1), kVar(0)),
					),
				))),
		),
	))))
}

func relHoareK2ToRelHoareProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	relPredTy := kConst(RelPredType)
	kTracesTy := kConst(KTracesType)
	zero := kConst(opsem.NatZero)
	one := kernel.App(kConst(opsem.NatSucc), zero)
	two := kernel.App(kConst(opsem.NatSucc), one)
	return kPi("p", progTy, kPi("P", relPredTy, kPi("Q", relPredTy,
		kernel.Arrow(
			kApps(kConst(RelHoareK), two, kVar(2),
				kLam("trs", kTracesTy, kApps(kVar(2), kernel.App(kVar(0), zero), kernel.App(kVar(0), one))),
				kLam("trs", kTracesTy, kApps(kVar(1), kernel.App(kVar(0), zero), kernel.App(kVar(0), one))),
			),
			kApps(kConst(RelHoare), kVar(2), kVar(1), kVar(0)),
		),
	)))
}

func refinesFinSimProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	sysCfgTy := kConst(opsem.SysConfigType)
	finTrTy := kConst(opsem.FinTraceType)
	simRelTy := kArrows(sysCfgTy, sysCfgTy, tProp)
	eqRel := kLam("a", sysCfgTy, kLam("b", sysCfgTy, kEq(sysCfgTy, kVar(1), kVar(0))))
	return kPi("pI", progTy, kPi("pS", progTy, kPi("R", simRelTy, kPi("tr", finTrTy,
		kArrows(
			kApps(kConst(SimulatesFin), kVar(3), kVar(2), kVar(1)),
			kApps(kConst(opsem.ValidFinTrace), kVar(3), kVar(0)),
			kPi("cs", sysCfgTy, kernel.Arrow(
				kApps(kConst("Rel.FinHeadMatch"), kVar(2), kVar(1), kVar(0)),
				kExists(finTrTy, kLam("trs", finTrTy,
					kAnd(
						kApps(kConst(opsem.ValidFinTrace), kVar(4), kVar(0)),
						kAnd(
							kApps(kConst("Rel.ListRel2"), kVar(3), kVar(2), kVar(0)),
							kApps(kConst("Rel.FinHeadMatch"), eqRel, kVar(0), kVar(1)),
						),
					),
				)),
			)),
		),
	))))
}

func refinesSimProp() kernel.Term {
	progTy := kConst(opsem.ProgramType)
	natTy := kConst(opsem.NatType)
	sysCfgTy := kConst(opsem.SysConfigType)
	infTrTy := kConst(opsem.InfTraceType)
	simRelTy := kArrows(sysCfgTy, sysCfgTy, tProp)
	return kPi("pI", progTy, kPi("pS", progTy, kPi("R", simRelTy,
		kPi("c0i", sysCfgTy, kPi("c0s", sysCfgTy,
			kArrows(
				kApps(kConst(Simulates), kVar(4), kVar(3), kVar(2)),
				kApps(kVar(2), kVar(1), kVar(0)),
				kPi("tri", infTrTy,
					kArrows(
						kApps(kConst(opsem.ValidInfTrace), kVar(5), kVar(0)),
						kEq(sysCfgTy, kernel.App(kVar(0), kConst(opsem.NatZero)), kVar(2)),
						kExists(infTrTy, kLam("trs", infTrTy,
							kAnd(
								kApps(kConst(opsem.ValidInfTrace), kVar(5), kVar(0)),
								kAnd(
									kEq(sysCfgTy, kernel.App(kVar(0), kConst(opsem.NatZero)), kVar(2)),
									kPi("n", natTy, kApps(kVar(5), kernel.App(kVar(2), kVar(0)), kernel.App(kVar(1), kVar(0)))),
								),
							),
						)),
					),
				),
			),
		)),
	)))
}
