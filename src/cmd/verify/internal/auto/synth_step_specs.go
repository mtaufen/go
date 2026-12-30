// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package auto

import (
	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/opsem"
)

type cgStepCtorSpec struct {
	idx      int
	binders  []hBnd
	build    func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term)
	recPrems []int
}

func cgEvalW(lh, gh, e, res kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.EvalEq), lh, gh, e, res)
}

func cgEvalLW(lh, gh, es, res kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.EvalListEq), lh, gh, es, res)
}

func cgRaceW(ps, vc, acc, res kernel.Term) kernel.Term {
	return Apps(kernel.Const(opsem.HasRaceEq), ps, vc, acc, res)
}

func cgStepSpecs() []cgStepCtorSpec {
	mkMinor := func(idx int, binders []hBnd, build func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term), recPrems []int) cgStepCtorSpec {
		return cgStepCtorSpec{idx: idx, binders: binders, build: build, recPrems: recPrems}
	}
	return []cgStepCtorSpec{
	//   0 StepSeqLeft
	mkMinor(0, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"s1", cgStmtTy()}, {"s1'", cgStmtTy()}, {"s2", cgStmtTy()}, {"l", cgLocTy()}, {"l'", cgLocTy()}, {"g", cgGTy()}, {"g'", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.CanSeqLeftEq"), v("s1"), kernel.Const("Bool.true")), cgStep(v("p"), v("tid"), cgRunCfg(v("s1"), v("l"), v("g")), cgRunCfg(v("s1'"), v("l'"), v("g'")))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.seq"), v("s1"), v("s2")), v("l"), v("g")),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.seq"), v("s1'"), v("s2")), v("l'"), v("g'")))
	}, []int{1}),
	//   1 StepSeqUB
	mkMinor(1, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"s1", cgStmtTy()}, {"s2", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{cgStep(v("p"), v("tid"), cgRunCfg(v("s1"), v("l"), v("g")), kernel.Const("CoreGo.Config.ub"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.seq"), v("s1"), v("s2")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{0}),
	//   2 StepSeqSkip
	mkMinor(2, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"s2", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.seq"), kernel.Const("CoreGo.Stmt.skip"), v("s2")), v("l"), v("g")),
				cgRunCfg(v("s2"), v("l"), v("g")))
	}, []int{}),
	//   3 StepSeqAbortPanic
	mkMinor(3, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"ve", cgExprTy()}, {"s2", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.seq"), kernel.App(kernel.Const("CoreGo.Stmt.panicRun"), v("ve")), v("s2")), v("l"), v("g")),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.panicRun"), v("ve")), v("l"), v("g")))
	}, []int{}),
	//   4 StepSeqAbortReturn
	mkMinor(4, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"res", cgListTy(cgExprTy())}, {"s2", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.seq"), kernel.App(kernel.Const("CoreGo.Stmt.returnRun"), v("res")), v("s2")), v("l"), v("g")),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.returnRun"), v("res")), v("l"), v("g")))
	}, []int{}),
	//   5 StepAssignLocal
	mkMinor(5, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"id", cgNatTy()}, {"ty", cgTyTy()}, {"rhs", cgExprTy()}, {"v", cgValTy()}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"ps'", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("rhs"), v("ps'")), cgEvalW(v("lh"), v("gh"), v("rhs"), cgSome(cgValTy(), v("v"))), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("id"), v("v"), v("lh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.ident"), v("id"), v("ty")), v("rhs")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//   6 StepAssignLocalRace
	mkMinor(6, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"id", cgNatTy()}, {"ty", cgTyTy()}, {"rhs", cgExprTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("rhs"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.ident"), v("id"), v("ty")), v("rhs")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//   7 StepAssignGlobalRace
	mkMinor(7, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"addr", cgNatTy()}, {"ty", cgTyTy()}, {"rhs", cgExprTy()}, {"tm", cgNatTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		vc := kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")); return []kernel.Term{Apps(kernel.Const("CoreGo.VCGetEq"), vc, v("tid"), v("tm")), cgRaceW(kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), vc, cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.write"), v("tm")), kernel.Const("Bool.true"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.global"), v("addr"), v("ty")), v("rhs")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//   8 StepAssignGlobalERace
	mkMinor(8, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"addr", cgNatTy()}, {"ty", cgTyTy()}, {"rhs", cgExprTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("rhs"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.global"), v("addr"), v("ty")), v("rhs")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//   9 StepAssignGlobalOK
	mkMinor(9, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"addr", cgNatTy()}, {"ty", cgTyTy()}, {"rhs", cgExprTy()}, {"val", cgValTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"tm", cgNatTy()}, {"gh", cgHeapTy()}, {"gh'", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"psR", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.write"), v("tm")); return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("rhs"), v("psR")), cgRaceW(v("psR"), v("vc'"), acc, kernel.Const("Bool.false")), cgEvalW(v("lh"), v("gh"), v("rhs"), cgSome(cgValTy(), v("val"))), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("gh"), v("addr"), v("val"), v("gh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.global"), v("addr"), v("ty")), v("rhs")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh'"), v("ms"), v("cs"), v("av"), cgCons(cgAccTy(), acc, v("psR")), v("na"), v("obs"))))
	}, []int{}),
	//  10 StepReadGlobalRace
	mkMinor(10, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"dstTy", cgTyTy()}, {"addr", cgNatTy()}, {"srcTy", cgTyTy()}, {"tm", cgNatTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		vc := kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")); return []kernel.Term{Apps(kernel.Const("CoreGo.VCGetEq"), vc, v("tid"), v("tm")), cgRaceW(kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), vc, cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.read"), v("tm")), kernel.Const("Bool.true"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.ident"), v("dst"), v("dstTy")), Apps(kernel.Const("CoreGo.Expr.global"), v("addr"), v("srcTy"))), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  11 StepReadGlobalOK
	mkMinor(11, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"dstTy", cgTyTy()}, {"addr", cgNatTy()}, {"srcTy", cgTyTy()}, {"val", cgValTy()}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"tm", cgNatTy()}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.read"), v("tm")); return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), cgRaceW(v("ps"), v("vc'"), acc, kernel.Const("Bool.false")), Apps(kernel.Const("CoreGo.HeapLookupEq"), v("gh"), v("addr"), cgSome(cgValTy(), v("val"))), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("val"), v("lh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.ident"), v("dst"), v("dstTy")), Apps(kernel.Const("CoreGo.Expr.global"), v("addr"), v("srcTy"))),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), cgCons(cgAccTy(), acc, v("ps")), v("na"), v("obs"))))
	}, []int{}),
	//  12 StepIfTrue
	mkMinor(12, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"c", cgExprTy()}, {"s1", cgStmtTy()}, {"s2", cgStmtTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"ps'", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("c"), v("ps'")), cgEvalW(v("lh"), v("gh"), v("c"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.bool"), kernel.Const("Bool.true"))))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.if"), v("c"), v("s1"), v("s2")), cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(v("s1"), cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")), cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//  13 StepIfFalse
	mkMinor(13, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"c", cgExprTy()}, {"s1", cgStmtTy()}, {"s2", cgStmtTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"ps'", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("c"), v("ps'")), cgEvalW(v("lh"), v("gh"), v("c"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.bool"), kernel.Const("Bool.false"))))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.if"), v("c"), v("s1"), v("s2")), cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(v("s2"), cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")), cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//  14 StepIfExprRace
	mkMinor(14, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"c", cgExprTy()}, {"s1", cgStmtTy()}, {"s2", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("c"))}, cgStep(v("p"), v("tid"), cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.if"), v("c"), v("s1"), v("s2")), v("l"), v("g")), kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  15 StepForTrue
	mkMinor(15, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"c", cgExprTy()}, {"b", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{cgEvalW(kernel.App(kernel.Const("CoreGo.LocalState.locals"), v("l")), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("c"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.bool"), kernel.Const("Bool.true"))))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.for"), cgSome(cgExprTy(), v("c")), v("b")), v("l"), v("g")),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.forRun"), cgSome(cgExprTy(), v("c")), v("b"), v("b")), v("l"), v("g")))
	}, []int{}),
	//  16 StepForFalse
	mkMinor(16, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"c", cgExprTy()}, {"b", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{cgEvalW(kernel.App(kernel.Const("CoreGo.LocalState.locals"), v("l")), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("c"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.bool"), kernel.Const("Bool.false"))))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.for"), cgSome(cgExprTy(), v("c")), v("b")), v("l"), v("g")),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"), v("l"), v("g")))
	}, []int{}),
	//  17 StepForUncond
	mkMinor(17, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"b", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.for"), cgNone(cgExprTy()), v("b")), v("l"), v("g")),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.forRun"), cgNone(cgExprTy()), v("b"), v("b")), v("l"), v("g")))
	}, []int{}),
	//  18 StepAtomicLoad
	mkMinor(18, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"addr", cgNatTy()}, {"val", cgValTy()}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"avc", cgVCTy()}, {"vcJ", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"tm", cgNatTy()}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.atomicRead"), v("tm")); return []kernel.Term{Apps(kernel.Const("CoreGo.HeapLookupEq"), v("gh"), v("addr"), cgSome(cgValTy(), v("val"))), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("val"), v("lh'")), Apps(kernel.Const("CoreGo.VCMapGetEq"), v("av"), v("addr"), v("avc")), Apps(kernel.Const("CoreGo.VCJoinEq"), v("vc"), v("avc"), v("vcJ")), Apps(kernel.Const("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), cgRaceW(v("ps"), v("vc'"), acc, kernel.Const("Bool.false"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.atomicLoad"), v("dst"), v("addr")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), cgCons(cgAccTy(), acc, v("ps")), v("na"), v("obs"))))
	}, []int{}),
	//  19 StepAtomicLoadRace
	mkMinor(19, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"addr", cgNatTy()}, {"avc", cgVCTy()}, {"vcJ", cgVCTy()}, {"vc'", cgVCTy()}, {"tm", cgNatTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.atomicRead"), v("tm")); return []kernel.Term{Apps(kernel.Const("CoreGo.VCMapGetEq"), kernel.App(kernel.Const("CoreGo.GlobalState.atomicVC"), v("g")), v("addr"), v("avc")), Apps(kernel.Const("CoreGo.VCJoinEq"), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("avc"), v("vcJ")), Apps(kernel.Const("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), cgRaceW(kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), v("vc'"), acc, kernel.Const("Bool.true"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.atomicLoad"), v("dst"), v("addr")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  20 StepAtomicStore
	mkMinor(20, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"addr", cgNatTy()}, {"ve", cgExprTy()}, {"val", cgValTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"tm", cgNatTy()}, {"gh", cgHeapTy()}, {"gh'", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"oldAvc", cgVCTy()}, {"newAvc", cgVCTy()}, {"av'", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.atomicWrite"), v("tm")); return []kernel.Term{cgEvalW(v("lh"), v("gh"), v("ve"), cgSome(cgValTy(), v("val"))), Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), cgRaceW(v("ps"), v("vc'"), acc, kernel.Const("Bool.false")), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("gh"), v("addr"), v("val"), v("gh'")), Apps(kernel.Const("CoreGo.VCMapGetEq"), v("av"), v("addr"), v("oldAvc")), Apps(kernel.Const("CoreGo.VCJoinEq"), v("oldAvc"), v("vc'"), v("newAvc")), Apps(kernel.Const("CoreGo.VCMapSetEq"), v("av"), v("addr"), v("newAvc"), v("av'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.atomicStore"), v("addr"), v("ve")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh'"), v("ms"), v("cs"), v("av'"), cgCons(cgAccTy(), acc, v("ps")), v("na"), v("obs"))))
	}, []int{}),
	//  21 StepAtomicStoreRace
	mkMinor(21, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"addr", cgNatTy()}, {"ve", cgExprTy()}, {"vc'", cgVCTy()}, {"tm", cgNatTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.atomicWrite"), v("tm")); return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), cgRaceW(kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), v("vc'"), acc, kernel.Const("Bool.true"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.atomicStore"), v("addr"), v("ve")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  22 StepAtomicAdd
	mkMinor(22, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"addr", cgNatTy()}, {"de", cgExprTy()}, {"oldV", cgValTy()}, {"dV", cgValTy()}, {"newV", cgValTy()}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"oldAvc", cgVCTy()}, {"vcJ", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"tm", cgNatTy()}, {"gh", cgHeapTy()}, {"gh'", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"av'", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.atomicWrite"), v("tm")); return []kernel.Term{Apps(kernel.Const("CoreGo.HeapLookupEq"), v("gh"), v("addr"), cgSome(cgValTy(), v("oldV"))), cgEvalW(v("lh"), v("gh"), v("de"), cgSome(cgValTy(), v("dV"))), Apps(kernel.Const("CoreGo.EvalBinOpEq"), kernel.Const("CoreGo.BinOp.add"), v("oldV"), v("dV"), cgSome(cgValTy(), v("newV"))), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("newV"), v("lh'")), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("gh"), v("addr"), v("newV"), v("gh'")), Apps(kernel.Const("CoreGo.VCMapGetEq"), v("av"), v("addr"), v("oldAvc")), Apps(kernel.Const("CoreGo.VCJoinEq"), v("vc"), v("oldAvc"), v("vcJ")), Apps(kernel.Const("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), cgRaceW(v("ps"), v("vc'"), acc, kernel.Const("Bool.false")), Apps(kernel.Const("CoreGo.VCMapSetEq"), v("av"), v("addr"), v("vc'"), v("av'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.atomicAdd"), v("dst"), v("addr"), v("de")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh'"), v("ms"), v("cs"), v("av'"), cgCons(cgAccTy(), acc, v("ps")), v("na"), v("obs"))))
	}, []int{}),
	//  23 StepAtomicAddRace
	mkMinor(23, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"addr", cgNatTy()}, {"de", cgExprTy()}, {"oldAvc", cgVCTy()}, {"vcJ", cgVCTy()}, {"vc'", cgVCTy()}, {"tm", cgNatTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.atomicWrite"), v("tm")); return []kernel.Term{Apps(kernel.Const("CoreGo.VCMapGetEq"), kernel.App(kernel.Const("CoreGo.GlobalState.atomicVC"), v("g")), v("addr"), v("oldAvc")), Apps(kernel.Const("CoreGo.VCJoinEq"), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("oldAvc"), v("vcJ")), Apps(kernel.Const("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), cgRaceW(kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), v("vc'"), acc, kernel.Const("Bool.true"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.atomicAdd"), v("dst"), v("addr"), v("de")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  24 StepAtomicCASOk
	mkMinor(24, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"addr", cgNatTy()}, {"oe", cgExprTy()}, {"ne", cgExprTy()}, {"curV", cgValTy()}, {"oldV", cgValTy()}, {"newV", cgValTy()}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"oldAvc", cgVCTy()}, {"vcJ", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"tm", cgNatTy()}, {"gh", cgHeapTy()}, {"gh'", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"av'", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.atomicWrite"), v("tm")); return []kernel.Term{Apps(kernel.Const("CoreGo.HeapLookupEq"), v("gh"), v("addr"), cgSome(cgValTy(), v("curV"))), cgEvalW(v("lh"), v("gh"), v("oe"), cgSome(cgValTy(), v("oldV"))), cgEvalW(v("lh"), v("gh"), v("ne"), cgSome(cgValTy(), v("newV"))), MkEq(LevelOne, cgBoolTy(), Apps(kernel.Const("CoreGo.Val.eqb"), v("curV"), v("oldV")), kernel.Const("Bool.true")), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("dst"), kernel.App(kernel.Const("CoreGo.Val.bool"), kernel.Const("Bool.true")), v("lh'")), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("gh"), v("addr"), v("newV"), v("gh'")), Apps(kernel.Const("CoreGo.VCMapGetEq"), v("av"), v("addr"), v("oldAvc")), Apps(kernel.Const("CoreGo.VCJoinEq"), v("vc"), v("oldAvc"), v("vcJ")), Apps(kernel.Const("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), cgRaceW(v("ps"), v("vc'"), acc, kernel.Const("Bool.false")), Apps(kernel.Const("CoreGo.VCMapSetEq"), v("av"), v("addr"), v("vc'"), v("av'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.atomicCAS"), v("dst"), v("addr"), v("oe"), v("ne")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh'"), v("ms"), v("cs"), v("av'"), cgCons(cgAccTy(), acc, v("ps")), v("na"), v("obs"))))
	}, []int{}),
	//  25 StepAtomicCASOkRace
	mkMinor(25, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"addr", cgNatTy()}, {"oe", cgExprTy()}, {"ne", cgExprTy()}, {"curV", cgValTy()}, {"oldV", cgValTy()}, {"oldAvc", cgVCTy()}, {"vcJ", cgVCTy()}, {"vc'", cgVCTy()}, {"tm", cgNatTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.atomicWrite"), v("tm")); return []kernel.Term{Apps(kernel.Const("CoreGo.HeapLookupEq"), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("addr"), cgSome(cgValTy(), v("curV"))), cgEvalW(kernel.App(kernel.Const("CoreGo.LocalState.locals"), v("l")), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("oe"), cgSome(cgValTy(), v("oldV"))), MkEq(LevelOne, cgBoolTy(), Apps(kernel.Const("CoreGo.Val.eqb"), v("curV"), v("oldV")), kernel.Const("Bool.true")), Apps(kernel.Const("CoreGo.VCMapGetEq"), kernel.App(kernel.Const("CoreGo.GlobalState.atomicVC"), v("g")), v("addr"), v("oldAvc")), Apps(kernel.Const("CoreGo.VCJoinEq"), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("oldAvc"), v("vcJ")), Apps(kernel.Const("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), cgRaceW(kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), v("vc'"), acc, kernel.Const("Bool.true"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.atomicCAS"), v("dst"), v("addr"), v("oe"), v("ne")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  26 StepAtomicCASFail
	mkMinor(26, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"addr", cgNatTy()}, {"oe", cgExprTy()}, {"ne", cgExprTy()}, {"curV", cgValTy()}, {"oldV", cgValTy()}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"oldAvc", cgVCTy()}, {"vcJ", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"tm", cgNatTy()}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.atomicRead"), v("tm")); return []kernel.Term{Apps(kernel.Const("CoreGo.HeapLookupEq"), v("gh"), v("addr"), cgSome(cgValTy(), v("curV"))), cgEvalW(v("lh"), v("gh"), v("oe"), cgSome(cgValTy(), v("oldV"))), MkEq(LevelOne, cgBoolTy(), Apps(kernel.Const("CoreGo.Val.eqb"), v("curV"), v("oldV")), kernel.Const("Bool.false")), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("dst"), kernel.App(kernel.Const("CoreGo.Val.bool"), kernel.Const("Bool.false")), v("lh'")), Apps(kernel.Const("CoreGo.VCMapGetEq"), v("av"), v("addr"), v("oldAvc")), Apps(kernel.Const("CoreGo.VCJoinEq"), v("vc"), v("oldAvc"), v("vcJ")), Apps(kernel.Const("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), cgRaceW(v("ps"), v("vc'"), acc, kernel.Const("Bool.false"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.atomicCAS"), v("dst"), v("addr"), v("oe"), v("ne")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), cgCons(cgAccTy(), acc, v("ps")), v("na"), v("obs"))))
	}, []int{}),
	//  27 StepAtomicCASFailRace
	mkMinor(27, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"addr", cgNatTy()}, {"oe", cgExprTy()}, {"ne", cgExprTy()}, {"curV", cgValTy()}, {"oldV", cgValTy()}, {"oldAvc", cgVCTy()}, {"vcJ", cgVCTy()}, {"vc'", cgVCTy()}, {"tm", cgNatTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.atomicRead"), v("tm")); return []kernel.Term{Apps(kernel.Const("CoreGo.HeapLookupEq"), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("addr"), cgSome(cgValTy(), v("curV"))), cgEvalW(kernel.App(kernel.Const("CoreGo.LocalState.locals"), v("l")), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("oe"), cgSome(cgValTy(), v("oldV"))), MkEq(LevelOne, cgBoolTy(), Apps(kernel.Const("CoreGo.Val.eqb"), v("curV"), v("oldV")), kernel.Const("Bool.false")), Apps(kernel.Const("CoreGo.VCMapGetEq"), kernel.App(kernel.Const("CoreGo.GlobalState.atomicVC"), v("g")), v("addr"), v("oldAvc")), Apps(kernel.Const("CoreGo.VCJoinEq"), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("oldAvc"), v("vcJ")), Apps(kernel.Const("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), cgRaceW(kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), v("vc'"), acc, kernel.Const("Bool.true"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.atomicCAS"), v("dst"), v("addr"), v("oe"), v("ne")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  28 StepMutexLock
	mkMinor(28, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"muE", cgExprTy()}, {"addr", cgNatTy()}, {"relVC", cgVCTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vcJ", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"ms'", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{cgEvalW(v("lh"), v("gh"), v("muE"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.mutex"), v("addr")))), Apps(kernel.Const("CoreGo.MutexLookupEq"), v("ms"), v("addr"), cgSome(cgMuTy(), kernel.App(kernel.Const("CoreGo.MutexState.unlocked"), v("relVC")))), Apps(kernel.Const("CoreGo.VCJoinEq"), v("vc"), v("relVC"), v("vcJ")), Apps(kernel.Const("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.MutexWriteEq"), v("ms"), v("addr"), kernel.App(kernel.Const("CoreGo.MutexState.locked"), v("tid")), v("ms'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.lock"), v("muE")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms'"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))))
	}, []int{}),
	//  29 StepMutexUnlock
	mkMinor(29, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"muE", cgExprTy()}, {"addr", cgNatTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"ms'", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{cgEvalW(v("lh"), v("gh"), v("muE"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.mutex"), v("addr")))), Apps(kernel.Const("CoreGo.MutexLookupEq"), v("ms"), v("addr"), cgSome(cgMuTy(), kernel.App(kernel.Const("CoreGo.MutexState.locked"), v("tid")))), Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.MutexWriteEq"), v("ms"), v("addr"), kernel.App(kernel.Const("CoreGo.MutexState.unlocked"), v("vc'")), v("ms'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.unlock"), v("muE")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms'"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))))
	}, []int{}),
	//  30 StepMutexUnlockUB
	mkMinor(30, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"muE", cgExprTy()}, {"addr", cgNatTy()}, {"relVC", cgVCTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{cgEvalW(kernel.App(kernel.Const("CoreGo.LocalState.locals"), v("l")), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("muE"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.mutex"), v("addr")))), Apps(kernel.Const("CoreGo.MutexLookupEq"), kernel.App(kernel.Const("CoreGo.GlobalState.mutexes"), v("g")), v("addr"), cgSome(cgMuTy(), kernel.App(kernel.Const("CoreGo.MutexState.unlocked"), v("relVC"))))}, cgStep(v("p"), v("tid"), cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.unlock"), v("muE")), v("l"), v("g")), kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  31 StepMutexUnlockOtherUB
	mkMinor(31, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"other", cgNatTy()}, {"muE", cgExprTy()}, {"addr", cgNatTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{cgEvalW(kernel.App(kernel.Const("CoreGo.LocalState.locals"), v("l")), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("muE"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.mutex"), v("addr")))), Apps(kernel.Const("CoreGo.MutexLookupEq"), kernel.App(kernel.Const("CoreGo.GlobalState.mutexes"), v("g")), v("addr"), cgSome(cgMuTy(), kernel.App(kernel.Const("CoreGo.MutexState.locked"), v("other")))), Apps(kernel.Const("CoreGo.NotTidEq"), v("tid"), v("other"), kernel.Const("Bool.true"))}, cgStep(v("p"), v("tid"), cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.unlock"), v("muE")), v("l"), v("g")), kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  32 StepChanSend
	mkMinor(32, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"chE", cgExprTy()}, {"vE", cgExprTy()}, {"addr", cgNatTy()}, {"val", cgValTy()}, {"cap", cgNatTy()}, {"buf", cgListTy(cgChEntryTy())}, {"closeVC", cgVCTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"cs'", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		newBuf := Apps(kernel.Const("List.append"), cgChEntryTy(), v("buf"), cgCons(cgChEntryTy(), cgPair(cgValTy(), cgVCTy(), v("val"), v("vc'")), cgNil(cgChEntryTy()))); return []kernel.Term{cgEvalW(v("lh"), v("gh"), v("chE"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.chan"), v("addr")))), cgEvalW(v("lh"), v("gh"), v("vE"), cgSome(cgValTy(), v("val"))), Apps(kernel.Const("CoreGo.ChanLookupEq"), v("cs"), v("addr"), cgSome(cgChTy(), Apps(kernel.Const("CoreGo.ChanState.mk"), v("cap"), kernel.Const("Bool.false"), v("buf"), v("closeVC")))), Apps(kernel.Const("CoreGo.LenLtbEq"), v("buf"), v("cap"), kernel.Const("Bool.true")), Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.ChanWriteEq"), v("cs"), v("addr"), Apps(kernel.Const("CoreGo.ChanState.mk"), v("cap"), kernel.Const("Bool.false"), newBuf, v("closeVC")), v("cs'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.send"), v("chE"), v("vE")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs'"), v("av"), v("ps"), v("na"), v("obs"))))
	}, []int{}),
	//  33 StepChanSendClosedUB
	mkMinor(33, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"chE", cgExprTy()}, {"vE", cgExprTy()}, {"addr", cgNatTy()}, {"cap", cgNatTy()}, {"buf", cgListTy(cgChEntryTy())}, {"closeVC", cgVCTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{cgEvalW(kernel.App(kernel.Const("CoreGo.LocalState.locals"), v("l")), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("chE"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.chan"), v("addr")))), Apps(kernel.Const("CoreGo.ChanLookupEq"), kernel.App(kernel.Const("CoreGo.GlobalState.chans"), v("g")), v("addr"), cgSome(cgChTy(), Apps(kernel.Const("CoreGo.ChanState.mk"), v("cap"), kernel.Const("Bool.true"), v("buf"), v("closeVC"))))}, cgStep(v("p"), v("tid"), cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.send"), v("chE"), v("vE")), v("l"), v("g")), kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  34 StepChanRecv
	mkMinor(34, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"dstTy", cgTyTy()}, {"chE", cgExprTy()}, {"addr", cgNatTy()}, {"cap", cgNatTy()}, {"closed", cgBoolTy()}, {"val", cgValTy()}, {"msgVC", cgVCTy()}, {"rest", cgListTy(cgChEntryTy())}, {"closeVC", cgVCTy()}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vcJ", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"cs'", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{cgEvalW(v("lh"), v("gh"), v("chE"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.chan"), v("addr")))), Apps(kernel.Const("CoreGo.ChanLookupEq"), v("cs"), v("addr"), cgSome(cgChTy(), Apps(kernel.Const("CoreGo.ChanState.mk"), v("cap"), v("closed"), cgCons(cgChEntryTy(), cgPair(cgValTy(), cgVCTy(), v("val"), v("msgVC")), v("rest")), v("closeVC")))), Apps(kernel.Const("CoreGo.VCJoinEq"), v("vc"), v("msgVC"), v("vcJ")), Apps(kernel.Const("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("val"), v("lh'")), Apps(kernel.Const("CoreGo.ChanWriteEq"), v("cs"), v("addr"), Apps(kernel.Const("CoreGo.ChanState.mk"), v("cap"), v("closed"), v("rest"), v("closeVC")), v("cs'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.ident"), v("dst"), v("dstTy")), kernel.App(kernel.Const("CoreGo.Expr.recv"), v("chE"))),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs'"), v("av"), v("ps"), v("na"), v("obs"))))
	}, []int{}),
	//  35 StepChanRecvClosed
	mkMinor(35, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"dstTy", cgTyTy()}, {"chE", cgExprTy()}, {"addr", cgNatTy()}, {"cap", cgNatTy()}, {"closeVC", cgVCTy()}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vcJ", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{cgEvalW(v("lh"), v("gh"), v("chE"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.chan"), v("addr")))), Apps(kernel.Const("CoreGo.ChanLookupEq"), v("cs"), v("addr"), cgSome(cgChTy(), Apps(kernel.Const("CoreGo.ChanState.mk"), v("cap"), kernel.Const("Bool.true"), cgNil(cgChEntryTy()), v("closeVC")))), Apps(kernel.Const("CoreGo.VCJoinEq"), v("vc"), v("closeVC"), v("vcJ")), Apps(kernel.Const("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("dst"), kernel.Const("CoreGo.Val.nil"), v("lh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.ident"), v("dst"), v("dstTy")), kernel.App(kernel.Const("CoreGo.Expr.recv"), v("chE"))),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))))
	}, []int{}),
	//  36 StepChanClose
	mkMinor(36, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"chE", cgExprTy()}, {"addr", cgNatTy()}, {"cap", cgNatTy()}, {"buf", cgListTy(cgChEntryTy())}, {"oldCloseVC", cgVCTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"cs'", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{cgEvalW(v("lh"), v("gh"), v("chE"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.chan"), v("addr")))), Apps(kernel.Const("CoreGo.ChanLookupEq"), v("cs"), v("addr"), cgSome(cgChTy(), Apps(kernel.Const("CoreGo.ChanState.mk"), v("cap"), kernel.Const("Bool.false"), v("buf"), v("oldCloseVC")))), Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.ChanWriteEq"), v("cs"), v("addr"), Apps(kernel.Const("CoreGo.ChanState.mk"), v("cap"), kernel.Const("Bool.true"), v("buf"), v("vc'")), v("cs'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.close"), v("chE")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs'"), v("av"), v("ps"), v("na"), v("obs"))))
	}, []int{}),
	//  37 StepChanCloseClosedUB
	mkMinor(37, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"chE", cgExprTy()}, {"addr", cgNatTy()}, {"cap", cgNatTy()}, {"buf", cgListTy(cgChEntryTy())}, {"closeVC", cgVCTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{cgEvalW(kernel.App(kernel.Const("CoreGo.LocalState.locals"), v("l")), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("chE"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.chan"), v("addr")))), Apps(kernel.Const("CoreGo.ChanLookupEq"), kernel.App(kernel.Const("CoreGo.GlobalState.chans"), v("g")), v("addr"), cgSome(cgChTy(), Apps(kernel.Const("CoreGo.ChanState.mk"), v("cap"), kernel.Const("Bool.true"), v("buf"), v("closeVC"))))}, cgStep(v("p"), v("tid"), cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.close"), v("chE")), v("l"), v("g")), kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  38 StepSelectDefault
	mkMinor(38, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"body", cgStmtTy()}, {"arms", cgListTy(cgArmTy())}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("List.In"), cgArmTy(), cgPair(cgCommTy(), cgStmtTy(), kernel.Const("CoreGo.CommOp.default"), v("body")), v("arms")), Apps(kernel.Const("CoreGo.NoCommReadyEq"), v("l"), v("g"), v("arms"), kernel.Const("Bool.true"))}, cgStep(v("p"), v("tid"), cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.select"), v("arms")), v("l"), v("g")), cgRunCfg(v("body"), v("l"), v("g")))
	}, []int{}),
	//  39 StepSelectSend
	mkMinor(39, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"ch", cgExprTy()}, {"valE", cgExprTy()}, {"body", cgStmtTy()}, {"arms", cgListTy(cgArmTy())}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		op := Apps(kernel.Const("CoreGo.CommOp.send"), v("ch"), v("valE")); return []kernel.Term{Apps(kernel.Const("List.In"), cgArmTy(), cgPair(cgCommTy(), cgStmtTy(), op, v("body")), v("arms")), Apps(kernel.Const("CoreGo.CommReadyEq"), v("l"), v("g"), op, kernel.Const("Bool.true"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.select"), v("arms")), v("l"), v("g")),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.seq"), Apps(kernel.Const("CoreGo.Stmt.send"), v("ch"), v("valE")), v("body")), v("l"), v("g")))
	}, []int{}),
	//  40 StepSelectRecv
	mkMinor(40, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"ch", cgExprTy()}, {"dst", cgNatTy()}, {"dstTy", cgTyTy()}, {"body", cgStmtTy()}, {"arms", cgListTy(cgArmTy())}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		op := Apps(kernel.Const("CoreGo.CommOp.recv"), v("ch"), v("dst")); return []kernel.Term{Apps(kernel.Const("List.In"), cgArmTy(), cgPair(cgCommTy(), cgStmtTy(), op, v("body")), v("arms")), Apps(kernel.Const("CoreGo.CommReadyEq"), v("l"), v("g"), op, kernel.Const("Bool.true"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.select"), v("arms")), v("l"), v("g")),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.seq"), Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.ident"), v("dst"), v("dstTy")), kernel.App(kernel.Const("CoreGo.Expr.recv"), v("ch"))), v("body")), v("l"), v("g")))
	}, []int{}),
	//  41 StepDeferPush
	mkMinor(41, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"funcId", cgNatTy()}, {"argEs", cgListTy(cgExprTy())}, {"argVs", cgListTy(cgValTy())}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{cgEvalLW(v("lh"), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("argEs"), cgSome(cgListTy(cgValTy()), v("argVs")))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.defer"), v("funcId"), v("argEs")), cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), v("g")),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"), cgLoc(v("lh"), cgCons(cgDefTy(), Apps(kernel.Const("CoreGo.DeferFrame.mk"), v("funcId"), v("argVs")), v("ds")), v("pan"), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  42 StepReturnStart
	mkMinor(42, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"re", cgExprTy()}, {"rest", cgListTy(cgExprTy())}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		res := cgCons(cgExprTy(), v("re"), v("rest")); return []kernel.Term{}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.return"), res), v("l"), v("g")),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.returnRun"), res), v("l"), v("g")))
	}, []int{}),
	//  43 StepReturnVoidStart
	mkMinor(43, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.return"), cgNil(cgExprTy())), v("l"), v("g")),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.returnRun"), cgNil(cgExprTy())), v("l"), v("g")))
	}, []int{}),
	//  44 StepReturnRunDefer
	mkMinor(44, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"res", cgListTy(cgExprTy())}, {"funcId", cgNatTy()}, {"argVs", cgListTy(cgValTy())}, {"fn", cgFuncTy()}, {"rest", cgListTy(cgDefTy())}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.FuncLookupEq"), v("p"), v("funcId"), cgSome(cgFuncTy(), v("fn"))), Apps(kernel.Const("CoreGo.BindParamsEq"), v("lh"), kernel.App(kernel.Const("CoreGo.Func.params"), v("fn")), v("argVs"), v("lh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.returnRun"), v("res")),
					cgLoc(v("lh"), cgCons(cgDefTy(), Apps(kernel.Const("CoreGo.DeferFrame.mk"), v("funcId"), v("argVs")), v("rest")), v("pan"), v("vc"), v("fs")), v("g")),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.seq"), kernel.App(kernel.Const("CoreGo.Func.body"), v("fn")), kernel.App(kernel.Const("CoreGo.Stmt.returnRun"), v("res"))),
					cgLoc(v("lh'"), v("rest"), v("pan"), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  45 StepReturnDone
	mkMinor(45, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"re", cgExprTy()}, {"rest", cgListTy(cgExprTy())}, {"val", cgValTy()}, {"lh", cgHeapTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"ps'", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		res := cgCons(cgExprTy(), v("re"), v("rest")); return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprListGlobalRace"), v("ps"), v("vc'"), v("tid"), res, v("ps'")), cgEvalW(v("lh"), v("gh"), v("re"), cgSome(cgValTy(), v("val")))}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.returnRun"), res),
					cgLoc(v("lh"), cgNil(cgDefTy()), kernel.Const("CoreGo.PanicState.none"), v("vc"), cgNil(cgFrTy())),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				Apps(kernel.Const("CoreGo.Config.returned"), v("val"),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//  46 StepReturnDoneRace
	mkMinor(46, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"re", cgExprTy()}, {"rest", cgListTy(cgExprTy())}, {"lh", cgHeapTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		res := cgCons(cgExprTy(), v("re"), v("rest")); return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.HasExprListGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), v("vc'"), v("tid"), res)}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.returnRun"), res),
					cgLoc(v("lh"), cgNil(cgDefTy()), kernel.Const("CoreGo.PanicState.none"), v("vc"), cgNil(cgFrTy())), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  47 StepReturnVoidDone
	mkMinor(47, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"lh", cgHeapTy()}, {"vc", cgVCTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.returnRun"), cgNil(cgExprTy())), cgLoc(v("lh"), cgNil(cgDefTy()), kernel.Const("CoreGo.PanicState.none"), v("vc"), cgNil(cgFrTy())), v("g")),
				Apps(kernel.Const("CoreGo.Config.returned"), kernel.Const("CoreGo.Val.nil"), v("g")))
	}, []int{}),
	//  48 StepPanic
	mkMinor(48, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"ve", cgExprTy()}, {"val", cgValTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{cgEvalW(v("lh"), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("ve"), cgSome(cgValTy(), v("val")))}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.panic"), v("ve")), cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), v("g")),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.panicRun"), v("ve")), cgLoc(v("lh"), v("ds"), kernel.App(kernel.Const("CoreGo.PanicState.panicking"), v("val")), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  49 StepPanicRunDefer
	mkMinor(49, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"ve", cgExprTy()}, {"pv", cgValTy()}, {"funcId", cgNatTy()}, {"argVs", cgListTy(cgValTy())}, {"fn", cgFuncTy()}, {"rest", cgListTy(cgDefTy())}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"vc", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.FuncLookupEq"), v("p"), v("funcId"), cgSome(cgFuncTy(), v("fn"))), Apps(kernel.Const("CoreGo.BindParamsEq"), v("lh"), kernel.App(kernel.Const("CoreGo.Func.params"), v("fn")), v("argVs"), v("lh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.panicRun"), v("ve")),
					cgLoc(v("lh"), cgCons(cgDefTy(), Apps(kernel.Const("CoreGo.DeferFrame.mk"), v("funcId"), v("argVs")), v("rest")), kernel.App(kernel.Const("CoreGo.PanicState.panicking"), v("pv")), v("vc"), v("fs")), v("g")),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.seq"), kernel.App(kernel.Const("CoreGo.Func.body"), v("fn")), kernel.App(kernel.Const("CoreGo.Stmt.panicRun"), v("ve"))),
					cgLoc(v("lh'"), v("rest"), kernel.App(kernel.Const("CoreGo.PanicState.panicking"), v("pv")), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  50 StepPanicRecovered
	mkMinor(50, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"ve", cgExprTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"vc", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.panicRun"), v("ve")), cgLoc(v("lh"), v("ds"), kernel.Const("CoreGo.PanicState.none"), v("vc"), v("fs")), v("g")),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"), cgLoc(v("lh"), v("ds"), kernel.Const("CoreGo.PanicState.none"), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  51 StepPanicUncaught
	mkMinor(51, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"ve", cgExprTy()}, {"pv", cgValTy()}, {"lh", cgHeapTy()}, {"vc", cgVCTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.panicRun"), v("ve")), cgLoc(v("lh"), cgNil(cgDefTy()), kernel.App(kernel.Const("CoreGo.PanicState.panicking"), v("pv")), v("vc"), cgNil(cgFrTy())), v("g")),
				Apps(kernel.Const("CoreGo.Config.panicked"), v("pv"), v("g")))
	}, []int{}),
	//  52 StepRecover
	mkMinor(52, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"dstTy", cgTyTy()}, {"pv", cgValTy()}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"vc", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("pv"), v("lh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.ident"), v("dst"), v("dstTy")), kernel.Const("CoreGo.Expr.recover")),
					cgLoc(v("lh"), v("ds"), kernel.App(kernel.Const("CoreGo.PanicState.panicking"), v("pv")), v("vc"), v("fs")), v("g")),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), kernel.Const("CoreGo.PanicState.none"), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  53 StepDeclInit
	mkMinor(53, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"id", cgNatTy()}, {"ty", cgTyTy()}, {"init", cgExprTy()}, {"val", cgValTy()}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"ps'", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("init"), v("ps'")), cgEvalW(v("lh"), v("gh"), v("init"), cgSome(cgValTy(), v("val"))), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("id"), v("val"), v("lh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.decl"), v("id"), v("ty"), cgSome(cgExprTy(), v("init"))),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//  54 StepDeclInitRace
	mkMinor(54, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"id", cgNatTy()}, {"ty", cgTyTy()}, {"init", cgExprTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("init"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.decl"), v("id"), v("ty"), cgSome(cgExprTy(), v("init"))), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  55 StepDeclZero
	mkMinor(55, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"id", cgNatTy()}, {"ty", cgTyTy()}, {"zv", cgValTy()}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.ZeroValEq"), v("ty"), v("zv")), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("id"), v("zv"), v("lh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.decl"), v("id"), v("ty"), cgNone(cgExprTy())),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), v("g")),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  56 StepExprSkip
	mkMinor(56, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"e", cgExprTy()}, {"val", cgValTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"ps'", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("e"), v("ps'")), cgEvalW(v("lh"), v("gh"), v("e"), cgSome(cgValTy(), v("val")))}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.expr"), v("e")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//  57 StepExprRace
	mkMinor(57, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"e", cgExprTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("e"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.expr"), v("e")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  58 StepAssertTrue
	mkMinor(58, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"c", cgExprTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"ps'", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("c"), v("ps'")), cgEvalW(v("lh"), v("gh"), v("c"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.bool"), kernel.Const("Bool.true"))))}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.assert"), v("c")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//  59 StepAssertFalsePanic
	mkMinor(59, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"c", cgExprTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"ps'", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("c"), v("ps'")), cgEvalW(v("lh"), v("gh"), v("c"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.bool"), kernel.Const("Bool.false"))))}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.assert"), v("c")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.panic"), kernel.Const("CoreGo.assertFailedExpr")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//  60 StepAssertRace
	mkMinor(60, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"c", cgExprTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("c"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.assert"), v("c")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  61 StepObserve
	mkMinor(61, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"es", cgListTy(cgExprTy())}, {"vs", cgListTy(cgValTy())}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"ps'", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprListGlobalRace"), v("ps"), v("vc'"), v("tid"), v("es"), v("ps'")), cgEvalLW(v("lh"), v("gh"), v("es"), cgSome(cgListTy(cgValTy()), v("vs")))}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.observe"), v("es")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), Apps(kernel.Const("List.append"), cgValTy(), v("obs"), v("vs")))))
	}, []int{}),
	//  62 StepObserveRace
	mkMinor(62, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"es", cgListTy(cgExprTy())}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprListGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("es"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.observe"), v("es")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  63 StepCall
	mkMinor(63, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dsts", cgListTy(cgNatTy())}, {"funcId", cgNatTy()}, {"argEs", cgListTy(cgExprTy())}, {"argVs", cgListTy(cgValTy())}, {"fn", cgFuncTy()}, {"lh", cgHeapTy()}, {"calleeH", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"ps'", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		frame := Apps(kernel.Const("CoreGo.CallFrame.mk"), v("dsts"), v("lh"), v("ds"), v("pan")); return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprListGlobalRace"), v("ps"), v("vc'"), v("tid"), v("argEs"), v("ps'")), Apps(kernel.Const("CoreGo.FuncLookupEq"), v("p"), v("funcId"), cgSome(cgFuncTy(), v("fn"))), cgEvalLW(v("lh"), v("gh"), v("argEs"), cgSome(cgListTy(cgValTy()), v("argVs"))), Apps(kernel.Const("CoreGo.BindParamsEq"), cgNil(cgProdTy(cgNatTy(), cgValTy())), kernel.App(kernel.Const("CoreGo.Func.params"), v("fn")), v("argVs"), v("calleeH"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.call"), v("dsts"), v("funcId"), v("argEs")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.callRun"), v("dsts"), kernel.App(kernel.Const("CoreGo.Func.body"), v("fn"))),
					cgLoc(v("calleeH"), cgNil(cgDefTy()), kernel.Const("CoreGo.PanicState.none"), v("vc'"), cgCons(cgFrTy(), frame, v("fs"))),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//  64 StepCallRace
	mkMinor(64, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dsts", cgListTy(cgNatTy())}, {"funcId", cgNatTy()}, {"argEs", cgListTy(cgExprTy())}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprListGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("argEs"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.call"), v("dsts"), v("funcId"), v("argEs")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  65 StepCallRunStep
	mkMinor(65, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dsts", cgListTy(cgNatTy())}, {"b", cgStmtTy()}, {"b'", cgStmtTy()}, {"l", cgLocTy()}, {"l'", cgLocTy()}, {"g", cgGTy()}, {"g'", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{cgStep(v("p"), v("tid"), cgRunCfg(v("b"), v("l"), v("g")), cgRunCfg(v("b'"), v("l'"), v("g'")))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.callRun"), v("dsts"), v("b")), v("l"), v("g")),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.callRun"), v("dsts"), v("b'")), v("l'"), v("g'")))
	}, []int{0}),
	//  66 StepCallRunUB
	mkMinor(66, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dsts", cgListTy(cgNatTy())}, {"b", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{cgStep(v("p"), v("tid"), cgRunCfg(v("b"), v("l"), v("g")), kernel.Const("CoreGo.Config.ub"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.callRun"), v("dsts"), v("b")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{0}),
	//  67 StepCallRunReturn
	mkMinor(67, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dsts", cgListTy(cgNatTy())}, {"res", cgListTy(cgExprTy())}, {"vals", cgListTy(cgValTy())}, {"calleeH", cgHeapTy()}, {"savedLh", cgHeapTy()}, {"savedLh'", cgHeapTy()}, {"savedDs", cgListTy(cgDefTy())}, {"savedPan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"ps'", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		frame := Apps(kernel.Const("CoreGo.CallFrame.mk"), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan")); return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprListGlobalRace"), v("ps"), v("vc'"), v("tid"), v("res"), v("ps'")), cgEvalLW(v("calleeH"), v("gh"), v("res"), cgSome(cgListTy(cgValTy()), v("vals"))), Apps(kernel.Const("CoreGo.BindParamsEq"), v("savedLh"), v("dsts"), v("vals"), v("savedLh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.callRun"), v("dsts"), kernel.App(kernel.Const("CoreGo.Stmt.returnRun"), v("res"))),
					cgLoc(v("calleeH"), cgNil(cgDefTy()), kernel.Const("CoreGo.PanicState.none"), v("vc"), cgCons(cgFrTy(), frame, v("fs"))),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("savedLh'"), v("savedDs"), v("savedPan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//  68 StepCallRunReturnRace
	mkMinor(68, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dsts", cgListTy(cgNatTy())}, {"res", cgListTy(cgExprTy())}, {"calleeH", cgHeapTy()}, {"savedLh", cgHeapTy()}, {"savedDs", cgListTy(cgDefTy())}, {"savedPan", cgPanTy()}, {"vc", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		frame := Apps(kernel.Const("CoreGo.CallFrame.mk"), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan")); return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprListGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), v("vc"), v("tid"), v("res"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.callRun"), v("dsts"), kernel.App(kernel.Const("CoreGo.Stmt.returnRun"), v("res"))),
					cgLoc(v("calleeH"), cgNil(cgDefTy()), kernel.Const("CoreGo.PanicState.none"), v("vc"), cgCons(cgFrTy(), frame, v("fs"))), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  69 StepCallRunReturnVoid
	mkMinor(69, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dsts", cgListTy(cgNatTy())}, {"calleeH", cgHeapTy()}, {"savedLh", cgHeapTy()}, {"savedDs", cgListTy(cgDefTy())}, {"savedPan", cgPanTy()}, {"fs", cgListTy(cgFrTy())}, {"vc", cgVCTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		frame := Apps(kernel.Const("CoreGo.CallFrame.mk"), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan")); return []kernel.Term{}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.callRun"), v("dsts"), kernel.App(kernel.Const("CoreGo.Stmt.returnRun"), cgNil(cgExprTy()))),
					cgLoc(v("calleeH"), cgNil(cgDefTy()), kernel.Const("CoreGo.PanicState.none"), v("vc"), cgCons(cgFrTy(), frame, v("fs"))), v("g")),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("savedLh"), v("savedDs"), v("savedPan"), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  70 StepCallRunSkip
	mkMinor(70, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dsts", cgListTy(cgNatTy())}, {"calleeH", cgHeapTy()}, {"savedLh", cgHeapTy()}, {"savedDs", cgListTy(cgDefTy())}, {"savedPan", cgPanTy()}, {"fs", cgListTy(cgFrTy())}, {"vc", cgVCTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		frame := Apps(kernel.Const("CoreGo.CallFrame.mk"), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan")); return []kernel.Term{}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.callRun"), v("dsts"), kernel.Const("CoreGo.Stmt.skip")),
					cgLoc(v("calleeH"), cgNil(cgDefTy()), kernel.Const("CoreGo.PanicState.none"), v("vc"), cgCons(cgFrTy(), frame, v("fs"))), v("g")),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("savedLh"), v("savedDs"), v("savedPan"), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  71 StepCallRunSkipDefer
	mkMinor(71, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dsts", cgListTy(cgNatTy())}, {"funcId", cgNatTy()}, {"argVs", cgListTy(cgValTy())}, {"fn", cgFuncTy()}, {"rest", cgListTy(cgDefTy())}, {"calleeH", cgHeapTy()}, {"calleeH'", cgHeapTy()}, {"vc", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.FuncLookupEq"), v("p"), v("funcId"), cgSome(cgFuncTy(), v("fn"))), Apps(kernel.Const("CoreGo.BindParamsEq"), v("calleeH"), kernel.App(kernel.Const("CoreGo.Func.params"), v("fn")), v("argVs"), v("calleeH'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.callRun"), v("dsts"), kernel.Const("CoreGo.Stmt.skip")),
					cgLoc(v("calleeH"), cgCons(cgDefTy(), Apps(kernel.Const("CoreGo.DeferFrame.mk"), v("funcId"), v("argVs")), v("rest")), kernel.Const("CoreGo.PanicState.none"), v("vc"), v("fs")), v("g")),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.callRun"), v("dsts"), kernel.App(kernel.Const("CoreGo.Func.body"), v("fn"))),
					cgLoc(v("calleeH'"), v("rest"), kernel.Const("CoreGo.PanicState.none"), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  72 StepCallRunPanic
	mkMinor(72, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dsts", cgListTy(cgNatTy())}, {"ve", cgExprTy()}, {"pv", cgValTy()}, {"calleeH", cgHeapTy()}, {"savedLh", cgHeapTy()}, {"savedDs", cgListTy(cgDefTy())}, {"savedPan", cgPanTy()}, {"fs", cgListTy(cgFrTy())}, {"vc", cgVCTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		frame := Apps(kernel.Const("CoreGo.CallFrame.mk"), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan")); return []kernel.Term{}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.callRun"), v("dsts"), kernel.App(kernel.Const("CoreGo.Stmt.panicRun"), v("ve"))),
					cgLoc(v("calleeH"), cgNil(cgDefTy()), kernel.App(kernel.Const("CoreGo.PanicState.panicking"), v("pv")), v("vc"), cgCons(cgFrTy(), frame, v("fs"))), v("g")),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.panicRun"), v("ve")),
					cgLoc(v("savedLh"), v("savedDs"), kernel.App(kernel.Const("CoreGo.PanicState.panicking"), v("pv")), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  73 StepReadFieldOK
	mkMinor(73, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"dstTy", cgTyTy()}, {"base", cgExprTy()}, {"field", cgNatTy()}, {"bAddr", cgNatTy()}, {"addr", cgNatTy()}, {"val", cgValTy()}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"tm", cgNatTy()}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"psB", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.read"), v("tm")); return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")), cgEvalW(v("lh"), v("gh"), v("base"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.ptr"), v("bAddr")))), Apps(kernel.Const("CoreGo.NatAddEq"), v("bAddr"), v("field"), v("addr")), cgRaceW(v("psB"), v("vc'"), acc, kernel.Const("Bool.false")), Apps(kernel.Const("CoreGo.HeapLookupEq"), v("gh"), v("addr"), cgSome(cgValTy(), v("val"))), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("val"), v("lh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.ident"), v("dst"), v("dstTy")), Apps(kernel.Const("CoreGo.Expr.selector"), v("base"), v("field"))),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), cgCons(cgAccTy(), acc, v("psB")), v("na"), v("obs"))))
	}, []int{}),
	//  74 StepReadFieldRace
	mkMinor(74, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"dstTy", cgTyTy()}, {"base", cgExprTy()}, {"field", cgNatTy()}, {"bAddr", cgNatTy()}, {"addr", cgNatTy()}, {"tm", cgNatTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		vc := kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")); return []kernel.Term{cgEvalW(kernel.App(kernel.Const("CoreGo.LocalState.locals"), v("l")), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("base"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.ptr"), v("bAddr")))), Apps(kernel.Const("CoreGo.NatAddEq"), v("bAddr"), v("field"), v("addr")), Apps(kernel.Const("CoreGo.VCGetEq"), vc, v("tid"), v("tm")), cgRaceW(kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), vc, cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.read"), v("tm")), kernel.Const("Bool.true"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.ident"), v("dst"), v("dstTy")), Apps(kernel.Const("CoreGo.Expr.selector"), v("base"), v("field"))), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  75 StepReadFieldBaseRace
	mkMinor(75, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"dstTy", cgTyTy()}, {"base", cgExprTy()}, {"field", cgNatTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("base"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.ident"), v("dst"), v("dstTy")), Apps(kernel.Const("CoreGo.Expr.selector"), v("base"), v("field"))), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  76 StepWriteFieldOK
	mkMinor(76, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"base", cgExprTy()}, {"field", cgNatTy()}, {"rhs", cgExprTy()}, {"bAddr", cgNatTy()}, {"addr", cgNatTy()}, {"val", cgValTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"tm", cgNatTy()}, {"gh", cgHeapTy()}, {"gh'", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"psB", cgListTy(cgAccTy())}, {"psR", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.write"), v("tm")); return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("psB"), v("vc'"), v("tid"), v("rhs"), v("psR")), cgEvalW(v("lh"), v("gh"), v("base"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.ptr"), v("bAddr")))), Apps(kernel.Const("CoreGo.NatAddEq"), v("bAddr"), v("field"), v("addr")), cgRaceW(v("psR"), v("vc'"), acc, kernel.Const("Bool.false")), cgEvalW(v("lh"), v("gh"), v("rhs"), cgSome(cgValTy(), v("val"))), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("gh"), v("addr"), v("val"), v("gh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.selector"), v("base"), v("field")), v("rhs")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh'"), v("ms"), v("cs"), v("av"), cgCons(cgAccTy(), acc, v("psR")), v("na"), v("obs"))))
	}, []int{}),
	//  77 StepWriteFieldRace
	mkMinor(77, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"base", cgExprTy()}, {"field", cgNatTy()}, {"rhs", cgExprTy()}, {"bAddr", cgNatTy()}, {"addr", cgNatTy()}, {"tm", cgNatTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		vc := kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")); return []kernel.Term{cgEvalW(kernel.App(kernel.Const("CoreGo.LocalState.locals"), v("l")), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("base"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.ptr"), v("bAddr")))), Apps(kernel.Const("CoreGo.NatAddEq"), v("bAddr"), v("field"), v("addr")), Apps(kernel.Const("CoreGo.VCGetEq"), vc, v("tid"), v("tm")), cgRaceW(kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), vc, cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.write"), v("tm")), kernel.Const("Bool.true"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.selector"), v("base"), v("field")), v("rhs")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  78 StepWriteFieldBaseRace
	mkMinor(78, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"base", cgExprTy()}, {"field", cgNatTy()}, {"rhs", cgExprTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("base"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.selector"), v("base"), v("field")), v("rhs")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  79 StepWriteFieldERace
	mkMinor(79, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"base", cgExprTy()}, {"field", cgNatTy()}, {"rhs", cgExprTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("rhs"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.selector"), v("base"), v("field")), v("rhs")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  80 StepReadIndexOK
	mkMinor(80, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"dstTy", cgTyTy()}, {"base", cgExprTy()}, {"idxE", cgExprTy()}, {"bAddr", cgNatTy()}, {"bv", kernel.Const("CoreGo.BitVec")}, {"s", cgBoolTy()}, {"idx", cgNatTy()}, {"addr", cgNatTy()}, {"val", cgValTy()}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"tm", cgNatTy()}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"psB", cgListTy(cgAccTy())}, {"psI", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.read"), v("tm")); return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("psB"), v("vc'"), v("tid"), v("idxE"), v("psI")), cgEvalW(v("lh"), v("gh"), v("base"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.ptr"), v("bAddr")))), cgEvalW(v("lh"), v("gh"), v("idxE"), cgSome(cgValTy(), Apps(kernel.Const("CoreGo.Val.int"), v("bv"), v("s")))), Apps(kernel.Const("CoreGo.BVToNatEq"), v("bv"), v("idx")), Apps(kernel.Const("CoreGo.NatAddEq"), v("bAddr"), v("idx"), v("addr")), cgRaceW(v("psI"), v("vc'"), acc, kernel.Const("Bool.false")), Apps(kernel.Const("CoreGo.HeapLookupEq"), v("gh"), v("addr"), cgSome(cgValTy(), v("val"))), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("val"), v("lh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.ident"), v("dst"), v("dstTy")), Apps(kernel.Const("CoreGo.Expr.index"), v("base"), v("idxE"))),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), cgCons(cgAccTy(), acc, v("psI")), v("na"), v("obs"))))
	}, []int{}),
	//  81 StepReadIndexRace
	mkMinor(81, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"dstTy", cgTyTy()}, {"base", cgExprTy()}, {"idxE", cgExprTy()}, {"bAddr", cgNatTy()}, {"bv", kernel.Const("CoreGo.BitVec")}, {"s", cgBoolTy()}, {"idx", cgNatTy()}, {"addr", cgNatTy()}, {"tm", cgNatTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		vc := kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")); return []kernel.Term{cgEvalW(kernel.App(kernel.Const("CoreGo.LocalState.locals"), v("l")), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("base"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.ptr"), v("bAddr")))), cgEvalW(kernel.App(kernel.Const("CoreGo.LocalState.locals"), v("l")), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("idxE"), cgSome(cgValTy(), Apps(kernel.Const("CoreGo.Val.int"), v("bv"), v("s")))), Apps(kernel.Const("CoreGo.BVToNatEq"), v("bv"), v("idx")), Apps(kernel.Const("CoreGo.NatAddEq"), v("bAddr"), v("idx"), v("addr")), Apps(kernel.Const("CoreGo.VCGetEq"), vc, v("tid"), v("tm")), cgRaceW(kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), vc, cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.read"), v("tm")), kernel.Const("Bool.true"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.ident"), v("dst"), v("dstTy")), Apps(kernel.Const("CoreGo.Expr.index"), v("base"), v("idxE"))), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  82 StepReadIndexBaseRace
	mkMinor(82, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"dstTy", cgTyTy()}, {"base", cgExprTy()}, {"idxE", cgExprTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("base"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.ident"), v("dst"), v("dstTy")), Apps(kernel.Const("CoreGo.Expr.index"), v("base"), v("idxE"))), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  83 StepReadIndexIdxRace
	mkMinor(83, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"dstTy", cgTyTy()}, {"base", cgExprTy()}, {"idxE", cgExprTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("idxE"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.ident"), v("dst"), v("dstTy")), Apps(kernel.Const("CoreGo.Expr.index"), v("base"), v("idxE"))), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  84 StepWriteIndexOK
	mkMinor(84, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"base", cgExprTy()}, {"idxE", cgExprTy()}, {"rhs", cgExprTy()}, {"bAddr", cgNatTy()}, {"bv", kernel.Const("CoreGo.BitVec")}, {"s", cgBoolTy()}, {"idx", cgNatTy()}, {"addr", cgNatTy()}, {"val", cgValTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"tm", cgNatTy()}, {"gh", cgHeapTy()}, {"gh'", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"psB", cgListTy(cgAccTy())}, {"psI", cgListTy(cgAccTy())}, {"psR", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.write"), v("tm")); return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("psB"), v("vc'"), v("tid"), v("idxE"), v("psI")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("psI"), v("vc'"), v("tid"), v("rhs"), v("psR")), cgEvalW(v("lh"), v("gh"), v("base"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.ptr"), v("bAddr")))), cgEvalW(v("lh"), v("gh"), v("idxE"), cgSome(cgValTy(), Apps(kernel.Const("CoreGo.Val.int"), v("bv"), v("s")))), Apps(kernel.Const("CoreGo.BVToNatEq"), v("bv"), v("idx")), Apps(kernel.Const("CoreGo.NatAddEq"), v("bAddr"), v("idx"), v("addr")), cgRaceW(v("psR"), v("vc'"), acc, kernel.Const("Bool.false")), cgEvalW(v("lh"), v("gh"), v("rhs"), cgSome(cgValTy(), v("val"))), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("gh"), v("addr"), v("val"), v("gh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.index"), v("base"), v("idxE")), v("rhs")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh'"), v("ms"), v("cs"), v("av"), cgCons(cgAccTy(), acc, v("psR")), v("na"), v("obs"))))
	}, []int{}),
	//  85 StepWriteIndexRace
	mkMinor(85, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"base", cgExprTy()}, {"idxE", cgExprTy()}, {"rhs", cgExprTy()}, {"bAddr", cgNatTy()}, {"bv", kernel.Const("CoreGo.BitVec")}, {"s", cgBoolTy()}, {"idx", cgNatTy()}, {"addr", cgNatTy()}, {"tm", cgNatTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		vc := kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")); return []kernel.Term{cgEvalW(kernel.App(kernel.Const("CoreGo.LocalState.locals"), v("l")), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("base"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.ptr"), v("bAddr")))), cgEvalW(kernel.App(kernel.Const("CoreGo.LocalState.locals"), v("l")), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("idxE"), cgSome(cgValTy(), Apps(kernel.Const("CoreGo.Val.int"), v("bv"), v("s")))), Apps(kernel.Const("CoreGo.BVToNatEq"), v("bv"), v("idx")), Apps(kernel.Const("CoreGo.NatAddEq"), v("bAddr"), v("idx"), v("addr")), Apps(kernel.Const("CoreGo.VCGetEq"), vc, v("tid"), v("tm")), cgRaceW(kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), vc, cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.write"), v("tm")), kernel.Const("Bool.true"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.index"), v("base"), v("idxE")), v("rhs")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  86 StepWriteIndexBaseRace
	mkMinor(86, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"base", cgExprTy()}, {"idxE", cgExprTy()}, {"rhs", cgExprTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("base"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.index"), v("base"), v("idxE")), v("rhs")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  87 StepWriteIndexIdxRace
	mkMinor(87, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"base", cgExprTy()}, {"idxE", cgExprTy()}, {"rhs", cgExprTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("idxE"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.index"), v("base"), v("idxE")), v("rhs")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  88 StepWriteIndexERace
	mkMinor(88, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"base", cgExprTy()}, {"idxE", cgExprTy()}, {"rhs", cgExprTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("rhs"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.index"), v("base"), v("idxE")), v("rhs")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	//  89 StepSeqBranch
	mkMinor(89, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"lbl", cgNatTy()}, {"s2", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.seq"), kernel.App(kernel.Const("CoreGo.Stmt.branch"), v("lbl")), v("s2")), v("l"), v("g")),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.branch"), v("lbl")), v("l"), v("g")))
	}, []int{}),
	//  90 StepForRunStep
	mkMinor(90, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"c", cgOptTy(cgExprTy())}, {"b", cgStmtTy()}, {"cur", cgStmtTy()}, {"cur'", cgStmtTy()}, {"l", cgLocTy()}, {"l'", cgLocTy()}, {"g", cgGTy()}, {"g'", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.CanSeqLeftEq"), v("cur"), kernel.Const("Bool.true")), cgStep(v("p"), v("tid"), cgRunCfg(v("cur"), v("l"), v("g")), cgRunCfg(v("cur'"), v("l'"), v("g'")))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.forRun"), v("c"), v("b"), v("cur")), v("l"), v("g")),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.forRun"), v("c"), v("b"), v("cur'")), v("l'"), v("g'")))
	}, []int{1}),
	//  91 StepForRunUB
	mkMinor(91, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"c", cgOptTy(cgExprTy())}, {"b", cgStmtTy()}, {"cur", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{cgStep(v("p"), v("tid"), cgRunCfg(v("cur"), v("l"), v("g")), kernel.Const("CoreGo.Config.ub"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.forRun"), v("c"), v("b"), v("cur")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{0}),
	//  92 StepForRunSkip
	mkMinor(92, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"c", cgOptTy(cgExprTy())}, {"b", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.forRun"), v("c"), v("b"), kernel.Const("CoreGo.Stmt.skip")), v("l"), v("g")),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.for"), v("c"), v("b")), v("l"), v("g")))
	}, []int{}),
	//  93 StepForRunBreak
	mkMinor(93, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"c", cgOptTy(cgExprTy())}, {"b", cgStmtTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.forRun"), v("c"), v("b"), kernel.App(kernel.Const("CoreGo.Stmt.branch"), kernel.Const("Nat.zero"))), v("l"), v("g")),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"), v("l"), v("g")))
	}, []int{}),
	//  94 StepForRunReturn
	mkMinor(94, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"c", cgOptTy(cgExprTy())}, {"b", cgStmtTy()}, {"res", cgListTy(cgExprTy())}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.forRun"), v("c"), v("b"), kernel.App(kernel.Const("CoreGo.Stmt.returnRun"), v("res"))), v("l"), v("g")),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.returnRun"), v("res")), v("l"), v("g")))
	}, []int{}),
	//  95 StepForRunPanic
	mkMinor(95, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"c", cgOptTy(cgExprTy())}, {"b", cgStmtTy()}, {"ve", cgExprTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.forRun"), v("c"), v("b"), kernel.App(kernel.Const("CoreGo.Stmt.panicRun"), v("ve"))), v("l"), v("g")),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.panicRun"), v("ve")), v("l"), v("g")))
	}, []int{}),
	//  96 StepMakeChan
	mkMinor(96, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"dstTy", cgTyTy()}, {"elemTy", cgTyTy()}, {"cap", cgNatTy()}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"cs'", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		emptyVC := cgNil(cgProdTy(cgNatTy(), cgNatTy())); newCh := Apps(kernel.Const("CoreGo.ChanState.mk"), v("cap"), kernel.Const("Bool.false"), cgNil(cgChEntryTy()), emptyVC); return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.ChanWriteEq"), v("cs"), v("na"), newCh, v("cs'")), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("dst"), kernel.App(kernel.Const("CoreGo.Val.chan"), v("na")), v("lh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.assign"), Apps(kernel.Const("CoreGo.Expr.ident"), v("dst"), v("dstTy")), Apps(kernel.Const("CoreGo.Expr.makeChan"), v("elemTy"), v("cap"))),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs'"), v("av"), v("ps"), kernel.App(kernel.Const("Nat.succ"), v("na")), v("obs"))))
	}, []int{}),
	//  97 StepChanRecvOk
	mkMinor(97, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"valDst", cgNatTy()}, {"okDst", cgNatTy()}, {"chE", cgExprTy()}, {"addr", cgNatTy()}, {"cap", cgNatTy()}, {"closed", cgBoolTy()}, {"val", cgValTy()}, {"msgVC", cgVCTy()}, {"rest", cgListTy(cgChEntryTy())}, {"closeVC", cgVCTy()}, {"lh", cgHeapTy()}, {"lh1", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vcJ", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"cs'", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{cgEvalW(v("lh"), v("gh"), v("chE"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.chan"), v("addr")))), Apps(kernel.Const("CoreGo.ChanLookupEq"), v("cs"), v("addr"), cgSome(cgChTy(), Apps(kernel.Const("CoreGo.ChanState.mk"), v("cap"), v("closed"), cgCons(cgChEntryTy(), cgPair(cgValTy(), cgVCTy(), v("val"), v("msgVC")), v("rest")), v("closeVC")))), Apps(kernel.Const("CoreGo.VCJoinEq"), v("vc"), v("msgVC"), v("vcJ")), Apps(kernel.Const("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("valDst"), v("val"), v("lh1")), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh1"), v("okDst"), kernel.App(kernel.Const("CoreGo.Val.bool"), kernel.Const("Bool.true")), v("lh'")), Apps(kernel.Const("CoreGo.ChanWriteEq"), v("cs"), v("addr"), Apps(kernel.Const("CoreGo.ChanState.mk"), v("cap"), v("closed"), v("rest"), v("closeVC")), v("cs'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.recvOk"), v("valDst"), v("okDst"), v("chE")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs'"), v("av"), v("ps"), v("na"), v("obs"))))
	}, []int{}),
	//  98 StepChanRecvOkClosed
	mkMinor(98, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"valDst", cgNatTy()}, {"okDst", cgNatTy()}, {"chE", cgExprTy()}, {"addr", cgNatTy()}, {"cap", cgNatTy()}, {"closeVC", cgVCTy()}, {"lh", cgHeapTy()}, {"lh1", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vcJ", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{cgEvalW(v("lh"), v("gh"), v("chE"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.chan"), v("addr")))), Apps(kernel.Const("CoreGo.ChanLookupEq"), v("cs"), v("addr"), cgSome(cgChTy(), Apps(kernel.Const("CoreGo.ChanState.mk"), v("cap"), kernel.Const("Bool.true"), cgNil(cgChEntryTy()), v("closeVC")))), Apps(kernel.Const("CoreGo.VCJoinEq"), v("vc"), v("closeVC"), v("vcJ")), Apps(kernel.Const("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("valDst"), kernel.Const("CoreGo.Val.nil"), v("lh1")), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh1"), v("okDst"), kernel.App(kernel.Const("CoreGo.Val.bool"), kernel.Const("Bool.false")), v("lh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.recvOk"), v("valDst"), v("okDst"), v("chE")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))))
	}, []int{}),
	//  99 StepAllocStruct
	mkMinor(99, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"stride", cgNatTy()}, {"na'", cgNatTy()}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NatAddEq"), v("na"), v("stride"), v("na'")), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("dst"), kernel.App(kernel.Const("CoreGo.Val.ptr"), v("na")), v("lh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.allocStruct"), v("dst"), v("stride")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na'"), v("obs"))))
	}, []int{}),
	// 100 StepInitMutex
	mkMinor(100, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"base", cgExprTy()}, {"field", cgNatTy()}, {"bAddr", cgNatTy()}, {"addr", cgNatTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"gh'", cgHeapTy()}, {"ms", cgMuMapTy()}, {"ms'", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"psB", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		emptyVC := cgNil(cgProdTy(cgNatTy(), cgNatTy())); return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")), cgEvalW(v("lh"), v("gh"), v("base"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.ptr"), v("bAddr")))), Apps(kernel.Const("CoreGo.NatAddEq"), v("bAddr"), v("field"), v("addr")), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("gh"), v("addr"), kernel.App(kernel.Const("CoreGo.Val.mutex"), v("addr")), v("gh'")), Apps(kernel.Const("CoreGo.MutexWriteEq"), v("ms"), v("addr"), kernel.App(kernel.Const("CoreGo.MutexState.unlocked"), emptyVC), v("ms'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.initMutex"), v("base"), v("field")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh'"), v("ms'"), v("cs"), v("av"), v("psB"), v("na"), v("obs"))))
	}, []int{}),
	// 101 StepMakeSlice
	mkMinor(101, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"lenE", cgExprTy()}, {"elemTy", cgTyTy()}, {"bv", kernel.Const("CoreGo.BitVec")}, {"s", cgBoolTy()}, {"len", cgNatTy()}, {"lenBV", kernel.Const("CoreGo.BitVec")}, {"zv", cgValTy()}, {"na'", cgNatTy()}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"gh1", cgHeapTy()}, {"gh'", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"psL", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		base := kernel.App(kernel.Const("Nat.succ"), v("na")); nonNeg := Apps(kernel.Const("Bool.or"), kernel.App(kernel.Const("Bool.not"), v("s")), kernel.App(kernel.Const("Bool.not"), kernel.App(kernel.Const("CoreGo.bitsSign"), kernel.App(kernel.Const("CoreGo.BitVec.bits"), v("bv"))))); return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("lenE"), v("psL")), cgEvalW(v("lh"), v("gh"), v("lenE"), cgSome(cgValTy(), Apps(kernel.Const("CoreGo.Val.int"), v("bv"), v("s")))), MkEq(LevelOne, cgBoolTy(), nonNeg, kernel.Const("Bool.true")), Apps(kernel.Const("CoreGo.BVToNatEq"), v("bv"), v("len")), Apps(kernel.Const("CoreGo.NatToBVEq"), kernel.Const("CoreGo.BitWidth.w64"), v("len"), v("lenBV")), Apps(kernel.Const("CoreGo.ZeroValEq"), v("elemTy"), v("zv")), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("gh"), v("na"), Apps(kernel.Const("CoreGo.Val.int"), v("lenBV"), kernel.Const("Bool.true")), v("gh1")), Apps(kernel.Const("CoreGo.InitSliceHeapEq"), v("gh1"), base, v("len"), v("zv"), v("gh'")), Apps(kernel.Const("CoreGo.NatAddEq"), base, v("len"), v("na'")), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("dst"), kernel.App(kernel.Const("CoreGo.Val.ptr"), base), v("lh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.makeSlice"), v("dst"), v("lenE"), v("elemTy")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh'"), v("ms"), v("cs"), v("av"), v("psL"), v("na'"), v("obs"))))
	}, []int{}),
	// 102 StepLen
	mkMinor(102, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"sliceE", cgExprTy()}, {"basePrev", cgNatTy()}, {"val", cgValTy()}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"psS", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("sliceE"), v("psS")), cgEvalW(v("lh"), v("gh"), v("sliceE"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.ptr"), kernel.App(kernel.Const("Nat.succ"), v("basePrev"))))), Apps(kernel.Const("CoreGo.HeapLookupEq"), v("gh"), v("basePrev"), cgSome(cgValTy(), v("val"))), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("val"), v("lh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.len"), v("dst"), v("sliceE")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("psS"), v("na"), v("obs"))))
	}, []int{}),
	// 103 StepLenNil
	mkMinor(103, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"sliceE", cgExprTy()}, {"zeroBV", kernel.Const("CoreGo.BitVec")}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"psS", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("sliceE"), v("psS")), cgEvalW(v("lh"), v("gh"), v("sliceE"), cgSome(cgValTy(), kernel.Const("CoreGo.Val.nil"))), Apps(kernel.Const("CoreGo.NatToBVEq"), kernel.Const("CoreGo.BitWidth.w64"), kernel.Const("Nat.zero"), v("zeroBV")), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("dst"), Apps(kernel.Const("CoreGo.Val.int"), v("zeroBV"), kernel.Const("Bool.true")), v("lh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.len"), v("dst"), v("sliceE")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("psS"), v("na"), v("obs"))))
	}, []int{}),
	// 104 StepCopy
	mkMinor(104, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dstE", cgExprTy()}, {"srcE", cgExprTy()}, {"dstPrev", cgNatTy()}, {"srcPrev", cgNatTy()}, {"dbv", kernel.Const("CoreGo.BitVec")}, {"dsgn", cgBoolTy()}, {"sbv", kernel.Const("CoreGo.BitVec")}, {"ssgn", cgBoolTy()}, {"dlen", cgNatTy()}, {"slen", cgNatTy()}, {"n", cgNatTy()}, {"tm", cgNatTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"gh'", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"psD", cgListTy(cgAccTy())}, {"psS", cgListTy(cgAccTy())}, {"ps'", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		dstBase := kernel.App(kernel.Const("Nat.succ"), v("dstPrev")); srcBase := kernel.App(kernel.Const("Nat.succ"), v("srcPrev")); return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("dstE"), v("psD")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("psD"), v("vc'"), v("tid"), v("srcE"), v("psS")), cgEvalW(v("lh"), v("gh"), v("dstE"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.ptr"), dstBase))), cgEvalW(v("lh"), v("gh"), v("srcE"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.ptr"), srcBase))), Apps(kernel.Const("CoreGo.HeapLookupEq"), v("gh"), v("dstPrev"), cgSome(cgValTy(), Apps(kernel.Const("CoreGo.Val.int"), v("dbv"), v("dsgn")))), Apps(kernel.Const("CoreGo.HeapLookupEq"), v("gh"), v("srcPrev"), cgSome(cgValTy(), Apps(kernel.Const("CoreGo.Val.int"), v("sbv"), v("ssgn")))), Apps(kernel.Const("CoreGo.BVToNatEq"), v("dbv"), v("dlen")), Apps(kernel.Const("CoreGo.BVToNatEq"), v("sbv"), v("slen")), Apps(kernel.Const("CoreGo.NatMinEq"), v("dlen"), v("slen"), v("n")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), Apps(kernel.Const("CoreGo.NoCopySliceRace"), v("psS"), v("vc'"), v("tid"), v("tm"), dstBase, srcBase, kernel.Const("Nat.zero"), v("n"), v("ps'")), Apps(kernel.Const("CoreGo.CopySliceHeapEq"), v("gh"), dstBase, srcBase, v("n"), v("gh'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.copy"), v("dstE"), v("srcE")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh'"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	// 105 StepAtomicLoadPtr
	mkMinor(105, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"base", cgExprTy()}, {"field", cgNatTy()}, {"bAddr", cgNatTy()}, {"addr", cgNatTy()}, {"val", cgValTy()}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"avc", cgVCTy()}, {"vcJ", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"tm", cgNatTy()}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"psB", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.atomicRead"), v("tm")); return []kernel.Term{Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc"), v("tid"), v("base"), v("psB")), cgEvalW(v("lh"), v("gh"), v("base"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.ptr"), v("bAddr")))), Apps(kernel.Const("CoreGo.NatAddEq"), v("bAddr"), v("field"), v("addr")), Apps(kernel.Const("CoreGo.HeapLookupEq"), v("gh"), v("addr"), cgSome(cgValTy(), v("val"))), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("val"), v("lh'")), Apps(kernel.Const("CoreGo.VCMapGetEq"), v("av"), v("addr"), v("avc")), Apps(kernel.Const("CoreGo.VCJoinEq"), v("vc"), v("avc"), v("vcJ")), Apps(kernel.Const("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), cgRaceW(v("psB"), v("vc'"), acc, kernel.Const("Bool.false"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.atomicLoadPtr"), v("dst"), v("base"), v("field")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), cgCons(cgAccTy(), acc, v("psB")), v("na"), v("obs"))))
	}, []int{}),
	// 106 StepAtomicLoadPtrRace
	mkMinor(106, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"base", cgExprTy()}, {"field", cgNatTy()}, {"bAddr", cgNatTy()}, {"addr", cgNatTy()}, {"avc", cgVCTy()}, {"vcJ", cgVCTy()}, {"vc'", cgVCTy()}, {"tm", cgNatTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.atomicRead"), v("tm")); return []kernel.Term{cgEvalW(kernel.App(kernel.Const("CoreGo.LocalState.locals"), v("l")), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("base"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.ptr"), v("bAddr")))), Apps(kernel.Const("CoreGo.NatAddEq"), v("bAddr"), v("field"), v("addr")), Apps(kernel.Const("CoreGo.VCMapGetEq"), kernel.App(kernel.Const("CoreGo.GlobalState.atomicVC"), v("g")), v("addr"), v("avc")), Apps(kernel.Const("CoreGo.VCJoinEq"), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("avc"), v("vcJ")), Apps(kernel.Const("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), cgRaceW(kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), v("vc'"), acc, kernel.Const("Bool.true"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.atomicLoadPtr"), v("dst"), v("base"), v("field")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	// 107 StepAtomicLoadPtrBRace
	mkMinor(107, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"base", cgExprTy()}, {"field", cgNatTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("base"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.atomicLoadPtr"), v("dst"), v("base"), v("field")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	// 108 StepAtomicAddPtr
	mkMinor(108, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"base", cgExprTy()}, {"field", cgNatTy()}, {"de", cgExprTy()}, {"bAddr", cgNatTy()}, {"addr", cgNatTy()}, {"oldV", cgValTy()}, {"dV", cgValTy()}, {"newV", cgValTy()}, {"lh", cgHeapTy()}, {"lh'", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"oldAvc", cgVCTy()}, {"vcJ", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"tm", cgNatTy()}, {"gh", cgHeapTy()}, {"gh'", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"av'", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"psB", cgListTy(cgAccTy())}, {"psD", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.atomicWrite"), v("tm")); return []kernel.Term{Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc"), v("tid"), v("base"), v("psB")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("psB"), v("vc"), v("tid"), v("de"), v("psD")), cgEvalW(v("lh"), v("gh"), v("base"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.ptr"), v("bAddr")))), Apps(kernel.Const("CoreGo.NatAddEq"), v("bAddr"), v("field"), v("addr")), Apps(kernel.Const("CoreGo.HeapLookupEq"), v("gh"), v("addr"), cgSome(cgValTy(), v("oldV"))), cgEvalW(v("lh"), v("gh"), v("de"), cgSome(cgValTy(), v("dV"))), Apps(kernel.Const("CoreGo.EvalBinOpEq"), kernel.Const("CoreGo.BinOp.add"), v("oldV"), v("dV"), cgSome(cgValTy(), v("newV"))), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("newV"), v("lh'")), Apps(kernel.Const("CoreGo.HeapWriteEq"), v("gh"), v("addr"), v("newV"), v("gh'")), Apps(kernel.Const("CoreGo.VCMapGetEq"), v("av"), v("addr"), v("oldAvc")), Apps(kernel.Const("CoreGo.VCJoinEq"), v("vc"), v("oldAvc"), v("vcJ")), Apps(kernel.Const("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), cgRaceW(v("psD"), v("vc'"), acc, kernel.Const("Bool.false")), Apps(kernel.Const("CoreGo.VCMapSetEq"), v("av"), v("addr"), v("vc'"), v("av'"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.atomicAddPtr"), v("dst"), v("base"), v("field"), v("de")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh'"), v("ms"), v("cs"), v("av'"), cgCons(cgAccTy(), acc, v("psD")), v("na"), v("obs"))))
	}, []int{}),
	// 109 StepAtomicAddPtrRace
	mkMinor(109, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"base", cgExprTy()}, {"field", cgNatTy()}, {"de", cgExprTy()}, {"bAddr", cgNatTy()}, {"addr", cgNatTy()}, {"oldAvc", cgVCTy()}, {"vcJ", cgVCTy()}, {"vc'", cgVCTy()}, {"tm", cgNatTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		acc := cgAcc(v("tid"), v("addr"), kernel.Const("CoreGo.AccessKind.atomicWrite"), v("tm")); return []kernel.Term{cgEvalW(kernel.App(kernel.Const("CoreGo.LocalState.locals"), v("l")), kernel.App(kernel.Const("CoreGo.GlobalState.heap"), v("g")), v("base"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.ptr"), v("bAddr")))), Apps(kernel.Const("CoreGo.NatAddEq"), v("bAddr"), v("field"), v("addr")), Apps(kernel.Const("CoreGo.VCMapGetEq"), kernel.App(kernel.Const("CoreGo.GlobalState.atomicVC"), v("g")), v("addr"), v("oldAvc")), Apps(kernel.Const("CoreGo.VCJoinEq"), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("oldAvc"), v("vcJ")), Apps(kernel.Const("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), cgRaceW(kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), v("vc'"), acc, kernel.Const("Bool.true"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.atomicAddPtr"), v("dst"), v("base"), v("field"), v("de")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	// 110 StepAtomicAddPtrBRace
	mkMinor(110, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"base", cgExprTy()}, {"field", cgNatTy()}, {"de", cgExprTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("base"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.atomicAddPtr"), v("dst"), v("base"), v("field"), v("de")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	// 111 StepAtomicAddPtrDRace
	mkMinor(111, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"base", cgExprTy()}, {"field", cgNatTy()}, {"de", cgExprTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("de"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.atomicAddPtr"), v("dst"), v("base"), v("field"), v("de")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	// 112 StepInitMutexBRace
	mkMinor(112, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"base", cgExprTy()}, {"field", cgNatTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("base"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.initMutex"), v("base"), v("field")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	// 113 StepMakeSliceNegPanic
	mkMinor(113, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"lenE", cgExprTy()}, {"elemTy", cgTyTy()}, {"bv", kernel.Const("CoreGo.BitVec")}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"psL", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("lenE"), v("psL")), cgEvalW(v("lh"), v("gh"), v("lenE"), cgSome(cgValTy(), Apps(kernel.Const("CoreGo.Val.int"), v("bv"), kernel.Const("Bool.true")))), MkEq(LevelOne, cgBoolTy(), kernel.App(kernel.Const("CoreGo.bitsSign"), kernel.App(kernel.Const("CoreGo.BitVec.bits"), v("bv"))), kernel.Const("Bool.true"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.makeSlice"), v("dst"), v("lenE"), v("elemTy")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.App(kernel.Const("CoreGo.Stmt.panic"), kernel.App(kernel.Const("CoreGo.Expr.lit"), kernel.App(kernel.Const("CoreGo.Lit.string"), kernel.Const("Nat.zero")))),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("psL"), v("na"), v("obs"))))
	}, []int{}),
	// 114 StepMakeSliceLRace
	mkMinor(114, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"lenE", cgExprTy()}, {"elemTy", cgTyTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("lenE"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.makeSlice"), v("dst"), v("lenE"), v("elemTy")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	// 115 StepLenRace
	mkMinor(115, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dst", cgNatTy()}, {"sliceE", cgExprTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("sliceE"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.len"), v("dst"), v("sliceE")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	// 116 StepCopyNilDst
	mkMinor(116, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dstE", cgExprTy()}, {"srcE", cgExprTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"psD", cgListTy(cgAccTy())}, {"psS", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("dstE"), v("psD")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("psD"), v("vc'"), v("tid"), v("srcE"), v("psS")), cgEvalW(v("lh"), v("gh"), v("dstE"), cgSome(cgValTy(), kernel.Const("CoreGo.Val.nil")))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.copy"), v("dstE"), v("srcE")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("psS"), v("na"), v("obs"))))
	}, []int{}),
	// 117 StepCopyNilSrc
	mkMinor(117, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dstE", cgExprTy()}, {"srcE", cgExprTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"psD", cgListTy(cgAccTy())}, {"psS", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("dstE"), v("psD")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("psD"), v("vc'"), v("tid"), v("srcE"), v("psS")), cgEvalW(v("lh"), v("gh"), v("srcE"), cgSome(cgValTy(), kernel.Const("CoreGo.Val.nil")))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.copy"), v("dstE"), v("srcE")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				cgRunCfg(kernel.Const("CoreGo.Stmt.skip"),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("psS"), v("na"), v("obs"))))
	}, []int{}),
	// 118 StepCopyDRace
	mkMinor(118, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dstE", cgExprTy()}, {"srcE", cgExprTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("dstE"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.copy"), v("dstE"), v("srcE")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	// 119 StepCopySRace
	mkMinor(119, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dstE", cgExprTy()}, {"srcE", cgExprTy()}, {"l", cgLocTy()}, {"g", cgGTy()}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		return []kernel.Term{Apps(kernel.Const("CoreGo.HasExprGlobalRace"), kernel.App(kernel.Const("CoreGo.GlobalState.pending"), v("g")), kernel.App(kernel.Const("CoreGo.LocalState.vc"), v("l")), v("tid"), v("srcE"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.copy"), v("dstE"), v("srcE")), v("l"), v("g")),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	// 120 StepCopyElemRace
	mkMinor(120, []hBnd{{"p", cgProgTy()}, {"tid", cgNatTy()}, {"dstE", cgExprTy()}, {"srcE", cgExprTy()}, {"dstPrev", cgNatTy()}, {"srcPrev", cgNatTy()}, {"dbv", kernel.Const("CoreGo.BitVec")}, {"dsgn", cgBoolTy()}, {"sbv", kernel.Const("CoreGo.BitVec")}, {"ssgn", cgBoolTy()}, {"dlen", cgNatTy()}, {"slen", cgNatTy()}, {"n", cgNatTy()}, {"tm", cgNatTy()}, {"lh", cgHeapTy()}, {"ds", cgListTy(cgDefTy())}, {"pan", cgPanTy()}, {"vc", cgVCTy()}, {"vc'", cgVCTy()}, {"fs", cgListTy(cgFrTy())}, {"gh", cgHeapTy()}, {"ms", cgMuMapTy()}, {"cs", cgChMapTy()}, {"av", cgVCMapTy()}, {"ps", cgListTy(cgAccTy())}, {"psD", cgListTy(cgAccTy())}, {"psS", cgListTy(cgAccTy())}, {"na", cgNatTy()}, {"obs", cgListTy(cgValTy())}}, func(v func(string) kernel.Term) ([]kernel.Term, kernel.Term) {
		dstBase := kernel.App(kernel.Const("Nat.succ"), v("dstPrev")); srcBase := kernel.App(kernel.Const("Nat.succ"), v("srcPrev")); return []kernel.Term{Apps(kernel.Const("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("dstE"), v("psD")), Apps(kernel.Const("CoreGo.NoExprGlobalRace"), v("psD"), v("vc'"), v("tid"), v("srcE"), v("psS")), cgEvalW(v("lh"), v("gh"), v("dstE"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.ptr"), dstBase))), cgEvalW(v("lh"), v("gh"), v("srcE"), cgSome(cgValTy(), kernel.App(kernel.Const("CoreGo.Val.ptr"), srcBase))), Apps(kernel.Const("CoreGo.HeapLookupEq"), v("gh"), v("dstPrev"), cgSome(cgValTy(), Apps(kernel.Const("CoreGo.Val.int"), v("dbv"), v("dsgn")))), Apps(kernel.Const("CoreGo.HeapLookupEq"), v("gh"), v("srcPrev"), cgSome(cgValTy(), Apps(kernel.Const("CoreGo.Val.int"), v("sbv"), v("ssgn")))), Apps(kernel.Const("CoreGo.BVToNatEq"), v("dbv"), v("dlen")), Apps(kernel.Const("CoreGo.BVToNatEq"), v("sbv"), v("slen")), Apps(kernel.Const("CoreGo.NatMinEq"), v("dlen"), v("slen"), v("n")), Apps(kernel.Const("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), Apps(kernel.Const("CoreGo.HasCopySliceRace"), v("psS"), v("vc'"), v("tid"), v("tm"), dstBase, srcBase, kernel.Const("Nat.zero"), v("n"))}, cgStep(v("p"), v("tid"),
				cgRunCfg(Apps(kernel.Const("CoreGo.Stmt.copy"), v("dstE"), v("srcE")),
					cgLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					cgGlob(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				kernel.Const("CoreGo.Config.ub"))
	}, []int{}),
	}
}
