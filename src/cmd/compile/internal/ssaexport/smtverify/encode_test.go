// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package smtverify

import (
	"fmt"
	"strings"
	"testing"

	"cmd/compile/internal/ssaexport"
)

func TestRunZ3Basic(t *testing.T) {
	if !HasZ3() {
		t.Skip("z3 not installed")
	}

	// Valid tautology: negation is unsat -> Proved.
	res, err := RunZ3("(set-logic QF_BV)\n(declare-const x (_ BitVec 32))\n(assert (not (= (bvadd x #x00000000) x)))\n(check-sat)\n")
	if err != nil {
		t.Fatalf("RunZ3 unsat error: %v", err)
	}
	if res.Status != Proved {
		t.Fatalf("status = %v, want Proved", res.Status)
	}

	// Falsifiable claim: negation is sat -> Counterexample with non-empty Model.
	res, err = RunZ3("(set-logic QF_BV)\n(declare-const x (_ BitVec 32))\n(assert (not (= (bvadd x #x00000001) x)))\n(check-sat)\n(get-model)\n")
	if err != nil {
		t.Fatalf("RunZ3 sat error: %v", err)
	}
	if res.Status != Counterexample {
		t.Fatalf("status = %v, want Counterexample", res.Status)
	}
	if strings.TrimSpace(res.Model) == "" {
		t.Fatalf("expected non-empty counterexample model")
	}
}

func TestLittleEndianLoadStore(t *testing.T) {
	if !HasZ3() {
		t.Skip("z3 not installed")
	}

	var sb strings.Builder
	sb.WriteString(smtPrelude())
	sb.WriteString("(declare-const m0 Mem)\n")
	sb.WriteString("(declare-const a (_ BitVec 64))\n")
	sb.WriteString("(declare-const v (_ BitVec 64))\n")
	sb.WriteString("(define-fun m1 () Mem (store64 m0 a v))\n")
	// Assert low 32 bits are at a and high 32 bits are at a+4.
	sb.WriteString("(assert (not (and (= (load32 m1 a) ((_ extract 31 0) v)) (= (load32 m1 (bvadd a #x0000000000000004)) ((_ extract 63 32) v)))))\n")
	sb.WriteString("(check-sat)\n")

	res, err := RunZ3(sb.String())
	if err != nil {
		t.Fatalf("RunZ3 error: %v", err)
	}
	if res.Status != Proved {
		t.Fatalf("status = %v, want Proved\n%s", res.Status, res.RawOutput)
	}
}

func TestOverWidthArithmeticRightShift(t *testing.T) {
	if !HasZ3() {
		t.Skip("z3 not installed")
	}

	// Construct a minimal PackageExport with Rsh32x64(-1, 64) and prove it equals -1
	// (Go's sign-fill rule, NOT raw SMT-LIB bvashr which returns 0).
	pkg := &ssaexport.PackageExport{
		SchemaVersion: ssaexport.SchemaVersion,
		PkgPath:       "test/shift",
		Phase:         ssaexport.DefaultPhase,
		Types: []ssaexport.TypeDesc{
			{ID: 1, Kind: "int32", Name: "int32", Size: 4, Align: 4},
			{ID: 2, Kind: "uint64", Name: "uint64", Size: 8, Align: 8},
			{ID: 3, Kind: "mem", Name: "mem"},
		},
		Funcs: []ssaexport.FuncExport{
			{
				Name:       "test/shift.RshNeg",
				GoName:     "RshNeg",
				Params:     []ssaexport.ABIParamDesc{{Name: "x", TypeID: 1}, {Name: "n", TypeID: 2}},
				Results:    []ssaexport.ABIParamDesc{{Name: "~r0", TypeID: 1}},
				EntryBlock: 1,
				Blocks: []ssaexport.BlockDesc{
					{
						ID:       1,
						Kind:     "Ret",
						Controls: []int{5},
						Values: []ssaexport.ValueDesc{
							{ID: 1, Op: "InitMem", TypeID: 3},
							{ID: 2, Op: "ArgIntReg", TypeID: 1, Aux: &ssaexport.AuxDesc{Kind: "name_offset", Name: "x", Offset: 0}},
							{ID: 3, Op: "ArgIntReg", TypeID: 2, Aux: &ssaexport.AuxDesc{Kind: "name_offset", Name: "n", Offset: 0}},
							{ID: 4, Op: "Rsh32x64", TypeID: 1, Args: []int{2, 3}},
							{ID: 5, Op: "MakeResult", TypeID: 3, Args: []int{4, 1}},
						},
					},
				},
			},
		},
	}

	res, err := VerifyContract(pkg, "test/shift.RshNeg", Contract{
		Pre: func(fb *FuncBinding) string {
			return fmt.Sprintf("(and (= %s #xffffffff) (= %s #x0000000000000040))", fb.Param("x"), fb.Param("n"))
		},
		Post: func(fb *FuncBinding) string {
			return fmt.Sprintf("(= %s #xffffffff)", fb.Result(0))
		},
		CheckPanicFree: true,
	})
	if err != nil {
		t.Fatalf("VerifyContract error: %v", err)
	}
	if res.Status != Proved {
		t.Fatalf("status = %v, want Proved\nmodel:\n%s\nsmt:\n%s", res.Status, res.Model, res.SMT)
	}
}

func TestLargeSliceCapSatisfiable(t *testing.T) {
	if !HasZ3() {
		t.Skip("z3 not installed")
	}
	// Verify that cap > 2^32 (e.g. 0x200000000) is satisfiable under type axioms,
	// not spuriously ruled out as unsat.
	pkg := &ssaexport.PackageExport{
		SchemaVersion: ssaexport.SchemaVersion,
		PkgPath:       "test/cap",
		Phase:         ssaexport.DefaultPhase,
		Types: []ssaexport.TypeDesc{
			{ID: 1, Kind: "int64", Name: "int64", Size: 8, Align: 8},
			{ID: 2, Kind: "slice", Name: "[]int64", Size: 24, Align: 8, Elem: 1},
			{ID: 3, Kind: "mem", Name: "mem"},
		},
		Funcs: []ssaexport.FuncExport{
			{
				Name:       "test/cap.CapOf",
				GoName:     "CapOf",
				Params:     []ssaexport.ABIParamDesc{{Name: "xs", TypeID: 2}},
				Results:    []ssaexport.ABIParamDesc{{Name: "~r0", TypeID: 1}},
				EntryBlock: 1,
				Blocks: []ssaexport.BlockDesc{
					{
						ID:       1,
						Kind:     "Ret",
						Controls: []int{3},
						Values: []ssaexport.ValueDesc{
							{ID: 1, Op: "InitMem", TypeID: 3},
							{ID: 2, Op: "ArgIntReg", TypeID: 1, Aux: &ssaexport.AuxDesc{Kind: "name_offset", Name: "xs", Offset: 16}},
							{ID: 3, Op: "MakeResult", TypeID: 3, Args: []int{2, 1}},
						},
					},
				},
			},
		},
	}

	// Claiming cap == 0x200000000 implies ret == 0 must be falsified (Counterexample),
	// proving the precondition cap == 0x200000000 is satisfiable.
	res, err := VerifyContract(pkg, "test/cap.CapOf", Contract{
		Pre: func(fb *FuncBinding) string {
			return fmt.Sprintf("(= %s #x0000000200000000)", fb.SliceCap("xs"))
		},
		Post: func(fb *FuncBinding) string {
			return fmt.Sprintf("(= %s #x0000000000000000)", fb.Result(0))
		},
	})
	if err != nil {
		t.Fatalf("VerifyContract error: %v", err)
	}
	if res.Status != Counterexample {
		t.Fatalf("status = %v, want Counterexample (cap > 2^32 must be satisfiable)", res.Status)
	}
}

func TestDynamicClosureRejected(t *testing.T) {
	// Two branches store different function symbols into a stack slot, join via Mem Phi,
	// load the slot, and invoke ClosureCall. Must reject as unsupported dynamic closure.
	pkg := &ssaexport.PackageExport{
		SchemaVersion: ssaexport.SchemaVersion,
		PkgPath:       "test/clos",
		Phase:         ssaexport.DefaultPhase,
		Types: []ssaexport.TypeDesc{
			{ID: 1, Kind: "bool", Name: "bool", Size: 1, Align: 1},
			{ID: 2, Kind: "uintptr", Name: "uintptr", Size: 8, Align: 8},
			{ID: 3, Kind: "mem", Name: "mem"},
		},
		Funcs: []ssaexport.FuncExport{
			{
				Name:       "test/clos.F1",
				GoName:     "F1",
				EntryBlock: 1,
				Blocks: []ssaexport.BlockDesc{
					{ID: 1, Kind: "Ret", Controls: []int{1}, Values: []ssaexport.ValueDesc{{ID: 1, Op: "InitMem", TypeID: 3}}},
				},
			},
			{
				Name:       "test/clos.F2",
				GoName:     "F2",
				EntryBlock: 1,
				Blocks: []ssaexport.BlockDesc{
					{ID: 1, Kind: "Ret", Controls: []int{1}, Values: []ssaexport.ValueDesc{{ID: 1, Op: "InitMem", TypeID: 3}}},
				},
			},
			{
				Name:       "test/clos.Caller",
				GoName:     "Caller",
				Params:     []ssaexport.ABIParamDesc{{Name: "cond", TypeID: 1}},
				EntryBlock: 1,
				Blocks: []ssaexport.BlockDesc{
					{
						ID:       1,
						Kind:     "If",
						Controls: []int{3},
						Succs:    []ssaexport.EdgeDesc{{BlockID: 2, Index: 0}, {BlockID: 3, Index: 0}},
						Values: []ssaexport.ValueDesc{
							{ID: 1, Op: "InitMem", TypeID: 3},
							{ID: 2, Op: "SP", TypeID: 2},
							{ID: 3, Op: "ArgIntReg", TypeID: 1, Aux: &ssaexport.AuxDesc{Kind: "name_offset", Name: "cond", Offset: 0}},
							{ID: 4, Op: "LocalAddr", TypeID: 2, Args: []int{2, 1}, Aux: &ssaexport.AuxDesc{Kind: "ir_name", Name: "fnSlot", TypeID: 2}},
						},
					},
					{
						ID:    2,
						Kind:  "Plain",
						Preds: []ssaexport.EdgeDesc{{BlockID: 1, Index: 0}},
						Succs: []ssaexport.EdgeDesc{{BlockID: 4, Index: 0}},
						Values: []ssaexport.ValueDesc{
							{ID: 5, Op: "Addr", TypeID: 2, Aux: &ssaexport.AuxDesc{Kind: "lsym", Sym: "test/clos.F1"}},
							{ID: 6, Op: "Store", TypeID: 3, Args: []int{4, 5, 1}},
						},
					},
					{
						ID:    3,
						Kind:  "Plain",
						Preds: []ssaexport.EdgeDesc{{BlockID: 1, Index: 1}},
						Succs: []ssaexport.EdgeDesc{{BlockID: 4, Index: 1}},
						Values: []ssaexport.ValueDesc{
							{ID: 7, Op: "Addr", TypeID: 2, Aux: &ssaexport.AuxDesc{Kind: "lsym", Sym: "test/clos.F2"}},
							{ID: 8, Op: "Store", TypeID: 3, Args: []int{4, 7, 1}},
						},
					},
					{
						ID:       4,
						Kind:     "Ret",
						Preds:    []ssaexport.EdgeDesc{{BlockID: 2, Index: 0}, {BlockID: 3, Index: 0}},
						Controls: []int{12},
						Values: []ssaexport.ValueDesc{
							{ID: 9, Op: "Phi", TypeID: 3, Args: []int{6, 8}},
							{ID: 10, Op: "Load", TypeID: 2, Args: []int{4, 9}},
							{ID: 11, Op: "ClosureCall", TypeID: 3, Args: []int{10, 4, 9}},
							{ID: 12, Op: "Select0", TypeID: 3, Args: []int{11}},
						},
					},
				},
			},
		},
	}

	_, err := VerifyContract(pkg, "test/clos.Caller", Contract{CheckPanicFree: true})
	if err == nil || !strings.Contains(err.Error(), "unsupported dynamic closure call") {
		t.Fatalf("expected unsupported dynamic closure call error, got: %v", err)
	}
}

func TestUnsupportedBlockKindRejected(t *testing.T) {
	pkg := &ssaexport.PackageExport{
		SchemaVersion: ssaexport.SchemaVersion,
		PkgPath:       "test/jt",
		Phase:         ssaexport.DefaultPhase,
		Types: []ssaexport.TypeDesc{
			{ID: 1, Kind: "mem", Name: "mem"},
		},
		Funcs: []ssaexport.FuncExport{
			{
				Name:       "test/jt.Switch",
				GoName:     "Switch",
				EntryBlock: 1,
				Blocks: []ssaexport.BlockDesc{
					{ID: 1, Kind: "JumpTable", Succs: []ssaexport.EdgeDesc{{BlockID: 2, Index: 0}}},
					{ID: 2, Kind: "Ret", Preds: []ssaexport.EdgeDesc{{BlockID: 1, Index: 0}}, Controls: []int{1}, Values: []ssaexport.ValueDesc{{ID: 1, Op: "InitMem", TypeID: 1}}},
				},
			},
		},
	}

	_, err := VerifyContract(pkg, "test/jt.Switch", Contract{CheckPanicFree: true})
	if err == nil || !strings.Contains(err.Error(), "unsupported block kind") {
		t.Fatalf("expected unsupported block kind error, got: %v", err)
	}
}

func TestStackReturnedResultsRejected(t *testing.T) {
	pkg := &ssaexport.PackageExport{
		SchemaVersion: ssaexport.SchemaVersion,
		PkgPath:       "test/stackret",
		Phase:         ssaexport.DefaultPhase,
		Types: []ssaexport.TypeDesc{
			{ID: 1, Kind: "struct", Name: "BigStruct", Size: 32, Align: 8},
			{ID: 2, Kind: "mem", Name: "mem"},
		},
		Funcs: []ssaexport.FuncExport{
			{
				Name:       "test/stackret.F",
				GoName:     "F",
				Results:    []ssaexport.ABIParamDesc{{Name: "~r0", TypeID: 1, Offset: 8}},
				EntryBlock: 1,
				Blocks: []ssaexport.BlockDesc{
					{
						ID:       1,
						Kind:     "Ret",
						Controls: []int{1},
						Values:   []ssaexport.ValueDesc{{ID: 1, Op: "InitMem", TypeID: 2}},
					},
				},
			},
		},
	}

	_, err := VerifyTranslation(pkg, pkg, "test/stackret.F")
	if err == nil || !strings.Contains(err.Error(), "unsupported stack-returned results") {
		t.Fatalf("expected unsupported stack-returned results error, got: %v", err)
	}
}

func TestDivByZeroPanic(t *testing.T) {
	if !HasZ3() {
		t.Skip("z3 not installed")
	}
	pkg := &ssaexport.PackageExport{
		SchemaVersion: ssaexport.SchemaVersion,
		PkgPath:       "test/div",
		Phase:         ssaexport.DefaultPhase,
		Types: []ssaexport.TypeDesc{
			{ID: 1, Kind: "int64", Name: "int64", Size: 8, Align: 8},
			{ID: 2, Kind: "mem", Name: "mem"},
		},
		Funcs: []ssaexport.FuncExport{
			{
				Name:       "test/div.Div",
				GoName:     "Div",
				Params:     []ssaexport.ABIParamDesc{{Name: "a", TypeID: 1}, {Name: "b", TypeID: 1}},
				Results:    []ssaexport.ABIParamDesc{{Name: "~r0", TypeID: 1}},
				EntryBlock: 1,
				Blocks: []ssaexport.BlockDesc{
					{
						ID:       1,
						Kind:     "Ret",
						Controls: []int{5},
						Values: []ssaexport.ValueDesc{
							{ID: 1, Op: "InitMem", TypeID: 2},
							{ID: 2, Op: "ArgIntReg", TypeID: 1, Aux: &ssaexport.AuxDesc{Kind: "name_offset", Name: "a", Offset: 0}},
							{ID: 3, Op: "ArgIntReg", TypeID: 1, Aux: &ssaexport.AuxDesc{Kind: "name_offset", Name: "b", Offset: 0}},
							{ID: 4, Op: "Div64", TypeID: 1, Args: []int{2, 3}},
							{ID: 5, Op: "MakeResult", TypeID: 2, Args: []int{4, 1}},
						},
					},
				},
			},
		},
	}

	// Unconstrained divisor -> must produce Counterexample (b == 0 panics).
	res, err := VerifyContract(pkg, "test/div.Div", Contract{CheckPanicFree: true})
	if err != nil {
		t.Fatalf("VerifyContract unconstrained error: %v", err)
	}
	if res.Status != Counterexample {
		t.Fatalf("unconstrained Div64 status = %v, want Counterexample", res.Status)
	}

	// With b != 0 -> must be Proved panic-free.
	res, err = VerifyContract(pkg, "test/div.Div", Contract{
		Pre: func(fb *FuncBinding) string {
			return fmt.Sprintf("(not (= %s #x0000000000000000))", fb.Param("b"))
		},
		CheckPanicFree: true,
	})
	if err != nil {
		t.Fatalf("VerifyContract b!=0 error: %v", err)
	}
	if res.Status != Proved {
		t.Fatalf("b!=0 Div64 status = %v, want Proved", res.Status)
	}
}
