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
