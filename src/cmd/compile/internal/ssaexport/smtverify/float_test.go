// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package smtverify_test

import (
	"fmt"
	"math"
	"testing"

	"cmd/compile/internal/ssaexport"
	"cmd/compile/internal/ssaexport/smtverify"
)

const floatTestSrc = `package floattest

func Const32Add(x float32) float32 {
	return x + float32(1.5) + float32(-0.25)
}

func FloatClamp(x, lo, hi float64) float64 {
	if x < lo {
		return lo
	}
	if x > hi {
		return hi
	}
	return x
}

func FloatAbs(x float64) float64 {
	if x < 0 {
		return -x
	}
	if x == 0 {
		return 0
	}
	return x
}

func Float32RoundTrip(x float32) float32 {
	return float32(float64(x))
}

func FloatStoreLoad(p *float64, x float64) float64 {
	*p = x
	return *p
}
`

func TestFloat32ConstExact(t *testing.T) {
	if !smtverify.HasZ3() {
		t.Skip("z3 not installed")
	}
	pkg := exportSource(t, "floattest", floatTestSrc, "")

	// float32(1.5) + float32(-0.25) == float32(1.25).
	// On x == 0.0, result must equal exact binary32 1.25 (0x3fa00000).
	bits125 := math.Float32bits(1.25)
	res, err := smtverify.VerifyContract(pkg, "floattest.Const32Add", smtverify.Contract{
		CheckPanicFree: true,
		Pre: func(fb *smtverify.FuncBinding) string {
			return fmt.Sprintf("(= %s (_ +zero 8 24))", fb.Param("x"))
		},
		Post: func(fb *smtverify.FuncBinding) string {
			return fmt.Sprintf("(fp.eq %s ((_ to_fp 8 24) #x%08x))", fb.Result(0), bits125)
		},
	})
	requireStatus(t, "Const32Add_Exact", res, err, smtverify.Proved)
}

func TestFloatClampNaN(t *testing.T) {
	if !smtverify.HasZ3() {
		t.Skip("z3 not installed")
	}
	pkg := exportSource(t, "floattest", floatTestSrc, "")

	// Without !IsNaN(x): NaN passes both (x < lo) and (x > hi) as false and returns NaN,
	// violating (lo <= ret && ret <= hi)!
	t.Run("WithoutNotNaN_Counterexample", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "floattest.FloatClamp", smtverify.Contract{
			CheckPanicFree: true,
			Pre: func(fb *smtverify.FuncBinding) string {
				lo, hi := fb.Param("lo"), fb.Param("hi")
				return fmt.Sprintf("(and (not (fp.isNaN %s)) (not (fp.isNaN %s)) (fp.leq %s %s))", lo, hi, lo, hi)
			},
			Post: func(fb *smtverify.FuncBinding) string {
				lo, hi, r := fb.Param("lo"), fb.Param("hi"), fb.Result(0)
				return fmt.Sprintf("(and (fp.leq %s %s) (fp.leq %s %s))", lo, r, r, hi)
			},
		})
		requireStatus(t, "FloatClamp_NaN_Counterexample", res, err, smtverify.Counterexample)
	})

	// With !IsNaN(x): proved for all non-NaN IEEE-754 float64 values (including +-Inf, -0.0, subnormals).
	t.Run("WithNotNaN_Proved", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "floattest.FloatClamp", smtverify.Contract{
			CheckPanicFree: true,
			Pre: func(fb *smtverify.FuncBinding) string {
				x, lo, hi := fb.Param("x"), fb.Param("lo"), fb.Param("hi")
				return fmt.Sprintf("(and (not (fp.isNaN %s)) (not (fp.isNaN %s)) (not (fp.isNaN %s)) (fp.leq %s %s))", x, lo, hi, lo, hi)
			},
			Post: func(fb *smtverify.FuncBinding) string {
				lo, hi, r := fb.Param("lo"), fb.Param("hi"), fb.Result(0)
				return fmt.Sprintf("(and (fp.leq %s %s) (fp.leq %s %s))", lo, r, r, hi)
			},
		})
		requireStatus(t, "FloatClamp_Proved", res, err, smtverify.Proved)
	})
}

func TestFloatAbsAndNegZero(t *testing.T) {
	if !smtverify.HasZ3() {
		t.Skip("z3 not installed")
	}
	pkg := exportSource(t, "floattest", floatTestSrc, "")

	t.Run("FloatAbs_NonNegativeAndPosZero", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "floattest.FloatAbs", smtverify.Contract{
			CheckPanicFree: true,
			Pre: func(fb *smtverify.FuncBinding) string {
				return fmt.Sprintf("(not (fp.isNaN %s))", fb.Param("x"))
			},
			Post: func(fb *smtverify.FuncBinding) string {
				r := fb.Result(0)
				// Non-negative and specifically not -0.0 (not fp.isNegative).
				return fmt.Sprintf("(and (fp.geq %s (_ +zero 11 53)) (not (fp.isNegative %s)))", r, r)
			},
		})
		requireStatus(t, "FloatAbs_Proved", res, err, smtverify.Proved)
	})

	t.Run("Float32RoundTrip_Proved", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "floattest.Float32RoundTrip", smtverify.Contract{
			CheckPanicFree: true,
			Pre: func(fb *smtverify.FuncBinding) string {
				return fmt.Sprintf("(not (fp.isNaN %s))", fb.Param("x"))
			},
			Post: func(fb *smtverify.FuncBinding) string {
				return fmt.Sprintf("(fp.eq %s %s)", fb.Result(0), fb.Param("x"))
			},
		})
		requireStatus(t, "Float32RoundTrip_Proved", res, err, smtverify.Proved)
	})

	t.Run("FloatStoreLoad_Proved", func(t *testing.T) {
		res, err := smtverify.VerifyContract(pkg, "floattest.FloatStoreLoad", smtverify.Contract{
			CheckPanicFree: true,
			Pre: func(fb *smtverify.FuncBinding) string {
				return fmt.Sprintf("(and (not (= %s #x0000000000000000)) (not (fp.isNaN %s)))", fb.Param("p"), fb.Param("x"))
			},
			Post: func(fb *smtverify.FuncBinding) string {
				return fmt.Sprintf("(fp.eq %s %s)", fb.Result(0), fb.Param("x"))
			},
		})
		requireStatus(t, "FloatStoreLoad_Proved", res, err, smtverify.Proved)
	})
}

func TestFloatCopysignNaNNondeterminism(t *testing.T) {
	if !smtverify.HasZ3() {
		t.Skip("z3 not installed")
	}

	// Construct a function returning (Copysign(1.0, x), Copysign(1.0, y)).
	// For arbitrary NaNs x and y, their sign bits are unspecified, so claiming
	// Copysign(1.0, x) == Copysign(1.0, y) MUST return Counterexample (not Proved).
	oneBits := math.Float64bits(1.0)
	pkg := &ssaexport.PackageExport{
		SchemaVersion: ssaexport.SchemaVersion,
		PkgPath:       "test/copysign",
		Phase:         ssaexport.DefaultPhase,
		Types: []ssaexport.TypeDesc{
			{ID: 1, Kind: "float64", Name: "float64", Size: 8, Align: 8},
			{ID: 2, Kind: "mem", Name: "mem"},
		},
		Funcs: []ssaexport.FuncExport{
			{
				Name: "test/copysign.TwoCopysign",
				Params: []ssaexport.ABIParamDesc{
					{Name: "x", TypeID: 1, Regs: []int{9}},
					{Name: "y", TypeID: 1, Regs: []int{10}},
				},
				Results: []ssaexport.ABIParamDesc{
					{Name: "~r0", TypeID: 1, Regs: []int{9}},
					{Name: "~r1", TypeID: 1, Regs: []int{10}},
				},
				EntryBlock: 1,
				Blocks: []ssaexport.BlockDesc{
					{
						ID:       1,
						Kind:     "Ret",
						Controls: []int{7},
						Values: []ssaexport.ValueDesc{
							{ID: 1, Op: "InitMem", TypeID: 2},
							{ID: 2, Op: "ArgFloatReg", TypeID: 1, AuxInt: 0, Aux: &ssaexport.AuxDesc{Kind: "name_offset", Name: "x"}},
							{ID: 3, Op: "ArgFloatReg", TypeID: 1, AuxInt: 1, Aux: &ssaexport.AuxDesc{Kind: "name_offset", Name: "y"}},
							{ID: 4, Op: "Const64F", TypeID: 1, AuxFloatBits: oneBits},
							{ID: 5, Op: "Copysign", TypeID: 1, Args: []int{4, 2}},
							{ID: 6, Op: "Copysign", TypeID: 1, Args: []int{4, 3}},
							{ID: 7, Op: "MakeResult", TypeID: 2, Args: []int{5, 6, 1}},
						},
					},
				},
			},
		},
	}

	res, err := smtverify.VerifyContract(pkg, "test/copysign.TwoCopysign", smtverify.Contract{
		CheckPanicFree: true,
		Pre: func(fb *smtverify.FuncBinding) string {
			return fmt.Sprintf("(and (fp.isNaN %s) (fp.isNaN %s))", fb.Param("x"), fb.Param("y"))
		},
		Post: func(fb *smtverify.FuncBinding) string {
			return fmt.Sprintf("(fp.eq %s %s)", fb.Result(0), fb.Result(1))
		},
	})
	requireStatus(t, "Copysign_NaN_Nondeterminism", res, err, smtverify.Counterexample)
}

func TestFloatUnnamedArgFloatRegBinding(t *testing.T) {
	if !smtverify.HasZ3() {
		t.Skip("z3 not installed")
	}

	// Synthetic ABI test: int param a uses Regs:[0], float param f uses Regs:[9] (X0 on amd64).
	// An unnamed ArgFloatReg with AuxInt:0 MUST bind to f (0-based float reg 0), NOT to a (int reg 0).
	pkg := &ssaexport.PackageExport{
		SchemaVersion: ssaexport.SchemaVersion,
		PkgPath:       "test/freg",
		Phase:         ssaexport.DefaultPhase,
		Types: []ssaexport.TypeDesc{
			{ID: 1, Kind: "int64", Name: "int64", Size: 8, Align: 8},
			{ID: 2, Kind: "float64", Name: "float64", Size: 8, Align: 8},
			{ID: 3, Kind: "mem", Name: "mem"},
		},
		Funcs: []ssaexport.FuncExport{
			{
				Name: "test/freg.PickFloat",
				Params: []ssaexport.ABIParamDesc{
					{Name: "a", TypeID: 1, Regs: []int{0}},
					{Name: "f", TypeID: 2, Regs: []int{9}},
				},
				Results: []ssaexport.ABIParamDesc{
					{Name: "~r0", TypeID: 2, Regs: []int{9}},
				},
				EntryBlock: 1,
				Blocks: []ssaexport.BlockDesc{
					{
						ID:       1,
						Kind:     "Ret",
						Controls: []int{3},
						Values: []ssaexport.ValueDesc{
							{ID: 1, Op: "InitMem", TypeID: 3},
							// Unnamed ArgFloatReg with AuxInt=0 (X0): must bind to f, not a.
							{ID: 2, Op: "ArgFloatReg", TypeID: 2, AuxInt: 0},
							{ID: 3, Op: "MakeResult", TypeID: 3, Args: []int{2, 1}},
						},
					},
				},
			},
		},
	}

	res, err := smtverify.VerifyContract(pkg, "test/freg.PickFloat", smtverify.Contract{
		CheckPanicFree: true,
		Pre: func(fb *smtverify.FuncBinding) string {
			return fmt.Sprintf("(not (fp.isNaN %s))", fb.Param("f"))
		},
		Post: func(fb *smtverify.FuncBinding) string {
			return fmt.Sprintf("(fp.eq %s %s)", fb.Result(0), fb.Param("f"))
		},
	})
	requireStatus(t, "UnnamedArgFloatReg_Proved", res, err, smtverify.Proved)

	// Also verify a real compiled Go function with an integer param + blank float param + named float param.
	const unnamedSrc = `package fregreal
func PickSecondFloat(a int64, _ float64, b float64) float64 {
	return b
}
`
	realPkg := exportSource(t, "fregreal", unnamedSrc, "")
	res, err = smtverify.VerifyContract(realPkg, "fregreal.PickSecondFloat", smtverify.Contract{
		CheckPanicFree: true,
		Pre: func(fb *smtverify.FuncBinding) string {
			return fmt.Sprintf("(not (fp.isNaN %s))", fb.Param("b"))
		},
		Post: func(fb *smtverify.FuncBinding) string {
			return fmt.Sprintf("(fp.eq %s %s)", fb.Result(0), fb.Param("b"))
		},
	})
	requireStatus(t, "PickSecondFloat_Proved", res, err, smtverify.Proved)
}

