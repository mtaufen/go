// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package smtverify

import (
	"fmt"
	"math"

	"cmd/compile/internal/ssaexport"
)

func isFloatTypeKind(kind string) bool {
	return kind == "float32" || kind == "float64"
}

func fpSort(width int) string {
	if width == 32 {
		return "Float32"
	}
	return "Float64"
}

func fpToFPPrefix(width int) string {
	if width == 32 {
		return "(_ to_fp 8 24)"
	}
	return "(_ to_fp 11 53)"
}

func fpToFPUnsignedPrefix(width int) string {
	if width == 32 {
		return "(_ to_fp_unsigned 8 24)"
	}
	return "(_ to_fp_unsigned 11 53)"
}

// fpConst32 converts Generic SSA Const32F AuxFloatBits (which stores IEEE-754
// binary64 bits matching math.Float64bits(float64(float32(c)))) into an exact
// SMT-LIB2 Float32 literal.
func fpConst32(auxFloatBits uint64) string {
	bits32 := math.Float32bits(float32(math.Float64frombits(auxFloatBits)))
	return fmt.Sprintf("((_ to_fp 8 24) #x%08x)", bits32)
}

// fpConst64 converts Generic SSA Const64F AuxFloatBits (IEEE-754 binary64 bits)
// into an exact SMT-LIB2 Float64 literal.
func fpConst64(auxFloatBits uint64) string {
	return fmt.Sprintf("((_ to_fp 11 53) #x%016x)", auxFloatBits)
}

// pkgUsesFloats reports whether any type in the package is float32 or float64.
func pkgUsesFloats(pkg *ssaexport.PackageExport) bool {
	if pkg == nil {
		return false
	}
	for _, td := range pkg.Types {
		if isFloatTypeKind(td.Kind) {
			return true
		}
	}
	return false
}

// encodeFloatOp encodes Generic SSA floating-point ops using Z3's IEEE-754
// FloatingPoint theory (RNE rounding for arithmetic/conversions, RTZ for
// float-to-int conversions, and exact NaN semantics for comparisons).
// Returns (valRep, panicCond, handled, err).
func (e *funcEncoder) encodeFloatOp(v *ssaexport.ValueDesc, vals map[int]valRep) (valRep, string, bool, error) {
	arg := func(i int) valRep { return vals[v.Args[i]] }

	switch v.Op {
	case "Const32F":
		return valRep{expr: fpConst32(v.AuxFloatBits), isFloat: true, width: 32}, "", true, nil
	case "Const64F":
		return valRep{expr: fpConst64(v.AuxFloatBits), isFloat: true, width: 64}, "", true, nil

	// Binary arithmetic (IEEE-754 RNE).
	case "Add32F":
		return e.defineFloatVal(v, fmt.Sprintf("(fp.add RNE %s %s)", arg(0).expr, arg(1).expr), 32), "", true, nil
	case "Add64F":
		return e.defineFloatVal(v, fmt.Sprintf("(fp.add RNE %s %s)", arg(0).expr, arg(1).expr), 64), "", true, nil
	case "Sub32F":
		return e.defineFloatVal(v, fmt.Sprintf("(fp.sub RNE %s %s)", arg(0).expr, arg(1).expr), 32), "", true, nil
	case "Sub64F":
		return e.defineFloatVal(v, fmt.Sprintf("(fp.sub RNE %s %s)", arg(0).expr, arg(1).expr), 64), "", true, nil
	case "Mul32F":
		return e.defineFloatVal(v, fmt.Sprintf("(fp.mul RNE %s %s)", arg(0).expr, arg(1).expr), 32), "", true, nil
	case "Mul64F":
		return e.defineFloatVal(v, fmt.Sprintf("(fp.mul RNE %s %s)", arg(0).expr, arg(1).expr), 64), "", true, nil
	case "Div32F":
		return e.defineFloatVal(v, fmt.Sprintf("(fp.div RNE %s %s)", arg(0).expr, arg(1).expr), 32), "", true, nil
	case "Div64F":
		return e.defineFloatVal(v, fmt.Sprintf("(fp.div RNE %s %s)", arg(0).expr, arg(1).expr), 64), "", true, nil

	// Unary / special float ops.
	case "Neg32F":
		return e.defineFloatVal(v, fmt.Sprintf("(fp.neg %s)", arg(0).expr), 32), "", true, nil
	case "Neg64F":
		return e.defineFloatVal(v, fmt.Sprintf("(fp.neg %s)", arg(0).expr), 64), "", true, nil
	case "Sqrt32":
		return e.defineFloatVal(v, fmt.Sprintf("(fp.sqrt RNE %s)", arg(0).expr), 32), "", true, nil
	case "Sqrt":
		return e.defineFloatVal(v, fmt.Sprintf("(fp.sqrt RNE %s)", arg(0).expr), 64), "", true, nil
	case "Abs":
		return e.defineFloatVal(v, fmt.Sprintf("(fp.abs %s)", arg(0).expr), 64), "", true, nil
	case "Copysign":
		x, y := arg(0), arg(1)
		w := x.width
		if w != 32 && w != 64 {
			w = 64
		}
		nanSign := fmt.Sprintf("%sv%d_nan_sign", e.prefix, v.ID)
		fmt.Fprintf(e.sb, "(declare-const %s (_ BitVec 1))\n", nanSign)
		signExpr := fmt.Sprintf("(ite (fp.isNaN %s) %s ((_ extract %d %d) (fp.to_ieee_bv %s)))", y.expr, nanSign, w-1, w-1, y.expr)
		expr := fmt.Sprintf("(%s (concat %s ((_ extract %d 0) (fp.to_ieee_bv %s))))", fpToFPPrefix(w), signExpr, w-2, x.expr)
		return e.defineFloatVal(v, expr, w), "", true, nil
	case "FMA":
		return e.defineFloatVal(v, fmt.Sprintf("(fp.fma RNE %s %s %s)", arg(0).expr, arg(1).expr, arg(2).expr), 64), "", true, nil
	case "Trunc":
		return e.defineFloatVal(v, fmt.Sprintf("(fp.roundToIntegral RTZ %s)", arg(0).expr), 64), "", true, nil
	case "Floor":
		return e.defineFloatVal(v, fmt.Sprintf("(fp.roundToIntegral RTN %s)", arg(0).expr), 64), "", true, nil
	case "Ceil":
		return e.defineFloatVal(v, fmt.Sprintf("(fp.roundToIntegral RTP %s)", arg(0).expr), 64), "", true, nil
	case "RoundToEven":
		return e.defineFloatVal(v, fmt.Sprintf("(fp.roundToIntegral RNE %s)", arg(0).expr), 64), "", true, nil
	case "Round":
		return e.defineFloatVal(v, fmt.Sprintf("(fp.roundToIntegral RNA %s)", arg(0).expr), 64), "", true, nil

	// IEEE-754 comparisons (exact NaN falsity: NaN == NaN is false, NaN != NaN is true).
	case "Eq32F", "Eq64F":
		return e.defineVal(v, fmt.Sprintf("(fp.eq %s %s)", arg(0).expr, arg(1).expr), true, false, 1), "", true, nil
	case "Neq32F", "Neq64F":
		return e.defineVal(v, fmt.Sprintf("(not (fp.eq %s %s))", arg(0).expr, arg(1).expr), true, false, 1), "", true, nil
	case "Less32F", "Less64F":
		return e.defineVal(v, fmt.Sprintf("(fp.lt %s %s)", arg(0).expr, arg(1).expr), true, false, 1), "", true, nil
	case "Leq32F", "Leq64F":
		return e.defineVal(v, fmt.Sprintf("(fp.leq %s %s)", arg(0).expr, arg(1).expr), true, false, 1), "", true, nil
	case "Greater32F", "Greater64F":
		return e.defineVal(v, fmt.Sprintf("(fp.gt %s %s)", arg(0).expr, arg(1).expr), true, false, 1), "", true, nil
	case "Geq32F", "Geq64F":
		return e.defineVal(v, fmt.Sprintf("(fp.geq %s %s)", arg(0).expr, arg(1).expr), true, false, 1), "", true, nil

	// Float <-> Float conversions.
	case "Cvt32Fto64F":
		return e.defineFloatVal(v, fmt.Sprintf("((_ to_fp 11 53) RNE %s)", arg(0).expr), 64), "", true, nil
	case "Cvt64Fto32F":
		return e.defineFloatVal(v, fmt.Sprintf("((_ to_fp 8 24) RNE %s)", arg(0).expr), 32), "", true, nil

	// Signed int -> Float conversions.
	case "Cvt32to32F", "Cvt64to32F":
		return e.defineFloatVal(v, fmt.Sprintf("((_ to_fp 8 24) RNE %s)", arg(0).expr), 32), "", true, nil
	case "Cvt32to64F", "Cvt64to64F":
		return e.defineFloatVal(v, fmt.Sprintf("((_ to_fp 11 53) RNE %s)", arg(0).expr), 64), "", true, nil

	// Unsigned int -> Float conversions.
	case "Cvt32Uto32F", "Cvt64Uto32F":
		return e.defineFloatVal(v, fmt.Sprintf("((_ to_fp_unsigned 8 24) RNE %s)", arg(0).expr), 32), "", true, nil
	case "Cvt32Uto64F", "Cvt64Uto64F":
		return e.defineFloatVal(v, fmt.Sprintf("((_ to_fp_unsigned 11 53) RNE %s)", arg(0).expr), 64), "", true, nil

	// Float -> Signed int conversions (Go truncates toward zero: RTZ).
	case "Cvt32Fto32", "Cvt64Fto32":
		return e.defineVal(v, fmt.Sprintf("((_ fp.to_sbv 32) RTZ %s)", arg(0).expr), false, false, 32), "", true, nil
	case "Cvt32Fto64", "Cvt64Fto64":
		return e.defineVal(v, fmt.Sprintf("((_ fp.to_sbv 64) RTZ %s)", arg(0).expr), false, false, 64), "", true, nil

	// Float -> Unsigned int conversions (RTZ).
	case "Cvt32Fto32U", "Cvt64Fto32U":
		return e.defineVal(v, fmt.Sprintf("((_ fp.to_ubv 32) RTZ %s)", arg(0).expr), false, false, 32), "", true, nil
	case "Cvt32Fto64U", "Cvt64Fto64U":
		return e.defineVal(v, fmt.Sprintf("((_ fp.to_ubv 64) RTZ %s)", arg(0).expr), false, false, 64), "", true, nil
	}

	return valRep{}, "", false, nil
}
