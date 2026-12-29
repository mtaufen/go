// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package smtverify

import (
	"fmt"
	"strings"

	"cmd/compile/internal/ssaexport"
)

const (
	// Address space regions in 64-bit little-endian memory model.
	nilGuardLimit uint64 = 0x0000000000001000
	sbBaseAddr    uint64 = 0x0000000010000000
	heapMaxAddr   uint64 = 0x00007ffe00000000
	spBaseAddr    uint64 = 0x00007fff00000000
	spFrameStride uint64 = 0x0000000000200000
	spRegionLo    uint64 = 0x00007ffe00000000
)

func bvHex64(v uint64) string {
	return fmt.Sprintf("#x%016x", v)
}

func bvHex(width int, v uint64) string {
	switch width {
	case 8:
		return fmt.Sprintf("#x%02x", uint8(v))
	case 16:
		return fmt.Sprintf("#x%04x", uint16(v))
	case 32:
		return fmt.Sprintf("#x%08x", uint32(v))
	case 64:
		return fmt.Sprintf("#x%016x", v)
	default:
		return fmt.Sprintf("(_ bv%d %d)", v, width)
	}
}

// smtPrelude emits byte-addressed little-endian memory load/store helpers for QF_ABV.
func smtPrelude() string {
	return smtPreludeFor(false)
}

// smtPreludeFor emits the SMT-LIB2 logic header and byte-addressed little-endian
// memory load/store helpers, selecting ALL when floating-point values are used
// and QF_ABV otherwise.
func smtPreludeFor(useFP bool) string {
	logic := "QF_ABV"
	if useFP {
		logic = "ALL"
	}
	return "(set-logic " + logic + ")\n" + `(define-sort Mem () (Array (_ BitVec 64) (_ BitVec 8)))

(define-fun load8 ((m Mem) (a (_ BitVec 64))) (_ BitVec 8)
  (select m a))

(define-fun load16 ((m Mem) (a (_ BitVec 64))) (_ BitVec 16)
  (concat
    (select m (bvadd a #x0000000000000001))
    (select m a)))

(define-fun load32 ((m Mem) (a (_ BitVec 64))) (_ BitVec 32)
  (concat
    (load16 m (bvadd a #x0000000000000002))
    (load16 m a)))

(define-fun load64 ((m Mem) (a (_ BitVec 64))) (_ BitVec 64)
  (concat
    (load32 m (bvadd a #x0000000000000004))
    (load32 m a)))

(define-fun loadBool ((m Mem) (a (_ BitVec 64))) Bool
  (not (= (select m a) #x00)))

(define-fun store8 ((m Mem) (a (_ BitVec 64)) (v (_ BitVec 8))) Mem
  (store m a v))

(define-fun store16 ((m Mem) (a (_ BitVec 64)) (v (_ BitVec 16))) Mem
  (store
    (store m a ((_ extract 7 0) v))
    (bvadd a #x0000000000000001) ((_ extract 15 8) v)))

(define-fun store32 ((m Mem) (a (_ BitVec 64)) (v (_ BitVec 32))) Mem
  (store16
    (store16 m a ((_ extract 15 0) v))
    (bvadd a #x0000000000000002) ((_ extract 31 16) v)))

(define-fun store64 ((m Mem) (a (_ BitVec 64)) (v (_ BitVec 64))) Mem
  (store32
    (store32 m a ((_ extract 31 0) v))
    (bvadd a #x0000000000000004) ((_ extract 63 32) v)))

(define-fun storeBool ((m Mem) (a (_ BitVec 64)) (v Bool)) Mem
  (store m a (ite v #x01 #x00)))
`
}

// emitTypeAxioms emits Go memory-safety axioms for pointer and slice parameters:
// alignment, non-nil guard page (>= 0x1000), 0 <= len <= cap, non-wraparound,
// and disjointness from the function's SP stack frame region.
func emitTypeAxioms(b *strings.Builder, typesByID map[int]ssaexport.TypeDesc, params []paramInput) {
	for _, p := range params {
		td, ok := typesByID[p.TypeID]
		if !ok {
			continue
		}
		switch td.Kind {
		case "ptr":
			elemSize := uint64(1)
			elemAlign := uint64(1)
			if et, ok := typesByID[td.Elem]; ok {
				if et.Size > 0 {
					elemSize = uint64(et.Size)
				}
				if et.Align > 0 {
					elemAlign = uint64(et.Align)
				}
			}
			ptr := p.Expr
			fmt.Fprintf(b, "(assert (=> (not (= %s %s)) (and (bvuge %s %s) (bvule %s (bvadd %s %s)) (bvult (bvadd %s %s) %s)",
				ptr, bvHex64(0),
				ptr, bvHex64(nilGuardLimit),
				ptr, ptr, bvHex64(elemSize),
				ptr, bvHex64(elemSize), bvHex64(heapMaxAddr),
			)
			if elemAlign > 1 && (elemAlign&(elemAlign-1)) == 0 {
				fmt.Fprintf(b, " (= (bvand %s %s) %s)", ptr, bvHex64(elemAlign-1), bvHex64(0))
			}
			b.WriteString(")))\n")
		case "slice":
			elemSize := uint64(0)
			elemAlign := uint64(1)
			if et, ok := typesByID[td.Elem]; ok {
				if et.Size > 0 {
					elemSize = uint64(et.Size)
				}
				if et.Align > 0 {
					elemAlign = uint64(et.Align)
				}
			}
			ptr, slen, scap := p.SlicePtr, p.SliceLen, p.SliceCap
			// 0 <= len <= cap.
			fmt.Fprintf(b, "(assert (bvsge %s %s))\n", slen, bvHex64(0))
			fmt.Fprintf(b, "(assert (bvsge %s %s))\n", scap, slen)
			if elemSize > 0 {
				// Exact upper bound so cap * elemSize cannot overflow 64 bits and fits in heap address space.
				fmt.Fprintf(b, "(assert (bvule %s %s))\n", scap, bvHex64(heapMaxAddr/elemSize))
			}
			byteSpan := fmt.Sprintf("(bvmul %s %s)", scap, bvHex64(elemSize))
			// When cap > 0, backing array is non-nil, aligned, non-wrapping, and disjoint from stack.
			fmt.Fprintf(b, "(assert (=> (bvsgt %s %s) (and (bvuge %s %s) (bvule %s (bvadd %s %s)) (bvult (bvadd %s %s) %s)",
				scap, bvHex64(0),
				ptr, bvHex64(nilGuardLimit),
				ptr, ptr, byteSpan,
				ptr, byteSpan, bvHex64(heapMaxAddr),
			)
			if elemAlign > 1 && (elemAlign&(elemAlign-1)) == 0 {
				fmt.Fprintf(b, " (= (bvand %s %s) %s)", ptr, bvHex64(elemAlign-1), bvHex64(0))
			}
			b.WriteString(")))\n")
		}
	}
}
