// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package interp implements an executable small-step reference interpreter for
// Phase 1 Core Go IR (*coreir.Program) with fixed-width two's-complement
// bitvector arithmetic, LIFO defer/panic/recover unwinding, seeded
// nondeterministic goroutine and select scheduling, SC sync/atomic operations,
// and vector-clock data-race detection (DRF-SC).
package interp

import (
	"cmd/verify/internal/coreir"
	"fmt"
	"strconv"
	"strings"
)

// Config controls execution of the Core Go reference interpreter.
type Config struct {
	Seed       int64
	MaxSteps   int
	CheckRaces bool
}

// OutcomeKind classifies the termination outcome of Run.
type OutcomeKind int

const (
	OutcomeReturn OutcomeKind = iota
	OutcomePanic
	OutcomeUBRace
	OutcomeDeadlock
	OutcomeStepLimit
)

func (k OutcomeKind) String() string {
	switch k {
	case OutcomeReturn:
		return "OutcomeReturn"
	case OutcomePanic:
		return "OutcomePanic"
	case OutcomeUBRace:
		return "OutcomeUBRace"
	case OutcomeDeadlock:
		return "OutcomeDeadlock"
	case OutcomeStepLimit:
		return "OutcomeStepLimit"
	default:
		return fmt.Sprintf("Outcome(%d)", int(k))
	}
}

// EventKind classifies an observable event recorded in Result.Trace.
type EventKind int

const (
	EventPrint EventKind = iota
	EventGo
	EventSend
	EventRecv
	EventClose
	EventSelect
	EventMutexLock
	EventMutexUnlock
	EventAtomic
	EventDefer
	EventPanic
	EventRecover
	EventRace
)

// Event records an observable execution event.
type Event struct {
	Kind EventKind
	GID  int
	Text string
}

// Result is returned by Run describing the execution outcome, return values,
// panic value (if any), event trace, and step count.
type Result struct {
	Kind     OutcomeKind
	Returns  []Value
	PanicVal string
	Trace    []Event
	Steps    int
}

// ValKind identifies the runtime representation of a Core Go value.
type ValKind uint8

const (
	ValInvalid ValKind = iota
	ValBool
	ValInt
	ValString
	ValPtr
	ValStruct
	ValArray
	ValSlice
	ValFunc
	ValInterface
	ValChan
	ValMutex
)

// Value is a runtime value in the Core Go interpreter.
type Value struct {
	Kind   ValKind
	Type   coreir.Type
	Bool   bool
	Uint   uint64 // fixed-width two's-complement bit pattern masked to Bits
	Bits   int    // 8, 16, 32, or 64 for ValInt
	Signed bool   // true for signed integer types
	Str    string

	Ptr *cell

	Struct *structObj
	Array  *arrayObj
	Slice  *sliceVal

	Func  *funcVal
	Iface *ifaceVal
	Chan  *chanObj
	Mutex *mutexObj
}

// BoolValue constructs a bool Value.
func BoolValue(b bool) Value {
	return Value{Kind: ValBool, Type: coreir.Type{Kind: coreir.TypeBool}, Bool: b}
}

// IntValue constructs a signed fixed-width integer Value.
func IntValue(v int64, bitWidth int) Value {
	var kind coreir.TypeKind
	switch bitWidth {
	case 8:
		kind = coreir.TypeInt8
	case 16:
		kind = coreir.TypeInt16
	case 32:
		kind = coreir.TypeInt32
	default:
		bitWidth = 64
		kind = coreir.TypeInt64
	}
	return Value{
		Kind:   ValInt,
		Type:   coreir.Type{Kind: kind, Bits: bitWidth, Signed: true},
		Uint:   maskBits(uint64(v), bitWidth),
		Bits:   bitWidth,
		Signed: true,
	}
}

// UintValue constructs an unsigned fixed-width integer Value.
func UintValue(v uint64, bitWidth int) Value {
	var kind coreir.TypeKind
	switch bitWidth {
	case 8:
		kind = coreir.TypeUint8
	case 16:
		kind = coreir.TypeUint16
	case 32:
		kind = coreir.TypeUint32
	default:
		bitWidth = 64
		kind = coreir.TypeUint64
	}
	return Value{
		Kind:   ValInt,
		Type:   coreir.Type{Kind: kind, Bits: bitWidth, Signed: false},
		Uint:   maskBits(v, bitWidth),
		Bits:   bitWidth,
		Signed: false,
	}
}

// UintptrValue constructs a uintptr Value parameterized by bit width (32 or 64).
func UintptrValue(v uint64, bitWidth int) Value {
	if bitWidth != 32 {
		bitWidth = 64
	}
	return Value{
		Kind:   ValInt,
		Type:   coreir.Type{Kind: coreir.TypeUintptr, Bits: bitWidth, Signed: false},
		Uint:   maskBits(v, bitWidth),
		Bits:   bitWidth,
		Signed: false,
	}
}

// StringValue constructs a string Value.
func StringValue(s string) Value {
	return Value{Kind: ValString, Type: coreir.Type{Kind: coreir.TypeString}, Str: s}
}

func maskBits(u uint64, width int) uint64 {
	if width <= 0 || width >= 64 {
		return u
	}
	return u & ((uint64(1) << width) - 1)
}

func signExtend(u uint64, width int) int64 {
	u = maskBits(u, width)
	if width <= 0 || width >= 64 {
		return int64(u)
	}
	shift := 64 - width
	return (int64(u) << shift) >> shift
}

func (v Value) asSigned() int64 {
	return signExtend(v.Uint, v.Bits)
}

func (v Value) asUnsigned() uint64 {
	return maskBits(v.Uint, v.Bits)
}

func (v Value) formatPrint() string {
	switch v.Kind {
	case ValBool:
		if v.Bool {
			return "true"
		}
		return "false"
	case ValInt:
		if v.Signed {
			return strconv.FormatInt(v.asSigned(), 10)
		}
		return strconv.FormatUint(v.asUnsigned(), 10)
	case ValString:
		return v.Str
	case ValPtr:
		if v.Ptr == nil {
			return "0x0"
		}
		return fmt.Sprintf("0x%x", v.Ptr.id)
	case ValChan:
		if v.Chan == nil {
			return "0x0"
		}
		return fmt.Sprintf("0x%x", v.Chan.id)
	case ValFunc:
		if v.Func == nil {
			return "0x0"
		}
		return fmt.Sprintf("0x%x", v.Func.id)
	case ValSlice:
		if v.Slice == nil || v.Slice.buf == nil {
			return "[0/0]0x0"
		}
		return fmt.Sprintf("[%d/%d]0x%x", v.Slice.len, v.Slice.cap, v.Slice.buf.id)
	case ValInterface:
		if v.Iface == nil || v.Iface.isNil {
			return "(0x0,0x0)"
		}
		return v.Iface.concrete.formatPrint()
	case ValInvalid:
		return "<invalid>"
	default:
		return fmt.Sprintf("<%v>", v.Kind)
	}
}

func (v Value) panicString() string {
	if v.Kind == ValInterface && v.Iface != nil && !v.Iface.isNil {
		return v.Iface.concrete.panicString()
	}
	return v.formatPrint()
}

// vectorClock maps goroutine IDs to logical event timestamps.
type vectorClock map[int]uint64

func newVC(gid int) vectorClock {
	vc := make(vectorClock)
	vc[gid] = 1
	return vc
}

func (vc vectorClock) get(gid int) uint64 {
	if vc == nil {
		return 0
	}
	return vc[gid]
}

func (vc vectorClock) inc(gid int) {
	vc[gid]++
}

func (vc vectorClock) clone() vectorClock {
	if vc == nil {
		return make(vectorClock)
	}
	cp := make(vectorClock, len(vc))
	for k, v := range vc {
		cp[k] = v
	}
	return cp
}

func (vc vectorClock) join(other vectorClock) {
	for k, v := range other {
		if v > vc[k] {
			vc[k] = v
		}
	}
}

// cell is a single addressable memory location tracked by the race detector.
// Multi-word values (slices, strings, interfaces) reside in a single cell so
// any unsynchronized concurrent read/write is detected as a tearing race UB.
type cell struct {
	id   uint64
	typ  coreir.Type
	val  Value
	name string

	// Race-detection metadata (non-atomic and SC atomic accesses).
	writes        map[int]uint64
	reads         map[int]uint64
	atomicWrites  map[int]uint64
	atomicReads   map[int]uint64
	atomicWriteVC vectorClock
	hasAtomic     bool
}

type structObj struct {
	typ    coreir.Type
	fields []*cell
}

type arrayObj struct {
	typ   coreir.Type
	elems []*cell
}

type sliceBuf struct {
	id    uint64
	elems []*cell
}

type sliceVal struct {
	buf *sliceBuf // nil for nil slice
	off int
	len int
	cap int
}

type funcVal struct {
	id       uint64
	sym      string
	env      map[string]*cell
	boundRcv *Value // for method values (METHVALUE/DOTMETH)
	ifaceMth string // non-empty for DOTINTER bound method
}

type ifaceVal struct {
	typ      coreir.Type
	isNil    bool
	concrete Value
	dynType  coreir.Type
}

type chanSlot struct {
	val    Value
	sendVC vectorClock
}

type chanObj struct {
	id       uint64
	elemType coreir.Type
	cap      int
	buf      []chanSlot
	closed   bool
	closeVC  vectorClock
	// recvVCs is a ring buffer of length cap. The k-th receive stores its VC
	// in recvVCs[k%cap]; the (k+cap)-th send joins recvVCs[sendCount%cap]
	// before completing, matching Go's memory model.
	recvVCs   []vectorClock
	sendCount uint64
	recvCount uint64
}

type mutexObj struct {
	id     uint64
	locked bool
	owner  int
	relVC  vectorClock
}

type panicEntry struct {
	val       Value
	recovered bool
}

type deferredCall struct {
	fn   Value
	args []Value
}

type scope struct {
	parent *scope
	vars   map[string]*cell
}

func (sc *scope) lookup(name string) *cell {
	for cur := sc; cur != nil; cur = cur.parent {
		if c, ok := cur.vars[name]; ok {
			return c
		}
	}
	return nil
}

func (sc *scope) define(name string, c *cell) {
	sc.vars[name] = c
}

// execKind distinguishes statement/continuation items on a frame's stack.
type execKind uint8

const (
	execStmt execKind = iota
	execPopScope
	execLoop
	execRange
	execLabelExit
	execFallthrough
	execDeferRun
)

type execItem struct {
	kind  execKind
	stmt  coreir.Stmt
	label string

	// Loop state (execLoop).
	loopInitDone bool
	loopPostRun  bool

	// Range state (execRange).
	rangeInitDone bool
	rangeTarget   Value
	rangeIdx      int
	rangeLen      int
	rangeStrRunes []rune
	rangeByteIdx  []int
	rangeIsStr    bool
	rangeIsInt    bool
	rangeIsChan   bool
	rangeIsArrPtr bool

	// Fallthrough body (execFallthrough).
	fallBody []coreir.Stmt
}

// controlSignal represents break/continue/goto/fallthrough/return/panic unwinding.
type ctrlKind uint8

const (
	ctrlNone ctrlKind = iota
	ctrlReturn
	ctrlBreak
	ctrlContinue
	ctrlGoto
	ctrlFallthrough
	ctrlPanic
)

type frame struct {
	fn      *coreir.Func
	sc      *scope
	results []*cell // result cells (named or anonymous)
	env     map[string]*cell

	stack []execItem // top is last element (LIFO)

	defers []deferredCall

	returning   bool
	panicking   bool
	isDefer     bool
	deferParent *frame
	targetPanic *panicEntry

	// Control signal bubbling inside this frame.
	ctrl      ctrlKind
	ctrlLabel string

	// Receiver for return values back into caller (if caller assigns them).
	onReturn func(vals []Value)
	// For top-level goroutine or defer completion cleanup.
	onExit func()

	// Memoized sub-expression results for replaying suspended statements.
	memo    []memoEntry
	memoPos int
}

type gStatus uint8

const (
	gRunnable gStatus = iota
	gBlockedChan
	gBlockedMutex
	gBlockedSelect
	gDone
)

type selectCase struct {
	idx  int
	comm *coreir.Stmt
	body []coreir.Stmt
	send bool
	ch   *chanObj
	val  Value
}

type goroutine struct {
	id     int
	vc     vectorClock
	frames []*frame
	status gStatus
	panics []*panicEntry

	// Direct rendezvous delivery (bypasses ch.buf so no third goroutine can steal it).
	hasPendingRecv bool
	pendingRecvVal Value
	pendingRecvOK  bool

	// Blocked operation metadata (re-attempted when runnable or woken).
	blockedStmt        *coreir.Stmt
	blockedSelectCases []selectCase
	blockedChan        *chanObj
	blockedSend        bool
	blockedVal         Value
	blockedMu          *mutexObj
}

func (g *goroutine) currentFrame() *frame {
	if len(g.frames) == 0 {
		return nil
	}
	return g.frames[len(g.frames)-1]
}

// resolveType follows TypeNamed aliases within prog.Types.
func resolveType(prog *coreir.Program, t coreir.Type) coreir.Type {
	seen := 0
	for t.Kind == coreir.TypeNamed && seen < 32 {
		next, ok := prog.Types[t.Sym]
		if !ok {
			break
		}
		t = next
		seen++
	}
	return t
}

func typesEqual(prog *coreir.Program, a, b coreir.Type) bool {
	if a.Kind == coreir.TypeNamed && b.Kind == coreir.TypeNamed {
		return a.Sym == b.Sym
	}
	ra := resolveType(prog, a)
	rb := resolveType(prog, b)
	if a.Kind == coreir.TypeNamed && b.Kind != coreir.TypeNamed {
		return false
	}
	if b.Kind == coreir.TypeNamed && a.Kind != coreir.TypeNamed {
		return false
	}
	if ra.Kind != rb.Kind {
		return false
	}
	switch ra.Kind {
	case coreir.TypePtr, coreir.TypeSlice:
		if ra.Elem == nil || rb.Elem == nil {
			return ra.Elem == rb.Elem
		}
		return typesEqual(prog, *ra.Elem, *rb.Elem)
	case coreir.TypeArray:
		if ra.Len != rb.Len || ra.Elem == nil || rb.Elem == nil {
			return false
		}
		return typesEqual(prog, *ra.Elem, *rb.Elem)
	case coreir.TypeChan:
		if ra.ChanDir != rb.ChanDir || ra.Elem == nil || rb.Elem == nil {
			return false
		}
		return typesEqual(prog, *ra.Elem, *rb.Elem)
	case coreir.TypeUintptr:
		return ra.Bits == rb.Bits
	case coreir.TypeStruct:
		if len(ra.Fields) != len(rb.Fields) {
			return false
		}
		for i := range ra.Fields {
			if ra.Fields[i].Name != rb.Fields[i].Name || !typesEqual(prog, ra.Fields[i].Type, rb.Fields[i].Type) {
				return false
			}
		}
		return true
	case coreir.TypeInterface:
		return len(ra.Methods) == len(rb.Methods)
	default:
		return true
	}
}

func intTypeBits(prog *coreir.Program, t coreir.Type) (width int, signed bool) {
	rt := resolveType(prog, t)
	switch rt.Kind {
	case coreir.TypeInt8:
		return 8, true
	case coreir.TypeInt16:
		return 16, true
	case coreir.TypeInt32:
		return 32, true
	case coreir.TypeInt64:
		return 64, true
	case coreir.TypeUint8:
		return 8, false
	case coreir.TypeUint16:
		return 16, false
	case coreir.TypeUint32:
		return 32, false
	case coreir.TypeUint64:
		return 64, false
	case coreir.TypeUintptr:
		if rt.Bits == 32 || rt.Bits == 64 {
			return rt.Bits, false
		}
		if prog != nil && prog.PtrSize == 4 {
			return 32, false
		}
		return 64, false
	default:
		if rt.Bits > 0 {
			return rt.Bits, rt.Signed
		}
		if prog != nil && prog.PtrSize == 4 {
			return 32, true
		}
		return 64, true
	}
}

func makeIntWithType(prog *coreir.Program, t coreir.Type, u uint64) Value {
	w, s := intTypeBits(prog, t)
	return Value{
		Kind:   ValInt,
		Type:   t,
		Uint:   maskBits(u, w),
		Bits:   w,
		Signed: s,
	}
}

// typeName returns a stable symbol prefix for method lookup on concrete type t.
func typeNameForMethod(t coreir.Type) string {
	switch t.Kind {
	case coreir.TypeNamed:
		return t.Sym
	case coreir.TypePtr:
		if t.Elem != nil {
			return "(*" + typeNameForMethod(*t.Elem) + ")"
		}
	}
	return t.String()
}

func joinPrint(vals []Value, sep string, trailingNewline bool) string {
	var b strings.Builder
	for i, v := range vals {
		if i > 0 {
			b.WriteString(sep)
		}
		b.WriteString(v.formatPrint())
	}
	if trailingNewline {
		b.WriteByte('\n')
	}
	return b.String()
}
