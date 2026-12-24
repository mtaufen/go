// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package interp

import (
	"cmd/verify/internal/coreir"
	"errors"
	"fmt"
	"math/big"
	"math/rand"
	"sort"
	"strings"
)

var (
	errSuspend = errors.New("suspend")
	errRace    = errors.New("race")
)

type memoEntry struct {
	vals []Value
	cell *cell
	done bool
}

type interp struct {
	prog *coreir.Program
	cfg  Config
	rng  *rand.Rand

	nextID uint64
	nextG  int

	globals map[string]*cell
	gors    []*goroutine
	trace   []Event
	steps   int

	result *Result
}

// Run executes entrySym in prog starting with args and returns the termination
// outcome, return values, panic string (if any), event trace, and step count.
func Run(prog *coreir.Program, entrySym string, args []Value, cfg Config) (Result, error) {
	if prog == nil {
		return Result{}, fmt.Errorf("interp: nil program")
	}
	if prog.PtrSize != 4 && prog.PtrSize != 8 {
		return Result{}, fmt.Errorf("interp: invalid PtrSize %d (want 4 or 8)", prog.PtrSize)
	}
	entry, ok := prog.Funcs[entrySym]
	if !ok {
		return Result{}, fmt.Errorf("interp: entry function %q not found", entrySym)
	}
	if cfg.MaxSteps <= 0 {
		cfg.MaxSteps = 100000
	}

	in := &interp{
		prog:    prog,
		cfg:     cfg,
		rng:     rand.New(rand.NewSource(cfg.Seed)),
		nextID:  1,
		nextG:   1,
		globals: make(map[string]*cell, len(prog.Globals)),
	}

	// Allocate all package globals zero-initialized first so init expressions
	// can reference them regardless of declaration order.
	globalSyms := make([]string, 0, len(prog.Globals))
	for sym := range prog.Globals {
		globalSyms = append(globalSyms, sym)
	}
	sort.Strings(globalSyms)
	for _, sym := range globalSyms {
		g := prog.Globals[sym]
		c := in.newCell(g.Type, g.Name)
		if g.IsConst && g.ConstVal != nil {
			c.val = in.evalLit(g.ConstVal, g.Type)
		}
		in.globals[sym] = c
	}

	mainG := in.newGoroutine(nil)
	// Evaluate global Init expressions synchronously on mainG before init/entry.
	for _, sym := range globalSyms {
		g := prog.Globals[sym]
		if g.IsConst || g.Init == nil {
			continue
		}
		c := in.globals[sym]
		initFunc := &coreir.Func{
			Sym:  "<global-init:" + sym + ">",
			Name: sym,
			Body: []coreir.Stmt{
				{
					Kind: coreir.StmtAssign,
					Lhs:  []coreir.Expr{{Kind: coreir.ExprIdent, Name: g.Name, Sym: g.Sym, Type: g.Type, Class: "PEXTERN"}},
					Rhs:  []coreir.Expr{*g.Init},
				},
			},
		}
		fr := in.makeFrame(initFunc, nil, nil, nil)
		mainG.frames = append(mainG.frames, fr)
		if err := in.runUntilFrameDone(mainG); err != nil {
			return *in.result, nil
		}
		mainG.status = gRunnable
		_ = c
	}

	// If entering main.main, run main.init (and main.init.0, ...) if present.
	if entrySym == "main.main" {
		var initSyms []string
		for sym := range prog.Funcs {
			if sym == "main.init" || strings.HasPrefix(sym, "main.init.") {
				initSyms = append(initSyms, sym)
			}
		}
		sort.Strings(initSyms)
		for _, isym := range initSyms {
			ifn := prog.Funcs[isym]
			fr := in.makeFrame(ifn, nil, nil, nil)
			mainG.frames = append(mainG.frames, fr)
			if err := in.runUntilFrameDone(mainG); err != nil {
				return *in.result, nil
			}
			mainG.status = gRunnable
		}
	}

	var retVals []Value
	entryFrame := in.makeFrame(entry, args, nil, func(vals []Value) {
		retVals = vals
	})
	entryFrame.onExit = func() {
		if len(mainG.panics) > 0 {
			p := mainG.panics[len(mainG.panics)-1]
			in.finish(OutcomePanic, nil, p.val.panicString())
		} else {
			in.finish(OutcomeReturn, retVals, "")
		}
	}
	mainG.status = gRunnable
	mainG.frames = append(mainG.frames, entryFrame)

	for in.result == nil {
		if in.steps >= in.cfg.MaxSteps {
			in.finish(OutcomeStepLimit, nil, "")
			break
		}
		in.wakeBlocked()
		runnable := in.runnableGoroutines()
		if len(runnable) == 0 {
			in.finish(OutcomeDeadlock, nil, "")
			break
		}
		g := runnable[in.rng.Intn(len(runnable))]
		in.steps++
		if err := in.stepGoroutine(g); err != nil && !errors.Is(err, errSuspend) {
			if in.result == nil {
				return Result{}, err
			}
			break
		}
	}

	in.result.Steps = in.steps
	in.result.Trace = in.trace
	return *in.result, nil
}

func (in *interp) runUntilFrameDone(g *goroutine) error {
	for len(g.frames) > 0 && in.result == nil {
		if in.steps >= in.cfg.MaxSteps {
			in.finish(OutcomeStepLimit, nil, "")
			return errSuspend
		}
		in.steps++
		err := in.stepGoroutine(g)
		if err != nil && !errors.Is(err, errSuspend) {
			return err
		}
		if g.status != gRunnable && len(g.frames) > 0 && in.result == nil {
			in.finish(OutcomeDeadlock, nil, "")
			return errSuspend
		}
	}
	return nil
}

func (in *interp) finish(kind OutcomeKind, rets []Value, panicVal string) {
	if in.result != nil {
		return
	}
	in.result = &Result{
		Kind:     kind,
		Returns:  rets,
		PanicVal: panicVal,
	}
}

func (in *interp) allocID() uint64 {
	id := in.nextID
	in.nextID++
	return id
}

func (in *interp) record(kind EventKind, gid int, text string) {
	in.trace = append(in.trace, Event{Kind: kind, GID: gid, Text: text})
}

func (in *interp) newGoroutine(parent *goroutine) *goroutine {
	gid := in.nextG
	in.nextG++
	var vc vectorClock
	if parent != nil {
		vc = parent.vc.clone()
		vc[gid] = 1
		parent.vc.inc(parent.id)
	} else {
		vc = newVC(gid)
	}
	g := &goroutine{
		id:     gid,
		vc:     vc,
		status: gRunnable,
	}
	in.gors = append(in.gors, g)
	return g
}

func (in *interp) runnableGoroutines() []*goroutine {
	var out []*goroutine
	for _, g := range in.gors {
		if g.status == gRunnable && len(g.frames) > 0 {
			out = append(out, g)
		}
	}
	return out
}

func (in *interp) wakeBlocked() {
	for _, g := range in.gors {
		switch g.status {
		case gBlockedMutex:
			if g.blockedMu != nil && !g.blockedMu.locked {
				g.status = gRunnable
			}
		case gBlockedChan:
			if g.blockedChan == nil {
				// Nil-channel send/receive blocks forever and must deadlock if no
				// other goroutine can make progress.
				continue
			}
			ch := g.blockedChan
			if g.blockedSend {
				if ch.closed || (ch.cap > 0 && len(ch.buf) < ch.cap) || in.hasWaitingRecv(ch, g) {
					g.status = gRunnable
				}
			} else {
				if ch.closed || len(ch.buf) > 0 || in.hasWaitingSend(ch, g) {
					g.status = gRunnable
				}
			}
		case gBlockedSelect:
			if len(g.blockedSelectCases) > 0 && in.selectCasesHaveReady(g, g.blockedSelectCases) {
				g.status = gRunnable
			}
		}
	}
}

func (in *interp) hasWaitingRecv(ch *chanObj, self *goroutine) bool {
	for _, other := range in.gors {
		if other == self || other.status == gDone {
			continue
		}
		if other.status == gBlockedChan && !other.blockedSend && other.blockedChan == ch {
			return true
		}
		if other.status == gBlockedSelect {
			for _, sc := range other.blockedSelectCases {
				if sc.comm != nil && !sc.send && sc.ch == ch {
					return true
				}
			}
		}
	}
	return false
}

func (in *interp) hasWaitingSend(ch *chanObj, self *goroutine) bool {
	for _, other := range in.gors {
		if other == self || other.status == gDone {
			continue
		}
		if other.status == gBlockedChan && other.blockedSend && other.blockedChan == ch {
			return true
		}
		if other.status == gBlockedSelect {
			for _, sc := range other.blockedSelectCases {
				if sc.comm != nil && sc.send && sc.ch == ch {
					return true
				}
			}
		}
	}
	return false
}

func (in *interp) selectCasesHaveReady(g *goroutine, cases []selectCase) bool {
	for _, sc := range cases {
		if sc.comm == nil {
			return true
		}
		if sc.ch == nil {
			continue
		}
		if sc.send {
			if sc.ch.closed || (sc.ch.cap > 0 && len(sc.ch.buf) < sc.ch.cap) || in.hasWaitingRecv(sc.ch, g) {
				return true
			}
		} else {
			if sc.ch.closed || len(sc.ch.buf) > 0 || in.hasWaitingSend(sc.ch, g) {
				return true
			}
		}
	}
	return false
}

func extractRecvExpr(comm *coreir.Stmt) *coreir.Expr {
	if comm == nil {
		return nil
	}
	switch comm.Kind {
	case coreir.StmtExpr:
		if comm.Expr != nil && comm.Expr.Kind == coreir.ExprRecv {
			return comm.Expr
		}
	case coreir.StmtAssign:
		if len(comm.Rhs) == 1 && comm.Rhs[0].Kind == coreir.ExprRecv {
			return &comm.Rhs[0]
		}
	}
	return nil
}

// Memory & race detection helpers.

func (in *interp) newCell(t coreir.Type, name string) *cell {
	c := &cell{
		id:   in.allocID(),
		typ:  t,
		name: name,
	}
	c.val = in.zeroValue(t)
	return c
}

func (in *interp) zeroValue(t coreir.Type) Value {
	rt := resolveType(in.prog, t)
	switch rt.Kind {
	case coreir.TypeBool:
		return Value{Kind: ValBool, Type: t, Bool: false}
	case coreir.TypeInt8, coreir.TypeInt16, coreir.TypeInt32, coreir.TypeInt64,
		coreir.TypeUint8, coreir.TypeUint16, coreir.TypeUint32, coreir.TypeUint64, coreir.TypeUintptr:
		return makeIntWithType(in.prog, t, 0)
	case coreir.TypeString:
		return Value{Kind: ValString, Type: t, Str: ""}
	case coreir.TypePtr:
		return Value{Kind: ValPtr, Type: t, Ptr: nil}
	case coreir.TypeStruct:
		obj := &structObj{typ: t, fields: make([]*cell, len(rt.Fields))}
		for i, f := range rt.Fields {
			obj.fields[i] = in.newCell(f.Type, f.Name)
		}
		return Value{Kind: ValStruct, Type: t, Struct: obj}
	case coreir.TypeArray:
		obj := &arrayObj{typ: t, elems: make([]*cell, rt.Len)}
		et := coreir.Type{}
		if rt.Elem != nil {
			et = *rt.Elem
		}
		for i := range obj.elems {
			obj.elems[i] = in.newCell(et, "")
		}
		return Value{Kind: ValArray, Type: t, Array: obj}
	case coreir.TypeSlice:
		return Value{Kind: ValSlice, Type: t, Slice: &sliceVal{}}
	case coreir.TypeFunc:
		return Value{Kind: ValFunc, Type: t, Func: nil}
	case coreir.TypeInterface:
		return Value{Kind: ValInterface, Type: t, Iface: &ifaceVal{typ: t, isNil: true}}
	case coreir.TypeChan:
		return Value{Kind: ValChan, Type: t, Chan: nil}
	case coreir.TypeMutex:
		return Value{Kind: ValMutex, Type: t, Mutex: &mutexObj{id: in.allocID(), owner: -1}}
	default:
		return Value{Kind: ValInvalid, Type: t}
	}
}

func (in *interp) cloneValue(v Value, t coreir.Type) Value {
	if t.Kind == coreir.TypeInvalid {
		t = v.Type
	}
	switch v.Kind {
	case ValStruct:
		if v.Struct == nil {
			return in.zeroValue(t)
		}
		rt := resolveType(in.prog, v.Struct.typ)
		obj := &structObj{typ: t, fields: make([]*cell, len(v.Struct.fields))}
		for i, fc := range v.Struct.fields {
			var ft coreir.Type
			if i < len(rt.Fields) {
				ft = rt.Fields[i].Type
			} else {
				ft = fc.typ
			}
			nc := in.newCell(ft, fc.name)
			nc.val = in.cloneValue(fc.val, ft)
			obj.fields[i] = nc
		}
		return Value{Kind: ValStruct, Type: t, Struct: obj}
	case ValArray:
		if v.Array == nil {
			return in.zeroValue(t)
		}
		obj := &arrayObj{typ: t, elems: make([]*cell, len(v.Array.elems))}
		for i, ec := range v.Array.elems {
			nc := in.newCell(ec.typ, "")
			nc.val = in.cloneValue(ec.val, ec.typ)
			obj.elems[i] = nc
		}
		return Value{Kind: ValArray, Type: t, Array: obj}
	case ValSlice:
		if v.Slice == nil {
			return Value{Kind: ValSlice, Type: t, Slice: &sliceVal{}}
		}
		sv := *v.Slice
		return Value{Kind: ValSlice, Type: t, Slice: &sv}
	case ValInterface:
		if v.Iface == nil {
			return Value{Kind: ValInterface, Type: t, Iface: &ifaceVal{typ: t, isNil: true}}
		}
		iv := *v.Iface
		iv.typ = t
		if !iv.isNil {
			iv.concrete = in.cloneValue(iv.concrete, iv.dynType)
		}
		return Value{Kind: ValInterface, Type: t, Iface: &iv}
	case ValFunc:
		if v.Func == nil {
			return Value{Kind: ValFunc, Type: t, Func: nil}
		}
		return Value{Kind: ValFunc, Type: t, Func: v.Func}
	default:
		cp := v
		if t.Kind != coreir.TypeInvalid {
			cp.Type = t
		}
		return cp
	}
}

func (in *interp) checkRead(g *goroutine, c *cell) error {
	if !in.cfg.CheckRaces || c == nil {
		return nil
	}
	// Conflict with non-atomic write?
	for wgid, wclk := range c.writes {
		if wgid != g.id && wclk > g.vc.get(wgid) {
			in.record(EventRace, g.id, fmt.Sprintf("read-write race on cell %d (%s)", c.id, c.name))
			in.finish(OutcomeUBRace, nil, "")
			return errRace
		}
	}
	// Conflict with atomic write?
	for wgid, wclk := range c.atomicWrites {
		if wgid != g.id && wclk > g.vc.get(wgid) {
			in.record(EventRace, g.id, fmt.Sprintf("read-atomic-write race on cell %d (%s)", c.id, c.name))
			in.finish(OutcomeUBRace, nil, "")
			return errRace
		}
	}
	if c.reads == nil {
		c.reads = make(map[int]uint64)
	}
	c.reads[g.id] = g.vc.get(g.id)
	return nil
}

func (in *interp) checkWrite(g *goroutine, c *cell) error {
	if !in.cfg.CheckRaces || c == nil {
		return nil
	}
	for wgid, wclk := range c.writes {
		if wgid != g.id && wclk > g.vc.get(wgid) {
			in.record(EventRace, g.id, fmt.Sprintf("write-write race on cell %d (%s)", c.id, c.name))
			in.finish(OutcomeUBRace, nil, "")
			return errRace
		}
	}
	for rgid, rclk := range c.reads {
		if rgid != g.id && rclk > g.vc.get(rgid) {
			in.record(EventRace, g.id, fmt.Sprintf("write-read race on cell %d (%s)", c.id, c.name))
			in.finish(OutcomeUBRace, nil, "")
			return errRace
		}
	}
	for wgid, wclk := range c.atomicWrites {
		if wgid != g.id && wclk > g.vc.get(wgid) {
			in.record(EventRace, g.id, fmt.Sprintf("write-atomic-write race on cell %d (%s)", c.id, c.name))
			in.finish(OutcomeUBRace, nil, "")
			return errRace
		}
	}
	for rgid, rclk := range c.atomicReads {
		if rgid != g.id && rclk > g.vc.get(rgid) {
			in.record(EventRace, g.id, fmt.Sprintf("write-atomic-read race on cell %d (%s)", c.id, c.name))
			in.finish(OutcomeUBRace, nil, "")
			return errRace
		}
	}
	if c.writes == nil {
		c.writes = make(map[int]uint64)
	}
	c.writes[g.id] = g.vc.get(g.id)
	return nil
}

func (in *interp) checkReadRecursive(g *goroutine, c *cell) error {
	if err := in.checkRead(g, c); err != nil {
		return err
	}
	if !in.cfg.CheckRaces || c == nil {
		return nil
	}
	switch c.val.Kind {
	case ValStruct:
		if c.val.Struct != nil {
			for _, fc := range c.val.Struct.fields {
				if err := in.checkReadRecursive(g, fc); err != nil {
					return err
				}
			}
		}
	case ValArray:
		if c.val.Array != nil {
			for _, ec := range c.val.Array.elems {
				if err := in.checkReadRecursive(g, ec); err != nil {
					return err
				}
			}
		}
	}
	return nil
}

func (in *interp) readCell(g *goroutine, c *cell) (Value, error) {
	if err := in.checkReadRecursive(g, c); err != nil {
		return Value{}, err
	}
	return in.cloneValue(c.val, c.typ), nil
}

func (in *interp) writeCell(g *goroutine, c *cell, v Value) error {
	if err := in.checkWrite(g, c); err != nil {
		return err
	}
	// Preserve existing field/element cells when overwriting structs or arrays
	// so pointers taken via &s.f / &a[i] remain aliased and race detection
	// catches concurrent *p = x vs s = s2.
	if c.val.Kind == ValStruct && c.val.Struct != nil && v.Kind == ValStruct && v.Struct != nil &&
		len(c.val.Struct.fields) == len(v.Struct.fields) {
		for i, fc := range c.val.Struct.fields {
			if err := in.writeCell(g, fc, v.Struct.fields[i].val); err != nil {
				return err
			}
		}
		return nil
	}
	if c.val.Kind == ValArray && c.val.Array != nil && v.Kind == ValArray && v.Array != nil &&
		len(c.val.Array.elems) == len(v.Array.elems) {
		for i, ec := range c.val.Array.elems {
			if err := in.writeCell(g, ec, v.Array.elems[i].val); err != nil {
				return err
			}
		}
		return nil
	}
	c.val = in.coerceValue(v, c.typ)
	return nil
}

func (in *interp) atomicRead(g *goroutine, c *cell) (Value, error) {
	if in.cfg.CheckRaces {
		for wgid, wclk := range c.writes {
			if wgid != g.id && wclk > g.vc.get(wgid) {
				in.record(EventRace, g.id, fmt.Sprintf("atomic-read/write race on cell %d (%s)", c.id, c.name))
				in.finish(OutcomeUBRace, nil, "")
				return Value{}, errRace
			}
		}
	}
	if c.hasAtomic {
		g.vc.join(c.atomicWriteVC)
	}
	if c.atomicReads == nil {
		c.atomicReads = make(map[int]uint64)
	}
	c.atomicReads[g.id] = g.vc.get(g.id)
	g.vc.inc(g.id)
	return in.cloneValue(c.val, c.typ), nil
}

func (in *interp) atomicWrite(g *goroutine, c *cell, v Value) error {
	if in.cfg.CheckRaces {
		for wgid, wclk := range c.writes {
			if wgid != g.id && wclk > g.vc.get(wgid) {
				in.record(EventRace, g.id, fmt.Sprintf("atomic-write/write race on cell %d (%s)", c.id, c.name))
				in.finish(OutcomeUBRace, nil, "")
				return errRace
			}
		}
		for rgid, rclk := range c.reads {
			if rgid != g.id && rclk > g.vc.get(rgid) {
				in.record(EventRace, g.id, fmt.Sprintf("atomic-write/read race on cell %d (%s)", c.id, c.name))
				in.finish(OutcomeUBRace, nil, "")
				return errRace
			}
		}
	}
	c.val = in.coerceValue(v, c.typ)
	// Plain atomic.Store must NOT join c.atomicWriteVC; only loads and RMWs
	// (via atomicRead) observe prior atomic writes and acquire their VC.
	c.atomicWriteVC = g.vc.clone()
	c.hasAtomic = true
	if c.atomicWrites == nil {
		c.atomicWrites = make(map[int]uint64)
	}
	c.atomicWrites[g.id] = g.vc.get(g.id)
	g.vc.inc(g.id)
	return nil
}

// Frame management.

func (in *interp) makeFrame(fn *coreir.Func, args []Value, env map[string]*cell, onReturn func([]Value)) *frame {
	sc := &scope{vars: make(map[string]*cell)}
	fr := &frame{
		fn:       fn,
		sc:       sc,
		env:      env,
		onReturn: onReturn,
	}

	// Capture variables from closure environment.
	for name, c := range env {
		sc.define(name, c)
	}

	// Parameters. verifyir/dump.go omits method receivers from Func.Params, so
	// when a method receives an extra leading argument prefer the explicit
	// RecvName and fall back to inferMethodRecvName only when it is empty.
	paramArgs := args
	if fn.IsMethod && len(args) == len(fn.Params)+1 {
		recvType := coreir.Type{Kind: coreir.TypeNamed, Sym: fn.Recv}
		if strings.HasPrefix(fn.Recv, "*") {
			elem := coreir.Type{Kind: coreir.TypeNamed, Sym: strings.TrimPrefix(fn.Recv, "*")}
			recvType = coreir.Type{Kind: coreir.TypePtr, Elem: &elem}
		}
		recvName := fn.RecvName
		if recvName == "" {
			recvName = inferMethodRecvName(fn)
		}
		if recvName != "" && recvName != "_" {
			c := in.newCell(recvType, recvName)
			c.val = in.cloneValue(args[0], args[0].Type)
			sc.define(recvName, c)
		}
		paramArgs = args[1:]
	}
	for i, p := range fn.Params {
		c := in.newCell(p.Type, p.Name)
		if i < len(paramArgs) {
			c.val = in.coerceValue(paramArgs[i], p.Type)
		}
		if p.Name != "" && p.Name != "_" {
			sc.define(p.Name, c)
		}
	}

	// Named/anonymous result cells.
	for _, r := range fn.Results {
		c := in.newCell(r.Type, r.Name)
		fr.results = append(fr.results, c)
		if r.Name != "" && r.Name != "_" {
			sc.define(r.Name, c)
		}
	}

	// Pre-allocate locals listed in fn.Locals? Avoid shadowing params/results/closures;
	// declare on demand if missing. Keep a fallback map for compiler temps (.autotmp_*).
	for _, loc := range fn.Locals {
		if loc.Name == "" || loc.Name == "_" {
			continue
		}
		if _, exists := sc.vars[loc.Name]; !exists {
			c := in.newCell(loc.Type, loc.Name)
			sc.define(loc.Name, c)
		}
	}

	// Push function body statements in reverse order onto stack.
	fr.pushStmts(fn.Body)
	return fr
}

func (f *frame) pushStmts(stmts []coreir.Stmt) {
	for i := len(stmts) - 1; i >= 0; i-- {
		f.stack = append(f.stack, execItem{kind: execStmt, stmt: stmts[i]})
	}
}

func (f *frame) pushScope() {
	f.sc = &scope{parent: f.sc, vars: make(map[string]*cell)}
	f.stack = append(f.stack, execItem{kind: execPopScope})
}

func (f *frame) clearMemo() {
	f.memo = nil
	f.memoPos = 0
}

// Re-declare frame with memo fields. Wait: let's add memo fields to state.go
// or embed here cleanly. (We will add memo fields to frame in state.go.)

func (in *interp) lookupCell(fr *frame, name, sym, class string) *cell {
	if name == "" || name == "_" {
		return nil
	}
	if class == "PEXTERN" {
		if c, ok := in.globals[sym]; ok {
			return c
		}
	}
	if c := fr.sc.lookup(name); c != nil {
		return c
	}
	if fr.env != nil {
		if c, ok := fr.env[name]; ok {
			return c
		}
	}
	if sym != "" {
		if c, ok := in.globals[sym]; ok {
			return c
		}
	}
	if c, ok := in.globals[name]; ok {
		return c
	}
	return nil
}

// Small-step execution of one goroutine.

func (in *interp) stepGoroutine(g *goroutine) error {
	fr := g.currentFrame()
	if fr == nil {
		g.status = gDone
		return nil
	}

	// Handle unwinding / returning (runs LIFO defers before popping frame).
	if fr.panicking || fr.returning {
		if len(fr.defers) > 0 {
			d := fr.defers[len(fr.defers)-1]
			fr.defers = fr.defers[:len(fr.defers)-1]
			var tp *panicEntry
			if fr.panicking && len(g.panics) > 0 {
				tp = g.panics[len(g.panics)-1]
			}
			in.record(EventDefer, g.id, "run defer")
			if d.fn.Func != nil && strings.HasPrefix(d.fn.Func.sym, "<builtin:") && strings.HasSuffix(d.fn.Func.sym, ">") {
				name := strings.TrimSuffix(strings.TrimPrefix(d.fn.Func.sym, "<builtin:"), ">")
				synth := &coreir.Func{
					Sym:  d.fn.Func.sym,
					Name: name,
					Body: []coreir.Stmt{},
				}
				df := in.makeFrame(synth, nil, nil, nil)
				df.isDefer = true
				df.deferParent = fr
				df.targetPanic = tp
				g.frames = append(g.frames, df)
				in.execBuiltinDirect(g, df, name, d.args)
				return nil
			}
			df, err := in.pushCallFrame(g, d.fn, d.args, nil)
			if err != nil {
				return err
			}
			df.isDefer = true
			df.deferParent = fr
			df.targetPanic = tp
			return nil
		}

		// No more defers in this frame. Pop it!
		g.frames = g.frames[:len(g.frames)-1]
		if fr.isDefer && fr.targetPanic != nil && fr.targetPanic.recovered {
			// If this defer recovered the top panic, pop it and stop parent unwinding.
			if len(g.panics) > 0 && g.panics[len(g.panics)-1] == fr.targetPanic {
				g.panics = g.panics[:len(g.panics)-1]
			}
			if fr.deferParent != nil {
				fr.deferParent.panicking = false
				fr.deferParent.returning = true
			}
		}

		if fr.panicking {
			// If a deferred call exits with a new panic, remove the superseded
			// panic it was handling so only the replacement panic remains active.
			if fr.isDefer && fr.targetPanic != nil {
				for i := len(g.panics) - 1; i >= 0; i-- {
					if g.panics[i] == fr.targetPanic {
						g.panics = append(g.panics[:i], g.panics[i+1:]...)
						break
					}
				}
			}
			if len(g.frames) == 0 {
				// Unrecovered panic exits goroutine.
				if len(g.panics) > 0 {
					p := g.panics[len(g.panics)-1]
					in.finish(OutcomePanic, nil, p.val.panicString())
				} else {
					in.finish(OutcomePanic, nil, "panic")
				}
				g.status = gDone
				return errSuspend
			}
			caller := g.currentFrame()
			caller.panicking = true
			caller.clearMemo()
			return nil
		}

		// Normal return: collect final values from result cells (which defers may have mutated).
		rets := make([]Value, len(fr.results))
		for i, rc := range fr.results {
			rets[i] = in.cloneValue(rc.val, rc.typ)
		}
		if fr.onReturn != nil {
			fr.onReturn(rets)
		}
		if fr.onExit != nil {
			fr.onExit()
		}
		if len(g.frames) == 0 {
			g.status = gDone
		}
		return nil
	}

	// If no statements remain, return normally (running any deferred calls).
	if len(fr.stack) == 0 {
		fr.returning = true
		return nil
	}

	// Handle active control signal bubbling inside this frame.
	if fr.ctrl != ctrlNone {
		return in.propagateCtrl(g, fr)
	}

	// Peek top item; pop it only after it completes without suspending.
	top := &fr.stack[len(fr.stack)-1]
	switch top.kind {
	case execPopScope:
		fr.stack = fr.stack[:len(fr.stack)-1]
		if fr.sc.parent != nil {
			fr.sc = fr.sc.parent
		}
		return nil
	case execLabelExit:
		fr.stack = fr.stack[:len(fr.stack)-1]
		return nil
	case execFallthrough:
		body := top.fallBody
		fr.stack = fr.stack[:len(fr.stack)-1]
		fr.pushStmts(body)
		return nil
	case execLoop:
		return in.stepLoop(g, fr)
	case execRange:
		return in.stepRange(g, fr)
	case execStmt:
		stmt := top.stmt
		fr.memoPos = 0
		err := in.execStmt(g, fr, stmt)
		if errors.Is(err, errSuspend) {
			return err
		}
		if err != nil {
			return err
		}
		// Only pop if execStmt didn't push new items on top of this stmt.
		// To handle StmtBlock/StmtIf/etc. cleanly, execStmt marks replaced.
		fr.clearMemo()
		return nil
	default:
		fr.stack = fr.stack[:len(fr.stack)-1]
		return nil
	}
}

func (in *interp) propagateCtrl(g *goroutine, fr *frame) error {
	switch fr.ctrl {
	case ctrlReturn:
		fr.ctrl = ctrlNone
		fr.ctrlLabel = ""
		fr.stack = nil
		fr.returning = true
		return nil
	case ctrlPanic:
		fr.ctrl = ctrlNone
		fr.ctrlLabel = ""
		fr.stack = nil
		fr.panicking = true
		return nil
	case ctrlBreak:
		for len(fr.stack) > 0 {
			top := fr.stack[len(fr.stack)-1]
			fr.stack = fr.stack[:len(fr.stack)-1]
			if top.kind == execPopScope && fr.sc.parent != nil {
				fr.sc = fr.sc.parent
			}
			if top.kind == execLoop || top.kind == execRange || top.kind == execLabelExit {
				if fr.ctrlLabel == "" || top.label == fr.ctrlLabel {
					fr.ctrl = ctrlNone
					fr.ctrlLabel = ""
					return nil
				}
			}
		}
		fr.ctrl = ctrlNone
		return nil
	case ctrlContinue:
		for len(fr.stack) > 0 {
			top := fr.stack[len(fr.stack)-1]
			if top.kind == execLoop || top.kind == execRange {
				if fr.ctrlLabel == "" || top.label == fr.ctrlLabel {
					fr.ctrl = ctrlNone
					fr.ctrlLabel = ""
					if top.kind == execLoop {
						fr.stack[len(fr.stack)-1].loopPostRun = true
					}
					return nil
				}
			}
			fr.stack = fr.stack[:len(fr.stack)-1]
			if top.kind == execPopScope && fr.sc.parent != nil {
				fr.sc = fr.sc.parent
			}
		}
		fr.ctrl = ctrlNone
		return nil
	case ctrlGoto:
		label := fr.ctrlLabel
		fr.ctrl = ctrlNone
		fr.ctrlLabel = ""
		if target, ok := findLabelStmts(fr.fn.Body, label); ok {
			fr.stack = nil
			fr.pushStmts(target)
			return nil
		}
		return fmt.Errorf("interp: label %q not found in %s", label, fr.fn.Sym)
	case ctrlFallthrough:
		fr.ctrl = ctrlNone
		return nil
	}
	return nil
}

func findLabelStmts(stmts []coreir.Stmt, label string) ([]coreir.Stmt, bool) {
	for i, s := range stmts {
		if s.Kind == coreir.StmtLabel && s.Label == label {
			return stmts[i+1:], true
		}
		if len(s.Body) > 0 {
			if rest, ok := findLabelStmts(s.Body, label); ok {
				return append(rest, stmts[i+1:]...), true
			}
		}
		if len(s.Else) > 0 {
			if rest, ok := findLabelStmts(s.Else, label); ok {
				return append(rest, stmts[i+1:]...), true
			}
		}
		for _, c := range s.Cases {
			if rest, ok := findLabelStmts(c.Body, label); ok {
				return append(rest, stmts[i+1:]...), true
			}
		}
		for _, c := range s.CommCases {
			if rest, ok := findLabelStmts(c.Body, label); ok {
				return append(rest, stmts[i+1:]...), true
			}
		}
	}
	return nil, false
}

func (in *interp) popTopStmt(fr *frame) {
	if len(fr.stack) > 0 {
		fr.stack = fr.stack[:len(fr.stack)-1]
	}
}

func (in *interp) stepLoop(g *goroutine, fr *frame) error {
	idx := len(fr.stack) - 1
	lp := &fr.stack[idx]
	stmt := lp.stmt

	if !lp.loopInitDone {
		lp.loopInitDone = true
		if len(stmt.Init) > 0 {
			fr.pushStmts(stmt.Init)
			return nil
		}
	}
	if lp.loopPostRun {
		lp.loopPostRun = false
		if stmt.Post != nil {
			fr.stack = append(fr.stack, execItem{kind: execStmt, stmt: *stmt.Post})
			return nil
		}
	}
	if stmt.Cond != nil {
		fr.memoPos = 0
		cv, err := in.evalExpr(g, fr, *stmt.Cond)
		if err != nil {
			return err
		}
		fr.clearMemo()
		if !cv.Bool {
			fr.stack = fr.stack[:len(fr.stack)-1]
			return nil
		}
	}
	// Run body; when body finishes, run Post next.
	fr.stack[len(fr.stack)-1].loopPostRun = true
	fr.pushScope()
	fr.pushStmts(stmt.Body)
	return nil
}

func (in *interp) stepRange(g *goroutine, fr *frame) error {
	idx := len(fr.stack) - 1
	rg := &fr.stack[idx]
	stmt := rg.stmt

	if !rg.rangeInitDone {
		fr.memoPos = 0
		target, err := in.evalExpr(g, fr, *stmt.X)
		if err != nil {
			return err
		}
		fr.clearMemo()
		rg.rangeInitDone = true
		rg.rangeTarget = target
		switch target.Kind {
		case ValSlice:
			if target.Slice != nil {
				rg.rangeLen = target.Slice.len
			}
		case ValArray:
			if target.Array != nil {
				rg.rangeLen = len(target.Array.elems)
			}
		case ValPtr:
			if target.Ptr != nil && target.Ptr.val.Kind == ValArray && target.Ptr.val.Array != nil {
				rg.rangeIsArrPtr = true
				rg.rangeTarget = target.Ptr.val
				rg.rangeLen = len(target.Ptr.val.Array.elems)
			}
		case ValString:
			rg.rangeIsStr = true
			for bi, r := range target.Str {
				rg.rangeByteIdx = append(rg.rangeByteIdx, bi)
				rg.rangeStrRunes = append(rg.rangeStrRunes, r)
			}
			rg.rangeLen = len(rg.rangeStrRunes)
		case ValInt:
			rg.rangeIsInt = true
			if target.Signed {
				n := target.asSigned()
				if n > 0 {
					rg.rangeLen = int(n)
				}
			} else {
				rg.rangeLen = int(target.asUnsigned())
			}
		case ValChan:
			rg.rangeIsChan = true
		}
	}

	if rg.rangeIsChan {
		ch := rg.rangeTarget.Chan
		if ch == nil {
			g.status = gBlockedChan
			g.blockedChan = nil
			return errSuspend
		}
		var val Value
		var ok bool
		var err error
		if g.hasPendingRecv {
			val = g.pendingRecvVal
			ok = g.pendingRecvOK
			g.hasPendingRecv = false
			g.pendingRecvVal = Value{}
			g.pendingRecvOK = false
			in.record(EventRecv, g.id, fmt.Sprintf("chan %d rendezvous", ch.id))
		} else {
			val, ok, err = in.tryChanRecv(g, ch)
			if err != nil {
				return err
			}
			if !ok {
				if ch.closed {
					fr.stack = fr.stack[:len(fr.stack)-1]
					return nil
				}
				g.status = gBlockedChan
				g.blockedChan = ch
				g.blockedSend = false
				return errSuspend
			}
		}
		if stmt.Key != nil && stmt.Key.Name != "_" {
			if err := in.assignRangeVar(g, fr, *stmt.Key, val, stmt.Def); err != nil {
				return err
			}
		}
		fr.pushScope()
		fr.pushStmts(stmt.Body)
		return nil
	}

	if rg.rangeIdx >= rg.rangeLen {
		fr.stack = fr.stack[:len(fr.stack)-1]
		return nil
	}

	i := rg.rangeIdx
	rg.rangeIdx++

	var kVal, vVal Value
	if rg.rangeIsStr {
		kVal = IntValue(int64(rg.rangeByteIdx[i]), in.prog.PtrSize*8)
		vVal = IntValue(int64(rg.rangeStrRunes[i]), 32)
	} else if rg.rangeIsInt {
		kVal = makeIntWithType(in.prog, rg.rangeTarget.Type, uint64(i))
	} else if rg.rangeTarget.Kind == ValSlice {
		kVal = IntValue(int64(i), in.prog.PtrSize*8)
		if stmt.Value != nil {
			elem := rg.rangeTarget.Slice.buf.elems[rg.rangeTarget.Slice.off+i]
			ev, err := in.readCell(g, elem)
			if err != nil {
				return err
			}
			vVal = ev
		}
	} else if rg.rangeTarget.Kind == ValArray {
		kVal = IntValue(int64(i), in.prog.PtrSize*8)
		if stmt.Value != nil {
			elem := rg.rangeTarget.Array.elems[i]
			ev, err := in.readCell(g, elem)
			if err != nil {
				return err
			}
			vVal = ev
		}
	}

	if stmt.Key != nil && stmt.Key.Name != "_" {
		if err := in.assignRangeVar(g, fr, *stmt.Key, kVal, stmt.Def); err != nil {
			return err
		}
	}
	if stmt.Value != nil && stmt.Value.Name != "_" {
		if err := in.assignRangeVar(g, fr, *stmt.Value, vVal, stmt.Def); err != nil {
			return err
		}
	}
	fr.pushScope()
	fr.pushStmts(stmt.Body)
	return nil
}

func (in *interp) assignRangeVar(g *goroutine, fr *frame, lhs coreir.Expr, v Value, def bool) error {
	if def && lhs.Kind == coreir.ExprIdent {
		c := in.newCell(lhs.Type, lhs.Name)
		fr.sc.define(lhs.Name, c)
		return in.writeCell(g, c, v)
	}
	c, err := in.evalAddr(g, fr, lhs)
	if err != nil {
		return err
	}
	return in.writeCell(g, c, v)
}

func (in *interp) raisePanic(g *goroutine, fr *frame, v Value) error {
	in.record(EventPanic, g.id, v.panicString())
	g.panics = append(g.panics, &panicEntry{val: v})
	fr.clearMemo()
	fr.panicking = true
	return errSuspend
}

func (in *interp) execStmt(g *goroutine, fr *frame, stmt coreir.Stmt) error {
	// Execute any statement Init nodes first (guarded by memo).
	if len(stmt.Init) > 0 {
		if fr.memoPos < len(fr.memo) && fr.memo[fr.memoPos].done {
			fr.memoPos++
		} else {
			// Replace stmt with Init + stmt without Init.
			noInit := stmt
			noInit.Init = nil
			in.popTopStmt(fr)
			if stmt.Kind == coreir.StmtFor || stmt.Kind == coreir.StmtRange || stmt.Kind == coreir.StmtIf || stmt.Kind == coreir.StmtSwitch {
				fr.pushScope()
			}
			fr.stack = append(fr.stack, execItem{kind: execStmt, stmt: noInit})
			fr.pushStmts(stmt.Init)
			return nil
		}
	}

	switch stmt.Kind {
	case coreir.StmtDecl:
		if stmt.Var != nil && stmt.Var.Name != "" && stmt.Var.Name != "_" {
			c := in.newCell(stmt.Var.Type, stmt.Var.Name)
			fr.sc.define(stmt.Var.Name, c)
		}
		in.popTopStmt(fr)
		return nil

	case coreir.StmtBlock:
		in.popTopStmt(fr)
		fr.pushScope()
		fr.pushStmts(stmt.Body)
		return nil

	case coreir.StmtIf:
		cond, err := in.evalExpr(g, fr, *stmt.Cond)
		if err != nil {
			return err
		}
		in.popTopStmt(fr)
		fr.pushScope()
		if cond.Bool {
			fr.pushStmts(stmt.Body)
		} else {
			fr.pushStmts(stmt.Else)
		}
		return nil

	case coreir.StmtFor:
		in.popTopStmt(fr)
		fr.stack = append(fr.stack, execItem{
			kind:  execLoop,
			stmt:  stmt,
			label: stmt.Label,
		})
		return nil

	case coreir.StmtRange:
		in.popTopStmt(fr)
		fr.stack = append(fr.stack, execItem{
			kind:  execRange,
			stmt:  stmt,
			label: stmt.Label,
		})
		return nil

	case coreir.StmtLabel:
		in.popTopStmt(fr)
		return nil

	case coreir.StmtBranch:
		in.popTopStmt(fr)
		switch stmt.Op {
		case "BREAK":
			fr.ctrl = ctrlBreak
			fr.ctrlLabel = stmt.Label
		case "CONTINUE":
			fr.ctrl = ctrlContinue
			fr.ctrlLabel = stmt.Label
		case "GOTO":
			fr.ctrl = ctrlGoto
			fr.ctrlLabel = stmt.Label
		case "FALL":
			fr.ctrl = ctrlFallthrough
		}
		return nil

	case coreir.StmtSwitch:
		return in.execSwitch(g, fr, stmt)

	case coreir.StmtSelect:
		return in.execSelect(g, fr, stmt)

	case coreir.StmtAssign:
		return in.execAssign(g, fr, stmt)

	case coreir.StmtAssignOp:
		return in.execAssignOp(g, fr, stmt)

	case coreir.StmtExpr:
		if stmt.Expr != nil {
			if _, err := in.evalExprMulti(g, fr, *stmt.Expr); err != nil {
				return err
			}
		}
		in.popTopStmt(fr)
		return nil

	case coreir.StmtReturn:
		var vals []Value
		if len(stmt.Results) == 1 {
			vs, err := in.evalExprMulti(g, fr, stmt.Results[0])
			if err != nil {
				return err
			}
			vals = vs
		} else if len(stmt.Results) > 1 {
			for _, re := range stmt.Results {
				v, err := in.evalExpr(g, fr, re)
				if err != nil {
					return err
				}
				vals = append(vals, v)
			}
		}
		if len(vals) > 0 {
			for i, rc := range fr.results {
				if i < len(vals) {
					if err := in.writeCell(g, rc, vals[i]); err != nil {
						return err
					}
				}
			}
		}
		in.popTopStmt(fr)
		fr.ctrl = ctrlReturn
		return nil

	case coreir.StmtSend:
		chVal, err := in.evalExpr(g, fr, *stmt.Chan)
		if err != nil {
			return err
		}
		val, err := in.evalExpr(g, fr, *stmt.Value)
		if err != nil {
			return err
		}
		if chVal.Chan == nil {
			g.status = gBlockedChan
			g.blockedChan = nil
			return errSuspend
		}
		if chVal.Chan.closed {
			return in.raisePanic(g, fr, StringValue("send on closed channel"))
		}
		if ok, err := in.tryChanSend(g, chVal.Chan, val); err != nil {
			return err
		} else if !ok {
			g.status = gBlockedChan
			g.blockedChan = chVal.Chan
			g.blockedSend = true
			g.blockedVal = val
			return errSuspend
		}
		in.popTopStmt(fr)
		return nil

	case coreir.StmtClose:
		chVal, err := in.evalExpr(g, fr, *stmt.Chan)
		if err != nil {
			return err
		}
		if chVal.Chan == nil {
			return in.raisePanic(g, fr, StringValue("close of nil channel"))
		}
		if chVal.Chan.closed {
			return in.raisePanic(g, fr, StringValue("close of closed channel"))
		}
		chVal.Chan.closed = true
		chVal.Chan.closeVC = g.vc.clone()
		g.vc.inc(g.id)
		in.record(EventClose, g.id, fmt.Sprintf("chan %d", chVal.Chan.id))
		in.popTopStmt(fr)
		return nil

	case coreir.StmtPanic:
		var pv Value
		if stmt.Value != nil {
			v, err := in.evalExpr(g, fr, *stmt.Value)
			if err != nil {
				return err
			}
			pv = v
		}
		return in.raisePanic(g, fr, pv)

	case coreir.StmtGo:
		if stmt.Call == nil {
			in.popTopStmt(fr)
			return nil
		}
		fnVal, args, err := in.evalCallParts(g, fr, *stmt.Call)
		if err != nil {
			return err
		}
		child := in.newGoroutine(g)
		in.record(EventGo, g.id, fmt.Sprintf("spawn g%d", child.id))
		if _, err := in.pushCallFrame(child, fnVal, args, nil); err != nil {
			return err
		}
		in.popTopStmt(fr)
		return nil

	case coreir.StmtDefer:
		if stmt.Call == nil {
			in.popTopStmt(fr)
			return nil
		}
		switch stmt.Call.Kind {
		case coreir.ExprClose:
			var args []Value
			if stmt.Call.X != nil {
				v, err := in.evalExpr(g, fr, *stmt.Call.X)
				if err != nil {
					return err
				}
				args = []Value{v}
			}
			fr.defers = append(fr.defers, deferredCall{
				fn:   Value{Kind: ValFunc, Func: &funcVal{id: in.allocID(), sym: "<builtin:close>"}},
				args: args,
			})
			in.popTopStmt(fr)
			return nil
		case coreir.ExprPanic:
			var args []Value
			if stmt.Call.X != nil {
				v, err := in.evalExpr(g, fr, *stmt.Call.X)
				if err != nil {
					return err
				}
				args = []Value{v}
			}
			fr.defers = append(fr.defers, deferredCall{
				fn:   Value{Kind: ValFunc, Func: &funcVal{id: in.allocID(), sym: "<builtin:panic>"}},
				args: args,
			})
			in.popTopStmt(fr)
			return nil
		case coreir.ExprRecover:
			fr.defers = append(fr.defers, deferredCall{
				fn: Value{Kind: ValFunc, Func: &funcVal{id: in.allocID(), sym: "<builtin:recover>"}},
			})
			in.popTopStmt(fr)
			return nil
		}
		if stmt.Call.CallKind == coreir.CallBuiltin {
			// Evaluate args now and capture a synthetic deferred builtin call.
			var args []Value
			for _, a := range stmt.Call.Args {
				v, err := in.evalExpr(g, fr, a)
				if err != nil {
					return err
				}
				args = append(args, v)
			}
			fr.defers = append(fr.defers, deferredCall{
				fn:   Value{Kind: ValFunc, Func: &funcVal{id: in.allocID(), sym: "<builtin:" + stmt.Call.CalleeSym + ">"}},
				args: args,
			})
			in.popTopStmt(fr)
			return nil
		}
		fnVal, args, err := in.evalCallParts(g, fr, *stmt.Call)
		if err != nil {
			return err
		}
		fr.defers = append(fr.defers, deferredCall{fn: fnVal, args: args})
		in.popTopStmt(fr)
		return nil

	default:
		return fmt.Errorf("interp: unsupported stmt kind %d (%s)", stmt.Kind, stmt.Op)
	}
}

func (in *interp) execAssign(g *goroutine, fr *frame, stmt coreir.Stmt) error {
	// Evaluate RHS values first (preserving Go semantics for x, y = y, x and var x = x + 1).
	var rhsVals []Value
	if len(stmt.Rhs) == 1 && len(stmt.Lhs) > 1 {
		vs, err := in.evalExprMulti(g, fr, stmt.Rhs[0])
		if err != nil {
			return err
		}
		rhsVals = vs
	} else {
		rhsVals = make([]Value, 0, len(stmt.Rhs))
		for _, re := range stmt.Rhs {
			v, err := in.evalExpr(g, fr, re)
			if err != nil {
				return err
			}
			rhsVals = append(rhsVals, v)
		}
	}

	// Evaluate LHS targets (skipping blank identifier _).
	type target struct {
		cell *cell
		def  bool
		name string
		typ  coreir.Type
	}
	targets := make([]target, len(stmt.Lhs))
	for i, le := range stmt.Lhs {
		if le.Kind == coreir.ExprIdent && le.Name == "_" {
			continue
		}
		if stmt.Def && le.Kind == coreir.ExprIdent {
			t := le.Type
			if t.Kind == coreir.TypeInvalid && i < len(rhsVals) {
				t = rhsVals[i].Type
			}
			targets[i] = target{def: true, name: le.Name, typ: t}
			continue
		}
		c, err := in.evalAddr(g, fr, le)
		if err != nil {
			return err
		}
		targets[i] = target{cell: c}
	}

	for i, tgt := range targets {
		if i >= len(rhsVals) {
			break
		}
		if tgt.def {
			c := in.newCell(tgt.typ, tgt.name)
			fr.sc.define(tgt.name, c)
			if err := in.writeCell(g, c, rhsVals[i]); err != nil {
				return err
			}
			continue
		}
		if tgt.cell == nil {
			continue
		}
		if err := in.writeCell(g, tgt.cell, rhsVals[i]); err != nil {
			return err
		}
	}
	in.popTopStmt(fr)
	return nil
}

func (in *interp) execAssignOp(g *goroutine, fr *frame, stmt coreir.Stmt) error {
	c, err := in.evalAddr(g, fr, *stmt.Target)
	if err != nil {
		return err
	}
	cur, err := in.readCell(g, c)
	if err != nil {
		return err
	}
	rhs, err := in.evalExpr(g, fr, *stmt.Value)
	if err != nil {
		return err
	}
	res, err := in.evalBinaryOp(g, fr, stmt.Op, cur, rhs, c.typ)
	if err != nil {
		return err
	}
	if err := in.writeCell(g, c, res); err != nil {
		return err
	}
	in.popTopStmt(fr)
	return nil
}

func (in *interp) execSwitch(g *goroutine, fr *frame, stmt coreir.Stmt) error {
	if stmt.TypeSwitch {
		xv, err := in.evalExpr(g, fr, *stmt.X)
		if err != nil {
			return err
		}
		var defaultIdx = -1
		var matchIdx = -1
		for i, cc := range stmt.Cases {
			if len(cc.List) == 0 {
				defaultIdx = i
				continue
			}
			for _, te := range cc.List {
				if te.Kind == coreir.ExprNil {
					if xv.Kind == ValInterface && (xv.Iface == nil || xv.Iface.isNil) {
						matchIdx = i
						break
					}
					continue
				}
				if xv.Kind == ValInterface && xv.Iface != nil && !xv.Iface.isNil {
					if typesEqual(in.prog, xv.Iface.dynType, te.Type) {
						matchIdx = i
						break
					}
				}
			}
			if matchIdx >= 0 {
				break
			}
		}
		if matchIdx < 0 {
			matchIdx = defaultIdx
		}
		in.popTopStmt(fr)
		fr.stack = append(fr.stack, execItem{kind: execLabelExit, label: stmt.Label})
		if matchIdx >= 0 {
			cc := stmt.Cases[matchIdx]
			fr.pushScope()
			if cc.Var != nil && cc.Var.Name != "" && cc.Var.Name != "_" {
				c := in.newCell(cc.Var.Type, cc.Var.Name)
				if xv.Kind == ValInterface && xv.Iface != nil && !xv.Iface.isNil && len(cc.List) == 1 && cc.List[0].Kind != coreir.ExprNil {
					c.val = in.cloneValue(xv.Iface.concrete, cc.Var.Type)
				} else {
					c.val = in.cloneValue(xv, cc.Var.Type)
				}
				fr.sc.define(cc.Var.Name, c)
			}
			fr.pushStmts(cc.Body)
		}
		return nil
	}

	var tag Value
	if stmt.X != nil {
		tv, err := in.evalExpr(g, fr, *stmt.X)
		if err != nil {
			return err
		}
		tag = tv
	} else {
		tag = BoolValue(true)
	}
	defaultIdx := -1
	matchIdx := -1
	for i, cc := range stmt.Cases {
		if len(cc.List) == 0 {
			defaultIdx = i
			continue
		}
		for _, ce := range cc.List {
			cv, err := in.evalExpr(g, fr, ce)
			if err != nil {
				return err
			}
			if in.valuesEqual(tag, cv) {
				matchIdx = i
				break
			}
		}
		if matchIdx >= 0 {
			break
		}
	}
	if matchIdx < 0 {
		matchIdx = defaultIdx
	}
	in.popTopStmt(fr)
	fr.stack = append(fr.stack, execItem{kind: execLabelExit, label: stmt.Label})
	if matchIdx >= 0 {
		fr.pushScope()
		fr.pushStmts(stmt.Cases[matchIdx].Body)
	}
	return nil
}

func (in *interp) execSelect(g *goroutine, fr *frame, stmt coreir.Stmt) error {
	cases := g.blockedSelectCases
	if len(cases) == 0 {
		// Evaluate all channel expressions and send RHS values once upon
		// entering select (matching Go spec), supporting arbitrary expressions
		// such as struct fields and slice elements.
		cases = make([]selectCase, len(stmt.CommCases))
		for i, cc := range stmt.CommCases {
			sc := selectCase{idx: i, comm: cc.Comm, body: cc.Body}
			if cc.Comm == nil {
				cases[i] = sc
				continue
			}
			if cc.Comm.Kind == coreir.StmtSend {
				sc.send = true
				if cc.Comm.Chan != nil {
					cv, err := in.evalExpr(g, fr, *cc.Comm.Chan)
					if err != nil {
						return err
					}
					sc.ch = cv.Chan
				}
				if cc.Comm.Value != nil {
					vv, err := in.evalExpr(g, fr, *cc.Comm.Value)
					if err != nil {
						return err
					}
					sc.val = vv
				}
			} else if r := extractRecvExpr(cc.Comm); r != nil && r.X != nil {
				cv, err := in.evalExpr(g, fr, *r.X)
				if err != nil {
					return err
				}
				sc.ch = cv.Chan
			}
			cases[i] = sc
		}
	}

	var ready []int
	defaultIdx := -1
	for i, sc := range cases {
		if sc.comm == nil {
			defaultIdx = i
			continue
		}
		if sc.ch == nil {
			continue
		}
		if sc.send {
			if sc.ch.closed || (sc.ch.cap > 0 && len(sc.ch.buf) < sc.ch.cap) || in.hasWaitingRecv(sc.ch, g) {
				ready = append(ready, i)
			}
		} else {
			if sc.ch.closed || len(sc.ch.buf) > 0 || in.hasWaitingSend(sc.ch, g) {
				ready = append(ready, i)
			}
		}
	}

	var chosen int
	if len(ready) > 0 {
		chosen = ready[in.rng.Intn(len(ready))]
	} else if defaultIdx >= 0 {
		chosen = defaultIdx
	} else {
		g.status = gBlockedSelect
		g.blockedStmt = &stmt
		g.blockedSelectCases = cases
		return errSuspend
	}

	sc := cases[chosen]
	g.blockedSelectCases = nil
	g.blockedStmt = nil

	if sc.comm == nil {
		in.record(EventSelect, g.id, fmt.Sprintf("case %d", chosen))
		in.popTopStmt(fr)
		fr.stack = append(fr.stack, execItem{kind: execLabelExit, label: stmt.Label})
		fr.pushScope()
		fr.pushStmts(sc.body)
		return nil
	}

	if sc.send {
		if sc.ch.closed {
			return in.raisePanic(g, fr, StringValue("send on closed channel"))
		}
		ok, err := in.tryChanSend(g, sc.ch, sc.val)
		if err != nil {
			return err
		}
		if !ok {
			g.status = gBlockedSelect
			g.blockedStmt = &stmt
			g.blockedSelectCases = cases
			return errSuspend
		}
		in.commitSelectSendDone(g, fr, stmt, sc)
		return nil
	}

	val, ok, err := in.tryChanRecv(g, sc.ch)
	if err != nil {
		return err
	}
	if !ok && !sc.ch.closed {
		g.status = gBlockedSelect
		g.blockedStmt = &stmt
		g.blockedSelectCases = cases
		return errSuspend
	}
	return in.commitSelectRecv(g, fr, stmt, sc, val, ok)
}

func (in *interp) commitSelectSendDone(g *goroutine, fr *frame, selStmt coreir.Stmt, sc selectCase) {
	in.record(EventSelect, g.id, fmt.Sprintf("case %d", sc.idx))
	in.popTopStmt(fr)
	fr.clearMemo()
	fr.stack = append(fr.stack, execItem{kind: execLabelExit, label: selStmt.Label})
	fr.pushScope()
	fr.pushStmts(sc.body)
}

func (in *interp) commitSelectRecv(g *goroutine, fr *frame, selStmt coreir.Stmt, sc selectCase, val Value, ok bool) error {
	in.record(EventSelect, g.id, fmt.Sprintf("case %d", sc.idx))
	in.popTopStmt(fr)
	fr.clearMemo()
	fr.stack = append(fr.stack, execItem{kind: execLabelExit, label: selStmt.Label})
	fr.pushScope()
	if sc.comm != nil && sc.comm.Kind == coreir.StmtAssign && len(sc.comm.Lhs) > 0 {
		vals := []Value{val, BoolValue(ok)}
		for i, lhs := range sc.comm.Lhs {
			if i >= len(vals) || (lhs.Kind == coreir.ExprIdent && lhs.Name == "_") {
				continue
			}
			if sc.comm.Def && lhs.Kind == coreir.ExprIdent {
				t := lhs.Type
				if t.Kind == coreir.TypeInvalid {
					t = vals[i].Type
				}
				c := in.newCell(t, lhs.Name)
				fr.sc.define(lhs.Name, c)
				if err := in.writeCell(g, c, vals[i]); err != nil {
					return err
				}
				continue
			}
			c, err := in.evalAddr(g, fr, lhs)
			if err != nil {
				return err
			}
			if err := in.writeCell(g, c, vals[i]); err != nil {
				return err
			}
		}
	}
	fr.pushStmts(sc.body)
	return nil
}

// Channel operations.

func (in *interp) tryChanSend(g *goroutine, ch *chanObj, val Value) (bool, error) {
	// Direct rendezvous with a waiting receiver (unbuffered or empty buffered).
	// Deliver directly to the receiver instead of staging in ch.buf so no third
	// goroutine can steal the value and len(ch.buf) remains 0 on unbuffered chans.
	if ch.cap == 0 || len(ch.buf) == 0 {
		for _, other := range in.gors {
			if other == g || other.status == gDone {
				continue
			}
			if other.status == gBlockedChan && !other.blockedSend && other.blockedChan == ch {
				merged := g.vc.clone()
				merged.join(other.vc)
				g.vc = merged.clone()
				other.vc = merged.clone()
				delivered := in.cloneValue(val, ch.elemType)
				g.vc.inc(g.id)
				other.vc.inc(other.id)
				other.hasPendingRecv = true
				other.pendingRecvVal = delivered
				other.pendingRecvOK = true
				other.blockedChan = nil
				other.status = gRunnable
				in.record(EventSend, g.id, fmt.Sprintf("chan %d rendezvous", ch.id))
				return true, nil
			}
			if other.status == gBlockedSelect && other.blockedStmt != nil {
				for _, sc := range other.blockedSelectCases {
					if sc.comm != nil && !sc.send && sc.ch == ch {
						merged := g.vc.clone()
						merged.join(other.vc)
						g.vc = merged.clone()
						other.vc = merged.clone()
						delivered := in.cloneValue(val, ch.elemType)
						g.vc.inc(g.id)
						other.vc.inc(other.id)
						selStmt := *other.blockedStmt
						other.blockedSelectCases = nil
						other.blockedStmt = nil
						if ofr := other.currentFrame(); ofr != nil {
							if err := in.commitSelectRecv(other, ofr, selStmt, sc, delivered, true); err != nil {
								return false, err
							}
						}
						other.status = gRunnable
						in.record(EventSend, g.id, fmt.Sprintf("chan %d select rendezvous", ch.id))
						return true, nil
					}
				}
			}
		}
	}
	if ch.cap > 0 && len(ch.buf) < ch.cap {
		if len(ch.recvVCs) == ch.cap {
			if rv := ch.recvVCs[int(ch.sendCount%uint64(ch.cap))]; rv != nil {
				g.vc.join(rv)
			}
		}
		ch.sendCount++
		sendVC := g.vc.clone()
		ch.buf = append(ch.buf, chanSlot{val: in.cloneValue(val, ch.elemType), sendVC: sendVC})
		g.vc.inc(g.id)
		in.record(EventSend, g.id, fmt.Sprintf("chan %d buf", ch.id))
		return true, nil
	}
	return false, nil
}

func (in *interp) tryChanRecv(g *goroutine, ch *chanObj) (Value, bool, error) {
	if len(ch.buf) > 0 {
		slot := ch.buf[0]
		ch.buf = ch.buf[1:]
		g.vc.join(slot.sendVC)
		if ch.cap > 0 && len(ch.recvVCs) == ch.cap {
			ch.recvVCs[int(ch.recvCount%uint64(ch.cap))] = g.vc.clone()
		}
		ch.recvCount++
		g.vc.inc(g.id)
		in.record(EventRecv, g.id, fmt.Sprintf("chan %d", ch.id))
		return slot.val, true, nil
	}
	// Rendezvous with a waiting sender (unbuffered).
	if ch.cap == 0 {
		for _, other := range in.gors {
			if other == g || other.status == gDone {
				continue
			}
			if other.status == gBlockedChan && other.blockedSend && other.blockedChan == ch {
				merged := g.vc.clone()
				merged.join(other.vc)
				g.vc = merged.clone()
				other.vc = merged.clone()
				val := in.cloneValue(other.blockedVal, ch.elemType)
				g.vc.inc(g.id)
				other.vc.inc(other.id)
				// Mark sender's send statement complete and wake it.
				if ofr := other.currentFrame(); ofr != nil {
					in.popTopStmt(ofr)
					ofr.clearMemo()
				}
				other.blockedChan = nil
				other.blockedSend = false
				other.status = gRunnable
				in.record(EventRecv, g.id, fmt.Sprintf("chan %d rendezvous", ch.id))
				return val, true, nil
			}
			if other.status == gBlockedSelect && other.blockedStmt != nil {
				for _, sc := range other.blockedSelectCases {
					if sc.comm != nil && sc.send && sc.ch == ch {
						merged := g.vc.clone()
						merged.join(other.vc)
						g.vc = merged.clone()
						other.vc = merged.clone()
						val := in.cloneValue(sc.val, ch.elemType)
						g.vc.inc(g.id)
						other.vc.inc(other.id)
						selStmt := *other.blockedStmt
						other.blockedSelectCases = nil
						other.blockedStmt = nil
						if ofr := other.currentFrame(); ofr != nil {
							in.commitSelectSendDone(other, ofr, selStmt, sc)
						}
						other.status = gRunnable
						in.record(EventRecv, g.id, fmt.Sprintf("chan %d select rendezvous", ch.id))
						return val, true, nil
					}
				}
			}
		}
	}
	if ch.closed {
		if ch.closeVC != nil {
			g.vc.join(ch.closeVC)
		}
		g.vc.inc(g.id)
		return in.zeroValue(ch.elemType), false, nil
	}
	return Value{}, false, nil
}

// Address evaluation for l-values.

func (in *interp) evalAddr(g *goroutine, fr *frame, e coreir.Expr) (*cell, error) {
	switch e.Kind {
	case coreir.ExprIdent:
		c := in.lookupCell(fr, e.Name, e.Sym, e.Class)
		if c == nil {
			return nil, fmt.Errorf("interp: undefined variable %q (sym=%q, class=%q) in %s", e.Name, e.Sym, e.Class, fr.fn.Sym)
		}
		return c, nil

	case coreir.ExprUnary:
		if e.Op == "DEREF" {
			pv, err := in.evalExpr(g, fr, *e.X)
			if err != nil {
				return nil, err
			}
			if pv.Ptr == nil {
				return nil, in.raisePanic(g, fr, StringValue("runtime error: invalid memory address or nil pointer dereference"))
			}
			return pv.Ptr, nil
		}
		return nil, fmt.Errorf("interp: cannot take address of unary %s", e.Op)

	case coreir.ExprSelector:
		base, err := in.evalSelectorBase(g, fr, *e.X)
		if err != nil {
			return nil, err
		}
		c, err := in.findStructFieldCell(base, e.Sel)
		if err != nil {
			return nil, err
		}
		return c, nil

	case coreir.ExprIndex:
		if resolveType(in.prog, e.X.Type).Kind == coreir.TypeArray {
			baseCell, err := in.evalAddr(g, fr, *e.X)
			if err != nil {
				return nil, err
			}
			iv, err := in.evalExpr(g, fr, *e.Index)
			if err != nil {
				return nil, err
			}
			idx := int(iv.asSigned())
			if baseCell.val.Kind != ValArray || baseCell.val.Array == nil || idx < 0 || idx >= len(baseCell.val.Array.elems) {
				return nil, in.raisePanic(g, fr, StringValue("runtime error: index out of range"))
			}
			return baseCell.val.Array.elems[idx], nil
		}
		xv, err := in.evalExpr(g, fr, *e.X)
		if err != nil {
			return nil, err
		}
		iv, err := in.evalExpr(g, fr, *e.Index)
		if err != nil {
			return nil, err
		}
		idx := int(iv.asSigned())
		switch xv.Kind {
		case ValSlice:
			if xv.Slice == nil || idx < 0 || idx >= xv.Slice.len {
				return nil, in.raisePanic(g, fr, StringValue("runtime error: index out of range"))
			}
			return xv.Slice.buf.elems[xv.Slice.off+idx], nil
		case ValArray:
			if xv.Array == nil || idx < 0 || idx >= len(xv.Array.elems) {
				return nil, in.raisePanic(g, fr, StringValue("runtime error: index out of range"))
			}
			return xv.Array.elems[idx], nil
		case ValPtr:
			if xv.Ptr == nil || xv.Ptr.val.Kind != ValArray {
				return nil, in.raisePanic(g, fr, StringValue("runtime error: invalid array pointer"))
			}
			arr := xv.Ptr.val.Array
			if idx < 0 || idx >= len(arr.elems) {
				return nil, in.raisePanic(g, fr, StringValue("runtime error: index out of range"))
			}
			return arr.elems[idx], nil
		default:
			return nil, fmt.Errorf("interp: cannot index l-value kind %v", xv.Kind)
		}

	default:
		return nil, fmt.Errorf("interp: cannot take address of expr kind %d (%s)", e.Kind, e.Op)
	}
}

func (in *interp) evalSelectorBase(g *goroutine, fr *frame, e coreir.Expr) (*structObj, error) {
	if resolveType(in.prog, e.Type).Kind == coreir.TypePtr {
		pv, err := in.evalExpr(g, fr, e)
		if err != nil {
			return nil, err
		}
		if pv.Ptr == nil {
			return nil, in.raisePanic(g, fr, StringValue("runtime error: invalid memory address or nil pointer dereference"))
		}
		if pv.Ptr.val.Kind != ValStruct || pv.Ptr.val.Struct == nil {
			return nil, fmt.Errorf("interp: deref selector on non-struct %v", pv.Ptr.val.Kind)
		}
		return pv.Ptr.val.Struct, nil
	}
	// Try direct addressable struct first so &s.f aliases s.f.
	if c, err := in.evalAddr(g, fr, e); err == nil && c != nil {
		if c.val.Kind == ValStruct && c.val.Struct != nil {
			return c.val.Struct, nil
		}
		if c.val.Kind == ValPtr && c.val.Ptr != nil && c.val.Ptr.val.Struct != nil {
			return c.val.Ptr.val.Struct, nil
		}
	}
	v, err := in.evalExpr(g, fr, e)
	if err != nil {
		return nil, err
	}
	if v.Kind == ValStruct && v.Struct != nil {
		return v.Struct, nil
	}
	if v.Kind == ValPtr && v.Ptr != nil && v.Ptr.val.Struct != nil {
		return v.Ptr.val.Struct, nil
	}
	return nil, fmt.Errorf("interp: selector base is not a struct (%v)", v.Kind)
}

func (in *interp) findStructFieldCell(st *structObj, fieldName string) (*cell, error) {
	rt := resolveType(in.prog, st.typ)
	for i, f := range rt.Fields {
		if f.Name == fieldName && i < len(st.fields) {
			return st.fields[i], nil
		}
	}
	// Check embedded fields.
	for i, f := range rt.Fields {
		if f.Embedded && i < len(st.fields) {
			fc := st.fields[i]
			if fc.val.Kind == ValStruct && fc.val.Struct != nil {
				if c, err := in.findStructFieldCell(fc.val.Struct, fieldName); err == nil {
					return c, nil
				}
			}
			if fc.val.Kind == ValPtr && fc.val.Ptr != nil && fc.val.Ptr.val.Struct != nil {
				if c, err := in.findStructFieldCell(fc.val.Ptr.val.Struct, fieldName); err == nil {
					return c, nil
				}
			}
		}
	}
	return nil, fmt.Errorf("interp: field %q not found on struct %s", fieldName, st.typ.String())
}

// Expression evaluation (with memoized replay for small-step suspensions).

func (in *interp) evalExpr(g *goroutine, fr *frame, e coreir.Expr) (Value, error) {
	vs, err := in.evalExprMulti(g, fr, e)
	if err != nil {
		return Value{}, err
	}
	if len(vs) == 0 {
		return Value{}, nil
	}
	return vs[0], nil
}

func (in *interp) evalExprMulti(g *goroutine, fr *frame, e coreir.Expr) ([]Value, error) {
	if len(e.Init) > 0 {
		if fr.memoPos < len(fr.memo) {
			fr.memoPos++
		} else {
			initFr := &frame{
				fn:  fr.fn,
				sc:  fr.sc,
				env: fr.env,
				onExit: func() {
					fr.memo = append(fr.memo, memoEntry{done: true})
				},
			}
			initFr.pushStmts(e.Init)
			g.frames = append(g.frames, initFr)
			return nil, errSuspend
		}
	}
	switch e.Kind {
	case coreir.ExprNil:
		return []Value{in.zeroValue(e.Type)}, nil

	case coreir.ExprLit:
		return []Value{in.evalLit(e.Lit, e.Type)}, nil

	case coreir.ExprIdent:
		if e.Class == "PFUNC" {
			return []Value{{Kind: ValFunc, Type: e.Type, Func: &funcVal{id: in.allocID(), sym: e.Sym}}}, nil
		}
		if e.Name == "_" {
			return []Value{in.zeroValue(e.Type)}, nil
		}
		if fr.memoPos < len(fr.memo) {
			m := fr.memo[fr.memoPos]
			fr.memoPos++
			return m.vals, nil
		}
		c := in.lookupCell(fr, e.Name, e.Sym, e.Class)
		if c == nil {
			if gl, ok := in.prog.Globals[e.Sym]; ok && gl.IsConst && gl.ConstVal != nil {
				v := in.evalLit(gl.ConstVal, e.Type)
				fr.memo = append(fr.memo, memoEntry{vals: []Value{v}})
				fr.memoPos++
				return []Value{v}, nil
			}
			return nil, fmt.Errorf("interp: undefined ident %q (sym=%q, class=%q) in %s", e.Name, e.Sym, e.Class, fr.fn.Sym)
		}
		v, err := in.readCell(g, c)
		if err != nil {
			return nil, err
		}
		fr.memo = append(fr.memo, memoEntry{vals: []Value{v}})
		fr.memoPos++
		return []Value{v}, nil

	case coreir.ExprUnary:
		return in.evalUnary(g, fr, e)

	case coreir.ExprBinary:
		return in.evalBinary(g, fr, e)

	case coreir.ExprAddStr:
		var b strings.Builder
		for _, a := range e.Args {
			av, err := in.evalExpr(g, fr, a)
			if err != nil {
				return nil, err
			}
			b.WriteString(av.Str)
		}
		return []Value{{Kind: ValString, Type: e.Type, Str: b.String()}}, nil

	case coreir.ExprConv:
		return in.evalConv(g, fr, e)

	case coreir.ExprCompLit:
		return in.evalCompLit(g, fr, e)

	case coreir.ExprMake:
		return in.evalMake(g, fr, e)

	case coreir.ExprClosure:
		return in.evalClosure(g, fr, e)

	case coreir.ExprSelector:
		return in.evalSelector(g, fr, e)

	case coreir.ExprIndex:
		return in.evalIndex(g, fr, e)

	case coreir.ExprSlice:
		return in.evalSliceExpr(g, fr, e)

	case coreir.ExprTypeAssert:
		return in.evalTypeAssert(g, fr, e)

	case coreir.ExprRecv:
		return in.evalRecv(g, fr, e)

	case coreir.ExprRecover:
		return in.evalRecover(g, fr)

	case coreir.ExprPanic:
		pv := Value{}
		if e.X != nil {
			v, err := in.evalExpr(g, fr, *e.X)
			if err != nil {
				return nil, err
			}
			pv = v
		}
		return nil, in.raisePanic(g, fr, pv)

	case coreir.ExprCall:
		return in.evalCall(g, fr, e)

	default:
		return nil, fmt.Errorf("interp: unsupported expr kind %d (%s)", e.Kind, e.Op)
	}
}

func (in *interp) evalLit(lv *coreir.LitVal, t coreir.Type) Value {
	if lv == nil {
		return in.zeroValue(t)
	}
	switch lv.Kind {
	case coreir.LitBool:
		return BoolValue(lv.Bool)
	case coreir.LitString:
		return Value{Kind: ValString, Type: coreir.Type{Kind: coreir.TypeString}, Str: lv.Text}
	case coreir.LitInt:
		bi, ok := new(big.Int).SetString(lv.Exact, 0)
		if !ok {
			bi, ok = new(big.Int).SetString(lv.Text, 0)
		}
		if !ok {
			bi = big.NewInt(0)
		}
		w, s := intTypeBits(in.prog, t)
		var u uint64
		if bi.Sign() < 0 {
			u = uint64(bi.Int64())
		} else {
			u = bi.Uint64()
		}
		return Value{
			Kind:   ValInt,
			Type:   t,
			Uint:   maskBits(u, w),
			Bits:   w,
			Signed: s,
		}
	default:
		return in.zeroValue(t)
	}
}

func (in *interp) evalUnary(g *goroutine, fr *frame, e coreir.Expr) ([]Value, error) {
	switch e.Op {
	case "ADDR", "PTRLIT":
		if e.X != nil && e.X.Kind == coreir.ExprCompLit {
			if fr.memoPos < len(fr.memo) {
				m := fr.memo[fr.memoPos]
				fr.memoPos++
				return m.vals, nil
			}
			cv, err := in.evalCompLit(g, fr, *e.X)
			if err != nil {
				return nil, err
			}
			c := in.newCell(e.X.Type, "")
			c.val = cv[0]
			pv := Value{Kind: ValPtr, Type: e.Type, Ptr: c}
			fr.memo = append(fr.memo, memoEntry{vals: []Value{pv}})
			fr.memoPos++
			return []Value{pv}, nil
		}
		c, err := in.evalAddr(g, fr, *e.X)
		if err != nil {
			return nil, err
		}
		return []Value{{Kind: ValPtr, Type: e.Type, Ptr: c}}, nil

	case "DEREF":
		pv, err := in.evalExpr(g, fr, *e.X)
		if err != nil {
			return nil, err
		}
		if pv.Ptr == nil {
			return nil, in.raisePanic(g, fr, StringValue("runtime error: invalid memory address or nil pointer dereference"))
		}
		if fr.memoPos < len(fr.memo) {
			m := fr.memo[fr.memoPos]
			fr.memoPos++
			return m.vals, nil
		}
		v, err := in.readCell(g, pv.Ptr)
		if err != nil {
			return nil, err
		}
		fr.memo = append(fr.memo, memoEntry{vals: []Value{v}})
		fr.memoPos++
		return []Value{v}, nil

	case "NEG":
		xv, err := in.evalExpr(g, fr, *e.X)
		if err != nil {
			return nil, err
		}
		return []Value{makeIntWithType(in.prog, xv.Type, 0-xv.Uint)}, nil

	case "PLUS":
		xv, err := in.evalExpr(g, fr, *e.X)
		if err != nil {
			return nil, err
		}
		return []Value{xv}, nil

	case "BITNOT":
		xv, err := in.evalExpr(g, fr, *e.X)
		if err != nil {
			return nil, err
		}
		return []Value{makeIntWithType(in.prog, xv.Type, ^xv.Uint)}, nil

	case "NOT":
		xv, err := in.evalExpr(g, fr, *e.X)
		if err != nil {
			return nil, err
		}
		return []Value{BoolValue(!xv.Bool)}, nil

	default:
		return nil, fmt.Errorf("interp: unsupported unary op %s", e.Op)
	}
}

func (in *interp) evalBinary(g *goroutine, fr *frame, e coreir.Expr) ([]Value, error) {
	// Short-circuit boolean operators.
	if e.Op == "ANDAND" {
		xv, err := in.evalExpr(g, fr, *e.X)
		if err != nil {
			return nil, err
		}
		if !xv.Bool {
			return []Value{BoolValue(false)}, nil
		}
		yv, err := in.evalExpr(g, fr, *e.Y)
		if err != nil {
			return nil, err
		}
		return []Value{BoolValue(yv.Bool)}, nil
	}
	if e.Op == "OROR" {
		xv, err := in.evalExpr(g, fr, *e.X)
		if err != nil {
			return nil, err
		}
		if xv.Bool {
			return []Value{BoolValue(true)}, nil
		}
		yv, err := in.evalExpr(g, fr, *e.Y)
		if err != nil {
			return nil, err
		}
		return []Value{BoolValue(yv.Bool)}, nil
	}

	xv, err := in.evalExpr(g, fr, *e.X)
	if err != nil {
		return nil, err
	}
	yv, err := in.evalExpr(g, fr, *e.Y)
	if err != nil {
		return nil, err
	}
	res, err := in.evalBinaryOp(g, fr, e.Op, xv, yv, e.Type)
	if err != nil {
		return nil, err
	}
	return []Value{res}, nil
}

func (in *interp) evalBinaryOp(g *goroutine, fr *frame, op string, x, y Value, resType coreir.Type) (Value, error) {
	switch op {
	case "EQ":
		return BoolValue(in.valuesEqual(x, y)), nil
	case "NE":
		return BoolValue(!in.valuesEqual(x, y)), nil
	case "LT", "LE", "GT", "GE":
		return in.evalOrderCmp(op, x, y)
	}

	if x.Kind == ValString && y.Kind == ValString && op == "ADD" {
		return Value{Kind: ValString, Type: resType, Str: x.Str + y.Str}, nil
	}

	w, signed := x.Bits, x.Signed
	if w == 0 {
		w, signed = intTypeBits(in.prog, resType)
	}
	if x.Kind != ValInt || y.Kind != ValInt {
		return Value{}, fmt.Errorf("interp: unsupported binary op %s on kinds %v, %v", op, x.Kind, y.Kind)
	}

	switch op {
	case "ADD":
		return Value{Kind: ValInt, Type: resType, Uint: maskBits(x.Uint+y.Uint, w), Bits: w, Signed: signed}, nil
	case "SUB":
		return Value{Kind: ValInt, Type: resType, Uint: maskBits(x.Uint-y.Uint, w), Bits: w, Signed: signed}, nil
	case "MUL":
		return Value{Kind: ValInt, Type: resType, Uint: maskBits(x.Uint*y.Uint, w), Bits: w, Signed: signed}, nil
	case "DIV":
		if y.asUnsigned() == 0 {
			return Value{}, in.raisePanic(g, fr, StringValue("runtime error: integer divide by zero"))
		}
		if signed {
			sx, sy := x.asSigned(), y.asSigned()
			minVal := int64(-1) << (w - 1)
			if sx == minVal && sy == -1 {
				return Value{Kind: ValInt, Type: resType, Uint: maskBits(uint64(minVal), w), Bits: w, Signed: true}, nil
			}
			return Value{Kind: ValInt, Type: resType, Uint: maskBits(uint64(sx/sy), w), Bits: w, Signed: true}, nil
		}
		return Value{Kind: ValInt, Type: resType, Uint: maskBits(x.asUnsigned()/y.asUnsigned(), w), Bits: w, Signed: false}, nil
	case "MOD":
		if y.asUnsigned() == 0 {
			return Value{}, in.raisePanic(g, fr, StringValue("runtime error: integer divide by zero"))
		}
		if signed {
			sx, sy := x.asSigned(), y.asSigned()
			minVal := int64(-1) << (w - 1)
			if sx == minVal && sy == -1 {
				return Value{Kind: ValInt, Type: resType, Uint: 0, Bits: w, Signed: true}, nil
			}
			return Value{Kind: ValInt, Type: resType, Uint: maskBits(uint64(sx%sy), w), Bits: w, Signed: true}, nil
		}
		return Value{Kind: ValInt, Type: resType, Uint: maskBits(x.asUnsigned()%y.asUnsigned(), w), Bits: w, Signed: false}, nil
	case "AND":
		return Value{Kind: ValInt, Type: resType, Uint: maskBits(x.Uint&y.Uint, w), Bits: w, Signed: signed}, nil
	case "OR":
		return Value{Kind: ValInt, Type: resType, Uint: maskBits(x.Uint|y.Uint, w), Bits: w, Signed: signed}, nil
	case "XOR":
		return Value{Kind: ValInt, Type: resType, Uint: maskBits(x.Uint^y.Uint, w), Bits: w, Signed: signed}, nil
	case "ANDNOT":
		return Value{Kind: ValInt, Type: resType, Uint: maskBits(x.Uint&^y.Uint, w), Bits: w, Signed: signed}, nil
	case "LSH":
		if y.Signed && y.asSigned() < 0 {
			return Value{}, in.raisePanic(g, fr, StringValue("runtime error: negative shift amount"))
		}
		sh := y.asUnsigned()
		if sh >= uint64(w) {
			return Value{Kind: ValInt, Type: resType, Uint: 0, Bits: w, Signed: signed}, nil
		}
		return Value{Kind: ValInt, Type: resType, Uint: maskBits(x.Uint<<sh, w), Bits: w, Signed: signed}, nil
	case "RSH":
		if y.Signed && y.asSigned() < 0 {
			return Value{}, in.raisePanic(g, fr, StringValue("runtime error: negative shift amount"))
		}
		sh := y.asUnsigned()
		if signed {
			sx := x.asSigned()
			if sh >= uint64(w) {
				if sx < 0 {
					return Value{Kind: ValInt, Type: resType, Uint: maskBits(^uint64(0), w), Bits: w, Signed: true}, nil
				}
				return Value{Kind: ValInt, Type: resType, Uint: 0, Bits: w, Signed: true}, nil
			}
			return Value{Kind: ValInt, Type: resType, Uint: maskBits(uint64(sx>>sh), w), Bits: w, Signed: true}, nil
		}
		if sh >= uint64(w) {
			return Value{Kind: ValInt, Type: resType, Uint: 0, Bits: w, Signed: false}, nil
		}
		return Value{Kind: ValInt, Type: resType, Uint: maskBits(x.asUnsigned()>>sh, w), Bits: w, Signed: false}, nil
	default:
		return Value{}, fmt.Errorf("interp: unsupported binary op %s", op)
	}
}

func (in *interp) evalOrderCmp(op string, x, y Value) (Value, error) {
	var cmp int
	switch {
	case x.Kind == ValString && y.Kind == ValString:
		cmp = strings.Compare(x.Str, y.Str)
	case x.Kind == ValInt && y.Kind == ValInt:
		if x.Signed {
			sx, sy := x.asSigned(), y.asSigned()
			if sx < sy {
				cmp = -1
			} else if sx > sy {
				cmp = 1
			}
		} else {
			ux, uy := x.asUnsigned(), y.asUnsigned()
			if ux < uy {
				cmp = -1
			} else if ux > uy {
				cmp = 1
			}
		}
	default:
		return Value{}, fmt.Errorf("interp: unsupported order cmp %s on %v, %v", op, x.Kind, y.Kind)
	}
	switch op {
	case "LT":
		return BoolValue(cmp < 0), nil
	case "LE":
		return BoolValue(cmp <= 0), nil
	case "GT":
		return BoolValue(cmp > 0), nil
	default:
		return BoolValue(cmp >= 0), nil
	}
}

func (in *interp) valuesEqual(x, y Value) bool {
	if x.Kind == ValInterface || y.Kind == ValInterface {
		var xi, yi *ifaceVal
		if x.Kind == ValInterface {
			xi = x.Iface
		}
		if y.Kind == ValInterface {
			yi = y.Iface
		}
		if x.Kind == ValInterface && y.Kind == ValInterface {
			xNil := xi == nil || xi.isNil
			yNil := yi == nil || yi.isNil
			if xNil && yNil {
				return true
			}
			if xNil || yNil {
				return false
			}
			return typesEqual(in.prog, xi.dynType, yi.dynType) && in.valuesEqual(xi.concrete, yi.concrete)
		}
		if x.Kind == ValInterface {
			if xi == nil || xi.isNil {
				return y.Kind == ValPtr && y.Ptr == nil || y.Kind == ValChan && y.Chan == nil || y.Kind == ValFunc && y.Func == nil || y.Kind == ValSlice && (y.Slice == nil || y.Slice.buf == nil)
			}
			return typesEqual(in.prog, xi.dynType, y.Type) && in.valuesEqual(xi.concrete, y)
		}
		return in.valuesEqual(y, x)
	}
	if x.Kind != y.Kind {
		return false
	}
	switch x.Kind {
	case ValBool:
		return x.Bool == y.Bool
	case ValInt:
		if x.Signed || y.Signed {
			return x.asSigned() == y.asSigned()
		}
		return x.asUnsigned() == y.asUnsigned()
	case ValString:
		return x.Str == y.Str
	case ValPtr:
		return x.Ptr == y.Ptr
	case ValChan:
		return x.Chan == y.Chan
	case ValFunc:
		if x.Func == nil && y.Func == nil {
			return true
		}
		return false
	case ValSlice:
		// Slices can only be compared to nil.
		xNil := x.Slice == nil || x.Slice.buf == nil
		yNil := y.Slice == nil || y.Slice.buf == nil
		return xNil && yNil
	case ValStruct:
		if x.Struct == nil || y.Struct == nil || len(x.Struct.fields) != len(y.Struct.fields) {
			return false
		}
		for i := range x.Struct.fields {
			if !in.valuesEqual(x.Struct.fields[i].val, y.Struct.fields[i].val) {
				return false
			}
		}
		return true
	case ValArray:
		if x.Array == nil || y.Array == nil || len(x.Array.elems) != len(y.Array.elems) {
			return false
		}
		for i := range x.Array.elems {
			if !in.valuesEqual(x.Array.elems[i].val, y.Array.elems[i].val) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func (in *interp) coerceValue(v Value, target coreir.Type) Value {
	rt := resolveType(in.prog, target)
	if rt.Kind == coreir.TypeInterface && v.Kind != ValInterface {
		if v.Kind == ValInvalid {
			return Value{Kind: ValInterface, Type: target, Iface: &ifaceVal{typ: target, isNil: true}}
		}
		return Value{
			Kind:  ValInterface,
			Type:  target,
			Iface: &ifaceVal{typ: target, isNil: false, concrete: in.cloneValue(v, v.Type), dynType: v.Type},
		}
	}
	if rt.Kind == coreir.TypeInterface && v.Kind == ValInterface {
		cp := in.cloneValue(v, target)
		return cp
	}
	if v.Kind == ValInt && rt.IsInt() {
		w, s := intTypeBits(in.prog, target)
		var u uint64
		if v.Signed {
			u = uint64(v.asSigned())
		} else {
			u = v.asUnsigned()
		}
		return Value{Kind: ValInt, Type: target, Uint: maskBits(u, w), Bits: w, Signed: s}
	}
	return in.cloneValue(v, target)
}

func (in *interp) evalConv(g *goroutine, fr *frame, e coreir.Expr) ([]Value, error) {
	xv, err := in.evalExpr(g, fr, *e.X)
	if err != nil {
		return nil, err
	}
	rt := resolveType(in.prog, e.Type)
	switch e.Op {
	case "CONVIFACE", "CONVIFACENOP":
		if xv.Kind == ValInterface {
			return []Value{in.cloneValue(xv, e.Type)}, nil
		}
		return []Value{{
			Kind:  ValInterface,
			Type:  e.Type,
			Iface: &ifaceVal{typ: e.Type, isNil: false, concrete: in.cloneValue(xv, xv.Type), dynType: xv.Type},
		}}, nil
	case "STR2BYTES":
		bs := []byte(xv.Str)
		buf := &sliceBuf{id: in.allocID(), elems: make([]*cell, len(bs))}
		bt := coreir.Type{Kind: coreir.TypeUint8, Bits: 8, Signed: false}
		for i, b := range bs {
			c := in.newCell(bt, "")
			c.val = UintValue(uint64(b), 8)
			buf.elems[i] = c
		}
		return []Value{{Kind: ValSlice, Type: e.Type, Slice: &sliceVal{buf: buf, off: 0, len: len(bs), cap: len(bs)}}}, nil
	case "BYTES2STR":
		if xv.Slice == nil || xv.Slice.buf == nil {
			return []Value{StringValue("")}, nil
		}
		bs := make([]byte, xv.Slice.len)
		for i := 0; i < xv.Slice.len; i++ {
			bv, err := in.readCell(g, xv.Slice.buf.elems[xv.Slice.off+i])
			if err != nil {
				return nil, err
			}
			bs[i] = byte(bv.asUnsigned())
		}
		return []Value{StringValue(string(bs))}, nil
	case "RUNESTR":
		return []Value{StringValue(string(rune(xv.asSigned())))}, nil
	}
	if rt.IsInt() && xv.Kind == ValInt {
		return []Value{in.coerceValue(xv, e.Type)}, nil
	}
	if rt.Kind == coreir.TypeInterface {
		return []Value{in.coerceValue(xv, e.Type)}, nil
	}
	cp := in.cloneValue(xv, e.Type)
	return []Value{cp}, nil
}

func (in *interp) evalCompLit(g *goroutine, fr *frame, e coreir.Expr) ([]Value, error) {
	rt := resolveType(in.prog, e.Type)
	switch rt.Kind {
	case coreir.TypeStruct:
		obj := &structObj{typ: e.Type, fields: make([]*cell, len(rt.Fields))}
		for i, f := range rt.Fields {
			obj.fields[i] = in.newCell(f.Type, f.Name)
		}
		for i, arg := range e.Args {
			if arg.Kind == coreir.ExprKeyVal {
				v, err := in.evalExpr(g, fr, *arg.Value)
				if err != nil {
					return nil, err
				}
				for fi, f := range rt.Fields {
					if f.Name == arg.Field {
						obj.fields[fi].val = in.coerceValue(v, f.Type)
						break
					}
				}
			} else {
				v, err := in.evalExpr(g, fr, arg)
				if err != nil {
					return nil, err
				}
				if i < len(obj.fields) {
					obj.fields[i].val = in.coerceValue(v, rt.Fields[i].Type)
				}
			}
		}
		return []Value{{Kind: ValStruct, Type: e.Type, Struct: obj}}, nil

	case coreir.TypeArray:
		et := coreir.Type{}
		if rt.Elem != nil {
			et = *rt.Elem
		}
		obj := &arrayObj{typ: e.Type, elems: make([]*cell, rt.Len)}
		for i := range obj.elems {
			obj.elems[i] = in.newCell(et, "")
		}
		pos := 0
		for _, arg := range e.Args {
			if arg.Kind == coreir.ExprKeyVal {
				kv, err := in.evalExpr(g, fr, *arg.Key)
				if err != nil {
					return nil, err
				}
				pos = int(kv.asSigned())
				vv, err := in.evalExpr(g, fr, *arg.Value)
				if err != nil {
					return nil, err
				}
				if pos >= 0 && pos < len(obj.elems) {
					obj.elems[pos].val = in.coerceValue(vv, et)
				}
				pos++
			} else {
				vv, err := in.evalExpr(g, fr, arg)
				if err != nil {
					return nil, err
				}
				if pos >= 0 && pos < len(obj.elems) {
					obj.elems[pos].val = in.coerceValue(vv, et)
				}
				pos++
			}
		}
		return []Value{{Kind: ValArray, Type: e.Type, Array: obj}}, nil

	case coreir.TypeSlice:
		et := coreir.Type{}
		if rt.Elem != nil {
			et = *rt.Elem
		}
		maxIdx := -1
		type kvPair struct {
			idx int
			val Value
		}
		var pairs []kvPair
		pos := 0
		for _, arg := range e.Args {
			if arg.Kind == coreir.ExprKeyVal {
				kv, err := in.evalExpr(g, fr, *arg.Key)
				if err != nil {
					return nil, err
				}
				pos = int(kv.asSigned())
				vv, err := in.evalExpr(g, fr, *arg.Value)
				if err != nil {
					return nil, err
				}
				pairs = append(pairs, kvPair{pos, vv})
				if pos > maxIdx {
					maxIdx = pos
				}
				pos++
			} else {
				vv, err := in.evalExpr(g, fr, arg)
				if err != nil {
					return nil, err
				}
				pairs = append(pairs, kvPair{pos, vv})
				if pos > maxIdx {
					maxIdx = pos
				}
				pos++
			}
		}
		length := maxIdx + 1
		buf := &sliceBuf{id: in.allocID(), elems: make([]*cell, length)}
		for i := range buf.elems {
			buf.elems[i] = in.newCell(et, "")
		}
		for _, p := range pairs {
			buf.elems[p.idx].val = in.coerceValue(p.val, et)
		}
		return []Value{{Kind: ValSlice, Type: e.Type, Slice: &sliceVal{buf: buf, off: 0, len: length, cap: length}}}, nil

	default:
		return nil, fmt.Errorf("interp: unsupported composite literal type %s", e.Type.String())
	}
}

func (in *interp) evalMake(g *goroutine, fr *frame, e coreir.Expr) ([]Value, error) {
	rt := resolveType(in.prog, e.Type)
	var v Value
	switch rt.Kind {
	case coreir.TypeSlice:
		length := 0
		if e.Len != nil {
			lv, err := in.evalExpr(g, fr, *e.Len)
			if err != nil {
				return nil, err
			}
			length = int(lv.asSigned())
		}
		capacity := length
		if e.Cap != nil {
			cv, err := in.evalExpr(g, fr, *e.Cap)
			if err != nil {
				return nil, err
			}
			capacity = int(cv.asSigned())
		}
		if fr.memoPos < len(fr.memo) {
			m := fr.memo[fr.memoPos]
			fr.memoPos++
			return m.vals, nil
		}
		if length < 0 || capacity < 0 || length > capacity {
			return nil, in.raisePanic(g, fr, StringValue("runtime error: makeslice: len out of range"))
		}
		et := coreir.Type{}
		if rt.Elem != nil {
			et = *rt.Elem
		}
		buf := &sliceBuf{id: in.allocID(), elems: make([]*cell, capacity)}
		for i := range buf.elems {
			buf.elems[i] = in.newCell(et, "")
		}
		v = Value{Kind: ValSlice, Type: e.Type, Slice: &sliceVal{buf: buf, off: 0, len: length, cap: capacity}}

	case coreir.TypeChan:
		capacity := 0
		if e.Len != nil {
			lv, err := in.evalExpr(g, fr, *e.Len)
			if err != nil {
				return nil, err
			}
			capacity = int(lv.asSigned())
		}
		if fr.memoPos < len(fr.memo) {
			m := fr.memo[fr.memoPos]
			fr.memoPos++
			return m.vals, nil
		}
		if capacity < 0 {
			return nil, in.raisePanic(g, fr, StringValue("makechan: size out of range"))
		}
		et := coreir.Type{}
		if rt.Elem != nil {
			et = *rt.Elem
		}
		var recvVCs []vectorClock
		if capacity > 0 {
			recvVCs = make([]vectorClock, capacity)
		}
		v = Value{Kind: ValChan, Type: e.Type, Chan: &chanObj{id: in.allocID(), elemType: et, cap: capacity, recvVCs: recvVCs}}

	default:
		return nil, fmt.Errorf("interp: unsupported make type %s", e.Type.String())
	}
	fr.memo = append(fr.memo, memoEntry{vals: []Value{v}})
	fr.memoPos++
	return []Value{v}, nil
}

func (in *interp) evalClosure(g *goroutine, fr *frame, e coreir.Expr) ([]Value, error) {
	if fr.memoPos < len(fr.memo) {
		m := fr.memo[fr.memoPos]
		fr.memoPos++
		return m.vals, nil
	}
	fn, ok := in.prog.Funcs[e.FuncSym]
	if !ok {
		return nil, fmt.Errorf("interp: closure func %q not found", e.FuncSym)
	}
	env := make(map[string]*cell, len(fn.ClosureVars))
	for _, cv := range fn.ClosureVars {
		outer := in.lookupCell(fr, cv.Name, "", "")
		if outer == nil {
			outer = in.newCell(cv.Type, cv.Name)
		}
		if cv.ByVal {
			cp := in.newCell(cv.Type, cv.Name)
			val, err := in.readCell(g, outer)
			if err != nil {
				return nil, err
			}
			cp.val = val
			env[cv.Name] = cp
		} else {
			env[cv.Name] = outer
		}
	}
	v := Value{Kind: ValFunc, Type: e.Type, Func: &funcVal{id: in.allocID(), sym: e.FuncSym, env: env}}
	fr.memo = append(fr.memo, memoEntry{vals: []Value{v}})
	fr.memoPos++
	return []Value{v}, nil
}

func (in *interp) evalSelector(g *goroutine, fr *frame, e coreir.Expr) ([]Value, error) {
	if e.IsInterface || e.Op == "DOTINTER" {
		iv, err := in.evalExpr(g, fr, *e.X)
		if err != nil {
			return nil, err
		}
		if iv.Iface == nil || iv.Iface.isNil {
			return nil, in.raisePanic(g, fr, StringValue("runtime error: invalid memory address or nil pointer dereference"))
		}
		rcv := iv.Iface.concrete
		return []Value{{Kind: ValFunc, Type: e.Type, Func: &funcVal{id: in.allocID(), boundRcv: &rcv, ifaceMth: e.Sel}}}, nil
	}
	if e.Op == "METHEXPR" {
		sym := e.Sym
		return []Value{{Kind: ValFunc, Type: e.Type, Func: &funcVal{id: in.allocID(), sym: sym}}}, nil
	}
	if e.IsMethod || e.Op == "DOTMETH" || e.Op == "METHVALUE" {
		rcv, err := in.evalExpr(g, fr, *e.X)
		if err != nil {
			return nil, err
		}
		return []Value{{Kind: ValFunc, Type: e.Type, Func: &funcVal{id: in.allocID(), sym: e.Sym, boundRcv: &rcv}}}, nil
	}

	// Struct field access.
	base, err := in.evalSelectorBase(g, fr, *e.X)
	if err != nil {
		return nil, err
	}
	c, err := in.findStructFieldCell(base, e.Sel)
	if err != nil {
		return nil, err
	}
	if fr.memoPos < len(fr.memo) {
		m := fr.memo[fr.memoPos]
		fr.memoPos++
		return m.vals, nil
	}
	v, err := in.readCell(g, c)
	if err != nil {
		return nil, err
	}
	fr.memo = append(fr.memo, memoEntry{vals: []Value{v}})
	fr.memoPos++
	return []Value{v}, nil
}

func (in *interp) evalIndex(g *goroutine, fr *frame, e coreir.Expr) ([]Value, error) {
	xv, err := in.evalExpr(g, fr, *e.X)
	if err != nil {
		return nil, err
	}
	iv, err := in.evalExpr(g, fr, *e.Index)
	if err != nil {
		return nil, err
	}
	idx := int(iv.asSigned())
	switch xv.Kind {
	case ValString:
		if idx < 0 || idx >= len(xv.Str) {
			return nil, in.raisePanic(g, fr, StringValue("runtime error: index out of range"))
		}
		return []Value{UintValue(uint64(xv.Str[idx]), 8)}, nil
	case ValSlice:
		if xv.Slice == nil || idx < 0 || idx >= xv.Slice.len {
			return nil, in.raisePanic(g, fr, StringValue("runtime error: index out of range"))
		}
		if fr.memoPos < len(fr.memo) {
			m := fr.memo[fr.memoPos]
			fr.memoPos++
			return m.vals, nil
		}
		v, err := in.readCell(g, xv.Slice.buf.elems[xv.Slice.off+idx])
		if err != nil {
			return nil, err
		}
		fr.memo = append(fr.memo, memoEntry{vals: []Value{v}})
		fr.memoPos++
		return []Value{v}, nil
	case ValArray:
		if xv.Array == nil || idx < 0 || idx >= len(xv.Array.elems) {
			return nil, in.raisePanic(g, fr, StringValue("runtime error: index out of range"))
		}
		if fr.memoPos < len(fr.memo) {
			m := fr.memo[fr.memoPos]
			fr.memoPos++
			return m.vals, nil
		}
		v, err := in.readCell(g, xv.Array.elems[idx])
		if err != nil {
			return nil, err
		}
		fr.memo = append(fr.memo, memoEntry{vals: []Value{v}})
		fr.memoPos++
		return []Value{v}, nil
	case ValPtr:
		if xv.Ptr == nil || xv.Ptr.val.Kind != ValArray {
			return nil, in.raisePanic(g, fr, StringValue("runtime error: invalid array pointer"))
		}
		arr := xv.Ptr.val.Array
		if idx < 0 || idx >= len(arr.elems) {
			return nil, in.raisePanic(g, fr, StringValue("runtime error: index out of range"))
		}
		if fr.memoPos < len(fr.memo) {
			m := fr.memo[fr.memoPos]
			fr.memoPos++
			return m.vals, nil
		}
		v, err := in.readCell(g, arr.elems[idx])
		if err != nil {
			return nil, err
		}
		fr.memo = append(fr.memo, memoEntry{vals: []Value{v}})
		fr.memoPos++
		return []Value{v}, nil
	default:
		return nil, fmt.Errorf("interp: cannot index kind %v", xv.Kind)
	}
}

func (in *interp) evalSliceExpr(g *goroutine, fr *frame, e coreir.Expr) ([]Value, error) {
	xv, err := in.evalExpr(g, fr, *e.X)
	if err != nil {
		return nil, err
	}
	var lo, hi, mx int
	hasLo, hasHi, hasMax := e.Low != nil, e.High != nil, e.Max != nil
	if hasLo {
		lv, err := in.evalExpr(g, fr, *e.Low)
		if err != nil {
			return nil, err
		}
		lo = int(lv.asSigned())
	}
	if hasHi {
		hv, err := in.evalExpr(g, fr, *e.High)
		if err != nil {
			return nil, err
		}
		hi = int(hv.asSigned())
	}
	if hasMax {
		mv, err := in.evalExpr(g, fr, *e.Max)
		if err != nil {
			return nil, err
		}
		mx = int(mv.asSigned())
	}

	switch xv.Kind {
	case ValString:
		if !hasHi {
			hi = len(xv.Str)
		}
		if lo < 0 || hi < lo || hi > len(xv.Str) {
			return nil, in.raisePanic(g, fr, StringValue("runtime error: slice bounds out of range"))
		}
		return []Value{{Kind: ValString, Type: e.Type, Str: xv.Str[lo:hi]}}, nil
	case ValSlice:
		if xv.Slice == nil {
			if lo == 0 && (!hasHi || hi == 0) {
				return []Value{{Kind: ValSlice, Type: e.Type, Slice: &sliceVal{}}}, nil
			}
			return nil, in.raisePanic(g, fr, StringValue("runtime error: slice bounds out of range"))
		}
		curLen, curCap := xv.Slice.len, xv.Slice.cap
		if !hasHi {
			hi = curLen
		}
		if !hasMax {
			mx = curCap
		}
		if lo < 0 || hi < lo || mx < hi || mx > curCap {
			return nil, in.raisePanic(g, fr, StringValue("runtime error: slice bounds out of range"))
		}
		return []Value{{Kind: ValSlice, Type: e.Type, Slice: &sliceVal{
			buf: xv.Slice.buf,
			off: xv.Slice.off + lo,
			len: hi - lo,
			cap: mx - lo,
		}}}, nil
	case ValArray:
		curCap := len(xv.Array.elems)
		if !hasHi {
			hi = curCap
		}
		if !hasMax {
			mx = curCap
		}
		if lo < 0 || hi < lo || mx < hi || mx > curCap {
			return nil, in.raisePanic(g, fr, StringValue("runtime error: slice bounds out of range"))
		}
		buf := &sliceBuf{id: in.allocID(), elems: xv.Array.elems}
		return []Value{{Kind: ValSlice, Type: e.Type, Slice: &sliceVal{buf: buf, off: lo, len: hi - lo, cap: mx - lo}}}, nil
	default:
		return nil, fmt.Errorf("interp: cannot slice kind %v", xv.Kind)
	}
}

func (in *interp) evalTypeAssert(g *goroutine, fr *frame, e coreir.Expr) ([]Value, error) {
	xv, err := in.evalExpr(g, fr, *e.X)
	if err != nil {
		return nil, err
	}
	ok := false
	var val Value
	if xv.Kind == ValInterface && xv.Iface != nil && !xv.Iface.isNil {
		if typesEqual(in.prog, xv.Iface.dynType, e.Type) {
			ok = true
			val = in.cloneValue(xv.Iface.concrete, e.Type)
		}
	}
	if e.CommaOk {
		if !ok {
			val = in.zeroValue(e.Type)
		}
		return []Value{val, BoolValue(ok)}, nil
	}
	if !ok {
		return nil, in.raisePanic(g, fr, StringValue("interface conversion: type assertion failed"))
	}
	return []Value{val}, nil
}

func (in *interp) evalRecv(g *goroutine, fr *frame, e coreir.Expr) ([]Value, error) {
	chVal, err := in.evalExpr(g, fr, *e.X)
	if err != nil {
		return nil, err
	}
	if fr.memoPos < len(fr.memo) {
		m := fr.memo[fr.memoPos]
		fr.memoPos++
		return m.vals, nil
	}
	if chVal.Chan == nil {
		g.status = gBlockedChan
		g.blockedChan = nil
		return nil, errSuspend
	}
	var val Value
	var ok bool
	if g.hasPendingRecv {
		val = g.pendingRecvVal
		ok = g.pendingRecvOK
		g.hasPendingRecv = false
		g.pendingRecvVal = Value{}
		g.pendingRecvOK = false
		in.record(EventRecv, g.id, fmt.Sprintf("chan %d rendezvous", chVal.Chan.id))
	} else {
		val, ok, err = in.tryChanRecv(g, chVal.Chan)
		if err != nil {
			return nil, err
		}
		if !ok && !chVal.Chan.closed {
			g.status = gBlockedChan
			g.blockedChan = chVal.Chan
			g.blockedSend = false
			return nil, errSuspend
		}
	}
	res := []Value{val, BoolValue(ok)}
	fr.memo = append(fr.memo, memoEntry{vals: res})
	fr.memoPos++
	return res, nil
}

func (in *interp) evalRecover(g *goroutine, fr *frame) ([]Value, error) {
	if fr.isDefer && fr.targetPanic != nil && !fr.targetPanic.recovered && len(g.panics) > 0 && g.panics[len(g.panics)-1] == fr.targetPanic {
		fr.targetPanic.recovered = true
		in.record(EventRecover, g.id, fr.targetPanic.val.panicString())
		v := in.coerceValue(fr.targetPanic.val, coreir.Type{Kind: coreir.TypeInterface})
		return []Value{v}, nil
	}
	return []Value{{Kind: ValInterface, Iface: &ifaceVal{isNil: true}}}, nil
}

// Calls, builtins, mutex, atomics, and method dispatch.

func (in *interp) evalCallParts(g *goroutine, fr *frame, e coreir.Expr) (Value, []Value, error) {
	var fnVal Value
	if e.Fun != nil {
		fv, err := in.evalExpr(g, fr, *e.Fun)
		if err != nil {
			return Value{}, nil, err
		}
		fnVal = fv
	} else if e.CalleeSym != "" {
		fnVal = Value{Kind: ValFunc, Func: &funcVal{id: in.allocID(), sym: e.CalleeSym}}
	}
	// Multi-return forwarding: f(g()) where g returns multiple values.
	if len(e.Args) == 1 && e.Args[0].Kind == coreir.ExprCall {
		vs, err := in.evalExprMulti(g, fr, e.Args[0])
		if err != nil {
			return Value{}, nil, err
		}
		return fnVal, vs, nil
	}
	args := make([]Value, 0, len(e.Args))
	for _, a := range e.Args {
		v, err := in.evalExpr(g, fr, a)
		if err != nil {
			return Value{}, nil, err
		}
		args = append(args, v)
	}
	return fnVal, args, nil
}

func (in *interp) evalCall(g *goroutine, fr *frame, e coreir.Expr) ([]Value, error) {
	switch e.CallKind {
	case coreir.CallBuiltin:
		return in.evalBuiltin(g, fr, e)
	case coreir.CallMutexLock:
		return in.evalMutexOp(g, fr, e, true)
	case coreir.CallMutexUnlock:
		return in.evalMutexOp(g, fr, e, false)
	case coreir.CallAtomic:
		return in.evalAtomic(g, fr, e)
	}

	fnVal, args, err := in.evalCallParts(g, fr, e)
	if err != nil {
		return nil, err
	}

	if fr.memoPos < len(fr.memo) {
		m := fr.memo[fr.memoPos]
		fr.memoPos++
		return m.vals, nil
	}

	if fnVal.Kind != ValFunc || fnVal.Func == nil {
		return nil, in.raisePanic(g, fr, StringValue("runtime error: invalid memory address or nil pointer dereference"))
	}

	if _, err := in.pushCallFrame(g, fnVal, args, func(vals []Value) {
		fr.memo = append(fr.memo, memoEntry{vals: vals})
	}); err != nil {
		return nil, err
	}
	return nil, errSuspend
}

func (in *interp) resolveMethodSym(concrete Value, methodName string) (sym string, recv Value, ok bool) {
	t := concrete.Type
	var recvStrs []string
	if t.Kind == coreir.TypePtr && t.Elem != nil {
		elemSym := t.Elem.Sym
		recvStrs = append(recvStrs, "*"+elemSym, elemSym)
	} else {
		recvStrs = append(recvStrs, t.Sym, "*"+t.Sym)
	}
	suffix := "." + methodName
	for _, wantRecv := range recvStrs {
		if wantRecv == "" {
			continue
		}
		for fsym, fn := range in.prog.Funcs {
			if fn.IsMethod && strings.HasSuffix(fsym, suffix) && fn.Recv == wantRecv {
				return fsym, concrete, true
			}
		}
	}
	return "", Value{}, false
}

func (in *interp) pushCallFrame(g *goroutine, fnVal Value, args []Value, onReturn func([]Value)) (*frame, error) {
	fv := fnVal.Func
	if fv == nil {
		fr := g.currentFrame()
		if fr != nil {
			return nil, in.raisePanic(g, fr, StringValue("runtime error: invalid memory address or nil pointer dereference"))
		}
		return nil, fmt.Errorf("interp: nil function call")
	}
	if strings.HasPrefix(fv.sym, "<builtin:") && strings.HasSuffix(fv.sym, ">") {
		name := strings.TrimSuffix(strings.TrimPrefix(fv.sym, "<builtin:"), ">")
		synth := &coreir.Func{
			Sym:  fv.sym,
			Name: name,
			Body: []coreir.Stmt{},
		}
		fr := in.makeFrame(synth, nil, nil, onReturn)
		g.frames = append(g.frames, fr)
		in.execBuiltinDirect(g, fr, name, args)
		return fr, nil
	}

	sym := fv.sym
	callArgs := args
	if fv.ifaceMth != "" && fv.boundRcv != nil {
		resolved, recv, ok := in.resolveMethodSym(*fv.boundRcv, fv.ifaceMth)
		if !ok {
			return nil, fmt.Errorf("interp: method %q not found on concrete type %s", fv.ifaceMth, fv.boundRcv.Type.String())
		}
		sym = resolved
		callArgs = append([]Value{recv}, args...)
	} else if fv.boundRcv != nil {
		callArgs = append([]Value{*fv.boundRcv}, args...)
	}

	fn, ok := in.prog.Funcs[sym]
	if !ok {
		return nil, fmt.Errorf("interp: function %q not found", sym)
	}
	// Adjust receiver pointer/value representation to match fn.Recv.
	if fn.IsMethod && len(callArgs) > 0 {
		wantsPtr := strings.HasPrefix(fn.Recv, "*")
		if wantsPtr && callArgs[0].Kind != ValPtr {
			c := in.newCell(callArgs[0].Type, "")
			c.val = callArgs[0]
			elemT := callArgs[0].Type
			callArgs[0] = Value{Kind: ValPtr, Type: coreir.Type{Kind: coreir.TypePtr, Elem: &elemT}, Ptr: c}
		} else if !wantsPtr && callArgs[0].Kind == ValPtr && callArgs[0].Ptr != nil {
			rv, err := in.readCell(g, callArgs[0].Ptr)
			if err != nil {
				return nil, err
			}
			callArgs[0] = rv
		}
	}
	fr := in.makeFrame(fn, callArgs, fv.env, onReturn)
	g.frames = append(g.frames, fr)
	return fr, nil
}

func (in *interp) execBuiltinDirect(g *goroutine, fr *frame, name string, args []Value) {
	switch name {
	case "print":
		in.record(EventPrint, g.id, joinPrint(args, "", false))
	case "println":
		in.record(EventPrint, g.id, joinPrint(args, " ", true))
	case "close":
		if len(args) == 0 || args[0].Chan == nil {
			_ = in.raisePanic(g, fr, StringValue("close of nil channel"))
			return
		}
		ch := args[0].Chan
		if ch.closed {
			_ = in.raisePanic(g, fr, StringValue("close of closed channel"))
			return
		}
		ch.closed = true
		ch.closeVC = g.vc.clone()
		g.vc.inc(g.id)
		in.record(EventClose, g.id, fmt.Sprintf("chan %d", ch.id))
	case "panic":
		var pv Value
		if len(args) > 0 {
			pv = args[0]
		}
		_ = in.raisePanic(g, fr, pv)
	case "recover":
		_, _ = in.evalRecover(g, fr)
	}
}

func (in *interp) evalBuiltin(g *goroutine, fr *frame, e coreir.Expr) ([]Value, error) {
	switch e.CalleeSym {
	case "print":
		args := make([]Value, 0, len(e.Args))
		for _, a := range e.Args {
			v, err := in.evalExpr(g, fr, a)
			if err != nil {
				return nil, err
			}
			args = append(args, v)
		}
		if fr.memoPos < len(fr.memo) {
			fr.memoPos++
			return nil, nil
		}
		in.record(EventPrint, g.id, joinPrint(args, "", false))
		fr.memo = append(fr.memo, memoEntry{done: true})
		fr.memoPos++
		return nil, nil

	case "println":
		args := make([]Value, 0, len(e.Args))
		for _, a := range e.Args {
			v, err := in.evalExpr(g, fr, a)
			if err != nil {
				return nil, err
			}
			args = append(args, v)
		}
		if fr.memoPos < len(fr.memo) {
			fr.memoPos++
			return nil, nil
		}
		in.record(EventPrint, g.id, joinPrint(args, " ", true))
		fr.memo = append(fr.memo, memoEntry{done: true})
		fr.memoPos++
		return nil, nil

	case "len":
		xv, err := in.evalExpr(g, fr, e.Args[0])
		if err != nil {
			return nil, err
		}
		n := 0
		switch xv.Kind {
		case ValString:
			n = len(xv.Str)
		case ValSlice:
			if xv.Slice != nil {
				n = xv.Slice.len
			}
		case ValArray:
			if xv.Array != nil {
				n = len(xv.Array.elems)
			}
		case ValChan:
			if xv.Chan != nil {
				n = len(xv.Chan.buf)
			}
		case ValPtr:
			if xv.Ptr != nil && xv.Ptr.val.Kind == ValArray && xv.Ptr.val.Array != nil {
				n = len(xv.Ptr.val.Array.elems)
			}
		}
		return []Value{IntValue(int64(n), in.prog.PtrSize*8)}, nil

	case "cap":
		xv, err := in.evalExpr(g, fr, e.Args[0])
		if err != nil {
			return nil, err
		}
		n := 0
		switch xv.Kind {
		case ValSlice:
			if xv.Slice != nil {
				n = xv.Slice.cap
			}
		case ValArray:
			if xv.Array != nil {
				n = len(xv.Array.elems)
			}
		case ValChan:
			if xv.Chan != nil {
				n = xv.Chan.cap
			}
		case ValPtr:
			if xv.Ptr != nil && xv.Ptr.val.Kind == ValArray && xv.Ptr.val.Array != nil {
				n = len(xv.Ptr.val.Array.elems)
			}
		}
		return []Value{IntValue(int64(n), in.prog.PtrSize*8)}, nil

	case "new":
		if fr.memoPos < len(fr.memo) {
			m := fr.memo[fr.memoPos]
			fr.memoPos++
			return m.vals, nil
		}
		var et coreir.Type
		if rt := resolveType(in.prog, e.Type); rt.Kind == coreir.TypePtr && rt.Elem != nil {
			et = *rt.Elem
		}
		c := in.newCell(et, "")
		v := Value{Kind: ValPtr, Type: e.Type, Ptr: c}
		fr.memo = append(fr.memo, memoEntry{vals: []Value{v}})
		fr.memoPos++
		return []Value{v}, nil

	case "append":
		sv, err := in.evalExpr(g, fr, e.Args[0])
		if err != nil {
			return nil, err
		}
		var elems []Value
		if e.IsDDD && len(e.Args) == 2 {
			tail, err := in.evalExpr(g, fr, e.Args[1])
			if err != nil {
				return nil, err
			}
			if tail.Kind == ValString {
				for i := 0; i < len(tail.Str); i++ {
					elems = append(elems, UintValue(uint64(tail.Str[i]), 8))
				}
			} else if tail.Kind == ValSlice && tail.Slice != nil && tail.Slice.buf != nil {
				for i := 0; i < tail.Slice.len; i++ {
					ev, err := in.readCell(g, tail.Slice.buf.elems[tail.Slice.off+i])
					if err != nil {
						return nil, err
					}
					elems = append(elems, ev)
				}
			}
		} else {
			for i := 1; i < len(e.Args); i++ {
				ev, err := in.evalExpr(g, fr, e.Args[i])
				if err != nil {
					return nil, err
				}
				elems = append(elems, ev)
			}
		}
		if fr.memoPos < len(fr.memo) {
			m := fr.memo[fr.memoPos]
			fr.memoPos++
			return m.vals, nil
		}
		var et coreir.Type
		if rt := resolveType(in.prog, e.Type); rt.Elem != nil {
			et = *rt.Elem
		}
		cur := sv.Slice
		if cur == nil {
			cur = &sliceVal{}
		}
		newLen := cur.len + len(elems)
		var outSlice *sliceVal
		if cur.buf != nil && newLen <= cur.cap {
			for i, ev := range elems {
				if err := in.writeCell(g, cur.buf.elems[cur.off+cur.len+i], in.coerceValue(ev, et)); err != nil {
					return nil, err
				}
			}
			outSlice = &sliceVal{buf: cur.buf, off: cur.off, len: newLen, cap: cur.cap}
		} else {
			newCap := cur.cap * 2
			if newCap < newLen {
				newCap = newLen
			}
			buf := &sliceBuf{id: in.allocID(), elems: make([]*cell, newCap)}
			for i := 0; i < cur.len; i++ {
				ev, err := in.readCell(g, cur.buf.elems[cur.off+i])
				if err != nil {
					return nil, err
				}
				c := in.newCell(et, "")
				c.val = ev
				buf.elems[i] = c
			}
			for i := cur.len; i < newCap; i++ {
				buf.elems[i] = in.newCell(et, "")
			}
			for i, ev := range elems {
				buf.elems[cur.len+i].val = in.coerceValue(ev, et)
			}
			outSlice = &sliceVal{buf: buf, off: 0, len: newLen, cap: newCap}
		}
		res := Value{Kind: ValSlice, Type: e.Type, Slice: outSlice}
		fr.memo = append(fr.memo, memoEntry{vals: []Value{res}})
		fr.memoPos++
		return []Value{res}, nil

	case "copy":
		dst, err := in.evalExpr(g, fr, e.Args[0])
		if err != nil {
			return nil, err
		}
		src, err := in.evalExpr(g, fr, e.Args[1])
		if err != nil {
			return nil, err
		}
		if fr.memoPos < len(fr.memo) {
			m := fr.memo[fr.memoPos]
			fr.memoPos++
			return m.vals, nil
		}
		n := 0
		if dst.Slice != nil && dst.Slice.buf != nil {
			if src.Kind == ValString {
				n = dst.Slice.len
				if len(src.Str) < n {
					n = len(src.Str)
				}
				for i := 0; i < n; i++ {
					if err := in.writeCell(g, dst.Slice.buf.elems[dst.Slice.off+i], UintValue(uint64(src.Str[i]), 8)); err != nil {
						return nil, err
					}
				}
			} else if src.Slice != nil && src.Slice.buf != nil {
				n = dst.Slice.len
				if src.Slice.len < n {
					n = src.Slice.len
				}
				tmp := make([]Value, n)
				for i := 0; i < n; i++ {
					v, err := in.readCell(g, src.Slice.buf.elems[src.Slice.off+i])
					if err != nil {
						return nil, err
					}
					tmp[i] = v
				}
				for i := 0; i < n; i++ {
					if err := in.writeCell(g, dst.Slice.buf.elems[dst.Slice.off+i], tmp[i]); err != nil {
						return nil, err
					}
				}
			}
		}
		res := IntValue(int64(n), in.prog.PtrSize*8)
		fr.memo = append(fr.memo, memoEntry{vals: []Value{res}})
		fr.memoPos++
		return []Value{res}, nil

	case "clear":
		xv, err := in.evalExpr(g, fr, e.Args[0])
		if err != nil {
			return nil, err
		}
		if xv.Kind == ValSlice && xv.Slice != nil && xv.Slice.buf != nil {
			for i := 0; i < xv.Slice.len; i++ {
				c := xv.Slice.buf.elems[xv.Slice.off+i]
				if err := in.writeCell(g, c, in.zeroValue(c.typ)); err != nil {
					return nil, err
				}
			}
		}
		return nil, nil

	default:
		return nil, fmt.Errorf("interp: unsupported builtin %q", e.CalleeSym)
	}
}

func (in *interp) evalMutexOp(g *goroutine, fr *frame, e coreir.Expr, lock bool) ([]Value, error) {
	var muCell *cell
	var muDirect *mutexObj
	var err error
	if len(e.Args) > 0 {
		// Unified IR METHEXPR passes receiver pointer as Args[0].
		pv, err := in.evalExpr(g, fr, e.Args[0])
		if err != nil {
			return nil, err
		}
		if pv.Kind == ValPtr {
			muCell = pv.Ptr
		} else if pv.Kind == ValMutex {
			muDirect = pv.Mutex
		}
	} else if e.Fun != nil && e.Fun.X != nil {
		muCell, err = in.evalAddr(g, fr, *e.Fun.X)
		if err != nil {
			return nil, err
		}
	}
	if fr.memoPos < len(fr.memo) {
		fr.memoPos++
		return nil, nil
	}
	if muDirect != nil {
		return in.doMutexOp(g, fr, muDirect, lock)
	}
	if muCell == nil {
		return nil, in.raisePanic(g, fr, StringValue("runtime error: invalid mutex pointer"))
	}
	mv, err := in.readCell(g, muCell)
	if err != nil {
		return nil, err
	}
	if mv.Kind != ValMutex || mv.Mutex == nil {
		return nil, in.raisePanic(g, fr, StringValue("runtime error: invalid mutex pointer"))
	}
	return in.doMutexOp(g, fr, mv.Mutex, lock)
}

func (in *interp) doMutexOp(g *goroutine, fr *frame, mu *mutexObj, lock bool) ([]Value, error) {
	if lock {
		if mu.locked {
			g.status = gBlockedMutex
			g.blockedMu = mu
			return nil, errSuspend
		}
		mu.locked = true
		mu.owner = g.id
		if mu.relVC != nil {
			g.vc.join(mu.relVC)
		}
		g.vc.inc(g.id)
		in.record(EventMutexLock, g.id, fmt.Sprintf("mu %d", mu.id))
	} else {
		if !mu.locked {
			return nil, in.raisePanic(g, fr, StringValue("sync: unlock of unlocked mutex"))
		}
		mu.relVC = g.vc.clone()
		mu.locked = false
		mu.owner = -1
		g.vc.inc(g.id)
		in.record(EventMutexUnlock, g.id, fmt.Sprintf("mu %d", mu.id))
	}
	fr.memo = append(fr.memo, memoEntry{done: true})
	fr.memoPos++
	return nil, nil
}

func (in *interp) evalAtomic(g *goroutine, fr *frame, e coreir.Expr) ([]Value, error) {
	if len(e.Args) == 0 {
		return nil, fmt.Errorf("interp: atomic %s with no args", e.AtomicOp)
	}
	args := make([]Value, 0, len(e.Args))
	for _, a := range e.Args {
		av, err := in.evalExpr(g, fr, a)
		if err != nil {
			return nil, err
		}
		args = append(args, av)
	}
	if fr.memoPos < len(fr.memo) {
		m := fr.memo[fr.memoPos]
		fr.memoPos++
		return m.vals, nil
	}
	pv := args[0]
	if pv.Ptr == nil {
		return nil, in.raisePanic(g, fr, StringValue("runtime error: invalid memory address or nil pointer dereference"))
	}
	c := pv.Ptr
	op := e.AtomicOp
	in.record(EventAtomic, g.id, op)

	switch {
	case strings.HasPrefix(op, "Load"):
		v, err := in.atomicRead(g, c)
		if err != nil {
			return nil, err
		}
		fr.memo = append(fr.memo, memoEntry{vals: []Value{v}})
		fr.memoPos++
		return []Value{v}, nil

	case strings.HasPrefix(op, "Store"):
		if err := in.atomicWrite(g, c, args[1]); err != nil {
			return nil, err
		}
		fr.memo = append(fr.memo, memoEntry{done: true})
		fr.memoPos++
		return nil, nil

	case strings.HasPrefix(op, "Add"):
		old, err := in.atomicRead(g, c)
		if err != nil {
			return nil, err
		}
		res, err := in.evalBinaryOp(g, fr, "ADD", old, args[1], c.typ)
		if err != nil {
			return nil, err
		}
		if err := in.atomicWrite(g, c, res); err != nil {
			return nil, err
		}
		fr.memo = append(fr.memo, memoEntry{vals: []Value{res}})
		fr.memoPos++
		return []Value{res}, nil

	case strings.HasPrefix(op, "Swap"):
		old, err := in.atomicRead(g, c)
		if err != nil {
			return nil, err
		}
		if err := in.atomicWrite(g, c, args[1]); err != nil {
			return nil, err
		}
		fr.memo = append(fr.memo, memoEntry{vals: []Value{old}})
		fr.memoPos++
		return []Value{old}, nil

	case strings.HasPrefix(op, "CompareAndSwap"):
		cur, err := in.atomicRead(g, c)
		if err != nil {
			return nil, err
		}
		if in.valuesEqual(cur, args[1]) {
			if err := in.atomicWrite(g, c, args[2]); err != nil {
				return nil, err
			}
			res := []Value{BoolValue(true)}
			fr.memo = append(fr.memo, memoEntry{vals: res})
			fr.memoPos++
			return res, nil
		}
		res := []Value{BoolValue(false)}
		fr.memo = append(fr.memo, memoEntry{vals: res})
		fr.memoPos++
		return res, nil

	default:
		return nil, fmt.Errorf("interp: unsupported atomic op %q", op)
	}
}

func inferMethodRecvName(fn *coreir.Func) string {
	known := make(map[string]bool, len(fn.Params)+len(fn.Results)+len(fn.ClosureVars))
	for _, p := range fn.Params {
		known[p.Name] = true
	}
	for _, r := range fn.Results {
		known[r.Name] = true
	}
	for _, c := range fn.ClosureVars {
		known[c.Name] = true
	}
	var found string
	var walkExpr func(e *coreir.Expr)
	var walkStmt func(s coreir.Stmt)
	walkExpr = func(e *coreir.Expr) {
		if e == nil || found != "" {
			return
		}
		if e.Kind == coreir.ExprIdent && e.Class == "PPARAM" && e.Name != "" && !known[e.Name] {
			found = e.Name
			return
		}
		for _, is := range e.Init {
			walkStmt(is)
		}
		for _, child := range []*coreir.Expr{e.X, e.Y, e.Fun, e.Index, e.Low, e.High, e.Max, e.Key, e.Value, e.Len, e.Cap} {
			walkExpr(child)
		}
		for i := range e.Args {
			walkExpr(&e.Args[i])
		}
	}
	walkStmt = func(s coreir.Stmt) {
		if found != "" {
			return
		}
		for _, is := range s.Init {
			walkStmt(is)
		}
		for i := range s.Lhs {
			walkExpr(&s.Lhs[i])
		}
		for i := range s.Rhs {
			walkExpr(&s.Rhs[i])
		}
		for i := range s.Results {
			walkExpr(&s.Results[i])
		}
		for _, ep := range []*coreir.Expr{s.Target, s.Value, s.Expr, s.Cond, s.Key, s.X, s.Chan, s.Call} {
			walkExpr(ep)
		}
		if s.Post != nil {
			walkStmt(*s.Post)
		}
		for _, bs := range s.Body {
			walkStmt(bs)
		}
		for _, es := range s.Else {
			walkStmt(es)
		}
		for _, cc := range s.Cases {
			for i := range cc.List {
				walkExpr(&cc.List[i])
			}
			for _, bs := range cc.Body {
				walkStmt(bs)
			}
		}
		for _, cc := range s.CommCases {
			if cc.Comm != nil {
				walkStmt(*cc.Comm)
			}
			for _, bs := range cc.Body {
				walkStmt(bs)
			}
		}
	}
	for _, s := range fn.Body {
		walkStmt(s)
	}
	return found
}
