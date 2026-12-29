// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package smtverify

import (
	"encoding/base64"
	"encoding/binary"
	"fmt"
	"strings"

	"cmd/compile/internal/ssaexport"
)

const maxInlineDepth = 4

// FuncBinding exposes symbolic SMT-LIB2 expression names for a verified function's
// inputs, outputs, memory states, and panic/unroll reachability.
type FuncBinding struct {
	InitMem        string
	FinalMem       string
	Panicked       string
	UnrollExceeded string

	paramsByName map[string]paramInput
	paramsList   []paramInput
	results      []string
}

type paramInput struct {
	Name     string
	TypeID   int
	Kind     string
	Width    int
	Expr     string // scalar / ptr / bool
	SlicePtr string
	SliceLen string
	SliceCap string
	Regs     []int
	Offset   int64
}

// Param returns the SMT expression name for a scalar or pointer parameter.
func (fb *FuncBinding) Param(name string) string {
	p, ok := fb.paramsByName[name]
	if !ok {
		panic(fmt.Sprintf("smtverify: unknown parameter %q", name))
	}
	return p.Expr
}

// SlicePtr returns the SMT expression name for a slice parameter's data pointer.
func (fb *FuncBinding) SlicePtr(name string) string {
	p, ok := fb.paramsByName[name]
	if !ok || p.SlicePtr == "" {
		panic(fmt.Sprintf("smtverify: unknown slice parameter %q", name))
	}
	return p.SlicePtr
}

// SliceLen returns the SMT expression name for a slice parameter's length.
func (fb *FuncBinding) SliceLen(name string) string {
	p, ok := fb.paramsByName[name]
	if !ok || p.SliceLen == "" {
		panic(fmt.Sprintf("smtverify: unknown slice parameter %q", name))
	}
	return p.SliceLen
}

// SliceCap returns the SMT expression name for a slice parameter's capacity.
func (fb *FuncBinding) SliceCap(name string) string {
	p, ok := fb.paramsByName[name]
	if !ok || p.SliceCap == "" {
		panic(fmt.Sprintf("smtverify: unknown slice parameter %q", name))
	}
	return p.SliceCap
}

// Result returns the SMT expression name for the i-th return value (0-indexed).
func (fb *FuncBinding) Result(i int) string {
	if i < 0 || i >= len(fb.results) {
		panic(fmt.Sprintf("smtverify: result index %d out of range [0,%d)", i, len(fb.results)))
	}
	return fb.results[i]
}

// Contract specifies a prover-side verification obligation for a function.
type Contract struct {
	Pre                 func(*FuncBinding) string
	Post                func(*FuncBinding) string
	CheckPanicFree      bool
	MaxLoopUnroll       int
	AllowUnrollExceeded bool
}

// VerifyOptions configures bounded loop unrolling for VerifyTranslationWithOptions.
type VerifyOptions struct {
	MaxLoopUnroll       int
	AllowUnrollExceeded bool
}

// VerifyContract verifies that for all inputs satisfying c.Pre (plus Go type-derived
// memory axioms), the exported function funcName satisfies c.Post (and never panics
// if c.CheckPanicFree is true). When MaxLoopUnroll > 0 and AllowUnrollExceeded is
// false (the default), it also proves that UnrollExceeded is unreachable under Pre.
func VerifyContract(pkg *ssaexport.PackageExport, funcName string, c Contract) (Result, error) {
	fn, err := findFunc(pkg, funcName)
	if err != nil {
		return Result{}, err
	}
	typesByID := indexTypes(pkg)
	funcsByName := indexFuncs(pkg)
	globalsByName := indexGlobals(pkg)

	var sb strings.Builder
	sb.WriteString(smtPreludeFor(pkgUsesFloats(pkg)))
	sb.WriteString("(declare-const init_mem Mem)\n")

	params, err := declareParams(&sb, typesByID, fn, "p_")
	if err != nil {
		return Result{}, err
	}
	emitTypeAxioms(&sb, typesByID, params)

	symAddrs := newSymAddrTable()
	enc := &funcEncoder{
		sb:            &sb,
		pkg:           pkg,
		typesByID:     typesByID,
		funcsByName:   funcsByName,
		globalsByName: globalsByName,
		symAddrs:      symAddrs,
		prefix:        "f0_",
		spBase:        spBaseAddr,
		depth:         0,
		maxLoopUnroll: c.MaxLoopUnroll,
	}
	out, err := enc.encodeFunc(fn, params, "init_mem", "")
	if err != nil {
		return Result{}, err
	}

	binding := &FuncBinding{
		InitMem:        "init_mem",
		FinalMem:       out.finalMem,
		Panicked:       out.panicked,
		UnrollExceeded: out.unrollExceeded,
		paramsByName:   make(map[string]paramInput, len(params)),
		paramsList:     params,
		results:        out.results,
	}
	for _, p := range params {
		if p.Name != "" {
			binding.paramsByName[p.Name] = p
		}
	}

	if c.Pre != nil {
		if pre := strings.TrimSpace(c.Pre(binding)); pre != "" {
			fmt.Fprintf(&sb, "(assert %s)\n", pre)
		}
	}

	var goals []string
	if c.CheckPanicFree {
		goals = append(goals, fmt.Sprintf("(not %s)", binding.Panicked))
	}
	if c.Post != nil {
		if post := strings.TrimSpace(c.Post(binding)); post != "" {
			goals = append(goals, post)
		}
	}
	if len(goals) == 0 {
		return Result{}, fmt.Errorf("contract specifies neither CheckPanicFree nor Post")
	}

	if c.AllowUnrollExceeded {
		fmt.Fprintf(&sb, "(assert (not %s))\n", binding.UnrollExceeded)
	} else {
		goals = append(goals, fmt.Sprintf("(not %s)", binding.UnrollExceeded))
	}

	goal := goals[0]
	if len(goals) > 1 {
		goal = "(and " + strings.Join(goals, " ") + ")"
	}
	fmt.Fprintf(&sb, "(assert (not %s))\n", goal)
	sb.WriteString("(check-sat)\n(get-model)\n")
	return RunZ3(sb.String())
}

// VerifyTranslation proves semantic equivalence between two single-phase exports
// of the same function (e.g. decompose user vs early fuse, or decompose builtin vs
// pre-writebarrier), checking panic reachability, all return values, and caller-visible
// memory (outside the function's SP stack frame).
func VerifyTranslation(pkgA, pkgB *ssaexport.PackageExport, funcName string) (Result, error) {
	return VerifyTranslationWithOptions(pkgA, pkgB, funcName, VerifyOptions{})
}

// VerifyTranslationWithOptions is like VerifyTranslation, with configurable
// bounded loop unrolling options.
func VerifyTranslationWithOptions(pkgA, pkgB *ssaexport.PackageExport, funcName string, opts VerifyOptions) (Result, error) {
	fnA, err := findFunc(pkgA, funcName)
	if err != nil {
		return Result{}, fmt.Errorf("pkgA: %w", err)
	}
	fnB, err := findFunc(pkgB, funcName)
	if err != nil {
		return Result{}, fmt.Errorf("pkgB: %w", err)
	}
	typesA := indexTypes(pkgA)
	typesB := indexTypes(pkgB)

	var sb strings.Builder
	sb.WriteString(smtPreludeFor(pkgUsesFloats(pkgA) || pkgUsesFloats(pkgB)))
	sb.WriteString("(declare-const init_mem Mem)\n")

	paramsA, err := declareParams(&sb, typesA, fnA, "p_")
	if err != nil {
		return Result{}, err
	}
	emitTypeAxioms(&sb, typesA, paramsA)

	// Map shared symbolic params for fnB (same order/names/kinds).
	paramsB := make([]paramInput, len(paramsA))
	copy(paramsB, paramsA)
	for i := range paramsB {
		if i < len(fnB.Params) {
			paramsB[i].TypeID = fnB.Params[i].TypeID
			paramsB[i].Regs = fnB.Params[i].Regs
			paramsB[i].Offset = fnB.Params[i].Offset
			if fnB.Params[i].Name != "" {
				paramsB[i].Name = fnB.Params[i].Name
			}
		}
	}

	symAddrs := newSymAddrTable()
	encA := &funcEncoder{
		sb:            &sb,
		pkg:           pkgA,
		typesByID:     typesA,
		funcsByName:   indexFuncs(pkgA),
		globalsByName: indexGlobals(pkgA),
		symAddrs:      symAddrs,
		prefix:        "a_",
		spBase:        spBaseAddr,
		depth:         0,
		maxLoopUnroll: opts.MaxLoopUnroll,
	}
	outA, err := encA.encodeFunc(fnA, paramsA, "init_mem", "")
	if err != nil {
		return Result{}, fmt.Errorf("encode pkgA (%s): %w", pkgA.Phase, err)
	}

	encB := &funcEncoder{
		sb:            &sb,
		pkg:           pkgB,
		typesByID:     typesB,
		funcsByName:   indexFuncs(pkgB),
		globalsByName: indexGlobals(pkgB),
		symAddrs:      symAddrs,
		prefix:        "b_",
		spBase:        spBaseAddr,
		depth:         0,
		maxLoopUnroll: opts.MaxLoopUnroll,
	}
	outB, err := encB.encodeFunc(fnB, paramsB, "init_mem", "")
	if err != nil {
		return Result{}, fmt.Errorf("encode pkgB (%s): %w", pkgB.Phase, err)
	}

	if len(outA.results) != len(outB.results) {
		return Result{}, fmt.Errorf("result count mismatch: pkgA has %d, pkgB has %d", len(outA.results), len(outB.results))
	}

	// Skolemized caller-visible address strictly outside SP stack frames.
	sb.WriteString("(declare-const check_addr (_ BitVec 64))\n")
	fmt.Fprintf(&sb, "(assert (bvult check_addr %s))\n", bvHex64(spRegionLo))

	// Check if any observable behavior can diverge:
	// 1. UnrollExceeded behavior differs (or either exceeds when !AllowUnrollExceeded), OR
	// 2. Within unroll bound: panic reachability differs, OR
	// 3. Within unroll bound and neither panics: any return value or caller-visible memory differs.
	var diffs []string
	if !opts.AllowUnrollExceeded {
		diffs = append(diffs, outA.unrollExceeded, outB.unrollExceeded)
	} else {
		diffs = append(diffs, fmt.Sprintf("(not (= %s %s))", outA.unrollExceeded, outB.unrollExceeded))
	}

	withinBound := fmt.Sprintf("(and (not %s) (not %s))", outA.unrollExceeded, outB.unrollExceeded)
	diffs = append(diffs, fmt.Sprintf("(and %s (not (= %s %s)))", withinBound, outA.panicked, outB.panicked))

	var nonPanicDiffs []string
	for i := range outA.results {
		nonPanicDiffs = append(nonPanicDiffs, fmt.Sprintf("(not (= %s %s))", outA.results[i], outB.results[i]))
	}
	nonPanicDiffs = append(nonPanicDiffs, fmt.Sprintf("(not (= (select %s check_addr) (select %s check_addr)))", outA.finalMem, outB.finalMem))

	diffs = append(diffs, fmt.Sprintf("(and %s (not %s) (not %s) (or %s))",
		withinBound, outA.panicked, outB.panicked, strings.Join(nonPanicDiffs, " ")))

	fmt.Fprintf(&sb, "(assert (or %s))\n", strings.Join(diffs, " "))
	sb.WriteString("(check-sat)\n(get-model)\n")
	return RunZ3(sb.String())
}

func findFunc(pkg *ssaexport.PackageExport, name string) (*ssaexport.FuncExport, error) {
	for i := range pkg.Funcs {
		if pkg.Funcs[i].Name == name || pkg.Funcs[i].GoName == name {
			return &pkg.Funcs[i], nil
		}
	}
	return nil, fmt.Errorf("function %q not found in package %q", name, pkg.PkgPath)
}

func indexTypes(pkg *ssaexport.PackageExport) map[int]ssaexport.TypeDesc {
	m := make(map[int]ssaexport.TypeDesc, len(pkg.Types))
	for _, t := range pkg.Types {
		m[t.ID] = t
	}
	return m
}

func indexFuncs(pkg *ssaexport.PackageExport) map[string]*ssaexport.FuncExport {
	m := make(map[string]*ssaexport.FuncExport, len(pkg.Funcs))
	for i := range pkg.Funcs {
		fn := &pkg.Funcs[i]
		m[fn.Name] = fn
	}
	return m
}

func indexGlobals(pkg *ssaexport.PackageExport) map[string]ssaexport.GlobalDesc {
	m := make(map[string]ssaexport.GlobalDesc, len(pkg.Globals))
	for _, g := range pkg.Globals {
		m[g.Name] = g
	}
	return m
}

type symAddrTable struct {
	addrs         map[string]uint64
	byAddr        map[uint64]string
	rodataEmitted map[string]bool
	nextAddr      uint64
}

func newSymAddrTable() *symAddrTable {
	return &symAddrTable{
		addrs:         make(map[string]uint64),
		byAddr:        make(map[uint64]string),
		rodataEmitted: make(map[string]bool),
		nextAddr:      sbBaseAddr,
	}
}

func (t *symAddrTable) ensureRodataInit(sb *strings.Builder, gd ssaexport.GlobalDesc, addr uint64, globalsByName map[string]ssaexport.GlobalDesc) error {
	if gd.Kind != "rodata" || (gd.DataBase64 == "" && len(gd.Relocs) == 0) || t.rodataEmitted[gd.Name] {
		return nil
	}
	var data []byte
	if gd.DataBase64 != "" {
		var err error
		data, err = base64.StdEncoding.DecodeString(gd.DataBase64)
		if err != nil {
			return fmt.Errorf("decode rodata %q: %w", gd.Name, err)
		}
	}
	if int(gd.Size) > len(data) {
		padded := make([]byte, gd.Size)
		copy(padded, data)
		data = padded
	}
	skipByte := make([]bool, len(data))
	for _, r := range gd.Relocs {
		if r.Offset < 0 || int(r.Offset) >= len(data) {
			continue
		}
		if r.Type == "R_ADDR" && r.Sym != "" && r.Size == 8 && int(r.Offset)+8 <= len(data) {
			var rSize int64
			if rg, ok := globalsByName[r.Sym]; ok {
				rSize = rg.Size
			}
			targetAddr := t.addrOf(r.Sym, rSize) + uint64(r.Add)
			binary.LittleEndian.PutUint64(data[r.Offset:r.Offset+8], targetAddr)
			continue
		}
		end := int(r.Offset) + int(r.Size)
		if end > len(data) {
			end = len(data)
		}
		for j := int(r.Offset); j < end; j++ {
			skipByte[j] = true
		}
	}
	t.rodataEmitted[gd.Name] = true
	for i, b := range data {
		if skipByte[i] {
			continue
		}
		fmt.Fprintf(sb, "(assert (= (select init_mem %s) #x%02x))\n", bvHex64(addr+uint64(i)), b)
	}
	return nil
}

func (t *symAddrTable) addrOf(sym string, size int64) uint64 {
	if a, ok := t.addrs[sym]; ok {
		return a
	}
	a := t.nextAddr
	stride := uint64(0x1000)
	if size > 0 {
		aligned := (uint64(size) + 0xfff) &^ 0xfff
		if aligned > stride {
			stride = aligned
		}
	}
	t.nextAddr += stride
	t.addrs[sym] = a
	t.byAddr[a] = sym
	return a
}

func sanitizeSMTIdent(s string) string {
	var b strings.Builder
	for _, r := range s {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '_' {
			b.WriteRune(r)
		} else {
			b.WriteByte('_')
		}
	}
	if b.Len() == 0 {
		return "anon"
	}
	return b.String()
}

func typeBitWidth(td ssaexport.TypeDesc) (int, bool) {
	switch td.Kind {
	case "bool":
		return 1, true
	case "int8", "uint8":
		return 8, true
	case "int16", "uint16":
		return 16, true
	case "int32", "uint32":
		return 32, true
	case "int64", "uint64", "int", "uint", "uintptr", "ptr", "unsafe.Pointer", "func":
		return 64, true
	default:
		if td.Size == 1 || td.Size == 2 || td.Size == 4 || td.Size == 8 {
			return int(td.Size * 8), true
		}
		return 0, false
	}
}

func declareParams(sb *strings.Builder, typesByID map[int]ssaexport.TypeDesc, fn *ssaexport.FuncExport, prefix string) ([]paramInput, error) {
	out := make([]paramInput, len(fn.Params))
	for i, p := range fn.Params {
		td := typesByID[p.TypeID]
		stem := fmt.Sprintf("%s%d_%s", prefix, i, sanitizeSMTIdent(p.Name))
		pi := paramInput{
			Name:   p.Name,
			TypeID: p.TypeID,
			Kind:   td.Kind,
			Regs:   p.Regs,
			Offset: p.Offset,
		}
		switch td.Kind {
		case "slice":
			pi.SlicePtr = stem + "_ptr"
			pi.SliceLen = stem + "_len"
			pi.SliceCap = stem + "_cap"
			fmt.Fprintf(sb, "(declare-const %s (_ BitVec 64))\n", pi.SlicePtr)
			fmt.Fprintf(sb, "(declare-const %s (_ BitVec 64))\n", pi.SliceLen)
			fmt.Fprintf(sb, "(declare-const %s (_ BitVec 64))\n", pi.SliceCap)
		case "string":
			pi.SlicePtr = stem + "_ptr"
			pi.SliceLen = stem + "_len"
			fmt.Fprintf(sb, "(declare-const %s (_ BitVec 64))\n", pi.SlicePtr)
			fmt.Fprintf(sb, "(declare-const %s (_ BitVec 64))\n", pi.SliceLen)
		case "bool":
			pi.Width = 1
			pi.Expr = stem
			fmt.Fprintf(sb, "(declare-const %s Bool)\n", pi.Expr)
		case "float32":
			pi.Width = 32
			pi.Expr = stem
			fmt.Fprintf(sb, "(declare-const %s Float32)\n", pi.Expr)
		case "float64":
			pi.Width = 64
			pi.Expr = stem
			fmt.Fprintf(sb, "(declare-const %s Float64)\n", pi.Expr)
		default:
			w, ok := typeBitWidth(td)
			if !ok {
				return nil, fmt.Errorf("unsupported parameter %q of type %q (kind=%s)", p.Name, td.Name, td.Kind)
			}
			pi.Width = w
			pi.Expr = stem
			fmt.Fprintf(sb, "(declare-const %s (_ BitVec %d))\n", pi.Expr, w)
		}
		out[i] = pi
	}
	return out, nil
}

type valRep struct {
	expr       string   // SMT expression for scalar, bool, float, ptr, mem
	isBool     bool
	isMem      bool
	isFloat    bool
	width      int
	isSlice    bool
	slicePtr   string
	sliceLen   string
	sliceCap   string
	isTuple    bool
	tupleElems []valRep // for tuple / results / MakeResult
	symName    string   // if known static symbol address (for closure/call resolution)
	constAddr  uint64   // if known constant stack/global address
	hasConst   bool
}

func (r valRep) smtSort() string {
	switch {
	case r.isMem:
		return "Mem"
	case r.isBool:
		return "Bool"
	case r.isFloat:
		return fpSort(r.width)
	case r.width > 0:
		return fmt.Sprintf("(_ BitVec %d)", r.width)
	default:
		return "(_ BitVec 64)"
	}
}

type funcOut struct {
	results        []string
	finalMem       string
	panicked       string
	unrollExceeded string
}

type localSlotKey struct {
	class  string
	name   string
	offset int64
}

type funcEncoder struct {
	sb            *strings.Builder
	pkg           *ssaexport.PackageExport
	typesByID     map[int]ssaexport.TypeDesc
	funcsByName   map[string]*ssaexport.FuncExport
	globalsByName map[string]ssaexport.GlobalDesc
	symAddrs      *symAddrTable

	prefix        string
	spBase        uint64
	depth         int
	maxLoopUnroll int

	// Per-function stack slot allocation for LocalAddr (before stackalloc).
	// Starts at e.spBase + 0x10000 so it never collides with positive SP + Offset stack slots.
	localSlots  map[localSlotKey]uint64
	nextSlotOff uint64
	inlineSeq   int
	unrollConds []string
}

func (e *funcEncoder) localSlotAddr(class, name string, offset int64, typeID int) uint64 {
	if e.localSlots == nil {
		e.localSlots = make(map[localSlotKey]uint64)
		e.nextSlotOff = 0x10000
	}
	key := localSlotKey{class: class, name: name, offset: offset}
	if addr, ok := e.localSlots[key]; ok {
		return addr
	}
	size := uint64(16)
	if td, ok := e.typesByID[typeID]; ok && td.Size > 0 {
		s := uint64(td.Size)
		// Align up to 16 bytes.
		s = (s + 15) &^ 15
		if s > size {
			size = s
		}
	}
	addr := e.spBase + e.nextSlotOff
	e.nextSlotOff += size
	e.localSlots[key] = addr
	return addr
}

func (e *funcEncoder) encodeFunc(fn *ssaexport.FuncExport, params []paramInput, initMem string, closureCtx string) (funcOut, error) {
	if len(fn.Blocks) == 0 {
		return funcOut{}, fmt.Errorf("function %q has no blocks", fn.Name)
	}

	var err error
	fn, err = unrollLoops(fn, e.maxLoopUnroll)
	if err != nil {
		return funcOut{}, err
	}

	blocksByID := make(map[int]*ssaexport.BlockDesc, len(fn.Blocks))
	for i := range fn.Blocks {
		b := &fn.Blocks[i]
		blocksByID[b.ID] = b
	}

	order, err := topoSortBlocks(fn.EntryBlock, blocksByID)
	if err != nil {
		return funcOut{}, fmt.Errorf("%s: %w", fn.Name, err)
	}

	vals := make(map[int]valRep)
	reach := make(map[int]string, len(order))
	// Flow- and path-sensitive map: memExpr -> (constAddr -> symName).
	memSyms := make(map[string]map[uint64]string)

	var panicConds []string
	e.unrollConds = nil
	type retSite struct {
		cond    string
		results []valRep
		mem     string
	}
	var retSites []retSite

	// Helper: condition that edge pred -> curr is taken, given pred is reached.
	edgeCond := func(predID, succIdx int) (string, error) {
		pb := blocksByID[predID]
		switch pb.Kind {
		case "Plain":
			return "true", nil
		case "If":
			if len(pb.Controls) == 0 {
				return "", fmt.Errorf("If block b%d has no control value", predID)
			}
			c := vals[pb.Controls[0]].expr
			if succIdx == 0 {
				return c, nil
			}
			return fmt.Sprintf("(not %s)", c), nil
		case "First":
			// First always prefers Succs[0]; Succs[1] is dead/uncommon.
			if succIdx == 0 {
				return "true", nil
			}
			return "false", nil
		default:
			return "", fmt.Errorf("unsupported block kind %q in b%d", pb.Kind, predID)
		}
	}

	for _, bid := range order {
		b := blocksByID[bid]
		switch b.Kind {
		case "Plain", "If", "First", "Ret", "Exit", "UnrollExceeded":
			// Supported block kinds.
		default:
			return funcOut{}, fmt.Errorf("%s b%d: unsupported block kind %q in v1 smtverify", fn.Name, bid, b.Kind)
		}

		// Compute block reachability condition.
		reachName := fmt.Sprintf("%sreach_b%d", e.prefix, bid)
		if bid == fn.EntryBlock {
			fmt.Fprintf(e.sb, "(define-fun %s () Bool true)\n", reachName)
		} else {
			var inConds []string
			for _, pred := range b.Preds {
				pr, ok := reach[pred.BlockID]
				if !ok {
					continue
				}
				ec, err := edgeCond(pred.BlockID, pred.Index)
				if err != nil {
					return funcOut{}, fmt.Errorf("%s b%d: %w", fn.Name, bid, err)
				}
				if ec == "false" {
					continue
				}
				if ec == "true" {
					inConds = append(inConds, pr)
				} else {
					inConds = append(inConds, fmt.Sprintf("(and %s %s)", pr, ec))
				}
			}
			var rhs string
			switch len(inConds) {
			case 0:
				rhs = "false"
			case 1:
				rhs = inConds[0]
			default:
				rhs = "(or " + strings.Join(inConds, " ") + ")"
			}
			fmt.Fprintf(e.sb, "(define-fun %s () Bool %s)\n", reachName, rhs)
		}
		reach[bid] = reachName

		// Encode values in intra-block dependency order (values are unordered before schedule).
		orderedVals := topoSortBlockValues(b.Values)
		for _, v := range orderedVals {
			vr, pCond, err := e.encodeValue(v, b, fn, params, initMem, closureCtx, vals, reach, edgeCond, memSyms)
			if err != nil {
				return funcOut{}, fmt.Errorf("%s b%d v%d (%s): %w", fn.Name, bid, v.ID, v.Op, err)
			}
			vals[v.ID] = vr
			if pCond != "" {
				panicConds = append(panicConds, fmt.Sprintf("(and %s %s)", reachName, pCond))
			}
		}

		// Handle block terminators.
		switch b.Kind {
		case "Exit":
			panicConds = append(panicConds, reachName)
		case "UnrollExceeded":
			e.unrollConds = append(e.unrollConds, reachName)
		case "Ret":
			var regRes []valRep
			retMem := initMem
			if len(b.Controls) > 0 {
				ctrl := vals[b.Controls[0]]
				if ctrl.isMem {
					retMem = ctrl.expr
				} else if ctrl.isTuple && len(ctrl.tupleElems) > 0 {
					last := ctrl.tupleElems[len(ctrl.tupleElems)-1]
					regRes = ctrl.tupleElems[:len(ctrl.tupleElems)-1]
					retMem = last.expr
				} else {
					return funcOut{}, fmt.Errorf("%s b%d: unexpected Ret control v%d", fn.Name, bid, b.Controls[0])
				}
			}
			res, err := e.assembleRetResults(fn, bid, regRes, retMem)
			if err != nil {
				return funcOut{}, err
			}
			retSites = append(retSites, retSite{cond: reachName, results: res, mem: retMem})
		}
	}

	// Combine panic conditions.
	panicName := fmt.Sprintf("%spanicked", e.prefix)
	switch len(panicConds) {
	case 0:
		fmt.Fprintf(e.sb, "(define-fun %s () Bool false)\n", panicName)
	case 1:
		fmt.Fprintf(e.sb, "(define-fun %s () Bool %s)\n", panicName, panicConds[0])
	default:
		fmt.Fprintf(e.sb, "(define-fun %s () Bool (or %s))\n", panicName, strings.Join(panicConds, " "))
	}

	// Combine unroll-exceeded conditions.
	unrollName := fmt.Sprintf("%sunroll_exceeded", e.prefix)
	switch len(e.unrollConds) {
	case 0:
		fmt.Fprintf(e.sb, "(define-fun %s () Bool false)\n", unrollName)
	case 1:
		fmt.Fprintf(e.sb, "(define-fun %s () Bool %s)\n", unrollName, e.unrollConds[0])
	default:
		fmt.Fprintf(e.sb, "(define-fun %s () Bool (or %s))\n", unrollName, strings.Join(e.unrollConds, " "))
	}

	// Combine return sites (memory and results) via nested ite.
	finalMemName := fmt.Sprintf("%sfinal_mem", e.prefix)
	if len(retSites) == 0 {
		fmt.Fprintf(e.sb, "(define-fun %s () Mem %s)\n", finalMemName, initMem)
		return funcOut{finalMem: finalMemName, panicked: panicName, unrollExceeded: unrollName}, nil
	}

	memExpr := retSites[len(retSites)-1].mem
	for i := len(retSites) - 2; i >= 0; i-- {
		memExpr = fmt.Sprintf("(ite %s %s %s)", retSites[i].cond, retSites[i].mem, memExpr)
	}
	fmt.Fprintf(e.sb, "(define-fun %s () Mem %s)\n", finalMemName, memExpr)

	numRes := len(retSites[0].results)
	resNames := make([]string, numRes)
	for ri := 0; ri < numRes; ri++ {
		resName := fmt.Sprintf("%sres_%d", e.prefix, ri)
		resExpr := retSites[len(retSites)-1].results[ri].expr
		for i := len(retSites) - 2; i >= 0; i-- {
			resExpr = fmt.Sprintf("(ite %s %s %s)", retSites[i].cond, retSites[i].results[ri].expr, resExpr)
		}
		sample := retSites[0].results[ri]
		fmt.Fprintf(e.sb, "(define-fun %s () %s %s)\n", resName, sample.smtSort(), resExpr)
		resNames[ri] = resName
	}

	return funcOut{
		results:        resNames,
		finalMem:       finalMemName,
		panicked:       panicName,
		unrollExceeded: unrollName,
	}, nil
}

func (e *funcEncoder) assembleRetResults(fn *ssaexport.FuncExport, bid int, regRes []valRep, retMem string) ([]valRep, error) {
	if len(fn.Results) == 0 {
		return regRes, nil
	}
	allSingleReg := true
	anyHasReg := false
	for _, r := range fn.Results {
		if len(r.Regs) > 0 {
			anyHasReg = true
		}
		if len(r.Regs) != 1 {
			allSingleReg = false
		}
	}
	// Fast-path only when every result occupies exactly one register (or in synthetic
	// unit tests where Regs are unpopulated and MakeResult provides all results).
	if (allSingleReg || !anyHasReg) && len(regRes) == len(fn.Results) {
		return regRes, nil
	}

	out := make([]valRep, 0, len(fn.Results))
	regIdx := 0
	for i, r := range fn.Results {
		if len(r.Regs) > 0 {
			if len(r.Regs) == 1 {
				if regIdx >= len(regRes) {
					return nil, fmt.Errorf("%s b%d: missing register result %d (%q) in MakeResult", fn.Name, bid, i, r.Name)
				}
				out = append(out, regRes[regIdx])
				regIdx++
			} else if regIdx < len(regRes) && regRes[regIdx].isSlice {
				s := regRes[regIdx]
				out = append(out,
					valRep{expr: s.slicePtr, width: 64},
					valRep{expr: s.sliceLen, width: 64},
					valRep{expr: s.sliceCap, width: 64},
				)
				regIdx++
			} else if regIdx+len(r.Regs) <= len(regRes) {
				out = append(out, regRes[regIdx:regIdx+len(r.Regs)]...)
				regIdx += len(r.Regs)
			} else {
				return nil, fmt.Errorf("%s b%d: insufficient MakeResult entries for multi-reg result %d (%q, regs=%d)", fn.Name, bid, i, r.Name, len(r.Regs))
			}
			continue
		}

		// Stack-allocated PPARAMOUT result.
		var slotAddr uint64
		if r.Name != "" {
			if addr, ok := e.localSlots[localSlotKey{class: "PPARAMOUT", name: r.Name, offset: r.Offset}]; ok {
				slotAddr = addr
			} else if r.Offset != 0 {
				if addr, ok := e.localSlots[localSlotKey{class: "PPARAMOUT", name: r.Name, offset: 0}]; ok {
					slotAddr = addr
				}
			}
		}
		if slotAddr == 0 {
			if r.Offset >= 0 {
				slotAddr = e.spBase + uint64(r.Offset)
			} else {
				return nil, fmt.Errorf("%s b%d: unsupported stack-returned results (result %d %q has negative offset %d)", fn.Name, bid, i, r.Name, r.Offset)
			}
		}
		vr, err := e.loadStackResult(retMem, slotAddr, r.TypeID, fmt.Sprintf("%sb%d_sret%d", e.prefix, bid, i))
		if err != nil {
			return nil, fmt.Errorf("%s b%d: unsupported stack-returned results: %w", fn.Name, bid, err)
		}
		out = append(out, vr)
	}
	if regIdx != len(regRes) {
		return nil, fmt.Errorf("%s b%d: MakeResult count mismatch (consumed %d of %d register results)", fn.Name, bid, regIdx, len(regRes))
	}
	return out, nil
}

func (e *funcEncoder) loadStackResult(memExpr string, addr uint64, typeID int, name string) (valRep, error) {
	td := e.typesByID[typeID]
	addrHex := bvHex64(addr)
	switch td.Kind {
	case "bool":
		return e.defineNamed(name, fmt.Sprintf("(loadBool %s %s)", memExpr, addrHex), true, false, 1), nil
	case "float32":
		fmt.Fprintf(e.sb, "(define-fun %s () Float32 ((_ to_fp 8 24) (load32 %s %s)))\n", name, memExpr, addrHex)
		return valRep{expr: name, isFloat: true, width: 32}, nil
	case "float64":
		fmt.Fprintf(e.sb, "(define-fun %s () Float64 ((_ to_fp 11 53) (load64 %s %s)))\n", name, memExpr, addrHex)
		return valRep{expr: name, isFloat: true, width: 64}, nil
	default:
		w, ok := typeBitWidth(td)
		if !ok || (w != 8 && w != 16 && w != 32 && w != 64) {
			return valRep{}, fmt.Errorf("composite type %q (kind=%s, size=%d)", td.Name, td.Kind, td.Size)
		}
		return e.defineNamed(name, fmt.Sprintf("(load%d %s %s)", w, memExpr, addrHex), false, false, w), nil
	}
}

// topoSortBlocks computes a topological ordering of reachable blocks from entryID.
// Returns an error if the CFG contains a cycle.
func topoSortBlocks(entryID int, blocksByID map[int]*ssaexport.BlockDesc) ([]int, error) {
	const (
		unvisited = 0
		visiting  = 1
		visited   = 2
	)
	state := make(map[int]int, len(blocksByID))
	var post []int

	var dfs func(id int) error
	dfs = func(id int) error {
		state[id] = visiting
		b, ok := blocksByID[id]
		if !ok {
			return fmt.Errorf("missing block b%d", id)
		}
		for _, s := range b.Succs {
			switch state[s.BlockID] {
			case visiting:
				return fmt.Errorf("cyclic CFG not supported in v1 smtverify (back-edge b%d -> b%d)", id, s.BlockID)
			case unvisited:
				if err := dfs(s.BlockID); err != nil {
					return err
				}
			}
		}
		state[id] = visited
		post = append(post, id)
		return nil
	}

	if err := dfs(entryID); err != nil {
		return nil, err
	}
	// Reverse postorder.
	for i, j := 0, len(post)-1; i < j; i, j = i+1, j-1 {
		post[i], post[j] = post[j], post[i]
	}
	return post, nil
}

// topoSortBlockValues orders a block's values so every intra-block argument is
// encoded before its consumer (Generic SSA values are unordered before schedule).
func topoSortBlockValues(values []ssaexport.ValueDesc) []*ssaexport.ValueDesc {
	inBlock := make(map[int]*ssaexport.ValueDesc, len(values))
	for i := range values {
		v := &values[i]
		inBlock[v.ID] = v
	}
	visited := make(map[int]bool, len(values))
	out := make([]*ssaexport.ValueDesc, 0, len(values))

	// Encode Phis first (their args come from predecessor blocks).
	for i := range values {
		v := &values[i]
		if v.Op == "Phi" {
			visited[v.ID] = true
			out = append(out, v)
		}
	}

	var visit func(v *ssaexport.ValueDesc)
	visit = func(v *ssaexport.ValueDesc) {
		if visited[v.ID] {
			return
		}
		visited[v.ID] = true
		for _, aid := range v.Args {
			if dep, ok := inBlock[aid]; ok && !visited[dep.ID] {
				visit(dep)
			}
		}
		out = append(out, v)
	}
	for i := range values {
		visit(&values[i])
	}
	return out
}

func (e *funcEncoder) bindParam(v *ssaexport.ValueDesc, params []paramInput) (valRep, error) {
	td := e.typesByID[v.TypeID]
	var name string
	var subOff int64
	if v.Aux != nil {
		switch v.Aux.Kind {
		case "ir_name":
			name = v.Aux.Name
			subOff = v.AuxInt
		case "name_offset":
			name = v.Aux.Name
			subOff = v.Aux.Offset
		}
	}

	// Match by parameter name first (excluding blank "_" parameters).
	var matched *paramInput
	if name != "" && name != "_" {
		for i := range params {
			if params[i].Name == name {
				matched = &params[i]
				break
			}
		}
	}
	// Fallback: match by ABI register index for ArgIntReg/ArgFloatReg.
	// ArgFloatReg.AuxInt is 0-based among float registers (X0, X1, ...), whereas
	// ABIParamDesc.Regs stores raw abi.RegIndex (where float regs follow int regs).
	if matched == nil && v.Op == "ArgFloatReg" {
		regIdx := int(v.AuxInt)
		floatRegCursor := 0
		for i := range params {
			if !isFloatTypeKind(params[i].Kind) || len(params[i].Regs) == 0 {
				continue
			}
			if regIdx >= floatRegCursor && regIdx < floatRegCursor+len(params[i].Regs) {
				matched = &params[i]
				subOff = int64((regIdx - floatRegCursor) * 8)
				break
			}
			floatRegCursor += len(params[i].Regs)
		}
	}
	if matched == nil && v.Op == "ArgIntReg" {
		regIdx := int(v.AuxInt)
		for i := range params {
			if isFloatTypeKind(params[i].Kind) {
				continue
			}
			for ri, r := range params[i].Regs {
				if r == regIdx {
					matched = &params[i]
					subOff = int64(ri * 8)
					break
				}
			}
			if matched != nil {
				break
			}
		}
	}
	if matched == nil {
		return valRep{}, fmt.Errorf("cannot bind %s (aux=%+v, auxInt=%d) to any function parameter", v.Op, v.Aux, v.AuxInt)
	}

	switch matched.Kind {
	case "slice":
		if td.Kind == "slice" {
			return valRep{
				isSlice:  true,
				slicePtr: matched.SlicePtr,
				sliceLen: matched.SliceLen,
				sliceCap: matched.SliceCap,
			}, nil
		}
		switch subOff {
		case 0:
			return valRep{expr: matched.SlicePtr, width: 64}, nil
		case 8:
			return valRep{expr: matched.SliceLen, width: 64}, nil
		case 16:
			return valRep{expr: matched.SliceCap, width: 64}, nil
		default:
			return valRep{}, fmt.Errorf("unexpected slice sub-offset %d for param %q", subOff, matched.Name)
		}
	case "string":
		switch subOff {
		case 0:
			return valRep{expr: matched.SlicePtr, width: 64}, nil
		case 8:
			return valRep{expr: matched.SliceLen, width: 64}, nil
		default:
			return valRep{}, fmt.Errorf("unexpected string sub-offset %d for param %q", subOff, matched.Name)
		}
	case "bool":
		return valRep{expr: matched.Expr, isBool: true, width: 1}, nil
	case "float32":
		return valRep{expr: matched.Expr, isFloat: true, width: 32}, nil
	case "float64":
		return valRep{expr: matched.Expr, isFloat: true, width: 64}, nil
	default:
		return valRep{expr: matched.Expr, width: matched.Width}, nil
	}
}

func (e *funcEncoder) defineNamed(name, expr string, isBool, isMem bool, width int) valRep {
	var sortStr string
	switch {
	case isMem:
		sortStr = "Mem"
	case isBool:
		sortStr = "Bool"
	default:
		sortStr = fmt.Sprintf("(_ BitVec %d)", width)
	}
	fmt.Fprintf(e.sb, "(define-fun %s () %s %s)\n", name, sortStr, expr)
	return valRep{expr: name, isBool: isBool, isMem: isMem, width: width}
}

func (e *funcEncoder) defineVal(v *ssaexport.ValueDesc, expr string, isBool, isMem bool, width int) valRep {
	return e.defineNamed(fmt.Sprintf("%sv%d", e.prefix, v.ID), expr, isBool, isMem, width)
}

func (e *funcEncoder) defineFloatVal(v *ssaexport.ValueDesc, expr string, width int) valRep {
	name := fmt.Sprintf("%sv%d", e.prefix, v.ID)
	fmt.Fprintf(e.sb, "(define-fun %s () %s %s)\n", name, fpSort(width), expr)
	return valRep{expr: name, isFloat: true, width: width}
}

func cloneSymMap(m map[uint64]string) map[uint64]string {
	if len(m) == 0 {
		return nil
	}
	out := make(map[uint64]string, len(m))
	for k, v := range m {
		out[k] = v
	}
	return out
}

func (e *funcEncoder) encodeValue(
	v *ssaexport.ValueDesc,
	b *ssaexport.BlockDesc,
	fn *ssaexport.FuncExport,
	params []paramInput,
	initMem string,
	closureCtx string,
	vals map[int]valRep,
	reach map[int]string,
	edgeCond func(predID, succIdx int) (string, error),
	memSyms map[string]map[uint64]string,
) (valRep, string, error) {
	td := e.typesByID[v.TypeID]
	arg := func(i int) valRep {
		return vals[v.Args[i]]
	}

	switch v.Op {
	case "InitMem":
		return valRep{expr: initMem, isMem: true}, "", nil
	case "SP":
		return valRep{expr: bvHex64(e.spBase), width: 64, constAddr: e.spBase, hasConst: true}, "", nil
	case "SB":
		return valRep{expr: bvHex64(sbBaseAddr), width: 64, constAddr: sbBaseAddr, hasConst: true}, "", nil
	case "GetClosurePtr":
		if closureCtx == "" {
			name := fmt.Sprintf("%sv%d_clos", e.prefix, v.ID)
			fmt.Fprintf(e.sb, "(declare-const %s (_ BitVec 64))\n", name)
			return valRep{expr: name, width: 64}, "", nil
		}
		return valRep{expr: closureCtx, width: 64}, "", nil

	case "Arg", "ArgIntReg", "ArgFloatReg":
		vr, err := e.bindParam(v, params)
		return vr, "", err

	case "Copy", "Convert":
		return arg(0), "", nil

	case "VarDef", "VarLive", "KeepAlive", "InlMark", "Empty":
		if len(v.Args) > 0 {
			return arg(len(v.Args) - 1), "", nil
		}
		return valRep{expr: initMem, isMem: true}, "", nil

	case "ConstBool":
		if v.AuxInt != 0 {
			return valRep{expr: "true", isBool: true, width: 1}, "", nil
		}
		return valRep{expr: "false", isBool: true, width: 1}, "", nil
	case "Const8":
		return valRep{expr: bvHex(8, uint64(v.AuxInt)), width: 8}, "", nil
	case "Const16":
		return valRep{expr: bvHex(16, uint64(v.AuxInt)), width: 16}, "", nil
	case "Const32":
		return valRep{expr: bvHex(32, uint64(v.AuxInt)), width: 32}, "", nil
	case "Const64":
		return valRep{expr: bvHex(64, uint64(v.AuxInt)), width: 64}, "", nil
	case "ConstNil":
		return valRep{expr: bvHex64(0), width: 64, constAddr: 0, hasConst: true}, "", nil

	case "Addr":
		if v.Aux != nil && v.Aux.Kind == "lsym" {
			var gsize int64
			gd, hasGlobal := e.globalsByName[v.Aux.Sym]
			if hasGlobal {
				gsize = gd.Size
			}
			addr := e.symAddrs.addrOf(v.Aux.Sym, gsize)
			if hasGlobal {
				if err := e.symAddrs.ensureRodataInit(e.sb, gd, addr, e.globalsByName); err != nil {
					return valRep{}, "", err
				}
			}
			return valRep{expr: bvHex64(addr), width: 64, symName: v.Aux.Sym, constAddr: addr, hasConst: true}, "", nil
		}
		if v.Aux != nil && v.Aux.Kind == "ir_name" {
			addr := e.localSlotAddr(v.Aux.Class, v.Aux.Name, v.Aux.Offset, v.Aux.TypeID)
			return valRep{expr: bvHex64(addr), width: 64, constAddr: addr, hasConst: true}, "", nil
		}
		return valRep{}, "", fmt.Errorf("unsupported Addr aux %+v", v.Aux)

	case "LocalAddr":
		if v.Aux == nil || v.Aux.Kind != "ir_name" {
			return valRep{}, "", fmt.Errorf("LocalAddr missing ir_name aux")
		}
		addr := e.localSlotAddr(v.Aux.Class, v.Aux.Name, v.Aux.Offset, v.Aux.TypeID)
		return valRep{expr: bvHex64(addr), width: 64, constAddr: addr, hasConst: true}, "", nil

	case "OffPtr":
		base := arg(0)
		if v.AuxInt == 0 {
			return base, "", nil
		}
		vr := e.defineVal(v, fmt.Sprintf("(bvadd %s %s)", base.expr, bvHex64(uint64(v.AuxInt))), false, false, 64)
		if base.hasConst {
			vr.constAddr = base.constAddr + uint64(v.AuxInt)
			vr.hasConst = true
		}
		return vr, "", nil

	case "AddPtr":
		vr := e.defineVal(v, fmt.Sprintf("(bvadd %s %s)", arg(0).expr, arg(1).expr), false, false, 64)
		return vr, "", nil
	case "SubPtr":
		vr := e.defineVal(v, fmt.Sprintf("(bvsub %s %s)", arg(0).expr, arg(1).expr), false, false, 64)
		return vr, "", nil
	case "PtrIndex":
		// PtrIndex(ptr, idx) => ptr + idx * sizeof(*v.Type).
		elemSize := int64(1)
		if td.Kind == "ptr" {
			if et, ok := e.typesByID[td.Elem]; ok && et.Size >= 0 {
				elemSize = et.Size
			}
		}
		idx := arg(1)
		idx64 := idx.expr
		if idx.width < 64 {
			idx64 = fmt.Sprintf("((_ sign_extend %d) %s)", 64-idx.width, idx.expr)
		}
		expr := fmt.Sprintf("(bvadd %s (bvmul %s %s))", arg(0).expr, idx64, bvHex64(uint64(elemSize)))
		return e.defineVal(v, expr, false, false, 64), "", nil

	case "NilCheck":
		// Go's runtime nil guard page covers [0, 0x1000), so OffPtr[off](nil) panics.
		ptr := arg(0)
		pCond := fmt.Sprintf("(bvult %s %s)", ptr.expr, bvHex64(nilGuardLimit))
		return ptr, pCond, nil

	case "IsInBounds":
		// 0 <= arg0 < arg1 (signed, or unsigned since arg1 >= 0 => bvult arg0 arg1).
		a0, a1 := arg(0), arg(1)
		vr := e.defineVal(v, fmt.Sprintf("(bvult %s %s)", a0.expr, a1.expr), true, false, 1)
		return vr, "", nil

	case "IsSliceInBounds":
		// 0 <= arg0 <= arg1 (since arg1 >= 0 => bvule arg0 arg1).
		a0, a1 := arg(0), arg(1)
		vr := e.defineVal(v, fmt.Sprintf("(bvule %s %s)", a0.expr, a1.expr), true, false, 1)
		return vr, "", nil

	case "SliceMake":
		return valRep{
			isSlice:  true,
			slicePtr: arg(0).expr,
			sliceLen: arg(1).expr,
			sliceCap: arg(2).expr,
		}, "", nil
	case "SlicePtr", "SlicePtrUnchecked":
		return valRep{expr: arg(0).slicePtr, width: 64}, "", nil
	case "SliceLen":
		return valRep{expr: arg(0).sliceLen, width: 64}, "", nil
	case "SliceCap":
		return valRep{expr: arg(0).sliceCap, width: 64}, "", nil
	case "StringPtr":
		return valRep{expr: arg(0).slicePtr, width: 64}, "", nil
	case "StringLen":
		return valRep{expr: arg(0).sliceLen, width: 64}, "", nil

	case "Load":
		ptr, mem := arg(0), arg(1)
		if td.Kind == "slice" {
			p := e.defineNamed(fmt.Sprintf("%sv%d_ptr", e.prefix, v.ID), fmt.Sprintf("(load64 %s %s)", mem.expr, ptr.expr), false, false, 64)
			l := e.defineNamed(fmt.Sprintf("%sv%d_len", e.prefix, v.ID), fmt.Sprintf("(load64 %s (bvadd %s %s))", mem.expr, ptr.expr, bvHex64(8)), false, false, 64)
			c := e.defineNamed(fmt.Sprintf("%sv%d_cap", e.prefix, v.ID), fmt.Sprintf("(load64 %s (bvadd %s %s))", mem.expr, ptr.expr, bvHex64(16)), false, false, 64)
			return valRep{isSlice: true, slicePtr: p.expr, sliceLen: l.expr, sliceCap: c.expr}, "", nil
		}
		if td.Kind == "bool" {
			vr := e.defineVal(v, fmt.Sprintf("(loadBool %s %s)", mem.expr, ptr.expr), true, false, 1)
			return vr, "", nil
		}
		if td.Kind == "float32" {
			vr := e.defineFloatVal(v, fmt.Sprintf("((_ to_fp 8 24) (load32 %s %s))", mem.expr, ptr.expr), 32)
			return vr, "", nil
		}
		if td.Kind == "float64" {
			vr := e.defineFloatVal(v, fmt.Sprintf("((_ to_fp 11 53) (load64 %s %s))", mem.expr, ptr.expr), 64)
			return vr, "", nil
		}
		w, ok := typeBitWidth(td)
		if !ok {
			return valRep{}, "", fmt.Errorf("unsupported Load type %q (kind=%s, size=%d)", td.Name, td.Kind, td.Size)
		}
		vr := e.defineVal(v, fmt.Sprintf("(load%d %s %s)", w, mem.expr, ptr.expr), false, false, w)
		if ptr.hasConst {
			if sm := memSyms[mem.expr]; sm != nil {
				if sym, ok := sm[ptr.constAddr]; ok {
					vr.symName = sym
				}
			}
		}
		return vr, "", nil

	case "Store", "StoreWB":
		ptr, val, mem := arg(0), arg(1), arg(2)
		var out valRep
		if val.isSlice {
			m1 := fmt.Sprintf("(store64 %s %s %s)", mem.expr, ptr.expr, val.slicePtr)
			m2 := fmt.Sprintf("(store64 %s (bvadd %s %s) %s)", m1, ptr.expr, bvHex64(8), val.sliceLen)
			m3 := fmt.Sprintf("(store64 %s (bvadd %s %s) %s)", m2, ptr.expr, bvHex64(16), val.sliceCap)
			out = e.defineVal(v, m3, false, true, 0)
			if ptr.hasConst {
				nm := cloneSymMap(memSyms[mem.expr])
				if nm != nil {
					delete(nm, ptr.constAddr)
					delete(nm, ptr.constAddr+8)
					delete(nm, ptr.constAddr+16)
					memSyms[out.expr] = nm
				}
			}
			return out, "", nil
		}
		if val.isBool {
			out = e.defineVal(v, fmt.Sprintf("(storeBool %s %s %s)", mem.expr, ptr.expr, val.expr), false, true, 0)
			if ptr.hasConst {
				nm := cloneSymMap(memSyms[mem.expr])
				if nm != nil {
					delete(nm, ptr.constAddr)
					memSyms[out.expr] = nm
				}
			}
			return out, "", nil
		}
		if val.isFloat {
			w := val.width
			if w != 32 && w != 64 {
				return valRep{}, "", fmt.Errorf("unsupported float Store width %d", w)
			}
			nanBV := fmt.Sprintf("%sv%d_nan_bv", e.prefix, v.ID)
			fmt.Fprintf(e.sb, "(declare-const %s (_ BitVec %d))\n", nanBV, w)
			fmt.Fprintf(e.sb, "(assert (fp.isNaN (%s %s)))\n", fpToFPPrefix(w), nanBV)
			bvExpr := fmt.Sprintf("(ite (fp.isNaN %s) %s (fp.to_ieee_bv %s))", val.expr, nanBV, val.expr)
			out = e.defineVal(v, fmt.Sprintf("(store%d %s %s %s)", w, mem.expr, ptr.expr, bvExpr), false, true, 0)
			if ptr.hasConst {
				nm := cloneSymMap(memSyms[mem.expr])
				if nm != nil {
					delete(nm, ptr.constAddr)
					memSyms[out.expr] = nm
				}
			}
			return out, "", nil
		}
		w := val.width
		if w == 0 && v.Aux != nil && v.Aux.Kind == "type" {
			if aw, ok := typeBitWidth(e.typesByID[v.Aux.TypeID]); ok {
				w = aw
			}
		}
		if w != 8 && w != 16 && w != 32 && w != 64 {
			return valRep{}, "", fmt.Errorf("unsupported Store width %d", w)
		}
		out = e.defineVal(v, fmt.Sprintf("(store%d %s %s %s)", w, mem.expr, ptr.expr, val.expr), false, true, 0)
		if ptr.hasConst {
			nm := cloneSymMap(memSyms[mem.expr])
			if val.symName != "" {
				if nm == nil {
					nm = make(map[uint64]string)
				}
				nm[ptr.constAddr] = val.symName
			} else if nm != nil {
				delete(nm, ptr.constAddr)
			}
			if len(nm) > 0 {
				memSyms[out.expr] = nm
			}
		}
		// If !ptr.hasConst, unknown-address store invalidates all tracked bindings (memSyms[out.expr] left nil).
		return out, "", nil

	case "Zero", "ZeroWB":
		ptr, mem := arg(0), arg(1)
		n := v.AuxInt
		if n < 0 || n > 256 {
			return valRep{}, "", fmt.Errorf("unsupported Zero size %d", n)
		}
		mExpr := mem.expr
		for off := int64(0); off < n; {
			switch {
			case n-off >= 8:
				mExpr = fmt.Sprintf("(store64 %s (bvadd %s %s) %s)", mExpr, ptr.expr, bvHex64(uint64(off)), bvHex64(0))
				off += 8
			case n-off >= 4:
				mExpr = fmt.Sprintf("(store32 %s (bvadd %s %s) %s)", mExpr, ptr.expr, bvHex64(uint64(off)), bvHex(32, 0))
				off += 4
			case n-off >= 2:
				mExpr = fmt.Sprintf("(store16 %s (bvadd %s %s) %s)", mExpr, ptr.expr, bvHex64(uint64(off)), bvHex(16, 0))
				off += 2
			default:
				mExpr = fmt.Sprintf("(store8 %s (bvadd %s %s) %s)", mExpr, ptr.expr, bvHex64(uint64(off)), bvHex(8, 0))
				off++
			}
		}
		out := e.defineVal(v, mExpr, false, true, 0)
		if ptr.hasConst {
			nm := cloneSymMap(memSyms[mem.expr])
			for a := range nm {
				if a >= ptr.constAddr && a < ptr.constAddr+uint64(n) {
					delete(nm, a)
				}
			}
			if len(nm) > 0 {
				memSyms[out.expr] = nm
			}
		}
		return out, "", nil

	case "Move", "MoveWB":
		dst, src, mem := arg(0), arg(1), arg(2)
		n := v.AuxInt
		if n < 0 || n > 256 {
			return valRep{}, "", fmt.Errorf("unsupported Move size %d", n)
		}
		mExpr := mem.expr
		for off := int64(0); off < n; {
			switch {
			case n-off >= 8:
				mExpr = fmt.Sprintf("(store64 %s (bvadd %s %s) (load64 %s (bvadd %s %s)))", mExpr, dst.expr, bvHex64(uint64(off)), mem.expr, src.expr, bvHex64(uint64(off)))
				off += 8
			default:
				mExpr = fmt.Sprintf("(store8 %s (bvadd %s %s) (load8 %s (bvadd %s %s)))", mExpr, dst.expr, bvHex64(uint64(off)), mem.expr, src.expr, bvHex64(uint64(off)))
				off++
			}
		}
		out := e.defineVal(v, mExpr, false, true, 0)
		if dst.hasConst {
			nm := cloneSymMap(memSyms[mem.expr])
			for a := range nm {
				if a >= dst.constAddr && a < dst.constAddr+uint64(n) {
					delete(nm, a)
				}
			}
			if len(nm) > 0 {
				memSyms[out.expr] = nm
			}
		}
		return out, "", nil

	case "MakeResult":
		elems := make([]valRep, len(v.Args))
		for i := range v.Args {
			elems[i] = arg(i)
		}
		return valRep{isTuple: true, tupleElems: elems}, "", nil

	case "Select0":
		t := arg(0)
		if !t.isTuple || len(t.tupleElems) < 1 {
			return valRep{}, "", fmt.Errorf("Select0 on non-tuple")
		}
		return t.tupleElems[0], "", nil
	case "Select1":
		t := arg(0)
		if !t.isTuple || len(t.tupleElems) < 2 {
			return valRep{}, "", fmt.Errorf("Select1 on non-tuple")
		}
		return t.tupleElems[1], "", nil
	case "SelectN":
		t := arg(0)
		idx := int(v.AuxInt)
		if !t.isTuple || idx < 0 || idx >= len(t.tupleElems) {
			return valRep{}, "", fmt.Errorf("SelectN(%d) out of range (len=%d)", idx, len(t.tupleElems))
		}
		return t.tupleElems[idx], "", nil

	case "Phi":
		return e.encodePhi(v, b, vals, reach, edgeCond, memSyms)

	case "CondSelect":
		// Go Generic SSA: CondSelect(x, y, cond) => cond ? x : y.
		tVal, fVal, c := arg(0), arg(1), arg(2)
		iteExpr := fmt.Sprintf("(ite %s %s %s)", c.expr, tVal.expr, fVal.expr)
		if tVal.isFloat {
			return e.defineFloatVal(v, iteExpr, tVal.width), "", nil
		}
		return e.defineVal(v, iteExpr, tVal.isBool, tVal.isMem, tVal.width), "", nil

	case "PanicBounds", "PanicExtend":
		memArg := arg(len(v.Args) - 1)
		return memArg, "true", nil

	case "Not":
		return e.defineVal(v, fmt.Sprintf("(not %s)", arg(0).expr), true, false, 1), "", nil
	case "AndB":
		return e.defineVal(v, fmt.Sprintf("(and %s %s)", arg(0).expr, arg(1).expr), true, false, 1), "", nil
	case "OrB":
		return e.defineVal(v, fmt.Sprintf("(or %s %s)", arg(0).expr, arg(1).expr), true, false, 1), "", nil
	case "EqB":
		return e.defineVal(v, fmt.Sprintf("(= %s %s)", arg(0).expr, arg(1).expr), true, false, 1), "", nil
	case "NeqB":
		return e.defineVal(v, fmt.Sprintf("(not (= %s %s))", arg(0).expr, arg(1).expr), true, false, 1), "", nil

	case "StaticCall", "StaticLECall":
		return e.encodeCall(v, false, reach[b.ID], vals, memSyms)
	case "ClosureCall", "ClosureLECall":
		return e.encodeCall(v, true, reach[b.ID], vals, memSyms)

	default:
		if vr, pCond, ok, err := e.encodeFloatOp(v, vals); ok {
			return vr, pCond, err
		}
		return e.encodeBVOp(v, vals)
	}
}

func (e *funcEncoder) encodePhi(
	v *ssaexport.ValueDesc,
	b *ssaexport.BlockDesc,
	vals map[int]valRep,
	reach map[int]string,
	edgeCond func(predID, succIdx int) (string, error),
	memSyms map[string]map[uint64]string,
) (valRep, string, error) {
	if len(v.Args) == 0 || len(v.Args) != len(b.Preds) {
		return valRep{}, "", fmt.Errorf("Phi arg count %d != pred count %d", len(v.Args), len(b.Preds))
	}

	type phiBranch struct {
		cond string
		val  valRep
	}
	branches := make([]phiBranch, 0, len(v.Args))
	for i, pred := range b.Preds {
		pr, ok := reach[pred.BlockID]
		if !ok {
			continue
		}
		ec, err := edgeCond(pred.BlockID, pred.Index)
		if err != nil {
			return valRep{}, "", err
		}
		if ec == "false" {
			continue
		}
		var cond string
		if ec == "true" {
			cond = pr
		} else {
			cond = fmt.Sprintf("(and %s %s)", pr, ec)
		}
		branches = append(branches, phiBranch{cond: cond, val: vals[v.Args[i]]})
	}
	if len(branches) == 0 {
		// Block is statically unreachable (e.g. only entered via First Succs[1]).
		// Return any encoded arg value so dead-block expressions stay well-typed.
		for _, aid := range v.Args {
			if vr, ok := vals[aid]; ok {
				return vr, "", nil
			}
		}
		return valRep{}, "", fmt.Errorf("Phi v%d in b%d has no reachable predecessors", v.ID, b.ID)
	}

	sample := branches[0].val
	if sample.isSlice {
		pExpr := branches[len(branches)-1].val.slicePtr
		lExpr := branches[len(branches)-1].val.sliceLen
		cExpr := branches[len(branches)-1].val.sliceCap
		for i := len(branches) - 2; i >= 0; i-- {
			br := branches[i]
			pExpr = fmt.Sprintf("(ite %s %s %s)", br.cond, br.val.slicePtr, pExpr)
			lExpr = fmt.Sprintf("(ite %s %s %s)", br.cond, br.val.sliceLen, lExpr)
			cExpr = fmt.Sprintf("(ite %s %s %s)", br.cond, br.val.sliceCap, cExpr)
		}
		p := e.defineNamed(fmt.Sprintf("%sv%d_ptr", e.prefix, v.ID), pExpr, false, false, 64)
		l := e.defineNamed(fmt.Sprintf("%sv%d_len", e.prefix, v.ID), lExpr, false, false, 64)
		c := e.defineNamed(fmt.Sprintf("%sv%d_cap", e.prefix, v.ID), cExpr, false, false, 64)
		return valRep{isSlice: true, slicePtr: p.expr, sliceLen: l.expr, sliceCap: c.expr}, "", nil
	}

	expr := branches[len(branches)-1].val.expr
	for i := len(branches) - 2; i >= 0; i-- {
		expr = fmt.Sprintf("(ite %s %s %s)", branches[i].cond, branches[i].val.expr, expr)
	}
	var out valRep
	if sample.isFloat {
		out = e.defineFloatVal(v, expr, sample.width)
	} else {
		out = e.defineVal(v, expr, sample.isBool, sample.isMem, sample.width)
	}

	// Propagate symName for non-mem Phi only if all reachable branches agree on the exact same symName.
	if !sample.isMem && sample.symName != "" {
		allSame := true
		for _, br := range branches[1:] {
			if br.val.symName != sample.symName {
				allSame = false
				break
			}
		}
		if allSame {
			out.symName = sample.symName
		}
	}

	// Intersect memSyms across all reachable predecessor memories: keep addr -> sym
	// only if every reachable predecessor memory maps addr to the exact same sym.
	if sample.isMem {
		firstMap := memSyms[branches[0].val.expr]
		if len(firstMap) > 0 {
			joined := make(map[uint64]string)
			for addr, sym := range firstMap {
				allAgree := true
				for _, br := range branches[1:] {
					bm := memSyms[br.val.expr]
					if bm == nil || bm[addr] != sym {
						allAgree = false
						break
					}
				}
				if allAgree {
					joined[addr] = sym
				}
			}
			if len(joined) > 0 {
				memSyms[out.expr] = joined
			}
		}
	}

	return out, "", nil
}

func (e *funcEncoder) encodeCall(
	v *ssaexport.ValueDesc,
	isClosure bool,
	reachName string,
	vals map[int]valRep,
	memSyms map[string]map[uint64]string,
) (valRep, string, error) {
	if len(v.Args) == 0 {
		return valRep{}, "", fmt.Errorf("%s has no arguments", v.Op)
	}
	memArg := vals[v.Args[len(v.Args)-1]]

	var calleeName string
	var closureCtx string
	var callArgVals []valRep

	if isClosure {
		if len(v.Args) < 3 {
			return valRep{}, "", fmt.Errorf("%s has fewer than 3 arguments", v.Op)
		}
		codePtr := vals[v.Args[0]]
		ctxPtr := vals[v.Args[1]]
		closureCtx = ctxPtr.expr
		calleeName = codePtr.symName
		if calleeName == "" && codePtr.hasConst {
			if sm := memSyms[memArg.expr]; sm != nil {
				calleeName = sm[codePtr.constAddr]
			}
		}
		// Resolve closure descriptor symbol (e.g. funcval with relocation at offset 0).
		if calleeName == "" && ctxPtr.symName != "" {
			if gd, ok := e.globalsByName[ctxPtr.symName]; ok {
				for _, r := range gd.Relocs {
					if r.Offset == 0 && r.Sym != "" {
						calleeName = r.Sym
						break
					}
				}
			}
		}
		if calleeName == "" {
			return valRep{}, "", fmt.Errorf("unsupported dynamic closure call in %s: cannot uniquely resolve callee on this path", v.Op)
		}
		for _, aid := range v.Args[2 : len(v.Args)-1] {
			callArgVals = append(callArgVals, vals[aid])
		}
	} else {
		if v.Aux != nil && v.Aux.Kind == "call" {
			calleeName = v.Aux.Fn
		}
		for _, aid := range v.Args[:len(v.Args)-1] {
			callArgVals = append(callArgVals, vals[aid])
		}
	}

	// Runtime panic calls immediately panic.
	if strings.HasPrefix(calleeName, "runtime.panic") || strings.HasPrefix(calleeName, "runtime.goPanic") {
		return valRep{isTuple: true, tupleElems: []valRep{memArg}}, "true", nil
	}

	callee, ok := e.funcsByName[calleeName]
	if !ok {
		return valRep{}, "", fmt.Errorf("cannot inline external or unresolved call %q in %s", calleeName, v.Op)
	}
	if e.depth >= maxInlineDepth {
		return valRep{}, "", fmt.Errorf("call inlining depth limit (%d) exceeded calling %q", maxInlineDepth, calleeName)
	}

	// Bind callee parameters from callArgVals.
	calleeParams := make([]paramInput, len(callee.Params))
	argIdx := 0
	for i, cp := range callee.Params {
		td := e.typesByID[cp.TypeID]
		pi := paramInput{
			Name:   cp.Name,
			TypeID: cp.TypeID,
			Kind:   td.Kind,
			Regs:   cp.Regs,
			Offset: cp.Offset,
		}
		switch td.Kind {
		case "slice":
			if argIdx < len(callArgVals) && callArgVals[argIdx].isSlice {
				pi.SlicePtr = callArgVals[argIdx].slicePtr
				pi.SliceLen = callArgVals[argIdx].sliceLen
				pi.SliceCap = callArgVals[argIdx].sliceCap
				argIdx++
			} else if argIdx+2 < len(callArgVals) {
				pi.SlicePtr = callArgVals[argIdx].expr
				pi.SliceLen = callArgVals[argIdx+1].expr
				pi.SliceCap = callArgVals[argIdx+2].expr
				argIdx += 3
			} else {
				return valRep{}, "", fmt.Errorf("insufficient args for slice param %q of %q", cp.Name, calleeName)
			}
		default:
			if argIdx >= len(callArgVals) {
				return valRep{}, "", fmt.Errorf("insufficient args for param %q of %q", cp.Name, calleeName)
			}
			pi.Expr = callArgVals[argIdx].expr
			pi.Width = callArgVals[argIdx].width
			argIdx++
		}
		calleeParams[i] = pi
	}

	for _, cr := range callee.Results {
		if len(cr.Regs) == 0 {
			return valRep{}, "", fmt.Errorf("cannot inline call to %q: callee has stack-returned result %q", calleeName, cr.Name)
		}
	}

	e.inlineSeq++
	sub := &funcEncoder{
		sb:            e.sb,
		pkg:           e.pkg,
		typesByID:     e.typesByID,
		funcsByName:   e.funcsByName,
		globalsByName: e.globalsByName,
		symAddrs:      e.symAddrs,
		prefix:        fmt.Sprintf("%sinl%d_", e.prefix, e.inlineSeq),
		spBase:        e.spBase - spFrameStride*uint64(e.depth+1),
		depth:         e.depth + 1,
		maxLoopUnroll: e.maxLoopUnroll,
	}
	out, err := sub.encodeFunc(callee, calleeParams, memArg.expr, closureCtx)
	if err != nil {
		return valRep{}, "", err
	}
	if out.unrollExceeded != "" {
		e.unrollConds = append(e.unrollConds, fmt.Sprintf("(and %s %s)", reachName, out.unrollExceeded))
	}

	elems := make([]valRep, 0, len(out.results)+1)
	for i, r := range out.results {
		var isBool, isFloat bool
		w := 64
		if i < len(callee.Results) {
			rt := e.typesByID[callee.Results[i].TypeID]
			isBool = rt.Kind == "bool"
			isFloat = isFloatTypeKind(rt.Kind)
			if tw, ok := typeBitWidth(rt); ok {
				w = tw
			}
		}
		elems = append(elems, valRep{expr: r, isBool: isBool, isFloat: isFloat, width: w})
	}
	elems = append(elems, valRep{expr: out.finalMem, isMem: true})
	return valRep{isTuple: true, tupleElems: elems}, out.panicked, nil
}

func (e *funcEncoder) encodeBVOp(v *ssaexport.ValueDesc, vals map[int]valRep) (valRep, string, error) {
	arg := func(i int) valRep { return vals[v.Args[i]] }

	// Unary bitvector ops.
	switch v.Op {
	case "Neg8", "Neg16", "Neg32", "Neg64":
		a := arg(0)
		return e.defineVal(v, fmt.Sprintf("(bvneg %s)", a.expr), false, false, a.width), "", nil
	case "Com8", "Com16", "Com32", "Com64":
		a := arg(0)
		return e.defineVal(v, fmt.Sprintf("(bvnot %s)", a.expr), false, false, a.width), "", nil
	}

	// Extensions and truncations.
	switch v.Op {
	case "SignExt8to16":
		return e.defineVal(v, fmt.Sprintf("((_ sign_extend 8) %s)", arg(0).expr), false, false, 16), "", nil
	case "SignExt8to32":
		return e.defineVal(v, fmt.Sprintf("((_ sign_extend 24) %s)", arg(0).expr), false, false, 32), "", nil
	case "SignExt8to64":
		return e.defineVal(v, fmt.Sprintf("((_ sign_extend 56) %s)", arg(0).expr), false, false, 64), "", nil
	case "SignExt16to32":
		return e.defineVal(v, fmt.Sprintf("((_ sign_extend 16) %s)", arg(0).expr), false, false, 32), "", nil
	case "SignExt16to64":
		return e.defineVal(v, fmt.Sprintf("((_ sign_extend 48) %s)", arg(0).expr), false, false, 64), "", nil
	case "SignExt32to64":
		return e.defineVal(v, fmt.Sprintf("((_ sign_extend 32) %s)", arg(0).expr), false, false, 64), "", nil

	case "ZeroExt8to16":
		return e.defineVal(v, fmt.Sprintf("((_ zero_extend 8) %s)", arg(0).expr), false, false, 16), "", nil
	case "ZeroExt8to32":
		return e.defineVal(v, fmt.Sprintf("((_ zero_extend 24) %s)", arg(0).expr), false, false, 32), "", nil
	case "ZeroExt8to64":
		return e.defineVal(v, fmt.Sprintf("((_ zero_extend 56) %s)", arg(0).expr), false, false, 64), "", nil
	case "ZeroExt16to32":
		return e.defineVal(v, fmt.Sprintf("((_ zero_extend 16) %s)", arg(0).expr), false, false, 32), "", nil
	case "ZeroExt16to64":
		return e.defineVal(v, fmt.Sprintf("((_ zero_extend 48) %s)", arg(0).expr), false, false, 64), "", nil
	case "ZeroExt32to64":
		return e.defineVal(v, fmt.Sprintf("((_ zero_extend 32) %s)", arg(0).expr), false, false, 64), "", nil

	case "Trunc16to8", "Trunc32to8", "Trunc64to8":
		return e.defineVal(v, fmt.Sprintf("((_ extract 7 0) %s)", arg(0).expr), false, false, 8), "", nil
	case "Trunc32to16", "Trunc64to16":
		return e.defineVal(v, fmt.Sprintf("((_ extract 15 0) %s)", arg(0).expr), false, false, 16), "", nil
	case "Trunc64to32":
		return e.defineVal(v, fmt.Sprintf("((_ extract 31 0) %s)", arg(0).expr), false, false, 32), "", nil
	}

	// Binary arithmetic & bitwise ops.
	binOps := map[string]string{
		"Add8": "bvadd", "Add16": "bvadd", "Add32": "bvadd", "Add64": "bvadd",
		"Sub8": "bvsub", "Sub16": "bvsub", "Sub32": "bvsub", "Sub64": "bvsub",
		"Mul8": "bvmul", "Mul16": "bvmul", "Mul32": "bvmul", "Mul64": "bvmul",
		"And8": "bvand", "And16": "bvand", "And32": "bvand", "And64": "bvand",
		"Or8":  "bvor",  "Or16":  "bvor",  "Or32":  "bvor",  "Or64":  "bvor",
		"Xor8": "bvxor", "Xor16": "bvxor", "Xor32": "bvxor", "Xor64": "bvxor",
	}
	if smtOp, ok := binOps[v.Op]; ok {
		a0, a1 := arg(0), arg(1)
		return e.defineVal(v, fmt.Sprintf("(%s %s %s)", smtOp, a0.expr, a1.expr), false, false, a0.width), "", nil
	}

	// Unsigned division/modulo with explicit division-by-zero panic condition.
	uDivModOps := map[string]string{
		"Div8u": "bvudiv", "Div16u": "bvudiv", "Div32u": "bvudiv", "Div64u": "bvudiv",
		"Mod8u": "bvurem", "Mod16u": "bvurem", "Mod32u": "bvurem", "Mod64u": "bvurem",
	}
	if smtOp, ok := uDivModOps[v.Op]; ok {
		a0, a1 := arg(0), arg(1)
		pCond := fmt.Sprintf("(= %s %s)", a1.expr, bvHex(a1.width, 0))
		return e.defineVal(v, fmt.Sprintf("(%s %s %s)", smtOp, a0.expr, a1.expr), false, false, a0.width), pCond, nil
	}

	// Signed division/modulo with Go's MinInt / -1 wraparound semantics and division-by-zero panic.
	switch v.Op {
	case "Div8", "Div16", "Div32", "Div64":
		a0, a1 := arg(0), arg(1)
		w := a0.width
		minInt := bvHex(w, uint64(1)<<(w-1))
		negOne := bvHex(w, ^uint64(0))
		pCond := fmt.Sprintf("(= %s %s)", a1.expr, bvHex(w, 0))
		expr := fmt.Sprintf("(ite (and (= %s %s) (= %s %s)) %s (bvsdiv %s %s))",
			a0.expr, minInt, a1.expr, negOne, minInt, a0.expr, a1.expr)
		return e.defineVal(v, expr, false, false, w), pCond, nil
	case "Mod8", "Mod16", "Mod32", "Mod64":
		a0, a1 := arg(0), arg(1)
		w := a0.width
		minInt := bvHex(w, uint64(1)<<(w-1))
		negOne := bvHex(w, ^uint64(0))
		zero := bvHex(w, 0)
		pCond := fmt.Sprintf("(= %s %s)", a1.expr, zero)
		expr := fmt.Sprintf("(ite (and (= %s %s) (= %s %s)) %s (bvsrem %s %s))",
			a0.expr, minInt, a1.expr, negOne, zero, a0.expr, a1.expr)
		return e.defineVal(v, expr, false, false, w), pCond, nil
	}

	// Go-exact shifts (Lsh*, Rsh*Ux*, Rsh*x*).
	if strings.HasPrefix(v.Op, "Lsh") || strings.HasPrefix(v.Op, "Rsh") {
		return e.encodeShift(v, arg(0), arg(1))
	}

	// Comparisons.
	cmpOps := map[string]struct {
		op     string
		negate bool
	}{
		"Eq8": {"=", false}, "Eq16": {"=", false}, "Eq32": {"=", false}, "Eq64": {"=", false}, "EqPtr": {"=", false},
		"Neq8": {"=", true}, "Neq16": {"=", true}, "Neq32": {"=", true}, "Neq64": {"=", true}, "NeqPtr": {"=", true},
		"Less8": {"bvslt", false}, "Less16": {"bvslt", false}, "Less32": {"bvslt", false}, "Less64": {"bvslt", false},
		"Less8U": {"bvult", false}, "Less16U": {"bvult", false}, "Less32U": {"bvult", false}, "Less64U": {"bvult", false},
		"Leq8": {"bvsle", false}, "Leq16": {"bvsle", false}, "Leq32": {"bvsle", false}, "Leq64": {"bvsle", false},
		"Leq8U": {"bvule", false}, "Leq16U": {"bvule", false}, "Leq32U": {"bvule", false}, "Leq64U": {"bvule", false},
		"Greater8": {"bvsgt", false}, "Greater16": {"bvsgt", false}, "Greater32": {"bvsgt", false}, "Greater64": {"bvsgt", false},
		"Greater8U": {"bvugt", false}, "Greater16U": {"bvugt", false}, "Greater32U": {"bvugt", false}, "Greater64U": {"bvugt", false},
		"Geq8": {"bvsge", false}, "Geq16": {"bvsge", false}, "Geq32": {"bvsge", false}, "Geq64": {"bvsge", false},
		"Geq8U": {"bvuge", false}, "Geq16U": {"bvuge", false}, "Geq32U": {"bvuge", false}, "Geq64U": {"bvuge", false},
	}
	if cmp, ok := cmpOps[v.Op]; ok {
		a0, a1 := arg(0), arg(1)
		expr := fmt.Sprintf("(%s %s %s)", cmp.op, a0.expr, a1.expr)
		if cmp.negate {
			expr = fmt.Sprintf("(not %s)", expr)
		}
		return e.defineVal(v, expr, true, false, 1), "", nil
	}

	if vr, pCond, ok, err := e.encodeBitIntrinsic(v, vals); ok {
		return vr, pCond, err
	}

	return valRep{}, "", fmt.Errorf("unsupported Generic SSA op %q in v1 smtverify", v.Op)
}

func (e *funcEncoder) encodeBitIntrinsic(v *ssaexport.ValueDesc, vals map[int]valRep) (valRep, string, bool, error) {
	arg := func(i int) valRep { return vals[v.Args[i]] }
	resWidth := func(def int) int {
		if w, ok := typeBitWidth(e.typesByID[v.TypeID]); ok && w > 0 {
			return w
		}
		return def
	}

	switch v.Op {
	// Go's genericOps.go precondition guarantees carry / borrow ∈ {0, 1}.
	case "Add64carry", "Add32carry":
		w := 64
		if v.Op == "Add32carry" {
			w = 32
		}
		x, y, c := arg(0).expr, arg(1).expr, arg(2).expr
		sName := fmt.Sprintf("%sv%d_s", e.prefix, v.ID)
		fmt.Fprintf(e.sb, "(define-fun %s () (_ BitVec %d) (bvadd (bvadd ((_ zero_extend 1) %s) ((_ zero_extend 1) %s)) ((_ zero_extend 1) %s)))\n",
			sName, w+1, x, y, c)
		sum := e.defineNamed(fmt.Sprintf("%sv%d_sum", e.prefix, v.ID), fmt.Sprintf("((_ extract %d 0) %s)", w-1, sName), false, false, w)
		carry := e.defineNamed(fmt.Sprintf("%sv%d_carry", e.prefix, v.ID), fmt.Sprintf("((_ zero_extend %d) ((_ extract %d %d) %s))", w-1, w, w, sName), false, false, w)
		return valRep{isTuple: true, tupleElems: []valRep{sum, carry}}, "", true, nil

	case "Sub64borrow", "Sub32borrow":
		w := 64
		if v.Op == "Sub32borrow" {
			w = 32
		}
		x, y, b := arg(0).expr, arg(1).expr, arg(2).expr
		dName := fmt.Sprintf("%sv%d_d", e.prefix, v.ID)
		fmt.Fprintf(e.sb, "(define-fun %s () (_ BitVec %d) (bvsub (bvsub ((_ zero_extend 1) %s) ((_ zero_extend 1) %s)) ((_ zero_extend 1) %s)))\n",
			dName, w+1, x, y, b)
		diff := e.defineNamed(fmt.Sprintf("%sv%d_diff", e.prefix, v.ID), fmt.Sprintf("((_ extract %d 0) %s)", w-1, dName), false, false, w)
		borrow := e.defineNamed(fmt.Sprintf("%sv%d_borrow", e.prefix, v.ID), fmt.Sprintf("((_ zero_extend %d) ((_ extract %d %d) %s))", w-1, w, w, dName), false, false, w)
		return valRep{isTuple: true, tupleElems: []valRep{diff, borrow}}, "", true, nil

	case "Mul64uhilo", "Mul32uhilo":
		w := 64
		if v.Op == "Mul32uhilo" {
			w = 32
		}
		x, y := arg(0).expr, arg(1).expr
		pName := fmt.Sprintf("%sv%d_p", e.prefix, v.ID)
		fmt.Fprintf(e.sb, "(define-fun %s () (_ BitVec %d) (bvmul ((_ zero_extend %d) %s) ((_ zero_extend %d) %s)))\n",
			pName, 2*w, w, x, w, y)
		hi := e.defineNamed(fmt.Sprintf("%sv%d_hi", e.prefix, v.ID), fmt.Sprintf("((_ extract %d %d) %s)", 2*w-1, w, pName), false, false, w)
		lo := e.defineNamed(fmt.Sprintf("%sv%d_lo", e.prefix, v.ID), fmt.Sprintf("((_ extract %d 0) %s)", w-1, pName), false, false, w)
		return valRep{isTuple: true, tupleElems: []valRep{hi, lo}}, "", true, nil

	case "Mul64uover":
		x, y := arg(0).expr, arg(1).expr
		pName := fmt.Sprintf("%sv%d_p", e.prefix, v.ID)
		fmt.Fprintf(e.sb, "(define-fun %s () (_ BitVec 128) (bvmul ((_ zero_extend 64) %s) ((_ zero_extend 64) %s)))\n",
			pName, x, y)
		lo := e.defineNamed(fmt.Sprintf("%sv%d_lo", e.prefix, v.ID), fmt.Sprintf("((_ extract 63 0) %s)", pName), false, false, 64)
		ov := e.defineNamed(fmt.Sprintf("%sv%d_ov", e.prefix, v.ID), fmt.Sprintf("(not (= ((_ extract 127 64) %s) #x0000000000000000))", pName), true, false, 1)
		return valRep{isTuple: true, tupleElems: []valRep{lo, ov}}, "", true, nil

	case "RotateLeft8", "RotateLeft16", "RotateLeft32", "RotateLeft64":
		x, k := arg(0), arg(1)
		w := x.width
		km := k.expr
		if k.width < w {
			km = fmt.Sprintf("((_ zero_extend %d) %s)", w-k.width, k.expr)
		} else if k.width > w {
			km = fmt.Sprintf("((_ extract %d 0) %s)", w-1, k.expr)
		}
		s := fmt.Sprintf("(bvand %s %s)", km, bvHex(w, uint64(w-1)))
		inv := fmt.Sprintf("(bvsub %s %s)", bvHex(w, uint64(w)), s)
		expr := fmt.Sprintf("(bvor (bvshl %s %s) (bvlshr %s %s))", x.expr, s, x.expr, inv)
		return e.defineVal(v, expr, false, false, w), "", true, nil

	case "Bswap16", "Bswap32", "Bswap64":
		x := arg(0)
		w := x.width
		nbytes := w / 8
		parts := make([]string, nbytes)
		for i := 0; i < nbytes; i++ {
			parts[i] = fmt.Sprintf("((_ extract %d %d) %s)", i*8+7, i*8, x.expr)
		}
		expr := "(concat " + strings.Join(parts, " ") + ")"
		return e.defineVal(v, expr, false, false, w), "", true, nil

	case "BitLen8", "BitLen16", "BitLen32", "BitLen64":
		x := arg(0)
		w := x.width
		rw := resWidth(64)
		expr := bvHex(rw, 0)
		for i := 0; i < w; i++ {
			expr = fmt.Sprintf("(ite (= ((_ extract %d %d) %s) #b1) %s %s)", i, i, x.expr, bvHex(rw, uint64(i+1)), expr)
		}
		return e.defineVal(v, expr, false, false, rw), "", true, nil

	case "Ctz8", "Ctz16", "Ctz32", "Ctz64",
		"Ctz8NonZero", "Ctz16NonZero", "Ctz32NonZero", "Ctz64NonZero":
		x := arg(0)
		w := x.width
		rw := resWidth(64)
		expr := bvHex(rw, uint64(w))
		for i := w - 1; i >= 0; i-- {
			expr = fmt.Sprintf("(ite (= ((_ extract %d %d) %s) #b1) %s %s)", i, i, x.expr, bvHex(rw, uint64(i)), expr)
		}
		return e.defineVal(v, expr, false, false, rw), "", true, nil

	case "PopCount8", "PopCount16", "PopCount32", "PopCount64":
		x := arg(0)
		w := x.width
		rw := resWidth(64)
		terms := make([]string, w)
		for i := 0; i < w; i++ {
			terms[i] = fmt.Sprintf("((_ zero_extend %d) ((_ extract %d %d) %s))", rw-1, i, i, x.expr)
		}
		for len(terms) > 1 {
			next := make([]string, 0, (len(terms)+1)/2)
			for i := 0; i < len(terms); i += 2 {
				if i+1 < len(terms) {
					next = append(next, fmt.Sprintf("(bvadd %s %s)", terms[i], terms[i+1]))
				} else {
					next = append(next, terms[i])
				}
			}
			terms = next
		}
		return e.defineVal(v, terms[0], false, false, rw), "", true, nil

	case "BitRev8", "BitRev16", "BitRev32", "BitRev64":
		x := arg(0)
		w := x.width
		parts := make([]string, w)
		for i := 0; i < w; i++ {
			parts[i] = fmt.Sprintf("((_ extract %d %d) %s)", i, i, x.expr)
		}
		expr := "(concat " + strings.Join(parts, " ") + ")"
		return e.defineVal(v, expr, false, false, w), "", true, nil
	}

	return valRep{}, "", false, nil
}

// encodeShift implements Go's exact shift semantics, including over-width shifts:
//   - Lsh / logical Rsh by >= bitwidth => 0
//   - Arithmetic Rsh by >= bitwidth => sign-fill (0 if x >= 0, -1 if x < 0),
//     whereas raw SMT-LIB bvashr returns 0 on over-width shifts.
func (e *funcEncoder) encodeShift(v *ssaexport.ValueDesc, x, y valRep) (valRep, string, error) {
	w := x.width
	yw := y.width
	if w == 0 || yw == 0 {
		return valRep{}, "", fmt.Errorf("shift %s has zero bitwidth operand", v.Op)
	}

	// Adjust shift amount y to match x's width for SMT-LIB shift ops,
	// while checking over-width against y's original width.
	overWidthCond := fmt.Sprintf("(bvuge %s %s)", y.expr, bvHex(yw, uint64(w)))
	yMatched := y.expr
	if yw < w {
		yMatched = fmt.Sprintf("((_ zero_extend %d) %s)", w-yw, y.expr)
	} else if yw > w {
		yMatched = fmt.Sprintf("((_ extract %d 0) %s)", w-1, y.expr)
	}

	zero := bvHex(w, 0)
	negOne := bvHex(w, ^uint64(0))

	switch {
	case strings.HasPrefix(v.Op, "Lsh"):
		expr := fmt.Sprintf("(ite %s %s (bvshl %s %s))", overWidthCond, zero, x.expr, yMatched)
		return e.defineVal(v, expr, false, false, w), "", nil
	case strings.Contains(v.Op, "Ux"):
		// Unsigned logical right shift (Rsh64Ux64, Rsh32Ux64, ...).
		expr := fmt.Sprintf("(ite %s %s (bvlshr %s %s))", overWidthCond, zero, x.expr, yMatched)
		return e.defineVal(v, expr, false, false, w), "", nil
	case strings.HasPrefix(v.Op, "Rsh"):
		// Signed arithmetic right shift (Rsh64x64, Rsh32x64, ...).
		signFill := fmt.Sprintf("(ite (bvslt %s %s) %s %s)", x.expr, zero, negOne, zero)
		expr := fmt.Sprintf("(ite %s %s (bvashr %s %s))", overWidthCond, signFill, x.expr, yMatched)
		return e.defineVal(v, expr, false, false, w), "", nil
	default:
		return valRep{}, "", fmt.Errorf("unsupported shift op %q", v.Op)
	}
}
