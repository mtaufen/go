// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ssaexport

import (
	"encoding/base64"
	"encoding/json"
	"fmt"
	"internal/buildcfg"
	"os"
	"path/filepath"
	"sort"
	"sync"

	"cmd/compile/internal/abi"
	"cmd/compile/internal/base"
	"cmd/compile/internal/ir"
	"cmd/compile/internal/ssa"
	"cmd/compile/internal/ssa/ssaop"
	"cmd/compile/internal/types"
	"cmd/internal/obj"
	"cmd/internal/objabi"
	"cmd/internal/src"
)

var (
	globalMu sync.Mutex
	active   *collector
)

type collector struct {
	mu         sync.Mutex
	exportPath string
	phase      string

	typeIDs   map[*types.Type]int
	typesList []TypeDesc
	typePtrs  []*types.Type
	syms      map[string]*obj.LSym
	funcs     []FuncExport
}

func newCollector(exportPath, phaseFlag string) *collector {
	phase := phaseFlag
	if phase == "" {
		phase = DefaultPhase
	}
	return &collector{
		exportPath: exportPath,
		phase:      phase,
		typeIDs:    make(map[*types.Type]int),
		syms:       make(map[string]*obj.LSym),
	}
}

// Init configures the package-level SSA exporter from compiler flags.
// If exportPath is empty, exporting is disabled.
func Init(exportPath, phaseFlag string) {
	globalMu.Lock()
	defer globalMu.Unlock()
	if exportPath == "" {
		active = nil
		return
	}
	active = newCollector(exportPath, phaseFlag)
}

// Enabled reports whether -ssaexport is active.
func Enabled() bool {
	return active != nil
}

// WantPhase reports whether the given SSA phase name should be snapshotted.
func WantPhase(phase string) bool {
	c := active
	if c == nil {
		return false
	}
	return c.phase == phase
}

// ValidatePhase checks that the configured export phase is a known pass name
// or built-in alias ("start", "pre-writebarrier", "pre-lower").
func ValidatePhase(passes []ssa.Pass) error {
	c := active
	if c == nil {
		return nil
	}
	switch c.phase {
	case "start", "pre-writebarrier", "pre-lower":
		return nil
	}
	for _, p := range passes {
		if p.Name == c.phase {
			return nil
		}
	}
	return fmt.Errorf("unknown -ssaexportphase %q", c.phase)
}

// RecordFunc deep-copies f's Generic SSA state at the given phase into the collector.
// Safe to call concurrently from multiple compiler worker goroutines.
func RecordFunc(f *ssa.Func, phase string) {
	c := active
	if c == nil || c.phase != phase {
		return
	}
	c.recordFunc(f)
}

func (c *collector) recordFunc(f *ssa.Func) {
	c.mu.Lock()
	defer c.mu.Unlock()

	linkName := f.Name
	if f.OwnAux != nil && f.OwnAux.Fn != nil && f.OwnAux.Fn.Name != "" {
		linkName = f.OwnAux.Fn.Name
		c.recordSymLocked(f.OwnAux.Fn)
	} else if f.Fe != nil {
		if fn := f.Fe.Func(); fn != nil && fn.LSym != nil && fn.LSym.Name != "" {
			linkName = fn.LSym.Name
			c.recordSymLocked(fn.LSym)
		}
	}

	var funcPos PosDesc
	if f.Fe != nil {
		if fn := f.Fe.Func(); fn != nil {
			funcPos = encodePos(fn.Pos())
		}
	}

	fe := FuncExport{
		Name:   linkName,
		GoName: f.Name,
		TypeID: c.internTypeLocked(f.Type),
		Pos:    funcPos,
	}
	if f.Entry != nil {
		fe.EntryBlock = int(f.Entry.ID)
	}

	if f.OwnAux != nil && f.OwnAux.ABIInfo() != nil {
		nArgs := f.OwnAux.NArgs()
		if nArgs > 0 {
			fe.Params = make([]ABIParamDesc, nArgs)
			for i := int64(0); i < nArgs; i++ {
				fe.Params[i] = c.encodeABIAssignmentLocked(f.OwnAux.ABIInfo().InParam(int(i)))
			}
		}
		nRes := f.OwnAux.NResults()
		if nRes > 0 {
			fe.Results = make([]ABIParamDesc, nRes)
			for i := int64(0); i < nRes; i++ {
				fe.Results[i] = c.encodeABIAssignmentLocked(f.OwnAux.ABIInfo().OutParam(int(i)))
			}
		}
	}

	// Collect locals from f.Names and ir.Func.Dcl (deduplicated by *ir.Name).
	seenLocals := make(map[*ir.Name]bool)
	addLocal := func(n *ir.Name) {
		if n == nil || seenLocals[n] {
			return
		}
		seenLocals[n] = true
		name := ""
		if n.Sym() != nil {
			name = n.Sym().Name
		}
		fe.Locals = append(fe.Locals, LocalDesc{
			Name:    name,
			TypeID:  c.internTypeLocked(n.Type()),
			Offset:  n.FrameOffset(),
			OnStack: n.Class == ir.PAUTO || n.Class == ir.PPARAM || n.Class == ir.PPARAMOUT,
			Escapes: n.Esc() != ir.EscNone,
			Param:   n.Class == ir.PPARAM,
			Result:  n.Class == ir.PPARAMOUT,
		})
	}
	if f.Fe != nil {
		if fn := f.Fe.Func(); fn != nil {
			for _, n := range fn.Dcl {
				addLocal(n)
			}
		}
	}
	for _, slot := range f.Names {
		addLocal(slot.N)
	}

	fe.Blocks = make([]BlockDesc, len(f.Blocks))
	for bi, b := range f.Blocks {
		bd := BlockDesc{
			ID:     int(b.ID),
			Kind:   b.Kind.String(),
			Likely: int8(b.Likely),
			AuxInt: b.AuxInt,
			Aux:    c.encodeAuxLocked(b.Aux),
			Pos:    encodePos(b.Pos),
		}
		if len(b.Preds) > 0 {
			bd.Preds = make([]EdgeDesc, len(b.Preds))
			for i, e := range b.Preds {
				bd.Preds[i] = EdgeDesc{BlockID: int(e.Block().ID), Index: e.Index()}
			}
		}
		if len(b.Succs) > 0 {
			bd.Succs = make([]EdgeDesc, len(b.Succs))
			for i, e := range b.Succs {
				bd.Succs[i] = EdgeDesc{BlockID: int(e.Block().ID), Index: e.Index()}
			}
		}
		for _, ctrl := range b.ControlValues() {
			bd.Controls = append(bd.Controls, int(ctrl.ID))
		}
		if len(b.Values) > 0 {
			bd.Values = make([]ValueDesc, len(b.Values))
			for vi, v := range b.Values {
				vd := ValueDesc{
					ID:     int(v.ID),
					Op:     v.Op.String(),
					TypeID: c.internTypeLocked(v.Type),
					AuxInt: v.AuxInt,
					Aux:    c.encodeAuxLocked(v.Aux),
					Pos:    encodePos(v.Pos),
				}
				if v.Op == ssaop.OpConst32F || v.Op == ssaop.OpConst64F {
					vd.AuxFloatBits = uint64(v.AuxInt)
				}
				if len(v.Args) > 0 {
					vd.Args = make([]int, len(v.Args))
					for ai, a := range v.Args {
						vd.Args[ai] = int(a.ID)
					}
				}
				bd.Values[vi] = vd
			}
		}
		fe.Blocks[bi] = bd
	}

	c.funcs = append(c.funcs, fe)
}

func (c *collector) encodeABIAssignmentLocked(p *abi.ABIParamAssignment) ABIParamDesc {
	d := ABIParamDesc{
		TypeID: c.internTypeLocked(p.Type),
	}
	if p.Name != nil && p.Name.Sym() != nil {
		d.Name = p.Name.Sym().Name
	}
	if len(p.Registers) > 0 {
		d.Regs = make([]int, len(p.Registers))
		for i, r := range p.Registers {
			d.Regs[i] = int(r)
		}
	} else {
		d.Offset = int64(p.Offset())
	}
	return d
}

func (c *collector) recordSymLocked(s *obj.LSym) string {
	if s == nil {
		return ""
	}
	if _, ok := c.syms[s.Name]; !ok {
		c.syms[s.Name] = s
	}
	return s.Name
}

func (c *collector) encodeAuxLocked(aux ssa.Aux) *AuxDesc {
	if aux == nil {
		return nil
	}
	switch a := aux.(type) {
	case *obj.LSym:
		return &AuxDesc{
			Kind: "lsym",
			Sym:  c.recordSymLocked(a),
		}
	case *ir.Name:
		name := ""
		if a.Sym() != nil {
			name = a.Sym().Name
		}
		return &AuxDesc{
			Kind:    "ir_name",
			Name:    name,
			Class:   a.Class.String(),
			TypeID:  c.internTypeLocked(a.Type()),
			Offset:  a.FrameOffset(),
			Escapes: a.Esc() != ir.EscNone,
		}
	case *types.Type:
		return &AuxDesc{
			Kind:   "type",
			TypeID: c.internTypeLocked(a),
		}
	case *ssa.AuxCall:
		d := &AuxDesc{
			Kind: "call",
			Fn:   c.recordSymLocked(a.Fn),
		}
		if a.ABIInfo() != nil {
			nArgs := a.NArgs()
			if nArgs > 0 {
				d.CallArgs = make([]ABIParamDesc, nArgs)
				for i := int64(0); i < nArgs; i++ {
					d.CallArgs[i] = c.encodeABIAssignmentLocked(a.ABIInfo().InParam(int(i)))
				}
			}
			nRes := a.NResults()
			if nRes > 0 {
				d.CallResults = make([]ABIParamDesc, nRes)
				for i := int64(0); i < nRes; i++ {
					d.CallResults[i] = c.encodeABIAssignmentLocked(a.ABIInfo().OutParam(int(i)))
				}
			}
		}
		return d
	case *ssa.AuxNameOffset:
		name := ""
		var tid int
		var escapes bool
		if a.Name != nil {
			if a.Name.Sym() != nil {
				name = a.Name.Sym().Name
			}
			tid = c.internTypeLocked(a.Name.Type())
			escapes = a.Name.Esc() != ir.EscNone
		}
		return &AuxDesc{
			Kind:    "name_offset",
			Name:    name,
			TypeID:  tid,
			Offset:  a.Offset,
			Escapes: escapes,
		}
	case ssa.StringAux:
		return &AuxDesc{
			Kind: "string",
			Str:  string(a),
		}
	case ssa.Int64Aux:
		return &AuxDesc{
			Kind:  "int64",
			Int64: int64(a),
		}
	case ssa.PanicBoundsC:
		return &AuxDesc{
			Kind: "panic_bounds_c",
			C:    a.C,
		}
	case ssa.PanicBoundsCC:
		return &AuxDesc{
			Kind: "panic_bounds_cc",
			C:    a.Cx,
			D:    a.Cy,
		}
	default:
		return &AuxDesc{
			Kind:   "unknown",
			GoType: fmt.Sprintf("%T", aux),
			Str:    fmt.Sprint(aux),
		}
	}
}

func (c *collector) internType(t *types.Type) int {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.internTypeLocked(t)
}

func (c *collector) internTypeLocked(t *types.Type) int {
	if t == nil {
		return 0
	}
	if id, ok := c.typeIDs[t]; ok {
		return id
	}
	id := len(c.typesList) + 1
	c.typeIDs[t] = id
	// Insert placeholder before recursing into child types to break recursive type cycles.
	c.typesList = append(c.typesList, TypeDesc{ID: id})
	c.typePtrs = append(c.typePtrs, t)

	td := TypeDesc{
		ID:   id,
		Kind: typeKindString(t),
		Name: t.String(),
	}
	if sym := t.Sym(); sym != nil {
		td.SymName = sym.Name
		if sym.Pkg != nil {
			td.SymPkg = sym.Pkg.Path
		}
	}

	if !types.CalcSizeDisabled {
		populateTypeLayout(&td, t)
	}

	switch t.Kind() {
	case types.TPTR, types.TSLICE:
		td.Elem = c.internTypeLocked(t.Elem())
	case types.TARRAY:
		td.Elem = c.internTypeLocked(t.Elem())
		td.Len = t.NumElem()
	case types.TCHAN:
		td.Elem = c.internTypeLocked(t.Elem())
		switch t.ChanDir() {
		case types.Crecv:
			td.ChanDir = "recv"
		case types.Csend:
			td.ChanDir = "send"
		default:
			td.ChanDir = "both"
		}
	case types.TMAP:
		td.Key = c.internTypeLocked(t.Key())
		td.Elem = c.internTypeLocked(t.Elem())
	case types.TSTRUCT:
		fields := t.Fields()
		if len(fields) > 0 {
			td.Fields = make([]StructFieldDesc, len(fields))
			for i, f := range fields {
				sfd := StructFieldDesc{
					TypeID:   c.internTypeLocked(f.Type),
					Offset:   f.Offset,
					Embedded: f.Embedded != 0,
				}
				if f.Sym != nil {
					sfd.Name = f.Sym.Name
					if f.Sym.Pkg != nil {
						sfd.Pkg = f.Sym.Pkg.Path
					}
				}
				td.Fields[i] = sfd
			}
		}
	case types.TTUPLE:
		td.TupleElems = []int{
			c.internTypeLocked(t.FieldType(0)),
			c.internTypeLocked(t.FieldType(1)),
		}
	case types.TRESULTS:
		n := t.NumFields()
		if n > 0 {
			td.TupleElems = make([]int, n)
			for i := 0; i < n; i++ {
				td.TupleElems[i] = c.internTypeLocked(t.FieldType(i))
			}
		}
	case types.TFUNC:
		td.Variadic = t.IsVariadic()
		if recv := t.Recv(); recv != nil {
			p := ParamDesc{TypeID: c.internTypeLocked(recv.Type)}
			if recv.Sym != nil {
				p.Name = recv.Sym.Name
			}
			td.Recv = &p
		}
		if params := t.Params(); len(params) > 0 {
			td.Params = make([]ParamDesc, len(params))
			for i, f := range params {
				p := ParamDesc{TypeID: c.internTypeLocked(f.Type)}
				if f.Sym != nil {
					p.Name = f.Sym.Name
				}
				td.Params[i] = p
			}
		}
		if results := t.Results(); len(results) > 0 {
			td.Results = make([]ParamDesc, len(results))
			for i, f := range results {
				p := ParamDesc{TypeID: c.internTypeLocked(f.Type)}
				if f.Sym != nil {
					p.Name = f.Sym.Name
				}
				td.Results[i] = p
			}
		}
	case types.TINTER:
		if !types.CalcSizeDisabled {
			c.populateInterfaceMethodsLocked(&td, t)
		}
	}

	c.typesList[id-1] = td
	return id
}

func (c *collector) populateInterfaceMethodsLocked(td *TypeDesc, t *types.Type) {
	methods := t.AllMethods()
	if len(methods) == 0 {
		return
	}
	td.Methods = make([]MethodDesc, len(methods))
	for i, m := range methods {
		md := MethodDesc{
			TypeID: c.internTypeLocked(m.Type),
		}
		if m.Sym != nil {
			md.Name = m.Sym.Name
			if m.Sym.Pkg != nil {
				md.Pkg = m.Sym.Pkg.Path
			}
		}
		td.Methods[i] = md
	}
}

func typeKindString(t *types.Type) string {
	switch t.Kind() {
	case types.TBOOL:
		return "bool"
	case types.TINT8:
		return "int8"
	case types.TUINT8:
		return "uint8"
	case types.TINT16:
		return "int16"
	case types.TUINT16:
		return "uint16"
	case types.TINT32:
		return "int32"
	case types.TUINT32:
		return "uint32"
	case types.TINT64:
		return "int64"
	case types.TUINT64:
		return "uint64"
	case types.TINT:
		return "int"
	case types.TUINT:
		return "uint"
	case types.TUINTPTR:
		return "uintptr"
	case types.TFLOAT32:
		return "float32"
	case types.TFLOAT64:
		return "float64"
	case types.TCOMPLEX64:
		return "complex64"
	case types.TCOMPLEX128:
		return "complex128"
	case types.TSTRING:
		return "string"
	case types.TUNSAFEPTR:
		return "unsafe.Pointer"
	case types.TPTR:
		return "ptr"
	case types.TSLICE:
		return "slice"
	case types.TARRAY:
		return "array"
	case types.TSTRUCT:
		return "struct"
	case types.TFUNC:
		return "func"
	case types.TINTER:
		return "interface"
	case types.TMAP:
		return "map"
	case types.TCHAN:
		return "chan"
	case types.TTUPLE:
		return "tuple"
	case types.TRESULTS:
		return "results"
	case types.TSSA:
		switch t {
		case types.TypeMem:
			return "mem"
		case types.TypeVoid:
			return "void"
		case types.TypeFlags:
			return "flags"
		case types.TypeInt128:
			return "int128"
		default:
			return "ssa:" + t.String()
		}
	default:
		return "unknown:" + t.Kind().String()
	}
}

func encodePos(xpos src.XPos) PosDesc {
	if !xpos.IsKnown() || base.Ctxt == nil {
		return PosDesc{}
	}
	pos := base.Ctxt.PosTable.Pos(xpos)
	return PosDesc{
		File: pos.Filename(),
		Line: pos.Line(),
		Col:  pos.Col(),
	}
}

func populateTypeLayout(td *TypeDesc, t *types.Type) {
	if t == nil {
		return
	}
	switch t.Kind() {
	case types.TSSA:
		td.Size = t.Size()
	case types.TTUPLE, types.TRESULTS, types.TFORW, types.TANY, types.TIDEAL, types.TNIL, types.TBLANK, types.TFUNCARGS, types.TCHANARGS:
		// Pseudo-types do not have a regular Go memory layout.
	default:
		td.Size = t.Size()
		td.Align = t.Alignment()
		if t.Kind() == types.TSTRUCT {
			fields := t.Fields()
			for i := 0; i < len(fields) && i < len(td.Fields); i++ {
				td.Fields[i].Offset = fields[i].Offset
			}
		}
	}
}

// Flush finalizes static globals/relocations, canonicalizes types/functions
// deterministically, and writes the JSON file for pkgPath.
func Flush(ctxt *obj.Link, pkgPath string) error {
	c := active
	if c == nil {
		return nil
	}
	c.mu.Lock()
	defer c.mu.Unlock()

	// Populate type layouts (Size, Align, struct field offsets) and deferred
	// interface methods now that concurrent SSA compilation has finished.
	// Use an index loop because interning interface method types may append to c.typePtrs.
	prevDisabled := types.CalcSizeDisabled
	types.CalcSizeDisabled = false
	for i := 0; i < len(c.typePtrs); i++ {
		t := c.typePtrs[i]
		populateTypeLayout(&c.typesList[i], t)
		if t != nil && t.Kind() == types.TINTER && len(c.typesList[i].Methods) == 0 {
			c.populateInterfaceMethodsLocked(&c.typesList[i], t)
		}
	}
	types.CalcSizeDisabled = prevDisabled

	// Sort functions deterministically by linker symbol name.
	sort.Slice(c.funcs, func(i, j int) bool {
		if c.funcs[i].Name != c.funcs[j].Name {
			return c.funcs[i].Name < c.funcs[j].Name
		}
		return c.funcs[i].GoName < c.funcs[j].GoName
	})

	// Canonicalize TypeIDs by traversing sorted functions in deterministic order.
	// This guarantees byte-identical JSON regardless of concurrent -c worker scheduling.
	canonicalTypes := c.canonicalizeTypesLocked()

	// Collect referenced globals and transitive relocation target symbols.
	queue := make([]*obj.LSym, 0, len(c.syms))
	for _, s := range c.syms {
		queue = append(queue, s)
	}
	for len(queue) > 0 {
		s := queue[0]
		queue = queue[1:]
		for _, r := range s.R {
			if r.Sym != nil {
				if _, ok := c.syms[r.Sym.Name]; !ok {
					c.syms[r.Sym.Name] = r.Sym
					queue = append(queue, r.Sym)
				}
			}
		}
	}

	globals := make([]GlobalDesc, 0, len(c.syms))
	for _, s := range c.syms {
		gd := GlobalDesc{
			Name: s.Name,
			ABI:  s.ABI().String(),
			Kind: symKindString(s.Type),
			Size: s.Size,
		}
		if len(s.P) > 0 && s.Type != objabi.STEXT {
			gd.DataBase64 = base64.StdEncoding.EncodeToString(s.P)
		}
		if len(s.R) > 0 {
			gd.Relocs = make([]RelocDesc, len(s.R))
			for i, r := range s.R {
				rd := RelocDesc{
					Offset: r.Off,
					Size:   r.Siz,
					Type:   r.Type.String(),
					Add:    r.Add,
				}
				if r.Sym != nil {
					rd.Sym = r.Sym.Name
				}
				gd.Relocs[i] = rd
			}
		}
		globals = append(globals, gd)
	}
	sort.Slice(globals, func(i, j int) bool {
		return globals[i].Name < globals[j].Name
	})

	bigEndian := false
	if ctxt != nil && ctxt.Arch != nil {
		bigEndian = ctxt.Arch.ByteOrder.String() == "BigEndian"
	}

	pkg := PackageExport{
		SchemaVersion: SchemaVersion,
		PkgPath:       pkgPath,
		Phase:         c.phase,
		Target: TargetInfo{
			GOOS:      buildcfg.GOOS,
			GOARCH:    buildcfg.GOARCH,
			PtrSize:   int64(types.PtrSize),
			RegSize:   int64(types.RegSize),
			BigEndian: bigEndian,
		},
		Types:   canonicalTypes,
		Globals: globals,
		Funcs:   c.funcs,
	}

	outPath := ResolveOutputPath(c.exportPath, pkgPath)
	if dir := filepath.Dir(outPath); dir != "" && dir != "." {
		if err := os.MkdirAll(dir, 0o755); err != nil {
			return fmt.Errorf("mkdir %s: %w", dir, err)
		}
	}

	data, err := json.MarshalIndent(&pkg, "", "  ")
	if err != nil {
		return fmt.Errorf("marshal json: %w", err)
	}
	data = append(data, '\n')
	if err := os.WriteFile(outPath, data, 0o644); err != nil {
		return fmt.Errorf("write %s: %w", outPath, err)
	}
	return nil
}

func (c *collector) canonicalizeTypesLocked() []TypeDesc {
	newIDs := make(map[int]int, len(c.typesList))
	newTypes := make([]TypeDesc, 0, len(c.typesList))

	var remap func(oldID int) int
	remap = func(oldID int) int {
		if oldID <= 0 || oldID > len(c.typesList) {
			return 0
		}
		if nid, ok := newIDs[oldID]; ok {
			return nid
		}
		nid := len(newTypes) + 1
		newIDs[oldID] = nid
		newTypes = append(newTypes, TypeDesc{ID: nid})

		td := c.typesList[oldID-1]
		td.ID = nid
		td.Elem = remap(td.Elem)
		td.Key = remap(td.Key)
		if len(td.Fields) > 0 {
			fields := make([]StructFieldDesc, len(td.Fields))
			for i, f := range td.Fields {
				f.TypeID = remap(f.TypeID)
				fields[i] = f
			}
			td.Fields = fields
		}
		if len(td.TupleElems) > 0 {
			elems := make([]int, len(td.TupleElems))
			for i, e := range td.TupleElems {
				elems[i] = remap(e)
			}
			td.TupleElems = elems
		}
		if td.Recv != nil {
			r := *td.Recv
			r.TypeID = remap(r.TypeID)
			td.Recv = &r
		}
		if len(td.Params) > 0 {
			params := make([]ParamDesc, len(td.Params))
			for i, p := range td.Params {
				p.TypeID = remap(p.TypeID)
				params[i] = p
			}
			td.Params = params
		}
		if len(td.Results) > 0 {
			results := make([]ParamDesc, len(td.Results))
			for i, r := range td.Results {
				r.TypeID = remap(r.TypeID)
				results[i] = r
			}
			td.Results = results
		}
		if len(td.Methods) > 0 {
			methods := make([]MethodDesc, len(td.Methods))
			for i, m := range td.Methods {
				m.TypeID = remap(m.TypeID)
				methods[i] = m
			}
			td.Methods = methods
		}
		newTypes[nid-1] = td
		return nid
	}

	remapAux := func(aux *AuxDesc) {
		if aux == nil {
			return
		}
		aux.TypeID = remap(aux.TypeID)
		for i := range aux.CallArgs {
			aux.CallArgs[i].TypeID = remap(aux.CallArgs[i].TypeID)
		}
		for i := range aux.CallResults {
			aux.CallResults[i].TypeID = remap(aux.CallResults[i].TypeID)
		}
	}

	for fi := range c.funcs {
		fn := &c.funcs[fi]
		fn.TypeID = remap(fn.TypeID)
		for i := range fn.Params {
			fn.Params[i].TypeID = remap(fn.Params[i].TypeID)
		}
		for i := range fn.Results {
			fn.Results[i].TypeID = remap(fn.Results[i].TypeID)
		}
		for i := range fn.Locals {
			fn.Locals[i].TypeID = remap(fn.Locals[i].TypeID)
		}
		for bi := range fn.Blocks {
			b := &fn.Blocks[bi]
			remapAux(b.Aux)
			for vi := range b.Values {
				v := &b.Values[vi]
				v.TypeID = remap(v.TypeID)
				remapAux(v.Aux)
			}
		}
	}

	return newTypes
}

func symKindString(k objabi.SymKind) string {
	switch k {
	case objabi.STEXT:
		return "text"
	case objabi.SRODATA:
		return "rodata"
	case objabi.SNOPTRDATA:
		return "noptrdata"
	case objabi.SDATA:
		return "data"
	case objabi.SBSS:
		return "bss"
	case objabi.SNOPTRBSS:
		return "noptrbss"
	case objabi.STLSBSS:
		return "tlsbss"
	default:
		return k.String()
	}
}
