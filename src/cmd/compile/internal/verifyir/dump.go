// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package verifyir

import (
	"cmd/compile/internal/base"
	"cmd/compile/internal/ir"
	"cmd/compile/internal/types"
	"cmd/internal/src"
	"go/constant"
	"strings"
)

// Dump extracts the full typed IR of target and writes it to path.
func Dump(target *ir.Package, path string) error {
	return Write(Extract(target), path)
}

// Extract converts target into a self-contained Package snapshot suitable for
// serialization. Callers should invoke Extract before inlining, devirtualization,
// escape analysis, or SSA code generation mutate function bodies.
func Extract(target *ir.Package) *Package {
	d := newDumper()
	d.pkg.PkgPath = base.Ctxt.Pkgpath
	d.pkg.PtrSize = types.PtrSize

	for _, imp := range target.Imports {
		if imp != nil {
			d.pkg.Imports = append(d.pkg.Imports, imp.Path)
		}
	}

	for _, n := range target.Externs {
		d.dumpExtern(n)
	}

	for _, fn := range target.Funcs {
		d.dumpFunc(fn)
	}

	return d.pkg
}

// AppendNewFuncs appends any functions in funcs whose symbol identity has not
// already been captured in pkg. This allows gc/main.go to snapshot user function
// bodies before inlining/devirtualization and then append compiler-generated
// wrappers created later by noder.MakeWrappers without overwriting pre-inlining
// function bodies.
func AppendNewFuncs(pkg *Package, funcs []*ir.Func) {
	d := newDumper()
	d.pkg = pkg
	for _, fn := range pkg.Funcs {
		d.seenFuncs[fn.Sym] = true
	}
	for _, td := range pkg.Types {
		d.seenTypes[td.Sym] = true
	}
	for _, fn := range funcs {
		d.dumpFunc(fn)
	}
}

type dumper struct {
	pkg       *Package
	seenTypes map[string]bool
	seenFuncs map[string]bool
}

func newDumper() *dumper {
	return &dumper{
		pkg: &Package{
			Version: FormatVersion,
		},
		seenTypes: make(map[string]bool),
		seenFuncs: make(map[string]bool),
	}
}

func filePos(pos src.XPos) FilePos {
	if !pos.IsKnown() || base.Ctxt == nil {
		return FilePos{}
	}
	p := base.Ctxt.PosTable.Pos(pos)
	return FilePos{
		File: p.Filename(),
		Line: int(p.Line()),
		Col:  int(p.Col()),
	}
}

func fullSym(sym *types.Sym) string {
	if sym == nil {
		return ""
	}
	if sym.Pkg != nil && sym.Pkg.Path != "" {
		prefix := sym.Pkg.Path + "."
		if !strings.HasPrefix(sym.Name, prefix) {
			return prefix + sym.Name
		}
	}
	return sym.Name
}

func shortName(sym *types.Sym) string {
	if sym == nil {
		return ""
	}
	name := sym.Name
	depth := 0
	lastDot := -1
	for i := 0; i < len(name); i++ {
		switch name[i] {
		case '[':
			depth++
		case ']':
			if depth > 0 {
				depth--
			}
		case '.':
			if depth == 0 {
				lastDot = i
			}
		}
	}
	if lastDot >= 0 {
		return name[lastDot+1:]
	}
	return name
}

func (d *dumper) dumpExtern(n *ir.Name) {
	if n == nil {
		return
	}
	switch n.Op() {
	case ir.OTYPE:
		if n.Type() != nil {
			d.recordNamedType(n.Type())
		}
	case ir.OLITERAL:
		g := GlobalDecl{
			Sym:      fullSym(n.Sym()),
			Name:     shortName(n.Sym()),
			Type:     d.dumpType(n.Type()),
			IsConst:  true,
			ConstVal: dumpLitVal(n.Val()),
			Pos:      filePos(n.Pos()),
		}
		d.pkg.Globals = append(d.pkg.Globals, g)
	case ir.ONAME:
		g := GlobalDecl{
			Sym:  fullSym(n.Sym()),
			Name: shortName(n.Sym()),
			Type: d.dumpType(n.Type()),
			Pos:  filePos(n.Pos()),
		}
		if n.Defn != nil {
			switch def := n.Defn.(type) {
			case *ir.AssignStmt:
				if def.Y != nil {
					e := d.dumpExpr(def.Y)
					g.Init = &e
				}
			}
		}
		d.pkg.Globals = append(d.pkg.Globals, g)
	}
}

func (d *dumper) recordNamedType(t *types.Type) {
	if t == nil || t.Sym() == nil {
		return
	}
	sym := t.LinkString()
	if sym == "" {
		sym = fullSym(t.Sym())
	}
	if d.seenTypes[sym] {
		return
	}
	d.seenTypes[sym] = true

	td := TypeDecl{
		Sym:        sym,
		Name:       shortName(t.Sym()),
		Underlying: d.dumpTypeUnderlying(t),
		Pos:        filePos(t.Pos()),
	}
	if t.IsInterface() {
		for _, m := range t.AllMethods() {
			td.Methods = append(td.Methods, d.dumpMethodSig(m))
		}
	} else {
		for _, m := range t.Methods() {
			td.Methods = append(td.Methods, d.dumpMethodSig(m))
		}
	}
	d.pkg.Types = append(d.pkg.Types, td)
}

func (d *dumper) dumpType(t *types.Type) TypeDesc {
	if t == nil {
		return TypeDesc{Kind: TypeUnknown}
	}
	if t.Sym() != nil && t.Kind() != types.TINTER {
		// Record basic named builtins as their primitive kind unless user-defined.
		if t.Sym().Pkg != nil && t.Sym().Pkg != types.BuiltinPkg && t.Sym().Pkg != types.UnsafePkg {
			sym := t.LinkString()
			if sym == "" {
				sym = fullSym(t.Sym())
			}
			d.recordNamedType(t)
			return TypeDesc{Kind: TypeNamed, Sym: sym}
		}
	}
	if t.Sym() != nil && t.Kind() == types.TINTER && t.Sym().Pkg != nil && t.Sym().Pkg != types.BuiltinPkg {
		sym := t.LinkString()
		if sym == "" {
			sym = fullSym(t.Sym())
		}
		d.recordNamedType(t)
		return TypeDesc{Kind: TypeNamed, Sym: sym}
	}
	return d.dumpTypeUnderlying(t)
}

func (d *dumper) dumpTypeUnderlying(t *types.Type) TypeDesc {
	if t == nil {
		return TypeDesc{Kind: TypeUnknown}
	}
	switch t.Kind() {
	case types.TBOOL:
		return TypeDesc{Kind: TypeBool}
	case types.TINT:
		return TypeDesc{Kind: TypeInt}
	case types.TINT8:
		return TypeDesc{Kind: TypeInt8}
	case types.TINT16:
		return TypeDesc{Kind: TypeInt16}
	case types.TINT32:
		return TypeDesc{Kind: TypeInt32}
	case types.TINT64:
		return TypeDesc{Kind: TypeInt64}
	case types.TUINT:
		return TypeDesc{Kind: TypeUint}
	case types.TUINT8:
		return TypeDesc{Kind: TypeUint8}
	case types.TUINT16:
		return TypeDesc{Kind: TypeUint16}
	case types.TUINT32:
		return TypeDesc{Kind: TypeUint32}
	case types.TUINT64:
		return TypeDesc{Kind: TypeUint64}
	case types.TUINTPTR:
		return TypeDesc{Kind: TypeUintptr}
	case types.TFLOAT32:
		return TypeDesc{Kind: TypeFloat32}
	case types.TFLOAT64:
		return TypeDesc{Kind: TypeFloat64}
	case types.TCOMPLEX64:
		return TypeDesc{Kind: TypeComplex64}
	case types.TCOMPLEX128:
		return TypeDesc{Kind: TypeComplex128}
	case types.TSTRING:
		return TypeDesc{Kind: TypeString}
	case types.TUNSAFEPTR:
		return TypeDesc{Kind: TypeUnsafePtr}
	case types.TPTR:
		elem := d.dumpType(t.Elem())
		return TypeDesc{Kind: TypePtr, Elem: &elem}
	case types.TARRAY:
		elem := d.dumpType(t.Elem())
		return TypeDesc{Kind: TypeArray, Elem: &elem, Len: t.NumElem()}
	case types.TSLICE:
		elem := d.dumpType(t.Elem())
		return TypeDesc{Kind: TypeSlice, Elem: &elem}
	case types.TMAP:
		key := d.dumpType(t.Key())
		elem := d.dumpType(t.Elem())
		return TypeDesc{Kind: TypeMap, Key: &key, Elem: &elem}
	case types.TCHAN:
		elem := d.dumpType(t.Elem())
		dir := ChanBoth
		switch t.ChanDir() {
		case types.Crecv:
			dir = ChanRecv
		case types.Csend:
			dir = ChanSend
		}
		return TypeDesc{Kind: TypeChan, Elem: &elem, ChanDir: dir}
	case types.TSTRUCT:
		td := TypeDesc{Kind: TypeStruct}
		for _, f := range t.Fields() {
			td.Fields = append(td.Fields, FieldDesc{
				Name:     fieldName(f),
				Type:     d.dumpType(f.Type),
				Tag:      f.Note,
				Embedded: f.Embedded != 0,
			})
		}
		return td
	case types.TINTER:
		td := TypeDesc{Kind: TypeInterface}
		for _, m := range t.AllMethods() {
			td.Methods = append(td.Methods, d.dumpMethodSig(m))
		}
		return td
	case types.TFUNC:
		td := TypeDesc{Kind: TypeFunc}
		if r := t.Recv(); r != nil {
			fd := FieldDesc{Name: fieldName(r), Type: d.dumpType(r.Type)}
			td.Recv = &fd
		}
		for _, p := range t.Params() {
			td.Params = append(td.Params, FieldDesc{
				Name:     fieldName(p),
				Type:     d.dumpType(p.Type),
				Variadic: p.IsDDD(),
			})
		}
		for _, r := range t.Results() {
			td.Results = append(td.Results, FieldDesc{
				Name: fieldName(r),
				Type: d.dumpType(r.Type),
			})
		}
		return td
	default:
		return TypeDesc{Kind: TypeUnknown, Sym: t.LinkString()}
	}
}

func (d *dumper) dumpMethodSig(m *types.Field) MethodSig {
	sig := MethodSig{
		Name: shortName(m.Sym),
		Sym:  fullSym(m.Sym),
	}
	if m.Type != nil && m.Type.Kind() == types.TFUNC {
		for _, p := range m.Type.Params() {
			sig.Params = append(sig.Params, FieldDesc{
				Name:     fieldName(p),
				Type:     d.dumpType(p.Type),
				Variadic: p.IsDDD(),
			})
		}
		for _, r := range m.Type.Results() {
			sig.Results = append(sig.Results, FieldDesc{
				Name: fieldName(r),
				Type: d.dumpType(r.Type),
			})
		}
	}
	return sig
}

func fieldName(f *types.Field) string {
	if f == nil || f.Sym == nil {
		return ""
	}
	return f.Sym.Name
}

func (d *dumper) dumpFunc(fn *ir.Func) {
	if fn == nil || fn.Nname == nil {
		return
	}
	sym := fullSym(fn.Sym())
	if d.seenFuncs[sym] {
		return
	}
	d.seenFuncs[sym] = true

	fd := FuncDecl{
		Sym:       sym,
		Name:      shortName(fn.Sym()),
		IsClosure: fn.OClosure != nil,
		IsWrapper: fn.Dupok() && fn.Pos() == base.AutogeneratedPos,
		Pos:       filePos(fn.Pos()),
	}

	if sig := fn.Type(); sig != nil {
		if recv := sig.Recv(); recv != nil {
			fd.IsMethod = true
			fd.RecvName = fieldName(recv)
			if recv.Type != nil {
				fd.Recv = recv.Type.LinkString()
				d.dumpType(recv.Type)
			}
		}
		for _, p := range sig.Params() {
			fd.Params = append(fd.Params, Var{
				Name:     fieldName(p),
				Type:     d.dumpType(p.Type),
				Variadic: p.IsDDD(),
			})
		}
		for _, r := range sig.Results() {
			fd.Results = append(fd.Results, Var{
				Name: fieldName(r),
				Type: d.dumpType(r.Type),
			})
		}
	}

	for _, n := range fn.Dcl {
		if n != nil && n.Class == ir.PAUTO {
			fd.Locals = append(fd.Locals, Var{
				Name: n.Sym().Name,
				Type: d.dumpType(n.Type()),
			})
		}
	}
	for _, cv := range fn.ClosureVars {
		if cv != nil {
			fd.ClosureVars = append(fd.ClosureVars, Var{
				Name:  cv.Sym().Name,
				Type:  d.dumpType(cv.Type()),
				ByVal: cv.Byval(),
			})
		}
	}

	fd.Body = d.dumpStmts(fn.Body)
	d.pkg.Funcs = append(d.pkg.Funcs, fd)
}

func (d *dumper) dumpStmts(nodes ir.Nodes) []Stmt {
	if len(nodes) == 0 {
		return nil
	}
	out := make([]Stmt, 0, len(nodes))
	for _, n := range nodes {
		if n == nil {
			continue
		}
		out = append(out, d.dumpStmt(n))
	}
	return out
}

func (d *dumper) dumpStmt(n ir.Node) Stmt {
	if n == nil {
		return Stmt{Kind: StmtUnknown}
	}
	s := Stmt{
		Op:   n.Op().String(),
		Pos:  filePos(n.Pos()),
		Init: d.dumpStmts(n.Init()),
	}

	switch n := n.(type) {
	case *ir.Decl:
		s.Kind = StmtDecl
		if n.X != nil {
			v := Var{
				Name: n.X.Sym().Name,
				Type: d.dumpType(n.X.Type()),
			}
			s.Var = &v
		}
	case *ir.AssignStmt:
		s.Kind = StmtAssign
		s.Def = n.Def
		if n.X != nil {
			s.Lhs = []Expr{d.dumpExpr(n.X)}
		}
		if n.Y != nil {
			s.Rhs = []Expr{d.dumpExpr(n.Y)}
		}
	case *ir.AssignListStmt:
		s.Kind = StmtAssign
		s.Def = n.Def
		s.Lhs = d.dumpExprs(n.Lhs)
		s.Rhs = d.dumpExprs(n.Rhs)
	case *ir.AssignOpStmt:
		s.Kind = StmtAssignOp
		s.Op = n.AsOp.String()
		s.IncDec = n.IncDec
		if n.X != nil {
			e := d.dumpExpr(n.X)
			s.Target = &e
		}
		if n.Y != nil {
			e := d.dumpExpr(n.Y)
			s.Value = &e
		}
	case *ir.BlockStmt:
		s.Kind = StmtBlock
		s.Body = d.dumpStmts(n.List)
	case *ir.IfStmt:
		s.Kind = StmtIf
		if n.Cond != nil {
			e := d.dumpExpr(n.Cond)
			s.Cond = &e
		}
		s.Body = d.dumpStmts(n.Body)
		s.Else = d.dumpStmts(n.Else)
	case *ir.ForStmt:
		s.Kind = StmtFor
		if n.Label != nil {
			s.Label = n.Label.Name
		}
		if n.Cond != nil {
			e := d.dumpExpr(n.Cond)
			s.Cond = &e
		}
		if n.Post != nil {
			p := d.dumpStmt(n.Post)
			s.Post = &p
		}
		s.Body = d.dumpStmts(n.Body)
	case *ir.RangeStmt:
		s.Kind = StmtRange
		s.Def = n.Def
		if n.Label != nil {
			s.Label = n.Label.Name
		}
		if n.Key != nil {
			e := d.dumpExpr(n.Key)
			s.Key = &e
		}
		if n.Value != nil {
			e := d.dumpExpr(n.Value)
			s.Value = &e
		}
		if n.X != nil {
			e := d.dumpExpr(n.X)
			s.X = &e
		}
		s.Body = d.dumpStmts(n.Body)
	case *ir.SwitchStmt:
		s.Kind = StmtSwitch
		if n.Label != nil {
			s.Label = n.Label.Name
		}
		if n.Tag != nil {
			if tsw, ok := n.Tag.(*ir.TypeSwitchGuard); ok {
				s.TypeSwitch = true
				if tsw.Tag != nil && tsw.Tag.Sym() != nil {
					s.TypeSwitchVar = tsw.Tag.Sym().Name
				}
				if tsw.X != nil {
					e := d.dumpExpr(tsw.X)
					s.X = &e
				}
			} else {
				e := d.dumpExpr(n.Tag)
				s.X = &e
			}
		}
		for _, c := range n.Cases {
			cc := CaseClause{
				Pos:  filePos(c.Pos()),
				List: d.dumpExprs(c.List),
				Body: d.dumpStmts(c.Body),
			}
			if c.Var != nil {
				v := Var{
					Name: c.Var.Sym().Name,
					Type: d.dumpType(c.Var.Type()),
				}
				cc.Var = &v
			}
			s.Cases = append(s.Cases, cc)
		}
	case *ir.SelectStmt:
		s.Kind = StmtSelect
		if n.Label != nil {
			s.Label = n.Label.Name
		}
		for _, c := range n.Cases {
			cc := CommClause{
				Pos:  filePos(c.Pos()),
				Body: d.dumpStmts(c.Body),
			}
			if c.Comm != nil {
				cs := d.dumpStmt(c.Comm)
				cc.Comm = &cs
			}
			s.CommCases = append(s.CommCases, cc)
		}
	case *ir.ReturnStmt:
		s.Kind = StmtReturn
		s.Results = d.dumpExprs(n.Results)
	case *ir.SendStmt:
		s.Kind = StmtSend
		if n.Chan != nil {
			e := d.dumpExpr(n.Chan)
			s.Chan = &e
		}
		if n.Value != nil {
			e := d.dumpExpr(n.Value)
			s.Value = &e
		}
	case *ir.GoDeferStmt:
		if n.Op() == ir.OGO {
			s.Kind = StmtGo
		} else {
			s.Kind = StmtDefer
		}
		if n.Call != nil {
			e := d.dumpExpr(n.Call)
			s.Call = &e
		}
	case *ir.BranchStmt:
		s.Kind = StmtBranch
		if n.Label != nil {
			s.Label = n.Label.Name
		}
	case *ir.LabelStmt:
		s.Kind = StmtLabel
		if n.Label != nil {
			s.Label = n.Label.Name
		}
	case *ir.TailCallStmt:
		s.Kind = StmtTailCall
		if n.Call != nil {
			e := d.dumpExpr(n.Call)
			s.Call = &e
		}
	default:
		// Statement-like expressions such as CallExpr, UnaryExpr (OPANIC, OCLOSE, ORECV), etc.
		e := d.dumpExpr(n)
		s.Kind = StmtExpr
		s.Expr = &e
	}
	return s
}

func (d *dumper) dumpExprs(nodes ir.Nodes) []Expr {
	if len(nodes) == 0 {
		return nil
	}
	out := make([]Expr, 0, len(nodes))
	for _, n := range nodes {
		if n == nil {
			continue
		}
		out = append(out, d.dumpExpr(n))
	}
	return out
}

func (d *dumper) dumpExpr(n ir.Node) Expr {
	if n == nil {
		return Expr{Kind: ExprUnknown}
	}
	e := Expr{
		Op:   n.Op().String(),
		Type: d.dumpType(n.Type()),
		Pos:  filePos(n.Pos()),
		Init: d.dumpStmts(n.Init()),
	}

	switch n := n.(type) {
	case *ir.Name:
		e.Kind = ExprIdent
		e.Name = n.Sym().Name
		e.Sym = fullSym(n.Sym())
		e.Class = n.Class.String()
		if n.Op() == ir.OLITERAL && n.Val() != nil {
			e.Kind = ExprLit
			e.Lit = dumpLitVal(n.Val())
		} else if n.Op() == ir.OTYPE {
			e.Kind = ExprType
		}
	case *ir.Ident:
		e.Kind = ExprIdent
		if n.Sym() != nil {
			e.Name = n.Sym().Name
			e.Sym = fullSym(n.Sym())
		}
	case *ir.BasicLit:
		e.Kind = ExprLit
		e.Lit = dumpLitVal(n.Val())
	case *ir.NilExpr:
		e.Kind = ExprNil
	case *ir.BinaryExpr:
		e.Kind = ExprBinary
		if n.X != nil {
			x := d.dumpExpr(n.X)
			e.X = &x
		}
		if n.Y != nil {
			y := d.dumpExpr(n.Y)
			e.Y = &y
		}
	case *ir.LogicalExpr:
		e.Kind = ExprBinary
		if n.X != nil {
			x := d.dumpExpr(n.X)
			e.X = &x
		}
		if n.Y != nil {
			y := d.dumpExpr(n.Y)
			e.Y = &y
		}
	case *ir.AddStringExpr:
		e.Kind = ExprAddStr
		e.Args = d.dumpExprs(n.List)
	case *ir.UnaryExpr:
		e.Kind = ExprUnary
		if n.X != nil {
			x := d.dumpExpr(n.X)
			e.X = &x
		}
	case *ir.AddrExpr:
		e.Kind = ExprUnary
		if n.X != nil {
			x := d.dumpExpr(n.X)
			e.X = &x
		}
	case *ir.StarExpr:
		e.Kind = ExprUnary
		if n.X != nil {
			x := d.dumpExpr(n.X)
			e.X = &x
		}
	case *ir.CallExpr:
		e.Kind = ExprCall
		e.IsDDD = n.IsDDD
		if n.Fun != nil {
			f := d.dumpExpr(n.Fun)
			e.Fun = &f
		}
		e.Args = d.dumpExprs(n.Args)
	case *ir.SelectorExpr:
		e.Kind = ExprSelector
		if n.X != nil {
			x := d.dumpExpr(n.X)
			e.X = &x
		}
		if n.Sel != nil {
			e.Sel = n.Sel.Name
		}
		switch n.Op() {
		case ir.ODOTMETH, ir.ODOTINTER, ir.OMETHVALUE, ir.OMETHEXPR:
			if n.Selection != nil {
				if n.Selection.Nname != nil && n.Selection.Nname.Sym() != nil {
					e.Sym = fullSym(n.Selection.Nname.Sym())
				} else if n.Selection.Type != nil && n.Selection.Type.Recv() != nil && n.Selection.Type.Recv().Type != nil && n.Selection.Sym != nil {
					e.Sym = n.Selection.Type.Recv().Type.LinkString() + "." + n.Selection.Sym.Name
				} else if n.X != nil && n.X.Type() != nil && n.Selection.Sym != nil {
					e.Sym = n.X.Type().LinkString() + "." + n.Selection.Sym.Name
				}
			}
		}
	case *ir.IndexExpr:
		e.Kind = ExprIndex
		if n.X != nil {
			x := d.dumpExpr(n.X)
			e.X = &x
		}
		if n.Index != nil {
			idx := d.dumpExpr(n.Index)
			e.Index = &idx
		}
	case *ir.SliceExpr:
		e.Kind = ExprSlice
		if n.X != nil {
			x := d.dumpExpr(n.X)
			e.X = &x
		}
		if n.Low != nil {
			lo := d.dumpExpr(n.Low)
			e.Low = &lo
		}
		if n.High != nil {
			hi := d.dumpExpr(n.High)
			e.High = &hi
		}
		if n.Max != nil {
			mx := d.dumpExpr(n.Max)
			e.Max = &mx
		}
	case *ir.ConvExpr:
		e.Kind = ExprConv
		if n.X != nil {
			x := d.dumpExpr(n.X)
			e.X = &x
		}
	case *ir.TypeAssertExpr:
		e.Kind = ExprTypeAssert
		e.CommaOk = n.Op() == ir.ODOTTYPE2
		if n.X != nil {
			x := d.dumpExpr(n.X)
			e.X = &x
		}
	case *ir.DynamicTypeAssertExpr:
		e.Kind = ExprTypeAssert
		e.CommaOk = n.Op() == ir.ODYNAMICDOTTYPE2
		if n.X != nil {
			x := d.dumpExpr(n.X)
			e.X = &x
		}
	case *ir.CompLitExpr:
		e.Kind = ExprCompLit
		e.Args = d.dumpExprs(n.List)
	case *ir.KeyExpr:
		e.Kind = ExprKeyVal
		if n.Key != nil {
			k := d.dumpExpr(n.Key)
			e.Key = &k
		}
		if n.Value != nil {
			v := d.dumpExpr(n.Value)
			e.Value = &v
		}
	case *ir.StructKeyExpr:
		e.Kind = ExprKeyVal
		if n.Field != nil {
			e.Field = fieldName(n.Field)
		}
		if n.Value != nil {
			v := d.dumpExpr(n.Value)
			e.Value = &v
		}
	case *ir.MakeExpr:
		e.Kind = ExprMake
		if n.Len != nil {
			l := d.dumpExpr(n.Len)
			e.Len = &l
		}
		if n.Cap != nil {
			c := d.dumpExpr(n.Cap)
			e.Cap = &c
		}
	case *ir.ClosureExpr:
		e.Kind = ExprClosure
		if n.Func != nil {
			e.FuncSym = fullSym(n.Func.Sym())
			// Ensure referenced closures are emitted even if not yet listed in target.Funcs.
			d.dumpFunc(n.Func)
		}
	case *ir.ParenExpr:
		e.Kind = ExprParen
		if n.X != nil {
			x := d.dumpExpr(n.X)
			e.X = &x
		}
	default:
		if n.Op() == ir.OTYPE {
			e.Kind = ExprType
			if n.Sym() != nil {
				e.Name = n.Sym().Name
				e.Sym = fullSym(n.Sym())
			}
		} else {
			e.Kind = ExprUnknown
		}
	}
	return e
}

func dumpLitVal(v constant.Value) *LitVal {
	if v == nil {
		return nil
	}
	lv := &LitVal{
		Exact: v.ExactString(),
		Text:  v.String(),
	}
	switch v.Kind() {
	case constant.Bool:
		lv.Kind = LitBool
		lv.Bool = constant.BoolVal(v)
	case constant.Int:
		lv.Kind = LitInt
	case constant.Float:
		lv.Kind = LitFloat
	case constant.Complex:
		lv.Kind = LitComplex
	case constant.String:
		lv.Kind = LitString
		lv.Text = constant.StringVal(v)
	default:
		lv.Kind = LitUnknown
	}
	return lv
}
