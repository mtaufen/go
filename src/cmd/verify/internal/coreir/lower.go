// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package coreir

import (
	"cmd/internal/verifyir"
	"fmt"
	"strings"
)

// Lower converts a verifyir.Package (.vir snapshot) into a Phase 1 Core Go IR
// Program. It resolves int, uint, and uintptr bit widths from pkg.PtrSize,
// records explicit LIFO defer/panic/recover and concurrency markers, computes
// deterministic structural anchor paths without reading FilePos, and returns an
// *UnsupportedError for constructs outside Phase 1 (such as reflect, unsafe,
// floats, complex numbers, and maps).
func Lower(pkg *verifyir.Package) (*Program, error) {
	if pkg == nil {
		return nil, fmt.Errorf("coreir: nil verifyir package")
	}
	if pkg.Version != verifyir.FormatVersion {
		return nil, fmt.Errorf("coreir: unsupported verifyir version %d (want %d)", pkg.Version, verifyir.FormatVersion)
	}
	if pkg.PtrSize != 4 && pkg.PtrSize != 8 {
		return nil, fmt.Errorf("coreir: invalid PtrSize %d (want 4 or 8)", pkg.PtrSize)
	}

	l := &lowerer{
		pkg: pkg,
		prog: &Program{
			PkgPath: pkg.PkgPath,
			PtrSize: pkg.PtrSize,
			Types:   make(map[string]Type, len(pkg.Types)),
			Funcs:   make(map[string]*Func, len(pkg.Funcs)),
			Globals: make(map[string]Global, len(pkg.Globals)),
		},
	}

	for _, imp := range pkg.Imports {
		if err := l.checkImport(imp); err != nil {
			return nil, err
		}
	}

	for _, td := range pkg.Types {
		if td.Sym == "sync.Mutex" {
			l.prog.Types[td.Sym] = Type{Kind: TypeMutex, Sym: td.Sym}
			continue
		}
		if err := l.checkSym(td.Sym, "type "+td.Sym); err != nil {
			return nil, err
		}
		isExternal := pkg.PkgPath != "" && strings.Contains(td.Sym, ".") && !strings.HasPrefix(td.Sym, pkg.PkgPath+".")
		t, err := l.lowerType(td.Underlying, "type "+td.Sym, isExternal)
		if err != nil {
			if isExternal {
				l.prog.Types[td.Sym] = Type{Kind: TypeInvalid, Sym: td.Sym}
				continue
			}
			return nil, err
		}
		t.Sym = td.Sym
		for _, m := range td.Methods {
			ms, err := l.lowerMethodSig(m, "type "+td.Sym)
			if err != nil {
				if isExternal {
					continue
				}
				return nil, err
			}
			t.Methods = append(t.Methods, ms)
		}
		l.prog.Types[td.Sym] = t
	}

	for _, g := range pkg.Globals {
		ctx := "global " + g.Sym
		if err := l.checkSym(g.Sym, ctx); err != nil {
			return nil, err
		}
		gt, err := l.lowerType(g.Type, ctx, true)
		if err != nil {
			return nil, err
		}
		cg := Global{
			Sym:     g.Sym,
			Name:    g.Name,
			Type:    gt,
			IsConst: g.IsConst,
		}
		if g.ConstVal != nil {
			lv, err := lowerLitVal(g.ConstVal, ctx)
			if err != nil {
				return nil, err
			}
			cg.ConstVal = lv
		}
		if g.Init != nil {
			e, err := l.lowerExpr(*g.Init, ctx, nil)
			if err != nil {
				return nil, err
			}
			cg.Init = &e
		}
		l.prog.Globals[g.Sym] = cg
	}

	for _, fd := range pkg.Funcs {
		fn, err := l.lowerFunc(fd)
		if err != nil {
			return nil, err
		}
		l.prog.Funcs[fn.Sym] = fn
	}

	return l.prog, nil
}

type lowerer struct {
	pkg  *verifyir.Package
	prog *Program
}

func (l *lowerer) checkImport(imp string) error {
	switch imp {
	case "reflect", "unsafe", "C":
		return &UnsupportedError{
			Context:   "package " + l.pkg.PkgPath,
			Construct: imp,
			Detail:    "package is outside the Phase 1 Core Go IR subset",
		}
	}
	if strings.HasPrefix(imp, "reflect/") {
		return &UnsupportedError{
			Context:   "package " + l.pkg.PkgPath,
			Construct: imp,
			Detail:    "package is outside the Phase 1 Core Go IR subset",
		}
	}
	return nil
}

func (l *lowerer) checkSym(sym, ctx string) error {
	if sym == "" {
		return nil
	}
	switch {
	case sym == "reflect" || strings.HasPrefix(sym, "reflect.") || strings.HasPrefix(sym, "reflect/"):
		return &UnsupportedError{
			Context:   ctx,
			Construct: "reflect",
			Detail:    "symbol " + sym,
		}
	case sym == "unsafe" || strings.HasPrefix(sym, "unsafe."):
		return &UnsupportedError{
			Context:   ctx,
			Construct: "unsafe",
			Detail:    "symbol " + sym,
		}
	case strings.HasPrefix(sym, "_Cfunc_") || strings.HasPrefix(sym, "_Ctype_"):
		return &UnsupportedError{
			Context:   ctx,
			Construct: "cgo",
			Detail:    "symbol " + sym,
		}
	}
	return nil
}

func (l *lowerer) ptrBits() int {
	return l.pkg.PtrSize * 8
}

func (l *lowerer) lowerType(td verifyir.TypeDesc, ctx string, allowUnknown bool) (Type, error) {
	switch td.Kind {
	case verifyir.TypeUnknown:
		if allowUnknown {
			return Type{Kind: TypeInvalid}, nil
		}
		return Type{}, &UnsupportedError{Context: ctx, Construct: "unknown type", Detail: td.Sym}
	case verifyir.TypeBool:
		return Type{Kind: TypeBool}, nil
	case verifyir.TypeInt:
		if l.pkg.PtrSize == 4 {
			return Type{Kind: TypeInt32, Bits: 32, Signed: true}, nil
		}
		return Type{Kind: TypeInt64, Bits: 64, Signed: true}, nil
	case verifyir.TypeInt8:
		return Type{Kind: TypeInt8, Bits: 8, Signed: true}, nil
	case verifyir.TypeInt16:
		return Type{Kind: TypeInt16, Bits: 16, Signed: true}, nil
	case verifyir.TypeInt32:
		return Type{Kind: TypeInt32, Bits: 32, Signed: true}, nil
	case verifyir.TypeInt64:
		return Type{Kind: TypeInt64, Bits: 64, Signed: true}, nil
	case verifyir.TypeUint:
		if l.pkg.PtrSize == 4 {
			return Type{Kind: TypeUint32, Bits: 32, Signed: false}, nil
		}
		return Type{Kind: TypeUint64, Bits: 64, Signed: false}, nil
	case verifyir.TypeUint8:
		return Type{Kind: TypeUint8, Bits: 8, Signed: false}, nil
	case verifyir.TypeUint16:
		return Type{Kind: TypeUint16, Bits: 16, Signed: false}, nil
	case verifyir.TypeUint32:
		return Type{Kind: TypeUint32, Bits: 32, Signed: false}, nil
	case verifyir.TypeUint64:
		return Type{Kind: TypeUint64, Bits: 64, Signed: false}, nil
	case verifyir.TypeUintptr:
		return Type{Kind: TypeUintptr, Bits: l.ptrBits(), Signed: false}, nil
	case verifyir.TypeFloat32, verifyir.TypeFloat64:
		return Type{}, &UnsupportedError{Context: ctx, Construct: "float", Detail: "floating-point types are outside Phase 1"}
	case verifyir.TypeComplex64, verifyir.TypeComplex128:
		return Type{}, &UnsupportedError{Context: ctx, Construct: "complex", Detail: "complex types are outside Phase 1"}
	case verifyir.TypeMap:
		return Type{}, &UnsupportedError{Context: ctx, Construct: "map", Detail: "map types are outside Phase 1"}
	case verifyir.TypeUnsafePtr:
		return Type{}, &UnsupportedError{Context: ctx, Construct: "unsafe.Pointer", Detail: "unsafe pointers are outside Phase 1"}
	case verifyir.TypeString:
		return Type{Kind: TypeString}, nil
	case verifyir.TypePtr:
		if td.Elem == nil {
			return Type{Kind: TypePtr}, nil
		}
		elem, err := l.lowerType(*td.Elem, ctx, allowUnknown)
		if err != nil {
			return Type{}, err
		}
		return Type{Kind: TypePtr, Elem: &elem}, nil
	case verifyir.TypeArray:
		var elemPtr *Type
		if td.Elem != nil {
			elem, err := l.lowerType(*td.Elem, ctx, allowUnknown)
			if err != nil {
				return Type{}, err
			}
			elemPtr = &elem
		}
		return Type{Kind: TypeArray, Elem: elemPtr, Len: td.Len}, nil
	case verifyir.TypeSlice:
		var elemPtr *Type
		if td.Elem != nil {
			elem, err := l.lowerType(*td.Elem, ctx, allowUnknown)
			if err != nil {
				return Type{}, err
			}
			elemPtr = &elem
		}
		return Type{Kind: TypeSlice, Elem: elemPtr}, nil
	case verifyir.TypeChan:
		var elemPtr *Type
		if td.Elem != nil {
			elem, err := l.lowerType(*td.Elem, ctx, allowUnknown)
			if err != nil {
				return Type{}, err
			}
			elemPtr = &elem
		}
		dir := ChanNone
		switch td.ChanDir {
		case verifyir.ChanRecv:
			dir = ChanRecv
		case verifyir.ChanSend:
			dir = ChanSend
		case verifyir.ChanBoth:
			dir = ChanBoth
		}
		return Type{Kind: TypeChan, Elem: elemPtr, ChanDir: dir}, nil
	case verifyir.TypeStruct:
		t := Type{Kind: TypeStruct}
		for _, f := range td.Fields {
			lf, err := l.lowerField(f, ctx, allowUnknown)
			if err != nil {
				return Type{}, err
			}
			t.Fields = append(t.Fields, lf)
		}
		return t, nil
	case verifyir.TypeInterface:
		t := Type{Kind: TypeInterface}
		for _, m := range td.Methods {
			lm, err := l.lowerMethodSig(m, ctx)
			if err != nil {
				return Type{}, err
			}
			t.Methods = append(t.Methods, lm)
		}
		return t, nil
	case verifyir.TypeFunc:
		t := Type{Kind: TypeFunc}
		if td.Recv != nil {
			r, err := l.lowerField(*td.Recv, ctx, allowUnknown)
			if err != nil {
				return Type{}, err
			}
			t.Recv = &r
		}
		for _, p := range td.Params {
			lp, err := l.lowerField(p, ctx, allowUnknown)
			if err != nil {
				return Type{}, err
			}
			t.Params = append(t.Params, lp)
		}
		for _, r := range td.Results {
			lr, err := l.lowerField(r, ctx, allowUnknown)
			if err != nil {
				return Type{}, err
			}
			t.Results = append(t.Results, lr)
		}
		return t, nil
	case verifyir.TypeNamed:
		if td.Sym == "sync.Mutex" {
			return Type{Kind: TypeMutex, Sym: td.Sym}, nil
		}
		if err := l.checkSym(td.Sym, ctx); err != nil {
			return Type{}, err
		}
		return Type{Kind: TypeNamed, Sym: td.Sym}, nil
	default:
		return Type{}, &UnsupportedError{Context: ctx, Construct: fmt.Sprintf("type kind %d", td.Kind), Detail: td.Sym}
	}
}

func (l *lowerer) lowerField(f verifyir.FieldDesc, ctx string, allowUnknown bool) (Field, error) {
	ft, err := l.lowerType(f.Type, ctx, allowUnknown)
	if err != nil {
		return Field{}, err
	}
	return Field{
		Name:     f.Name,
		Type:     ft,
		Tag:      f.Tag,
		Embedded: f.Embedded,
		Variadic: f.Variadic,
	}, nil
}

func (l *lowerer) lowerMethodSig(m verifyir.MethodSig, ctx string) (MethodSig, error) {
	sig := MethodSig{
		Name: m.Name,
		Sym:  m.Sym,
	}
	for _, p := range m.Params {
		lp, err := l.lowerField(p, ctx, true)
		if err != nil {
			return MethodSig{}, err
		}
		sig.Params = append(sig.Params, lp)
	}
	for _, r := range m.Results {
		lr, err := l.lowerField(r, ctx, true)
		if err != nil {
			return MethodSig{}, err
		}
		sig.Results = append(sig.Results, lr)
	}
	return sig, nil
}

func (l *lowerer) lowerVar(v verifyir.Var, ctx string, allowUnknown bool) (Var, error) {
	vt, err := l.lowerType(v.Type, ctx, allowUnknown)
	if err != nil {
		return Var{}, err
	}
	return Var{
		Name:     v.Name,
		Type:     vt,
		Variadic: v.Variadic,
		ByVal:    v.ByVal,
	}, nil
}

func (l *lowerer) lowerFunc(fd verifyir.FuncDecl) (*Func, error) {
	ctx := "func " + fd.Sym
	if err := l.checkSym(fd.Sym, ctx); err != nil {
		return nil, err
	}

	fn := &Func{
		Sym:       fd.Sym,
		Name:      fd.Name,
		Recv:      fd.Recv,
		RecvName:  fd.RecvName,
		IsMethod:  fd.IsMethod,
		IsClosure: fd.IsClosure,
		IsWrapper: fd.IsWrapper,
		Anchors:   make(map[string]AnchorTarget),
	}

	for _, p := range fd.Params {
		lp, err := l.lowerVar(p, ctx, false)
		if err != nil {
			return nil, err
		}
		fn.Params = append(fn.Params, lp)
	}
	for _, r := range fd.Results {
		lr, err := l.lowerVar(r, ctx, false)
		if err != nil {
			return nil, err
		}
		fn.Results = append(fn.Results, lr)
	}
	if strings.HasPrefix(fd.Sym, "github.com/mtaufen/go-verify.Declassify[") && len(fn.Params) > 0 {
		// Stenciled verify.Declassify[T](v T) T is a pure identity marker in
		// Core Go IR; strip Rung 1 CheckDriver harness plumbing so proof
		// propositions remain invariant across Rung 1 runtime hooks.
		vParam := fn.Params[len(fn.Params)-1]
		fn.Body = []Stmt{{
			Kind: StmtReturn,
			Results: []Expr{{
				Kind: ExprIdent,
				Name: vParam.Name,
				Type: vParam.Type,
			}},
		}}
		return fn, nil
	}
	for _, loc := range fd.Locals {
		ll, err := l.lowerVar(loc, ctx, false)
		if err != nil {
			return nil, err
		}
		fn.Locals = append(fn.Locals, ll)
	}
	for _, cv := range fd.ClosureVars {
		lc, err := l.lowerVar(cv, ctx, false)
		if err != nil {
			return nil, err
		}
		fn.ClosureVars = append(fn.ClosureVars, lc)
	}

	ab := newAnchorBuilder(fn)
	body, err := l.lowerStmts(fd.Body, ctx, ab)
	if err != nil {
		return nil, err
	}
	fn.Body = body
	return fn, nil
}

func (l *lowerer) lowerStmts(stmts []verifyir.Stmt, ctx string, ab *anchorBuilder) ([]Stmt, error) {
	if len(stmts) == 0 {
		return nil, nil
	}
	out := make([]Stmt, 0, len(stmts))
	for _, s := range stmts {
		ls, err := l.lowerStmt(s, ctx, ab)
		if err != nil {
			return nil, err
		}
		out = append(out, ls)
	}
	return out, nil
}

func (l *lowerer) lowerStmt(s verifyir.Stmt, ctx string, ab *anchorBuilder) (Stmt, error) {
	// Intentionally ignore s.Pos: structural lowering and anchors never read FilePos.
	out := Stmt{
		Op:            s.Op,
		Label:         s.Label,
		Def:           s.Def,
		IncDec:        s.IncDec,
		TypeSwitch:    s.TypeSwitch,
		TypeSwitchVar: s.TypeSwitchVar,
	}

	if len(s.Init) > 0 {
		initStmts, err := l.lowerStmts(s.Init, ctx, ab)
		if err != nil {
			return Stmt{}, err
		}
		out.Init = initStmts
	}

	switch s.Kind {
	case verifyir.StmtDecl:
		out.Kind = StmtDecl
		if s.Var != nil {
			v, err := l.lowerVar(*s.Var, ctx, false)
			if err != nil {
				return Stmt{}, err
			}
			out.Var = &v
		}
	case verifyir.StmtAssign:
		out.Kind = StmtAssign
		lhs, err := l.lowerExprs(s.Lhs, ctx, ab)
		if err != nil {
			return Stmt{}, err
		}
		rhs, err := l.lowerExprs(s.Rhs, ctx, ab)
		if err != nil {
			return Stmt{}, err
		}
		out.Lhs = lhs
		out.Rhs = rhs
	case verifyir.StmtAssignOp:
		out.Kind = StmtAssignOp
		if s.Target != nil {
			e, err := l.lowerExpr(*s.Target, ctx, ab)
			if err != nil {
				return Stmt{}, err
			}
			out.Target = &e
		}
		if s.Value != nil {
			e, err := l.lowerExpr(*s.Value, ctx, ab)
			if err != nil {
				return Stmt{}, err
			}
			out.Value = &e
		}
	case verifyir.StmtBlock:
		out.Kind = StmtBlock
		body, err := l.lowerStmts(s.Body, ctx, ab)
		if err != nil {
			return Stmt{}, err
		}
		out.Body = body
	case verifyir.StmtIf:
		out.Kind = StmtIf
		if s.Cond != nil {
			e, err := l.lowerExpr(*s.Cond, ctx, ab)
			if err != nil {
				return Stmt{}, err
			}
			out.Cond = &e
		}
		body, err := l.lowerStmts(s.Body, ctx, ab)
		if err != nil {
			return Stmt{}, err
		}
		out.Body = body
		els, err := l.lowerStmts(s.Else, ctx, ab)
		if err != nil {
			return Stmt{}, err
		}
		out.Else = els
	case verifyir.StmtFor, verifyir.StmtRange:
		if s.Kind == verifyir.StmtFor {
			out.Kind = StmtFor
		} else {
			out.Kind = StmtRange
		}
		idx, path := ab.enterLoop(out.Kind, s.Label)
		out.StructuralIndex = idx
		out.Path = path

		if s.Cond != nil {
			e, err := l.lowerExpr(*s.Cond, ctx, ab)
			if err != nil {
				return Stmt{}, err
			}
			out.Cond = &e
		}
		if s.Post != nil {
			p, err := l.lowerStmt(*s.Post, ctx, ab)
			if err != nil {
				return Stmt{}, err
			}
			out.Post = &p
		}
		if s.Key != nil {
			e, err := l.lowerExpr(*s.Key, ctx, ab)
			if err != nil {
				return Stmt{}, err
			}
			out.Key = &e
		}
		if s.Value != nil {
			e, err := l.lowerExpr(*s.Value, ctx, ab)
			if err != nil {
				return Stmt{}, err
			}
			out.Value = &e
		}
		if s.X != nil {
			e, err := l.lowerExpr(*s.X, ctx, ab)
			if err != nil {
				return Stmt{}, err
			}
			out.X = &e
		}
		body, err := l.lowerStmts(s.Body, ctx, ab)
		if err != nil {
			return Stmt{}, err
		}
		out.Body = body
		ab.exitLoop()
	case verifyir.StmtSwitch:
		out.Kind = StmtSwitch
		if s.X != nil {
			e, err := l.lowerExpr(*s.X, ctx, ab)
			if err != nil {
				return Stmt{}, err
			}
			out.X = &e
		}
		for _, c := range s.Cases {
			cc := CaseClause{}
			list, err := l.lowerExprs(c.List, ctx, ab)
			if err != nil {
				return Stmt{}, err
			}
			cc.List = list
			if c.Var != nil {
				v, err := l.lowerVar(*c.Var, ctx, false)
				if err != nil {
					return Stmt{}, err
				}
				cc.Var = &v
			}
			body, err := l.lowerStmts(c.Body, ctx, ab)
			if err != nil {
				return Stmt{}, err
			}
			cc.Body = body
			out.Cases = append(out.Cases, cc)
		}
	case verifyir.StmtSelect:
		out.Kind = StmtSelect
		out.Nondet = true
		for _, c := range s.CommCases {
			cc := CommClause{}
			if c.Comm != nil {
				cs, err := l.lowerStmt(*c.Comm, ctx, ab)
				if err != nil {
					return Stmt{}, err
				}
				cc.Comm = &cs
			}
			body, err := l.lowerStmts(c.Body, ctx, ab)
			if err != nil {
				return Stmt{}, err
			}
			cc.Body = body
			out.CommCases = append(out.CommCases, cc)
		}
	case verifyir.StmtReturn:
		out.Kind = StmtReturn
		res, err := l.lowerExprs(s.Results, ctx, ab)
		if err != nil {
			return Stmt{}, err
		}
		out.Results = res
	case verifyir.StmtTailCall:
		out.Kind = StmtReturn
		if s.Call != nil {
			call, err := l.lowerExpr(*s.Call, ctx, ab)
			if err != nil {
				return Stmt{}, err
			}
			out.Results = []Expr{call}
		}
	case verifyir.StmtSend:
		out.Kind = StmtSend
		if s.Chan != nil {
			e, err := l.lowerExpr(*s.Chan, ctx, ab)
			if err != nil {
				return Stmt{}, err
			}
			out.Chan = &e
		}
		if s.Value != nil {
			e, err := l.lowerExpr(*s.Value, ctx, ab)
			if err != nil {
				return Stmt{}, err
			}
			out.Value = &e
		}
	case verifyir.StmtGo:
		out.Kind = StmtGo
		if s.Call != nil {
			e, err := l.lowerExpr(*s.Call, ctx, ab)
			if err != nil {
				return Stmt{}, err
			}
			out.Call = &e
		}
	case verifyir.StmtDefer:
		out.Kind = StmtDefer
		out.DeferLIFO = true
		if ab != nil {
			ab.fn.HasDefer = true
		}
		if s.Call != nil {
			e, err := l.lowerExpr(*s.Call, ctx, ab)
			if err != nil {
				return Stmt{}, err
			}
			out.Call = &e
		}
	case verifyir.StmtBranch:
		out.Kind = StmtBranch
	case verifyir.StmtLabel:
		out.Kind = StmtLabel
		out.Path = ab.recordLabel(s.Label)
	case verifyir.StmtExpr:
		if s.Expr == nil {
			out.Kind = StmtExpr
			return out, nil
		}
		e, err := l.lowerExpr(*s.Expr, ctx, ab)
		if err != nil {
			return Stmt{}, err
		}
		switch e.Kind {
		case ExprPanic:
			out.Kind = StmtPanic
			out.Init = append(out.Init, e.Init...)
			out.Value = e.X
			return out, nil
		case ExprClose:
			out.Kind = StmtClose
			out.Init = append(out.Init, e.Init...)
			out.Chan = e.X
			return out, nil
		default:
			out.Kind = StmtExpr
			out.Expr = &e
			return out, nil
		}
	default:
		return Stmt{}, &UnsupportedError{
			Context:   ctx,
			Construct: fmt.Sprintf("stmt %s", s.Op),
			Detail:    fmt.Sprintf("kind %d", s.Kind),
		}
	}

	return out, nil
}

func (l *lowerer) lowerExprs(exprs []verifyir.Expr, ctx string, ab *anchorBuilder) ([]Expr, error) {
	if len(exprs) == 0 {
		return nil, nil
	}
	out := make([]Expr, 0, len(exprs))
	for _, e := range exprs {
		le, err := l.lowerExpr(e, ctx, ab)
		if err != nil {
			return nil, err
		}
		out = append(out, le)
	}
	return out, nil
}

func (l *lowerer) lowerExpr(e verifyir.Expr, ctx string, ab *anchorBuilder) (Expr, error) {
	// Intentionally ignore e.Pos: structural lowering and anchors never read FilePos.
	if err := l.checkExprOp(e.Op, ctx); err != nil {
		return Expr{}, err
	}
	if err := l.checkSym(e.Sym, ctx); err != nil {
		return Expr{}, err
	}

	t, err := l.lowerType(e.Type, ctx, true)
	if err != nil {
		return Expr{}, err
	}

	out := Expr{
		Op:      e.Op,
		Type:    t,
		Name:    e.Name,
		Sym:     e.Sym,
		Class:   e.Class,
		IsDDD:   e.IsDDD,
		Sel:     e.Sel,
		CommaOk: e.CommaOk,
		Field:   e.Field,
		FuncSym: e.FuncSym,
	}

	if len(e.Init) > 0 {
		initStmts, err := l.lowerStmts(e.Init, ctx, ab)
		if err != nil {
			return Expr{}, err
		}
		out.Init = initStmts
	}

	switch e.Kind {
	case verifyir.ExprParen:
		if e.X != nil {
			inner, err := l.lowerExpr(*e.X, ctx, ab)
			if err != nil {
				return Expr{}, err
			}
			if len(out.Init) > 0 {
				combined := make([]Stmt, 0, len(out.Init)+len(inner.Init))
				combined = append(combined, out.Init...)
				combined = append(combined, inner.Init...)
				inner.Init = combined
			}
			return inner, nil
		}
		return out, nil
	case verifyir.ExprIdent:
		out.Kind = ExprIdent
	case verifyir.ExprType:
		out.Kind = ExprType
	case verifyir.ExprNil:
		out.Kind = ExprNil
	case verifyir.ExprLit:
		out.Kind = ExprLit
		if e.Lit != nil {
			lv, err := lowerLitVal(e.Lit, ctx)
			if err != nil {
				return Expr{}, err
			}
			out.Lit = lv
		}
	case verifyir.ExprBinary:
		if e.Op == "COPY" {
			out.Kind = ExprCall
			out.CallKind = CallBuiltin
			out.CalleeSym = "copy"
			for _, child := range []*verifyir.Expr{e.X, e.Y} {
				if child != nil {
					lc, err := l.lowerExpr(*child, ctx, ab)
					if err != nil {
						return Expr{}, err
					}
					out.Args = append(out.Args, lc)
				}
			}
			return out, nil
		}
		out.Kind = ExprBinary
		if e.X != nil {
			x, err := l.lowerExpr(*e.X, ctx, ab)
			if err != nil {
				return Expr{}, err
			}
			out.X = &x
		}
		if e.Y != nil {
			y, err := l.lowerExpr(*e.Y, ctx, ab)
			if err != nil {
				return Expr{}, err
			}
			out.Y = &y
		}
	case verifyir.ExprUnary:
		var x *Expr
		if e.X != nil {
			lx, err := l.lowerExpr(*e.X, ctx, ab)
			if err != nil {
				return Expr{}, err
			}
			x = &lx
		}
		switch e.Op {
		case "PANIC":
			out.Kind = ExprPanic
			out.X = x
		case "RECOVER":
			out.Kind = ExprRecover
			out.X = x
		case "CLOSE":
			out.Kind = ExprClose
			out.X = x
		case "RECV", "SELRECV2":
			out.Kind = ExprRecv
			out.X = x
		case "LEN", "CAP", "NEW", "CLEAR":
			out.Kind = ExprCall
			out.CallKind = CallBuiltin
			out.CalleeSym = strings.ToLower(e.Op)
			if x != nil {
				out.Args = []Expr{*x}
			}
		default:
			out.Kind = ExprUnary
			out.X = x
		}
	case verifyir.ExprCall:
		args, err := l.lowerExprs(e.Args, ctx, ab)
		if err != nil {
			return Expr{}, err
		}
		switch e.Op {
		case "PANIC":
			out.Kind = ExprPanic
			if len(args) > 0 {
				v := args[0]
				out.X = &v
			}
			return out, nil
		case "RECOVER":
			out.Kind = ExprRecover
			return out, nil
		case "CLOSE":
			out.Kind = ExprClose
			if len(args) > 0 {
				ch := args[0]
				out.X = &ch
			}
			return out, nil
		}

		out.Kind = ExprCall
		out.Args = args
		if e.Fun != nil {
			fun, err := l.lowerExpr(*e.Fun, ctx, ab)
			if err != nil {
				return Expr{}, err
			}
			out.Fun = &fun
		}
		classifyCall(&out, e.Op)
		if out.CalleeSym != "" {
			if err := l.checkSym(out.CalleeSym, ctx); err != nil {
				return Expr{}, err
			}
		}
		if callName := callAnchorName(&out); callName != "" {
			out.Path = ab.recordCall(callName)
		}
	case verifyir.ExprSelector:
		out.Kind = ExprSelector
		if e.X != nil {
			x, err := l.lowerExpr(*e.X, ctx, ab)
			if err != nil {
				return Expr{}, err
			}
			out.X = &x
		}
		switch e.Op {
		case "DOTMETH", "METHVALUE", "METHEXPR":
			out.IsMethod = true
		case "DOTINTER":
			out.IsMethod = true
			out.IsInterface = true
		}
	case verifyir.ExprIndex:
		out.Kind = ExprIndex
		if e.X != nil {
			x, err := l.lowerExpr(*e.X, ctx, ab)
			if err != nil {
				return Expr{}, err
			}
			out.X = &x
		}
		if e.Index != nil {
			idx, err := l.lowerExpr(*e.Index, ctx, ab)
			if err != nil {
				return Expr{}, err
			}
			out.Index = &idx
		}
	case verifyir.ExprSlice:
		out.Kind = ExprSlice
		if e.X != nil {
			x, err := l.lowerExpr(*e.X, ctx, ab)
			if err != nil {
				return Expr{}, err
			}
			out.X = &x
		}
		if e.Low != nil {
			lo, err := l.lowerExpr(*e.Low, ctx, ab)
			if err != nil {
				return Expr{}, err
			}
			out.Low = &lo
		}
		if e.High != nil {
			hi, err := l.lowerExpr(*e.High, ctx, ab)
			if err != nil {
				return Expr{}, err
			}
			out.High = &hi
		}
		if e.Max != nil {
			mx, err := l.lowerExpr(*e.Max, ctx, ab)
			if err != nil {
				return Expr{}, err
			}
			out.Max = &mx
		}
	case verifyir.ExprConv:
		out.Kind = ExprConv
		if e.X != nil {
			x, err := l.lowerExpr(*e.X, ctx, ab)
			if err != nil {
				return Expr{}, err
			}
			out.X = &x
		}
	case verifyir.ExprTypeAssert:
		out.Kind = ExprTypeAssert
		if e.X != nil {
			x, err := l.lowerExpr(*e.X, ctx, ab)
			if err != nil {
				return Expr{}, err
			}
			out.X = &x
		}
	case verifyir.ExprCompLit:
		out.Kind = ExprCompLit
		args, err := l.lowerExprs(e.Args, ctx, ab)
		if err != nil {
			return Expr{}, err
		}
		out.Args = args
	case verifyir.ExprKeyVal:
		out.Kind = ExprKeyVal
		if e.Key != nil {
			k, err := l.lowerExpr(*e.Key, ctx, ab)
			if err != nil {
				return Expr{}, err
			}
			out.Key = &k
		}
		if e.Value != nil {
			v, err := l.lowerExpr(*e.Value, ctx, ab)
			if err != nil {
				return Expr{}, err
			}
			out.Value = &v
		}
	case verifyir.ExprMake:
		out.Kind = ExprMake
		if e.Len != nil {
			ln, err := l.lowerExpr(*e.Len, ctx, ab)
			if err != nil {
				return Expr{}, err
			}
			// Unified IR emits a literal 0 buffer length for unbuffered make(chan T).
			if out.Type.Kind == TypeChan && ln.Kind == ExprLit && ln.Lit != nil && ln.Lit.Kind == LitInt && ln.Lit.Exact == "0" {
				out.Len = nil
			} else {
				out.Len = &ln
			}
		}
		if e.Cap != nil {
			cp, err := l.lowerExpr(*e.Cap, ctx, ab)
			if err != nil {
				return Expr{}, err
			}
			out.Cap = &cp
		}
	case verifyir.ExprClosure:
		out.Kind = ExprClosure
	case verifyir.ExprAddStr:
		out.Kind = ExprAddStr
		args, err := l.lowerExprs(e.Args, ctx, ab)
		if err != nil {
			return Expr{}, err
		}
		out.Args = args
	default:
		return Expr{}, &UnsupportedError{
			Context:   ctx,
			Construct: fmt.Sprintf("expr %s", e.Op),
			Detail:    fmt.Sprintf("kind %d", e.Kind),
		}
	}

	return out, nil
}

func (l *lowerer) checkExprOp(op, ctx string) error {
	switch op {
	case "UNSAFEADD", "UNSAFESLICE", "UNSAFESLICEDATA", "UNSAFESTRING", "UNSAFESTRINGDATA":
		return &UnsupportedError{Context: ctx, Construct: "unsafe", Detail: op}
	case "MAKEMAP", "MAPLIT", "INDEXMAP", "DELETE", "AS2MAPR":
		return &UnsupportedError{Context: ctx, Construct: "map", Detail: op}
	case "COMPLEX", "REAL", "IMAG":
		return &UnsupportedError{Context: ctx, Construct: "complex", Detail: op}
	case "GETG", "GETCALLERSP":
		return &UnsupportedError{Context: ctx, Construct: "runtime intrinsic", Detail: op}
	}
	return nil
}

func lowerLitVal(lv *verifyir.LitVal, ctx string) (*LitVal, error) {
	switch lv.Kind {
	case verifyir.LitBool:
		return &LitVal{Kind: LitBool, Bool: lv.Bool, Exact: lv.Exact, Text: lv.Text}, nil
	case verifyir.LitInt:
		return &LitVal{Kind: LitInt, Exact: lv.Exact, Text: lv.Text}, nil
	case verifyir.LitString:
		return &LitVal{Kind: LitString, Exact: lv.Exact, Text: lv.Text}, nil
	case verifyir.LitFloat:
		return nil, &UnsupportedError{Context: ctx, Construct: "float literal", Detail: lv.Text}
	case verifyir.LitComplex:
		return nil, &UnsupportedError{Context: ctx, Construct: "complex literal", Detail: lv.Text}
	default:
		return &LitVal{Kind: LitUnknown, Exact: lv.Exact, Text: lv.Text}, nil
	}
}

func classifyCall(call *Expr, op string) {
	switch op {
	case "APPEND", "COPY", "LEN", "CAP", "NEW", "MIN", "MAX", "CLEAR", "PRINT", "PRINTLN":
		call.CallKind = CallBuiltin
		call.CalleeSym = strings.ToLower(op)
		return
	}

	if call.Fun == nil {
		return
	}

	sym := call.Fun.Sym
	call.CalleeSym = sym

	if sym == "sync.(*Mutex).Lock" || sym == "sync.Mutex.Lock" {
		call.CallKind = CallMutexLock
		return
	}
	if sym == "sync.(*Mutex).Unlock" || sym == "sync.Mutex.Unlock" {
		call.CallKind = CallMutexUnlock
		return
	}
	if strings.HasPrefix(sym, "sync/atomic.") {
		call.CallKind = CallAtomic
		call.AtomicOp = atomicOpName(sym)
		return
	}
	if call.Fun.IsInterface || op == "CALLINTER" {
		call.CallKind = CallInterface
		return
	}
	if call.Fun.Kind == ExprClosure || (call.Fun.Kind == ExprIdent && call.Fun.Class == "PAUTO") {
		call.CallKind = CallClosure
		return
	}
	call.CallKind = CallDirect
}

func atomicOpName(sym string) string {
	rest := strings.TrimPrefix(sym, "sync/atomic.")
	if dot := strings.LastIndexByte(rest, '.'); dot >= 0 {
		return rest[dot+1:]
	}
	return rest
}

func callAnchorName(call *Expr) string {
	if call.Fun != nil {
		// Unified IR lowers method calls like mu.Lock() to METHEXPR calls
		// with the receiver passed as Args[0].
		if call.Fun.Kind == ExprSelector && call.Fun.Op == "METHEXPR" && call.Fun.Sel != "" {
			if len(call.Args) > 0 {
				if recv := selectorChain(&call.Args[0]); recv != "" && !strings.HasPrefix(recv, ".autotmp_") {
					return recv + "." + call.Fun.Sel
				}
			}
			if call.Fun.Sym != "" {
				return call.Fun.Sym
			}
			return call.Fun.Sel
		}
		if name := selectorChain(call.Fun); name != "" {
			return name
		}
	}
	if call.CalleeSym != "" {
		return call.CalleeSym
	}
	return ""
}

func selectorChain(e *Expr) string {
	if e == nil {
		return ""
	}
	switch e.Kind {
	case ExprIdent:
		return e.Name
	case ExprUnary:
		if e.Op == "ADDR" || e.Op == "DEREF" {
			return selectorChain(e.X)
		}
		return ""
	case ExprSelector:
		base := selectorChain(e.X)
		if base != "" && e.Sel != "" {
			return base + "." + e.Sel
		}
		if e.Sel != "" {
			return e.Sel
		}
		return e.Sym
	case ExprClosure:
		return e.FuncSym
	default:
		return ""
	}
}
