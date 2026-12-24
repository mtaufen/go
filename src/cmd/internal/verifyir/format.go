// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package verifyir defines the versioned Unified IR snapshot format (.vir)
// emitted by cmd/compile -verifyir for formal verification tools.
//
// The schema captures the full typed ir.Node statements, expressions, types,
// globals, and closures required by Phase 1 Core Go IR (fixed-width integers,
// bool, string, structs, pointers, arrays/slices, calls, closures, interfaces,
// for/range, switch, if, defer, panic/recover, go, channels, select,
// sync.Mutex, and sync/atomic), including non-inlineable functions and
// generic/interface methods before inlining, devirtualization, escape analysis,
// or SSA code generation.
package verifyir

import (
	"encoding/gob"
	"fmt"
	"os"
)

// FormatVersion is the version number of the .vir wire format.
const FormatVersion = 1

// FilePos records an informational source position for diagnostics only.
// Positions are never used for proof anchoring.
type FilePos struct {
	File string
	Line int
	Col  int
}

// Package is the top-level serialized verification IR for a single package.
type Package struct {
	Version int
	PkgPath string
	PtrSize int
	Imports []string
	Types   []TypeDecl
	Funcs   []FuncDecl
	Globals []GlobalDecl
}

// TypeKind classifies a Go type in TypeDesc.
type TypeKind uint8

const (
	TypeUnknown TypeKind = iota
	TypeBool
	TypeInt
	TypeInt8
	TypeInt16
	TypeInt32
	TypeInt64
	TypeUint
	TypeUint8
	TypeUint16
	TypeUint32
	TypeUint64
	TypeUintptr
	TypeFloat32
	TypeFloat64
	TypeComplex64
	TypeComplex128
	TypeString
	TypeUnsafePtr
	TypePtr
	TypeArray
	TypeSlice
	TypeMap
	TypeChan
	TypeStruct
	TypeInterface
	TypeFunc
	TypeNamed
)

// ChanDir specifies the direction of a channel type.
type ChanDir uint8

const (
	ChanNone ChanDir = iota
	ChanRecv
	ChanSend
	ChanBoth
)

// TypeDesc is an acyclic structural description of a Go type.
// Named types are referenced by Sym to prevent cycles in recursive structs
// and interfaces; their definitions are recorded in Package.Types.
type TypeDesc struct {
	Kind    TypeKind
	Sym     string
	Elem    *TypeDesc
	Key     *TypeDesc
	Len     int64
	ChanDir ChanDir
	Fields  []FieldDesc
	Methods []MethodSig
	Recv    *FieldDesc
	Params  []FieldDesc
	Results []FieldDesc
}

// FieldDesc describes a struct field or function parameter/result.
type FieldDesc struct {
	Name     string
	Type     TypeDesc
	Tag      string
	Embedded bool
	Variadic bool
}

// MethodSig describes a method signature on a named or interface type.
type MethodSig struct {
	Name    string
	Sym     string
	Params  []FieldDesc
	Results []FieldDesc
}

// TypeDecl records a declared or referenced named type.
type TypeDecl struct {
	Sym        string
	Name       string
	Underlying TypeDesc
	Methods    []MethodSig
	Pos        FilePos
}

// GlobalDecl records a package-level variable or constant declaration.
type GlobalDecl struct {
	Sym      string
	Name     string
	Type     TypeDesc
	IsConst  bool
	ConstVal *LitVal
	Init     *Expr
	Pos      FilePos
}

// Var describes a function parameter, result, local variable, or closure capture.
type Var struct {
	Name     string
	Type     TypeDesc
	Variadic bool
	ByVal    bool
}

// FuncDecl records a function, method, generic instantiation, wrapper, or closure.
type FuncDecl struct {
	Sym         string
	Name        string
	Recv        string
	RecvName    string
	IsMethod    bool
	IsClosure   bool
	IsWrapper   bool
	Params      []Var
	Results     []Var
	Locals      []Var
	ClosureVars []Var
	Body        []Stmt
	Pos         FilePos
}

// StmtKind classifies a statement node.
type StmtKind uint8

const (
	StmtUnknown StmtKind = iota
	StmtDecl
	StmtAssign
	StmtAssignOp
	StmtExpr
	StmtBlock
	StmtIf
	StmtFor
	StmtRange
	StmtSwitch
	StmtSelect
	StmtReturn
	StmtSend
	StmtGo
	StmtDefer
	StmtBranch
	StmtLabel
	StmtTailCall
)

// Stmt represents a typed Go statement from cmd/compile/internal/ir.
type Stmt struct {
	Kind          StmtKind
	Op            string
	Pos           FilePos
	Label         string
	Def           bool
	IncDec        bool
	TypeSwitch    bool
	TypeSwitchVar string
	Var           *Var
	Lhs           []Expr
	Rhs           []Expr
	Target        *Expr
	Value         *Expr
	Expr          *Expr
	Init          []Stmt
	Cond          *Expr
	Post          *Stmt
	Key           *Expr
	X             *Expr
	Body          []Stmt
	Else          []Stmt
	Cases         []CaseClause
	CommCases     []CommClause
	Results       []Expr
	Chan          *Expr
	Call          *Expr
}

// CaseClause represents a case or default clause in a switch statement.
type CaseClause struct {
	Pos  FilePos
	List []Expr
	Var  *Var
	Body []Stmt
}

// CommClause represents a comm or default clause in a select statement.
type CommClause struct {
	Pos  FilePos
	Comm *Stmt
	Body []Stmt
}

// ExprKind classifies an expression node.
type ExprKind uint8

const (
	ExprUnknown ExprKind = iota
	ExprIdent
	ExprLit
	ExprNil
	ExprBinary
	ExprUnary
	ExprCall
	ExprSelector
	ExprIndex
	ExprSlice
	ExprConv
	ExprTypeAssert
	ExprCompLit
	ExprKeyVal
	ExprMake
	ExprClosure
	ExprAddStr
	ExprParen
	ExprType
)

// LitKind classifies a literal constant value.
type LitKind uint8

const (
	LitUnknown LitKind = iota
	LitBool
	LitInt
	LitFloat
	LitComplex
	LitString
)

// LitVal stores a Go constant literal faithfully without loss of precision.
type LitVal struct {
	Kind  LitKind
	Bool  bool
	Exact string // exact representation from go/constant.Value.ExactString()
	Text  string // human-readable value (unescaped string for LitString)
}

// Expr represents a typed Go expression from cmd/compile/internal/ir.
type Expr struct {
	Kind    ExprKind
	Op      string
	Type    TypeDesc
	Pos     FilePos
	Init    []Stmt
	Name    string
	Sym     string
	Class   string
	Lit     *LitVal
	X       *Expr
	Y       *Expr
	Fun     *Expr
	Args    []Expr
	IsDDD   bool
	Sel     string
	Index   *Expr
	Low     *Expr
	High    *Expr
	Max     *Expr
	CommaOk bool
	Key     *Expr
	Field   string
	Value   *Expr
	Len     *Expr
	Cap     *Expr
	FuncSym string
}

// Write serializes pkg to path using encoding/gob.
func Write(pkg *Package, path string) error {
	f, err := os.Create(path)
	if err != nil {
		return err
	}
	encErr := gob.NewEncoder(f).Encode(pkg)
	closeErr := f.Close()
	if encErr != nil {
		return fmt.Errorf("encode verifyir: %w", encErr)
	}
	if closeErr != nil {
		return fmt.Errorf("close %s: %w", path, closeErr)
	}
	return nil
}

// Read deserializes a .vir file written by Dump or Write.
func Read(path string) (*Package, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer f.Close()

	var pkg Package
	if err := gob.NewDecoder(f).Decode(&pkg); err != nil {
		return nil, fmt.Errorf("decode verifyir %s: %w", path, err)
	}
	if pkg.Version != FormatVersion {
		return nil, fmt.Errorf("unsupported verifyir version %d (want %d)", pkg.Version, FormatVersion)
	}
	return &pkg, nil
}
