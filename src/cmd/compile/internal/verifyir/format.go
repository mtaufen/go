// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package verifyir extracts the versioned Unified IR snapshot format (.vir)
// emitted by cmd/compile -verifyir for formal verification tools.
//
// The shared wire schema lives in cmd/internal/verifyir so both cmd/compile
// and cmd/verify share a single definition without violating Go's internal
// package visibility rules.
package verifyir

import shared "cmd/internal/verifyir"

// FormatVersion is the version number of the .vir wire format.
const FormatVersion = shared.FormatVersion

type (
	FilePos    = shared.FilePos
	Package    = shared.Package
	TypeKind   = shared.TypeKind
	ChanDir    = shared.ChanDir
	TypeDesc   = shared.TypeDesc
	FieldDesc  = shared.FieldDesc
	MethodSig  = shared.MethodSig
	TypeDecl   = shared.TypeDecl
	GlobalDecl = shared.GlobalDecl
	Var        = shared.Var
	FuncDecl   = shared.FuncDecl
	StmtKind   = shared.StmtKind
	Stmt       = shared.Stmt
	CaseClause = shared.CaseClause
	CommClause = shared.CommClause
	ExprKind   = shared.ExprKind
	LitKind    = shared.LitKind
	LitVal     = shared.LitVal
	Expr       = shared.Expr
)

const (
	TypeUnknown    = shared.TypeUnknown
	TypeBool       = shared.TypeBool
	TypeInt        = shared.TypeInt
	TypeInt8       = shared.TypeInt8
	TypeInt16      = shared.TypeInt16
	TypeInt32      = shared.TypeInt32
	TypeInt64      = shared.TypeInt64
	TypeUint       = shared.TypeUint
	TypeUint8      = shared.TypeUint8
	TypeUint16     = shared.TypeUint16
	TypeUint32     = shared.TypeUint32
	TypeUint64     = shared.TypeUint64
	TypeUintptr    = shared.TypeUintptr
	TypeFloat32    = shared.TypeFloat32
	TypeFloat64    = shared.TypeFloat64
	TypeComplex64  = shared.TypeComplex64
	TypeComplex128 = shared.TypeComplex128
	TypeString     = shared.TypeString
	TypeUnsafePtr  = shared.TypeUnsafePtr
	TypePtr        = shared.TypePtr
	TypeArray      = shared.TypeArray
	TypeSlice      = shared.TypeSlice
	TypeMap        = shared.TypeMap
	TypeChan       = shared.TypeChan
	TypeStruct     = shared.TypeStruct
	TypeInterface  = shared.TypeInterface
	TypeFunc       = shared.TypeFunc
	TypeNamed      = shared.TypeNamed
)

const (
	ChanNone = shared.ChanNone
	ChanRecv = shared.ChanRecv
	ChanSend = shared.ChanSend
	ChanBoth = shared.ChanBoth
)

const (
	StmtUnknown  = shared.StmtUnknown
	StmtDecl     = shared.StmtDecl
	StmtAssign   = shared.StmtAssign
	StmtAssignOp = shared.StmtAssignOp
	StmtExpr     = shared.StmtExpr
	StmtBlock    = shared.StmtBlock
	StmtIf       = shared.StmtIf
	StmtFor      = shared.StmtFor
	StmtRange    = shared.StmtRange
	StmtSwitch   = shared.StmtSwitch
	StmtSelect   = shared.StmtSelect
	StmtReturn   = shared.StmtReturn
	StmtSend     = shared.StmtSend
	StmtGo       = shared.StmtGo
	StmtDefer    = shared.StmtDefer
	StmtBranch   = shared.StmtBranch
	StmtLabel    = shared.StmtLabel
	StmtTailCall = shared.StmtTailCall
)

const (
	ExprUnknown    = shared.ExprUnknown
	ExprIdent      = shared.ExprIdent
	ExprLit        = shared.ExprLit
	ExprNil        = shared.ExprNil
	ExprBinary     = shared.ExprBinary
	ExprUnary      = shared.ExprUnary
	ExprCall       = shared.ExprCall
	ExprSelector   = shared.ExprSelector
	ExprIndex      = shared.ExprIndex
	ExprSlice      = shared.ExprSlice
	ExprConv       = shared.ExprConv
	ExprTypeAssert = shared.ExprTypeAssert
	ExprCompLit    = shared.ExprCompLit
	ExprKeyVal     = shared.ExprKeyVal
	ExprMake       = shared.ExprMake
	ExprClosure    = shared.ExprClosure
	ExprAddStr     = shared.ExprAddStr
	ExprParen      = shared.ExprParen
	ExprType       = shared.ExprType
)

const (
	LitUnknown = shared.LitUnknown
	LitBool    = shared.LitBool
	LitInt     = shared.LitInt
	LitFloat   = shared.LitFloat
	LitComplex = shared.LitComplex
	LitString  = shared.LitString
)

// Write serializes pkg to path using encoding/gob.
func Write(pkg *Package, path string) error {
	return shared.Write(pkg, path)
}

// Read deserializes a .vir file written by Dump or Write.
func Read(path string) (*Package, error) {
	return shared.Read(path)
}
