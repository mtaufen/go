// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package coreir defines the Phase 1 Core Go IR, lowers cmd/internal/verifyir
// (.vir) packages into it, and resolves line-number-independent structural
// proof anchors.
//
// Phase 1 Core Go IR covers fixed-width signed and unsigned integers (with int,
// uint, and uintptr parameterized by PtrSize), bool, string, structs, pointers,
// arrays, slices, functions, closures, interfaces, channels, select
// (nondeterministic), sync.Mutex.Lock/Unlock, sync/atomic sequentially
// consistent operations, and explicit LIFO defer/panic/recover markers.
// Source positions (FilePos) are intentionally excluded so proof anchors and
// lowering semantics never depend on line numbers.
package coreir

import "fmt"

// Program is the lowered Phase 1 Core Go IR for a single package.
type Program struct {
	PkgPath string
	PtrSize int
	Types   map[string]Type
	Funcs   map[string]*Func
	Globals map[string]Global
}

// Func is a lowered function, method, generic instantiation, wrapper, or closure.
type Func struct {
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
	// HasDefer reports whether this function contains any defer statements and
	// therefore requires a LIFO defer frame executed on return or panic.
	HasDefer bool
	// Anchors maps canonical structural paths (e.g. "loop[0]", "loop[0]/loop[0]",
	// "call[mu.Lock][0]", "label[retry]") to their resolved targets.
	Anchors map[string]AnchorTarget
	// anchorOrder preserves deterministic DFS insertion order for diagnostics.
	anchorOrder []anchorEntry
}

// Global is a lowered package-level variable or constant declaration.
type Global struct {
	Sym      string
	Name     string
	Type     Type
	IsConst  bool
	ConstVal *LitVal
	Init     *Expr
}

// Var describes a parameter, result, local variable, or closure capture.
type Var struct {
	Name     string
	Type     Type
	Variadic bool
	ByVal    bool
}

// TypeKind classifies a Phase 1 Core Go IR type.
type TypeKind uint8

const (
	TypeInvalid TypeKind = iota
	TypeBool
	TypeInt8
	TypeInt16
	TypeInt32
	TypeInt64
	TypeUint8
	TypeUint16
	TypeUint32
	TypeUint64
	TypeUintptr
	TypeString
	TypeStruct
	TypePtr
	TypeArray
	TypeSlice
	TypeFunc
	TypeInterface
	TypeChan
	TypeMutex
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

// Type is a Phase 1 Core Go IR type.
// Integer types are always fixed-width bitvectors (Bits is 8, 16, 32, or 64)
// and Signed distinguishes two's-complement signed from unsigned integers.
type Type struct {
	Kind    TypeKind
	Sym     string
	Bits    int
	Signed  bool
	Elem    *Type
	Len     int64
	ChanDir ChanDir
	Fields  []Field
	Methods []MethodSig
	Recv    *Field
	Params  []Field
	Results []Field
}

// IsInt reports whether t is a fixed-width integer bitvector type.
func (t Type) IsInt() bool {
	switch t.Kind {
	case TypeInt8, TypeInt16, TypeInt32, TypeInt64,
		TypeUint8, TypeUint16, TypeUint32, TypeUint64, TypeUintptr:
		return true
	default:
		return false
	}
}

// String returns a concise human-readable representation of t.
func (t Type) String() string {
	switch t.Kind {
	case TypeBool:
		return "bool"
	case TypeInt8:
		return "int8"
	case TypeInt16:
		return "int16"
	case TypeInt32:
		return "int32"
	case TypeInt64:
		return "int64"
	case TypeUint8:
		return "uint8"
	case TypeUint16:
		return "uint16"
	case TypeUint32:
		return "uint32"
	case TypeUint64:
		return "uint64"
	case TypeUintptr:
		return fmt.Sprintf("uintptr(%d)", t.Bits)
	case TypeString:
		return "string"
	case TypeMutex:
		return "sync.Mutex"
	case TypeNamed:
		return t.Sym
	case TypePtr:
		if t.Elem != nil {
			return "*" + t.Elem.String()
		}
		return "*<invalid>"
	case TypeArray:
		if t.Elem != nil {
			return fmt.Sprintf("[%d]%s", t.Len, t.Elem.String())
		}
		return fmt.Sprintf("[%d]<invalid>", t.Len)
	case TypeSlice:
		if t.Elem != nil {
			return "[]" + t.Elem.String()
		}
		return "[]<invalid>"
	case TypeChan:
		prefix := "chan "
		switch t.ChanDir {
		case ChanRecv:
			prefix = "<-chan "
		case ChanSend:
			prefix = "chan<- "
		}
		if t.Elem != nil {
			return prefix + t.Elem.String()
		}
		return prefix + "<invalid>"
	case TypeStruct:
		return "struct"
	case TypeInterface:
		return "interface"
	case TypeFunc:
		return "func"
	default:
		return "<invalid>"
	}
}

// Field describes a struct field or function parameter/result.
type Field struct {
	Name     string
	Type     Type
	Tag      string
	Embedded bool
	Variadic bool
}

// MethodSig describes a method signature on a named or interface type.
type MethodSig struct {
	Name    string
	Sym     string
	Params  []Field
	Results []Field
}

// StmtKind classifies a Core Go IR statement node.
type StmtKind uint8

const (
	StmtInvalid StmtKind = iota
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
	StmtClose
	StmtGo
	StmtDefer
	StmtPanic
	StmtBranch
	StmtLabel
)

// Stmt represents a lowered Phase 1 Core Go IR statement.
type Stmt struct {
	Kind StmtKind
	Op   string
	// StructuralIndex is the 0-based index of a loop within its enclosing scope.
	StructuralIndex int
	// Path is the deterministic structural anchor path when applicable (e.g. "loop[0]").
	Path string

	Label         string
	Def           bool
	IncDec        bool
	DeferLIFO     bool // true on StmtDefer: marks explicit LIFO defer stack push
	Nondet        bool // true on StmtSelect: marks nondeterministic ready-case choice
	TypeSwitch    bool
	TypeSwitchVar string

	Var       *Var
	Lhs       []Expr
	Rhs       []Expr
	Target    *Expr
	Value     *Expr
	Expr      *Expr
	Init      []Stmt
	Cond      *Expr
	Post      *Stmt
	Key       *Expr
	X         *Expr
	Body      []Stmt
	Else      []Stmt
	Cases     []CaseClause
	CommCases []CommClause
	Results   []Expr
	Chan      *Expr
	Call      *Expr
}

// CaseClause represents a case or default clause in a switch statement.
type CaseClause struct {
	List []Expr
	Var  *Var
	Body []Stmt
}

// CommClause represents a communication or default clause in a select statement.
type CommClause struct {
	Comm *Stmt
	Body []Stmt
}

// ExprKind classifies a Core Go IR expression node.
type ExprKind uint8

const (
	ExprInvalid ExprKind = iota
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
	ExprType
	ExprRecv
	ExprRecover
	ExprPanic
	ExprClose
)

// CallKind classifies the semantics of an ExprCall node.
type CallKind uint8

const (
	CallDirect CallKind = iota
	CallClosure
	CallInterface
	CallMutexLock
	CallMutexUnlock
	CallAtomic
	CallBuiltin
)

// LitKind classifies a literal constant value.
type LitKind uint8

const (
	LitUnknown LitKind = iota
	LitBool
	LitInt
	LitString
)

// LitVal stores a Phase 1 Go constant literal.
type LitVal struct {
	Kind  LitKind
	Bool  bool
	Exact string
	Text  string
}

// Expr represents a lowered Phase 1 Core Go IR expression.
type Expr struct {
	Kind ExprKind
	Op   string
	Type Type
	Path string // structural anchor path when applicable (e.g. "call[mu.Lock][0]")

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

	// Call metadata populated for ExprCall.
	CallKind  CallKind
	CalleeSym string
	AtomicOp  string // normalized SC atomic op name (e.g. "Load", "Store", "AddInt64")

	// Selector metadata populated for ExprSelector.
	IsMethod    bool
	IsInterface bool
}

// UnsupportedError reports a Go construct outside the Phase 1 Core Go IR subset.
type UnsupportedError struct {
	Context   string
	Construct string
	Detail    string
}

func (e *UnsupportedError) Error() string {
	if e.Detail != "" {
		return fmt.Sprintf("coreir: unsupported Phase 1 construct %s in %s: %s", e.Construct, e.Context, e.Detail)
	}
	return fmt.Sprintf("coreir: unsupported Phase 1 construct %s in %s", e.Construct, e.Context)
}
