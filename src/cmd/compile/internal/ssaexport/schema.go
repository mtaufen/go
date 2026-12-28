// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ssaexport

import (
	"os"
	"path/filepath"
	"strings"
)

const (
	SchemaVersion = 1
	DefaultPhase  = "pre-writebarrier"
)

// PackageExport is the top-level canonical Generic SSA export for a single Go package.
type PackageExport struct {
	SchemaVersion int          `json:"schema_version"`
	PkgPath       string       `json:"pkg_path"`
	Phase         string       `json:"phase"`
	Target        TargetInfo   `json:"target"`
	Types         []TypeDesc   `json:"types"`
	Globals       []GlobalDesc `json:"globals,omitempty"`
	Funcs         []FuncExport `json:"funcs"`
}

// TargetInfo captures target architecture and ABI sizing parameters.
type TargetInfo struct {
	GOOS      string `json:"goos"`
	GOARCH    string `json:"goarch"`
	PtrSize   int64  `json:"ptr_size"`
	RegSize   int64  `json:"reg_size"`
	BigEndian bool   `json:"big_endian"`
}

// TypeDesc describes an interned Go or SSA pseudo-type.
type TypeDesc struct {
	ID         int               `json:"id"`
	Kind       string            `json:"kind"`
	Name       string            `json:"name"`
	SymPkg     string            `json:"sym_pkg,omitempty"`
	SymName    string            `json:"sym_name,omitempty"`
	Size       int64             `json:"size"`
	Align      int64             `json:"align"`
	Elem       int               `json:"elem,omitempty"`
	Key        int               `json:"key,omitempty"`
	Len        int64             `json:"len,omitempty"`
	ChanDir    string            `json:"chan_dir,omitempty"`
	Fields     []StructFieldDesc `json:"fields,omitempty"`
	TupleElems []int             `json:"tuple_elems,omitempty"`
	Recv       *ParamDesc        `json:"recv,omitempty"`
	Params     []ParamDesc       `json:"params,omitempty"`
	Results    []ParamDesc       `json:"results,omitempty"`
	Variadic   bool              `json:"variadic,omitempty"`
	Methods    []MethodDesc      `json:"methods,omitempty"`
}

// StructFieldDesc describes a single field of a struct type.
type StructFieldDesc struct {
	Name     string `json:"name"`
	Pkg      string `json:"pkg,omitempty"`
	TypeID   int    `json:"type_id"`
	Offset   int64  `json:"offset"`
	Embedded bool   `json:"embedded,omitempty"`
}

// ParamDesc describes a function parameter, receiver, or result in a function type.
type ParamDesc struct {
	Name   string `json:"name,omitempty"`
	TypeID int    `json:"type_id"`
}

// MethodDesc describes a method of an interface type.
type MethodDesc struct {
	Name   string `json:"name"`
	Pkg    string `json:"pkg,omitempty"`
	TypeID int    `json:"type_id"`
}

// GlobalDesc describes a referenced static symbol (global, rodata, text, etc.).
type GlobalDesc struct {
	Name       string      `json:"name"`
	ABI        string      `json:"abi,omitempty"`
	Kind       string      `json:"kind"`
	Size       int64       `json:"size"`
	DataBase64 string      `json:"data_base64,omitempty"`
	Relocs     []RelocDesc `json:"relocs,omitempty"`
}

// RelocDesc describes a relocation within a static symbol's data.
type RelocDesc struct {
	Offset int32  `json:"offset"`
	Size   uint8  `json:"size"`
	Type   string `json:"type"`
	Add    int64  `json:"add,omitempty"`
	Sym    string `json:"sym,omitempty"`
}

// FuncExport describes a single compiled function's Generic SSA at the exported phase.
type FuncExport struct {
	Name       string         `json:"name"`
	GoName     string         `json:"go_name"`
	TypeID     int            `json:"type_id"`
	Pos        PosDesc        `json:"pos,omitempty"`
	Params     []ABIParamDesc `json:"params,omitempty"`
	Results    []ABIParamDesc `json:"results,omitempty"`
	Locals     []LocalDesc    `json:"locals,omitempty"`
	EntryBlock int            `json:"entry_block"`
	Blocks     []BlockDesc    `json:"blocks"`
}

// ABIParamDesc describes an ABI-assigned parameter or result (registers and/or stack offset).
type ABIParamDesc struct {
	Name   string `json:"name,omitempty"`
	TypeID int    `json:"type_id"`
	Offset int64  `json:"offset"`
	Regs   []int  `json:"regs,omitempty"`
}

// LocalDesc describes a function local/parameter/result slot with escape metadata.
type LocalDesc struct {
	Name    string `json:"name"`
	TypeID  int    `json:"type_id"`
	Offset  int64  `json:"offset"`
	OnStack bool   `json:"on_stack"`
	Escapes bool   `json:"escapes"`
	Param   bool   `json:"param,omitempty"`
	Result  bool   `json:"result,omitempty"`
}

// BlockDesc describes a single SSA basic block.
type BlockDesc struct {
	ID       int         `json:"id"`
	Kind     string      `json:"kind"`
	Likely   int8        `json:"likely,omitempty"`
	Preds    []EdgeDesc  `json:"preds,omitempty"`
	Succs    []EdgeDesc  `json:"succs,omitempty"`
	Controls []int       `json:"controls,omitempty"`
	AuxInt   int64       `json:"aux_int,omitempty"`
	Aux      *AuxDesc    `json:"aux,omitempty"`
	Pos      PosDesc     `json:"pos,omitempty"`
	Values   []ValueDesc `json:"values,omitempty"`
}

// EdgeDesc describes a directed CFG edge and its index in the reverse edge list.
type EdgeDesc struct {
	BlockID int `json:"block_id"`
	Index   int `json:"index"`
}

// ValueDesc describes a single SSA value.
type ValueDesc struct {
	ID     int    `json:"id"`
	Op     string `json:"op"`
	TypeID int    `json:"type_id"`
	AuxInt int64  `json:"aux_int,omitempty"`
	// AuxFloatBits holds exact IEEE-754 binary64 bits for Const32F and Const64F
	// (for Const32F, math.Float64bits(float64(float32(c))), matching ssa.Value.AuxInt).
	AuxFloatBits uint64   `json:"aux_float_bits,omitempty"`
	Aux          *AuxDesc `json:"aux,omitempty"`
	Args         []int    `json:"args,omitempty"`
	Pos          PosDesc  `json:"pos,omitempty"`
}

// AuxDesc is a tagged union encoding every ssa.Aux concrete type.
type AuxDesc struct {
	Kind string `json:"kind"`

	// kind == "lsym"
	Sym string `json:"sym,omitempty"`

	// kind == "ir_name" or "name_offset"
	Name    string `json:"name,omitempty"`
	Class   string `json:"class,omitempty"`
	TypeID  int    `json:"type_id,omitempty"`
	Offset  int64  `json:"offset,omitempty"`
	Escapes bool   `json:"escapes,omitempty"`

	// kind == "call"
	Fn          string         `json:"fn,omitempty"`
	CallArgs    []ABIParamDesc `json:"call_args,omitempty"`
	CallResults []ABIParamDesc `json:"call_results,omitempty"`

	// kind == "string"
	Str string `json:"str,omitempty"`

	// kind == "int64"
	Int64 int64 `json:"int64,omitempty"`

	// kind == "panic_bounds_c" or "panic_bounds_cc"
	C int64 `json:"c,omitempty"`
	D int64 `json:"d,omitempty"`

	// kind == "unknown" (never silently drop)
	GoType string `json:"go_type,omitempty"`
}

// PosDesc describes a source position.
type PosDesc struct {
	File string `json:"file,omitempty"`
	Line uint   `json:"line,omitempty"`
	Col  uint   `json:"col,omitempty"`
}

// SanitizePkgPath converts a Go package path into a safe filename stem.
func SanitizePkgPath(pkgPath string) string {
	if pkgPath == "" || pkgPath == `""` {
		return "main"
	}
	var b strings.Builder
	b.Grow(len(pkgPath))
	for _, r := range pkgPath {
		switch {
		case r >= 'a' && r <= 'z', r >= 'A' && r <= 'Z', r >= '0' && r <= '9', r == '-', r == '_':
			b.WriteRune(r)
		default:
			b.WriteByte('_')
		}
	}
	res := b.String()
	if res == "" {
		return "main"
	}
	return res
}

// ResolveOutputPath determines the output JSON path for exportFlag and pkgPath.
// If exportFlag ends with a path separator or refers to an existing directory,
// it writes <exportFlag>/<sanitized-pkgpath>.ssa.json.
func ResolveOutputPath(exportFlag, pkgPath string) string {
	if strings.HasSuffix(exportFlag, "/") || strings.HasSuffix(exportFlag, string(os.PathSeparator)) {
		return filepath.Join(exportFlag, SanitizePkgPath(pkgPath)+".ssa.json")
	}
	if fi, err := os.Stat(exportFlag); err == nil && fi.IsDir() {
		return filepath.Join(exportFlag, SanitizePkgPath(pkgPath)+".ssa.json")
	}
	return exportFlag
}
