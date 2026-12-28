// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ssaexport

import (
	"encoding/json"
	"path/filepath"
	"testing"

	"cmd/compile/internal/types"
	"cmd/internal/src"
)

func TestResolveOutputPath(t *testing.T) {
	dir := t.TempDir()
	if got := ResolveOutputPath(dir, "internal/runtime/atomic"); got != filepath.Join(dir, "internal_runtime_atomic.ssa.json") {
		t.Fatalf("dir path = %q", got)
	}
	if got := ResolveOutputPath(dir+"/", "runtime"); got != filepath.Join(dir, "runtime.ssa.json") {
		t.Fatalf("trailing slash path = %q", got)
	}
	file := filepath.Join(dir, "out.json")
	if got := ResolveOutputPath(file, "example/toy"); got != file {
		t.Fatalf("file path = %q, want %q", got, file)
	}
}

func TestRecursiveTypeInterning(t *testing.T) {
	types.PtrSize = 8
	types.RegSize = 8
	types.MaxWidth = 1 << 50
	if types.LocalPkg == nil {
		types.LocalPkg = types.NewPkg("test", "test")
	}
	c := newCollector("", "")
	f := types.NewField(src.NoXPos, types.LocalPkg.Lookup("Next"), types.TypeMem)
	st := types.NewStruct([]*types.Field{f})
	ptr := types.NewPtr(st)
	f.Type = ptr

	id1 := c.internType(st)
	id2 := c.internType(st)
	if id1 == 0 || id1 != id2 {
		t.Fatalf("expected stable non-zero TypeID, got %d vs %d", id1, id2)
	}
	raw, err := json.Marshal(c.typesList)
	if err != nil {
		t.Fatalf("marshal failed: %v", err)
	}
	var decoded []TypeDesc
	if err := json.Unmarshal(raw, &decoded); err != nil {
		t.Fatalf("unmarshal failed: %v", err)
	}
	if len(decoded) < 2 {
		t.Fatalf("expected struct and ptr types, got %d", len(decoded))
	}
}
