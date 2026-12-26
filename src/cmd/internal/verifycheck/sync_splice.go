// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package verifycheck

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"sort"
	"strconv"
)

type syncMethodHook struct {
	recvType string
	method   string
	// render returns the Go statements to insert at the start of the method body.
	// recv is the receiver identifier name; params are the flattened parameter names.
	render func(recv string, params []string) (string, error)
}

type syncFileSpec struct {
	name  string
	hooks []syncMethodHook
}

var syncFileSpecs = []syncFileSpec{
	{
		name: "mutex.go",
		hooks: []syncMethodHook{
			{
				recvType: "Mutex",
				method:   "Lock",
				render: func(recv string, _ []string) (string, error) {
					return fmt.Sprintf("\n\tif runtime.VerifyCheckIsTracked() && runtime.VerifyCheckMutexLock(uintptr(unsafe.Pointer(%s))) {\n\t\treturn\n\t}\n", recv), nil
				},
			},
			{
				recvType: "Mutex",
				method:   "TryLock",
				render: func(recv string, _ []string) (string, error) {
					return fmt.Sprintf("\n\tif runtime.VerifyCheckIsTracked() {\n\t\tif _vcOK, _vcHandled := runtime.VerifyCheckMutexTryLock(uintptr(unsafe.Pointer(%s))); _vcHandled {\n\t\t\treturn _vcOK\n\t\t}\n\t}\n", recv), nil
				},
			},
			{
				recvType: "Mutex",
				method:   "Unlock",
				render: func(recv string, _ []string) (string, error) {
					return fmt.Sprintf("\n\tif runtime.VerifyCheckIsTracked() && runtime.VerifyCheckMutexUnlock(uintptr(unsafe.Pointer(%s))) {\n\t\treturn\n\t}\n", recv), nil
				},
			},
		},
	},
	{
		name: "rwmutex.go",
		hooks: []syncMethodHook{
			{
				recvType: "RWMutex",
				method:   "RLock",
				render: func(recv string, _ []string) (string, error) {
					return fmt.Sprintf("\n\tif runtime.VerifyCheckIsTracked() && runtime.VerifyCheckRWMutexRLock(uintptr(unsafe.Pointer(%s))) {\n\t\treturn\n\t}\n", recv), nil
				},
			},
			{
				recvType: "RWMutex",
				method:   "TryRLock",
				render: func(recv string, _ []string) (string, error) {
					return fmt.Sprintf("\n\tif runtime.VerifyCheckIsTracked() {\n\t\tif _vcOK, _vcHandled := runtime.VerifyCheckRWMutexTryRLock(uintptr(unsafe.Pointer(%s))); _vcHandled {\n\t\t\treturn _vcOK\n\t\t}\n\t}\n", recv), nil
				},
			},
			{
				recvType: "RWMutex",
				method:   "RUnlock",
				render: func(recv string, _ []string) (string, error) {
					return fmt.Sprintf("\n\tif runtime.VerifyCheckIsTracked() && runtime.VerifyCheckRWMutexRUnlock(uintptr(unsafe.Pointer(%s))) {\n\t\treturn\n\t}\n", recv), nil
				},
			},
			{
				recvType: "RWMutex",
				method:   "Lock",
				render: func(recv string, _ []string) (string, error) {
					return fmt.Sprintf("\n\tif runtime.VerifyCheckIsTracked() && runtime.VerifyCheckRWMutexLock(uintptr(unsafe.Pointer(%s))) {\n\t\treturn\n\t}\n", recv), nil
				},
			},
			{
				recvType: "RWMutex",
				method:   "TryLock",
				render: func(recv string, _ []string) (string, error) {
					return fmt.Sprintf("\n\tif runtime.VerifyCheckIsTracked() {\n\t\tif _vcOK, _vcHandled := runtime.VerifyCheckRWMutexTryLock(uintptr(unsafe.Pointer(%s))); _vcHandled {\n\t\t\treturn _vcOK\n\t\t}\n\t}\n", recv), nil
				},
			},
			{
				recvType: "RWMutex",
				method:   "Unlock",
				render: func(recv string, _ []string) (string, error) {
					return fmt.Sprintf("\n\tif runtime.VerifyCheckIsTracked() && runtime.VerifyCheckRWMutexUnlock(uintptr(unsafe.Pointer(%s))) {\n\t\treturn\n\t}\n", recv), nil
				},
			},
		},
	},
	{
		name: "cond.go",
		hooks: []syncMethodHook{
			{
				recvType: "Cond",
				method:   "Wait",
				render: func(recv string, _ []string) (string, error) {
					return fmt.Sprintf("\n\tif runtime.VerifyCheckIsTracked() && runtime.VerifyCheckCondWait(uintptr(unsafe.Pointer(%s)), func() {\n\t\truntime.VerifyCheckExitHook()\n\t\tdefer runtime.VerifyCheckEnterHook()\n\t\t%s.L.Unlock()\n\t}, func() {\n\t\truntime.VerifyCheckExitHook()\n\t\tdefer runtime.VerifyCheckEnterHook()\n\t\t%s.L.Lock()\n\t}) {\n\t\treturn\n\t}\n", recv, recv, recv), nil
				},
			},
			{
				recvType: "Cond",
				method:   "Signal",
				render: func(recv string, _ []string) (string, error) {
					return fmt.Sprintf("\n\tif runtime.VerifyCheckIsTracked() && runtime.VerifyCheckCondSignal(uintptr(unsafe.Pointer(%s))) {\n\t\treturn\n\t}\n", recv), nil
				},
			},
			{
				recvType: "Cond",
				method:   "Broadcast",
				render: func(recv string, _ []string) (string, error) {
					return fmt.Sprintf("\n\tif runtime.VerifyCheckIsTracked() && runtime.VerifyCheckCondBroadcast(uintptr(unsafe.Pointer(%s))) {\n\t\treturn\n\t}\n", recv), nil
				},
			},
		},
	},
	{
		name: "waitgroup.go",
		hooks: []syncMethodHook{
			{
				recvType: "WaitGroup",
				method:   "Add",
				render: func(recv string, params []string) (string, error) {
					if len(params) < 1 {
						return "", fmt.Errorf("WaitGroup.Add missing delta parameter")
					}
					return fmt.Sprintf("\n\tif runtime.VerifyCheckIsTracked() && runtime.VerifyCheckWaitGroupAdd(uintptr(unsafe.Pointer(%s)), %s) {\n\t\treturn\n\t}\n", recv, params[0]), nil
				},
			},
			{
				recvType: "WaitGroup",
				method:   "Wait",
				render: func(recv string, _ []string) (string, error) {
					return fmt.Sprintf("\n\tif runtime.VerifyCheckIsTracked() && runtime.VerifyCheckWaitGroupWait(uintptr(unsafe.Pointer(%s))) {\n\t\treturn\n\t}\n", recv), nil
				},
			},
			{
				recvType: "WaitGroup",
				method:   "Go",
				render: func(recv string, params []string) (string, error) {
					if len(params) < 1 {
						return "", fmt.Errorf("WaitGroup.Go missing fn parameter")
					}
					return fmt.Sprintf("\n\tif runtime.VerifyCheckIsTracked() && runtime.VerifyCheckWaitGroupGo(uintptr(unsafe.Pointer(%s)), %s) {\n\t\treturn\n\t}\n", recv, params[0]), nil
				},
			},
		},
	},
	{
		name: "once.go",
		hooks: []syncMethodHook{
			{
				recvType: "Once",
				method:   "Do",
				render: func(recv string, params []string) (string, error) {
					if len(params) < 1 {
						return "", fmt.Errorf("Once.Do missing fn parameter")
					}
					return fmt.Sprintf("\n\tif runtime.VerifyCheckIsTracked() && runtime.VerifyCheckOnceDo(uintptr(unsafe.Pointer(%s)), func() {\n\t\truntime.VerifyCheckExitHook()\n\t\tdefer runtime.VerifyCheckEnterHook()\n\t\t%s()\n\t}) {\n\t\treturn\n\t}\n", recv, params[0]), nil
				},
			},
		},
	},
}

func spliceAllSyncFiles(goroot string) (map[string][]byte, error) {
	out := make(map[string][]byte, len(syncFileSpecs))
	for _, spec := range syncFileSpecs {
		srcPath := filepath.Join(goroot, "src", "sync", spec.name)
		src, err := os.ReadFile(srcPath)
		if err != nil {
			return nil, fmt.Errorf("read %s: %w", srcPath, err)
		}
		spliced, err := spliceSyncFile(srcPath, src, spec.hooks)
		if err != nil {
			return nil, fmt.Errorf("splice %s: %w", srcPath, err)
		}
		out[filepath.ToSlash(filepath.Join("sync", spec.name))] = spliced
	}
	return out, nil
}

type byteInsert struct {
	offset int
	text   string
}

func spliceSyncFile(filename string, src []byte, hooks []syncMethodHook) ([]byte, error) {
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, filename, src, parser.ParseComments)
	if err != nil {
		return nil, fmt.Errorf("parse: %w", err)
	}

	var inserts []byteInsert

	// Ensure "runtime" and "unsafe" are imported.
	hasRuntime := false
	hasUnsafe := false
	for _, imp := range file.Imports {
		p, err := strconv.Unquote(imp.Path.Value)
		if err != nil {
			continue
		}
		if p == "runtime" && imp.Name == nil {
			hasRuntime = true
		}
		if p == "unsafe" && imp.Name == nil {
			hasUnsafe = true
		}
	}
	var missingImports []string
	if !hasRuntime {
		missingImports = append(missingImports, "runtime")
	}
	if !hasUnsafe {
		missingImports = append(missingImports, "unsafe")
	}
	if len(missingImports) > 0 {
		var importDecl *ast.GenDecl
		for _, decl := range file.Decls {
			gd, ok := decl.(*ast.GenDecl)
			if ok && gd.Tok == token.IMPORT {
				importDecl = gd
				break
			}
		}
		if importDecl != nil && importDecl.Lparen.IsValid() {
			var buf string
			for _, pkg := range missingImports {
				buf += fmt.Sprintf("\n\t%q", pkg)
			}
			inserts = append(inserts, byteInsert{
				offset: fset.Position(importDecl.Lparen).Offset + 1,
				text:   buf,
			})
		} else {
			var insertPos token.Pos
			if importDecl != nil {
				insertPos = importDecl.End()
			} else {
				insertPos = file.Name.End()
			}
			var buf string
			for _, pkg := range missingImports {
				buf += fmt.Sprintf("\nimport %q", pkg)
			}
			inserts = append(inserts, byteInsert{
				offset: fset.Position(insertPos).Offset,
				text:   buf,
			})
		}
	}

	// Locate every target method and insert its hook at the start of its body.
	matched := make([]bool, len(hooks))
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Recv == nil || len(fn.Recv.List) == 0 || fn.Body == nil {
			continue
		}
		recvField := fn.Recv.List[0]
		recvType := receiverTypeName(recvField.Type)
		if recvType == "" {
			continue
		}
		for i, h := range hooks {
			if matched[i] || h.recvType != recvType || h.method != fn.Name.Name {
				continue
			}
			if len(recvField.Names) == 0 || recvField.Names[0].Name == "" || recvField.Names[0].Name == "_" {
				return nil, fmt.Errorf("method (*%s).%s has unnamed receiver", recvType, fn.Name.Name)
			}
			recvName := recvField.Names[0].Name
			var params []string
			if fn.Type.Params != nil {
				for _, p := range fn.Type.Params.List {
					for _, name := range p.Names {
						params = append(params, name.Name)
					}
				}
			}
			snippet, err := h.render(recvName, params)
			if err != nil {
				return nil, err
			}
			inserts = append(inserts, byteInsert{
				offset: fset.Position(fn.Body.Lbrace).Offset + 1,
				text:   snippet,
			})
			matched[i] = true
		}
	}

	for i, h := range hooks {
		if !matched[i] {
			return nil, fmt.Errorf("method (*%s).%s not found in %s", h.recvType, h.method, filename)
		}
	}

	// Apply inserts in descending offset order so earlier offsets stay valid.
	sort.Slice(inserts, func(i, j int) bool {
		return inserts[i].offset > inserts[j].offset
	})
	out := append([]byte(nil), src...)
	for _, ins := range inserts {
		if ins.offset < 0 || ins.offset > len(out) {
			return nil, fmt.Errorf("insert offset %d out of bounds (len=%d)", ins.offset, len(out))
		}
		next := make([]byte, 0, len(out)+len(ins.text))
		next = append(next, out[:ins.offset]...)
		next = append(next, ins.text...)
		next = append(next, out[ins.offset:]...)
		out = next
	}

	// Sanity-check that the spliced output is syntactically valid Go.
	checkFset := token.NewFileSet()
	if _, err := parser.ParseFile(checkFset, filename, out, parser.ParseComments); err != nil {
		return nil, fmt.Errorf("spliced output failed to parse: %w", err)
	}
	return out, nil
}

func receiverTypeName(expr ast.Expr) string {
	switch t := expr.(type) {
	case *ast.StarExpr:
		if id, ok := t.X.(*ast.Ident); ok {
			return id.Name
		}
	case *ast.Ident:
		return t.Name
	}
	return ""
}
