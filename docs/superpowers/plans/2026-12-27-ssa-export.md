# Generic SSA Exporter (`-ssaexport`) & SMT Verification Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Add a minimal, comprehensive single-phase Generic SSA JSON exporter (`-ssaexport`, defaulting to `pre-writebarrier`) to `cmd/compile` and validate it end-to-end with a standalone SMT-LIB2/Z3 verifier on five verification example suites plus concurrency and `runtime` export smoke tests.

**Architecture:** `cmd/compile` gains `-ssaexport` / `-ssaexportphase` flags and a new `cmd/compile/internal/ssaexport` package that snapshots every `ssa.Func` at one canonical Generic SSA phase (`pre-writebarrier` by default, right after `memcombine` and immediately before `writebarrier`) across concurrent workers and flushes one deterministic JSON file per package after `dumpdata()`. A standalone `smtverify` subpackage consumes only the exported JSON schema, translates Generic SSA (including ABI register/stack-slot parameters via `ABIParamDesc`) into SMT-LIB2 (bitvectors, byte-addressed memory, type-derived Go axioms, same-package call inlining), and runs `z3` to prove functional contracts, panic-freedom, and two-file translation validation.

**Tech Stack:** Go (`cmd/compile` internal packages, stdlib `encoding/json`, `testing`), Z3 (`z3 -smt2 -in`).

**Spec:** [docs/superpowers/specs/2026-12-26-ssa-export-design.md](file:///home/antigravity/mtaufen/go/docs/superpowers/specs/2026-12-26-ssa-export-design.md)

## Global Constraints

- No third-party Go dependencies; `cmd/compile` uses only Go stdlib and `cmd/...` internal packages.
- No Go grammar changes, no `spec.*` markers, and no changes to `cmd/compile/internal/inline` or public stdlib APIs.
- Zero behavioral or performance change when `-ssaexport` is empty.
- All snapshot collection in `ssaexport` must be goroutine-safe (`sync.Mutex`) and emit deterministically sorted JSON.
- No silent drops: unknown `ssa.Aux` types or unexpected `types.Type` kinds must serialize explicitly (`kind: "unknown"`), never be omitted.
- Bootstrap the repo toolchain once via `src/make.bash` (producing `bin/go` and `pkg/tool/linux_amd64/compile`); incremental compiler rebuilds use `../bin/go install cmd/compile` from `src/`.

## Review Focus

- **Recursive Go types (`type Node struct { Next *Node }`):** Type interner must insert a type's assigned ID into its visited map before recursing into child types, or exporting `runtime` will stack-overflow. (Pinned in Task 1 & Task 3.)
- **Concurrent `-c` worker determinism:** Exporting the same package across multiple runs with `-c=4` must be race-free and produce byte-identical JSON. (Pinned in Task 3.)
- **Directory vs. file `-ssaexport` output with nested package paths:** Passing `-ssaexport=/dir/` when compiling `internal/runtime/atomic` or `runtime` must sanitize `/` to `_` and write `<dir>/<sanitized>.ssa.json` without clobbering. (Pinned in Task 3.)
- **Go over-width arithmetic right shift (`Rsh*`):** SMT-LIB `bvashr` returns `0` rather than `-1` when shifting a negative value by `>= bitwidth`; `smtverify` must explicitly encode Go's sign-fill rule. (Pinned in Task 4.)
- **ABI register/stack-slot binding & caller-visible memory:** At `pre-writebarrier` (post-`expand calls`), parameters arrive via `ArgIntReg`/`ArgFloatReg` (with slice/struct params split into register scalars) or `Arg` stack slots, and local stack-frame (`SP`) stores may differ across phases; `smtverify` must map ABI params via `FuncExport.Params` and compare caller-visible memory strictly outside the function's `SP` stack frame. (Pinned in Task 4 & Task 5.)

---

### Task 1: Schema & Compiler-Side Exporter Package (`cmd/compile/internal/ssaexport`)

**Files:**
- Create: `src/cmd/compile/internal/ssaexport/schema.go`
- Create: `src/cmd/compile/internal/ssaexport/export.go`
- Test: `src/cmd/compile/internal/ssaexport/schema_test.go`

**Interfaces:**
- Consumes: `cmd/compile/internal/ssa`, `cmd/compile/internal/ir`, `cmd/compile/internal/types`, `cmd/internal/obj`, `cmd/internal/src`, `internal/buildcfg`
- Produces:
  - `schema.go` (pure stdlib types, no compiler imports): `SchemaVersion = 1`, `DefaultPhase = "pre-writebarrier"`, `PackageExport` (with top-level `Phase string`), `TargetInfo`, `TypeDesc`, `StructFieldDesc`, `ParamDesc`, `MethodDesc`, `GlobalDesc`, `RelocDesc`, `FuncExport` (with `EntryBlock int` and `Blocks []BlockDesc` directly—no `Phases` slice), `ABIParamDesc`, `LocalDesc`, `BlockDesc`, `EdgeDesc`, `ValueDesc`, `AuxDesc`, `PosDesc`, `SanitizePkgPath(pkgPath string) string`, `ResolveOutputPath(exportFlag, pkgPath string) string`
  - `export.go`:
    - `Init(exportPath, phaseFlag string)`
    - `Enabled() bool`
    - `WantPhase(phase string) bool`
    - `RecordFunc(f *ssa.Func, phase string)`
    - `Flush(ctxt *obj.Link, pkgPath string) error`

- [ ] **Step 1: Write unit tests for schema round-trip, path resolution, and recursive type interning**

Create `src/cmd/compile/internal/ssaexport/schema_test.go`:
```go
package ssaexport

import (
	"encoding/json"
	"path/filepath"
	"testing"

	"cmd/compile/internal/types"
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
	c := newCollector("", "")
	st := types.NewStruct(nil)
	ptr := types.NewPtr(st)
	st.SetFields([]*types.Field{
		types.NewField(0, types.LocalPkg.Lookup("Next"), ptr),
	})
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
```

- [ ] **Step 2: Implement `schema.go` and `export.go`**

In `src/cmd/compile/internal/ssaexport/schema.go`:
- Define all JSON structs from Spec §5.3 with `json:"..."` tags, `const SchemaVersion = 1`, and `const DefaultPhase = "pre-writebarrier"`.
- Implement `SanitizePkgPath(pkgPath string) string` (maps empty/main to `"main"`, replaces `/`, `.`, `:`, spaces with `_`) and `ResolveOutputPath(exportFlag, pkgPath string) string` (if `strings.HasSuffix(exportFlag, "/")` or `os.Stat(exportFlag)` is a directory, return `filepath.Join(exportFlag, SanitizePkgPath(pkgPath)+".ssa.json")`; else return `exportFlag`).

In `src/cmd/compile/internal/ssaexport/export.go`:
- Hold a package-level `*collector` initialized by `Init(exportPath, phaseFlag string)`. Default single phase when `phaseFlag == ""` is `DefaultPhase` (`"pre-writebarrier"`).
- `internType(t *types.Type) int` (under `c.mu`): return 0 for nil; check `c.typeIDs[t]`; assign `id := len(c.typesList) + 1`, insert `c.typeIDs[t] = id`, append placeholder `TypeDesc{ID: id}` **before** recursing into `Elem`/`Key`/`Fields`/`Params`/`Results`/`Methods`/`FieldType` so recursive types terminate cleanly. Record `Size`, `Align`, `Kind`, `Name`, and all kind-specific fields.
- `recordSym(s *obj.LSym) string` (under `c.mu`): record `s` in `c.syms[s.Name] = s` and return `s.Name`.
- `encodeAux(aux ssa.Aux) *AuxDesc`: type-switch over every `CanBeAnSSAAux` type (`*obj.LSym`, `*ir.Name` with `Escapes: n.Esc() != ir.EscNone`, `*types.Type`, `*ssa.AuxCall` including `Fn`, `NArgs`/`TypeOfArg`/`OffsetOfArg`/`RegsOfArg`, `NResults`/`TypeOfResult`/`OffsetOfResult`/`RegsOfResult`, `*ssa.AuxNameOffset`, `ssa.StringAux`, `ssa.Int64Aux`, `ssa.PanicBoundsC`, `ssa.PanicBoundsCC`, and fallback `kind: "unknown"` with `GoType` and `Str`).
- `RecordFunc(f *ssa.Func, phase string)`: deep-copy `f`'s metadata (`Name`, `GoName`, `TypeID`, `Pos`, `Params`/`Results` with ABI offsets & register indices from `f.OwnAux`, `Locals` from `f.Names` including `Escapes: slot.N.Esc() != ir.EscNone`) and its `EntryBlock` + ordered `Blocks` (`Preds`, `Succs`, `Controls`, `Values`, `AuxInt`, `AuxFloatBits` for `Const32F`/`Const64F`, `Aux`, `Args`, `Pos`).
- `Flush(ctxt *obj.Link, pkgPath string) error`: populate `GlobalDesc` from `c.syms` (including `Kind`, `ABI`, `Size`, `DataBase64` for non-text syms with `len(s.P) > 0`, and `Relocs` from `s.R`), sort `Globals` by `Name`, sort `Funcs` by `Name`, marshal with `json.MarshalIndent`, create parent directory if needed, and write to `ResolveOutputPath`.

- [ ] **Step 3: Bootstrap toolchain (if `bin/go` does not exist) and run `ssaexport` unit tests**

Run:
```bash
cd /home/antigravity/mtaufen/go/src && (test -x ../bin/go || ./make.bash) && ../bin/go test -v cmd/compile/internal/ssaexport
```
Expected: `TestResolveOutputPath` and `TestRecursiveTypeInterning` PASS.

- [ ] **Step 4: Commit Task 1**

```bash
git add src/cmd/compile/internal/ssaexport/schema.go src/cmd/compile/internal/ssaexport/export.go src/cmd/compile/internal/ssaexport/schema_test.go
git commit -m "cmd/compile/internal/ssaexport: add single-phase Generic SSA JSON schema and collector"
```

---

### Task 2: Wire `-ssaexport` & `-ssaexportphase` into `cmd/compile`

**Files:**
- Modify: `src/cmd/compile/internal/base/flag.go`
- Modify: `src/cmd/compile/internal/ssacompile/compile.go`
- Modify: `src/cmd/compile/internal/gc/main.go`

**Interfaces:**
- Consumes: `ssaexport.Init`, `ssaexport.Enabled`, `ssaexport.WantPhase`, `ssaexport.RecordFunc`, `ssaexport.Flush` from Task 1.
- Produces: Working `go tool compile -ssaexport=<path> [-ssaexportphase=<phase>]` and `go build -gcflags=...=-ssaexport=<path>`.

- [ ] **Step 1: Add compiler flags in `src/cmd/compile/internal/base/flag.go`**

Add to `CmdFlags` struct near `AsmHdr` / `Bench`:
- `SSAExport string "help:\"write Generic SSA JSON export to `file` or directory\""`
- `SSAExportPhase string "help:\"SSA phase to export (default: pre-writebarrier)\""`

- [ ] **Step 2: Hook phase snapshot in `src/cmd/compile/internal/ssacompile/compile.go`**

In `Compiler.Compile(f *ssa.Func, htmlWriter ssa.HTMLWriter)`:
- Before the `for _, p = range passes` loop: if `ssaexport.WantPhase("start")`, call `ssaexport.RecordFunc(f, "start")`.
- Inside the loop, immediately before `p.Fn(f)`:
  - if `p.Name == "writebarrier" && ssaexport.WantPhase("pre-writebarrier")`, call `ssaexport.RecordFunc(f, "pre-writebarrier")`.
  - if `p.Name == "lower" && ssaexport.WantPhase("pre-lower")`, call `ssaexport.RecordFunc(f, "pre-lower")`.
- Inside the loop, after `p.Fn(f)`: if `ssaexport.WantPhase(p.Name)`, call `ssaexport.RecordFunc(f, p.Name)`.

- [ ] **Step 3: Initialize and flush in `src/cmd/compile/internal/gc/main.go`**

- After `base.ParseFlags()` in `Main`: call `ssaexport.Init(base.Flag.SSAExport, base.Flag.SSAExportPhase)`.
- Right after `dumpdata()` and `base.Ctxt.NumberSyms()` (around line 401): if `ssaexport.Enabled()`, call `if err := ssaexport.Flush(base.Ctxt, base.Ctxt.Pkgpath); err != nil { base.Fatalf("ssaexport: %v", err) }`.

- [ ] **Step 4: Rebuild `cmd/compile` and verify build**

Run:
```bash
cd /home/antigravity/mtaufen/go/src && ../bin/go install cmd/compile && ../bin/go test cmd/compile/internal/ssacompile -run TestNoop -count=1
```
Expected: `cmd/compile` builds cleanly with zero errors.

- [ ] **Step 5: Commit Task 2**

```bash
git add src/cmd/compile/internal/base/flag.go src/cmd/compile/internal/ssacompile/compile.go src/cmd/compile/internal/gc/main.go
git commit -m "cmd/compile: wire -ssaexport and -ssaexportphase flags into SSA pipeline"
```

---

### Task 3: End-to-End Compiler Export, Determinism, Concurrency, and `runtime` Smoke Tests

**Files:**
- Create: `src/cmd/compile/internal/ssaexport/export_test.go`

**Interfaces:**
- Consumes: Built `bin/go` + `cmd/compile -ssaexport` from Tasks 1–2, `ssaexport.PackageExport` schema.
- Produces: Verified end-to-end export across single packages, multi-worker determinism, concurrent Go (`go`, `chan`, `select`, `sync/atomic`, `-race`), and the real `runtime` package.

- [ ] **Step 1: Write `export_test.go` with four end-to-end test functions**

1. `TestExportDeterminism`: Compiles a multi-function Go package twice with `-c=4 -ssaexport=<out>` and asserts both JSON files parse cleanly, have `phase == "pre-writebarrier"`, have valid `TypeID` references, zero `"unknown"` `Aux` kinds, and are byte-for-byte identical.
2. `TestExportDirectoryMode`: Compiles a package with `-ssaexport=<dir>/` and verifies `<dir>/<sanitized>.ssa.json` is written.
3. `TestExportConcurrencyAndRace`: Compiles a Go package using `go func()`, `make(chan int, 1)`, `select`, `sync/atomic.Int64` (`Load`, `Store`, `CompareAndSwap`, `Add`), and escaping vs. non-escaping locals—once normally and once with `-race`. Verifies:
   - Normal export contains `Atomic*` ops, `runtime.newproc`, `runtime.chansend1`/`chanrecv1`, `escapes: true` on the escaping local and `escapes: false` on the non-escaping local, and zero `"unknown"` `Aux` kinds.
   - `-race` export succeeds cleanly and contains `runtime.raceread` / `runtime.racewrite` calls.
4. `TestExportRuntimePackage`: Compiles Go's real `runtime` package with `-ssaexport=<dir>/` and verifies:
   - Valid JSON with `pkg_path == "runtime"`, `phase == "pre-writebarrier"`, and hundreds of exported functions,
   - `runtime.growslice` and `runtime.panicIndex` (or `runtime.goPanicIndex`) are present with valid blocks/values,
   - Every referenced `TypeID` exists in `types`,
   - Zero `"unknown"` `Aux` kinds.

- [ ] **Step 2: Run `export_test.go` and fix any exporter bugs surfaced by real `runtime` / `-race` code**

Run:
```bash
cd /home/antigravity/mtaufen/go/src && ../bin/go test -v -timeout=5m cmd/compile/internal/ssaexport
```
Expected: All tests in `cmd/compile/internal/ssaexport` PASS.

- [ ] **Step 3: Commit Task 3**

```bash
git add src/cmd/compile/internal/ssaexport/
git commit -m "cmd/compile/internal/ssaexport: add determinism, concurrency, and runtime export tests"
```

---

### Task 4: Standalone SMT-LIB2 / Z3 Verifier Core (`cmd/compile/internal/ssaexport/smtverify`)

**Files:**
- Create: `src/cmd/compile/internal/ssaexport/smtverify/z3.go`
- Create: `src/cmd/compile/internal/ssaexport/smtverify/mem.go`
- Create: `src/cmd/compile/internal/ssaexport/smtverify/encode.go`
- Test: `src/cmd/compile/internal/ssaexport/smtverify/encode_test.go`

**Interfaces:**
- Consumes: `ssaexport.PackageExport` (JSON-only; zero imports of `cmd/compile/internal/ssa` or `ir` or `types`).
- Produces:
  - `z3.go`: `Status` (`Proved`, `Counterexample`, `Unknown`), `Result{Status, Model, RawOutput, SMT}`, `RunZ3(smt string) (Result, error)`, `HasZ3() bool`
  - `mem.go`: SMT-LIB2 prelude emitting byte-addressed little-endian `(Array (_ BitVec 64) (_ BitVec 8))` load/store helpers (`load8/16/32/64`, `store8/16/32/64`) and `emitTypeAxioms(...)` for pointer alignment, `>= 0x1000` non-nil base, `0 <= len <= cap`, `ptr + cap*elemSize` no-wraparound, and disjointness from the function's `SP` stack frame.
  - `encode.go`:
    - `FuncBinding` (exposes SMT expression names for a verified function's parameters, slice components `SlicePtr`/`SliceLen`/`SliceCap`, results `Result(i)`, `InitMem`, `FinalMem`, `Panicked`)
    - `Contract{Pre func(*FuncBinding) string, Post func(*FuncBinding) string, CheckPanicFree bool}`
    - `VerifyContract(pkg *ssaexport.PackageExport, funcName string, c Contract) (Result, error)`
    - `VerifyTranslation(pkgA, pkgB *ssaexport.PackageExport, funcName string) (Result, error)`

- [ ] **Step 1: Ensure `z3` is installed in the dev VM**

Run:
```bash
which z3 || (sudo apt-get update && sudo apt-get install -y z3)
z3 --version
```
Expected: Prints Z3 version (e.g., `Z3 version 4.x.x`).

- [ ] **Step 2: Write unit tests for Z3 runner, little-endian memory helpers, and Go over-width shift encoding**

Create `src/cmd/compile/internal/ssaexport/smtverify/encode_test.go`:
- `TestRunZ3Basic`: checks `unsat` → `Proved` and `sat` → `Counterexample` with non-empty `Model`.
- `TestLittleEndianLoadStore`: asserts storing a 64-bit value and loading its low/high 32-bit halves via `load32`/`store64` matches little-endian byte order (`Proved`).
- `TestOverWidthArithmeticRightShift`: constructs a minimal `PackageExport` with `Rsh32x64` on `-1` shifted by `64` and verifies `smtverify` evaluates it to `-1` (Go semantics), not `0` (raw SMT-LIB `bvashr`).

- [ ] **Step 3: Implement `z3.go`, `mem.go`, and `encode.go`**

Key implementation details in `encode.go`:
- **ABI parameter & result binding (works for BOTH `pre-writebarrier` post-`expand calls` AND pre-`expand calls` phases like `decompose user`/`early fuse`):**
  - Map `FuncExport.Params` to symbolic SMT inputs (scalar params → 1 bitvector/bool; slice params → `(ptr, len, cap)` triple).
  - Bind `ArgIntReg` / `ArgFloatReg` by matching `Aux.IRName` + `AuxInt` (sub-offset within slice/struct: `0=ptr`, `8=len`, `16=cap`) or `ABIParamDesc.Regs`, and bind pre-`expand calls` `Arg` by `Aux.IRName`.
  - Bind `BlockRet` results from `MakeResult` (supports both register results in `pre-writebarrier` and tuple results in `decompose user`/`early fuse`, plus stack-slot results if any).
- **Topological sort / cycle check:** Compute reverse postorder on `FuncExport.Blocks`; if a back-edge exists, return `fmt.Errorf("cyclic CFG not supported in v1 smtverify")`.
- **Path conditions & `Phi`:** For each block `b`, `reach[b]` is `true` for entry block and `(or ...)` over incoming edges `(and reach[pred] edgeCond(pred -> b))`. For each `Phi` in `b`, fold over `b.Preds` using `(ite (and reach[pred_i] edgeCond(pred_i -> b)) arg_i ...)`.
- **Panic tracking:** Accumulate `panicCond` as `(or ...)` over `NilCheck` (`ptr == 0`) and any reached `BlockExit` (covering `PanicBounds`, `PanicExtend`, `panicdivide`, etc.).
- **Generic SSA ops:** Implement all arithmetic (`Add*`, `Sub*`, `Mul*`, `Div*`, `Mod*`, `Neg*`, `Com*`, `And*`, `Or*`, `Xor*`), Go-exact shifts (`Lsh*`, `Rsh*`, `Rsh*Ux*`), comparisons (`Eq*`, `Neq*`, `Less*`, `Leq*`, `Greater*`, `Geq*`), conversions (`SignExt*`, `ZeroExt*`, `Trunc*`), constants (`ConstBool`, `Const8/16/32/64`, `ConstNil`), memory/address (`InitMem`, `SP`, `SB`, `LocalAddr`, `OffPtr`, `Addr`, `Load`, `Store`, `StoreWB`, `Move`, `MoveWB`, `Zero`, `ZeroWB`, `VarDef`, `VarLive`, `Copy`, `Select0`, `Select1`, `SelectN`, `MakeResult`, `SliceMake`, `SlicePtr`, `SliceLen`, `SliceCap`, `StringPtr`, `StringLen`, `IsInBounds`, `IsSliceInBounds`, `NilCheck`, `CondSelect`). Return a clear error naming the op for any unsupported op.
- **Same-package call inlining (depth ≤ 4):** For `StaticCall`/`StaticLECall` (resolving `Aux.Call.Fn`) and `ClosureCall`/`ClosureLECall` (when `arg0` resolves via `Addr`/`OffPtr` + `GlobalDesc` relocs or direct `Aux.Sym` to a same-package function, as in `openDeferExit`), recursively instantiate the callee's blocks/values with a unique prefix, binding callee args & `InitMem` and returning `(calleeResults, calleeFinalMem, calleePanicked)`.
- **Translation validation (`VerifyTranslation`):** Encode `funcName` from `pkgA` and `pkgB` sharing identical symbolic parameter constants and `init_mem` (with stack frames disjoint from caller heap), and check `unsat` (quantifier-free QF_ABV using a fresh Skolemized `check_addr` outside the stack frame) for any divergence in `Panicked`, return values, or `(select memA check_addr)` vs `(select memB check_addr)`.

- [ ] **Step 4: Run `smtverify` unit tests**

Run:
```bash
cd /home/antigravity/mtaufen/go/src && ../bin/go test -v cmd/compile/internal/ssaexport/smtverify
```
Expected: All unit tests PASS.

- [ ] **Step 5: Commit Task 4**

```bash
git add src/cmd/compile/internal/ssaexport/smtverify/
git commit -m "cmd/compile/internal/ssaexport/smtverify: add Generic SSA to SMT-LIB2/Z3 verifier"
```

---

### Task 5: All Five End-to-End Verification Example Suites (Valid Proofs & Counterexamples)

**Files:**
- Create: `src/cmd/compile/internal/ssaexport/smtverify/testdata/toy.go`
- Create: `src/cmd/compile/internal/ssaexport/smtverify/verify_test.go`

**Interfaces:**
- Consumes: Built `bin/go` + `cmd/compile -ssaexport` (Tasks 1–3) and `smtverify.VerifyContract` / `smtverify.VerifyTranslation` (Task 4).
- Produces: Complete end-to-end verification suite proving all 5 example categories from Spec §5.6 (both valid proofs and negative counterexample tests).

- [ ] **Step 1: Write unmodified Go toy programs in `testdata/toy.go`**

Include all 5 categories cleanly in `package toy`:
1. **Bitvector & Two's-Complement Arithmetic:** `SafeAdd(a, b int32) (int32, bool)`, `SafeAddBuggy(a, b int32) (int32, bool)` (misses negative overflow), `Clamp(x, lo, hi int32) int32`, `AbsDiff(a, b int32) uint32`.
2. **Slice Indexing & Bounds Safety:** `GetSafe(xs []int64, i int) int64`, `Swap(xs []int64, i, j int)`, `SwapBuggy(xs []int64, i, j int)`.
3. **Structs, Pointers, & Aliasing:** `type Point struct { X, Y int64 }`, `func (p *Point) Shift(dx, dy int64)`, `SwapPtrs(p, q *int64)`, `WriteDisjoint(p, q *int64)` (`*p = 1; *q = 2`).
4. **Control Flow & Lowered Go Features:** `Max3(a, b, c int64) int64`, `DeferAdjust(x int64) (r int64)` (`r = x; defer func() { r += 1 }(); return`).
5. **Translation Validation targets:** `SumFirstTwo(xs []int64) int64` (guarded by `if len(xs) < 2 { return 0 }; return xs[0] + xs[1]` so `prove` eliminates bounds checks) and `StrengthReduce(x uint64) uint64` (`(x * 8) / 4 + (x % 8)`).

- [ ] **Step 2: Write `verify_test.go` compiling `testdata/toy.go` with `-ssaexport` and running Z3 proofs**

Compile `testdata/toy.go` with default `-ssaexport=<tmp>/toy.ssa.json` (testing `pre-writebarrier` end-to-end!), plus `-ssaexportphase="decompose user"` / `-ssaexportphase="early fuse"` / `-ssaexportphase="decompose builtin"` for translation validation, and run subtests:
- `TestVerifyBitvectorArithmetic`: `SafeAdd` (`Proved`), `SafeAddBuggy` (`Counterexample`), `Clamp` (`Proved`), `AbsDiff` (`Proved`).
- `TestVerifySlicesAndBounds`: `GetSafe` with `0 <= i < len(xs)` (`Proved`), `GetSafe` without `i < len(xs)` (`Counterexample`), `Swap` (`Proved`, including `i == j`), `SwapBuggy` (`Counterexample`).
- `TestVerifyStructsPointersAliasing`: `(*Point).Shift` (`Proved`), `SwapPtrs` (`Proved`), `WriteDisjoint` without `p != q` (`Counterexample`), `WriteDisjoint` with `p != q` (`Proved`).
- `TestVerifyControlFlowAndDefer`: `Max3` (`Proved`), `DeferAdjust` (`Proved`, directly from lowered `openDeferExit` + closure inlining).
- `TestVerifyTranslationValidation`:
  - `VerifyTranslation(pkgDecomposeUser, pkgEarlyFuse, "toy.SumFirstTwo")` → `Proved` (and assert `early fuse` has fewer `IsInBounds` ops than `decompose user`),
  - `VerifyTranslation(pkgDecomposeBuiltin, pkgPreWB, "toy.StrengthReduce")` → `Proved`,
  - `VerifyTranslation(pkgDecomposeBuiltin, pkgPreWB, "toy.SumFirstTwo")` → `Proved`.

- [ ] **Step 3: Run the full verification test suite**

Run:
```bash
cd /home/antigravity/mtaufen/go/src && ../bin/go test -v -timeout=5m cmd/compile/internal/ssaexport/...
```
Expected: Every single proof, counterexample, translation validation, concurrency smoke test, and `runtime` export test PASSES.

- [ ] **Step 4: Commit Task 5**

```bash
git add src/cmd/compile/internal/ssaexport/smtverify/testdata/toy.go src/cmd/compile/internal/ssaexport/smtverify/verify_test.go
git commit -m "cmd/compile/internal/ssaexport/smtverify: add end-to-end Z3 verification suite"
```
