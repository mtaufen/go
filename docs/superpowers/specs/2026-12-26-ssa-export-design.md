# Design: Comprehensive Generic SSA & Proposition Exporter (`-ssaexport`)

## 1. Intent & Why

Formal verification tools for Go typically hand-encode an interpreter for the Go language specification inside a proof assistant (Lean 4, Isabelle/HOL, Coq, or an SMT solver). That creates a large, drifting semantic gap between what is proved and what `cmd/compile` and `src/runtime` actually execute.

This project adds a minimal, comprehensive, proof-assistant-agnostic **Generic SSA JSON exporter** directly to `cmd/compile`, paired with a lightweight **proposition marker mechanism** and a **standalone SMT-LIB2 / Z3 verifier** tested on six progressive Go programs. By tapping `cmd/compile` after surface-language lowering (`types2` → `ir` → `escape` → `walk` → `ssagen`) and before architecture lowering (`lower`), both user packages and `src/runtime` packages export their exact compiler-lowered Generic SSA, type layouts, static data, and propositions in one canonical schema.

## 2. Goals, Non-Goals, and Anti-Goals

### Goals
- **Minimal compiler footprint:** Keep `cmd/compile` completely free of Lean/Isabelle/Z3 dependencies; add only a structured export pass, flag wiring, and spec-marker preservation.
- **Comprehensive Generic SSA fidelity:** Serialize every detail needed to reconstruct exact operational semantics of Generic SSA: target/ABI parameters, full type table (sizes, alignments, struct field offsets, composite layouts), static globals/rodata/relocations, all `ssa.Func` blocks/values/edges/ops/types/positions, and every concrete `ssa.Aux` type.
- **Dual-phase snapshots:** Support exporting both **pre-`expand calls`** (clean typed calls, uneliminated `IsInBounds`/`NilCheck` safety obligations) and **pre-`lower`** (post-opt generic SSA closest to emitted machine code), enabling both ergonomic proofs and `pre-opt ≡ post-opt` translation validation.
- **Zero-grammar-change propositions:** Allow Go programs to state `Requires`, `Ensures`, `Assert`, `Assume`, and `Invariant` propositions using ordinary Go expressions compiled through the exact same `types2` + `ssagen` pipeline, compiling to no-ops in normal builds.
- **Multi-package & `runtime` support:** Work cleanly via both `go tool compile` (single package) and `go build -gcflags=all=...` (multiple packages including `runtime`).
- **End-to-end validation:** Prove (and test counterexamples for) six concrete Go toy programs using an external SMT-LIB2 / Z3 verifier built purely against the exported JSON.

### Non-Goals
- Building Lean 4 or Isabelle/HOL backends in this milestone (the JSON schema is designed to support them cleanly later).
- Modeling full Go concurrency / weak memory model interleavings or garbage collector internals in the v1 Z3 verifier (atomic ops and runtime calls are exported faithfully in JSON; the v1 verifier focuses on sequential/intra-procedural and bounded/invariant-annotated proofs).
- Verifying post-`lower` architecture-specific code generation, register allocation, or assembly.

### Anti-Goals
- **No silent semantic drops:** Unknown `Aux` types, unsupported `types.Type` kinds, or unrecognized ops must never be silently omitted; they must serialize explicitly with their kind/string representation (and fail strict validation tests if unexpected).
- **No behavioral change when disabled:** When `-ssaexport` is not passed, compilation output, performance, and `spec` marker calls (no-ops) must be unaffected.

## 3. Constraints
- **Go compiler architecture:** `ssacompile.Compile` runs concurrently across `-c` worker goroutines (`src/cmd/compile/internal/gc/compile.go`). Snapshot collection must be goroutine-safe and emit deterministically sorted output (functions sorted by linker symbol name, types/globals deterministically ordered).
- **Standard library purity:** `cmd/compile` uses only Go standard library packages (plus `cmd/...` internal packages). JSON encoding uses `encoding/json`.
- **No public Go language or stdlib API changes:** Keep the proposition marker package and SMT verifier internal/test-scoped so we don't alter Go's public API surface.

## 4. Approaches Considered

### Approach 1: Canonical Generic SSA JSON Exporter (`-ssaexport`) + `spec` Markers + Standalone SMT-LIB2/Z3 Verifier *(Picked)*
- Adds `-ssaexport` and `-ssaexportphase` to `cmd/compile`, a new `cmd/compile/internal/ssaexport` package, a hook in `ssacompile.Compile`, a flush in `gc.Main`, and a standalone SMT-LIB2/Z3 verifier + test suite.
- **Pros:** Minimal, clean separation between compiler and provers; single canonical JSON works for Z3, Lean 4, and Isabelle/HOL; Z3 automatically proves functional properties and `pre-opt ≡ post-opt` equivalence in `go test`.
- **Cons:** Requires installing `z3` to execute the SMT verification tests (tests skip cleanly or report clearly if `z3` is absent, and we install `z3` in the dev environment).

### Approach 2: Canonical Generic SSA JSON Exporter + Go Reference Interpreter
- Same compiler exporter, paired with a Go interpreter executing the exported JSON on concrete inputs and comparing against native execution.
- **Pros:** Zero external solver dependencies; great for differential testing.
- **Cons:** Only tests concrete inputs rather than proving universal properties over all bitvector/memory inputs.

### Approach 3: Direct Proof-Assistant Emitter Inside `cmd/compile`
- Emit `.lean` or `.thy` directly from an SSA pass.
- **Pros:** No intermediate JSON layer.
- **Cons:** Couples `cmd/compile` to one prover's syntax and version; cannot serve Lean, Isabelle, and Z3 from one export.

**Decision:** Pick **Approach 1**—it delivers the smallest, cleanest compiler change while proving real semantic properties end-to-end with Z3.

---

## 5. Detailed Design

### 5.1 Compiler Flags (`src/cmd/compile/internal/base/flag.go`)
Add two compiler flags:
- `-ssaexport=<path>`: Enables Generic SSA export.
  - If `<path>` ends with `/` (or is an existing directory), writes `<path>/<sanitized-pkgpath>.ssa.json` (where `/` and non-filename characters in `pkgpath` are replaced with `_`, e.g., `runtime.ssa.json`, `example_toy.ssa.json`). This allows `go build -gcflags=all=-ssaexport=/tmp/out/` to export every package including `runtime` without clobbering.
  - Otherwise writes directly to `<path>`.
- `-ssaexportphase=<list>`: Comma-separated list of SSA phase names to snapshot.
  - Default when `-ssaexport` is set and `-ssaexportphase` is empty *(builder call)*: **`decompose user,early fuse,pre-lower`**:
    1. **`decompose user`**: right after `decompose user`, before `opt`, `nilcheckelim`, `prove`, and `expand calls` — clean typed calls, user structs decomposed into SSA scalars where `CanSSA`, and all bounds/nil checks still intact.
    2. **`early fuse`**: right after Go's generic optimizer (`opt`, `generic cse`, `phiopt`, `nilcheckelim`, `prove`, `divisible`, `divmod`, `middle opt`, `known bits`, `early fuse`) and immediately *before* `expand calls` — shares the exact same `OpArg`/`MakeResult` calling convention as `decompose user`, making `decompose user ≡ early fuse` translation validation clean and exact.
    3. **`pre-lower`**: special alias for the exact state immediately *before* the `lower` pass runs in `ssacompile/compile.go` — captures `expand calls`, `mem2reg`, `sccp`, `dse`, `memcombine`, and `writebarrier` while still 100% Generic SSA.
  - Any exact pass name from `ssacompile.passes` (e.g. `start`, `decompose user`, `prove`, `expand calls`, `dse`, `writebarrier`) plus the alias `pre-lower` is accepted.

### 5.2 Pipeline Integration
1. **Snapshot hook (`src/cmd/compile/internal/ssacompile/compile.go`):**
   - When `ssaexport.Enabled()` is true:
     - If `"start"` is requested, snapshot `f` before the pass loop.
     - After each pass `p`, if `p.Name` is requested, snapshot `f`.
     - Immediately before `p.Name == "lower"`, if `"pre-lower"` is requested, snapshot `f`.
   - `ssaexport.RecordFunc(f, phaseName)` immediately deep-copies all needed data from `f` into immutable export structs (since subsequent passes mutate `f` in place) and stores them in a mutex-protected package collector.
   - `types.Type` pointers and `*obj.LSym` pointers are interned into the collector's type table and symbol table during `RecordFunc` (under the collector's mutex) and finalized at flush time.
2. **Final flush (`src/cmd/compile/internal/gc/main.go`):**
   - Right after `dumpdata()` and `base.Ctxt.NumberSyms()` (around line 401), call `ssaexport.Flush(base.Ctxt, base.Ctxt.Pkgpath)`.
   - At this point, all static data (`obj.LSym.P`) and relocations (`obj.LSym.R`) have been populated by `dumpdata()`.
   - `Flush` resolves referenced `obj.LSym` static data/relocations, sorts functions/types/globals deterministically, and writes the JSON file.

### 5.3 Comprehensive JSON Schema (`schema_version: 1`)

Top-level `PackageExport`:
```json
{
  "schema_version": 1,
  "pkg_path": "example/toy",
  "target": {
    "goos": "linux",
    "goarch": "amd64",
    "ptr_size": 8,
    "reg_size": 8,
    "big_endian": false
  },
  "types": [ ... ],
  "globals": [ ... ],
  "funcs": [ ... ]
}
```

#### Types (`TypeDesc`)
Interned by deterministic integer `id` (deduplicated per `*types.Type`, breaking recursive pointer/struct cycles via visited map):
- `id`: int
- `kind`: string (`bool`, `int8`, `uint8`, `int16`, `uint16`, `int32`, `uint32`, `int64`, `uint64`, `int`, `uint`, `uintptr`, `float32`, `float64`, `complex64`, `complex128`, `string`, `unsafe.Pointer`, `ptr`, `slice`, `array`, `struct`, `func`, `interface`, `map`, `chan`, `mem`, `void`, `flags`, `tuple`, `results`, `int128`, `simd`, etc.)
- `name`: string (`t.String()`, plus `sym_pkg` / `sym_name` for named types)
- `size`: int64 (bytes, from `t.Size()`)
- `align`: int64 (bytes, from `t.Alignment()`)
- Kind-specific fields:
  - `elem`: TypeID (for `ptr`, `slice`, `array`, `chan`, `map` value)
  - `key`: TypeID (for `map`)
  - `len`: int64 (for `array`)
  - `chan_dir`: string (`recv`, `send`, `both`)
  - `fields`: `[{name, pkg, type_id, offset, embedded}]` (for `struct`)
  - `tuple_elems`: `[TypeID, TypeID]` (for `tuple`)
  - `params`, `results`: `[{name, type_id}]` + `recv` + `variadic` (for `func`)
  - `methods`: `[{name, pkg, type_id}]` (for `interface`)

#### Globals / Static Data (`GlobalDesc`)
For every `*obj.LSym` referenced by any exported SSA `Value.Aux` (e.g., `Addr`, `OffPtr`, `StaticCall`, `StaticLECall`, string literals, `go:string.*`, type descriptors, global variables):
- `name`: string (`s.Name`)
- `abi`: string (`ABI0`, `ABIInternal`)
- `kind`: string (`text`, `rodata`, `data`, `noptrdata`, `bss`, `noptrbss`, etc. from `s.Type`)
- `size`: int64 (`s.Size`)
- `data_base64`: string (raw bytes `s.P` when non-empty and `kind != text`)
- `relocs`: `[{offset, size, type, add, sym}]` (from `s.R`, so static pointers/string headers/itab tables are exact)

#### Functions (`FuncExport`)
- `name`: string (linker symbol name, e.g. `example/toy.SafeAdd`)
- `go_name`: string (human-readable name)
- `type_id`: TypeID (signature)
- `pos`: `{file, line, col}`
- `params`: `[{name, type_id, offset, regs}]` (ordered parameters with stack offset and ABI register indices from `f.OwnAux.ABIInfo()` so downstream provers can connect both pre-`expand calls` `OpArg` and post-`expand calls` `ArgIntReg`/`ArgFloatReg` *(builder call)*)
- `results`: `[{name, type_id, offset, regs}]`
- `locals`: `[{name, type_id, offset, on_stack, param, result}]` (from `f.Names` / `f.OwnAux`)
- `phases`: ordered slice of `PhaseSnapshot` (one per exported phase)

#### Phase Snapshot (`PhaseSnapshot`)
- `phase`: string (e.g., `"decompose user"`, `"early fuse"`, `"pre-lower"`)
- `entry_block`: BlockID (`f.Entry.ID`)
- `blocks`: ordered list of `BlockDesc`:
  - `id`: int
  - `kind`: string (`b.Kind.String()`, e.g., `Plain`, `If`, `Ret`, `Exit`, `Defer`, `First`, `JumpTable`, etc.)
  - `likely`: int8 (`-1`, `0`, `+1`)
  - `preds`: `[{block_id, index}]` (order is semantically critical for `Phi`!)
  - `succs`: `[{block_id, index}]`
  - `controls`: `[ValueID]`
  - `aux_int`: int64 (if nonzero)
  - `aux`: `*AuxDesc` (if non-nil)
  - `pos`: `{file, line, col}`
  - `values`: ordered list of `ValueDesc`:
    - `id`: int
    - `op`: string (`v.Op.String()`)
    - `type_id`: TypeID
    - `aux_int`: int64 (always recorded when op uses `AuxInt` or nonzero)
    - `aux_float_bits`: uint64 (for `Const32F`/`Const64F` so NaN/Inf/-0.0 are bit-exact in JSON!)
    - `aux`: `*AuxDesc`
    - `args`: `[ValueID]` (exact order, including `Mem` edges)
    - `pos`: `{file, line, col}`

#### Typed `AuxDesc`
Explicitly handles every `CanBeAnSSAAux` type in `cmd/compile`:
- `lsym`: `{kind: "lsym", sym: s.Name}`
- `ir_name`: `{kind: "ir_name", name: n.Sym().Name, class: n.Class.String(), type_id, offset: n.FrameOffset()}`
- `type`: `{kind: "type", type_id}`
- `call`: `{kind: "call", fn: symName, reg_args, results, arg_types, result_types, is_spec: bool, spec_kind: string}` (from `*ssa.AuxCall`)
- `name_offset`: `{kind: "name_offset", name, offset}` (from `*ssa.AuxNameOffset`)
- `string`: `{kind: "string", str}` (from `ssa.StringAux`)
- `int64`: `{kind: "int64", int64}` (from `ssa.Int64Aux`)
- `panic_bounds_c`: `{kind: "panic_bounds_c", c}`
- `panic_bounds_cc`: `{kind: "panic_bounds_cc", c, d}`
- `fallback`: `{kind: "unknown", go_type: fmt.Sprintf("%T", aux), str: fmt.Sprint(aux)}` (never silently dropped)

### 5.4 Exporting Propositions (`spec` Markers)
To keep compiler changes minimal and require **zero Go grammar changes**:
- Recognize calls to functions whose package path is `"spec"` or ends with `"/spec"` with names:
  - `Requires(cond bool)`
  - `Ensures(cond bool)`
  - `Assert(cond bool)`
  - `Assume(cond bool)`
  - `Invariant(cond bool)`
- Because their bodies are empty (`func Requires(cond bool) {}`), in normal builds (`-ssaexport` not set) `cmd/compile` inlines them into nothing (zero runtime cost).
- When `-ssaexport` **is** set:
  1. `inline` (`src/cmd/compile/internal/inline/inl.go`) refuses to inline calls to recognized `spec.*` functions (gated on `base.Flag.SSAExport != ""`), so the `StaticCall` to `spec.Requires(cond)` survives intact into Generic SSA with `cond` as its argument `Value` and the exact `Mem` token at that program point.
  2. `ssaexport` tags those `AuxCall`s with `is_spec: true` and `spec_kind: "requires" | "ensures" | "assert" | "assume" | "invariant"`.
- **Expressing post-`defer` and relational (`old_*`) postconditions *(builder call)*:**
  - Inline `spec.Ensures(cond)` works directly inside any function body where the postcondition holds before `return`.
  - For post-`defer` properties (e.g., `DeferAdjust`) or relational pre/post-state properties (e.g., `Swap`), properties are written as normal Go proof-harness functions in the same package (e.g., `func VerifyDeferAdjust(x int64) { r := DeferAdjust(x); spec.Ensures(r == x+1) }` or `func VerifySwap(xs []int64, i, j int) { spec.Requires(...); oldI, oldJ := xs[i], xs[j]; Swap(xs, i, j); spec.Ensures(xs[i] == oldJ && xs[j] == oldI) }`). Because `smtverify` inlines same-package calls, the entire property stays 100% in standard Go compiled by `cmd/compile`, with no special `spec.Old` compiler magic needed!

### 5.5 Standalone SMT-LIB2 / Z3 Verifier
Build a self-contained Go package under `src/cmd/compile/internal/ssaexport/smtverify` (so `go test cmd/compile/internal/ssaexport/...` runs cleanly with the built toolchain):
- Operates purely on `PackageExport` JSON (zero dependency on `cmd/compile/internal/ssa` internals).
- Translates a `PhaseSnapshot` into **SMT-LIB2**:
  - Fixed-width signed/unsigned integers → `(_ BitVec N)` (`bvadd`, `bvsub`, `bvmul`, `bvsdiv`, `bvudiv`, `bvsrem`, `bvurem`, `bvand`, `bvor`, `bvxor`, `bvshl`, `bvlshr`, `bvashr`, `bvslt`, `bvult`, `sign_extend`, `zero_extend`, `extract`, etc.).
  - Booleans → `Bool`.
  - Memory (`Mem`) → `(Array (_ BitVec 64) (_ BitVec 8))` (byte-addressed little-endian memory with typed multi-byte load/store helpers for 1/2/4/8-byte accesses, matching Go's exact `OffPtr` byte offsets and aliasing).
  - **Type-derived Go memory axioms *(builder call)*:** Automatically synthesized from `TypeDesc` for pointer and slice parameters:
    - Non-nil pointer parameters are aligned to `elemType.Align` and lie outside the function's own stack frame (`SP` region) and above a non-zero base (e.g. `>= 0x1000`, avoiding wraparound near 0 / `2^64`).
    - Slice parameters satisfy `0 <= len <= cap`, `ptr` aligned to `elemType.Align`, and `ptr + cap*elemSize` does not wrap 64-bit unsigned address space and is disjoint from the function's own stack frame.
  - **Same-package call inlining *(builder call)*:** `StaticCall` and `ClosureCall` (when the closure target symbol is statically known, as in `openDeferExit` calling `DeferAdjust.func1`) to functions present in the same `PackageExport` are inlined up to a configurable depth limit (default 4), threading arguments, return values, `Mem`, and panic reachability.
  - **Control flow & loops *(builder call)*:** v1 `smtverify` handles acyclic CFGs (path-condition SSA encoding with `ite` for `Phi` nodes and explicit `panic` reachability for `IsInBounds`, `IsSliceInBounds`, `NilCheck`, and `Exit` blocks). `cmd/compile` still preserves and exports `spec.Invariant` in the JSON for future loop-invariant verifiers, while v1 `smtverify` returns a clear unsupported-loop error if given a cyclic CFG.
  - Propositions:
    - `spec.Requires(c)` / `spec.Assume(c)` → path-guarded SMT assumptions.
    - `spec.Ensures(c)` / `spec.Assert(c)` → negated proof obligations (Z3 checks `unsat` = proved; `sat` = counterexample with concrete model).
    - Safety obligations (`IsInBounds`, `IsSliceInBounds`, `NilCheck`) → checked as proof obligations (no panic reachable under `Requires`).
  - **Translation validation mode *(builder call)*:** Compares two pre-`expand calls` snapshots of the same function (`decompose user` vs `early fuse`), binding identical symbolic inputs (`params`, initial `Mem`) and checking `unsat` for any divergence in return values, panic reachability, or caller-visible memory (all addresses outside the function's own `SP` stack frame).
- Invokes `z3 -smt2 -in` (checking `exec.LookPath("z3")`) and returns structured proof results (`Proved`, `Counterexample` with model, or `Unknown`).

### 5.6 Six End-to-End Toy Examples & Tests
All six examples are compiled with the newly built `cmd/compile -ssaexport=...` and verified via Z3 (with both **valid** properties expecting `Proved` and **intentionally buggy** variants expecting `Counterexample`):

1. **Bitvector & Two's-Complement Arithmetic (`SafeAdd`, `Clamp`, `AbsDiff` on `int32`/`uint32`):**
   - `SafeAdd(a, b int32) (int32, bool)`: proves overflow flag matches 64-bit widened sum range; buggy version misses negative overflow and Z3 finds a concrete `int32` counterexample.
   - `Clamp(x, lo, hi int32) int32`: under `spec.Requires(lo <= hi)`, proves `lo <= ret && ret <= hi`.
   - `AbsDiff(a, b int32) uint32`: proves `int32` edge case (`a = -2147483648, b = 2147483647`) does not lose magnitude when computed in `uint32`.
2. **Slice Indexing & Bounds Safety (`GetSafe`, `Swap`, `VerifySwap`):**
   - `GetSafe(xs []int64, i int) int64`: under `spec.Requires(0 <= i && i < len(xs))`, proves no `IsInBounds`/`NilCheck` panic is reachable.
   - `Swap(xs []int64, i, j int)` + `VerifySwap`: under `spec.Requires(0 <= i && i < len(xs) && 0 <= j && j < len(xs))`, proves panic-freedom and `xs[i] == oldJ && xs[j] == oldI` (even when `i == j`!).
3. **Structs, Pointers, & Aliasing (`Point.Shift`, `SwapPtrs`, `WriteDisjoint`):**
   - `Point{X, Y int64}` method `Shift(dx, dy int64)`: verifies `OffPtr` field offset serialization and memory update.
   - `SwapPtrs(p, q *int64)`: proves `spec.Requires(p != nil && q != nil)` suffices for swap; `WriteDisjoint(p, q *int64)` fails with counterexample `p == q` when non-aliasing is omitted, and proves when `spec.Requires(p != q)` is present.
4. **Control Flow & Lowered Go Features (`Max3`, `DeferAdjust` + `VerifyDeferAdjust`):**
   - `Max3(a, b, c int64) int64`: exercises multi-block `Phi` nodes and proves `ret >= a && ret >= b && ret >= c` and `ret == a || ret == b || ret == c`.
   - `DeferAdjust(x int64) (r int64)` with `defer func() { r += 1 }()`, checked via `VerifyDeferAdjust`: proves `r == x + 1` directly from the compiler's lowered `openDeferExit` SSA + same-package closure inlining, without hand-modeling `defer` in the verifier.
5. **Translation Validation (`decompose user ≡ early fuse`):**
   - Compiles functions where Go's generic optimizer (`opt`, `prove`, `cse`, `nilcheckelim`, `divmod`) eliminates bounds checks or simplifies arithmetic (e.g., `SumFirstTwo(xs []int64)` guarded by `len(xs) >= 2`, and bit-twiddling/strength-reduction identities) and uses Z3 to prove that the `decompose user` snapshot and `early fuse` snapshot are semantically equivalent on all inputs.
6. **Runtime Package Export Smoke Test:**
   - Compiles Go's real `runtime` package with `-ssaexport=...` and verifies:
     - Exporter succeeds with zero panics and valid JSON,
     - Key runtime functions (`runtime.growslice`, `runtime.panicIndex`, etc.) are present with valid blocks/values/types/globals,
     - Zero `"unknown"` `Aux` kinds or unresolved type IDs.

## 6. What's Left to the Builder
- Exact Go struct/JSON field naming conventions and helper factoring inside `cmd/compile/internal/ssaexport`.
- Exact set of Generic SSA ops implemented in the v1 `smtverify` translator (must cover every op emitted by examples 1–5 and return clear unsupported-op errors for anything outside v1 scope, e.g., floats/SIMD/indirect calls).
- Whether `spec` marker calls are also suppressed from dead-call elimination if any pass ever tries to remove calls to empty functions (verify empirically with `cmd/compile` and add a guard if needed).
- Installing `z3` via `sudo apt-get install -y z3` in the dev environment during implementation/testing.
