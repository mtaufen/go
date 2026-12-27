# Design: Comprehensive Generic SSA Exporter (`-ssaexport`) & SMT Verification

## 1. Intent & Why

Formal verification tools for Go typically hand-encode an interpreter for the Go language specification inside a proof assistant (Lean 4, Isabelle/HOL, Coq, or an SMT solver). That creates a large, drifting semantic gap between what is proved and what `cmd/compile` and `src/runtime` actually execute.

This project adds a minimal, comprehensive, proof-assistant-agnostic **Generic SSA JSON exporter** directly to `cmd/compile`, paired with a **standalone SMT-LIB2 / Z3 verifier** tested on six progressive Go verification examples plus concurrency and `runtime` export smoke tests. By tapping `cmd/compile` after surface-language lowering (`types2` → `ir` → `escape` → `walk` → `ssagen`) and before architecture lowering (`lower`), both user packages and `src/runtime` packages export their exact compiler-lowered Generic SSA, type layouts, escape metadata, and static data in one canonical schema. Propositions are stated directly in the prover (not via Go syntax or compiler markers), hooked onto exported function symbols, named parameters, return values, and initial/final memory.

## 2. Goals, Non-Goals, and Anti-Goals

### Goals
- **Minimal compiler footprint:** Keep `cmd/compile` completely free of Lean/Isabelle/Z3 dependencies and free of any `spec` marker / `inline` hacks; add only a structured export pass and flag wiring.
- **Comprehensive Generic SSA fidelity:** Serialize every detail needed to reconstruct exact operational semantics of Generic SSA: target/ABI parameters, full type table (sizes, alignments, struct field offsets, composite layouts), static globals/rodata/relocations, escape-analysis metadata (`escapes` / `on_stack`), ABI register/stack parameter info, all `ssa.Func` blocks/values/edges/ops/types/positions, and every concrete `ssa.Aux` type.
- **Multi-phase snapshots:** Support exporting **`decompose user`** (pre-opt, pre-`expand calls`), **`early fuse`** (post-generic-opt, pre-`expand calls`), and **`pre-lower`** (post-`expand calls`, `dse`, `memcombine`, `writebarrier`, still 100% Generic SSA), enabling both ergonomic proofs and `decompose user ≡ early fuse` translation validation.
- **Multi-package, concurrency, & `runtime` support:** Work cleanly via both `go tool compile` (single package) and `go build -gcflags=all=...` (multiple packages including `runtime`, concurrent code with `go`/channels/`sync/atomic`, and `-race` builds).
- **End-to-end validation:** Prove (and test counterexamples for) concrete Go toy programs directly from the exported JSON using an external SMT-LIB2 / Z3 verifier.

### Non-Goals
- Building Lean 4 or Isabelle/HOL backends in this milestone (the JSON schema is designed to support them cleanly later).
- Implementing multi-goroutine concurrency/interleaving verification or garbage-collector verification in the v1 Z3 verifier (concurrency constructs and atomic ops are exported faithfully in JSON and verified by smoke tests; v1 `smtverify` focuses on sequential/acyclic proofs and translation validation).
- Verifying post-`lower` architecture-specific code generation, register allocation, or assembly.

### Anti-Goals
- **No silent semantic drops:** Unknown `Aux` types, unsupported `types.Type` kinds, or unrecognized ops must never be silently omitted; they must serialize explicitly with their kind/string representation.
- **No behavioral change when disabled:** When `-ssaexport` is not passed, compilation output and performance must be unaffected.
- **No edits required to verified Go code:** Unmodified Go packages can be exported and verified without importing any special specification package.

## 3. Constraints
- **Go compiler architecture:** `ssacompile.Compile` runs concurrently across `-c` worker goroutines (`src/cmd/compile/internal/gc/compile.go`). Snapshot collection must be goroutine-safe and emit deterministically sorted output (functions sorted by linker symbol name, types/globals deterministically ordered).
- **Standard library purity:** `cmd/compile` uses only Go standard library packages (plus `cmd/...` internal packages). JSON encoding uses `encoding/json`.
- **No public Go language or stdlib API changes:** Keep the exporter and SMT verifier internal to `cmd/compile/internal/ssaexport`.

## 4. Approaches Considered

### Approach 1: Canonical Generic SSA JSON Exporter (`-ssaexport`) + Standalone SMT-LIB2/Z3 Verifier *(Picked)*
- Adds `-ssaexport` and `-ssaexportphase` to `cmd/compile`, a new `cmd/compile/internal/ssaexport` package, a hook in `ssacompile.Compile`, a flush in `gc.Main`, and a standalone SMT-LIB2/Z3 verifier + test suite where propositions are written directly in the verifier against exported function symbols/params/returns/memory.
- **Pros:** Smallest possible compiler diff (no `inline` or grammar changes); single canonical JSON works for Z3, Lean 4, and Isabelle/HOL; Z3 automatically proves functional properties, panic-freedom, and `decompose user ≡ early fuse` equivalence in `go test`.
- **Cons:** Requires `z3` installed to run the SMT proof tests (tests skip cleanly if `z3` is unavailable; we install `z3` in the dev environment).

### Approach 2: Canonical Generic SSA JSON Exporter + Go Reference Interpreter
- Same compiler exporter, paired with a Go interpreter executing the exported JSON on concrete inputs and comparing against native execution.
- **Pros:** Zero external solver dependencies.
- **Cons:** Only tests concrete inputs rather than proving universal properties over all bitvector/memory inputs.

### Approach 3: Direct Proof-Assistant Emitter Inside `cmd/compile`
- Emit `.lean` or `.thy` directly from an SSA pass.
- **Pros:** No intermediate JSON layer.
- **Cons:** Couples `cmd/compile` to one prover's syntax/version and cannot serve Lean, Isabelle, and Z3 from one export.

**Decision:** Pick **Approach 1**—it keeps `cmd/compile` minimal and proof-assistant-agnostic while validating the exported semantics end-to-end with Z3.

---

## 5. Detailed Design

### 5.1 Compiler Flags (`src/cmd/compile/internal/base/flag.go`)
Add two compiler flags:
- `-ssaexport=<path>`: Enables Generic SSA export.
  - If `<path>` ends with `/` (or is an existing directory), writes `<path>/<sanitized-pkgpath>.ssa.json` (where `/` and non-filename characters in `pkgpath` are replaced with `_`, e.g., `runtime.ssa.json`, `example_toy.ssa.json`). This allows `go build -gcflags=all=-ssaexport=/tmp/out/` to export every package including `runtime` without clobbering.
  - Otherwise writes directly to `<path>`.
- `-ssaexportphase=<list>`: Comma-separated list of SSA phase names to snapshot.
  - Default when `-ssaexport` is set and `-ssaexportphase` is empty: **`decompose user,early fuse,pre-lower`**:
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
   - Right after `dumpdata()` and `base.Ctxt.NumberSyms()`, call `ssaexport.Flush(base.Ctxt, base.Ctxt.Pkgpath)`.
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
- `params`: `[{name, type_id, offset, regs}]` (ordered parameters with stack offset and ABI register indices from `f.OwnAux.ABIInfo()`)
- `results`: `[{name, type_id, offset, regs}]`
- `locals`: `[{name, type_id, offset, on_stack, escapes, param, result}]` (`escapes` from `ir.Name.Esc()`, allowing provers to immediately distinguish goroutine-private stack slots from shared heap memory)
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
    - `aux_int`: int64
    - `aux_float_bits`: uint64 (for `Const32F`/`Const64F` so NaN/Inf/-0.0 are bit-exact in JSON)
    - `aux`: `*AuxDesc`
    - `args`: `[ValueID]` (exact order, including `Mem` edges)
    - `pos`: `{file, line, col}`

#### Typed `AuxDesc`
Explicitly handles every `CanBeAnSSAAux` type in `cmd/compile`:
- `lsym`: `{kind: "lsym", sym: s.Name}`
- `ir_name`: `{kind: "ir_name", name: n.Sym().Name, class: n.Class.String(), type_id, offset: n.FrameOffset(), escapes: bool}`
- `type`: `{kind: "type", type_id}`
- `call`: `{kind: "call", fn: symName, reg_args, results, arg_types, result_types}` (from `*ssa.AuxCall`)
- `name_offset`: `{kind: "name_offset", name, offset}` (from `*ssa.AuxNameOffset`)
- `string`: `{kind: "string", str}` (from `ssa.StringAux`)
- `int64`: `{kind: "int64", int64}` (from `ssa.Int64Aux`)
- `panic_bounds_c`: `{kind: "panic_bounds_c", c}`
- `panic_bounds_cc`: `{kind: "panic_bounds_cc", c, d}`
- `fallback`: `{kind: "unknown", go_type: fmt.Sprintf("%T", aux), str: fmt.Sprint(aux)}` (never silently dropped)

### 5.4 Prover-Side TCB & Effective Memory Model Boundary
Everything above is exported directly from `cmd/compile`. What remains in the prover's Trusted Computing Base (TCB) is small and fixed:
1. **Generic SSA op semantics:** One-time formalization of `genericOps.go` (including Go's over-width shift rules, signed `MinInt / -1` wrapping, `IsInBounds`/`IsSliceInBounds`, `NilCheck`, `Move`/`Zero`, floats).
2. **Memory & allocation axioms:** Address-space separation (stack `SP`, globals `SB`, heap, nil guard page), alignment/non-wraparound of well-typed pointers/slices, and axiomatized heap allocation (`runtime.newobject`/`makeslice`/`mallocgc`).
3. **Concurrency & Go's effective memory model (DRF-SC):** The compiler already provides escape analysis (`escapes: false` ⇒ goroutine-private), exact multi-word tearing granularity, exact compiler-side memory reorderings (in post-opt snapshots), explicit `Atomic*` ops, and (under `-race`) explicit `raceread`/`racewrite`/`raceacquire`/`racerelease` edges. Because Go's `sync/atomic` is sequentially consistent and Go is DRF-SC, a concurrent prover only needs SC interleaving + a data-race check rather than hardware TSO/ARMv8 weak memory models.
4. **Tiny assembly/OS boundary:** `memmove`/`memclr`/`memequal`, `GetG`/`morestack`/scheduler transitions, syscalls, and nondeterministic runtime primitives (map iteration order, `select` choice).
5. **Post-`lower` backend:** Architecture lowering (`_gen/<ARCH>.rules`), `regalloc`, `stackalloc`, and assembler.

### 5.5 Standalone SMT-LIB2 / Z3 Verifier
Build a self-contained Go package under `src/cmd/compile/internal/ssaexport/smtverify` (so `go test cmd/compile/internal/ssaexport/...` runs cleanly with the built toolchain):
- Operates purely on `PackageExport` JSON (zero dependency on `cmd/compile/internal/ssa` internals).
- **Direct prover-side contract API:** Callers specify preconditions, postconditions, and panic-freedom obligations directly in Go/SMT against an exported function symbol—referencing its named parameters (`Param("a")`, `SlicePtr("xs")`, `SliceLen("xs")`, `SliceCap("xs")`), return values (`Result(0)`, `Result(1)`), initial memory (`InitMem`), final memory (`FinalMem`), and panic reachability (`Panicked`).
- Translates a `PhaseSnapshot` into **SMT-LIB2**:
  - Fixed-width signed/unsigned integers → `(_ BitVec N)` (`bvadd`, `bvsub`, `bvmul`, `bvsdiv`, `bvudiv`, `bvsrem`, `bvurem`, `bvand`, `bvor`, `bvxor`, Go-exact over-width shifts, `bvslt`, `bvult`, `sign_extend`, `zero_extend`, `extract`, etc.).
  - Booleans → `Bool`.
  - Memory (`Mem`) → `(Array (_ BitVec 64) (_ BitVec 8))` (byte-addressed little-endian memory with typed multi-byte load/store helpers for 1/2/4/8-byte accesses, matching Go's exact `OffPtr` byte offsets and aliasing).
  - **Type-derived Go memory axioms:** Automatically synthesized from `TypeDesc` for pointer and slice parameters (alignment to `elemType.Align`, `0 <= len <= cap`, non-wraparound of `ptr + cap*elemSize`, non-zero base `>= 0x1000`, disjointness from the function's own `SP` stack frame).
  - **Same-package call inlining:** `StaticLECall`/`StaticCall` and statically resolved `ClosureLECall`/`ClosureCall` (as in `openDeferExit` calling `DeferAdjust.func1`) to functions present in the same `PackageExport` are inlined up to a configurable depth limit (default 4), threading arguments, return values, `Mem`, and panic reachability.
  - **Control flow:** v1 handles acyclic CFGs (path-condition SSA encoding with `ite` for `Phi` nodes and explicit `panic` reachability for `IsInBounds`, `IsSliceInBounds`, `NilCheck`, and `Exit` blocks; returns a clear unsupported-loop error on cyclic CFGs).
  - **Translation validation mode:** Compares `decompose user` vs `early fuse` snapshots of the same function from identical symbolic inputs (`params`, `InitMem`) and checks `unsat` for any divergence in return values, panic reachability, or caller-visible memory (addresses outside the function's own `SP` stack frame).
- Invokes `z3 -smt2 -in` (checking `exec.LookPath("z3")`) and returns structured proof results (`Proved`, `Counterexample` with model, or `Unknown`).

### 5.6 End-to-End Toy Examples & Smoke Tests
All examples are compiled with the newly built `cmd/compile -ssaexport=...` from unmodified Go source and verified via Z3 (with both **valid** properties expecting `Proved` and **intentionally buggy** variants expecting `Counterexample`):

1. **Bitvector & Two's-Complement Arithmetic (`SafeAdd`, `Clamp`, `AbsDiff` on `int32`/`uint32`):**
   - `SafeAdd(a, b int32) (int32, bool)`: proves overflow flag matches 64-bit widened sum range; buggy version misses negative overflow and Z3 produces a concrete `int32` counterexample.
   - `Clamp(x, lo, hi int32) int32`: under `lo <= hi`, proves `lo <= ret && ret <= hi`.
   - `AbsDiff(a, b int32) uint32`: proves `int32` edge case (`MinInt32`, `MaxInt32`) does not lose magnitude.
2. **Slice Indexing & Bounds Safety (`GetSafe`, `Swap`):**
   - `GetSafe(xs []int64, i int) int64`: under `0 <= i < len(xs)`, proves no `IsInBounds`/`NilCheck` panic is reachable and `ret == InitMem[ptr + 8*i]`.
   - `Swap(xs []int64, i, j int)`: under `0 <= i < len(xs) && 0 <= j < len(xs)`, proves panic-freedom and `FinalMem[ptr + 8*i] == InitMem[ptr + 8*j] && FinalMem[ptr + 8*j] == InitMem[ptr + 8*i]` (including `i == j`).
3. **Structs, Pointers, & Aliasing (`Point.Shift`, `SwapPtrs`, `WriteDisjoint`):**
   - `Point{X, Y int64}` method `Shift(dx, dy int64)`: verifies `OffPtr` field offset serialization and exact memory update.
   - `SwapPtrs(p, q *int64)`: proves `p != nil && q != nil` suffices for swap; `WriteDisjoint(p, q *int64)` fails with counterexample `p == q` when non-aliasing is omitted, and proves when `p != q` is assumed.
4. **Control Flow & Lowered Go Features (`Max3`, `DeferAdjust`):**
   - `Max3(a, b, c int64) int64`: exercises multi-block `Phi` nodes and proves `ret >= a && ret >= b && ret >= c` and `ret == a || ret == b || ret == c`.
   - `DeferAdjust(x int64) (r int64)` with `defer func() { r += 1 }()`: proves `ret == x + 1` directly from the compiler's lowered `openDeferExit` SSA + same-package closure inlining, without hand-modeling `defer` in the verifier.
5. **Translation Validation (`decompose user ≡ early fuse`):**
   - Compiles functions where Go's generic optimizer (`opt`, `prove`, `cse`, `nilcheckelim`, `divmod`) eliminates bounds checks or simplifies arithmetic (e.g., `SumFirstTwo(xs []int64)` guarded by `len(xs) >= 2`, and bit-twiddling/strength-reduction identities) and proves via Z3 that `decompose user` and `early fuse` are semantically equivalent on all inputs.
6. **Runtime & Concurrency Export Smoke Tests:**
   - **Concurrency smoke test:** Compiles a Go package using `go`, channels, `select`, and `sync/atomic` (both normal and `-race`) with `-ssaexport` and verifies valid JSON with `Atomic*` ops, `runtime.newproc`/`chansend1`/`chanrecv1` calls, `escapes` flags on locals, and zero `"unknown"` `Aux` kinds.
   - **Runtime package smoke test:** Compiles Go's real `runtime` package with `-ssaexport` and verifies zero panics, valid JSON, presence of key runtime functions (`runtime.growslice`, `runtime.panicIndex`, etc.), valid type/global tables, and zero `"unknown"` `Aux` kinds or unresolved type IDs.

## 6. What's Left to the Builder
- Exact Go struct/JSON field naming conventions and helper factoring inside `cmd/compile/internal/ssaexport`.
- Exact set of Generic SSA ops implemented in the v1 `smtverify` translator (must cover every op emitted by Examples 1–5 and return clear unsupported-op errors for anything outside v1 scope).
- Installing `z3` via `sudo apt-get install -y z3` in the dev environment during implementation/testing.
