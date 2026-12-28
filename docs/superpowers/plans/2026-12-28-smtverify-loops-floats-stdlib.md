# `smtverify` Expansion (Loops, Floats, Stack Results, & Stdlib) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Expand `cmd/compile/internal/ssaexport/smtverify` with sound bounded loop unrolling, IEEE-754 floating-point support, stack-returned results (`PPARAMOUT`), `math/bits` intrinsics + `rodata` initialization, and a real stdlib verification suite (`math/bits`, `slices.Index`, `slices.BinarySearch`, floats, and stack-return translation validation).

**Architecture:** All changes live cleanly inside `src/cmd/compile/internal/ssaexport/smtverify/` (zero changes to `cmd/compile` or the `ssaexport` JSON schema). A pure CFG-to-DAG unroller (`unroll.go`) rewrites natural loops into bounded acyclic clones with an explicit `UnrollExceeded` terminal block before `encode.go` runs. `float.go` adds Z3 `FloatingPoint` (`Float32`/`Float64`) encoding, `encode.go` adds `PPARAMOUT` stack-result loading, `math/bits` intrinsics, and `rodata` static-table initialization, and `stdlib_test.go` verifies unmodified Go stdlib functions end-to-end.

**Tech Stack:** Go (`cmd/compile/internal/ssaexport/smtverify`), existing built `bin/go` + `cmd/compile -ssaexport`, Z3 (`z3 -smt2 -in`).

**Spec:** [docs/superpowers/specs/2026-12-28-smtverify-loops-floats-stdlib-design.md](file:///home/antigravity/mtaufen/go/docs/superpowers/specs/2026-12-28-smtverify-loops-floats-stdlib-design.md)

## Global Constraints

- Zero changes to `cmd/compile` flags, passes, or `ssaexport` JSON schema (`schema.go`/`export.go` remain untouched unless a real bug is uncovered).
- `smtverify` continues to depend only on `ssaexport` JSON types and Go stdlib (zero imports of `cmd/compile/internal/ssa`, `ir`, or `types`).
- Soundness first: loop unrolling must track `UnrollExceeded` and default-check that it is unreachable (`AllowUnrollExceeded: false`); floats must use exact Z3 IEEE-754 `FloatingPoint` sorts.
- Run all tests via `cd /home/antigravity/mtaufen/go/src && ../bin/go test -v -count=1 -timeout=5m cmd/compile/internal/ssaexport/...`.

## Review Focus

- **Silent loop truncation:** If `MaxLoopUnroll` is too small for the precondition (e.g., `len(xs) <= 8` with `MaxLoopUnroll: 4`), `VerifyContract` MUST return `Counterexample` (via `UnrollExceeded`), never `Proved`. (Pinned in Task 1.)
- **`Const32F` binary64-to-binary32 conversion:** `AuxFloatBits` for `Const32F` stores IEEE-754 binary64 bits (`math.Float64bits(float64(float32(c)))`), not `Float32bits`; converting incorrectly corrupts every `float32` constant. (Pinned in Task 2.)
- **IEEE-754 NaN comparison semantics:** `NaN == NaN` is false and `NaN != NaN` is true; `FloatClamp` without `!IsNaN(x)` MUST produce a `NaN` counterexample. (Pinned in Task 2.)
- **Stack-returned results in `VerifyTranslation`:** Functions with stack-allocated `PPARAMOUT` results must compare the actual loaded result values (not skip them because they live inside the `SP` stack frame). (Pinned in Task 3.)
- **Static `rodata` lookup tables in `math/bits`:** Functions like `bits.OnesCount64` or `bits.LeadingZeros64` may reference `math/bits.pop8tab` / `len8tab` in `GlobalDesc.DataBase64`; `InitMem` must initialize referenced `rodata` bytes so table loads return exact values instead of unconstrained symbolic bytes. (Pinned in Task 4.)

---

### Task 1: Sound Bounded Loop Unrolling (`unroll.go`)

**Files:**
- Create: `src/cmd/compile/internal/ssaexport/smtverify/unroll.go`
- Modify: `src/cmd/compile/internal/ssaexport/smtverify/encode.go`
- Test: `src/cmd/compile/internal/ssaexport/smtverify/unroll_test.go`

**Interfaces:**
- Consumes: `*ssaexport.FuncExport`
- Produces:
  - `unrollLoops(fn *ssaexport.FuncExport, maxUnroll int) (*ssaexport.FuncExport, error)` — pure CFG-to-DAG natural-loop unroller emitting synthetic `kind: "UnrollExceeded"` terminal blocks for exceeded back-edges.
  - `Contract.MaxLoopUnroll int`, `Contract.AllowUnrollExceeded bool`
  - `VerifyOptions{MaxLoopUnroll int, AllowUnrollExceeded bool}`
  - `VerifyTranslationWithOptions(pkgA, pkgB *ssaexport.PackageExport, funcName string, opts VerifyOptions) (Result, error)`

- [ ] **Step 1: Write `unroll_test.go` with unit + end-to-end loop tests**

Test cases:
- `TestUnrollSimpleLoopComplete`: compiles a looping `SumSlice(xs []int64) int64`, verifies under `len(xs) <= 4` with `MaxLoopUnroll: 5` → `Proved` (and exact sum matches `xs[0]+...`).
- `TestUnrollBoundTooSmall_Counterexample`: same `SumSlice` under `len(xs) <= 4` with `MaxLoopUnroll: 2` (`AllowUnrollExceeded: false`) → `Counterexample` (pins that loop truncation is never silent!).
- `TestUnrollDisabledRejectsCycle`: `MaxLoopUnroll: 0` on `SumSlice` → error containing `"cyclic CFG"`.

- [ ] **Step 2: Implement `unroll.go` and hook `UnrollExceeded` into `encode.go`**

In `unroll.go`:
- Compute reachability and dominator sets (`dom[b]`) over `fn.Blocks`.
- Identify natural loops via back-edges `u -> h` where `h ∈ dom[u]`; group all back-edges sharing header `h` into one loop body (reverse-DFS from all `u` stopping at `h`), handling innermost-first for nested loops.
- Unroll each natural loop `maxUnroll` times: clone body blocks and value IDs cleanly with fresh unique IDs, wire iteration `0` header `Phi`s to pre-header preds only, iteration `i > 0` header `Phi`s to iteration `i-1` back-edges, exit edges into post-loop exit blocks (rewiring exit-block `Phi`s to cover all exiting iterations), and iteration `maxUnroll-1` back-edges into a new `BlockDesc{Kind: "UnrollExceeded"}`.
- In `encode.go`: recognize `kind == "UnrollExceeded"` as a terminal block contributing to `unrollExceededCond`; in `VerifyContract`, require `(not unrollExceeded)` when `!c.AllowUnrollExceeded`; add `VerifyTranslationWithOptions`.

- [ ] **Step 3: Run tests and verify PASS**

Run:
```bash
cd /home/antigravity/mtaufen/go/src && ../bin/go test -v -count=1 cmd/compile/internal/ssaexport/smtverify
```
Expected: All existing tests + new `unroll_test.go` tests PASS.

- [ ] **Step 4: Commit Task 1**

```bash
git add src/cmd/compile/internal/ssaexport/smtverify/unroll.go src/cmd/compile/internal/ssaexport/smtverify/encode.go src/cmd/compile/internal/ssaexport/smtverify/unroll_test.go
git commit -m "cmd/compile/internal/ssaexport/smtverify: add sound bounded loop unrolling"
```

---

### Task 2: IEEE-754 Floating-Point Encoding (`float.go`)

**Files:**
- Create: `src/cmd/compile/internal/ssaexport/smtverify/float.go`
- Modify: `src/cmd/compile/internal/ssaexport/smtverify/encode.go`
- Test: `src/cmd/compile/internal/ssaexport/smtverify/float_test.go`

**Interfaces:**
- Consumes: `ssaexport.ValueDesc.AuxFloatBits`, `ssaexport.TypeDesc` (`float32`/`float64`).
- Produces: Exact Z3 `Float32`/`Float64` `valRep` support (`isFloat bool`, `floatBits int`), `Const32F`/`Const64F`, float arithmetic, IEEE-754 comparisons, `Sqrt`/`Abs`/`Copysign`, int↔float & float32↔float64 conversions, `ArgFloatReg` parameter binding, and float `Load`/`Store` via `to_fp`/`fp.to_ieee_bv`.

- [ ] **Step 1: Write `float_test.go`**

Test cases (compiled with `bin/go tool compile -ssaexport`):
- `TestFloat32ConstExact`: verifies `float32(1.5)` and `float32(-0.25)` `Const32F` decode accurately from binary64 `AuxFloatBits` (`Proved`).
- `TestFloatClampNaN`: `FloatClamp(x, lo, hi float64) float64` under `lo <= hi && !IsNaN(lo) && !IsNaN(hi)`:
  - without `!IsNaN(x)` → `Counterexample` (NaN violates `lo <= ret && ret <= hi`!),
  - with `!IsNaN(x)` → `Proved`.
- `TestFloatAbsAndNegZero`: verifies `Abs(-0.0)` / `FloatAbs(x)` is non-negative (`fp.geq ret +0.0`) when `!IsNaN(x)` (`Proved`), and `FloatAdd32` / `Cvt32Fto64F` round-trip (`Proved`).

- [ ] **Step 2: Implement `float.go` and integrate into `encode.go`**

- Extend `valRep` with `isFloat bool` (`width == 32` ⇒ `Float32`, `width == 64` ⇒ `Float64`).
- Implement `fpConst32(auxFloatBits uint64) string` (converts binary64 `auxFloatBits` → `float32` → `math.Float32bits` → `((_ to_fp 8 24) #x...)`) and `fpConst64(auxFloatBits uint64) string` (`((_ to_fp 11 53) #x...)`).
- Wire `ArgFloatReg`, float `Load`/`Store` (`to_fp` / `fp.to_ieee_bv`), `Phi`/`CondSelect` on floats, and all Generic SSA float ops (`Add*F`, `Sub*F`, `Mul*F`, `Div*F`, `Neg*F`, `Sqrt*`, `Abs`, `Copysign`, `Eq*F`, `Neq*F`, `Less*F`, `Leq*F`, `Greater*F`, `Geq*F`, `Cvt*F*`, `Trunc`/`Floor`/`Ceil`/`RoundToEven`).

- [ ] **Step 3: Run tests and verify PASS**

Run:
```bash
cd /home/antigravity/mtaufen/go/src && ../bin/go test -v -count=1 cmd/compile/internal/ssaexport/smtverify
```
Expected: All tests PASS.

- [ ] **Step 4: Commit Task 2**

```bash
git add src/cmd/compile/internal/ssaexport/smtverify/float.go src/cmd/compile/internal/ssaexport/smtverify/encode.go src/cmd/compile/internal/ssaexport/smtverify/float_test.go
git commit -m "cmd/compile/internal/ssaexport/smtverify: add IEEE-754 floating-point support"
```

---

### Task 3: Stack-Returned Results (`PPARAMOUT`)

**Files:**
- Modify: `src/cmd/compile/internal/ssaexport/smtverify/encode.go`
- Test: `src/cmd/compile/internal/ssaexport/smtverify/stackret_test.go`

**Interfaces:**
- Consumes: `FuncExport.Results` (`ABIParamDesc.Offset`, `Regs`, `TypeID`), `retMem`, `sp_base`.
- Produces: Full support for functions returning values via stack slots (`len(r.Regs) == 0`) in both `VerifyContract` and `VerifyTranslation`.

- [ ] **Step 1: Write `stackret_test.go`**

Test cases (compiled with `bin/go tool compile -ssaexport`):
- `TestStackReturnedScalars`: function returning 10 `int64` values (exceeds amd64's 9 integer ABI return registers, forcing at least the 10th return value onto the stack `PPARAMOUT`) → proves exact values of all 10 results (`Proved`) and catches a wrong 10th result (`Counterexample`).
- `TestStackReturnedTranslationValidation`: `VerifyTranslation` (`decompose builtin` vs `pre-writebarrier`) on the 10-return-value function → `Proved`, and mutating the 10th return value between two versions → `Counterexample` (pins that stack-returned results are actually compared!).

- [ ] **Step 2: Implement `PPARAMOUT` result loading in `encode.go`**

- In `encodeFunc`'s `BlockRet` handling:
  - Map register-allocated `fn.Results` entries (`len(r.Regs) > 0`) to `MakeResult` non-mem values in order.
  - For each stack-allocated `fn.Results` entry (`len(r.Regs) == 0`), load its value from `retMem` at `(bvadd spBase #x<r.Offset>)` using the type's width/kind (`bool`, integer, pointer, `float32`/`float64`, or slice `(ptr, len, cap)` at `+0/+8/+16`).
  - Keep the explicit error only if a stack-returned result has an unsupported composite type (e.g., arbitrary large struct not yet decomposed).
  - Note: in `encode_test.go`, update `TestStackReturnedResultsRejected` if it tested a scalar stack return (or adjust it to test an unsupported composite stack return / missing offset so existing tests stay green and meaningful).

- [ ] **Step 3: Run tests and verify PASS**

Run:
```bash
cd /home/antigravity/mtaufen/go/src && ../bin/go test -v -count=1 cmd/compile/internal/ssaexport/smtverify
```
Expected: All tests PASS.

- [ ] **Step 4: Commit Task 3**

```bash
git add src/cmd/compile/internal/ssaexport/smtverify/encode.go src/cmd/compile/internal/ssaexport/smtverify/encode_test.go src/cmd/compile/internal/ssaexport/smtverify/stackret_test.go
git commit -m "cmd/compile/internal/ssaexport/smtverify: support stack-returned PPARAMOUT results"
```

---

### Task 4: Bit-Manipulation Intrinsics, `rodata` Initialization, & Real Stdlib Suite (`math/bits`, `slices`)

**Files:**
- Modify: `src/cmd/compile/internal/ssaexport/smtverify/encode.go`
- Create: `src/cmd/compile/internal/ssaexport/smtverify/stdlib_test.go`

**Interfaces:**
- Consumes: Real Go stdlib `src/math/bits` (exported directly via `bin/go build -gcflags=math/bits=-ssaexport=...`) and real generic `slices.Index` / `slices.BinarySearch` (instantiated on `[]int64` via a tiny temp wrapper package compiled with `bin/go build`).
- Produces: End-to-end Z3 verification and translation validation of real Go standard library functions.

- [ ] **Step 1: Add `math/bits` Generic SSA ops and `rodata` initialization in `encode.go`**

- Implement `Add64carry`, `Sub64borrow`, `Mul64uhilo`, `RotateLeft8/16/32/64`, `Bswap16/32/64`, `Ctz8/16/32/64`, `Ctz8/16/32/64NonZero`, `BitLen8/16/32/64`, `PopCount8/16/32/64`, `BitRev8/16/32/64`, `Mul64uover`, `Add32carry`/`Sub32borrow`/`Mul32uhilo` (as needed by `math/bits`).
- When a function references any `GlobalDesc` with `Kind == "rodata"` and non-empty `DataBase64`, assert its exact bytes in `init_mem` at `symAddr(global.Name) + offset` (so lookup tables like `len8tab`/`pop8tab` evaluate to their exact compiler-emitted constants!).

- [ ] **Step 2: Write `stdlib_test.go` verifying real `math/bits` and `slices` functions**

1. `TestVerifyStdlibMathBits`:
   - Exports real `math/bits` with `bin/go build -a -gcflags=math/bits=-ssaexport=<tmp>/bits.ssa.json math/bits`.
   - Proves:
     - `math/bits.Add64` (exact 65-bit sum + carryOut for `carry <= 1`),
     - `math/bits.Sub64` (exact 65-bit diff + borrowOut for `borrow <= 1`),
     - `math/bits.Mul64` (exact 128-bit product `(hi << 64) | lo == x * y`),
     - `math/bits.RotateLeft64` (exact bit rotation for `0 <= k < 64`),
     - `math/bits.ReverseBytes64` (exact byte-by-byte reversal),
     - `math/bits.LeadingZeros64` (exact leading zero count for all `uint64`),
     - `math/bits.OnesCount64` (exact 64-bit popcount sum).
2. `TestVerifyStdlibSlices`:
   - Compiles a tiny temp package calling `slices.Index([]int64, int64)` and `slices.BinarySearch([]int64, int64)` with `bin/go build -gcflags=all=-ssaexport=<tmp>/` (both default `pre-writebarrier` and `-ssaexportphase="decompose builtin"`).
   - Proves:
     - `slices.Index` (`len(xs) <= 6`, `MaxLoopUnroll: 7`): panic-free, `UnrollExceeded == false`, returns first matching index or `-1` if absent.
     - `slices.BinarySearch` (`len(xs) <= 8`, sorted `xs`, `MaxLoopUnroll: 5`): panic-free, `UnrollExceeded == false`, returns exact `(idx, found)` specification.
     - Translation validation (`decompose builtin ≡ pre-writebarrier`) on `slices.Index` and `slices.BinarySearch` with `VerifyTranslationWithOptions`.

- [ ] **Step 3: Run full `cmd/compile/internal/ssaexport/...` test suite**

Run:
```bash
cd /home/antigravity/mtaufen/go/src && ../bin/go test -v -count=1 -timeout=5m cmd/compile/internal/ssaexport/...
```
Expected: Every test in `ssaexport` and `smtverify` (including `math/bits`, `slices.Index`, `slices.BinarySearch`, floats, stack results, and translation validation) PASSES.

- [ ] **Step 4: Commit Task 4**

```bash
git add src/cmd/compile/internal/ssaexport/smtverify/encode.go src/cmd/compile/internal/ssaexport/smtverify/stdlib_test.go
git commit -m "cmd/compile/internal/ssaexport/smtverify: add math/bits intrinsics and real stdlib verification suite"
```
