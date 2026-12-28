# Design: Expanding `smtverify` to Bounded Loops, IEEE-754 Floats, Stack Results, & Real Stdlib

## 1. Intent & Why

Our initial `smtverify` prototype validated `-ssaexport` on acyclic integer/memory toy programs. Real Go standard library code (`math/bits`, `slices`, `math`) immediately exercises four capabilities that v1 rejected:
1. **Loops** (e.g., `slices.Index`, `slices.BinarySearch`),
2. **IEEE-754 floating-point arithmetic** (`float32`/`float64`, NaN, `-0.0`, infinities, conversions),
3. **Stack-returned results** (`PPARAMOUT` when return values exceed ABI registers or don't fit in registers), and
4. **Bit-manipulation / carry / widening intrinsics** (`Add64carry`, `Sub64borrow`, `Mul64uhilo`, `RotateLeft*`, `Bswap*`, `Ctz*`, `BitLen*`, `PopCount*`).

Expanding `smtverify` with sound bounded loop unrolling, exact Z3 `FloatingPoint` support, stack-returned results, and bit intrinsics lets us verify real, unmodified Go standard library functions and run translation validation on looping stdlib code—before building the Lean 4 backend for unbounded inductive proofs in the next milestone.

## 2. Goals, Non-Goals, and Anti-Goals

### Goals
- **Sound bounded loop unrolling (BMC):** Automatically unroll natural loops up to `MaxLoopUnroll` iterations while tracking an explicit `UnrollExceeded` predicate. By default (`CheckUnrollComplete: true`), Z3 checks that `UnrollExceeded` is unreachable under `Pre`, guaranteeing the proof is **complete** (not silently truncated) for bounded inputs (e.g., `len(xs) <= 8` for `slices.Index`, `len(xs) <= 16` for `slices.BinarySearch`).
- **Exact IEEE-754 floating-point semantics:** Encode `float32` (`Float32`) and `float64` (`Float64`) using Z3's `FloatingPoint` theory (`RNE` rounding), including bit-exact `Const32F`/`Const64F` from `AuxFloatBits`, arithmetic, comparisons (with exact NaN falsity), `Sqrt`/`Abs`, and int↔float / float32↔float64 conversions.
- **Stack-returned results (`PPARAMOUT`):** When `BlockRet` returns via stack slots (or a mix of register + stack results), load each stack-allocated result from `SP + fn.Results[i].Offset` in `FinalMem` using `fn.Results[i].TypeID` (and include stack-returned values in `VerifyTranslation`).
- **Real stdlib verification & translation validation:** Export unmodified `math/bits` and concrete instantiations of `slices.Index` / `slices.BinarySearch` plus float helpers, and prove real functional properties, panic-freedom, counterexamples, and `decompose builtin ≡ pre-writebarrier` translation validation.

### Non-Goals
- Unbounded inductive loop-invariant cutting in Z3 (reserved for Lean 4 in the next milestone).
- Any changes to `cmd/compile` or the `ssaexport` JSON schema (all required metadata—`AuxFloatBits`, `ABIParamDesc.Offset`/`Regs`, `Types`, `Globals`, `Blocks`—is already exported!).

### Anti-Goals
- **No silent path truncation in loops:** Unrolling must never silently assume back-edges aren't taken without tracking `UnrollExceeded` and exposing it as a proof obligation (default-checked).
- **No unsound float approximations:** Never approximate floats with reals or bitvectors; use Z3's IEEE-754 `FloatingPoint` sort (`(_ FloatingPoint 8 24)` / `(_ FloatingPoint 11 53)`).

## 3. Approaches Considered

1. **Sound Bounded Loop Unrolling (BMC) + IEEE-754 `FP` + Stack Results + Real Stdlib Suite *(Picked)***
   - Automatic, zero manual loop invariants, handles both contract verification and translation validation of looping functions, and pairs cleanly with Lean 4 (next milestone) for unbounded inductive proofs.
2. **Both Bounded Unrolling AND Inductive Loop-Invariant Cutting in Z3**
   - Adds dominator-tree loop framing and SSA-`Phi` invariant callbacks in Go that largely duplicate what Lean 4 will do more ergonomically next.

**Decision:** Pick **Approach 1**.

## 4. Detailed Design

### 4.1 Sound Bounded Loop Unrolling (`src/cmd/compile/internal/ssaexport/smtverify/unroll.go`)
- **Pure CFG-to-DAG transformation before SMT encoding** (operates directly on `*ssaexport.FuncExport`, keeping `encode.go` cleanly acyclic!):
  - If `fn` has no cycles, return `fn` unchanged.
  - If `fn` has cycles and `MaxLoopUnroll <= 0`, return the existing `"cyclic CFG not supported"` error.
  - Otherwise, compute dominators on `fn.Blocks` to identify natural loops (back-edge `u -> h` where `h` dominates `u`, supporting single and nested natural loops).
  - Unroll each natural loop `k = MaxLoopUnroll` times by cloning the loop body blocks `0 .. k-1`:
    - Iteration `0` header `Phi`s keep only pre-header (non-back-edge) predecessors.
    - Iteration `i > 0` header `Phi`s take only the back-edge values from iteration `i-1`.
    - Back-edges out of iteration `k-1` are redirected to a dedicated synthetic **`UnrollExceeded`** terminal block (`kind: "UnrollExceeded"`), while normal loop-exit edges merge cleanly into post-loop exit blocks (with `Phi`s combining all exit iterations `0 .. k-1`).
  - `encode.go` tracks `unrollExceededCond` (the disjunction of reachability of all `UnrollExceeded` blocks) alongside `panicCond`:
    - In `Contract`: add `MaxLoopUnroll int` (default `0` = acyclic only; `> 0` enables unrolling) and `AllowUnrollExceeded bool` (default `false`, meaning `UnrollExceeded` must be `false` under `Pre` for `Proved`!).
    - In `VerifyTranslation`: add `VerifyTranslationWithOptions(pkgA, pkgB, funcName, opts)` with `MaxLoopUnroll`; asserts both functions agree on `UnrollExceeded` and neither exceeds the bound (or if `AllowUnrollExceeded`, compares only paths within the bound).
- **Why CFG-to-DAG unrolling is so clean:** Every existing `encode.go` mechanism (`Phi`, `Mem`, `memSyms`, `NilCheck`, `PanicBounds`, `VerifyTranslation`) works on the unrolled DAG with almost zero special cases!

### 4.2 IEEE-754 Floating-Point Support (`src/cmd/compile/internal/ssaexport/smtverify/float.go` + `encode.go`)
- Represent `float32` as `Float32` (`(_ FloatingPoint 8 24)`) and `float64` as `Float64` (`(_ FloatingPoint 11 53)`), with bitvector↔float conversion via `(_ to_fp 8 24)` / `(_ to_fp 11 53)` and `fp.to_ieee_bv` (note: Z3's `fp.to_ieee_bv` or a fresh bitvector constrained via `(= x ((_ to_fp ...) bv))` for memory stores/loads!).
  - *Crucial Z3 detail:* For `Load`/`Store` of `float32`/`float64` to byte-addressed `Mem`, storing a `Float64` bit-casts it to `(_ BitVec 64)` via `fp.to_ieee_bv` (or uninterpreted canonical NaN bit pattern if needed) and loading bit-casts `(_ BitVec 64)` via `((_ to_fp 11 53) bv)`.
- Constants:
  - `Const64F`: `AuxFloatBits` is IEEE-754 binary64 → `((_ to_fp 11 53) #x...)`.
  - `Const32F`: Remember `ssa.Value.AuxInt` stores `math.Float64bits(float64(float32(c)))`, so convert `math.Float32bits(float32(math.Float64frombits(v.AuxFloatBits)))` → `((_ to_fp 8 24) #x...)`!
- Ops:
  - Arithmetic: `Add32F`/`Add64F`, `Sub32F`/`Sub64F`, `Mul32F`/`Mul64F`, `Div32F`/`Div64F`, `Neg32F`/`Neg64F`, `Sqrt`/`Sqrt32`, `Abs`, `Copysign`.
  - Comparisons: `Eq32F`/`Eq64F`, `Neq32F`/`Neq64F`, `Less32F`/`Less64F`, `Leq32F`/`Leq64F`, `Greater32F`/`Greater64F`, `Geq32F`/`Geq64F` (using `fp.eq`, `(not (fp.eq ...))`, `fp.lt`, `fp.leq`, `fp.gt`, `fp.geq` — exact IEEE-754 NaN semantics!).
  - Conversions: `Cvt32Fto64F`, `Cvt64Fto32F`, `Cvt32to32F`, `Cvt32to64F`, `Cvt64to32F`, `Cvt64to64F`, `Cvt32Uto32F`, `Cvt32Uto64F`, `Cvt64Uto32F`, `Cvt64Uto64F`, `Cvt32Fto32`, `Cvt32Fto64`, `Cvt64Fto32`, `Cvt64Fto64`, `Cvt32Fto32U`, `Cvt32Fto64U`, `Cvt64Fto32U`, `Cvt64Fto64U`.
  - Parameters/results: Bind `ArgFloatReg` (and `Arg` for float types) to `Float32`/`Float64` SMT constants.

### 4.3 Stack-Returned Results (`PPARAMOUT`)
- In Go's ABI (both pre-`expand calls` and `pre-writebarrier`), when a result has `len(r.Regs) == 0`, the function writes it into its stack frame at `SP + r.Offset` (via `Store` into `LocalAddr` / `OffPtr[r.Offset](SP)`) and `BlockRet` passes `Mem` (or `MakeResult` has only the register-allocated results).
- When `BlockRet` is reached:
  - Collect register results from `MakeResult` (matching `fn.Results` entries with `len(r.Regs) > 0`), AND
  - For each `fn.Results[i]` with `len(r.Regs) == 0`, load its value from `retMem` at `(bvadd sp_base #x<r.Offset>)` according to `r.TypeID` (scalar integer, bool, pointer, float, or decomposed slice/struct)!
  - Assemble the final `retSite.results` in exact `fn.Results` order so both `Contract` (`b.Result(i)`) and `VerifyTranslation` compare all register AND stack-returned results seamlessly.

### 4.4 Bit-Manipulation & Widening Intrinsics (for `math/bits`)
Add exact bitvector encodings in `encode.go` for the Generic SSA ops emitted by `math/bits`:
- `Add64carry(x, y, c)` → `(sum, carryOut)` via 65-bit `zero_extend` addition,
- `Sub64borrow(x, y, b)` → `(diff, borrowOut)` via 65-bit `zero_extend` subtraction,
- `Mul64uhilo(x, y)` → `(hi, lo)` via 128-bit `zero_extend` multiplication,
- `RotateLeft8/16/32/64(x, k)` → exact modulo-width bitvector rotation,
- `Bswap16/32/64(x)` → byte reversal via `extract`/`concat`,
- `Ctz8/16/32/64`, `Ctz*NonZero`, `BitLen8/16/32/64`, `PopCount8/16/32/64`, `BitRev8/16/32/64` → exact bitvector tree / conditional encodings.
- Also support `StaticCall` / `Addr` to read-only lookup tables (`GlobalDesc.DataBase64` in `rodata`, e.g., `math/bits.pop8tab` / `len8tab` if not inlined to hardware ops!) by initializing static `rodata` bytes in `InitMem` when a function references a `rodata` `GlobalDesc`!

### 4.5 Real Stdlib Verification Suite (`stdlib_test.go`)
1. **`math/bits` (exported directly from Go's real `src/math/bits` via `bin/go build -gcflags=math/bits=-ssaexport=...`):**
   - `bits.Add64(x, y, carry)`: proves `zero_extend(65, sum) + (carryOut << 64) == x + y + (carry & 1)` (for `carry <= 1`).
   - `bits.Sub64(x, y, borrow)`: proves exact 65-bit subtraction identity.
   - `bits.Mul64(x, y)`: proves `(hi << 64) | lo == zero_extend(128, x) * zero_extend(128, y)`.
   - `bits.RotateLeft64(x, k)`: proves `RotateLeft64(RotateLeft64(x, k), -k) == x` (or exact shift/or equivalence).
   - `bits.ReverseBytes64(x)`: proves exact byte reversal (`byte[i] == orig[7-i]`).
   - `bits.LeadingZeros64(x)`: proves `x == 0 => ret == 64` and `x != 0 => bit(63-ret) == 1 && high ret bits == 0`.
   - `bits.OnesCount64(x)`: proves exact sum of all 64 bits.
2. **`slices` (real stdlib generic `slices.Index` & `slices.BinarySearch` instantiated on `[]int64` via a tiny wrapper package):**
   - `slices.Index(xs, target)` (with `len(xs) <= 8`, `MaxLoopUnroll: 9`): proves panic-freedom, `UnrollExceeded == false`, and:
     - `ret >= 0 => ret < len(xs) && xs[ret] == target && forall j < ret: xs[j] != target` (first occurrence!),
     - `ret == -1 => forall j < len(xs): xs[j] != target`.
   - `slices.BinarySearch(xs, target)` (with `len(xs) <= 8`, sorted precondition `xs[0] <= xs[1] <= ...`, `MaxLoopUnroll: 5`): proves panic-freedom, `UnrollExceeded == false`, and:
     - `found => 0 <= idx < len(xs) && xs[idx] == target`,
     - `!found => 0 <= idx <= len(xs) && (idx == 0 || xs[idx-1] < target) && (idx == len(xs) || target < xs[idx])`.
   - Translation validation: `decompose builtin ≡ pre-writebarrier` on `slices.Index` and `slices.BinarySearch` (proving Go's optimizer preserves looping stdlib functions!).
3. **IEEE-754 Floats & Stack-Returned Results (`testdata/floats_stack.go`):**
   - Float functions (`FloatAbs`, `FloatMax`, `FloatClamp`, `FloatNaNBug`): proves NaN/sign behavior (e.g., `FloatClamp` fails with NaN counterexample when NaN isn't excluded, proves when `!IsNaN(x)`), and proves `-0.0` / `Inf` edge cases.
   - Stack-returned function (`SumAndDiff10` returning >9 values / large struct): proves exact return values and translation validation via `PPARAMOUT` stack loads.
