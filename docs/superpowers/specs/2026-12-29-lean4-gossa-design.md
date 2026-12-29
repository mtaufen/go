# Design: Lean 4 Deep-Embedding Consumer (`leanexport`) & Unbounded Inductive Proofs

## 1. Intent & Why

Our Z3 verifier (`smtverify`) proved that `cmd/compile -ssaexport` exports enough semantic information to verify real Go stdlib functions—but SMT bounded model checking (`MaxLoopUnroll`) can only prove properties up to a fixed iteration bound (`len(xs) <= 8`).

This milestone builds a **second, independent proof-assistant backend** in **Lean 4** consuming the **exact same `.ssa.json` schema** (zero changes to `cmd/compile`). Using a deep embedding—a small, fixed, pure-Lean-4 operational semantics (`GoSSA.lean`) plus a 1-to-1 `.ssa.json` → Lean data translator (`leanexport`)—we prove **unbounded** correctness and panic-freedom theorems by induction over arbitrary 64-bit slice lengths, including Go's real standard library `slices.BinarySearch`.

## 2. Goals, Non-Goals, and Anti-Goals

### Goals
- **Zero compiler changes:** Consume the existing `pre-writebarrier` `.ssa.json` emitted by `cmd/compile -ssaexport` without modifying `cmd/compile` or `ssaexport/schema.go`.
- **Minimal, auditable Trusted Computing Base (TCB):**
  - The Go translator (`leanexport`) performs only a 1-to-1 structural transcription of `.ssa.json` (plus intra-block topological sorting of unordered Generic SSA values) into Lean 4 data (`GoSSA.Func`)—no CFG restructuring or relooping heuristics.
  - All operational semantics live in one compact, pure Lean 4 file (`GoSSA.lean`, zero Mathlib dependency) using Lean 4's built-in `BitVec` and `omega`.
- **Unbounded machine-checked proofs (`Proofs.lean`, zero `sorry`, zero custom axioms):**
  1. `Clamp(x, lo, hi int32) int32` (acyclic bitvector warm-up),
  2. `SumSlice(xs []int64) int64` (unbounded loop over arbitrary 64-bit `len(xs)`),
  3. Real stdlib `slices.BinarySearch[[]int64, int64]` (unbounded strong induction on `j - i` over arbitrary sorted 64-bit `len(xs)`).
- **Automated end-to-end verification in `go test`:** `lean_test.go` compiles the Go sources with `bin/go` + `-ssaexport`, generates `Generated.lean` via `leanexport`, runs `lean` to type-check `GoSSA.lean`, `Generated.lean`, and `Proofs.lean`, and verifies zero `sorryAx` via `#print axioms`.

### Non-Goals
- Formalizing all ~576 Generic SSA ops in `GoSSA.lean` up front (implement the core integer/bitvector/memory/slice/control-flow op set needed by the target programs, with explicit `.unsupported String` op representation so unsupported ops never silently succeed).
- Adding Mathlib as a dependency (pure Lean 4 stdlib keeps builds fast—seconds, not minutes).
- Concurrency / multi-goroutine semantics in Lean 4 v1.

### Anti-Goals
- **No hand-edited generated Lean code:** `Proofs.lean` must prove theorems directly against the `Generated.lean` produced fresh from `cmd/compile -ssaexport` during `go test`.
- **No `sorry` or custom axioms:** Every theorem must be fully checked by Lean's kernel (verified via `#print axioms`).

## 3. Approaches Considered

1. **Deep Embedding (`GoSSA.lean` operational semantics + 1-to-1 `.ssa.json` → Lean data translator) *(Picked)***
   - Smallest TCB, works natively on arbitrary compiler-optimized loop CFGs (including `slices.BinarySearch`), zero fragile CFG structuring.
2. **Shallow Embedding (Transpile Generic SSA into native Lean 4 recursive functions)**
   - Moves CFG/loop semantics into the untrusted Go translator and requires complex termination/relooping heuristics for optimized Go CFGs.

**Decision:** Pick **Approach 1**.

## 4. Detailed Design

### 4.1 Pure Lean 4 Generic SSA Semantics (`src/cmd/compile/internal/ssaexport/leanexport/lean/GoSSA.lean`)
- **Values & Memory:**
  - `abbrev Mem := BitVec 64 → BitVec 8`
  - Little-endian `load8`/`load16`/`load32`/`load64` and `store8`/`store16`/`store32`/`store64` matching `smtverify/mem.go` bit-for-bit.
  - `inductive Val` with `bv8`, `bv16`, `bv32`, `bv64`, `bool`, `mem`, `tuple (List Val)`, `unit`.
- **AST:**
  - `inductive Op` covering constants (`constBool`, `const8/16/32/64`, `constNil`), params (`argIntReg`, `arg`), arithmetic (`add64/32`, `sub64/32`, `mul64/32`, `neg64/32`, `and/or/xor`), Go-exact shifts (`lsh64x64`, `rsh64x64`, `rsh64Ux64`, `rsh32x64`, etc., implementing Go's over-width zero/sign-fill rules), comparisons (`eq*`, `neq*`, `less*`, `leq*`, `greater*`, `geq*`), conversions (`signExt*`, `zeroExt*`, `trunc*`), memory/address (`initMem`, `sp`, `sb`, `offPtr`, `ptrIndex`, `addr`, `load8/16/32/64`, `store8/16/32/64`, `nilCheck`, `isInBounds`, `isSliceInBounds`), control/misc (`copy`, `condSelect`, `select0`, `select1`, `selectN`, `makeResult`, `varDef`, `varLive`), plus `unsupported (name : String)`.
  - `structure Phi { id : Nat; preds : List (Nat × Nat) }` (`(predBlockID, argValID)`)
  - `structure Instr { id : Nat; op : Op; args : List Nat }`
  - `inductive Term` (`plain (next : Nat)`, `if_ (cond : Nat) (tBranch fBranch : Nat)`, `ret (ctrl : Nat)`, `exit (ctrl : Nat)`, `unsupported (kind : String)`)
  - `structure Block { id : Nat; phis : List Phi; instrs : List Instr; term : Term }`
  - `structure Func { name : String; entry : Nat; blocks : List Block }`
- **Operational Semantics:**
  - `abbrev Env := Nat → Val`
  - `inductive Outcome | returned (vals : List Val) (mem : Mem) | panicked | outOfFuel | stuck (msg : String)`
  - `evalOp`: pure deterministic evaluation returning `(Val × Bool)` where `Bool = true` signals a panic (e.g., `NilCheck` when `ptr.toNat < 0x1000`, `Div` by 0).
  - `stepBlock` / `exec (fn : Func) (fuel : Nat) (bid : Nat) (prev : Option Nat) (env : Env) : Outcome`:
    - `fuel = 0 => .outOfFuel`
    - Looks up block `bid`, evaluates all `phis` simultaneously from `prev` (preserving SSA parallel-Phi semantics!), folds `instrs` sequentially updating `env` (short-circuiting to `.panicked` if any op panics), then dispatches `term` (`plain` → recurse with `fuel - 1`, `if_` → branch on `Bool`, `ret` → extract return values + `Mem`, `exit` → `.panicked`).
  - Stepping & memory lemmas (`@[simp]`): `load64_store64_same`, `load64_store64_disjoint`, `exec_succ`, and clean `stepBlock` unfolding lemmas.

### 4.2 `.ssa.json` → Lean 4 Data Translator (`src/cmd/compile/internal/ssaexport/leanexport/emit.go`)
- Pure consumer of `*ssaexport.PackageExport` (zero imports of `cmd/compile/internal/ssa`, `ir`, or `types`).
- `EmitLean(pkg *ssaexport.PackageExport, funcNames []string, moduleName string) (string, error)`:
  - Resolves requested functions (supporting exact match or suffix/prefix match for generic instantiations like `slices.BinarySearch[go.shape.[]int64,go.shape.int64]`).
  - Topologically sorts non-`Phi` values within each basic block (since `pre-writebarrier` is pre-`schedule`).
  - Emits valid Lean 4 source importing `GoSSA` with one `def <leanIdent> : GoSSA.Func := ...` per function.
  - Rejects unknown/unmapped ops only if `StrictOps` is requested; otherwise emits `.unsupported "<op>"` so partial exports remain inspectable while `exec` returns `.stuck` if an unsupported op is ever executed.

### 4.3 Unbounded Inductive Proofs (`src/cmd/compile/internal/ssaexport/leanexport/lean/Proofs.lean`)
Imports `GoSSA` and the freshly generated `Generated` module, and proves (with zero `sorry` and zero custom axioms):
1. **`clamp_spec`**: For all `x lo hi : BitVec 32` with `lo ≤s hi`, executing `fn_Clamp` terminates without panic and returns `r` with `lo ≤s r ∧ r ≤s hi`.
2. **`sumSlice_spec`**: For all `ptr n cap : BitVec 64`, `mem : Mem`, under Go slice validity (`ptr ≥ 0x1000`, `0 ≤s n`, `n ≤s cap`, `ptr + 8*n` no-wraparound), executing `fn_SumSlice` with fuel `n.toNat + 4` terminates without panic and returns `specSum mem ptr n.toNat` (proved by induction on `k = n.toNat - i.toNat` with an explicit loop invariant at the loop header block!).
3. **`binarySearch_spec`** (against real stdlib `slices.BinarySearch[go.shape.[]int64,go.shape.int64]`): For all `ptr n cap target : BitVec 64`, `mem : Mem`, valid non-nil generic dictionary pointer `dict ≥ 0x1000`, Go slice validity (`ptr ≥ 0x1000`, `0 ≤s n`, `n ≤s cap`, `ptr + 8*n` no-wraparound), and sortedness (`∀ a b, a ≤ b < n.toNat → load64 mem (ptr + 8*a) ≤s load64 mem (ptr + 8*b)`), executing `fn_BinarySearch` terminates without panic and returns `(idx, found)` satisfying:
   - `found = true → idx.toNat < n.toNat ∧ load64 mem (ptr + 8*idx) = target`
   - `found = false → idx.toNat ≤ n.toNat ∧ (∀ k < idx.toNat, load64 mem (ptr + 8*k) <s target) ∧ (∀ k, idx.toNat ≤ k ∧ k < n.toNat → target <s load64 mem (ptr + 8*k))`
   (proved by strong induction on `j.toNat - i.toNat`, matching Go's exact `h := int(uint(i+j) >> 1)` midpoint calculation!).

### 4.4 End-to-End Test Harness (`lean_test.go`)
- Compiles `testdata/lean_targets.go` (containing `Clamp`, `SumSlice`, and a call instantiating stdlib `slices.BinarySearch[[]int64, int64]`) with `bin/go build -gcflags=all=-ssaexport=...`.
- Calls `leanexport.EmitLean` to write `Generated.lean` into a temp Lean workspace alongside `GoSSA.lean` and `Proofs.lean`.
- Invokes `lean` to compile `GoSSA.lean` → `Generated.lean` → `Proofs.lean` and checks `#print axioms` output contains no `sorryAx` or custom axioms.
