# Go-Native Formal Verification — Phase 1 (Foundation First) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Build the Phase 1 vertical slice of Go's native formal verification system — shim module, `cmd/compile -verifyir`, `go verify` / `cmd/verify`, Core Go IR + differential reference interpreter, Rung 3 pure-Go DTT proof kernel, minimal direct/stratified proved-sound logic libraries, split spec/proof elaboration + TCB/`-assume-lock`, and the 4-property end-to-end acceptance suite.

**Architecture:** Pulls verification natively into `mtaufen/go` via opt-in `cmd/compile -verifyir` (strictly no-op on `go build`), lowering Unified IR (`ir.Package`) into Core Go IR shared by an executable reference interpreter and a minimal pure-Go CIC-lite DTT proof kernel (`cmd/verify/internal/kernel`). Uses split elaboration in `-mode=prove`: `*_verify.go` specs are lowered purely statically from `.vir`, while `*_proof.go` proof builders compile and run under `-gen-certs` to emit compact proof certificates checked purely statically in CI.

**Tech Stack:** Pure Go (zero external dependencies in TCB), `cmd/compile` Unified IR (`ir.Package`, `base/flag.go`, `gc/main.go`), `cmd/go` action graph & build cache (`internal/work`, `internal/verify`, `main.go`), `cmd/dist` / `cmd/distpack` tool packaging, `github.com/mtaufen/go-verify` zero-dependency shim module (`misc/go-verify/`).

**Spec:** [2026-12-23-go-formal-verification-design.md](file:///home/antigravity/mtaufen/go/docs/superpowers/specs/2026-12-23-go-formal-verification-design.md)

## Global Constraints

- **Bit-for-bit production binary equivalence (through Phase 2):** `go build` in our fork must produce byte-for-byte identical SHA-256 binaries to unmodified upstream mainline Go. Production `.a` export archives and production `src/runtime`/`src/sync` builds must not be perturbed (no inline `race.Enabled`-style `const Enabled = false` hooks in `src/runtime` or `src/sync`).
- **Full mainline Go toolchain compatibility (`build`, `test`, `mod tidy`, `mod vendor`, `gopls`):** `*_verify.go` and `*_proof.go` files carry `//go:build verify` and import the zero-dependency shim module `github.com/mtaufen/go-verify` (imported as `verify`, subpackage `.../proof`), stored in-repo at `misc/go-verify/` (outside `src/` so `go build std` is completely untouched). White-box files use `package foo` so stock `go/build -tags=verify` does not hit `MultiplePackageError`.
- **Pure-Go, zero-dependency TCB:** `cmd/verify/internal/kernel` and Core Go IR semantics are written entirely in pure Go with no external binaries or C++ libraries required to check proofs.
- **Split elaboration in `-mode=prove`:** `*_verify.go` specs are lowered purely statically from `.vir` (no codegen, no arbitrary Go execution in TCB); `*_proof.go` proof builders compile and execute as untrusted Go programs under `-gen-certs` to emit proof certificates checked purely statically in CI.
- **Opaque-by-default unannotated dependencies:** Unannotated dependencies (no `*_verify.go`/`*_proof.go`) are opaque by default; transparent cross-package verification requires explicit opt-in via `verify.Transparent(depPkg)` or `-verify-include=pkg,...`, allowing cross-package anchors for read-only module caches.
- **Auditable trust contracts (Decision 4A):** `AssumeContract` and `AssumeRelContract` use executable Go pre/postconditions plus the fixed ownership/effect qualifiers `Pure`, `Reads(args...)`, `Mutates(args...)`, `NoAliasRetain`, and `ThreadSafe`. Stateful/concurrent external APIs use executable Go `RefModel`s.
- **DTT kernel foundations & zero-axiom Phase 1 libraries:** `cmd/verify/internal/kernel` includes Lean's 3 standard mathematical foundations (`propext`, `Quot`/`Quot.sound` yielding `funext`, and `Classical.choice`) in the kernel header (not user `-assume-lock` entries); Phase 1 foundational libraries (`opsem`, `csl`, `rel`, `live`) add zero logic axioms.

## Review Focus

1. **Stock `go build` SHA-256 drift or `go mod tidy` failure on packages containing `*_verify.go`/`*_proof.go`** — `go build` must produce the exact same binary SHA-256 as unmodified upstream Go, and stock `go mod tidy` must succeed with `//go:build verify` + `github.com/mtaufen/go-verify`. *(Pinned in Task 1 and Task 2.)*
2. **Fixed-width integer overflow (`int32`/`int64`/`PtrSize`-dependent `int`) and `defer` mutating named return values during `panic`/`recover`** — lowering and semantics must never conflate Go `int` with mathematical integers or drop LIFO `defer` mutations during unwinding. *(Pinned in Task 4 and Task 5.)*
3. **Proof-certificate forgery, universe cycles, non-strictly-positive inductives, or ill-typed proof terms** — the DTT kernel must reject every malformed/unsound certificate deterministically with an explicit error and never construct a `Theorem` outside the kernel. *(Pinned in Task 6.)*
4. **Refinement Paradox (lifting a 1-trace `AssumeContract` into a 2-safety proof) and silent `Assume`/`Declassify`/fairness drift past `-assume-lock`** — relational proofs must reject 1-trace `AssumeContract` calls, and `-assume-lock` must fail CI on any added, removed, or modified assumption/declassification/fairness entry. *(Pinned in Task 8, Task 9, and Task 10.)*
5. **Brittle proof anchors under reformatting vs. clear anchor-mismatch diagnostics on structural edits** — inserting whitespace/comments or unrelated code outside a function must keep structural anchors valid, while inserting/removing a loop or target call must produce a structured anchor-mismatch diagnostic. *(Pinned in Task 4 and Task 9.)*

## File Structure

- `misc/go-verify/` — Zero-dependency shim module (`go.mod`, `verify.go`, `env.go`, `contract.go`, `helpers.go`, `proof/proof.go`, `verify_test.go`).
- `src/cmd/compile/internal/base/flag.go` — Add `-verifyir` and `-verifyir-only` flags (strictly no-op when empty).
- `src/cmd/compile/internal/gc/main.go` — Call `verifyir.Dump(...)` after `noder.LoadPackage` and `noder.MakeWrappers` only when `base.Flag.VerifyIR != ""`, exiting cleanly before codegen when `base.Flag.VerifyIROnly` is set.
- `src/cmd/compile/internal/verifyir/` — `.vir` schema, serializer, reader, and tests (`format.go`, `dump.go`, `verifyir_test.go`).
- `src/cmd/dist/build.go` & `src/cmd/distpack/pack.go` — Register `cmd/verify` alongside `cmd/vet`.
- `src/cmd/go/main.go`, `src/cmd/go/internal/verify/`, `src/cmd/go/internal/work/` — Add `go verify` command, `VerifyAction` graph, isolated build-cache action IDs, and `-verify-include` / `-gen-certs` / `-assume-lock` / `-tcb-report` / `-json` flags.
- `src/cmd/verify/main.go` — `go tool verify` CLI entrypoint consuming JSON config (`verify.cfg`).
- `src/cmd/verify/internal/coreir/` — Core Go IR types (Phase 1 subset), `.vir` → Core Go IR lowerer, structural anchor resolver, and tests.
- `src/cmd/verify/internal/interp/` — Pure-Go Core Go reference interpreter (seeded nondeterminism) and differential test suite against compiled Go binaries.
- `src/cmd/verify/internal/kernel/` — Pure-Go CIC-lite DTT proof kernel (terms, universes, inductives, `Prop`, `propext`/`Quot`/`Classical.choice`, LCF `Theorem`, parallel checker, certificate codec) and soundness/negative tests.
- `src/cmd/verify/internal/logic/{opsem,csl,rel,live}/` — Formalized Core Go operational semantics and minimal direct/stratified zero-axiom Phase 1 logic libraries.
- `src/cmd/verify/internal/elab/` & `src/cmd/verify/internal/tcb/` — Static `.vir` spec elaborator, untrusted proof-cert loader/runner, `.vsum` cache format, TCB manifest generator, and `-assume-lock` diff checker.
- `src/cmd/verify/testdata/acceptance/` — Phase 1 4-property acceptance suite (ring buffer, declassified tenant handler + negative Refinement Paradox test, `WeakFair` channel pipeline + negative `NoFairness` test, concurrent KV map refinement).

---

### Task 1: Zero-Dependency `verify` Shim Module

**Files:**
- Create: `misc/go-verify/go.mod`
- Create: `misc/go-verify/verify.go`
- Create: `misc/go-verify/env.go`
- Create: `misc/go-verify/contract.go`
- Create: `misc/go-verify/helpers.go`
- Create: `misc/go-verify/proof/proof.go`
- Test: `misc/go-verify/verify_test.go`

**Interfaces:**
- Consumes: Go standard library only (zero external `require` entries).
- Produces:
  - Module `github.com/mtaufen/go-verify` (package `verify`):
    - Primitives: `type V struct{}`, `type Run struct{}`, `type Pred func(*Run) bool`, `type Env struct{}`
    - Quantifiers: `func (*V) ForAll(env Env, fn func(*Run))`, `func (*V) ForAll2(env Env, fn func(r1, r2 *Run))`, `func (*V) ForAllK(k int, env Env, fn func([]*Run))`, `func (*V) Exists(env Env, fn func(*Run))`
    - Environments: `type Fairness int` (`NoFairness`, `WeakFair`, `StrongFair`), `type EnvOpt func(*Env)`, `type Metric int` (`ObserveSteps`, `ObserveAllocs`, `ObserveMemAddrs`), `type DiskModel struct{}`, `type NetModel struct{}`, `func Sequential() Env`, `func Concurrent(f Fairness) Env`, `func Atomic() Env`, `func Crashable(d DiskModel) Env`, `func AdversarialNet(n NetModel) Env`, `func CostTracked(metrics ...Metric) Env`, `func (Env) With(others ...Env) Env`
    - Trace/temporal predicates: `func (*Run) Assert(cond bool)`, `func (*Run) Observe(vals ...any)`, `func (*Run) Requires(pred Pred)`, `func NeverPanics() Pred`, `func RaceFree() Pred`, `func Always(p Pred) Pred`, `func Eventually(p Pred) Pred`, `func LeadsTo(p, q Pred) Pred`, `func Until(p, q Pred) Pred`, `func Within(steps int, p Pred) Pred`
    - Observations/trust boundaries: `func Declassify[T any](v T) T`, `func Assume(cond bool)`, `func Transparent(pkgPath string)`
    - Contracts (Decision 4A): `type Qualifier struct{}` with `func Pure() Qualifier`, `func Reads(args ...int) Qualifier`, `func Mutates(args ...int) Qualifier`, `func NoAliasRetain() Qualifier`, `func ThreadSafe() Qualifier`; `type Contract struct { Qualifiers []Qualifier; Pre any; Post any }`; `type RelContract struct { Qualifiers []Qualifier; RelPre any; RelPost any }`; `func AssumeContract(fn any, c Contract)`, `func AssumeRelContract(fn any, c RelContract)`, `func RefModel(realFn, modelFn any)`
    - Helpers: `func (*V) Safety(env Env, fn func(*Run))`, `func (*V) NonInterference(env Env, fn func(*Run))`, `func (*V) Eventually(env Env, fn func(*Run), pred Pred)`, `func (*V) Refines(env Env, implFn, modelFn func(*Run))`, `func (*V) Idempotent(env Env, fn func(*Run))`, `func (*V) ZeroAlloc(env Env, fn func(*Run))`, `func (*V) ConstantTime(env Env, fn func(*Run))`
  - Subpackage `github.com/mtaufen/go-verify/proof` (package `proof`):
    - Anchors: `type Anchor struct { PkgPath, FuncSym, Kind, Name string; Index int }`, `func Loop(fn any, idx int) Anchor`, `func Label(fn any, name string) Anchor`, `func Call(fn any, callee string, idx int) Anchor`
    - Certificate builder: `type Builder struct{}`, `func NewBuilder(pkgPath string) *Builder`, `func (*Builder) AttachInvariant(a Anchor, expr string)`, `func (*Builder) Prove(theoremName string, steps ...Step)`, `func (*Builder) EmitCert(path string) error`, `type Step struct{}`

- [ ] **Step 1: Write failing tests in `misc/go-verify/verify_test.go`**
  - `TestComposablePrimitivesCompile`: constructs `Sequential()`, `Concurrent(WeakFair).With(Crashable(DiskModel{}), AdversarialNet(NetModel{}), CostTracked(ObserveSteps))`, invokes `Safety`, `NonInterference`, `Eventually`, `Refines`, `AssumeContract` with `Reads(0)`, `Mutates(1)`, `NoAliasRetain()`, `ThreadSafe()`, `AssumeRelContract`, `RefModel`, `Declassify`, and `proof.Loop`/`Label`/`Call`.
  - `TestStockGoModTidyCompatibility`: creates a temp module with a `replace github.com/mtaufen/go-verify => <misc/go-verify>` directive and a `//go:build verify` file importing `verify`, runs stock `go mod tidy` and `go build`, verifying both exit 0 and `go build` excludes the `//go:build verify` file.
- [ ] **Step 2: Run test to verify it fails**
  - Run: `go test -v ./` in `misc/go-verify`
  - Expected: FAIL (missing `go.mod` and package files).
- [ ] **Step 3: Implement `misc/go-verify/{go.mod,verify.go,env.go,contract.go,helpers.go,proof/proof.go}`**
  - Zero external dependencies in `go.mod` (`module github.com/mtaufen/go-verify`, `go 1.24`). All runtime bodies are clean no-ops/data-recorders (native semantics are recognized by `cmd/verify` during static `.vir` lowering; `proof.Builder` serializes a deterministic JSON certificate draft in Task 6/9).
- [ ] **Step 4: Run tests to verify pass**
  - Run: `go test -v ./...` in `misc/go-verify`
  - Expected: PASS (including `TestStockGoModTidyCompatibility`).
- [ ] **Step 5: Commit**
  - `git add misc/go-verify && git commit -m "feat(verify): add zero-dependency github.com/mtaufen/go-verify shim module"`

---

### Task 2: Compiler `-verifyir` & `-verifyir-only` Hook

**Files:**
- Modify: `src/cmd/compile/internal/base/flag.go:115-135`
- Modify: `src/cmd/compile/internal/gc/main.go:265-275`
- Create: `src/cmd/compile/internal/verifyir/format.go`
- Create: `src/cmd/compile/internal/verifyir/dump.go`
- Test: `src/cmd/compile/internal/verifyir/verifyir_test.go`

**Interfaces:**
- Consumes: `typecheck.Target` (`*ir.Package`) immediately after `noder.LoadPackage` and `noder.MakeWrappers` (before inlining, devirtualization, escape analysis, or SSA codegen).
- Produces:
  - Compiler flags: `base.Flag.VerifyIR string` (`-verifyir`) and `base.Flag.VerifyIROnly bool` (`-verifyir-only`).
  - Package `cmd/compile/internal/verifyir`:
    - `const FormatVersion = 1`
    - `type Package struct { Version int; PkgPath string; PtrSize int; Imports []string; Types []TypeDecl; Funcs []FuncDecl; Globals []GlobalDecl }`
    - `type FuncDecl struct { Sym string; Name string; Recv string; IsMethod bool; Params []Var; Results []Var; Body []Stmt; Pos FilePos }`
    - `type FilePos struct { File string; Line int; Col int }` (informational diagnostics only; never used for proof anchoring)
    - `func Dump(target *ir.Package, path string) error`
    - `func Read(path string) (*Package, error)`

- [ ] **Step 1: Write failing tests in `src/cmd/compile/internal/verifyir/verifyir_test.go`**
  - `TestDumpAndReadFullBodies`: compiles a fixture package with both non-inlineable functions (large loop/switch) and generic/interface methods using `-verifyir=<tmp.vir> -verifyir-only`, reads back via `verifyir.Read`, asserts every function body is present (not pruned to inlineable-only) and `PtrSize` matches target `GOARCH`.
  - `TestNoOpWhenFlagUnsetBinaryEquivalence`: compiles a fixture package (with sibling `//go:build verify` `*_verify.go` and `*_proof.go` files) with the newly built `compile`/`go` vs. the baseline host/mainline `go build` toolchain, asserting byte-for-byte identical binary SHA-256 digests when `-verifyir` is unset. (Mark skipped cleanly with explanation if no unmodified baseline compiler path is configured via `VERIFY_BASELINE_GO`, while always verifying deterministic identical `.a` output with vs. without `*_verify.go`/`*_proof.go` present.)
- [ ] **Step 2: Run test to verify it fails**
  - Run: `go test -v cmd/compile/internal/verifyir` (from `src/`).
  - Expected: FAIL (package and flags do not exist).
- [ ] **Step 3: Implement flags, `gc/main.go` guard, and `src/cmd/compile/internal/verifyir/{format.go,dump.go}`**
  - Guard in `gc/main.go`: `if base.Flag.VerifyIR != "" { ... }` so normal builds execute zero extra code paths. Use `encoding/gob` (pure stdlib, versioned header) for Phase 1 `.vir` wire format.
  - Note in `format.go`: capture full `ir.Node` statements/expressions needed by Phase 1 Core Go IR (fixed-width ints, bool, string, structs, pointers, arrays/slices, calls, closures, interfaces, `for`/`range`, `switch`, `if`, `defer`, `panic`/`recover`, `go`, channels, `select`, `sync.Mutex`, `sync/atomic`).
- [ ] **Step 4: Run tests to verify pass**
  - Run: `go test -v cmd/compile/internal/verifyir` and `go build cmd/compile`.
  - Expected: PASS.
- [ ] **Step 5: Commit**
  - `git add src/cmd/compile/internal/base/flag.go src/cmd/compile/internal/gc/main.go src/cmd/compile/internal/verifyir && git commit -m "feat(compile): add opt-in -verifyir full Unified IR dump"`

---

### Task 3: `cmd/verify` Binary Skeleton, `cmd/dist` Registration, & `go verify` Subcommand

**Files:**
- Modify: `src/cmd/dist/build.go:908`
- Modify: `src/cmd/distpack/pack.go:176`
- Create: `src/cmd/verify/main.go`
- Create: `src/cmd/go/internal/verify/verify.go`
- Modify: `src/cmd/go/main.go`
- Modify: `src/cmd/go/internal/work/action.go` (add `VerifyAction` modeled on `VetAction`)
- Modify: `src/cmd/go/internal/work/exec.go` (dispatch `Mode == "verify"`)
- Test: `src/cmd/go/internal/verify/verify_test.go`

**Interfaces:**
- Consumes: `cmd/compile -verifyir` (Task 2), `base.Tool("verify")`, `cmd/go/internal/work` action graph and isolated `cmd/go/internal/cache`.
- Produces:
  - `go verify [-mode=prove|check|all] [-run=Regexp] [-json] [-tcb-report] [-assume-lock=file] [-verify-include=pkg,...] [-gen-certs] [packages]`
  - `go tool verify` (`src/cmd/verify/main.go`) accepting `-V=full` and a JSON config path `verify.cfg`:
    - `type Config struct { PkgPath string; Mode string; RunPattern string; VIRPath string; TransparentVIRs map[string]string; DepVSums map[string]string; CertPaths []string; GenCerts bool; AssumeLock string; TCBReport bool; JSON bool; OutVSum string }`
  - `cmd/go/internal/verify.CmdVerify` registered in `src/cmd/go/main.go`.
  - Opaque-by-default dependency policy: `VerifyAction` emits `.vir` only for the target package and packages explicitly listed in `-verify-include` (or discovered via `verify.Transparent` markers); all other dependencies remain opaque.

- [ ] **Step 1: Write failing tests**
  - `src/cmd/go/internal/verify/verify_test.go`: tests flag parsing (`-mode`, `-run`, `-json`, `-tcb-report`, `-assume-lock`, `-verify-include`, `-gen-certs`), `Config` serialization, and opaque-by-default action graph construction (verifying `runtime` and unrelated unannotated imports do NOT get `-verifyir` actions unless listed in `-verify-include`).
- [ ] **Step 2: Run tests to verify failure**
  - Run: `go test -v cmd/go/internal/verify` and `go test cmd/go -run=TestDocsUpToDate`.
  - Expected: FAIL (`cmd/go/internal/verify` does not exist).
- [ ] **Step 3: Implement `cmd/dist`, `cmd/distpack`, `cmd/verify/main.go`, `cmd/go/internal/verify/verify.go`, `cmd/go/main.go`, and `work` hooks**
  - Automatically enable build tag `verify` inside `go verify` package loading without modifying global `go build`.
  - Run `go generate cmd/go` or update `src/cmd/go/alldocs.go` so `TestDocsUpToDate` passes.
- [ ] **Step 4: Run tests to verify pass**
  - Run: `go test -v cmd/go/internal/verify && go test cmd/go -run=TestDocsUpToDate && go build cmd/verify cmd/go`.
  - Expected: PASS.
- [ ] **Step 5: Commit**
  - `git add src/cmd/dist/build.go src/cmd/distpack/pack.go src/cmd/verify/main.go src/cmd/go/main.go src/cmd/go/alldocs.go src/cmd/go/internal/verify src/cmd/go/internal/work && git commit -m "feat(go,verify): add go verify subcommand and cmd/verify tool plumbing"`

---

### Task 4: Core Go IR (Phase 1 Subset), `.vir` Lowerer, & Structural Anchor Resolver

**Files:**
- Create: `src/cmd/verify/internal/coreir/ir.go`
- Create: `src/cmd/verify/internal/coreir/lower.go`
- Create: `src/cmd/verify/internal/coreir/anchor.go`
- Test: `src/cmd/verify/internal/coreir/coreir_test.go`

**Interfaces:**
- Consumes: `*verifyir.Package` (Task 2).
- Produces:
  - Package `cmd/verify/internal/coreir`:
    - `type Program struct { PkgPath string; PtrSize int; Types map[string]Type; Funcs map[string]*Func; Globals map[string]Global }`
    - `type Func struct { Sym string; Params []Var; Results []Var; Body []Stmt; Anchors map[string]AnchorTarget }`
    - `type Type` (fixed-width signed/unsigned ints `Int8..Int64`, `Uint8..Uint64`, `Uintptr`, `Int`/`Uint` resolved to `PtrSize`, `Bool`, `String`, `Struct`, `Ptr`, `Array`, `Slice`, `Func`, `Interface`, `Chan`, `Mutex`)
    - `type Stmt` / `type Expr` covering Phase 1 subset: assignments, branches, loops (with structural indices), `defer`, `panic`, `recover`, `return`, `go`, channel send/recv/close, `select`, `sync.Mutex.Lock`/`Unlock`, `sync/atomic` SC ops, closures, interface calls.
    - `func Lower(pkg *verifyir.Package) (*Program, error)`
    - `type AnchorKey struct { PkgPath, FuncSym, Kind, Name string; Index int }`
    - `type AnchorTarget struct { Path string; NodeKind string }`
    - `func ResolveAnchor(prog *Program, key AnchorKey) (AnchorTarget, error)` (returns structured mismatch diagnostic listing available loops/labels/calls when missing — never uses line numbers).

- [ ] **Step 1: Write failing tests in `src/cmd/verify/internal/coreir/coreir_test.go`**
  - `TestLowerFixedWidthIntsAndPtrSize`: asserts `int` lowers to 64-bit signed bitvector on `PtrSize=8` and 32-bit on `PtrSize=4`, never unbounded integer.
  - `TestLowerDeferPanicRecoverAndConcurrency`: verifies `defer` stack markers, `panic`/`recover`, `go`, buffered/unbuffered `chan`, nondeterministic `select`, `sync.Mutex`, and `sync/atomic` lower cleanly with explicit unsupported-construct errors for constructs outside Phase 1 (e.g., `reflect`).
  - `TestAnchorStabilityAndMismatchDiagnostic`: lowers two versions of the same function — version B adds blank lines, comments, and an unrelated helper function above — asserts `ResolveAnchor` returns the exact same `AnchorTarget.Path`. Version C removes the 2nd loop — asserts `ResolveAnchor` returns an explicit mismatch error naming the missing loop index and actual loop count (Review Focus #5).
- [ ] **Step 2: Run tests to verify failure**
  - Run: `go test -v cmd/verify/internal/coreir`.
  - Expected: FAIL (package does not exist).
- [ ] **Step 3: Implement `ir.go`, `lower.go`, and `anchor.go`**
  - Assign deterministic structural paths (`loop[0]`, `loop[0]/loop[0]`, `call[mu.Lock][0]`, `label[retry]`) strictly from AST/IR structure without reading `FilePos`.
- [ ] **Step 4: Run tests to verify pass**
  - Run: `go test -v cmd/verify/internal/coreir`.
  - Expected: PASS.
- [ ] **Step 5: Commit**
  - `git add src/cmd/verify/internal/coreir && git commit -m "feat(verify): add Phase 1 Core Go IR lowerer and structural anchor resolver"`

---

### Task 5: Executable Core Go Reference Interpreter & Continuous Differential Test Suite

**Files:**
- Create: `src/cmd/verify/internal/interp/interp.go`
- Create: `src/cmd/verify/internal/interp/state.go`
- Test: `src/cmd/verify/internal/interp/diff_test.go`

**Interfaces:**
- Consumes: `*coreir.Program` (Task 4).
- Produces:
  - Package `cmd/verify/internal/interp`:
    - `type Config struct { Seed int64; MaxSteps int; CheckRaces bool }`
    - `type OutcomeKind int` (`OutcomeReturn`, `OutcomePanic`, `OutcomeUBRace`, `OutcomeDeadlock`, `OutcomeStepLimit`)
    - `type Result struct { Kind OutcomeKind; Returns []Value; PanicVal string; Trace []Event; Steps int }`
    - `func Run(prog *coreir.Program, entrySym string, args []Value, cfg Config) (Result, error)`

- [ ] **Step 1: Write failing differential tests in `src/cmd/verify/internal/interp/diff_test.go`**
  - `TestDiffIntOverflowAndPtrSize`: wraps 8/16/32/64-bit signed & unsigned arithmetic and shift edge cases; compares `interp.Run` output verbatim against compiled Go binary execution. (Review Focus #2.)
  - `TestDiffDeferNamedReturnPanicRecover`: tests `defer` mutating named return values on normal return, on `panic`, and with nested `recover()`. (Review Focus #2.)
  - `TestDiffStructsSlicesClosuresInterfaces`: tests pointer aliasing, slice backing-array sharing, closure variable capture, and interface method dispatch.
  - `TestDiffChannelsMutexAtomicsAndRaceUB`: verifies deterministic single-schedule channel/mutex/atomic parity with compiled Go, and asserts unsynchronized concurrent read/write (including multi-word slice/string/interface tearing scenario) returns `OutcomeUBRace`.
  - `TestDiffGoConformanceSubset`: runs a curated list of passing tests from `test/` (repo root) covering the Phase 1 subset and compares outputs.
- [ ] **Step 2: Run tests to verify failure**
  - Run: `go test -v cmd/verify/internal/interp`.
  - Expected: FAIL (package does not exist).
- [ ] **Step 3: Implement `state.go` and `interp.go`**
  - Implement small-step transition semantics matching Core Go IR rules: fixed-width two's-complement bitvectors, LIFO `defer` stacks + unwinding state, seeded nondeterministic `select` and goroutine scheduling, explicit vector-clock / access-set conflict detection flagging any data race as `OutcomeUBRace`, and SC `sync/atomic` transitions.
- [ ] **Step 4: Run tests to verify pass**
  - Run: `go test -v cmd/verify/internal/interp`.
  - Expected: PASS.
- [ ] **Step 5: Commit**
  - `git add src/cmd/verify/internal/interp && git commit -m "feat(verify): add Core Go reference interpreter and differential tests"`

---

### Task 6: Rung 3 Pure-Go Trusted Proof Kernel

**Files:**
- Create: `src/cmd/verify/internal/kernel/term.go`
- Create: `src/cmd/verify/internal/kernel/env.go`
- Create: `src/cmd/verify/internal/kernel/check.go`
- Create: `src/cmd/verify/internal/kernel/inductive.go`
- Create: `src/cmd/verify/internal/kernel/cert.go`
- Test: `src/cmd/verify/internal/kernel/kernel_test.go`

**Interfaces:**
- Consumes: Go standard library only (zero external dependencies).
- Produces:
  - Package `cmd/verify/internal/kernel`:
    - LCF-encapsulated `type Theorem struct { /* unexported fields */ }` with `func (Theorem) Prop() Term`, `func (Theorem) Axioms() []string`
    - Core DTT terms (`Sort(Level)` with `Prop = Sort(0)` proof-irrelevant, `Var` de Bruijn, `Const`, `App`, `Lam`, `Pi`, `Let`), levels (`Zero`, `Succ`, `Max`, `IMax`, `Param`)
    - Built-in Lean-standard foundations registered once in `NewEnv()`: `propext`, `Quot` / `Quot.sound` (yielding `funext`), `Classical.choice`
    - `type Env struct { /* unexported */ }`, `func NewEnv() *Env`, `func (*Env) AddDef(name string, ty, val Term, levelParams []string) error`, `func (*Env) AddInductive(decl InductiveDecl) error`, `func (*Env) AddAxiom(name string, ty Term, userTracked bool) error`, `func (*Env) Prove(name string, prop, proof Term) (Theorem, error)`
    - Parallel checker: `func CheckBatch(env *Env, items []ProofItem, workers int) ([]Theorem, error)`
    - Certificate codec: `type Certificate struct { Version int; KernelHash string; Decls []Decl; Theorems []TheoremCert }`, `func EncodeCert(c Certificate) ([]byte, error)`, `func DecodeCert(b []byte) (Certificate, error)`, `func VerifyCert(env *Env, c Certificate) ([]Theorem, error)`

- [ ] **Step 1: Write failing tests in `src/cmd/verify/internal/kernel/kernel_test.go`**
  - `TestBasicDTTAndProofIrrelevance`: proves identity, modus ponens, `Prop` proof irrelevance (`p1 == p2` definitionally for `p1, p2 : P : Prop`), natural-number induction via `AddInductive`, and `funext` derived from `Quot.sound` + `propext`.
  - `TestRejectUniverseCycleAndIllTypedTerms`: asserts kernel rejects `Type u : Type u`, mismatched `App` argument types, invalid universe `IMax` instantiation, and tampered certificates (Review Focus #3).
  - `TestRejectNonStrictlyPositiveInductive`: asserts kernel rejects `inductive Bad where | mk : (Bad -> False) -> Bad` (classic paradox prevention, Review Focus #3).
  - `TestAxiomTrackingAndParallelBatch`: confirms `Theorem.Axioms()` reports only user/baseline axioms actually referenced transitively (excluding unused axioms) and `CheckBatch` produces identical deterministic results for `workers=1` vs. `workers=8`.
  - `TestCertRoundTripAndTamperRejection`: encodes a valid certificate, decodes and verifies it, then flips a term/const field and confirms `VerifyCert` rejects it (Review Focus #3).
- [ ] **Step 2: Run tests to verify failure**
  - Run: `go test -v cmd/verify/internal/kernel`.
  - Expected: FAIL (package does not exist).
- [ ] **Step 3: Implement `term.go`, `env.go`, `inductive.go`, `check.go`, and `cert.go`**
  - Implement CIC-lite WHNF reduction (`β`, `ι`, `δ`, `ζ`, and `Quot.lift` computation rule), structural strict-positivity checking for inductives, proof-irrelevance definitional equality in `Prop`, and deterministic parallel `CheckBatch`. Keep package compact, readable, and strictly zero-external-dep.
- [ ] **Step 4: Run tests to verify pass**
  - Run: `go test -v -race cmd/verify/internal/kernel`.
  - Expected: PASS.
- [ ] **Step 5: Commit**
  - `git add src/cmd/verify/internal/kernel && git commit -m "feat(verify): add pure-Go CIC-lite DTT trusted proof kernel"`

---

### Task 7: Formalized Core Go Operational Semantics Inside the Kernel

**Files:**
- Create: `src/cmd/verify/internal/logic/opsem/opsem.go`
- Create: `src/cmd/verify/internal/logic/opsem/trace.go`
- Test: `src/cmd/verify/internal/logic/opsem/opsem_test.go`

**Interfaces:**
- Consumes: `*kernel.Env` (Task 6), `*coreir.Program` (Task 4).
- Produces:
  - Package `cmd/verify/internal/logic/opsem`:
    - `func Register(env *kernel.Env) error` — defines Core Go IR inductive types, fixed-width bitvector operations, heap/global state, `defer` stack, thread-local step `(e, m, g) ~> (e', m', g')` with DRF-SC data-race-as-`UB`, SC atomics, channel/mutex/select transitions, and infinite/finite trace semantics parameterized by fairness (`NoFairness`, `WeakFair`, `StrongFair`) — all as pure definitions inside `env` (**zero logic axioms**).
    - `func EmbedProgram(env *kernel.Env, prog *coreir.Program) (kernel.Term, error)` — embeds a lowered `*coreir.Program` as a closed kernel term.

- [ ] **Step 1: Write failing tests in `src/cmd/verify/internal/logic/opsem/opsem_test.go`**
  - `TestOpSemZeroLogicAxioms`: registers `opsem` into a fresh `kernel.Env`, asserts zero non-standard axioms were added (only Lean's 3 kernel foundations permitted).
  - `TestOpSemEmbedAndStepDeterminism`: embeds a small `coreir.Program` (counter + mutex + channel + defer/panic/recover) and proves single-step reduction lemmas inside the kernel (including that a conflicting unsynchronized write steps to `UB` and fixed-width `uint8(255) + 1` steps to `uint8(0)`).
  - `TestFairnessPredicates`: constructs a kernel proof distinguishing a stuttering trace accepted under `NoFairness` from one ruled out by `WeakFair`.
- [ ] **Step 2: Run tests to verify failure**
  - Run: `go test -v cmd/verify/internal/logic/opsem`.
  - Expected: FAIL.
- [ ] **Step 3: Implement `opsem.go` and `trace.go`**
- [ ] **Step 4: Run tests to verify pass**
  - Run: `go test -v cmd/verify/internal/logic/opsem`.
  - Expected: PASS.
- [ ] **Step 5: Commit**
  - `git add src/cmd/verify/internal/logic/opsem && git commit -m "feat(verify): formalize Core Go operational and trace semantics in DTT kernel"`

---

### Task 8: Minimal Direct/Stratified Foundational Logic Libraries

**Files:**
- Create: `src/cmd/verify/internal/logic/csl/csl.go`
- Create: `src/cmd/verify/internal/logic/rel/rel.go`
- Create: `src/cmd/verify/internal/logic/live/live.go`
- Test: `src/cmd/verify/internal/logic/logic_test.go`

**Interfaces:**
- Consumes: `opsem.Register` (Task 7), `*kernel.Env` (Task 6).
- Produces (all **zero logic axioms**, proved strictly from `opsem` inside the kernel):
  - Package `csl`: `func Register(env *kernel.Env) error` — direct/stratified ownership predicates (`PtsTo`, `Sep`, `LockInv`), Hoare triple judgment `Hoare`, lock/channel/atomic rules, and `AdequacyTheorem` lifting modular triples to global multi-goroutine panic-freedom, data-race-freedom, and invariant preservation.
  - Package `rel`: `func Register(env *kernel.Env) error` — direct relational 2-trace / $k$-trace judgment (`RelHoare`), `Declassify` weakening rule, simulation-based concurrent refinement rule (`RefinesSim`), and typed distinction between `Assume1Contract` and `AssumeRelContract` making it **a type error** inside `RelHoare` to apply a 1-trace `Assume1Contract` (Trap #8 / Refinement Paradox safeguard).
  - Package `live`: `func Register(env *kernel.Env) error` — direct well-founded ranking/progress judgment (`LeadsToWF`) under explicit `WeakFair` scheduler premise, proving `Eventually` and `LeadsTo` from a decreasing measure and enabledness condition.

- [ ] **Step 1: Write failing tests in `src/cmd/verify/internal/logic/logic_test.go`**
  - `TestAllLibrariesZeroLogicAxioms`: registers `opsem`, `csl`, `rel`, `live` and asserts every exported soundness/adequacy `Theorem` reports only Lean's 3 standard mathematical foundations (zero user or logic axioms).
  - `TestCSLAdequacyAndLockRule`: verifies the kernel accepts applying `csl.AdequacyTheorem` to a trivial mutex-guarded integer invariant.
  - `TestRelRejects1TraceAssumeContract`: attempts to construct a `rel.RelHoare` proof invoking a 1-trace `Assume1Contract` and asserts the kernel rejects it with a type/rule mismatch error (Review Focus #4).
  - `TestLiveRejectsWithoutWeakFair`: attempts to derive `Eventually` under `NoFairness` using `live.LeadsToWF` and asserts the kernel rejects it.
- [ ] **Step 2: Run tests to verify failure**
  - Run: `go test -v cmd/verify/internal/logic/...`.
  - Expected: FAIL.
- [ ] **Step 3: Implement `csl.go`, `rel.go`, and `live.go`**
  - Keep Phase 1 rules direct and stratified (no impredicative COFEs or general prophecy variables yet — reserved for Phases 3–4 per spec).
- [ ] **Step 4: Run tests to verify pass**
  - Run: `go test -v cmd/verify/internal/logic/...`.
  - Expected: PASS.
- [ ] **Step 5: Commit**
  - `git add src/cmd/verify/internal/logic/{csl,rel,live} src/cmd/verify/internal/logic/logic_test.go && git commit -m "feat(verify): add zero-axiom Phase 1 CSL, relational, and liveness libraries"`

---

### Task 9: Split Spec/Proof Elaborator, TCB Report, & `-assume-lock` Governance

**Files:**
- Create: `src/cmd/verify/internal/elab/spec.go`
- Create: `src/cmd/verify/internal/elab/prove.go`
- Create: `src/cmd/verify/internal/tcb/tcb.go`
- Modify: `src/cmd/verify/main.go`
- Modify: `src/cmd/go/internal/verify/verify.go` (wire `-gen-certs` execution of `*_proof.go` and cached `.vsum` reuse)
- Test: `src/cmd/verify/internal/elab/elab_test.go`
- Test: `src/cmd/verify/internal/tcb/tcb_test.go`

**Interfaces:**
- Consumes: `*coreir.Program` (Task 4), `kernel.Certificate` / `kernel.VerifyCert` (Task 6), `logic/{opsem,csl,rel,live}` (Tasks 7–8), `cmd/verify` JSON `Config` (Task 3).
- Produces:
  - Package `elab`:
    - `type RungClass string` (`Rung123Safety`, `Rung123KSafety`, `Rung3Liveness`, `Rung3HyperRefines`)
    - `type SpecObligation struct { Name string; Class RungClass; Fairness string; Prop kernel.Term; Declassifications []string; Assumptions []tcb.Entry; RefModels []tcb.Entry; Anchors []coreir.AnchorKey }`
    - `func ElaborateSpecs(prog *coreir.Program, depVSums map[string]*tcb.VSum) ([]SpecObligation, error)` — purely static unfolding of `VerifyXxx` and standard/custom Go helpers from Core Go IR (**zero codegen / zero untrusted Go execution**).
    - `func CheckCertificates(env *kernel.Env, specs []SpecObligation, certPaths []string) ([]kernel.Theorem, error)` — verifies emitted certificates purely statically in CI and rejects any proof using a 1-trace `AssumeContract` in a `Rung123KSafety` / `Rung3HyperRefines` obligation.
  - Package `tcb`:
    - `type Entry struct { Kind string; Symbol string; Detail string }` (`Kind`: `Assume`, `AssumeContract`, `AssumeRelContract`, `Declassify`, `RefModel`, `Fairness`, `NoOOM`, `PtrSize`, `OpSemExt`)
    - `type SpecMeta struct { Name string; Fairness string; Declassifications []string; Assumptions []Entry; RefModels []Entry }`
    - `type Manifest struct { KernelVersion string; LowererVersion string; Foundations []string; Entries []Entry }`
    - `type VSum struct { PkgPath string; Contracts map[string]ContractSummary; CertHashes []string; Manifest Manifest }`
    - `func BuildManifest(pkgPath string, ptrSize int, specs []SpecMeta, depVSums map[string]*VSum) Manifest`
    - `func FormatReport(m Manifest) string`
    - `func CheckLock(m Manifest, lockPath string) error` (fails with exact added/removed/changed diff on mismatch)

- [ ] **Step 1: Write failing tests**
  - `src/cmd/verify/internal/elab/elab_test.go`: tests static unfolding of `v.Safety`, `v.NonInterference` (with `Declassify`), `v.Eventually`, `v.Refines`, and a custom user helper wrapping `ForAll2`; tests rung classification never silently downgrades `Eventually` or `Refines`; tests anchor-mismatch error propagates cleanly as structured JSON diagnostic (Review Focus #5).
  - `src/cmd/verify/internal/tcb/tcb_test.go`: tests `BuildManifest` transitively collects assumptions from dependency `.vsum`s, includes `propext`/`Quot.sound`/`Classical.choice` in `Foundations`, and `CheckLock` fails whenever an `Assume`, `Declassify`, `AssumeContract`, or `Fairness` entry is added, removed, or altered (Review Focus #4).
- [ ] **Step 2: Run tests to verify failure**
  - Run: `go test -v cmd/verify/internal/elab cmd/verify/internal/tcb`.
  - Expected: FAIL.
- [ ] **Step 3: Implement `elab/{spec.go,prove.go}`, `tcb/tcb.go`, and wire into `cmd/verify/main.go` and `cmd/go/internal/verify/verify.go`**
  - Enforce Decision 2A strictly: `-mode=prove` without `-gen-certs` never compiles or executes `*_proof.go`; it statically elaborates `*_verify.go` from `.vir` and checks certificates via `elab.CheckCertificates`. `-gen-certs` compiles and runs `*_proof.go` to emit certificates.
- [ ] **Step 4: Run tests to verify pass**
  - Run: `go test -v cmd/verify/internal/elab cmd/verify/internal/tcb && go build cmd/verify cmd/go`.
  - Expected: PASS.
- [ ] **Step 5: Commit**
  - `git add src/cmd/verify/internal/elab src/cmd/verify/internal/tcb src/cmd/verify/main.go src/cmd/go/internal/verify/verify.go && git commit -m "feat(verify): add static spec elaborator, cert checking, and TCB assume-lock"`

---

### Task 10: Phase 1 End-to-End Acceptance Suite (All 4 Property Classes)

**Files:**
- Create: `src/cmd/verify/testdata/acceptance/go.mod`
- Create: `src/cmd/verify/testdata/acceptance/ringbuf/{ringbuf.go,ringbuf_verify.go,ringbuf_proof.go,ringbuf.vcert,verify.assumptions.lock}`
- Create: `src/cmd/verify/testdata/acceptance/tenant/{tenant.go,tenant_verify.go,tenant_proof.go,tenant.vcert,verify.assumptions.lock}`
- Create: `src/cmd/verify/testdata/acceptance/tenant_neg/{tenant_neg.go,tenant_neg_verify.go,tenant_neg_proof.go}` (negative Refinement Paradox test)
- Create: `src/cmd/verify/testdata/acceptance/pipeline/{pipeline.go,pipeline_verify.go,pipeline_proof.go,pipeline.vcert,verify.assumptions.lock}`
- Create: `src/cmd/verify/testdata/acceptance/kvmap/{kvmap.go,kvmap_verify.go,kvmap_proof.go,kvmap.vcert,verify.assumptions.lock}`
- Test: `src/cmd/verify/acceptance_test.go`

**Interfaces:**
- Consumes: built `go` + `cmd/verify` + `cmd/compile` toolchain and `misc/go-verify` shim module (Tasks 1–9).
- Produces: End-to-end verified Phase 1 proofs covering all 4 property classes plus negative soundness gates and production binary equivalence check.

- [ ] **Step 1: Write the 4 acceptance fixtures + negative tests + `src/cmd/verify/acceptance_test.go`**
  - `ringbuf`: concurrent mutex-protected bounded ring buffer — `VerifyRingBufSafety` proved panic-free, data-race-free, invariant-preserving across all interleavings.
  - `tenant`: tenant-isolated request handler with explicit `verify.Declassify` — `VerifyTenantIsolation` proved noninterferent under `verify.AssumeContract`-free pure/verified code (and locked with `verify.assumptions.lock` listing the `Declassify`).
  - `tenant_neg`: same 2-safety spec calling an unverified dependency with only a 1-trace `verify.AssumeContract` — `acceptance_test.go` asserts `go verify -mode=prove` **fails** with an explicit Refinement Paradox diagnostic (Review Focus #4).
  - `pipeline`: concurrent producer/consumer channel pipeline — `VerifyPipelineDelivers` proved `Eventually` delivers all items under `Concurrent(WeakFair)` — and `acceptance_test.go` asserts the same theorem **fails** under `Concurrent(NoFairness)`.
  - `kvmap`: concurrent mutex/atomic-backed key-value map — `VerifyKVRefinesModel` proved `Refines(impl, atomicGoModel)` against an executable sequential Go reference model.
  - `TestAcceptanceAssumeLockDrift`: mutates a copy of `tenant`'s `verify.assumptions.lock` (removes the `Declassify` entry) and asserts `go verify -assume-lock=...` fails (Review Focus #4).
  - `TestAcceptanceProductionGoBuildIdentical`: runs stock `go build` / fork `go build` on each acceptance package (with `*_verify.go` and `*_proof.go` present) and asserts `//go:build verify` excludes them completely with identical binary SHA-256 against a temp copy containing only the production `.go` files (Review Focus #1).
- [ ] **Step 2: Run acceptance test to verify failure before generating proofs/certs**
  - Run: `go test -v cmd/verify -run=TestAcceptance`.
  - Expected: FAIL (missing `.vcert` certificates / proofs not yet generated).
- [ ] **Step 3: Author `*_proof.go` proof builders, generate certificates with `go verify -mode=prove -gen-certs`, and record reviewed `verify.assumptions.lock` files**
  - Verify CI mode (`go verify -mode=prove -assume-lock=verify.assumptions.lock` without `-gen-certs`) passes deterministically offline with zero execution of `*_proof.go`.
- [ ] **Step 4: Run full Phase 1 verification**
  - Run: `go test -v cmd/verify -run=TestAcceptance && go test cmd/compile/internal/verifyir cmd/go/internal/verify cmd/verify/...`.
  - Expected: PASS across all 4 positive proofs, both negative soundness checks (`tenant_neg`, `NoFairness`), `-assume-lock` drift check, and production binary SHA-256 equivalence check.
- [ ] **Step 5: Commit**
  - `git add src/cmd/verify/testdata/acceptance src/cmd/verify/acceptance_test.go && git commit -m "test(verify): add Phase 1 4-property end-to-end acceptance suite"`

---

## Phase 1 Self-Review Notes

- **Spec coverage:** Every item in Spec Section 6 (Phase 1) maps to a task: shim module (Task 1), `-verifyir` hook & binary equivalence (Task 2), `go verify` / `cmd/verify` / `.vsum` / `cmd/dist` (Task 3), Core Go IR & structural anchors (Task 4), reference interpreter diff-testing (Task 5), pure-Go CIC-lite DTT kernel with Lean's 3 foundations (Task 6), formalized Core Go operational semantics (Task 7), zero-axiom direct/stratified `csl`/`rel`/`live` libraries (Task 8), split elaboration + TCB report + `-assume-lock` (Task 9), and the 4-property acceptance suite + negative soundness tests (Task 10).
- **Decisions reflected:** `1B` (Task 1), `2A` (Tasks 3 & 9), `3A` (no `src/runtime`/`src/sync` edits in any task), `4A` (Task 1 & Task 9), opaque-by-default cross-package deps (Task 3), Lean's 3 foundations (Task 6 & Task 9).
- **Deferred to later phases (by spec):** Rung 1 concurrency instrumentation via overlays/`-verifycheck` (Phase 2), Rung 2 proof-producing VCGen/decision procedures/optional SMT (Phase 3), full impredicative Iris COFEs + general prophecy variables + Fairis/Trillium metatheory (Phases 3–4), full Go coverage & Kubernetes/Agent Substrate case studies (Phase 4).
