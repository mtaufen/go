# Go-Native Formal Verification — Phase 1B (Concrete Body Proofs & Bug-Catching Closure) Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Close the Phase 1 schema-vs-body gap so `elab/spec.go` emits concrete, hypothesis-free theorems over each package's actual embedded Go body (`InitSysConfig`, `StmtAssert`, `StmtObserve`), `*_proof.go` exhibits genuine invariants/noninterference/ranking/simulation proofs with zero logic axioms, and injecting real bugs into `ringbuf`, `tenant`, `pipeline`, or `kvmap` causes `go verify -mode=prove` to fail.

**Architecture:** Extends the existing Phase 1 foundation (`kernel`, `misc/go-verify/proof`, `opsem`, `elab`, and the 4 acceptance packages) with zero edits to `src/runtime` or `src/sync` and zero new axioms. `kernel` adds safe per-checker WHNF/defeq memoization; `proof` adds ergonomic named-binder builders; `opsem` adds `obs`, `StmtAssert`, `StmtObserve`, `InitSysConfig`, and the statement/call/heap stepping rules exercised by the 4 acceptance packages; `elab` embeds the `VerifyXxx` workload body alongside target functions and emits concrete hypothesis-free propositions with **no** outer unproved invariant/contract/ranking/simulation hypotheses.

**Tech Stack:** Pure Go (zero external dependencies in TCB), `cmd/verify/internal/{kernel,coreir,logic/opsem,logic/csl,logic/rel,logic/live,elab,tcb}`, `misc/go-verify/proof` (`go 1.24`, stdlib only).

**Spec:** [2026-12-23-go-formal-verification-design.md](file:///home/antigravity/mtaufen/go/docs/superpowers/specs/2026-12-23-go-formal-verification-design.md)

## Global Constraints

- **Zero edits to `src/runtime`, `src/sync`, or production `go build` paths:** byte-for-bit production binary SHA-256 identity preserved.
- **Zero logic axioms:** NO `AddAxiom` calls in `opsem`, `csl`, `rel`, `live`, or any `.vcert` file — only Lean's 3 built-in foundations (`propext`, `Quot.sound`, `Classical.choice`).
- **Zero external dependencies:** `misc/go-verify/go.mod` remains `go 1.24` stdlib-only (verified with `/usr/local/go/bin/go test -count=1 -v ./...`).
- **Decision 2A preserved:** CI mode (`go verify -mode=prove -assume-lock=verify.assumptions.lock`, without `-gen-certs`) checks `.vcert` certificates purely statically with ZERO execution of `*_proof.go`.
- **Trap #8 preserved:** `tenant_neg` continues to fail with `trap8_refinement_paradox`; `pipeline` under `NoFairness` continues to fail.
- **Branch discipline:** Stay on `feat/formal-verification` (do NOT merge to `master` or create a PR; push updates to `origin/feat/formal-verification`).

## Review Focus

1. **WHNF/defeq memoization soundness & race safety (`kernel`):** memoization must never conflate terms across different `localCtx` depths, universe instantiations, or `Env` states, and must remain 100% deterministic under `-race` and parallel `CheckBatch`. *(Pinned in Task 11.)*
2. **Named-binder de Bruijn index capture (`misc/go-verify/proof`):** nested `ForAll`/`Fun`/`Let` shadowing identical names must bind to the innermost variable and shift free outer variables accurately without silent mis-binding. *(Pinned in Task 11.)*
3. **Hypothesis-free concreteness (`elab`):** bare schema applications (`CSL.AdequacyInfTrace pTerm`, `Rel.ApplyRelContract pTerm`, `Live.LeadsToWFWeak pTerm`, `Rel.RefinesSim pTerm`) must ALL be **rejected** by `CheckCertificates` — only genuine proofs of the concrete embedded workload succeed. *(Pinned in Task 13.)*
4. **Silent `opsem` stuckness / vacuous truth:** an `InitSysConfig` or `StmtCall` / `StmtAssert` / `StmtObserve` rule that fails to step must not vacuously prove safety/noninterference/refinement — tests must exhibit concrete multi-step executions from `InitSysConfig` to completion (and to `SysConfigPanicked` when `r.Assert(false)` is executed). *(Pinned in Task 12 & Task 14.)*
5. **Live bug-catching sensitivity (`acceptance_test.go`):** mutating real production code (`ringbuf` removing `mu.Lock()`, `tenant` leaking `rec.Secret`, `pipeline` dropping `close(ch)` or sending fewer than `n` items, `kvmap` returning `v+1`) must cause **both** CI cert verification (stale `.vcert` mismatch) **and** `-gen-certs` (proof fails kernel typechecking) to fail. *(Pinned in Task 15.)*

## File Structure

- `src/cmd/verify/internal/kernel/check.go` (+ `kernel_test.go`) — per-`typeChecker` WHNF/defeq memoization & structural fast-path (race-safe, zero shared mutable state across goroutines).
- `misc/go-verify/proof/cert.go` (+ `proof_test.go`) — ergonomic named-binder DTT builders (`Scope`, `ForAll`, `Fun`, `Let`, `Arrows`, `Apps`, `Eq`, `And`, `Or`, `Not`, `Exists`) keeping zero external deps.
- `src/cmd/verify/internal/logic/opsem/opsem.go` & `trace.go` (+ `opsem_test.go`) — add `GlobalState.obs`, `StmtAssert`, `StmtObserve`, `InitSysConfig`, `StepAssertTrue`/`StepAssertFalsePanic`, `StepObserve`, and minimal `StmtCall`/`StmtDecl`/`StmtExpr`/`StmtFor`/`StmtClose`/slice-struct heap rules needed by the 4 acceptance workloads; zero `AddAxiom` calls.
- `src/cmd/verify/internal/elab/spec.go` & `prove.go` (+ `elab_test.go`) — embed `VerifyXxx` workload entry function alongside target functions (translating `r.Assert` → `StmtAssert`, `r.Observe` → `StmtObserve`) and emit concrete, hypothesis-free propositions for all 4 rungs; update `elab_test.go` and confirm bare schema constants fail.
- `src/cmd/verify/testdata/acceptance/{ringbuf,tenant,pipeline,kvmap}/*` — genuine zero-axiom `*_proof.go` body proofs, regenerated `.vcert` certificates, and verified `verify.assumptions.lock` files.
- `src/cmd/verify/acceptance_test.go` — add 4 live bug-injection tests covering both CI mode and `-gen-certs` mode.

---

### Task 11: Kernel Reduction Performance & Named-Binder Proof Builder

**Files:**
- Modify: `src/cmd/verify/internal/kernel/check.go`
- Test: `src/cmd/verify/internal/kernel/kernel_test.go`
- Modify: `misc/go-verify/proof/cert.go`
- Create: `misc/go-verify/proof/proof_test.go`

**Interfaces:**
- Consumes: existing `kernel` typechecker (`src/cmd/verify/internal/kernel/check.go`) and `misc/go-verify/proof/cert.go`.
- Produces:
  - Per-`typeChecker` WHNF memoization (keyed safely on `(ctxLen, termStringOrPtr)` or closed-term WHNF cache) and structural pointer/alpha fast-path in `isDefEq` (keeping `CheckBatch` strictly goroutine-local and race-free). Also confirm `maxReductionSteps` handles realistic multi-step `opsem` reductions cleanly (document or tune if needed without sacrificing non-termination protection).
  - Package `github.com/mtaufen/go-verify/proof`:
    - `type Scope struct { ... }` with `func NewScope() *Scope`, `func (*Scope) Bind(name string) *Scope`, `func (*Scope) Var(name string) Term` (returns de Bruijn `Var` index; panics/errors cleanly on unbound name via `LookupVar(name string) (Term, bool)`).
    - Named builders: `func ForAll(name string, dom Term, body func(x Term) Term) Term`, `func Fun(name string, dom Term, body func(x Term) Term) Term`, `func LetIn(name string, ty, val Term, body func(x Term) Term) Term` (using fresh unique placeholder or depth-aware de Bruijn resolution so nested shadowing works unambiguously without accidental variable capture!), plus `func Apps(fn Term, args ...Term) Term`, `func Arrows(tys ...Term) Term`, `func Shift(t Term, delta int) Term`.

- [ ] **Step 1: Write failing tests**
  - `kernel_test.go`: `TestWHNFMemoizationContextSafetyAndSpeed` — tests that reducing the same term under different `localCtx` bindings produces distinct, correct results (no cross-context cache pollution), and reduces a deeply shared let/nat expression well under `maxReductionSteps` while passing `-race`.
  - `misc/go-verify/proof/proof_test.go`: `TestNamedBinderBuildersAndShadowing` — builds nested `ForAll("x", A, func(x1 Term) Term { return ForAll("x", B, func(x2 Term) Term { return Apps(R, x1, x2) }) })`, asserts outer `x1` resolves to de Bruijn `Var(1)` and inner `x2` resolves to `Var(0)` (no capture!), plus `Fun`, `LetIn`, `Arrows`, `Apps`, and deterministic JSON round-trip.
- [ ] **Step 2: Run tests to verify failure**
  - Run: `/home/antigravity/mtaufen/go/bin/go test -v -race cmd/verify/internal/kernel -run=TestWHNFMemoization` and `/usr/local/go/bin/go test -v ./...` in `misc/go-verify`.
  - Expected: FAIL.
- [ ] **Step 3: Implement memoization in `check.go` and named-binder builders in `misc/go-verify/proof/cert.go`**
  - Keep `typeChecker`'s cache strictly local to a single `typeChecker` instance so `CheckBatch` remains lock-free and race-free.
  - Note: in `proof`, represent binder placeholders with a tiny negative/tagged sentinel `Var` index or unique `depth` counter resolved when closing each binder (so `body(x1)` receives `x1` tagged with binder depth `d`, converted to `Var(currentDepth - 1 - d)` inside the body — exact, O(1) to construct, zero capture!).
- [ ] **Step 4: Run tests to verify pass**
  - Run: `/home/antigravity/mtaufen/go/bin/go test -count=1 -race cmd/verify/internal/kernel && /usr/local/go/bin/go test -count=1 -v ./...` (in `misc/go-verify`).
  - Expected: PASS.
- [ ] **Step 5: Commit**
  - `git add src/cmd/verify/internal/kernel misc/go-verify/proof && git commit -m "feat(verify): add race-safe kernel WHNF memoization and named proof builders"`

---

### Task 12: Concrete `opsem` Init/Assert/Observe/Call Semantics

**Files:**
- Modify: `src/cmd/verify/internal/logic/opsem/opsem.go`
- Modify: `src/cmd/verify/internal/logic/opsem/trace.go` (only if `InitSysConfig` / observable trace helper fits cleanly)
- Test: `src/cmd/verify/internal/logic/opsem/opsem_test.go`

**Interfaces:**
- Consumes: `*kernel.Env` (Task 11), `*coreir.Program` (Task 4).
- Produces (ALL **zero `AddAxiom` calls**, pure definitions/inductives/theorems inside `*kernel.Env`):
  - Extend `GlobalState` with `obs : List Val` (initialized empty in `InitSysConfig`).
  - Extend `Stmt` with `StmtAssert (cond : Expr)` and `StmtObserve (vals : List Expr)`.
  - New `CoreGo.Step` constructors:
    - `StepAssertTrue`: evaluates `cond` to `ValBool true` → `StmtSkip`.
    - `StepAssertFalsePanic`: evaluates `cond` to `ValBool false` → `StmtPanic (ValString "assert failed")` (or dedicated panic payload).
    - `StepObserve`: evaluates `vals` and appends to `GlobalState.obs` → `StmtSkip`.
    - Minimal stepping rules needed for real acceptance workloads (`ringbuf`, `tenant`, `pipeline`, `kvmap`): `StmtDecl` (local var init), `StmtExpr`, `StmtFor` (eval cond → body+post or skip), `StmtCall` (direct/method lookup via `FuncLookupEq` with saved caller locals or explicit frame stack so callees return cleanly), `StmtClose`, buffered channel send/recv, `Mutex.Lock`/`Unlock`, `atomic.Int64.Add`/`Load`, and heap-backed struct/slice field read/write (keeping DRF-SC data-race-as-`UB` checks intact!).
  - New definition `CoreGo.InitSysConfig (p : Program) (entryId : Nat) : SysConfig` — starts thread `0` executing `entryId`'s body with empty `defers`, `PanicNone`, initialized globals, empty `obs`, empty mutexes/channels/pending accesses, and empty `vc`.
  - Document exact exported Go constant names and signatures in `task-12-report.md` for Tasks 13–14.

- [ ] **Step 1: Write failing tests in `src/cmd/verify/internal/logic/opsem/opsem_test.go`**
  - `TestOpSemZeroLogicAxioms` (still passes with zero `AddAxiom` calls).
  - `TestOpSemConcreteAssertObserveAndInit`: proves inside the kernel that:
    1. Starting from `InitSysConfig prog entryId`, `StmtAssert true` steps to `StmtSkip`.
    2. `StmtAssert false` steps to `StmtPanic` (and then `SysConfigPanicked`).
    3. `StmtObserve [v]` appends `v` to `GlobalState.obs`.
    4. A small `StmtCall` + `StmtFor` + `StmtDecl` sequence steps cleanly from `InitSysConfig` to `SysConfigDone` (non-vacuous!).
- [ ] **Step 2: Run tests to verify failure**
  - Run: `/home/antigravity/mtaufen/go/bin/go test -count=1 -v cmd/verify/internal/logic/opsem`.
  - Expected: FAIL (missing `StmtAssert`/`StmtObserve`/`InitSysConfig`).
- [ ] **Step 3: Implement the `opsem` extensions**
  - Keep all changes backwards-compatible with existing `csl`, `rel`, and `live` proofs — run `go test -count=1 cmd/verify/internal/logic/...` to confirm all 35+ existing library theorems stay green!
- [ ] **Step 4: Run tests to verify pass**
  - Run: `/home/antigravity/mtaufen/go/bin/go test -count=1 -v cmd/verify/internal/logic/... && /home/antigravity/mtaufen/go/bin/go vet cmd/verify/internal/logic/...`.
  - Expected: PASS (zero `AddAxiom` calls).
- [ ] **Step 5: Commit**
  - `git add src/cmd/verify/internal/logic/opsem && git commit -m "feat(verify): add InitSysConfig, StmtAssert, StmtObserve, and concrete call/loop rules to opsem"`

---

### Task 13: Concrete Hypothesis-Free Obligation Propositions in `elab`

**Files:**
- Modify: `src/cmd/verify/internal/elab/spec.go`
- Modify: `src/cmd/verify/internal/elab/prove.go`
- Test: `src/cmd/verify/internal/elab/elab_test.go`

**Interfaces:**
- Consumes: Task 12 `opsem` constants (`InitSysConfig`, `StmtAssert`, `StmtObserve`, `GlobalState.obs`, `ValidInfTrace`, `FairInfTrace`, `SysConfigUB`, `SysConfigPanicked`, `SysConfigDone`).
- Produces:
  - `EmbedTargetProgram` embeds target functions **plus** a synthesized workload entry function `entryFuncId` from `VerifyXxx`'s workload closure (mapping `r.Assert(cond)` → `StmtAssert`, `r.Observe(vals...)` → `StmtObserve`, `verify.Declassify(x)` → `x` while preserving `Declassifications` in `SpecObligation`).
  - Concrete, **hypothesis-free** `buildObligationProp` shapes (zero outer unproved `Inv`/`RelContract`/`rank`/`R`/`Simulates` hypotheses!):
    - `Rung123Safety`: `∀ tr, ValidInfTrace pTerm tr → tr 0 = InitSysConfig pTerm entryId → ∀ n, tr n ≠ SysConfigUB ∧ ∀ pv g, tr n ≠ SysConfigPanicked pv g` (since `StmtAssert false` transitions to `SysConfigPanicked`, this directly proves panic-freedom, data-race-freedom, AND all `r.Assert` hold!).
    - `Rung123KSafety` (`k=2`, noninterference): `∀ tr1 tr2, ValidInfTrace pTerm tr1 → ValidInfTrace pTerm tr2 → tr1 0 = InitSysConfig pTerm entryId → tr2 0 = InitSysConfig pTerm entryId → ∀ n1 n2, (obsAgree tr1 tr2 n1 n2)` (concrete observable equality over `GlobalState.obs` across both executions, with explicit `Declassify` values allowed in `obs` and zero outer `AssumeRelContract` hypothesis!).
    - `Rung3Liveness`: `∀ tr, FairInfTrace pTerm fairness (ProgAction pTerm A) tr → tr 0 = InitSysConfig pTerm entryId → ∃ n, TerminatedOK (tr n)` (where `TerminatedOK` holds when all threads exited cleanly without panic or UB — i.e., `tr` eventually finishes all deliveries and passes `r.Assert`, with `NoFairness` unprovable!).
    - `Rung3HyperRefines`: `∀ tri, ValidInfTrace pTerm tri → tri 0 = InitSysConfig pTerm implEntryId → ∃ trs, ValidInfTrace pTerm trs ∧ trs 0 = InitSysConfig pTerm modelEntryId ∧ ∀ n, obsMatches (tri n) (trs n)` (concrete `∃` witness trace of the embedded sequential Go model matching `impl`'s `GlobalState.obs`!).
  - Emit `entryFuncId` metadata alongside `target_program` in `cmd/verify -emit-target-info` (so `*_proof.go` reads exact `entryId`s cleanly via `proof.Builder`).

- [ ] **Step 1: Write failing tests in `src/cmd/verify/internal/elab/elab_test.go`**
  - Confirm `ElaborateSpecs` embeds `StmtAssert`/`StmtObserve` inside the workload entry function and emits hypothesis-free props (no outer `∀ I Inv`, no outer `AssumeRelContract`, no outer `∀ R Simulates`).
  - Confirm `CheckCertificates` **rejects** bare `CSL.AdequacyInfTrace pTerm`, `Rel.ApplyRelContract pTerm`, `Live.LeadsToWFWeak pTerm`, and `Rel.RefinesSim pTerm` with proposition-mismatch errors (Review Focus #3).
  - Confirm `TestMultiObligationSiblingTrap8AndTCB`, `TestDBExistsNotMisclassified`, `TestNonSpecVerifyFuncPreserved`, and `TestAnchorMismatchStructuredJSON` continue passing.
- [ ] **Step 2: Run tests to verify failure**
  - Run: `/home/antigravity/mtaufen/go/bin/go test -count=1 -v cmd/verify/internal/elab`.
  - Expected: FAIL (old schema props still emitted).
- [ ] **Step 3: Implement concrete workload embedding & hypothesis-free `buildObligationProp`**
  - Update `src/cmd/verify/main.go` `-emit-target-info` if needed to include entry function IDs (`implEntryId`, `modelEntryId`).
- [ ] **Step 4: Run tests to verify pass**
  - Run: `/home/antigravity/mtaufen/go/bin/go test -count=1 -v cmd/verify/internal/elab cmd/verify/internal/tcb && /home/antigravity/mtaufen/go/bin/go install cmd/verify cmd/go`.
  - Expected: PASS.
- [ ] **Step 5: Commit**
  - `git add src/cmd/verify/internal/elab src/cmd/verify/main.go && git commit -m "feat(verify): emit concrete hypothesis-free obligation propositions from embedded workloads"`

---

### Task 14: Concrete Zero-Axiom Body Proofs for `ringbuf`, `tenant`, `pipeline`, and `kvmap`

**Files:**
- Modify: `src/cmd/verify/testdata/acceptance/ringbuf/{ringbuf_proof.go,ringbuf.vcert,verify.assumptions.lock}`
- Modify: `src/cmd/verify/testdata/acceptance/tenant/{tenant_proof.go,tenant.vcert,verify.assumptions.lock}`
- Modify: `src/cmd/verify/testdata/acceptance/pipeline/{pipeline_proof.go,pipeline.vcert,verify.assumptions.lock}`
- Modify: `src/cmd/verify/testdata/acceptance/kvmap/{kvmap_proof.go,kvmap.vcert,verify.assumptions.lock}`
- Modify: `src/cmd/verify/acceptance_test.go` (update assertions if theorem shape/hash changes; verify ZERO `DeclAxiom`s and ZERO `UserAxioms()`!)

**Interfaces:**
- Consumes: Task 11 named-binder proof builders (`misc/go-verify/proof`), Task 12 `opsem` rules, Task 13 concrete hypothesis-free `SpecObligation.Prop` shapes.
- Produces: 4 genuine, zero-`DeclAxiom`, kernel-checked `.vcert` proofs generated by running `go verify -mode=prove -gen-certs` over the actual `*_proof.go` builders:
  1. `ringbuf`: exhibits a concrete system invariant (mutex protects `buf/head/tail/count`, `0 <= count <= len(buf)`) and proves every step from `InitSysConfig` preserves it without `UB` or panic (applying `csl.AdequacyInfTrace` to the concrete invariant, NOT leaving it as an outer hypothesis!).
  2. `tenant`: exhibits a concrete 2-trace proof from `InitSysConfig` showing equal observations (with `Declassify(resp.PublicLen)` recorded in `verify.assumptions.lock`).
  3. `pipeline`: exhibits a concrete ranking measure under `WeakFair` proving `LeadsTo` / termination (applying `live.LeadsToWFWeak` to the concrete ranking function, NOT leaving it as an outer hypothesis!).
  4. `kvmap`: exhibits a concrete simulation relation `R` matching `KVMap`'s `entries`/`count` against `AtomicKVModel` and constructs the `∃` model witness trace (applying `rel.RefinesSim` to the concrete `R`!).

- [ ] **Step 1: Verify existing `.vcert` files fail CI mode against Task 13's concrete props (RED)**
  - Run: `/home/antigravity/mtaufen/go/bin/go test -count=1 -v cmd/verify -run=TestAcceptancePositiveProofs`.
  - Expected: FAIL (old schema-application `.vcert`s rejected by `elab.CheckCertificates`!).
- [ ] **Step 2: Implement genuine concrete `*_proof.go` builders for `ringbuf`, `tenant`, `pipeline`, and `kvmap`**
  - Keep proofs readable using Task 11's named-binder helpers (`ForAll`, `Fun`, `LetIn`, `Apps`).
  - Zero `DeclAxiom`s! Only Lean's 3 standard foundations (`propext`, `Quot.sound`, `Classical.choice`).
  - Note: if a tiny adjustment in `ringbuf_verify.go` / `pipeline_verify.go` / `tenant_verify.go` / `kvmap_verify.go` is unnecessary, keep them untouched; update `verify.assumptions.lock` only for `kernel_hash` if changed.
- [ ] **Step 3: Regenerate all 4 `.vcert` certificates via `go verify -mode=prove -gen-certs`**
  - Run `go verify -mode=prove -gen-certs` on each of `ringbuf`, `tenant`, `pipeline`, `kvmap`.
- [ ] **Step 4: Run CI verification (`go verify -mode=prove -assume-lock=verify.assumptions.lock`, no `-gen-certs`) & `TestAcceptance`**
  - Run: `/home/antigravity/mtaufen/go/bin/go test -count=1 -v cmd/verify -run=TestAcceptance`.
  - Expected: PASS across all 4 positive concrete proofs, `tenant_neg` Trap #8 rejection, `pipeline` `NoFairness` rejection, `-assume-lock` drift, and `go build` SHA-256 identity.
- [ ] **Step 5: Commit**
  - `git add src/cmd/verify/testdata/acceptance src/cmd/verify/acceptance_test.go && git commit -m "feat(verify): prove concrete body theorems for ringbuf, tenant, pipeline, and kvmap"`

---

### Task 15: Live Bug-Injection Negative Acceptance Tests & Full Verification

**Files:**
- Modify: `src/cmd/verify/acceptance_test.go`

**Interfaces:**
- Consumes: Task 14 concrete verified acceptance packages (`ringbuf`, `tenant`, `pipeline`, `kvmap`).
- Produces: 4 live bug-injection subtests in `TestAcceptanceBugInjectionRejected` proving `go verify -mode=prove` catches real production bugs in **both** CI mode (stale `.vcert` rejected) and `-gen-certs` mode (existing `*_proof.go` fails kernel typechecking):
  1. `ringbuf_missing_lock`: remove `r.mu.Lock()` / `r.mu.Unlock()` from `Push` → rejected!
  2. `tenant_secret_leak`: return `rec.Secret` even when `rec.TenantID != req.CallerTenant` → rejected!
  3. `pipeline_missing_close`: remove `close(ch)` (or send `n-1` items) → rejected!
  4. `kvmap_wrong_value`: store `v + 1` instead of `v` in `KVMap.Put` → rejected!
  - Each subtest operates on an isolated `t.TempDir()` copy (never mutating checked-in fixtures) and asserts explicit non-zero failure in **both** CI mode and `-gen-certs` mode.

- [ ] **Step 1: Write `TestAcceptanceBugInjectionRejected` in `src/cmd/verify/acceptance_test.go`**
  - Copy each package + `go.mod` into `t.TempDir()`, apply the targeted single-line production mutation (verifying the mutation actually replaced text!), run CI mode (`-mode=prove -assume-lock=verify.assumptions.lock`, no `-gen-certs`) and assert failure, then run `-mode=prove -gen-certs` and assert failure (with diagnostic confirming proposition/proof/kernel rejection, NOT a Go syntax error!).
- [ ] **Step 2: Run `TestAcceptanceBugInjectionRejected` and confirm all 4 bug injections fail as expected**
  - Run: `/home/antigravity/mtaufen/go/bin/go test -count=1 -v cmd/verify -run=TestAcceptanceBugInjectionRejected`.
  - Expected: PASS (all 4 injected bugs rejected in both CI mode and `-gen-certs` mode!).
- [ ] **Step 3: Run full Phase 1 verification suite**
  - `/home/antigravity/mtaufen/go/bin/go test -count=1 -race cmd/verify/internal/kernel`
  - `/home/antigravity/mtaufen/go/bin/go test -count=1 cmd/verify/internal/... cmd/verify`
  - `/home/antigravity/mtaufen/go/bin/go test -count=1 cmd/go/internal/verify cmd/compile/internal/verifyir`
  - `/usr/local/go/bin/go test -count=1 -v ./...` (in `misc/go-verify`)
  - `/home/antigravity/mtaufen/go/bin/go vet cmd/verify/... cmd/go/internal/verify cmd/compile/internal/verifyir cmd/internal/verifyir`
- [ ] **Step 4: Commit**
  - `git add src/cmd/verify/acceptance_test.go && git commit -m "test(verify): add live bug-injection acceptance tests for all 4 property classes"`
