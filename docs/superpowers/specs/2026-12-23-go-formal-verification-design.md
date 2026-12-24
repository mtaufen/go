# Go-Native Formal Verification System — Architecture & Design

**Date:** 2026-12-23
**Repository:** `mtaufen/go` (fork of upstream Go `master`)
**Status:** Ready for Approval (builder check completed)

---

## 1. Intent and the Why

Modern formal verification of real systems suffers from a painful **multi-tool extraction treadmill**: teams either extract Go code out into an external theorem prover (e.g., Goose/Perennial/Holt extracting to Lean), maintain a separate TLA+ specification validated loosely against runtime traces, or glue external SMT solvers together with brittle, nondeterministic AI agent scripts. Every boundary between tools introduces translation bugs, model-to-code drift, and high adoption friction.

Meanwhile, AI agents have changed the economics of formal methods: writing large internal proofs is increasingly automatable, which shifts the true bottleneck to **operator clarity** — the human engineer must be able to read a specification and immediately know what it guarantees, while relying on a rock-solid, deterministic mathematical checker to verify whatever proofs agents or automated solvers produce (or surface concrete counterexamples when code or specs are wrong).

This design pulls the entire formal verification workflow **natively into Go**:

- **Zero extraction, zero model drift:** verification operates directly on `cmd/compile`'s own Unified IR and Go's own stdlib/toolchain.
- **Idiomatic Go feel:** specifications and proofs are written as ordinary Go using an importable `verify` package (`github.com/mtaufen/go-verify`, designed for clean future stdlib adoption) — no new language keywords, no comment-embedded DSLs.
- **Scales from greenfield to messy brownfield:** incrementally adoptable in large, existing repositories (such as Kubernetes or Agent Substrate) without rewriting dependencies or altering production builds.
- **Upstreamable to Go:** self-contained in pure Go with zero mandatory C++ dependencies in the trusted core, deterministic offline CI execution, and bit-for-bit identical production binaries to mainline Go.

---

## 2. Goals, Non-Goals, and Anti-Goals

### Goals
1. **Broad, extensible property coverage:** prove 1-safety (panic/race freedom, invariants, Holt-style self-checking workloads), $k$-safety / 2-safety hyperproperties (noninterference, declassification, constant-time, determinism, idempotence, fault isolation), liveness under explicit fairness (`Eventually`, `LeadsTo`), refinement against executable Go reference models, resource bounds (`ZeroAlloc`, step bounds), and custom user-defined domain properties.
2. **Progressive verification ladder:** the *exact same* Go specification runs from Day 1 as an executable/instrumented check (finding real bugs on unverified brownfield code), escalates to automated modular proof discharge, and culminates in full kernel-checked mathematical proofs.
3. **Incremental brownfield scalability:** verify one package or critical subsystem inside a huge repository alongside unverified dependencies, `unsafe`, `reflect`, syscalls, and external services via explicit, audited trust boundaries.
4. **Zero-impact production builds:** `go build` produces byte-for-byte identical binaries to mainline Go.
5. **Agent-ready, CI-deterministic workflow:** AI agents can freely search for proofs or counterexamples in a fast loop, but CI verification (`go verify`) is 100% deterministic, offline, parallel, and cached — never trusting an agent or external solver.

### Non-Goals
1. **Verified compiler backend (CompCert-style):** we do not formally verify `cmd/compile`'s SSA optimization passes, register allocator, linker, or CPU instruction lowering. Our trusted semantics lives at Core Go IR lowered from Unified IR (validated continuously via differential testing).
2. **New Go language keywords or grammar changes:** all specs and proofs use standard Go syntax.
3. **Full automatic proof synthesis for undecidable global theorems:** deep distributed/concurrent invariants, prophecy witnesses, and ranking functions may require human or AI-agent proof authoring in `*_proof.go`.
4. **Automatic verification of arbitrary `unsafe`, `reflect`, CGO, or OS kernels:** these cross explicit, audited modeling boundaries (reference implementations, operational-semantics extensions, or `Assume` contracts).

### Anti-Goals (Failure Modes Even If Technically Working)
1. **Silent weakening or invisible TCB:** silently dropping liveness to bounded checking, silently lifting 1-trace `Assume`s into 2-safety proofs, or letting an AI agent sneak in a new/weakened axiom undetected.
2. **Breaking upstream Go builds:** requiring brownfield repos like Kubernetes to abandon mainline `go build` to adopt incremental verification.
3. **Cluttering production `.go` files:** forcing proof annotations, ghost code, or magic comments into production source files.
4. **Brittle line-number proof anchoring:** proofs shattering whenever unrelated lines are inserted or code is formatted.
5. **External C++ dependencies in the trusted core:** pulling Z3/cvc5/Lean into the Trusted Computing Base (TCB), undermining upstreamability and deterministic builds.

---

## 3. Hard Constraints

1. **Bit-for-bit production binary equivalence (through Phase 2):** `go build` in our fork must produce byte-for-byte identical SHA-256 binaries to unmodified upstream mainline Go. Production `.a` export archives and production `src/runtime`/`src/sync` builds must not be perturbed (no inline `race.Enabled`-style `const Enabled = false` hooks in `src/runtime` or `src/sync` that shift DWARF/pclntab or inlining budgets).
2. **Full mainline Go toolchain compatibility (`build`, `test`, `mod tidy`, `mod vendor`, `gopls`):** `*_verify.go` and `*_proof.go` files carry `//go:build verify` and import a tiny, zero-dependency, real Go shim module (e.g., `github.com/mtaufen/go-verify`, imported as `verify`, with subpackage `.../proof`), recognized natively by our fork. Stock upstream `go build`, `go test`, `go mod tidy`, `go mod vendor`, and `gopls` all succeed with zero errors today, while migrating to stdlib `import "verify"` if upstreamed later is a one-line import rename.
3. **Pure-Go, zero-dependency TCB:** the Trusted Proof Kernel (`cmd/verify` kernel package) and Core Go IR semantics are written entirely in pure Go with no external binaries or C++ libraries required to check proofs.
4. **Strict 3-role separation:**
   - **Spec Surface** (operator-readable Go — audited by humans)
   - **Trusted Checker** (small pure-Go proof kernel + Core Go IR semantics — defines truth)
   - **Untrusted Finders** (instrumented model checking, PBT/fuzzing, decision procedures, optional SMT solvers, AI agents — zero trust; every bug is a concrete trace and every proof passes the Trusted Checker)

---

## 4. Approaches Considered and Architectural Choice

Three weak paths were eliminated early:
- *External extraction (e.g., Goose/Holt → Lean or TLA+ trace checking):* perpetuates the multi-tool extraction treadmill, model drift, and external toolchain dependency.
- *Dynamic/instrumented checking only (PBT, `synctest`, Antithesis-style simulation):* valuable for bug finding, but cannot prove unbounded safety, 2-safety, or liveness.
- *Type-system-only verification (Rust-style borrow checking / refinement types):* cannot express arbitrary distributed protocols, liveness under fairness, or contextual refinement without heavy new Go syntax.

Three serious Go-native architectures were evaluated:

| Approach | Core Idea | Strengths | Trade-offs |
|---|---|---|---|
| **1. Native SMT / Separation-Logic Verifier** | Lower Unified IR → SL/Permission VCs → SMT (Verus/Gobra style) | Highest local automation, small annotations, fast SMT counterexamples | Hard ceiling on higher-order Go (interfaces/closures, Raft-level ghost state, fairness liveness); SMT trigger brittleness; large C++ TCB if external solver is trusted |
| **2. Pure-Go Proof Kernel Only** | Embed small HOL/DTT kernel + Higher-Order CSL in Go; agents write proofs | Unbounded mathematical power across all property classes; tiny pure-Go TCB; upstream-friendly | Steep upfront build; verbose proofs without automation; zero Day-1 bug-finding on unverified brownfield repos |
| **3. Unified Go Spec Surface + 3-Rung Verification Ladder *(Selected)*** | One composable Go `verify` spec API lowered from Unified IR, backed by Rung 1 (Instrumented Checking), Rung 2 (Certified Automation), and Rung 3 (Pure-Go Trusted Kernel) | Day-1 brownfield bug-finding (Rung 1), 80% boilerplate automation without expanding TCB (Rung 2), 100% mathematical expressiveness & soundness (Rung 3); zero extraction or model drift | Broadest total scope — must be engineered cleanly around one shared IR/semantics core and delivered in disciplined vertical phases |

**Chosen Architecture:** **Approach 3**, built **bottom-up (Phase 1 = Foundation First)** — locking down the `verify` spec surface, `go verify` + `cmd/compile -verifyir` plumbing, Core Go IR semantics + reference interpreter, and Rung 3 pure-Go Trusted Proof Kernel first, before layering Rung 1 instrumented concurrency checking (Phase 2) and Rung 2 certified automation (Phase 3).

---

## 5. System Architecture (End-to-End)

```
  Production *.go        *_verify.go (specs)        *_proof.go (proofs/hints)
  (untouched!)           (//go:build verify)        (//go:build verify)
        │                        │                          │
        ├────────────────────────┴──────────────────────────┤
        │ [go build: ignores //go:build verify → EXACT mainline binary]
        │
        ▼ [go verify: action graph in cmd/go/internal/work + build cache]
  cmd/compile -verifyir=<pkg.vir>
  (emits full Unified IR before inlining/escape/codegen; production .a untouched)
        │
        ▼
  cmd/verify — Lowering to Core Go IR  ◄──►  Executable Reference Interpreter
  (DRF-SC + SC atomics, fixed-width ints,     (continuously diff-tested against
   defer/panic/recover, nondet map/select)     compiled Go on src/test/)
        │
        ├────────────────────────┬──────────────────────────┐
        ▼                        ▼                          ▼
  RUNG 1 (Untrusted)       RUNG 2 (Untrusted)         RUNG 3 (TRUSTED CORE)
  Instrumented Checking    Certified Automation       Pure-Go Proof Kernel
  - Scheduler/mutex/map/   - Modular VCGen from       - Tiny DTT/HOL kernel
    select hooks             Core Go IR                 (~3-5k LoC pure Go)
  - PCT + DPOR + Fuzz/PBT  - Pure-Go certified        - Proved-sound libraries:
  - Fault-injecting net/os   decision procedures        • Go Operational Sem.
  - Runtime Assume fuzzing - Optional SMT emitting      • Higher-Order CSL
  - Bounded lasso liveness   kernel certificates        • Relational/2-Safety
                                    │                   • Fairness/Liveness
                                    └──── certificates ────►  │
                                                              ▼
                                                  Verification Summary (.vsum)
                                                  + Mandatory TCB/Assume Report
```

---

### 5.1 Go-Native Specification Surface (`github.com/mtaufen/go-verify`, imported as `verify`)

*(Design call / Decision 1B: publish the public API signatures as a tiny, zero-dependency real Go shim module — e.g., `github.com/mtaufen/go-verify`, imported as `verify`, with subpackage `.../proof` — recognized natively by `mtaufen/go`. Unlike stdlib `src/verify`, this keeps stock upstream `go build`, `go test`, `go mod tidy`, `go mod vendor`, and `gopls` working out of the box on brownfield repositories, while remaining a one-line import rename to stdlib `import "verify"` if upstreamed later.)*

#### File Layout & Package Rules
- **`*_verify.go`** (must include `//go:build verify`): Operator-authored specifications and executable reference models, normally in `package foo` (white-box) so stock `go/build -tags=verify` does not hit `MultiplePackageError` from a separate `package foo_verify` in the same directory. Black-box specs may live in a separate verification subpackage or `*_verify_test.go` (`package foo_test`) when desired. Top-level verification entry points have signature `func VerifyXxx(v *verify.V)`.
- **`*_proof.go`** (must include `//go:build verify`): Internal function contracts, ghost state, invariants, structural loop hints, and proof-builder programs that emit compact proof certificates. Typically authored or maintained by proof specialists or AI agents. Humans audit `*_verify.go` and the TCB report; they do **not** need to trust or manually audit `*_proof.go`.
- **Production `.go` files:** Remain 100% untouched.

#### Four Orthogonal Semantic Primitives
Rather than hardcoding a fixed menu of properties, `package verify` exposes **four orthogonal, composable primitives** over execution traces $\llbracket P \rrbracket_E$:

1. **Trace Quantification (arbitrary arity & alternation):**
   - `v.ForAll(env, func(r *verify.Run) { ... })` — universal quantification over executions ($\forall \tau \in \llbracket P \rrbracket_E$).
   - `v.Exists(env, func(r *verify.Run) { ... })` — existential quantification ($\exists \tau \in \llbracket P \rrbracket_E$).
   - Composable nesting / tuples (`ForAll2`, `ForAllK`, `ForAll` + `Exists`) express 1-trace properties, $k$-safety hyperproperties, $\forall\exists$ hyperliveness (e.g., Generalized Noninterference), and cross-program refinement between `impl` and `model`.
2. **Composable Execution Environments (the strength dial):**
   - `verify.Sequential()` — single-goroutine deterministic execution (modulo explicit nondeterminism).
   - `verify.Concurrent(opts...)` — arbitrary goroutine interleavings under DRF-SC + SC atomics, parameterized by explicit fairness options (`verify.NoFairness`, `verify.WeakFair`, `verify.StrongFair`).
   - `verify.Crashable(diskModel)` — adds crash-and-restart transitions $m \leadsto_c m'$ at any step (including during recovery) with explicit durability semantics (e.g., `fsync` barriers) and explicit OOM crash transitions.
   - `verify.AdversarialNet(netModel)` — message loss, duplication, reordering, partitions, and optional eventual-delivery fairness.
   - `verify.CostTracked(metrics...)` — instruments execution traces with step counts, allocation counts, or memory-access address sequences (`ObserveSteps`, `ObserveAllocs`, `ObserveMemAddrs`).
   - Environments compose cleanly (e.g., `verify.Concurrent(verify.WeakFair).With(verify.Crashable(fsModel), verify.AdversarialNet(netModel))`), enabling brownfield teams to dial guarantees up incrementally on the exact same spec.
3. **Trace & Temporal Predicates:**
   - Safety: `r.Assert(cond)`, `verify.NeverPanics()`, `verify.RaceFree()`, `verify.Always(pred)`.
   - Liveness / Temporal: `verify.Eventually(pred)`, `verify.LeadsTo(p, q)` ($p \leadsto q$), `verify.Until(p, q)`, `verify.Within(steps, pred)`.
4. **Observations, Declassification & Trust Boundaries:**
   - `r.Observe(vals...)` — projects externally visible outputs/events (for hyperproperties and refinement).
   - `verify.Declassify(expr)` — explicitly weakens noninterference by declaring information allowed to be reflected in public observations.
   - `verify.Assume(cond)` — scopes input preconditions or external assumptions; tracked explicitly in the TCB report.
   - `verify.AssumeContract(fn, contract)` / `verify.AssumeRelContract(fn, relContract)` *(Decision 4A)* — attaches 1-trace or relational ($k$-trace) contracts to unverified brownfield dependencies using **executable Go pre/postconditions plus a small fixed set of auditable ownership/effect qualifiers** (`Pure`, `Reads(args...)`, `Mutates(args...)`, `NoAliasRetain`, `ThreadSafe`). Every contract is concise and human-auditable in `verify.assumptions.lock` and 100% fuzzable by Rung 1. Stateful or concurrent external APIs (e.g., `*grpc.ClientConn`, `*sql.DB`) are modeled via executable Go `RefModel`s rather than raw separation-logic axioms.
   - `verify.RefModel(realFn, modelFn)` — substitutes a verifiable Go reference implementation for an unverified runtime/stdlib/third-party function (preferred over raw axioms because a real Go function is guaranteed inhabited and can be differentially tested against the real implementation).

#### Standard Convenience Helpers & User Extensibility
Standard properties are **ordinary Go functions in `package verify`** (not special compiler magic):
- `v.Safety(env, fn)` — Holt-style SCW (`ForAll(env, ...)` + `NeverPanics` + `RaceFree` + all `r.Assert` hold).
- `v.NonInterference(env, fn)` — 2-run hyperproperty (`ForAll2`: equal public inputs & declassified values ⇒ equal `Observe` streams).
- `v.Refines(env, implFn, modelFn)` — cross-program hyperproperty (`ForAll(env, impl)` paired with `Exists(Atomic(), model)` producing matching `Observe` traces; stronger variants preserve fairness/liveness, weaker variants allow stuttering or custom history relations).
- `v.Eventually(env, fn, pred)` — fair-trace liveness (`ForAll(env, ...)` with explicit fairness ⇒ `Eventually(pred)`).
- `v.Idempotent(env, fn)`, `v.ZeroAlloc(env, fn)`, `v.ConstantTime(env, fn)` — composed directly from the same primitives.

Teams write their own reusable Go verification libraries (e.g., `k8sverify.EventuallyConverges`, `storageverify.CrashConsistent`, `authverify.TenantIsolated`) using standard Go packages and modules.

#### Honest Rung-Capability Classification
When `cmd/verify` inspects a `VerifyXxx` spec, it statically classifies its quantifier and modality shape:
- **1-Safety / $k$-Safety / Cost-bounded:** directly supported by Rung 1 (execution/DPOR/fuzzing), Rung 2 (automated VCGen where decidable), and Rung 3 (kernel proofs).
- **Liveness (`Eventually`/`LeadsTo`):** Rung 1 runs bounded deadlock/lasso counterexample search (explicitly labeled *bounded check, not proof*); Rung 3 (and Rung 2 ranking automation) produces unbounded proofs.
- **Alternating $\forall\exists$ hyperliveness / general refinement:** Rung 1 requires an executable witness/oracle (e.g., Porcupine or trace validator) or skips with a clear diagnostic; Rung 3 checks full proofs unconditionally.

`go verify` **never** silently downgrades a property to a weaker check.

---

### 5.2 Compiler & Toolchain Integration

#### Touchpoints in `mtaufen/go`
1. **Zero-dependency `verify` shim module (`github.com/mtaufen/go-verify` + `.../proof`) + native toolchain recognition** — Defines the public Go API signatures for `*_verify.go` and `*_proof.go`. `mtaufen/go` recognizes this import path natively across `cmd/go`, `cmd/compile -verifyir`, and `cmd/verify`, while stock upstream Go tools resolve the shim module cleanly (including `go mod tidy` and `go mod vendor`).
2. **`src/cmd/compile/internal/base/flag.go`, `gc/main.go`, `noder/`** — Add an opt-in compiler flag `-verifyir=<path>`.
   - **Invariant:** When `-verifyir` is empty (every normal `go build` / `go test` invocation), `cmd/compile` executes zero new code paths and writes the exact same `.a` object and export data as mainline Go.
   - When `-verifyir=<path>` is set by `go verify`, right after `noder.LoadPackage` and `noder.MakeWrappers` (before inlining, devirtualization, escape analysis, or SSA codegen), the compiler serializes the package's **complete** typed Unified IR — including *all* function bodies (not only inlineable/generic ones), type definitions, interface method sets, closures, and symbol identities — to `<path>`.
3. **`src/cmd/go/internal/verify/` + `src/cmd/go/main.go` + `src/cmd/go/internal/work/`** — Add `go verify` subcommand:
   - Modeled on `cmd/go/internal/vet` (`VetAction`) and `cmd/go/internal/test`.
   - Automatically activates the `verify` build tag when loading target packages and discovers `*_verify.go` and `*_proof.go`.
   - Schedules a dedicated, parallel, content-addressed action graph in `cmd/go/internal/cache` (completely isolated from production build cache entries).
   - CLI interface:
     - `go verify [-mode=prove|check|all] [-run=Regexp] [-json] [-tcb-report] [-assume-lock=file] [-verify-include=pkg,...] [-gen-certs] [packages]`
   - **Split elaboration model in `-mode=prove` *(Decision 2A)*:**
     - **`*_verify.go` (trusted specs):** lowered **purely statically** from Unified IR (`.vir`) inside `cmd/verify` with zero codegen and zero arbitrary Go execution in the TCB. Pure spec helpers (e.g., `v.Safety`, `k8sverify.EventuallyConverges`) are statically unfolded into mathematical theorems.
     - **`*_proof.go` (untrusted proof builders/tactics):** compiled and executed as untrusted Go programs (analogous to `go test`) during proof authoring or regeneration (`-gen-certs`) to emit compact, self-contained **proof certificates** (cached or checked into the repo). In CI, `cmd/verify`'s Rung 3 kernel checks those certificates **purely statically** with zero untrusted code execution when certificates are up to date.
   - **Opaque-by-default unannotated dependencies:** Unannotated dependencies (no `*_verify.go`/`*_proof.go`, such as third-party modules, stdlib, `runtime`, `net`, or cgo) are **opaque by default** so verifying one leaf package never compiles `.vir` for the entire transitive closure. Callers either attach `AssumeContract`/`AssumeRelContract`, substitute a `RefModel`, or explicitly opt in to transparent cross-package verification (`verify.Transparent(depPkg)` / `-verify-include=pkg`), in which case `go verify` emits `.vir` for that dependency and `*_proof.go` may attach proved contracts and structural anchors to its functions (supporting read-only module caches).
   - For each package $P$:
     1. Ensures dependency Verification Summaries (`.vsum`) exist (building `.vir` only for explicitly opted-in transparent unannotated dependencies).
     2. Invokes `cmd/compile -verifyir=<P.vir>` (skipping codegen when checking existing proof certificates; compiling `*_proof.go` when regenerating certificates; compiling an instrumented verification binary via overlays / `-verifycheck` when `-mode=check` / Rung 1 is requested).
     3. Invokes `go tool verify` (`cmd/verify`) with a JSON config (analogous to `vet.cfg` / `unit.cfg` in `cmd/vet` and `cmd/export`), producing cached `<P.vsum>` and diagnostics.
4. **`src/cmd/verify/`** — New toolchain binary built by `src/cmd/dist` (added to `toolsIncludedInDistpack`). Houses:
   - Unified IR → Core Go IR lowerer and static spec elaborator
   - Core Go Reference Interpreter (for continuous differential testing)
   - Rung 1 instrumented test/model-checker orchestrator
   - Rung 2 certified automated prover
   - Rung 3 pure-Go Trusted Proof Kernel and proved-sound foundational logic libraries
5. **Production Binary Equivalence Gate:** Automated regression test in `src/cmd/verify/` compiling representative packages (including packages containing `*_verify.go` and `*_proof.go`) with our fork's `go build` vs. an unmodified upstream mainline toolchain, asserting byte-for-byte identical binary SHA-256 digests (enforced through Phase 2).

---

### 5.3 Core Go IR and Formal Operational Semantics

#### Why a Formal Core Go IR?
`cmd/compile`'s Unified IR preserves Go's full type resolution, generics instantiation, method wrappers, and desugaring, while still containing high-level compiler conveniences. `cmd/verify` lowers Unified IR into **Core Go IR** — a minimal, explicit, small-step operational language whose semantics is defined *once* and shared across the reference interpreter, Rung 2 VCGen, and Rung 3 kernel.

#### Mandatory Semantic Fidelity Rules (Avoiding Known Soundness Traps)
1. **Memory Model & Multi-Word Tearing:** Implements Go's official DRF-SC + SC-atomics model. Any unsynchronized conflicting memory access (data race) — including concurrent accesses to multi-word values (slices, strings, interfaces) — transitions immediately to **Undefined Behavior (`UB`)**. Because CSL ownership proves data-race freedom, verified code inherits sequential consistency soundly. `sync/atomic` operations have explicit SC-atomic transitions.
2. **Machine-Accurate Primitives:** Signed/unsigned integers are fixed-width two's-complement bitvectors (`int8`..`int64`, `uint8`..`uint64`, `uintptr`), with `int`/`uint`/`uintptr` width parameterized by target `PtrSize` (defaulting to current `GOARCH`, optionally verifiable for both 32-bit and 64-bit). Mathematical unbounded integers (`verify.Int`) exist explicitly in specs/proofs, never silently conflated with Go `int`.
3. **Control Flow (`defer`, `panic`, `recover`):** Each goroutine frame maintains an explicit LIFO `defer` stack and unwinding state, faithfully modeling `defer` mutation of named return parameters and `recover()` interception.
4. **Explicit Go Nondeterminism:** `map` iteration order and multi-ready `select` case selection are explicitly nondeterministic transitions in Core Go IR. (Consequently, a deterministic 2-safety property over code relying on `map` iteration order rightly fails to prove unless order-independent.)
5. **OOM and Crashes:** In `Crashable` environments, out-of-memory aborts and node failures are modeled as explicit crash transitions $m \leadsto_c m'$ (discarding volatile heap, retaining durable state per the disk/fsync model). In non-crash environments, "no runtime OOM abort" is surfaced explicitly in the TCB report.
6. **Continuous Semantic Validation (Preventing Drift):** Core Go IR comes with a pure-Go **Executable Reference Interpreter** (supporting seeded nondeterminism resolution). CI continuously runs differential tests comparing the reference interpreter against compiled Go binaries on Go's `test/` conformance suite for every supported construct, catching lowering bugs immediately.

---

### 5.4 Rung 3: Pure-Go Trusted Proof Kernel & Foundational Logic Stack

#### Trusted Kernel Design (~3–5k LoC Pure Go)
*(Design call: use a minimal **Dependent Type Theory (CIC-lite / Lean-style DTT)** kernel with inductive types, predicative universe hierarchy + impredicative/proof-irrelevant `Prop`, and definitional $\beta\iota\delta\zeta$-reduction, rather than simple HOL or FOL. Rationale: first-order logic cannot cleanly express Go interfaces, closures capturing mutable state, or Iris-style impredicative invariants; DTT gives higher-order logic, dependent specifications, inductive data/traces, and compact proof terms inside ~3–5k lines of pure Go.)*

- **LCF-style encapsulation:** Only the kernel package (`cmd/verify/internal/kernel`) can construct a validated `Theorem` value. No external code, Rung 2 decision procedure, or agent-written `*_proof.go` can forge a theorem except by feeding valid proof terms through the kernel's typechecker (or explicitly registering a tracked `Assume` axiom).
- **Baseline mathematical foundations:** Following Lean, the DTT kernel includes the three standard mathematical axioms (`propext`, `Quot` + `Quot.sound` yielding `funext`, and `Classical.choice`) as built-in kernel foundations. They are listed once in the kernel header of the TCB report and are not treated as user `Assume` entries in `-assume-lock`.
- **Deterministic & Fast:** Pure Go, zero external libraries, deterministic checking, parallel per-function proof checking across goroutines, with proof check results cached by content hash of `(function Core Go IR, imported contracts, proof term)` in Go's build cache.

#### Foundational Proved-Sound Logic Libraries (Verified *Inside* the Kernel, NOT Kernel Primitives)
Everything below is constructed as definitions and proved theorems *on top of* the tiny kernel — keeping the kernel TCB minimal. **Phase 1** delivers minimal, direct/stratified proved-sound versions (100% kernel-checked from Core Go operational semantics with zero logic axioms) sufficient to prove all 4 acceptance benchmarks, and **Phases 3–4** upgrade them to the full general frameworks once Rung 2 / tactic automation is available:
1. **Core Go Operational Semantics:** Formalized small-step transition relations $(e, m, g) \leadsto_t (e', m', g')$ and crash transitions $m \leadsto_c m'$, plus trace semantics $\llbracket P \rrbracket_E$.
2. **Higher-Order Concurrent Separation Logic (Iris-style):**
   - *Phase 1:* direct/stratified CSL with ownership, lock invariants, and an Adequacy Theorem lifting per-function modular Hoare triples to global multi-goroutine panic-freedom and data-race-freedom (zero logic axioms).
   - *Phases 3–4:* full step-indexed `iProp` COFEs, Ghost State via Partial Commutative Monoids (PCMs / Resource Algebras), and impredicative invariants for arbitrary stored closures and recursive interfaces.
3. **Prophecy Variables & Relational CSL (ReLoC-style):**
   - *Phase 1:* direct relational CSL for $k$-trace noninterference, declassification, and simulation-based concurrent refinement against sequential Go reference models.
   - *Phases 3–4:* general prophecy variables for future-dependent linearization points (e.g., lock-free queues, Raft leader election).
   - **Refinement Paradox Safeguard (Enforced by the Logic):** Relational ($k$-trace) proofs **cannot** invoke a 1-trace `AssumeContract`. Any external/unverified dependency used inside a 2-safety or hyperproperty proof must either be verified directly, replaced by a verified Go `RefModel`, or carry an explicit **relational contract** (`AssumeRelContract`).
4. **Fairness-Aware Liveness Logic (Fairis/Trillium-style):**
   - Parameterizes trace semantics with explicit fairness predicates (`WeakFair`, `StrongFair`, `EventualDelivery`).
   - *Phase 1:* direct well-founded ranking/progress proof rules under `WeakFair` sufficient for channel/goroutine delivery liveness.
   - *Phases 3–4:* full obligation / time-credit ghost resources for general compositional distributed liveness.
   - Surfaces the assumed runtime scheduler fairness explicitly in the TCB report (acknowledging that Go's real scheduler does not enforce strong fairness across all mutex/channel contention cases).

#### Proof Authoring & Structural Anchoring in `*_proof.go`
- Proofs live in `*_proof.go` files using Go builder/tactic combinators (from `github.com/mtaufen/go-verify/proof`) that compile and run as untrusted Go programs during proof authoring / `-gen-certs` to emit compact, self-contained proof certificates checked statically by `cmd/verify` (or reference certificates emitted by Rung 2).
- **Structural Anchors (Never Line Numbers):** When a proof attaches a loop invariant, ghost update, or cut-point inside a production function (or inside an explicitly opted-in transparent imported dependency) without editing production code, it anchors via `(PkgPath, FuncSym, StructuralPath)` — e.g., `proof.Loop(pkg.Func, 0)` (0th loop in function body), `proof.Label(pkg.Func, "retry")`, or `proof.Call(pkg.Func, "mu.Lock", 0)`. Formatting changes or unrelated edits outside the target construct never invalidate anchors; structural changes inside the function produce a clear anchor-mismatch error telling the engineer/agent exactly which loop/call moved.

---

### 5.5 Rung 2: Certified Automation (Untrusted Proof Producer)

Rung 2 eliminates the ~30:1 manual proof boilerplate (as observed in Holt/Lean) for routine code while **never expanding the TCB**:
1. **Modular VCGen:** Translates Core Go IR functions + package contracts into verification conditions for local safety, nil/bounds checks, bitvector arithmetic, separation-logic heap framing / mutex ownership, product-program 2-safety, and simple ranking-function liveness.
2. **Proof-Producing Pure-Go Engines (Default, Zero External Deps):**
   - Congruence closure + equality reasoning (emits DTT equality proof terms)
   - Linear integer/bitvector arithmetic & SAT (emits Farkas / LRAT certificates checked by Rung 3 kernel)
   - Separation-logic symbolic execution & frame inference (emits CSL proof terms directly)
3. **Optional Pluggable External SMT (Strictly Untrusted):**
   - Operators or AI agents may optionally configure an external proof-producing SMT solver (e.g., cvc5/Z3 via `-smt=...` emitting Alethe/LFSC proofs) during proof authoring or local checking.
   - Its proof certificate is translated and checked by the Rung 3 pure-Go kernel; the checked certificate can be cached/saved so CI runs without the external solver installed.

---

### 5.6 Rung 1: Instrumented Checking & Counterexample Finding

Rung 1 delivers immediate, Day-1 value on messy brownfield codebases (and fast spec debugging for humans and AI agents):
1. **Dedicated Instrumented Build Mode (`go verify -check`, *Decision 3A*):** Never active in `go build`, and introduces **zero** edits or inline `const Enabled = false` branches into production `src/runtime` or `src/sync` files (preserving strict byte-for-bit SHA-256 identity with unmodified upstream mainline Go through Phase 2). All instrumentation is injected exclusively during `go verify -check` via `-verifycheck` compiler instrumentation and/or `cmd/go` source overlays for `runtime`/`sync` (beyond `testing/synctest`) to intercept:
   - Goroutine creation & scheduler preemption points
   - `sync.Mutex`, `sync.RWMutex`, `sync.Cond`, `sync.WaitGroup` (solving `synctest`'s non-durable mutex blocking limitation)
   - `sync/atomic`, channels, `select` case selection, and `map` iteration order
2. **Systematic Concurrency & Input Exploration:** Combines Go's fuzzing/PBT input generation with **PCT (Probabilistic Concurrency Testing)** and **Stateless Model Checking (DPOR)** to systematically explore interleavings and produce minimal, deterministic, replayable counterexample schedules.
3. **Virtual Fault & Cost Models:** Pluggable in-process virtual `net` (drop/reorder/partition) and `os` (fsync-barrier crash-and-restart) harnesses, plus allocation/step/address tracking for `CostTracked` specs.
4. **Bounded Liveness & Multi-Run Hyperproperty Checking:**
   - Checks `Eventually` / `LeadsTo` via deadlock detection and bounded state-cycle (lasso) search, reporting concrete livelock/deadlock traces (explicitly labeled as bounded checks, never proofs).
   - Executes $k$-safety specs by running $k$ coupled executions (sharing public inputs, varying secrets/faults) and comparing `Observe` streams.
5. **Automatic `Assume` Contract Auditing:** For every `AssumeContract` / `AssumeRelContract` attached to an unverified brownfield dependency, Rung 1 automatically synthesizes runtime pre/post wrappers and fuzzes the real dependency against its assumed contract — catching false axioms early before proofs depend on them.

---

### 5.7 Brownfield Integration, Modularity, and TCB Governance

To scale into repositories like Kubernetes or Agent Substrate incrementally:

1. **Per-Package Modular Summaries (`.vsum`):** Each verified package caches a `.vsum` artifact in Go's build cache containing:
   - Verified exported function/interface contracts (1-trace and relational)
   - Content hashes of checked proof terms
   - Complete transitive set of assumptions / TCB entries
   - Downstream packages verify against a dependency's `.vsum` contracts without re-verifying the dependency's internals.
2. **Three-Tier Boundary Model for Unverified Code (stdlib, third-party, `unsafe`, `reflect`, syscalls):**
   - **Tier 1 — Go Reference Implementation (`verify.RefModel`, preferred):** Replace an unverified package/function (e.g., runtime semaphore, optimized encoding) with a simple, verifiable Go model. Because it is executable Go, it cannot be logically inconsistent (`false`), and Rung 1 differentially tests it against the real implementation.
   - **Tier 2 — Operational Semantics Extension:** Compositional state/transition extensions in Core Go IR for OS/runtime primitives (`net`, `os`/Linux filesystem + `fsync` + crash semantics, `time`).
   - **Tier 3 — Explicit Trusted Contracts (`verify.AssumeContract` / `verify.AssumeRelContract`):** Temporary or permanent contracts for unverified external code (e.g., gRPC, reflection-heavy serializers).
3. **Mandatory TCB & Assumptions Report + CI Locking:**
   - Every `go verify` run summarizes the exact TCB for each proved theorem:
     - Kernel version + Core Go IR lowering version + built-in mathematical foundations (`propext`, `Quot`/`Quot.sound`, `Classical.choice`)
     - All transitive `Assume` / `AssumeContract` / `AssumeRelContract` entries (with file/symbol locations)
     - All `RefModel` substitutions and operational-semantics extensions
     - Explicit environmental assumptions (scheduler fairness level, no-OOM assumption if non-crashable, target `PtrSize`)
   - **`-assume-lock=<file>`:** CI compares the computed TCB manifest against a checked-in, human-reviewed lockfile (e.g., `verify.assumptions.lock`). Any newly introduced or altered `Assume`, `Declassify`, or fairness assumption fails CI until explicitly reviewed and updated — preventing AI agents or refactorings from silently weakening guarantees.

---

### 5.8 AI Agent Authoring Workflow

AI agents are **strictly untrusted tooling outside `go verify`**:
1. Human operator writes (or reviews) a concise, clear `VerifyXxx` specification in `*_verify.go` and approves the initial `verify.assumptions.lock`.
2. Agent runs `go verify -mode=check -json` (Rung 1) first to catch real bugs or spec typos in seconds.
3. Agent generates/edits internal contracts and proofs in `*_proof.go`, calling `go verify -mode=prove -gen-certs -json` in a tight loop. Structured JSON diagnostics report exact failing subgoals, anchor mismatches, and unsatisfied Rung 2 VCs.
4. Once `go verify -mode=prove -assume-lock=verify.assumptions.lock ./...` passes (checking the emitted certificates purely statically), the agent commits `*_proof.go`, certificates (if checked in), and any real bug fixes. CI re-checks deterministically offline with zero LLM involvement and zero untrusted code execution.

---

## 6. Phased Delivery Roadmap & Phase 1 Target

Because this spans four deep subsystems, implementation proceeds in **four disciplined phases**, starting **bottom-up with Phase 1 (Foundation First)** to validate the hardest mathematical and compiler risks early.

### Phase 1 — Foundation First *(Immediate Implementation Target)*
**Goal:** Prove the compiler integration, Core Go IR semantics, and Rung 3 pure-Go Trusted Proof Kernel end-to-end across all four property classes on a clean core subset of Go.

1. **Toolchain & Spec Surface Plumbing:**
   - Zero-dependency `verify` shim module (`github.com/mtaufen/go-verify` + `.../proof`) recognized natively by `mtaufen/go`, with the 4 orthogonal primitives (`ForAll`/`Exists`, composable environments, trace/temporal predicates, `Observe`/`Declassify`/`Assume`/`AssumeContract`/`AssumeRelContract` per Decision 4A/`RefModel`) plus `Safety`, `NonInterference`, `Eventually`, and `Refines` helpers.
   - `cmd/compile -verifyir` opt-in full Unified IR dump (strictly no-op when unset).
   - `go verify` subcommand (`src/cmd/go/internal/verify`) implementing the split elaboration model (Decision 2A: static `.vir` lowering for `*_verify.go`; compiled-and-run certificate generation for `*_proof.go` + static certificate checking in CI), opaque-by-default unannotated dependencies with explicit opt-in transparent cross-package verification, `cmd/verify` dist tool, cached `.vsum` summaries, TCB report, and `-assume-lock`.
   - Automated **bit-for-bit production binary equivalence test** confirming `go build` matches unmodified upstream mainline Go byte-for-byte even when `*_verify.go`/`*_proof.go` exist in the package.
2. **Core Go IR (Phase 1 Subset) + Reference Interpreter:**
   - Supported Go subset: fixed-width integer/bool/string primitives (parameterized by `PtrSize`), structs, pointers, arrays/slices, functions, closures, basic interfaces & dynamic dispatch, `defer`/`panic`/`recover`, `go` goroutines, buffered/unbuffered channels, nondeterministic `select`, `sync.Mutex`, `sync/atomic`.
   - Pure-Go **Core Go Reference Interpreter** continuously differential-tested against compiled Go binaries on a curated subset of `test/` covering all Phase 1 constructs (including `defer` return mutation, panic/recover, integer overflow, and channel/mutex behaviors).
3. **Rung 3 Pure-Go Trusted Proof Kernel + Minimal Direct/Stratified Foundational Libraries:**
   - Minimal pure-Go DTT/CIC-lite kernel (`cmd/verify/internal/kernel`) with LCF-style `Theorem` abstraction, inductive types, universes, proof-irrelevant `Prop`, and Lean's 3 standard mathematical foundations (`propext`, `Quot`/`Quot.sound` yielding `funext`, `Classical.choice`).
   - Formalized Core Go IR operational semantics inside the kernel.
   - Minimal, direct/stratified proved-sound libraries (zero logic axioms, sufficient for the 4 acceptance benchmarks): (a) direct CSL (ownership, lock invariants, adequacy for panic/race freedom), (b) direct relational CSL (enforcing Trap #8: rejecting 1-trace `AssumeContract` inside 2-safety proofs) and simulation-based refinement, and (c) direct well-founded ranking/progress rules under `WeakFair`. Full impredicative Iris COFEs, general prophecy variables, and Fairis/Trillium metatheory land in Phases 3–4 once tactic/Rung 2 automation exists.
   - Parallel per-function proof checking + build-cache integration.
4. **Phase 1 End-to-End Acceptance Suite (4 Concrete Go Proofs):**
   - **1-Safety + Thread Safety:** Concurrent mutex-protected bounded ring buffer / counter — proved panic-free, data-race-free, and maintaining its invariant across all goroutine interleavings.
   - **2-Safety / Security:** Tenant-isolated request handler (or credential check) with explicit `Declassify` — proved noninterferent, **plus** a negative verification test confirming `go verify` rejects lifting a 1-trace `AssumeContract` into this 2-safety proof.
   - **Liveness:** Concurrent producer/consumer channel pipeline — proved `Eventually` delivers all items under explicit `Concurrent(WeakFair)` (and rejected under `Concurrent(NoFairness)`).
   - **Refinement:** Concurrent mutex/atomic-backed key-value map — proved `Refines(impl, atomicGoModel)` against an executable sequential Go reference model.

### Phase 2 — Rung 1 Instrumented Checker (Day-1 Brownfield Bug Finding)
- Instrumented concurrency build mode injected exclusively under `go verify -check` via `-verifycheck` compiler instrumentation and/or `cmd/go` source overlays for `runtime`/`sync` (zero edits to production `src/runtime`/`src/sync`, preserving Decision 3A strict upstream SHA-256 equivalence).
- PCT + DPOR schedule explorer integrated with Go's fuzzing/PBT engine and deterministic replayable counterexamples.
- Virtual fault-injecting `net` and crashable `os` harnesses; `CostTracked` hooks; bounded deadlock/lasso checking; automatic runtime fuzz-testing of `AssumeContract` entries.

### Phase 3 — Rung 2 Certified Automation
- Modular VCGen from Core Go IR.
- Pure-Go proof-producing decision procedures (congruence closure, linear arithmetic/bitvectors, SAT/LRAT, separation-logic frame inference) emitting Rung 3 kernel certificates.
- Optional pluggable external SMT adapter (Alethe/LFSC → Rung 3 kernel certificate verifier).
- Upgrade foundational libraries toward full step-indexed Iris `iProp` COFEs, general prophecy variables, and Fairis/Trillium compositional liveness.

### Phase 4 — Full Go Coverage & Brownfield Scale-Out
- Expand Core Go IR to full Go (`map` semantics, full generics, `range`-over-func, standard library `RefModel` suite, Linux `os`/`net` operational extensions, scoped `unsafe` patterns).
- Brownfield verification case studies on real components from Kubernetes and/or Agent Substrate.
- Agent authoring skills and structured diagnostic refinement.

---

## 7. Decisions Made vs. Left to the Builder

### Decided by Human Partner
- **Approach 3** (Unified Go Spec Surface + 3-Rung Progressive Verification Ladder), starting with **Phase 1 (Bottom-Up Foundation First)** after completing the full architecture spec.
- **Composable property primitives** in `package verify` rather than hardcoding 4 fixed properties; standard properties (`Safety`, `NonInterference`, `Eventually`, `Refines`) are ordinary Go helpers on top.
- **Strictly separate files (`*_verify.go` / `*_proof.go`)** (Option 1), keeping production `.go` files clean and production `go build` binaries bit-for-bit identical to mainline Go.
- **All 12 technical safeguards** (including `//go:build verify`, sidecar Unified IR caching, DRF-SC with data-race-as-UB, machine-accurate fixed-width integers + `defer`/`panic`/`recover` + nondeterministic `map`/`select`, DTT/HOL kernel for higher-order Go, prophecy variables, explicit fairness in TCB, relational-contract enforcement against the Refinement Paradox, TCB reporting + `Assume` fuzzing, dedicated Rung 1 concurrency instrumentation beyond `synctest`, executable reference interpreter diff-testing, and structural non-line-number proof anchors).
- **Decision 1B (`verify` shim module):** `*_verify.go`/`*_proof.go` carry `//go:build verify` and import a zero-dependency shim module (`github.com/mtaufen/go-verify`, imported as `verify`, with `.../proof`) recognized natively by `mtaufen/go` — preserving stock upstream `go build`, `go test`, `go mod tidy`, `go mod vendor`, and `gopls` compatibility.
- **Decision 2A (Split elaboration in `-mode=prove`):** `*_verify.go` specs are lowered purely statically from Unified IR (no untrusted code execution in the TCB); `*_proof.go` proof builders compile and run as untrusted Go programs to emit proof certificates checked statically by `cmd/verify` in CI.
- **Decision 3A (Strict upstream SHA-256 through Phase 2):** No inline `race.Enabled`-style hooks in production `src/runtime`/`src/sync`; Rung 1 instrumentation is injected exclusively under `go verify -check` via `-verifycheck` compiler instrumentation and/or `cmd/go` source overlays.
- **Decision 4A (`AssumeContract` / `AssumeRelContract` shape):** Executable Go pre/postconditions plus a small fixed set of auditable ownership/effect qualifiers (`Pure`, `Reads(args...)`, `Mutates(args...)`, `NoAliasRetain`, `ThreadSafe`). Stateful/concurrent external APIs use executable Go `RefModel`s.

### Design Calls Made Here (For Human Partner Review)
- **Compiler hook:** Opt-in `cmd/compile -verifyir=<path>` flag dumping full Unified IR right after `noder.LoadPackage` + `noder.MakeWrappers`, leaving production `.a` archives untouched.
- **Kernel formalism & baseline axioms:** Minimal Dependent Type Theory (CIC-lite / Lean-style DTT with inductive types and proof-irrelevant `Prop`) including Lean's 3 standard mathematical foundations (`propext`, `Quot`/`Quot.sound` yielding `funext`, and `Classical.choice`).
- **Phased foundational libraries:** Phase 1 builds minimal direct/stratified proved-sound libraries (zero logic axioms) sufficient for the 4 acceptance benchmarks, upgrading to full step-indexed impredicative Iris COFEs + general prophecy variables + Fairis/Trillium metatheory in Phases 3–4 once tactic/Rung 2 automation exists.
- **Cross-package unannotated dependencies:** Opaque by default (avoiding transitive `.vir` compilation across `runtime`/`net`/cgo), with explicit opt-in transparent verification (`verify.Transparent` / `-verify-include`) supporting cross-package proof anchors for read-only third-party modules.
- **CI axiom governance:** Explicit `-assume-lock=<file>` manifest flag in `go verify`.

### Explicitly Left to the Builder
- Internal binary/wire encoding of `.vir` (full Unified IR dump), proof certificates, and `.vsum` (verification summary) cache artifacts.
- Exact internal Go data structures, term representation, de Bruijn indexing, and hash-consing strategy for the DTT kernel.
- Exact internal representation of Core Go IR nodes and `pkgbits` reader/adapter plumbing.
- Concrete Go method signatures and ergonomic builder API of `github.com/mtaufen/go-verify/proof` (tactic/term constructors) and structural anchor path grammar.
- Exact JSON diagnostic schema for `go verify -json`.
- Internal package decomposition under `src/cmd/verify/internal/`.
