# Phase 3 (3A → 3B): Rung 2 Certified Automation & Foundational Logic Upgrades

> **For agentic workers:** Execute via `subagent-driven-development` on branch `feat/formal-verification`.
> **Hard invariants:**
> - **Zero TCB expansion:** `src/cmd/verify/internal/kernel/` is **UNTOUCHED** throughout Phase 3A & 3B. Every proof produced by Rung 2 (pure-Go engines OR external SMT adapter) MUST be emitted as a standard `kernel.Certificate` (`.vcert`) and verified 100% by `kernel.VerifyCert` with **zero `DeclAxiom`s** beyond explicitly declared spec assumptions (and only Lean's 3 standard foundations `propext`, `Quot.sound`, `Classical.choice`).
> - **Zero production perturbation:** Zero edits to `src/runtime`, `src/sync`, `src/internal/runtime/maps`, and bit-for-bit `go build -a -trimpath` SHA-256 identity preserved.
> - **Zero external dependencies:** `src/cmd/verify/internal/auto` and `misc/go-verify` remain strictly pure Go stdlib-only (`misc/go-verify/go.mod` stays `go 1.24`, zero deps).
> - **Checkpoint policy:** Complete **Phase 3A (Tasks 24–27)**, run final Phase 3A review + push `feat/formal-verification`, and **PAUSE at the Phase 3A checkpoint** before Phase 3B (Tasks 28–29).

---

## Architecture Overview

Phase 1 proved that our ~3.8k LoC pure-Go DTT kernel (`src/cmd/verify/internal/kernel`) and zero-axiom foundational libraries (`opsem`, `csl`, `rel`, `live`) can verify concrete Go programs across all 4 property classes — at the cost of ~500–10,000 lines of hand-built DTT term construction in `*_proof.go`.

**Phase 3 (Rung 2)** eliminates that manual proof boilerplate by building an **untrusted, proof-producing automation layer** (`src/cmd/verify/internal/auto`) that synthesizes compact, kernel-checkable DTT proof terms and `.vcert` certificates:

```
Core Go IR (.vir) + SpecObligation (elab)
        │
        ▼
  Rung 2 Untrusted Automation (src/cmd/verify/internal/auto)
  ├── dtt_emit.go  — DTT term & proof-term emitter + DeclDef interning
  ├── cc.go        — Congruence Closure (EUF) with Nieuwenhuis-Oliveras proof forests
  ├── sat.go       — Pure-Go CDCL SAT solver + RUP/resolution → DTT Classical.em proof compiler
  ├── lia.go       — Linear Nat/Int arithmetic (Farkas certificates → Nat.le/Nat.add DTT proofs)
  ├── bv.go        — Fixed-width CoreGo.BitVec solver (ground Eq.refl + bit-blasted SAT → DTT)
  ├── csl_frame.go — CSL separation-logic symbolic executor & frame inference → csl proof terms
  ├── vcgen.go     — Modular Core Go IR VCGen + automated trace/safety/2-safety/liveness/refinement synthesizer
  └── smt.go       — Optional pluggable external SMT adapter (SMT-LIB2 + Alethe/LFSC → DTT replay)
        │
        ▼  emits standard kernel.Certificate (.vcert)
  Rung 3 Trusted Proof Kernel (src/cmd/verify/internal/kernel — UNTOUCHED!)
```

---

# PART A: Phase 3A — Pure-Go Certified Automation & Pluggable External SMT (Tasks 24–27)

### Task 24: Proof-Producing Congruence Closure (EUF) & CDCL SAT-to-DTT Engine (`src/cmd/verify/internal/auto`)

**Files:**
- Create: `src/cmd/verify/internal/auto/dtt_emit.go` (clean DTT proof-term builders: `Eq.refl`, `Eq.symm`, `Eq.trans`, `Eq.rec`, `congrArg`, `congrFun`, `Classical.em` derived from `Classical.choice`/`propext`, `Not`/`False.rec`/`Or.rec`/`And.intro`/`And.rec`, `DeclDef` interning helper `CertBuilder`)
- Create: `src/cmd/verify/internal/auto/cc.go` (Union-Find + Congruence Closure with proof-forest explanation emitting minimal `Eq.symm`/`Eq.trans`/`congrArg`/`congrFun` DTT proof terms)
- Create: `src/cmd/verify/internal/auto/sat.go` (Pure-Go DPLL/CDCL SAT solver with 1-UIP conflict learning, resolution/RUP proof trace recording, and DTT proof-term compiler turning UNSAT resolution proofs into kernel-verified `False` terms via `Classical.em` + `Or.rec`)
- Create: `src/cmd/verify/internal/auto/cc_sat_test.go`

**Interfaces:**
- `type CertBuilder` (`AddDef`, `AddTheorem`, `BuildCert(kernelHash string) *kernel.Certificate`)
- `type CCGoal struct { Type kernel.Term; Premises []EqPremise; LHS, RHS kernel.Term }` → `ProveCC(env *kernel.Env, g CCGoal) (kernel.Term, error)` (returns a kernel-checkable proof term of `Eq Type LHS RHS`, verified in tests by `kernel.Check`)
- `type CNFGoal struct { Atoms []kernel.Term; Clauses [][]int }` (1-indexed signed literals) → `SolveAndProveUNSAT(env *kernel.Env, g CNFGoal) (sat bool, model []bool, proof kernel.Term, err error)` (when UNSAT, returns a kernel-checkable proof term of `Clause_1 → ... → Clause_m → False`!)

**Acceptance Criteria:**
- `TestCCTransitivitySymmetryCongruence`: proves multi-hop equality chains, symmetry, nested `f(g(a), h(b)) = f(g(c), h(d))`, and rejects unprovable equalities; every emitted proof term passes `kernel.Check` against `elab.DefaultLogicEnv()` with zero axioms beyond standard foundations!
- `TestCDCLSATAndProofEmission`: solves SAT instances (returning valid models), proves UNSAT instances (pigeonhole `PHP(3,2)`, multi-clause 1-UIP conflict graphs, tautology negation) and verifies every emitted DTT proof term through `kernel.Check` with zero `DeclAxiom`!
- `/home/antigravity/mtaufen/go/bin/go test -race -count=1 -v cmd/verify/internal/auto` PASS.

---

### Task 25: Proof-Producing Linear Arithmetic (LIA/Farkas) & Fixed-Width BitVector (`CoreGo.BitVec`) Solver

**Files:**
- Create: `src/cmd/verify/internal/auto/lia.go` (Linear arithmetic decision procedure over `Nat` with Farkas certificate extraction compiling linear combinations + `Nat.le`/`Nat.add` inequalities into kernel-verified DTT proof terms)
- Create: `src/cmd/verify/internal/auto/bv.go` (Fixed-width `CoreGo.BitVec` solver for `w8`/`w16`/`w32`/`w64`: fast ground evaluation via `Eq.refl`, symbolic bitvector equalities/inequalities/bitwise/add-sub via bit-blasting into `sat.go` + `Bool.rec` case-splitting into kernel-verified DTT proof terms)
- Create: `src/cmd/verify/internal/auto/lia_bv_test.go`

**Interfaces:**
- `type LinearExpr struct { Const int; Coeffs map[string]int }`
- `type NatIneq struct { LHS, RHS LinearExpr; Strict bool }` (`LHS <= RHS` or `LHS < RHS`)
- `ProveNatLIA(env *kernel.Env, vars []string, premises []NatIneq, goal NatIneq) (kernel.Term, error)` — proves `∀ vars, P1 → ... → Pk → Goal` (or refutes inconsistent `P1 ∧ ... ∧ Pk → False`) by compiling Farkas multipliers / concrete arithmetic normalization into `Nat.le.refl`, `Nat.le.step`, `Nat.le.addLeft`, `Nat.le.addRight`, `Nat.le.succBoth`, `Nat.rec`!
- `ProveBitVecEq(env *kernel.Env, width string, vars []string, lhs, rhs BVExpr) (kernel.Term, error)` and `ProveBitVecProp(env *kernel.Env, width string, vars []string, prop BVProp) (kernel.Term, error)` — proves ground and symbolic `CoreGo.BitVec` identities (e.g. `x ^ x = 0`, `(x & y) | (x & ~y) = x`, `(a + b) == (b + a)` for `w8`, modular overflow wraparound `255 + 1 == 0` in `w8`, bounds checks) verified 100% by `kernel.Check`!

**Acceptance Criteria:**
- `TestNatLIAFarkasAndBounds`: proves linear inequalities, transitivity, `a <= b ∧ b + 1 <= c → a < c`, loop-index bounds (`i < n ∧ n <= cap → i < cap`), and detects satisfiable counterexamples cleanly; all proofs pass `kernel.Check` with zero `DeclAxiom`!
- `TestBitVecGroundAndSymbolic`: proves ground `w8`/`w32`/`w64` arithmetic/overflow via `Eq.refl` AND symbolic `w8` bitwise/commutativity/cancellation identities via bit-blasted SAT → DTT; all proofs pass `kernel.Check` with zero `DeclAxiom`!

---

### Task 26: Modular Core Go IR VCGen, CSL Frame Inference & Automated Certificate Synthesizer

**Files:**
- Create: `src/cmd/verify/internal/auto/csl_frame.go` (CSL assertion normalization into flat separating-conjunction lists `CSL.Sep`, AC-matching frame inference `P ⊢ Q * Frame`, mutex/channel lock-invariant matching, emitting kernel-verified `CSL` proof terms using `csl`'s proved-sound theorems!)
- Create: `src/cmd/verify/internal/auto/vcgen.go` (Modular Core Go IR VCGen extracting safety VCs — nil/bounds/div-by-zero/panic-freedom/race-freedom — and relational 2-safety / refinement / liveness obligations from `coreir.Program` + `elab.SpecObligation`)
- Create: `src/cmd/verify/internal/auto/synth.go` (End-to-end Rung 2 automated prover `ProveObligations(env *kernel.Env, prog *coreir.Program, specs []elab.SpecObligation, opts Options) (*Result, error)` synthesizing complete, zero-`DeclAxiom` `kernel.Certificate`s for Core Go programs across Safety, 2-Safety NonInterference, Bounded/Ranking Liveness, and Sequential-Model Refinement, backed by `cc.go` / `sat.go` / `lia.go` / `bv.go` / `csl_frame.go` and verified directly through `elab.CheckCertificates`!)
- Create: `src/cmd/verify/internal/auto/vcgen_test.go`

**Interfaces:**
- `type Options struct { Timeout time.Duration; MaxSteps int; SMTCommand string; SMTArgs []string }`
- `type ObligationStatus struct { Name string; Proved bool; Engine string; FailingVCs []string; Duration time.Duration }`
- `type Result struct { Cert *kernel.Certificate; Statuses []ObligationStatus }`
- `ProveObligations(env *kernel.Env, prog *coreir.Program, specs []elab.SpecObligation, opts Options) (*Result, error)`
- `InferCSLFrame(env *kernel.Env, pre, want []kernel.Term) (frame []kernel.Term, proof kernel.Term, err error)`

**Acceptance Criteria:**
- `TestCSLFrameInference`: proves `P * Q * R ⊢ Q * (P * R)` and `PtsTo l1 v1 * PtsTo l2 v2 * Emp ⊢ PtsTo l2 v2 * PtsTo l1 v1` via `csl`'s AC/unit lemmas; every proof passes `kernel.Check`!
- `TestAutoSynthesizeZeroManualProof`: automatically proves real Core Go IR packages (safety/panic-freedom, 2-safety non-interference, arithmetic bounds, and refinement) with **ZERO manual `*_proof.go`**, producing `.vcert` certificates that pass `elab.CheckCertificates(env, specs, certPaths)` with **zero `DeclAxiom`s**!
- `TestAutoRejectsBuggyPrograms`: confirms Rung 2 fails cleanly with structured `FailingVCs` on buggy programs (panic, secret leak, refinement mismatch) and NEVER forges a certificate!

---

### Task 27: Wire Rung 2 into `go verify`, Pluggable External SMT Adapter (Alethe/LFSC), `proof` Tactics & Phase 3A Checkpoint Gate

**Files:**
- Create: `src/cmd/verify/internal/auto/smt.go` (Strictly untrusted pluggable external SMT adapter: emits SMT-LIB2 queries, invokes configured `-smt=<cmd>`, parses Alethe/LFSC proof steps — `resolution`, `trans`, `symm`, `cong`, `la_generic`/`farkas`, `refl` — and replays them through `cc.go`/`sat.go`/`lia.go` into kernel-checked DTT proof terms! Rejects invalid/forged SMT proofs cleanly!)
- Create: `src/cmd/verify/internal/auto/smt_test.go` (tests SMT-LIB2 emission, Alethe proof replay into `kernel.Check`, rejection of forged/unsound external solver proofs, and subprocess invocation using a Go helper test binary — zero external solver required in CI!)
- Modify: `misc/go-verify/proof/proof.go` (add lightweight Go 1.24 stdlib-only tactic step constructors `Auto()`, `ByCC()`, `ByLIA()`, `ByBV()`, `ByFrame()` for optional hybrid `*_proof.go` scripts)
- Modify: `src/cmd/go/internal/verify/verify.go`, `src/cmd/go/alldocs.go`, `src/cmd/go/internal/work/{action,exec}.go`, `src/cmd/verify/main.go` (add `-auto` and `-smt=<cmd>` flags; invoke `auto.ProveObligations` automatically in `-mode=prove` / `-mode=all` when obligations lack a pre-existing `.vcert`, and optionally emit cached `.vcert` under `-gen-certs`; report structured JSON diagnostics including `engine` and `failingVCs`; enforce `-assume-lock` and Trap #8!)
- Create: `src/cmd/verify/acceptance_auto_test.go` (Phase 3A Checkpoint Gate: runs `go verify -mode=prove -json` on packages **WITHOUT any `*_proof.go` or pre-built `.vcert`** across safety, 2-safety non-interference, arithmetic/BV bounds, refinement, plus negative bug-injection rejection, forged-SMT-proof rejection, `-assume-lock`, and `go build -a -trimpath` SHA-256 identity!)

**Acceptance Criteria (Phase 3A Checkpoint Gate):**
- `go install cmd/compile cmd/verify cmd/go`
- `go test -race -count=1 cmd/verify/internal/auto cmd/verify/internal/kernel` — PASS
- `go test -count=1 -v cmd/verify -run="TestPhase3A|TestPhase2A|TestPhase2B|TestAcceptance"` — ALL PASS
- `go test -count=1 cmd/go -run=TestDocsUpToDate` — PASS
- `go test -count=1 cmd/go/internal/verify cmd/compile/internal/verifycheck cmd/compile/internal/verifyir cmd/internal/verifycheck` — PASS
- `/usr/local/go/bin/go test -race -count=1 ./...` in `misc/go-verify` — PASS
- `git diff 729bdb9a..HEAD --name-only -- src/runtime src/sync src/internal/runtime/maps src/cmd/verify/internal/kernel misc/go-verify/go.mod` — **EMPTY**!
- **STOP at Phase 3A Checkpoint**, push `feat/formal-verification`, and report results to the user before Phase 3B (Tasks 28–29).

---

# PART B: Phase 3B — Foundational Logic Upgrades (After Phase 3A Checkpoint Approval)

### Task 28: Step-Indexed `iProp` COFE & Ghost State PCMs (Resource Algebras) in `src/cmd/verify/internal/logic/csl/`
- Upgrade `csl` (zero logic axioms, proved inside the untouched DTT kernel) with step-indexed `iProp` (`Nat → Prop`, downward-closed / later modality `▷`, Löb induction proved from `Nat.rec`), Partial Commutative Monoids (PCMs / Resource Algebras: `Auth`, `Excl`, `Frac`, `Agree`), ghost state allocation/update (`GhostOwn`, frame-preserving updates), and impredicative invariants for higher-order closures/interfaces.

### Task 29: Prophecy Variables (`rel`) & Fairis/Trillium Obligation/Time-Credit Liveness (`live`) + Phase 3B Acceptance Proofs
- Add general prophecy variables (`ProphID`, `NewProph`, `ResolveProph`) to `rel` (zero logic axioms) for future-dependent linearization points.
- Add Fairis/Trillium obligation & time-credit ghost resources to `live` (zero logic axioms) for compositional distributed liveness.
- Add Phase 3B acceptance proofs exercising ghost-state PCMs, prophecy-based linearization, and time-credit liveness.
