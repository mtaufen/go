# Phase 2: Rung 1 Instrumented Checker Implementation Plan (2A → 2B)

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.
>
> **Checkpoint Policy:** Execute **Phase 2A (Tasks 16–20)** first and stop at the Phase 2A checkpoint for user review before starting Phase 2B (Tasks 21–23) or pivoting to Phase 3.

**Goal:** Deliver Rung 1 (`go verify -mode=check` and `-mode=all`) — an untrusted, deterministic, pure-Go instrumented concurrency checker, multi-word vector-clock race detector, PCT+DPOR explorer, and replayable counterexample engine (Phase 2A), followed by virtual fault/cost/lasso/$k$-safety/`AssumeContract` harnesses (Phase 2B), with zero edits to `src/runtime`, `src/sync`, or production `go build` binaries.

**Architecture:** `go verify -mode=check` compiles and runs an instrumented verification binary using an opt-in, single-package compiler pass (`src/cmd/compile/internal/verifycheck`, invoked from one hook in `gc/main.go` plus minimal backend hooks in `walk`/`ssagen`; strictly a no-op when `-verifycheck` is unset) paired with a content-addressed `cmd/go -overlay` (`src/cmd/internal/verifycheck`) that adds `runtime/verifycheck_hooks.go`, `internal/runtime/maps/verifycheck_iter.go`, and AST-spliced guards in `sync/{mutex,rwmutex,cond,waitgroup,once}.go`. The deterministic turn-based scheduler, logical-object-ID vector-clock race detector, abort/drain protocol, PCT+DPOR explorer, and harnesses live in pure Go 1.24 stdlib-only `misc/go-verify/checkrt` (`github.com/mtaufen/go-verify/checkrt`).

**Tech Stack:** Go 1.28 compiler fork (`/home/antigravity/mtaufen/go/bin/go`), stock Go 1.24.3 (`/usr/local/go/bin/go`) for `misc/go-verify`, pure Go stdlib only (zero external or C++ dependencies).

**Spec:** [2026-12-23-go-formal-verification-design.md](file:///home/antigravity/mtaufen/go/docs/superpowers/specs/2026-12-23-go-formal-verification-design.md) (Sections 3, 5.1, 5.2, 5.6, 5.7, 6)

## Global Constraints

- **Bit-for-bit production binary equivalence (Decision 3A):** `go build` in `mtaufen/go` must produce byte-for-byte identical SHA-256 binaries to unmodified upstream mainline Go; **zero edits** on disk to `src/runtime/` or `src/sync/`, and zero new code paths executed by `cmd/compile` when `-verifycheck` is unset.
- **Zero TCB expansion:** Zero edits to `src/cmd/verify/internal/kernel/`, `src/cmd/verify/internal/logic/`, or `src/cmd/verify/internal/elab/`. Every line of Phase 2 is strictly untrusted.
- **Minimal upstream compiler footprint:** Concentrate `-verifycheck` IR instrumentation in `src/cmd/compile/internal/verifycheck/`; keep edits to existing `src/cmd/compile` files minimal (~40–60 lines total).
- **Mainline Go compatibility (Decision 1B):** `misc/go-verify` (`github.com/mtaufen/go-verify`, `.../proof`, `.../checkrt`) must stay `go 1.24` pure stdlib with zero external dependencies and pass `/usr/local/go/bin/go test -count=1 -v ./...` with `Cwd: /home/antigravity/mtaufen/go/misc/go-verify`.
- **Honest rung-capability reporting:** Never silently downgrade a property. Passing liveness checks (`Eventually`/`LeadsTo`) in Rung 1 must report status `"bounded_check"` (never `"proved"`); oracle-less `Exists` must report `"skipped"`; `AssumeContract` auditing with 0 valid `Pre` trials must report `"inconclusive"` (never `"ok"`).
- **File size hygiene:** Keep new production files focused (~300–600 LoC max; split cleanly by responsibility).
- **Branch policy:** Stay on `feat/formal-verification` (push to `origin/feat/formal-verification`; do not merge to `master` or open a PR).
- **Toolchains:** Always run `src/` commands with `/home/antigravity/mtaufen/go/bin/go` and `misc/go-verify` tests with `/usr/local/go/bin/go` from `Cwd: /home/antigravity/mtaufen/go/misc/go-verify` (never `-C` from `src/`).

## Review Focus

1. **Re-entrant hook recursion & untracked goroutines:** Runtime background goroutines (GC, sysmon, finalizers) and hooks executing inside `checkrt` must bypass overlaid `sync.*` and `verifycheck*` hooks via a per-`g` (`getg()`) tracked table + re-entrancy guard (`runtime.lock`/`unlock`, never `sync.Mutex`) so they never recurse or deadlock. *(Pinned in Tasks 18 & 19)*
2. **Unbuffered channel & `select`-vs-`select` rendezvous + `select {}`:** Two tracked goroutines rendezvousing on `make(chan T)` or both blocked in `select` on the same unbuffered channel must atomically pin `(senderGID, receiverGID, ch, caseIdx)` for both sides before releasing into single-case `selectgo`; `select {}` must trigger instant deadlock detection; send-to-closed and double-close must preserve Go's real panics. *(Pinned in Tasks 17, 18, & 19)*
3. **Logical object IDs, multi-word tearing, map/copy/Once races & GC reuse:** `verifycheckAlloc(ptr, size)` must assign deterministic `(allocSeq, offset)` IDs and clear stale race history on GC-reused addresses; overlapping `[addr, addr+size)` reads/writes, `map` access/assign/delete/clear, and `copy`/`append` must detect races; `sync.Once` overlay must establish `Do → Load` HB edges (zero false positives). *(Pinned in Tasks 17, 18, & 19)*
4. **Leaked goroutine cleanup & cross-schedule global mutation:** `Scheduler.Abort()` must wake and drain all parked goroutines (via unexported `abortRunSentinel`) before starting the next schedule; writes to static global regions across schedules must be detected (emitting a diagnostic or supporting `-check-isolate` subprocess-per-schedule isolation) so `-replay` always reproduces cleanly. *(Pinned in Tasks 19 & 20)*
5. **Honest status, `-gen-certs` isolation & build-cache safety:** Liveness in `-mode=check` must report `"bounded_check"` (never `"proved"`), oracle-less `Exists` must report `"skipped"`, `runGenCerts` must never trigger Rung 1, overlays must live in a content-addressed cache directory (not random `MkdirTemp` defeating `GOCACHE`), temp drivers must be removed even on failure, and `go build` SHA-256 identity must hold after running `go verify -mode=check`. *(Pinned in Tasks 18 & 20)*

---

# PART A: Phase 2A — Core Instrumented Checker (Execute Now, Pause at Checkpoint)

### Task 16: `misc/go-verify` Phase 2 API Extensions & Pluggable `CheckDriver`

**Files:**
- Modify: `misc/go-verify/env.go`
- Modify: `misc/go-verify/verify.go`
- Modify: `misc/go-verify/helpers.go`
- Modify: `misc/go-verify/contract.go`
- Create: `misc/go-verify/driver.go`
- Create: `misc/go-verify/fault.go`
- Modify: `misc/go-verify/verify_test.go`

**Interfaces:**
- Consumes: Existing `misc/go-verify` types (`V`, `Run`, `Env`, `Pred`, `Fairness`, `Metric`, `DiskModel`, `NetModel`, `Contract`, `RelContract`, `Qualifier`).
- Produces (pure Go 1.24 stdlib-only, 100% backwards-compatible with Phase 1 specs):
  - `DiskModel` exported fields (`CrashOnWrite`, `DropUnsynced`, `ReorderWrites bool`) + `CrashOnFsyncDisk() DiskModel`
  - `NetModel` exported fields (`Drop`, `Reorder`, `Duplicate`, `Partition`, `EventualDelivery bool`) + `LossyNet() NetModel`
  - `VirtualFS` interface embedding `io/fs.FS` (`Open(name string) (fs.File, error)`, `WriteFile(path string, data []byte) error`, `Append(path string, data []byte) error`, `ReadFile(path string) ([]byte, error)`, `Rename(oldPath, newPath string) error`, `Remove(path string) error`, `Fsync() error`, `CrashAndRestart()`)
  - `VirtualNet` interface (`Send(from, to string, payload []byte) error`, `Recv(node string) (from string, payload []byte, ok bool)`, `Listen(addr string) (net.Listener, error)`, `Dial(from, addr string) (net.Conn, error)`, `Partition(a, b string)`, `Heal()`)
  - `TraceMetrics` struct (`Steps int64`, `Allocs int64`, `MemAddrs []MemAccess`), `MemAccess` struct (`Write bool`, `ObjID uint64`, `Offset uintptr`, `Size uintptr`)
  - `*Run` additive methods: `Int(min, max int) int`, `Bool() bool`, `Bytes(maxLen int) []byte`, `SecretInt(min, max int) int`, `SecretBytes(maxLen int) []byte`, `Disk() VirtualFS`, `Net() VirtualNet`, `Metrics() TraceMetrics`, `StepState(hash uint64)`
  - `PropKind` enum (`PropForAll`, `PropForAll2`, `PropForAllK`, `PropExists`, `PropSafety`, `PropNonInterference`, `PropEventually`, `PropRefines`, `PropIdempotent`, `PropZeroAlloc`, `PropConstantTime`)
  - `PredMeta` / `RunDriver` / `CheckDriver` interfaces + `SetCheckDriver(d CheckDriver) (prev CheckDriver)` + `NewV(d CheckDriver) *V` + `NewRun(d RunDriver) *Run`, wired into `V.*`, `Run.*`, `Declassify`, `Assume`, `AssumeContract`, `AssumeRelContract`, `RefModel` (no-op defaults when driver is `nil`).
  - Accessors on `Env` (`IsConcurrent() bool`, `Fairness() Fairness`, `IsAtomic() bool`, `IsCrashable() bool`, `DiskModel() DiskModel`, `IsAdversarialNet() bool`, `NetModel() NetModel`, `IsCostTracked() bool`, `HasMetric(m Metric) bool`) and `Qualifier` (`Kind() string`, `Args() []int`).

- [ ] **Step 1: Write failing tests in `misc/go-verify/verify_test.go`**
  - `TestCheckDriverDispatchAndZeroDriverNoOp`: verifies all `V.*`, `Run.*`, `Declassify`, `Assume`, `AssumeContract`, `AssumeRelContract`, `RefModel` dispatch to a mock `CheckDriver`/`RunDriver` when registered and safely no-op with deterministic zero/min defaults when `nil`.
  - `TestEnvAndQualifierAccessors`: verifies `Env` accessors across `.With(...)` compositions and `Qualifier.Kind()`/`Args()`.
- [ ] **Step 2: Run test to verify RED**
  - Run: `/usr/local/go/bin/go test -count=1 -v ./...` (`Cwd: /home/antigravity/mtaufen/go/misc/go-verify`)
  - Expected: FAIL (new methods/types undefined).
- [ ] **Step 3: Implement `driver.go`, `fault.go`, and additive extensions in `env.go`, `verify.go`, `helpers.go`, `contract.go`**
  - Keep `Pred` type identity (`type Pred func(*Run) bool`) 100% backwards-compatible; attach `PredMeta` (kind + child predicates/steps) cleanly so `Run.Requires` and `V.Eventually` can inspect temporal/safety predicates at runtime.
  - Keep `misc/go-verify/go.mod` at `go 1.24` with zero external dependencies.
- [ ] **Step 4: Run tests to verify GREEN**
  - Run: `/usr/local/go/bin/go test -count=1 -v ./...` (`Cwd: /home/antigravity/mtaufen/go/misc/go-verify`)
  - Run: `/home/antigravity/mtaufen/go/bin/go test -count=1 cmd/verify/internal/elab cmd/verify/internal/tcb` (`Cwd: /home/antigravity/mtaufen/go/src`)
  - Expected: PASS on both.
- [ ] **Step 5: Commit**
  - `git add misc/go-verify && git commit -m "feat(go-verify): add Rung 1 CheckDriver hooks, PBT input helpers, and stdlib-backed virtual fault interfaces"`

---

### Task 17: Isolated `cmd/compile -verifycheck` Instrumentation Pass

**Files:**
- Create: `src/cmd/compile/internal/verifycheck/instrument.go` (concentrated IR instrumentation pass: function-entry & loop-backedge preemption points, `go` closure wrapping, channel send/recv/close/`len(ch)` hooks, `map` read/write/delete/clear hooks, `sync/atomic` call pre/post hooks, `new`/`make` alloc hooks with `(ptr, size)`)
- Create: `src/cmd/compile/internal/verifycheck/verifycheck_test.go`
- Modify: `src/cmd/compile/internal/base/flag.go` (add `VerifyCheck bool` flag)
- Modify: `src/cmd/compile/internal/gc/main.go` (disable `VerifyCheck` for `-std`/runtime/`checkrt`, set `Cfg.Instrumenting = true`, call `verifycheck.Instrument(typecheck.Target)` before walk)
- Modify: `src/cmd/compile/internal/ir/symtab.go` (add `VerifycheckRead`, `VerifycheckWrite` LSym fields on `Syms`)
- Modify: `src/cmd/compile/internal/typecheck/syms.go` (register `runtime.verifycheck*` declarations strictly inside `if base.Flag.VerifyCheck`)
- Modify: `src/cmd/compile/internal/walk/select.go` (under `-verifycheck`, route 0-case `select {}` to `runtime.verifycheckBlock()` and all other `select`s to `runtime.verifycheckSelectGo`, disabling 1/2-case fast paths)
- Modify: `src/cmd/compile/internal/walk/range.go` (under `-verifycheck`, route `TMAP` range to `runtime.verifycheckMapIterStart` and `TCHAN` range recv to `verifycheckChanRecvPre/Post`)
- Modify: `src/cmd/compile/internal/walk/builtin.go` (under `-verifycheck`, emit `verifycheckRead`/`verifycheckWrite` range calls on `copy`/`append` and `verifycheckAlloc(ptr, size)` on `makeslice`/`makemap`/`newobject`)
- Modify: `src/cmd/compile/internal/ssagen/ssa.go` & `intrinsics.go` (under `-verifycheck`, disable `sync/atomic` intrinsics, emit `VerifycheckRead`/`VerifycheckWrite` `(addr, width)` for scalar AND multi-word composite accesses, and skip `racefuncenter`/`racefuncexit` unless `base.Flag.Race`)

**Interfaces:**
- Consumes: `cmd/compile` `base.Flag`, `ir`, `typecheck.InitRuntime`, `walk`, `ssagen`.
- Produces: Opt-in `cmd/compile -verifycheck` flag emitting calls to the exact `runtime` symbol set:
  - `runtime.verifycheckPoint(site uint32)`
  - `runtime.verifycheckBlock()` (for 0-case `select {}`)
  - `runtime.verifycheckGo(fn func()) func()`
  - `runtime.verifycheckRead(addr, size uintptr)`
  - `runtime.verifycheckWrite(addr, size uintptr)`
  - `runtime.verifycheckAlloc(ptr unsafe.Pointer, size uintptr)`
  - `runtime.verifycheckChanSendPre(ch unsafe.Pointer)` / `runtime.verifycheckChanSendPost(ch unsafe.Pointer)`
  - `runtime.verifycheckChanRecvPre(ch unsafe.Pointer)` / `runtime.verifycheckChanRecvPost(ch unsafe.Pointer)`
  - `runtime.verifycheckChanClosePre(ch unsafe.Pointer)` / `runtime.verifycheckChanClosePost(ch unsafe.Pointer)`
  - `runtime.verifycheckSelectGo(cas0 *byte, order0 *uint16, pc0 *uintptr, nsends, nrecvs int, block bool) (int, bool)`
  - `runtime.verifycheckMapIterStart(t *abi.MapType, m *maps.Map, it *maps.Iter)`
  - `runtime.verifycheckMapRead(m unsafe.Pointer)` / `runtime.verifycheckMapWrite(m unsafe.Pointer)`
  - `runtime.verifycheckAtomicPre(addr unsafe.Pointer, op uint32)` / `runtime.verifycheckAtomicPost(addr unsafe.Pointer, op uint32)`
- Excluded automatically in `gc/main.go`: `base.Flag.Std`, `objabi.LookupPkgSpecial(pkg).NoInstrument`, `base.Flag.CompilingRuntime`, `"github.com/mtaufen/go-verify/checkrt"`, and `"github.com/mtaufen/go-verify"`.

- [ ] **Step 1: Write failing tests in `src/cmd/compile/internal/verifycheck/verifycheck_test.go`**
  - `TestVerifyCheckEmitsAllHooks`: compiles a fixture exercising function entry, loop, `go`, channel send/recv/close/`for range ch`/`len(ch)`, 0-case `select {}` + 1-case + multi-case `select`, `map` read/write/delete/clear/range, `copy`/`append`, `sync/atomic`, `new`/`make`, and multi-word slice/string/interface read & write with `compile -verifycheck -S`, asserting every `runtime.verifycheck*` symbol is emitted (including multi-word width >= 16 bytes and `verifycheckAlloc(ptr, size)` — pinning Review Focus #2 & #3!).
  - `TestVerifyCheckUnsetProducesIdenticalArchive`: compiles the exact same fixture twice with default flags (no `-verifycheck`), asserting identical `.a` SHA-256 and zero `verifycheck` symbols (pinning Review Focus #5!).
- [ ] **Step 2: Run test to verify RED**
  - Run: `/home/antigravity/mtaufen/go/bin/go test -count=1 -v cmd/compile/internal/verifycheck`
  - Expected: FAIL (`flag provided but not defined: -verifycheck`).
- [ ] **Step 3: Implement `src/cmd/compile/internal/verifycheck/instrument.go` and minimal hooks in `flag.go`, `gc/main.go`, `ir/symtab.go`, `typecheck/syms.go`, `walk/{select,range,builtin}.go`, `ssagen/{ssa,intrinsics}.go`**
  - Keep existing-file diffs tight and strictly guarded by `if base.Flag.VerifyCheck`.
  - Use deterministic FNV-1a `siteID` hashing (`pkgpath + funcname + index`) for build-cache determinism.
  - Skip `//go:norace` functions and compiler-generated init/ABI wrappers cleanly.
  - Rebuild compiler: `/home/antigravity/mtaufen/go/bin/go install cmd/compile`.
- [ ] **Step 4: Run tests to verify GREEN**
  - Run: `/home/antigravity/mtaufen/go/bin/go test -count=1 -v cmd/compile/internal/verifycheck cmd/compile/internal/verifyir`
  - Run: `/home/antigravity/mtaufen/go/bin/go vet cmd/compile/internal/...`
  - Verify `git diff --name-only -- src/runtime src/sync` is empty.
  - Expected: PASS.
- [ ] **Step 5: Commit**
  - `git add src/cmd/compile && git commit -m "feat(compile): add isolated opt-in -verifycheck instrumentation pass for Rung 1"`

---

### Task 18: Content-Addressed Ephemeral Overlay (`runtime`, `internal/runtime/maps`, AST-Spliced `sync`)

**Files:**
- Create: `src/cmd/internal/verifycheck/overlay.go` (content-addressed overlay dir under cache/base dir, `runtime/verifycheck_hooks.go`, `internal/runtime/maps/verifycheck_iter.go`)
- Create: `src/cmd/internal/verifycheck/sync_splice.go` (`go/parser`-based AST splicer reading live `GOROOT/src/sync/{mutex,rwmutex,cond,waitgroup,once}.go` and injecting `if runtime.VerifyCheckIsTracked()` hooks without duplicating `src/sync`!)
- Create: `src/cmd/internal/verifycheck/overlay_test.go`

**Interfaces:**
- Consumes: Task 17 `runtime.verifycheck*` hook symbols; read-only `GOROOT/src/{runtime,internal/runtime/maps,sync}`.
- Produces (in `cmd/internal/verifycheck`, importable by both `cmd/go/internal/verify` and `cmd/verify`):
  - `type Overlay struct { Dir string; JSONPath string; ContentHash string }`
  - `func EnsureOverlay(goroot, cacheRoot string) (*Overlay, error)` — materializes the overlay into a deterministic content-addressed directory `<cacheRoot>/verifycheck-overlay/<sha256[:16]>` (creating atomically if missing so `cmd/go`'s build cache hits on subsequent `go verify -mode=check` runs!).
  - `runtime/verifycheck_hooks.go` exports:
    - `type VerifyCheckChanInfo struct { Ptr uintptr; Cap int; QCount int; Closed bool; IsSend bool }`
    - `type VerifyCheckHooks struct { ... }` + `func VerifyCheckSetHooks(h *VerifyCheckHooks)`
    - `func VerifyCheckTrackCurrent(gid uint64)`, `func VerifyCheckUntrackCurrent()`, `func VerifyCheckCurrentGID() (uint64, bool)`, `func VerifyCheckIsTracked() bool`, `func VerifyCheckEnterHook() bool`, `func VerifyCheckExitHook()` (using `uintptr(unsafe.Pointer(getg()))` + `runtime.lock`/`unlock` table — zero `sync.Mutex` or heap alloc inside nosplit paths!)
    - All Task 17 compiler hooks including `verifycheckAlloc(ptr, size)`, `verifycheckBlock()`, `verifycheckMapRead`/`Write`, `verifycheckMapIterStart`, and `verifycheckSelectGo` (inspecting `*hchan` `qcount`/`dataqsiz`/`closed`, querying hook for chosen case / rendezvous handoff, and executing single-case `selectgo` faithfully).
    - Sync bridge functions for `Mutex`, `RWMutex`, `Cond`, `WaitGroup`, and **`Once`** (`VerifyCheckOnceDo`).
  - `internal/runtime/maps/verifycheck_iter.go`: `func (it *Iter) SetVerifyOffsets(entryOffset, dirOffset uint64)`.
  - AST-spliced `sync/{mutex,rwmutex,cond,waitgroup,once}.go` preserving 100% of Go 1.28's exported `sync` API.

- [ ] **Step 1: Write failing tests in `src/cmd/internal/verifycheck/overlay_test.go`**
  - `TestEnsureOverlayDeterministicAndHooksAllPrimitives`: calls `EnsureOverlay(goroot, t.TempDir())` twice (asserting identical `ContentHash` and `JSONPath`), compiles & runs a test program via `/home/antigravity/mtaufen/go/bin/go test -overlay=<ov.JSONPath> -gcflags=all=-verifycheck` exercising:
    - `go` spawn, function/loop preemption points
    - `sync.Mutex`, `sync.RWMutex`, `sync.Cond`, `sync.WaitGroup`, and **`sync.Once`** (pinning Review Focus #3!)
    - `sync/atomic`, `map` read/write/delete/clear/range (proving two distinct `SetVerifyOffsets` yield distinct deterministic iteration orders), `copy`/`append`
    - buffered & **unbuffered channel rendezvous**, **`select` (buffered + unbuffered + closed + nil + `default`)**, and **`select {}`** (`verifycheckBlock`) (pinning Review Focus #2!)
    - `verifycheckRead`/`Write` and `verifycheckAlloc(ptr, size)`
    - **re-entrant hook call + untracked background goroutine calling `sync.Mutex`** proving zero recursion and zero deadlock (pinning Review Focus #1!)
  - Asserts `src/runtime` and `src/sync` on disk are untouched.
- [ ] **Step 2: Run test to verify RED**
  - Run: `/home/antigravity/mtaufen/go/bin/go test -count=1 -v cmd/internal/verifycheck`
  - Expected: FAIL (`package cmd/internal/verifycheck` does not exist).
- [ ] **Step 3: Implement `overlay.go` and `sync_splice.go`**
  - Keep `sync_splice.go` crisp using `go/parser` + byte-offset insertion into function bodies of `Mutex.{Lock,TryLock,Unlock}`, `RWMutex.{RLock,TryRLock,RUnlock,Lock,TryLock,Unlock}`, `Cond.{Wait,Signal,Broadcast}`, `WaitGroup.{Add,Wait,Go}`, and `Once.Do` (with an explicit `import _ "unsafe"` / `//go:linkname` bridge to `runtime` or direct `runtime.VerifyCheck*` calls since `sync` already imports `runtime`-linked helpers).
  - Verify `testing` and `fmt` compile cleanly under the overlay.
- [ ] **Step 4: Run test to verify GREEN**
  - Run: `/home/antigravity/mtaufen/go/bin/go test -count=1 -v cmd/internal/verifycheck`
  - Verify `git diff --name-only -- src/runtime src/sync` is empty.
  - Expected: PASS.
- [ ] **Step 5: Commit**
  - `git add src/cmd/internal/verifycheck && git commit -m "feat(verify): add content-addressed runtime/maps and AST-spliced sync overlay"`

---

### Task 19: Deterministic Scheduler, Logical-Object-ID VC Race Detector, Abort/Drain, PCT & DPOR (`misc/go-verify/checkrt`)

**Files:**
- Create: `misc/go-verify/checkrt/schedule.go` (replayable `Schedule`, `SchedChoice`, `Counterexample`, JSON codec, shrinker)
- Create: `misc/go-verify/checkrt/vclock.go` (vector clocks, logical object allocator table `(allocSeq, offset)`, GC-reuse history clearing, overlapping `[addr, addr+size)` DRF-SC race detector, static global write detector)
- Create: `misc/go-verify/checkrt/scheduler.go` (single-token turn-based scheduler, virtual `Mutex`/`RWMutex`/`Cond`/`WaitGroup`/`Once`/chan/`select` blocking queues, atomic 2-party unbuffered `select`-vs-`select` rendezvous handoff, `Abort()` + `abortRunSentinel` drain protocol, instant deadlock & panic capture)
- Create: `misc/go-verify/checkrt/explore.go` (DPOR conflict/backtrack/sleep-set explorer keyed by normalized `(objID, offset)` + sync IDs, PCT depth-$d$ strategy, seeded PBT input PRNG + coverage bitmap from `verifycheckPoint(site)`)
- Create: `misc/go-verify/checkrt/runner_core.go` (core `Runner` implementing `verify.CheckDriver` for Phase 2A: `Safety`/`ForAll`, `NonInterference` basic/deterministic, `Eventually` bounded check, `Refines` executable model, honest `"skipped"` for oracle-less `Exists`)
- Create: `misc/go-verify/checkrt/hooks_verifycheck.go` (`//go:build verifycheck` — wires `runtime.VerifyCheckSetHooks` to active `Scheduler`)
- Create: `misc/go-verify/checkrt/hooks_stub.go` (`//go:build !verifycheck` — clean no-op bridge for stock Go 1.24 tests)
- Create: `misc/go-verify/checkrt/checkrt_test.go` (stock Go 1.24 unit tests)
- Create: `src/cmd/internal/verifycheck/scheduler_test.go` (fork Go 1.28 `-verifycheck` + overlay end-to-end tests)

**Interfaces:**
- Consumes: `runtime.VerifyCheckHooks` (under `//go:build verifycheck` from Task 18); `github.com/mtaufen/go-verify` (Task 16).
- Produces (Go 1.24 stdlib-only in `github.com/mtaufen/go-verify/checkrt`):
  - `type Schedule struct { Seed uint64; InputSeed uint64; Choices []SchedChoice; MapSeeds []uint64; FaultEvents []FaultEvent }`
  - `type Counterexample struct { Kind string; Message string; Property string; Schedule Schedule; Trace []TraceEvent; SecondRun *RunSummary; ReplayHint string }`
  - `type PropertyResult struct { Name string; PropKind string; Status string; Schedules int; Bounded bool; Note string; DirtyGlobals bool; Counterexample *Counterexample }` (`Status`: `"checked"`, `"bounded_check"`, `"skipped"`, `"failed"`)
  - `type RaceDetector` (`Alloc(ptr, size uintptr) uint64`, `Normalize(addr uintptr) (objID uint64, off uintptr, isGlobal bool)`, `RecordRead(gid uint64, vc VClock, addr, size uintptr) *RaceReport`, `RecordWrite(gid uint64, vc VClock, addr, size uintptr) *RaceReport`, `DirtyGlobals() bool`)
  - `type ExploreConfig struct { MaxSchedules int; Seed uint64; PCTDepth int; MaxSteps int; EnableDPOR bool; Replay *Schedule }`
  - `type Runner` (`NewRunner(cfg ExploreConfig) *Runner`, `RunVerifyFunc(name string, fn func(*verify.V)) []PropertyResult`)

- [ ] **Step 1: Write failing unit & integration tests**
  - In `misc/go-verify/checkrt/checkrt_test.go` (stock Go 1.24.3):
    - `TestVClockRaceDetectorMultiWordAndGCReuse`: verifies overlapping `[addr, addr+16)` vs `[addr+8, addr+16)` triggers `RaceReport`, HB-ordered accesses (mutex, chan, atomic, wg, `sync.Once`, spawn) do NOT false-positive, and calling `Alloc(ptr, size)` on a recycled address clears stale history (no phantom GC-reuse race, pinning Review Focus #3!).
    - `TestDPORReducesRedundantInterleavings`: verifies DPOR explores strictly fewer schedules than brute-force on independent transitions while still finding a dependent conflict bug using normalized `(objID, offset)` keys.
    - `TestPCTFindsDepth2BugDeterministically`: verifies PCT finds a seeded depth-2 ordering bug and `Replay` reproduces it 5/5 times.
    - `TestScheduleJSONRoundTrip`: verifies `Counterexample` / `Schedule` JSON round-trips deterministically.
  - In `src/cmd/internal/verifycheck/scheduler_test.go` (fork Go 1.28 with `-verifycheck` + overlay):
    - `TestInstrumentedSchedulerRacesDeadlocksRendezvousAndDrain`: runs real instrumented Go code covering:
      1. Unsynchronized `int`, multi-word `string`/`[]int`, `map`, and `copy()` races → all caught as `"data_race"`!
      2. Mutex-protected and `sync.Once`-initialized state → 0 races (pinning Review Focus #3!)
      3. AB/BA `sync.Mutex`, `sync.Cond` missed signal, `sync.WaitGroup` leak, unbuffered chan deadlock, and `select {}` → all caught instantaneously as `"deadlock"`, AND subsequent schedules in the same process run with 0 leaked goroutines via `Abort()` drain (pinning Review Focus #4!)
      4. Working unbuffered channel AND **`select`-vs-`select`** unbuffered rendezvous → passes cleanly and explores both ready arms deterministically (pinning Review Focus #2!)
      5. Order-dependent concurrent bug → caught by PCT/DPOR and reproduced 100% identically by replaying the saved `Schedule`!
      6. Cross-schedule package global write → sets `DirtyGlobals == true` (pinning Review Focus #4!).
- [ ] **Step 2: Run tests to verify RED**
  - Run: `/usr/local/go/bin/go test -count=1 -v ./...` (`Cwd: /home/antigravity/mtaufen/go/misc/go-verify`)
  - Run: `/home/antigravity/mtaufen/go/bin/go test -count=1 -v cmd/internal/verifycheck`
  - Expected: FAIL (`checkrt` package does not exist).
- [ ] **Step 3: Implement `misc/go-verify/checkrt/{schedule,vclock,scheduler,explore,runner_core,hooks_verifycheck,hooks_stub}.go`**
  - Keep each file concise (~300–550 LoC) and focused on one responsibility.
  - Implement `Abort()` + `abortRunSentinel` panic-and-drain inside `verifycheckGo`'s wrapper defer so deadlocked/aborted goroutines exit cleanly before the next schedule starts.
  - Implement atomic 2-party unbuffered rendezvous pairing in `Scheduler` so both `chan` and `select`-vs-`select` pin their exact partner and case index before entering single-case `selectgo`.
- [ ] **Step 4: Run tests to verify GREEN**
  - Run: `/usr/local/go/bin/go test -count=1 -v ./...` (`Cwd: /home/antigravity/mtaufen/go/misc/go-verify`)
  - Run: `/home/antigravity/mtaufen/go/bin/go test -count=1 -v cmd/internal/verifycheck`
  - Expected: PASS on both!
- [ ] **Step 5: Commit**
  - `git add misc/go-verify/checkrt src/cmd/internal/verifycheck/scheduler_test.go && git commit -m "feat(checkrt): add deterministic scheduler, logical-ID VC race detector, abort/drain, PCT, and DPOR"`

---

### Task 20: Wire `go verify -mode=check` / `-mode=all` / `-replay` End-to-End & Phase 2A Checkpoint Gate

**Files:**
- Create: `src/cmd/internal/verifycheck/report.go` (shared JSON report schema `CheckReport`, `PropertyResult`, `AuditResult`, `Counterexample`, `ReadReport`, `WriteReport`, `LoadReplaySchedule`)
- Create: `src/cmd/go/internal/verify/check.go` (`findVerifyFuncs`, `runCheck` driver generation, content-addressed overlay lifecycle via `verifycheck.EnsureOverlay`, `-gcflags=all=-verifycheck`, optional `-check-isolate` subprocess-per-schedule mode, guaranteed driver cleanup on error!)
- Modify: `src/cmd/go/internal/verify/verify.go` (add `-check-schedules`, `-check-seed`, `-replay`, `-check-isolate` flags; invoke `runCheck` in `check`/`all` modes; fix `runGenCerts` to use `VerifyIRAction` without running Rung 1!)
- Modify: `src/cmd/go/alldocs.go` (update `go help verify` docs so `TestDocsUpToDate` passes!)
- Modify: `src/cmd/go/internal/work/action.go` & `src/cmd/go/internal/work/exec.go` (export `VerifyIRAction`; add `CheckSchedules`, `CheckSeed`, `Replay`, `CheckIsolate`, `CheckReportPath` to `VerifyOptions`/`VerifyConfig` and action cache hash!)
- Modify: `src/cmd/verify/main.go` (ingest `CheckReportPath` in `check`/`all` modes, surface honest status `"checked"`/`"bounded_check"`/`"skipped"`/`"failed"`, emit dirty-global warning if `DirtyGlobals`, merge `Counterexample`s into JSON + human output, enforce `-assume-lock` and `-tcb-report`)
- Create: `src/cmd/go/internal/verify/check_test.go`
- Create: `src/cmd/verify/acceptance_check_test.go` (Phase 2A checkpoint tests: Phase 1 fixtures clean + all 4 Phase 1 bug injections caught & replayed + `go build` SHA-256 identity after `-mode=check`!)

**Interfaces:**
- Consumes: `verifycheck.EnsureOverlay` (Task 18); `github.com/mtaufen/go-verify/checkrt` (Task 19); `elab.ElaborateProgram` / `tcb` (Phase 1).
- Produces:
  - CLI flags on `go verify`: `-check-schedules N` (default `64`), `-check-seed N` (default `1`), `-replay file`, `-check-isolate` (default `false`).
  - Working end-to-end `go verify -mode=check`, `-mode=all`, and `-replay` across all 4 Phase 1 acceptance fixtures (`ringbuf`, `tenant`, `pipeline`, `kvmap`) and their 4 live bug injections!

- [ ] **Step 1: Write failing tests in `src/cmd/go/internal/verify/check_test.go` and `src/cmd/verify/acceptance_check_test.go`**
  - `TestVerifyCheckFlagParsing`: verifies `-check-schedules`, `-check-seed`, `-replay`, `-check-isolate` parse and validate.
  - `TestVerifyCheckEndToEndAndReplay`: runs `go verify -mode=check -json` on a temp package with passing safety (`"checked"`), passing liveness (`"bounded_check"`, NEVER `"proved"`), oracle-less `Exists` (`"skipped"`), and a buggy concurrent spec (exits non-zero with JSON `Counterexample`, `-replay=<ce.json>` reproduces deterministically, and `zz_verify_check_*` is deleted even on failure — pinning Review Focus #5!).
  - `TestPhase2ACheckPhase1FixturesAndBugInjections`:
    - Runs `go verify -mode=check -json` on `ringbuf`, `tenant`, `pipeline`, `kvmap` — all 4 pass (`pipeline` reports `"bounded_check"`).
    - Runs `go verify -mode=check -json` on isolated `t.TempDir()` bug-injected copies of `ringbuf_missing_lock` (`data_race`), `tenant_secret_leak` (`assertion`), `pipeline_missing_close` (`deadlock`), `kvmap_wrong_value` (`refinement`) — all 4 caught in seconds and deterministically reproduced with `-replay=<ce.json>`!
    - Runs `go verify -mode=all -json` on `tenant` — runs both Rung 1 and Rung 3 cleanly.
    - Runs `go build` SHA-256 identity check on `ringbuf`/`tenant`/`pipeline`/`kvmap` *after* running `-mode=check` and verifies `src/runtime` & `src/sync` are untouched!
- [ ] **Step 2: Run tests to verify RED**
  - Run: `/home/antigravity/mtaufen/go/bin/go test -count=1 -v cmd/go/internal/verify`
  - Expected: FAIL (new flags and `runCheck` undefined).
- [ ] **Step 3: Implement `report.go`, `cmd/go/internal/verify/check.go`, and wire `verify.go`, `work/{action,exec}.go`, `cmd/verify/main.go`, `alldocs.go`**
  - Fix `runGenCerts` to call `bInfo.VerifyIRAction(p)` directly (never triggering Rung 1).
  - Use content-addressed `verifycheck.EnsureOverlay(cfg.GOROOT, cache.DefaultDir())` so `runtime`+`sync` build cache hits across invocations.
  - Rebuild tools: `/home/antigravity/mtaufen/go/bin/go install cmd/compile cmd/verify cmd/go`.
- [ ] **Step 4: Run full Phase 2A verification suite**
  - `/home/antigravity/mtaufen/go/bin/go test -count=1 -v cmd/go/internal/verify`
  - `/home/antigravity/mtaufen/go/bin/go test -count=1 cmd/go -run=TestDocsUpToDate`
  - `/home/antigravity/mtaufen/go/bin/go test -count=1 -v cmd/verify -run=TestPhase2A`
  - `/home/antigravity/mtaufen/go/bin/go test -count=1 -v cmd/compile/internal/verifycheck cmd/compile/internal/verifyir cmd/internal/verifycheck`
  - `/home/antigravity/mtaufen/go/bin/go test -count=1 -race cmd/verify/internal/kernel`
  - `/home/antigravity/mtaufen/go/bin/go test -count=1 cmd/verify/internal/...`
  - `/usr/local/go/bin/go test -count=1 -v ./...` (`Cwd: /home/antigravity/mtaufen/go/misc/go-verify`)
  - `/home/antigravity/mtaufen/go/bin/go vet cmd/verify/... cmd/go/internal/verify cmd/compile/internal/verifyir cmd/compile/internal/verifycheck cmd/internal/verifyir cmd/internal/verifycheck`
  - Expected: ALL PASS!
- [ ] **Step 5: Commit & PAUSE AT PHASE 2A CHECKPOINT**
  - `git add src/cmd/internal/verifycheck src/cmd/go src/cmd/verify && git commit -m "feat(verify): wire go verify -mode=check, -mode=all, and -replay end-to-end (Phase 2A)"`
  - **STOP and report Phase 2A checkpoint to the user** (with live demos/timings and recommendation on proceeding to Phase 2B vs. Phase 3).

---

# PART B: Phase 2B — Fault/Cost/Lasso/Hyperproperty/Audit Harnesses (After 2A Checkpoint Approval)

### Task 21: Virtual Fault Harnesses (`io/fs.FS`, `net.Conn`/`Listener`), Cost Tracking, Bounded Lasso Liveness & Coupled $k$-Safety (`misc/go-verify/checkrt`)

**Files:**
- Create: `misc/go-verify/checkrt/vfs.go` (`VirtualDisk` implementing `verify.VirtualFS` + `io/fs.FS` with volatile/durable fsync barriers and crash-restart injection)
- Create: `misc/go-verify/checkrt/vnet.go` (`VirtualNetwork` implementing `verify.VirtualNet` + `net.Conn`/`net.Listener` with drop/duplicate/reorder/partition + `EventualDelivery`)
- Create: `misc/go-verify/checkrt/liveness.go` (state fingerprinting & bounded lasso/cycle detector for `Eventually`, `LeadsTo`, `Always`, `Until`, `Within`)
- Modify: `misc/go-verify/checkrt/runner_core.go` (wire `VirtualDisk`, `VirtualNetwork`, `CostTracked`/`ZeroAlloc`/`ConstantTime` using normalized `(ObjID, Offset)` `MemAddrs`, bounded lasso detection, and coupled $k$-run `NonInterference`/`ForAll2`/`ForAllK`/`Idempotent` with `Declassify`)
- Create: `misc/go-verify/checkrt/harness_test.go`

- [ ] **Step 1–5:** TDD cycle covering crash-consistency (`Fsync` vs missing `Fsync`), adversarial network faults + replay, bounded lasso livelock (`Kind == "lasso"`) & honest `"bounded_check"` status, coupled 2-run `NonInterference` with `r.Int`/`r.SecretInt`/`Declassify`, `ZeroAlloc`, and `ConstantTime` (using normalized `(ObjID, Offset)` `MemAddrs` so clean constant-time code never false-positives!). Commit cleanly.

---

### Task 22: Automatic Runtime Auditing of `AssumeContract`, `AssumeRelContract`, and `RefModel` (`misc/go-verify/checkrt`)

**Files:**
- Create: `misc/go-verify/checkrt/audit.go`
- Modify: `misc/go-verify/checkrt/runner_core.go` & `src/cmd/verify/main.go` (surface `AuditResults`)
- Create: `misc/go-verify/checkrt/audit_test.go`

- [ ] **Step 1–5:** TDD cycle covering `AssumeContract` (`Pre`/`Post`, `Pure`, `Reads`, `Mutates`, `NoAliasRetain`, concurrent `ThreadSafe` under `Scheduler` + `RaceDetector`), `AssumeRelContract`, differential `RefModel` fuzzing, **non-vacuous minimum passing-trial requirement (`"inconclusive"` when `Pre` admits 0 trials)**, and clean **`"audit_skipped"`** for unsynthesizable brownfield types (interfaces, `context.Context`, funcs, unexported struct fields). Commit cleanly.

---

### Task 23: Phase 2B Brownfield Acceptance Suite (`syncbugs`, `nondet`, `faultcost`, `assumeaudit`, `nipbt`) & Full Verification

**Files:**
- Create: `src/cmd/verify/testdata/acceptance_check/{syncbugs,nondet,faultcost,assumeaudit,nipbt}/`
- Modify: `src/cmd/verify/acceptance_check_test.go`

- [ ] **Step 1–4:** Add all 5 brownfield acceptance fixtures (each tested clean PASS + bug-injected FAIL + `-replay` deterministic reproduction), run the full Phase 1 + Phase 2 verification suite, verify `go build` SHA-256 identity and zero `src/runtime`/`src/sync` edits, commit cleanly, and push `feat/formal-verification`.
