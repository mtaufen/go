package checkrt_test

import (
	"context"
	"encoding/json"
	"io"
	"math"
	"slices"
	"strings"
	"testing"
	"unsafe"

	verify "github.com/mtaufen/go-verify"
	"github.com/mtaufen/go-verify/checkrt"
)

type exportedPoint struct {
	X int
	Y int
}

type structWithUnexported struct {
	Public  int
	private int
}

func TestAuditAssumeContractPrePost(t *testing.T) {
	cfg := checkrt.ExploreConfig{MaxSchedules: 40, Seed: 7}

	// Passing Pre/Post through Runner.RunVerifyFunc + AuditResults().
	absPos := func(x int) int {
		if x < 0 {
			return -x
		}
		return x
	}
	r := checkrt.NewRunner(cfg)
	r.RunVerifyFunc("VerifyAbsContract", func(v *verify.V) {
		verify.AssumeContract(absPos, verify.Contract{
			Pre:  func(x int) bool { return x > -1000 && x < 1000 },
			Post: func(x, res int) bool { return res >= 0 && (res == x || res == -x) },
		})
	})
	audits := r.AuditResults()
	if len(audits) != 1 {
		t.Fatalf("expected 1 audit result, got %d", len(audits))
	}
	if audits[0].Status != "passed" || audits[0].PassedTrials == 0 {
		t.Fatalf("expected passing AssumeContract audit, got %+v", audits[0])
	}
	if audits[0].Kind != "assume_contract" {
		t.Fatalf("expected kind assume_contract, got %q", audits[0].Kind)
	}

	// Failing Post must report status="failed" with Kind="contract_violation".
	buggyAbs := func(x int) int { return x }
	failRes := checkrt.AuditContract(cfg, buggyAbs, verify.Contract{
		Pre:  func(x int) bool { return x < 0 },
		Post: func(x, res int) bool { return res >= 0 },
	})
	if failRes.Status != "failed" {
		t.Fatalf("expected failed status for buggy Post, got %+v", failRes)
	}
	if failRes.Counterexample == nil || failRes.Counterexample.Kind != "contract_violation" {
		t.Fatalf("expected contract_violation counterexample, got %+v", failRes.Counterexample)
	}
}

func TestAuditAssumeContractPure(t *testing.T) {
	cfg := checkrt.ExploreConfig{MaxSchedules: 32, Seed: 11}

	pureAdd := func(a, b int) int { return a + b }
	passRes := checkrt.AuditContract(cfg, pureAdd, verify.Contract{
		Qualifiers: []verify.Qualifier{verify.Pure()},
	})
	if passRes.Status != "passed" {
		t.Fatalf("expected pure function to pass, got %+v", passRes)
	}

	// Impure function returning different outputs on identical calls.
	counter := 0
	impureFn := func(x int) int {
		counter++
		return x + counter
	}
	failRes := checkrt.AuditContract(cfg, impureFn, verify.Contract{
		Qualifiers: []verify.Qualifier{verify.Pure()},
	})
	if failRes.Status != "failed" || failRes.Counterexample == nil || failRes.Counterexample.Kind != "contract_violation" {
		t.Fatalf("expected impure function to fail Pure audit, got %+v", failRes)
	}

	// Function that mutates its slice input violates Pure.
	mutatingFn := func(s []int) int {
		if len(s) > 0 {
			s[0]++
		}
		return len(s)
	}
	mutFail := checkrt.AuditContract(cfg, mutatingFn, verify.Contract{
		Qualifiers: []verify.Qualifier{verify.Pure()},
	})
	if mutFail.Status != "failed" || mutFail.Counterexample == nil || mutFail.Counterexample.Kind != "contract_violation" {
		t.Fatalf("expected input-mutating function to fail Pure audit, got %+v", mutFail)
	}
}

func TestAuditAssumeContractReadsAndMutates(t *testing.T) {
	cfg := checkrt.ExploreConfig{MaxSchedules: 32, Seed: 19}

	// Clean: reads arg 0, mutates arg 1.
	cleanCopy := func(src, dst []byte) int {
		n := copy(dst, src)
		return n
	}
	passRes := checkrt.AuditContract(cfg, cleanCopy, verify.Contract{
		Qualifiers: []verify.Qualifier{verify.Reads(0), verify.Mutates(1)},
	})
	if passRes.Status != "passed" {
		t.Fatalf("expected clean Reads(0)/Mutates(1) to pass, got %+v", passRes)
	}

	// Buggy: unexpectedly mutates arg 0 despite Reads(0), Mutates(1).
	buggyMutatesSrc := func(src, dst []byte) int {
		if len(src) > 0 {
			src[0] ^= 0xff
		}
		return copy(dst, src)
	}
	failRes := checkrt.AuditContract(cfg, buggyMutatesSrc, verify.Contract{
		Qualifiers: []verify.Qualifier{verify.Reads(0), verify.Mutates(1)},
	})
	if failRes.Status != "failed" || failRes.Counterexample == nil || failRes.Counterexample.Kind != "contract_violation" {
		t.Fatalf("expected unexpected mutation of arg 0 to fail, got %+v", failRes)
	}

	// Reads-only without Mutates: mutating arg 0 must fail.
	readsFail := checkrt.AuditContract(cfg, func(buf []int) int {
		if len(buf) > 0 {
			buf[0] = buf[0] + 1
		}
		return len(buf)
	}, verify.Contract{
		Qualifiers: []verify.Qualifier{verify.Reads(0)},
	})
	if readsFail.Status != "failed" || readsFail.Counterexample == nil || readsFail.Counterexample.Kind != "contract_violation" {
		t.Fatalf("expected Reads(0) violation to fail, got %+v", readsFail)
	}
}

func TestAuditAssumeContractNoAliasRetain(t *testing.T) {
	cfg := checkrt.ExploreConfig{MaxSchedules: 32, Seed: 23}

	// Clean: returns a fresh defensive copy of the caller's slice.
	defensiveClone := func(in []byte) []byte {
		return slices.Clone(in)
	}
	passRes := checkrt.AuditContract(cfg, defensiveClone, verify.Contract{
		Qualifiers: []verify.Qualifier{verify.NoAliasRetain()},
	})
	if passRes.Status != "passed" {
		t.Fatalf("expected defensive clone to pass NoAliasRetain, got %+v", passRes)
	}

	// Buggy: returns a subslice aliasing the caller's backing array.
	aliasedReturn := func(in []byte) []byte {
		return in
	}
	failRes := checkrt.AuditContract(cfg, aliasedReturn, verify.Contract{
		Qualifiers: []verify.Qualifier{verify.NoAliasRetain()},
	})
	if failRes.Status != "failed" || failRes.Counterexample == nil || failRes.Counterexample.Kind != "contract_violation" {
		t.Fatalf("expected aliased slice return to fail NoAliasRetain, got %+v", failRes)
	}
	if !strings.Contains(failRes.Counterexample.Message, "NoAliasRetain") {
		t.Fatalf("expected NoAliasRetain message, got %q", failRes.Counterexample.Message)
	}
}

func TestAuditAssumeContractThreadSafe(t *testing.T) {
	cfg := checkrt.ExploreConfig{MaxSchedules: 16, Seed: 29}

	// Passing: mutex-protected shared counter using Scheduler's virtualized
	// mutex & memory hooks (mirrors -verifycheck compiler instrumentation).
	var safeMu int
	var safeShared int
	safeFn := func(delta int) int {
		s := checkrt.ActiveScheduler()
		if s != nil {
			s.OnMutexLock(uintptr(unsafe.Pointer(&safeMu)))
			s.OnWrite(uintptr(unsafe.Pointer(&safeShared)), unsafe.Sizeof(safeShared))
		}
		safeShared += delta
		out := safeShared
		if s != nil {
			s.OnMutexUnlock(uintptr(unsafe.Pointer(&safeMu)))
		}
		return out
	}
	passRes := checkrt.AuditContract(cfg, safeFn, verify.Contract{
		Qualifiers: []verify.Qualifier{verify.ThreadSafe()},
	})
	if passRes.Status != "passed" {
		t.Fatalf("expected mutex-protected function to pass ThreadSafe, got %+v", passRes)
	}

	// Failing: unprotected concurrent write detected by Scheduler + RaceDetector.
	var racyShared int
	racyFn := func(delta int) int {
		s := checkrt.ActiveScheduler()
		if s != nil {
			s.OnWrite(uintptr(unsafe.Pointer(&racyShared)), unsafe.Sizeof(racyShared))
		}
		racyShared += delta
		return racyShared
	}
	failRes := checkrt.AuditContract(cfg, racyFn, verify.Contract{
		Qualifiers: []verify.Qualifier{verify.ThreadSafe()},
	})
	if failRes.Status != "failed" {
		t.Fatalf("expected racy function to fail ThreadSafe, got %+v", failRes)
	}
	if failRes.Counterexample == nil || failRes.Counterexample.Kind != "data_race" {
		t.Fatalf("expected data_race counterexample for racy ThreadSafe, got %+v", failRes.Counterexample)
	}
}

func TestAuditAssumeContractVacuousPreInconclusive(t *testing.T) {
	cfg := checkrt.ExploreConfig{MaxSchedules: 32, Seed: 31}

	// Pre that admits 0 inputs MUST return "inconclusive" (NEVER "passed").
	res := checkrt.AuditContract(cfg, func(x int) int { return x }, verify.Contract{
		Pre:  func(x int) bool { return false },
		Post: func(x, r int) bool { return r == x },
	})
	if res.Status != "inconclusive" {
		t.Fatalf("expected inconclusive status for vacuous Pre, got %+v", res)
	}
	if res.PassedTrials != 0 {
		t.Fatalf("expected PassedTrials=0 for vacuous Pre, got %d", res.PassedTrials)
	}
	if res.Note == "" {
		t.Fatalf("expected explanatory Note for inconclusive audit")
	}
}

func TestAuditAssumeContractUnsynthesizableTypesSkipped(t *testing.T) {
	cfg := checkrt.ExploreConfig{MaxSchedules: 16, Seed: 37}

	cases := []struct {
		name     string
		fn       any
		wantSub  string
	}{
		{
			name:    "context.Context",
			fn:      func(ctx context.Context, x int) int { return x },
			wantSub: "context.Context",
		},
		{
			name:    "io.Reader",
			fn:      func(r io.Reader) int { return 0 },
			wantSub: "io.Reader",
		},
		{
			name:    "func_param",
			fn:      func(cb func(int) int, x int) int { return cb(x) },
			wantSub: "function type",
		},
		{
			name:    "unexported_struct_field",
			fn:      func(s structWithUnexported) int { return s.Public },
			wantSub: "unexported field",
		},
		{
			name:    "chan_param",
			fn:      func(ch chan int) {},
			wantSub: "channel type",
		},
		{
			name:    "unsafe_pointer",
			fn:      func(p unsafe.Pointer) bool { return p == nil },
			wantSub: "unsafe.Pointer",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			res := checkrt.AuditContract(cfg, tc.fn, verify.Contract{})
			if res.Status != "audit_skipped" {
				t.Fatalf("case %s: status = %q, want audit_skipped (note=%q)", tc.name, res.Status, res.Note)
			}
			if !strings.Contains(res.Note, tc.wantSub) {
				t.Fatalf("case %s: note = %q, want substring %q", tc.name, res.Note, tc.wantSub)
			}
		})
	}

	// Contrast: struct with all exported fields IS synthesizable.
	okRes := checkrt.AuditContract(cfg, func(p *exportedPoint) int {
		if p == nil {
			return 0
		}
		return p.X + p.Y
	}, verify.Contract{
		Post: func(p *exportedPoint, out int) bool {
			if p == nil {
				return out == 0
			}
			return out == p.X+p.Y
		},
	})
	if okRes.Status != "passed" {
		t.Fatalf("expected exported struct pointer to be synthesizable and pass, got %+v", okRes)
	}
}

func TestAuditAssumeRelContract(t *testing.T) {
	cfg := checkrt.ExploreConfig{MaxSchedules: 40, Seed: 41}

	// Passing monotonic function: x1 <= x2 ==> f(x1) <= f(x2).
	mono := func(x int) int { return 2*x + 5 }
	r := checkrt.NewRunner(cfg)
	r.RunVerifyFunc("VerifyRelContract", func(v *verify.V) {
		verify.AssumeRelContract(mono, verify.RelContract{
			RelPre:  func(x1, x2 int) bool { return x1 <= x2 },
			RelPost: func(x1, r1, x2, r2 int) bool { return r1 <= r2 },
		})
	})
	audits := r.AuditResults()
	if len(audits) != 1 || audits[0].Status != "passed" || audits[0].Kind != "assume_rel_contract" {
		t.Fatalf("expected passing AssumeRelContract audit, got %+v", audits)
	}

	// Failing non-monotonic function: x^2 does not preserve x1 <= x2 for negative x1.
	nonMono := func(x int) int { return x * x }
	failRes := checkrt.AuditRelContract(cfg, nonMono, verify.RelContract{
		RelPre:  func(x1, x2 int) bool { return x1 <= x2 },
		RelPost: func(x1, r1, x2, r2 int) bool { return r1 <= r2 },
	})
	if failRes.Status != "failed" || failRes.Counterexample == nil || failRes.Counterexample.Kind != "contract_violation" {
		t.Fatalf("expected failing AssumeRelContract audit, got %+v", failRes)
	}

	// Vacuous RelPre -> inconclusive.
	vacRes := checkrt.AuditRelContract(cfg, mono, verify.RelContract{
		RelPre:  func(x1, x2 int) bool { return false },
		RelPost: func(x1, r1, x2, r2 int) bool { return r1 <= r2 },
	})
	if vacRes.Status != "inconclusive" || vacRes.PassedTrials != 0 {
		t.Fatalf("expected inconclusive for vacuous RelPre, got %+v", vacRes)
	}

	// Unsynthesizable input -> audit_skipped.
	skipRes := checkrt.AuditRelContract(cfg, func(ctx context.Context) int { return 1 }, verify.RelContract{})
	if skipRes.Status != "audit_skipped" {
		t.Fatalf("expected audit_skipped for context.Context RelContract, got %+v", skipRes)
	}
}

func TestAuditRefModel(t *testing.T) {
	cfg := checkrt.ExploreConfig{MaxSchedules: 40, Seed: 43}

	// Matching concrete vs reference model passes via Runner.
	fastSum := func(xs []int) int {
		total := 0
		for _, v := range xs {
			total += v
		}
		return total
	}
	modelSum := func(xs []int) int {
		if len(xs) == 0 {
			return 0
		}
		s := 0
		for i := len(xs) - 1; i >= 0; i-- {
			s += xs[i]
		}
		return s
	}
	r := checkrt.NewRunner(cfg)
	r.RunVerifyFunc("VerifyRefModel", func(v *verify.V) {
		verify.RefModel(fastSum, modelSum)
	})
	audits := r.AuditResults()
	if len(audits) != 1 || audits[0].Status != "passed" || audits[0].Kind != "ref_model" {
		t.Fatalf("expected passing RefModel audit, got %+v", audits)
	}

	// Buggy concrete implementation fails with Kind="refmodel_mismatch".
	buggySum := func(xs []int) int {
		total := 0
		for _, v := range xs {
			if v == 42 {
				continue
			}
			total += v
		}
		return total
	}
	failRes := checkrt.AuditRefModel(cfg, buggySum, modelSum)
	if failRes.Status != "failed" {
		t.Fatalf("expected failed RefModel audit, got %+v", failRes)
	}
	if failRes.Counterexample == nil || failRes.Counterexample.Kind != "refmodel_mismatch" {
		t.Fatalf("expected refmodel_mismatch counterexample, got %+v", failRes.Counterexample)
	}

	// Unsynthesizable input -> audit_skipped.
	skipRes := checkrt.AuditRefModel(cfg, func(r io.Reader) int { return 0 }, func(r io.Reader) int { return 0 })
	if skipRes.Status != "audit_skipped" {
		t.Fatalf("expected audit_skipped for io.Reader RefModel, got %+v", skipRes)
	}

	// Verify AuditResult JSON schema round-trip.
	raw, err := json.Marshal(failRes)
	if err != nil {
		t.Fatalf("marshal AuditResult: %v", err)
	}
	var decoded checkrt.AuditResult
	if err := json.Unmarshal(raw, &decoded); err != nil {
		t.Fatalf("unmarshal AuditResult: %v", err)
	}
	if decoded.Kind != failRes.Kind || decoded.Status != failRes.Status || decoded.Target != failRes.Target || decoded.Counterexample == nil || decoded.Counterexample.Kind != "refmodel_mismatch" {
		t.Fatalf("JSON round-trip mismatch: got %+v, want %+v", decoded, failRes)
	}
}

type cyclicNode struct {
	Val  int
	Next *cyclicNode
}

type floatHolder struct {
	V float64
}

func TestAuditReviewRegressions(t *testing.T) {
	cfg := checkrt.ExploreConfig{MaxSchedules: 32, Seed: 53}

	t.Run("nan_returning_pure_and_refmodel_no_false_positive", func(t *testing.T) {
		sqrtFn := func(x float64) float64 {
			return math.Sqrt(x) // returns NaN for negative x
		}
		pureRes := checkrt.AuditContract(cfg, sqrtFn, verify.Contract{
			Qualifiers: []verify.Qualifier{verify.Pure()},
		})
		if pureRes.Status != "passed" {
			t.Fatalf("expected NaN-returning Pure function to pass, got %+v", pureRes)
		}

		// Also verify NaN inside a struct under RefModel.
		realStruct := func(x float64) floatHolder { return floatHolder{V: math.Sqrt(x)} }
		modelStruct := func(x float64) floatHolder {
			if x < 0 {
				return floatHolder{V: math.NaN()}
			}
			return floatHolder{V: math.Sqrt(x)}
		}
		refRes := checkrt.AuditRefModel(cfg, realStruct, modelStruct)
		if refRes.Status != "passed" {
			t.Fatalf("expected NaN-returning RefModel to pass, got %+v", refRes)
		}

		// NoAliasRetain on NaN-returning function taking slice must not false-positive.
		noAliasNaN := func(xs []float64) float64 {
			if len(xs) == 0 {
				return 0
			}
			return math.NaN()
		}
		naRes := checkrt.AuditContract(cfg, noAliasNaN, verify.Contract{
			Qualifiers: []verify.Qualifier{verify.NoAliasRetain()},
		})
		if naRes.Status != "passed" {
			t.Fatalf("expected NaN-returning NoAliasRetain to pass, got %+v", naRes)
		}
	})

	t.Run("no_alias_retain_catches_aliased_struct_ptr_and_struct_slice", func(t *testing.T) {
		// Aliased *exportedPoint (scalar fields X, Y) MUST fail NoAliasRetain.
		aliasedPtr := func(p *exportedPoint) *exportedPoint { return p }
		ptrFail := checkrt.AuditContract(cfg, aliasedPtr, verify.Contract{
			Qualifiers: []verify.Qualifier{verify.NoAliasRetain()},
		})
		if ptrFail.Status != "failed" || ptrFail.Counterexample == nil || ptrFail.Counterexample.Kind != "contract_violation" {
			t.Fatalf("expected aliased *exportedPoint to fail NoAliasRetain, got %+v", ptrFail)
		}

		// Defensively copied *exportedPoint MUST pass NoAliasRetain.
		clonedPtr := func(p *exportedPoint) *exportedPoint {
			if p == nil {
				return nil
			}
			cp := *p
			return &cp
		}
		ptrPass := checkrt.AuditContract(cfg, clonedPtr, verify.Contract{
			Qualifiers: []verify.Qualifier{verify.NoAliasRetain()},
		})
		if ptrPass.Status != "passed" {
			t.Fatalf("expected cloned *exportedPoint to pass NoAliasRetain, got %+v", ptrPass)
		}

		// Aliased []exportedPoint (slice of structs with scalar fields) MUST fail NoAliasRetain.
		aliasedSlice := func(ps []exportedPoint) []exportedPoint { return ps }
		slFail := checkrt.AuditContract(cfg, aliasedSlice, verify.Contract{
			Qualifiers: []verify.Qualifier{verify.NoAliasRetain()},
		})
		if slFail.Status != "failed" || slFail.Counterexample == nil || slFail.Counterexample.Kind != "contract_violation" {
			t.Fatalf("expected aliased []exportedPoint to fail NoAliasRetain, got %+v", slFail)
		}

		// Defensively copied []exportedPoint MUST pass NoAliasRetain.
		clonedSlice := func(ps []exportedPoint) []exportedPoint { return slices.Clone(ps) }
		slPass := checkrt.AuditContract(cfg, clonedSlice, verify.Contract{
			Qualifiers: []verify.Qualifier{verify.NoAliasRetain()},
		})
		if slPass.Status != "passed" {
			t.Fatalf("expected cloned []exportedPoint to pass NoAliasRetain, got %+v", slPass)
		}
	})

	t.Run("cyclic_pointer_graph_does_not_stack_overflow", func(t *testing.T) {
		// Function that returns a fresh self-cyclic *cyclicNode (no alias to input).
		makeFreshCycle := func(n *cyclicNode) *cyclicNode {
			out := &cyclicNode{Val: 7}
			if n != nil {
				out.Val = n.Val
			}
			out.Next = out // self-cycle
			return out
		}
		pureRes := checkrt.AuditContract(cfg, makeFreshCycle, verify.Contract{
			Qualifiers: []verify.Qualifier{verify.Pure(), verify.NoAliasRetain()},
		})
		if pureRes.Status != "passed" {
			t.Fatalf("expected fresh cyclic *cyclicNode to pass Pure+NoAliasRetain without stack overflow, got %+v", pureRes)
		}

		// Function that creates a cycle in the caller's node and returns it (aliased!).
		mutatingCycle := func(n *cyclicNode) *cyclicNode {
			if n == nil {
				return nil
			}
			n.Next = n // self-cycle on caller-owned pointer
			return n
		}
		aliasFail := checkrt.AuditContract(cfg, mutatingCycle, verify.Contract{
			Qualifiers: []verify.Qualifier{verify.NoAliasRetain()},
		})
		if aliasFail.Status != "failed" || aliasFail.Counterexample == nil || aliasFail.Counterexample.Kind != "contract_violation" {
			t.Fatalf("expected aliased cyclic *cyclicNode to fail NoAliasRetain cleanly, got %+v", aliasFail)
		}

		// RefModel comparing two functions returning structurally identical cyclic graphs.
		refRes := checkrt.AuditRefModel(cfg, makeFreshCycle, makeFreshCycle)
		if refRes.Status != "passed" {
			t.Fatalf("expected cyclic RefModel to pass cleanly, got %+v", refRes)
		}
	})
}

