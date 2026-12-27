package checkrt_test

import (
	"testing"
	"unsafe"

	verify "github.com/mtaufen/go-verify"
	"github.com/mtaufen/go-verify/checkrt"
)

var testPackageGlobal int

func TestVClockRaceDetectorMultiWordAndGCReuse(t *testing.T) {
	rd := checkrt.NewRaceDetector()

	// Allocate a 16-byte logical object (e.g. a Go string header or 2-word struct).
	base := uintptr(0x100000)
	objID1 := rd.Alloc(base, 16)
	if objID1 == 0 {
		t.Fatal("expected non-zero objID from Alloc")
	}

	gotID, gotOff, isGlobal := rd.Normalize(base + 8)
	if gotID != objID1 || gotOff != 8 || isGlobal {
		t.Fatalf("Normalize(base+8) = (%d, %d, %v), want (%d, 8, false)", gotID, gotOff, isGlobal, objID1)
	}

	// Verify package global normalization and dirty global detection.
	globalAddr := uintptr(unsafe.Pointer(&testPackageGlobal))
	_, _, gIsGlobal := rd.Normalize(globalAddr)
	if !gIsGlobal {
		t.Fatalf("expected package global addr %#x to normalize as isGlobal=true", globalAddr)
	}
	if rd.DirtyGlobals() {
		t.Fatal("expected DirtyGlobals() == false before writing global")
	}
	vcG := checkrt.NewVClock()
	vcG.Tick(1)
	if rep := rd.RecordWrite(1, vcG, globalAddr, unsafe.Sizeof(testPackageGlobal)); rep != nil {
		t.Fatalf("unexpected race on first global write: %+v", rep)
	}
	if !rd.DirtyGlobals() {
		t.Fatal("expected DirtyGlobals() == true after writing package global")
	}

	// 1. Overlapping multi-word race: G1 writes [base, base+16), G2 concurrently reads [base+8, base+16).
	vc1 := checkrt.NewVClock()
	vc1.Tick(1)
	vc2 := checkrt.NewVClock()
	vc2.Tick(2)

	if rep := rd.RecordWrite(1, vc1, base, 16); rep != nil {
		t.Fatalf("unexpected race on initial write: %+v", rep)
	}
	rep := rd.RecordRead(2, vc2, base+8, 8)
	if rep == nil {
		t.Fatal("expected RaceReport for overlapping [base, base+16) write vs [base+8, base+16) read")
	}
	if rep.ObjID != objID1 || rep.PrevGID != 1 || rep.CurrGID != 2 {
		t.Fatalf("unexpected race report metadata: %+v", rep)
	}

	// 2. Happens-before ordered accesses (simulating mutex / chan / atomic / wg / sync.Once / spawn)
	// must NOT produce false positives.
	base2 := uintptr(0x200000)
	rd.Alloc(base2, 16)
	vcA := checkrt.NewVClock()
	vcA.Tick(1)
	if rep := rd.RecordWrite(1, vcA, base2, 16); rep != nil {
		t.Fatalf("unexpected race on HB write: %+v", rep)
	}
	// Simulate synchronization: G2 acquires G1's clock (mutex unlock->lock, chan send->recv, Once, WG, spawn).
	vcB := vcA.Clone()
	vcB.Tick(2)
	if rep := rd.RecordRead(2, vcB, base2+8, 8); rep != nil {
		t.Fatalf("false-positive race on HB-ordered read: %+v", rep)
	}
	if rep := rd.RecordWrite(2, vcB, base2, 16); rep != nil {
		t.Fatalf("false-positive race on HB-ordered write: %+v", rep)
	}

	// 3. GC reuse: reallocating the exact same address [base, base+16) clears stale history.
	objID2 := rd.Alloc(base, 16)
	if objID2 == objID1 {
		t.Fatalf("expected fresh objID on GC reuse, got same %d", objID2)
	}
	vc3 := checkrt.NewVClock()
	vc3.Tick(3)
	// G3 has no HB relationship with G1 or G2, yet must NOT see a phantom race against recycled memory.
	if rep := rd.RecordRead(3, vc3, base+8, 8); rep != nil {
		t.Fatalf("phantom GC-reuse race after Alloc on recycled address: %+v", rep)
	}
	if rep := rd.RecordWrite(3, vc3, base, 16); rep != nil {
		t.Fatalf("phantom GC-reuse write race after Alloc on recycled address: %+v", rep)
	}
}

func TestDPORReducesRedundantInterleavings(t *testing.T) {
	// Model a small 2-thread transition system:
	// - Independent workload: T1 does 3 steps on obj1, T2 does 3 steps on obj2.
	//   Brute force interleavings = C(6,3) = 20. DPOR should explore strictly fewer (ideally 1).
	// - Dependent conflict workload: T1 writes (objShared, 0) = 1; T2 writes (objShared, 0) = 2 then asserts val == 2
	//   Wait: if T1 runs between T2's write and T2's read, assertion fails!
	//   DPOR must detect the conflict on normalized (objShared, 0) and explore the failing interleaving.

	indepCount := 0
	expIndep := checkrt.NewDPORExplorer(checkrt.ExploreConfig{
		MaxSchedules: 50,
		Seed:         1,
		EnableDPOR:   true,
	})
	for expIndep.NextSchedule() {
		indepCount++
		p1, p2 := 0, 0
		for p1 < 3 || p2 < 3 {
			var ready []uint64
			if p1 < 3 {
				ready = append(ready, 1)
			}
			if p2 < 3 {
				ready = append(ready, 2)
			}
			chosen := expIndep.ChooseGoroutine(ready)
			if chosen == 1 {
				expIndep.RecordAccess(1, checkrt.AccessKey{ObjID: 10, Offset: 0}, true)
				p1++
			} else {
				expIndep.RecordAccess(2, checkrt.AccessKey{ObjID: 20, Offset: 0}, true)
				p2++
			}
		}
		expIndep.FinishSchedule()
	}
	if indepCount >= 20 {
		t.Fatalf("DPOR did not reduce independent interleavings: explored %d (brute-force=20)", indepCount)
	}
	if indepCount > 3 {
		t.Fatalf("expected DPOR to explore ~1-2 schedules on independent transitions, got %d", indepCount)
	}

	// Dependent conflict: T1 has 1 step (write shared=1), T2 has 2 steps (write shared=2, read shared && check == 2).
	// Bug occurs when T2.step0 -> T1.step0 -> T2.step1.
	foundBug := false
	depCount := 0
	expDep := checkrt.NewDPORExplorer(checkrt.ExploreConfig{
		MaxSchedules: 50,
		Seed:         1,
		EnableDPOR:   true,
	})
	for expDep.NextSchedule() {
		depCount++
		p1, p2 := 0, 0
		shared := 0
		for p1 < 1 || p2 < 2 {
			var ready []uint64
			if p1 < 1 {
				ready = append(ready, 1)
			}
			if p2 < 2 {
				ready = append(ready, 2)
			}
			chosen := expDep.ChooseGoroutine(ready)
			if chosen == 1 {
				expDep.RecordAccess(1, checkrt.AccessKey{ObjID: 99, Offset: 0}, true)
				shared = 1
				p1++
			} else {
				if p2 == 0 {
					expDep.RecordAccess(2, checkrt.AccessKey{ObjID: 99, Offset: 0}, true)
					shared = 2
				} else {
					expDep.RecordAccess(2, checkrt.AccessKey{ObjID: 99, Offset: 0}, false)
					if shared != 2 {
						foundBug = true
					}
				}
				p2++
			}
		}
		expDep.FinishSchedule()
		if foundBug {
			break
		}
	}
	if !foundBug {
		t.Fatalf("DPOR failed to find dependent conflict bug in %d schedules", depCount)
	}
}

func TestPCTFindsDepth2BugDeterministically(t *testing.T) {
	// A depth-2 ordering bug across 3 logical threads:
	// Bug triggers iff step order hits: T1.0 -> T2.0 -> T3.0 -> T1.1 -> T2.1 -> T3.1 (or specifically
	// phase goes 0 -> 1 (by T1) -> 2 (by T2) -> 3 (by T3) before T1 finishes).
	runModel := func(sched *checkrt.Schedule, cfg checkrt.ExploreConfig) (bool, checkrt.Schedule) {
		if sched != nil {
			cfg.Replay = sched
			cfg.MaxSchedules = 1
		}
		exp := checkrt.NewExplorer(cfg)
		for exp.NextSchedule() {
			p := [4]int{} // 1..3
			state := 0
			bug := false
			for p[1] < 2 || p[2] < 2 || p[3] < 2 {
				var ready []uint64
				for gid := uint64(1); gid <= 3; gid++ {
					if p[gid] < 2 {
						ready = append(ready, gid)
					}
				}
				chosen := exp.ChooseGoroutine(ready)
				switch chosen {
				case 1:
					if p[1] == 0 {
						if state == 0 {
							state = 1
						}
					} else {
						if state == 3 {
							bug = true
						}
					}
				case 2:
					if p[2] == 0 && state == 1 {
						state = 2
					}
				case 3:
					if p[3] == 0 && state == 2 {
						state = 3
					}
				}
				p[chosen]++
			}
			recorded := exp.FinishSchedule()
			if bug {
				return true, recorded
			}
		}
		return false, checkrt.Schedule{}
	}

	found, ceSched := runModel(nil, checkrt.ExploreConfig{
		MaxSchedules: 100,
		Seed:         42,
		PCTDepth:     2,
		EnableDPOR:   false,
	})
	if !found {
		t.Fatal("PCT failed to find depth-2 ordering bug within 100 schedules")
	}

	// Replay must reproduce the bug 5/5 times identically.
	for i := 0; i < 5; i++ {
		repro, replaySched := runModel(&ceSched, checkrt.ExploreConfig{Seed: 999})
		if !repro {
			t.Fatalf("replay %d/5 failed to reproduce depth-2 bug", i+1)
		}
		if len(replaySched.Choices) != len(ceSched.Choices) {
			t.Fatalf("replay %d choice length mismatch: got %d, want %d", i+1, len(replaySched.Choices), len(ceSched.Choices))
		}
	}
}

func TestScheduleJSONRoundTrip(t *testing.T) {
	ce := checkrt.Counterexample{
		Kind:     "data_race",
		Message:  "concurrent write and read on obj#1+8",
		Property: "VerifyCounter",
		Schedule: checkrt.Schedule{
			Seed:      12345,
			InputSeed: 67890,
			Choices: []checkrt.SchedChoice{
				{Step: 0, Kind: "goroutine", Site: 11, ChosenGID: 1, NumReady: 2},
				{Step: 1, Kind: "select", Site: 22, ChosenGID: 2, ChosenCase: 1, NumReady: 2},
			},
			MapSeeds: []uint64{101, 202},
			FaultEvents: []checkrt.FaultEvent{
				{Step: 1, Kind: "drop", Target: "nodeA->nodeB"},
			},
		},
		Trace: []checkrt.TraceEvent{
			{Step: 0, GID: 1, Kind: "write", ObjID: 1, Offset: 0, Size: 16},
			{Step: 1, GID: 2, Kind: "read", ObjID: 1, Offset: 8, Size: 8},
		},
		SecondRun: &checkrt.RunSummary{
			Seed:         12345,
			InputSeed:    67891,
			Steps:        2,
			Observations: []string{"pub=1"},
		},
		ReplayHint: "--replay=ce.json",
	}

	data1, err := checkrt.EncodeCounterexampleJSON(ce)
	if err != nil {
		t.Fatalf("EncodeCounterexampleJSON #1: %v", err)
	}
	decoded, err := checkrt.DecodeCounterexampleJSON(data1)
	if err != nil {
		t.Fatalf("DecodeCounterexampleJSON: %v", err)
	}
	data2, err := checkrt.EncodeCounterexampleJSON(decoded)
	if err != nil {
		t.Fatalf("EncodeCounterexampleJSON #2: %v", err)
	}
	if string(data1) != string(data2) {
		t.Fatalf("non-deterministic JSON round-trip:\n1: %s\n2: %s", data1, data2)
	}

	// Also verify Runner works cleanly in stock Go 1.24 (without -tags=verifycheck) for basic properties.
	runner := checkrt.NewRunner(checkrt.ExploreConfig{MaxSchedules: 5, Seed: 7})
	results := runner.RunVerifyFunc("VerifyStockBasic", func(v *verify.V) {
		v.Safety(verify.Sequential(), func(r *verify.Run) {
			x := r.Int(1, 10)
			r.Assert(x >= 1 && x <= 10)
		})
		v.Exists(verify.Sequential(), func(r *verify.Run) {
			r.Assert(true)
		})
	})
	if len(results) != 2 {
		t.Fatalf("expected 2 PropertyResults, got %d", len(results))
	}
	if results[0].Status != "checked" {
		t.Fatalf("expected Safety status=checked, got %+v", results[0])
	}
	if results[1].Status != "skipped" {
		t.Fatalf("expected oracle-less Exists status=skipped, got %+v", results[1])
	}
}

func TestDPORWithSelectAndForcedSteps(t *testing.T) {
	// Interleave ChooseSelect and RecordForcedStep with ChooseGoroutine to
	// verify dporDepth stays aligned and DPOR still discovers the conflict bug.
	foundBug := false
	exp := checkrt.NewDPORExplorer(checkrt.ExploreConfig{
		MaxSchedules: 40,
		Seed:         1,
		EnableDPOR:   true,
	})
	for exp.NextSchedule() {
		// Forced single-ready root step before concurrency begins.
		exp.RecordForcedStep(1)
		exp.ChooseSelect(1, []int{0})
		exp.RecordAccess(1, checkrt.AccessKey{ObjID: 50, Offset: 0}, true)

		p1, p2 := 0, 0
		shared := 0
		for p1 < 1 || p2 < 2 {
			var ready []uint64
			if p1 < 1 {
				ready = append(ready, 1)
			}
			if p2 < 2 {
				ready = append(ready, 2)
			}
			var chosen uint64
			if len(ready) == 1 {
				chosen = ready[0]
				exp.RecordForcedStep(chosen)
			} else {
				chosen = exp.ChooseGoroutine(ready)
			}
			if chosen == 1 {
				exp.ChooseSelect(1, []int{0, 1})
				exp.RecordAccess(1, checkrt.AccessKey{ObjID: 77, Offset: 0}, true)
				shared = 1
				p1++
			} else {
				if p2 == 0 {
					exp.RecordAccess(2, checkrt.AccessKey{ObjID: 77, Offset: 0}, true)
					shared = 2
				} else {
					exp.RecordAccess(2, checkrt.AccessKey{ObjID: 77, Offset: 0}, false)
					if shared != 2 {
						foundBug = true
					}
				}
				p2++
			}
		}
		exp.FinishSchedule()
		if foundBug {
			break
		}
	}
	if !foundBug {
		t.Fatal("DPOR failed to find conflict bug when ChooseSelect and RecordForcedStep were interleaved")
	}
}
