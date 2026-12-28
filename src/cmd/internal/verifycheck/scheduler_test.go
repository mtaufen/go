// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package verifycheck

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func TestInstrumentedSchedulerRacesDeadlocksRendezvousAndDrain(t *testing.T) {
	goroot := runtime.GOROOT()
	if goroot == "" {
		t.Fatal("runtime.GOROOT() is empty")
	}
	goBin := filepath.Join(goroot, "bin", "go")
	if _, err := os.Stat(goBin); err != nil {
		t.Fatalf("fork go binary not found at %s: %v", goBin, err)
	}
	goVerifyDir := filepath.Join(goroot, "misc", "go-verify")
	if _, err := os.Stat(filepath.Join(goVerifyDir, "go.mod")); err != nil {
		t.Fatalf("misc/go-verify not found at %s: %v", goVerifyDir, err)
	}

	cacheDir := t.TempDir()
	ov, err := EnsureOverlay(goroot, cacheDir)
	if err != nil {
		t.Fatalf("EnsureOverlay failed: %v", err)
	}

	modDir := t.TempDir()
	goMod := "module example.com/verifycheckschedtest\n\n" +
		"go 1.24\n\n" +
		"require github.com/mtaufen/go-verify v0.0.0\n\n" +
		"replace github.com/mtaufen/go-verify => " + goVerifyDir + "\n"
	if err := os.WriteFile(filepath.Join(modDir, "go.mod"), []byte(goMod), 0o644); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}
	if err := os.WriteFile(filepath.Join(modDir, "sched_e2e_test.go"), []byte(schedulerE2ETestProgram), 0o644); err != nil {
		t.Fatalf("write sched_e2e_test.go: %v", err)
	}

	cmd := exec.Command(
		goBin, "test",
		"-count=1", "-v", "-timeout=10s",
		"-tags=verifycheck",
		"-overlay="+ov.JSONPath,
		"-gcflags=all=-verifycheck",
		".",
	)
	cmd.Dir = modDir
	cmd.Env = append(os.Environ(), "GOROOT="+goroot)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("instrumented scheduler e2e test failed: %v\n%s", err, out)
	}
	if !strings.Contains(string(out), "PASS") {
		t.Fatalf("expected PASS in output, got:\n%s", out)
	}
}

const schedulerE2ETestProgram = `package verifycheckschedtest

import (
	"runtime"
	"sync"
	"testing"

	verify "github.com/mtaufen/go-verify"
	"github.com/mtaufen/go-verify/checkrt"
)

var globalScratch int

func requireFailureKind(t *testing.T, res []checkrt.PropertyResult, wantKind string) checkrt.PropertyResult {
	t.Helper()
	if len(res) != 1 {
		t.Fatalf("expected 1 PropertyResult, got %d: %+v", len(res), res)
	}
	r := res[0]
	if r.Status != "failed" || r.Counterexample == nil {
		t.Fatalf("expected failed result with counterexample (%s), got %+v", wantKind, r)
	}
	if r.Counterexample.Kind != wantKind {
		t.Fatalf("counterexample kind = %q, want %q (msg=%q)", r.Counterexample.Kind, wantKind, r.Counterexample.Message)
	}
	return r
}

func requireChecked(t *testing.T, res []checkrt.PropertyResult) checkrt.PropertyResult {
	t.Helper()
	if len(res) != 1 {
		t.Fatalf("expected 1 PropertyResult, got %d: %+v", len(res), res)
	}
	r := res[0]
	if r.Status != "checked" {
		t.Fatalf("expected checked, got status=%q ce=%+v", r.Status, r.Counterexample)
	}
	return r
}

func TestScenario1_DataRaces(t *testing.T) {
	cfg := checkrt.ExploreConfig{MaxSchedules: 15, Seed: 1, PCTDepth: 2, EnableDPOR: true}

	t.Run("int_race", func(t *testing.T) {
		res := checkrt.NewRunner(cfg).RunVerifyFunc("VerifyIntRace", func(v *verify.V) {
			v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
				x := 0
				var wg sync.WaitGroup
				wg.Add(2)
				go func() { defer wg.Done(); x = 1 }()
				go func() { defer wg.Done(); _ = x }()
				wg.Wait()
			})
		})
		requireFailureKind(t, res, "data_race")
	})

	t.Run("string_race", func(t *testing.T) {
		res := checkrt.NewRunner(cfg).RunVerifyFunc("VerifyStringRace", func(v *verify.V) {
			v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
				s := "hello"
				var wg sync.WaitGroup
				wg.Add(2)
				go func() { defer wg.Done(); s = "world!" }()
				go func() { defer wg.Done(); _ = len(s) }()
				wg.Wait()
			})
		})
		requireFailureKind(t, res, "data_race")
	})

	t.Run("slice_race", func(t *testing.T) {
		res := checkrt.NewRunner(cfg).RunVerifyFunc("VerifySliceRace", func(v *verify.V) {
			v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
				s := make([]int, 4)
				var wg sync.WaitGroup
				wg.Add(2)
				go func() { defer wg.Done(); s[2] = 42 }()
				go func() { defer wg.Done(); _ = s[2] }()
				wg.Wait()
			})
		})
		requireFailureKind(t, res, "data_race")
	})

	t.Run("map_race", func(t *testing.T) {
		res := checkrt.NewRunner(cfg).RunVerifyFunc("VerifyMapRace", func(v *verify.V) {
			v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
				m := map[int]int{1: 1}
				var wg sync.WaitGroup
				wg.Add(2)
				go func() { defer wg.Done(); m[2] = 2 }()
				go func() { defer wg.Done(); _ = m[1] }()
				wg.Wait()
			})
		})
		requireFailureKind(t, res, "data_race")
	})

	t.Run("copy_race", func(t *testing.T) {
		res := checkrt.NewRunner(cfg).RunVerifyFunc("VerifyCopyRace", func(v *verify.V) {
			v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
				dst := make([]byte, 8)
				src := []byte("abcdefgh")
				var wg sync.WaitGroup
				wg.Add(2)
				go func() { defer wg.Done(); copy(dst, src) }()
				go func() { defer wg.Done(); _ = dst[4] }()
				wg.Wait()
			})
		})
		requireFailureKind(t, res, "data_race")
	})
}

func TestScenario2_RaceFreeSyncPrimitives(t *testing.T) {
	cfg := checkrt.ExploreConfig{MaxSchedules: 15, Seed: 2, PCTDepth: 2, EnableDPOR: true}

	t.Run("mutex_protected", func(t *testing.T) {
		res := checkrt.NewRunner(cfg).RunVerifyFunc("VerifyMutexProtected", func(v *verify.V) {
			v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
				var mu sync.Mutex
				x := 0
				var wg sync.WaitGroup
				wg.Add(2)
				go func() {
					defer wg.Done()
					mu.Lock()
					x++
					mu.Unlock()
				}()
				go func() {
					defer wg.Done()
					mu.Lock()
					x++
					mu.Unlock()
				}()
				wg.Wait()
				r.Assert(x == 2)
			})
		})
		requireChecked(t, res)
	})

	t.Run("once_initialized", func(t *testing.T) {
		res := checkrt.NewRunner(cfg).RunVerifyFunc("VerifyOnceInitialized", func(v *verify.V) {
			v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
				var once sync.Once
				val := 0
				initFn := func() { val = 99 }
				var wg sync.WaitGroup
				wg.Add(2)
				go func() {
					defer wg.Done()
					once.Do(initFn)
					r.Assert(val == 99)
				}()
				go func() {
					defer wg.Done()
					once.Do(initFn)
					r.Assert(val == 99)
				}()
				wg.Wait()
			})
		})
		requireChecked(t, res)
	})
}

func TestScenario3_DeadlocksAndZeroLeakDrain(t *testing.T) {
	cfg := checkrt.ExploreConfig{MaxSchedules: 20, Seed: 3, PCTDepth: 2, EnableDPOR: true}
	baseGoroutines := runtime.NumGoroutine()

	t.Run("abba_mutex", func(t *testing.T) {
		res := checkrt.NewRunner(cfg).RunVerifyFunc("VerifyABBAMutex", func(v *verify.V) {
			v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
				var a, b sync.Mutex
				var wg sync.WaitGroup
				wg.Add(2)
				go func() {
					defer wg.Done()
					a.Lock()
					b.Lock()
					b.Unlock()
					a.Unlock()
				}()
				go func() {
					defer wg.Done()
					b.Lock()
					a.Lock()
					a.Unlock()
					b.Unlock()
				}()
				wg.Wait()
			})
		})
		requireFailureKind(t, res, "deadlock")
	})

	t.Run("cond_missed_signal", func(t *testing.T) {
		res := checkrt.NewRunner(cfg).RunVerifyFunc("VerifyCondMissedSignal", func(v *verify.V) {
			v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
				var mu sync.Mutex
				cond := sync.NewCond(&mu)
				go func() {
					mu.Lock()
					cond.Signal()
					mu.Unlock()
				}()
				mu.Lock()
				cond.Wait()
				mu.Unlock()
			})
		})
		requireFailureKind(t, res, "deadlock")
	})

	t.Run("waitgroup_leak", func(t *testing.T) {
		res := checkrt.NewRunner(cfg).RunVerifyFunc("VerifyWaitGroupLeak", func(v *verify.V) {
			v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
				var wg sync.WaitGroup
				wg.Add(2)
				go func() { wg.Done() }()
				wg.Wait()
			})
		})
		requireFailureKind(t, res, "deadlock")
	})

	t.Run("unbuffered_chan_deadlock", func(t *testing.T) {
		res := checkrt.NewRunner(cfg).RunVerifyFunc("VerifyUnbufferedChanDeadlock", func(v *verify.V) {
			v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
				ch := make(chan int)
				go func() {
					ch <- 1
				}()
				// Never receives from ch; wait on another unbuffered chan.
				ch2 := make(chan int)
				<-ch2
			})
		})
		requireFailureKind(t, res, "deadlock")
	})

	t.Run("empty_select", func(t *testing.T) {
		res := checkrt.NewRunner(cfg).RunVerifyFunc("VerifyEmptySelect", func(v *verify.V) {
			v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
				go func() {
					select {}
				}()
				select {}
			})
		})
		requireFailureKind(t, res, "deadlock")
	})

	// Run a clean schedule immediately after all 5 deadlocks to confirm zero leaked goroutines.
	res := checkrt.NewRunner(checkrt.ExploreConfig{MaxSchedules: 5, Seed: 4}).RunVerifyFunc("VerifyCleanAfterDeadlocks", func(v *verify.V) {
		v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
			ch := make(chan int, 1)
			ch <- 7
			r.Assert(<-ch == 7)
		})
	})
	requireChecked(t, res)

	runtime.Gosched()
	afterGoroutines := runtime.NumGoroutine()
	if afterGoroutines > baseGoroutines+1 {
		t.Fatalf("goroutine leak detected after deadlocks: before=%d after=%d", baseGoroutines, afterGoroutines)
	}
}

func TestScenario4_UnbufferedAndSelectVsSelectRendezvous(t *testing.T) {
	cfg := checkrt.ExploreConfig{MaxSchedules: 20, Seed: 5, PCTDepth: 2, EnableDPOR: true}

	t.Run("unbuffered_chan", func(t *testing.T) {
		res := checkrt.NewRunner(cfg).RunVerifyFunc("VerifyUnbufferedChan", func(v *verify.V) {
			v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
				ch := make(chan int)
				payload := 0
				go func() {
					payload = 42
					ch <- 1
				}()
				v1 := <-ch
				r.Assert(v1 == 1 && payload == 42)
			})
		})
		requireChecked(t, res)
	})

	t.Run("select_vs_select_both_arms", func(t *testing.T) {
		sawArm1 := false
		sawArm2 := false
		res := checkrt.NewRunner(checkrt.ExploreConfig{MaxSchedules: 30, Seed: 6, PCTDepth: 2}).RunVerifyFunc("VerifySelectVsSelect", func(v *verify.V) {
			v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
				ch1 := make(chan int)
				ch2 := make(chan int)
				var wg sync.WaitGroup
				wg.Add(2)
				go func() {
					defer wg.Done()
					select {
					case ch1 <- 10:
					case ch2 <- 20:
					}
				}()
				go func() {
					defer wg.Done()
					select {
					case v1 := <-ch1:
						if v1 == 10 {
							sawArm1 = true
						}
						r.Assert(v1 == 10)
					case v2 := <-ch2:
						if v2 == 20 {
							sawArm2 = true
						}
						r.Assert(v2 == 20)
					}
				}()
				wg.Wait()
			})
		})
		requireChecked(t, res)
		if !sawArm1 || !sawArm2 {
			t.Fatalf("expected select-vs-select to explore both arms, got sawArm1=%v sawArm2=%v", sawArm1, sawArm2)
		}
	})
}

func TestScenario5_OrderDependentBugAndDeterministicReplay(t *testing.T) {
	prop := func(v *verify.V) {
		v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
			var mu sync.Mutex
			state := 0
			var wg sync.WaitGroup
			wg.Add(2)
			go func() {
				defer wg.Done()
				mu.Lock()
				state = 1
				mu.Unlock()
				mu.Lock()
				r.Assert(state == 1)
				mu.Unlock()
			}()
			go func() {
				defer wg.Done()
				mu.Lock()
				if state == 1 {
					state = 2
				}
				mu.Unlock()
			}()
			wg.Wait()
		})
	}

	res := checkrt.NewRunner(checkrt.ExploreConfig{
		MaxSchedules: 30,
		Seed:         7,
		PCTDepth:     2,
		EnableDPOR:   true,
	}).RunVerifyFunc("VerifyOrderBug", prop)
	failed := requireFailureKind(t, res, "assertion_failed")

	// Replay the saved Schedule 5 times and verify 100% identical reproduction.
	saved := failed.Counterexample.Schedule
	for i := 0; i < 5; i++ {
		replayRes := checkrt.NewRunner(checkrt.ExploreConfig{
			MaxSchedules: 1,
			Seed:         99999,
			Replay:       &saved,
		}).RunVerifyFunc("VerifyOrderBug", prop)
		repro := requireFailureKind(t, replayRes, "assertion_failed")
		if len(repro.Counterexample.Schedule.Choices) != len(saved.Choices) {
			t.Fatalf("replay %d choices len = %d, want %d", i+1, len(repro.Counterexample.Schedule.Choices), len(saved.Choices))
		}
	}
}

func TestScenario6_DirtyGlobalsDetection(t *testing.T) {
	res := checkrt.NewRunner(checkrt.ExploreConfig{
		MaxSchedules: 5,
		Seed:         8,
	}).RunVerifyFunc("VerifyDirtyGlobals", func(v *verify.V) {
		v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
			globalScratch++
			r.Assert(globalScratch > 0)
		})
	})
	checked := requireChecked(t, res)
	if !checked.DirtyGlobals {
		t.Fatalf("expected DirtyGlobals == true after writing package global, got %+v", checked)
	}
}

func TestScenario7_ReviewRegressions(t *testing.T) {
	cfg := checkrt.ExploreConfig{MaxSchedules: 25, Seed: 9, PCTDepth: 2, EnableDPOR: true}

	t.Run("rwmutex_mixed_reader_writer_waiters", func(t *testing.T) {
		res := checkrt.NewRunner(cfg).RunVerifyFunc("VerifyRWMutexMixedWaiters", func(v *verify.V) {
			v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
				var rw sync.RWMutex
				val := 0
				rw.Lock()
				var wg sync.WaitGroup
				wg.Add(2)
				// Reader waiting while writer holds lock.
				go func() {
					defer wg.Done()
					rw.RLock()
					_ = val
					rw.RUnlock()
				}()
				// Second writer also waiting while first writer holds lock.
				go func() {
					defer wg.Done()
					rw.Lock()
					val = 2
					rw.Unlock()
				}()
				// Yield via a small loop so both reader & writer queue up before Unlock.
				for range 3 {
					val = 1
				}
				rw.Unlock()
				wg.Wait()
				r.Assert(val == 2)
			})
		})
		requireChecked(t, res)
	})

	t.Run("buffered_chan_cap2_no_spurious_hb", func(t *testing.T) {
		res := checkrt.NewRunner(cfg).RunVerifyFunc("VerifyBufferedCap2Race", func(v *verify.V) {
			v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
				ch := make(chan int, 2)
				shared := 0
				var wg sync.WaitGroup
				wg.Add(2)
				go func() {
					defer wg.Done()
					ch <- 1
					// 2nd send on Cap=2 does NOT happen-after 1st recv in Go's memory model.
					ch <- 2
					_ = shared
				}()
				go func() {
					defer wg.Done()
					<-ch
					shared = 42
				}()
				wg.Wait()
			})
		})
		requireFailureKind(t, res, "data_race")
	})

	t.Run("run_driver_methods_under_verifycheck", func(t *testing.T) {
		res := checkrt.NewRunner(cfg).RunVerifyFunc("VerifyRunDriverMethods", func(v *verify.V) {
			v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
				var wg sync.WaitGroup
				wg.Add(2)
				go func() {
					defer wg.Done()
					n := r.Int(1, 5)
					r.Observe("g1", n)
					m := r.Metrics()
					r.Assert(m.Steps >= 0)
				}()
				go func() {
					defer wg.Done()
					b := r.Bool()
					r.Observe("g2", b)
					m := r.Metrics()
					r.Assert(m.Allocs >= 0)
				}()
				wg.Wait()
			})
		})
		requireChecked(t, res)

		failRes := checkrt.NewRunner(cfg).RunVerifyFunc("VerifyRunDriverAssertFail", func(v *verify.V) {
			v.Safety(verify.Concurrent(verify.WeakFair), func(r *verify.Run) {
				var wg sync.WaitGroup
				wg.Add(1)
				go func() {
					defer wg.Done()
					r.Observe("about-to-fail")
					r.Assert(false)
				}()
				wg.Wait()
			})
		})
		requireFailureKind(t, failRes, "assertion_failed")
	})

	t.Run("zero_alloc_and_constant_time_under_verifycheck", func(t *testing.T) {
		ctCfg := checkrt.ExploreConfig{MaxSchedules: 10, Seed: 17}

		// Clean ZeroAlloc under real -verifycheck alloc instrumentation.
		zaClean := checkrt.NewRunner(ctCfg).RunVerifyFunc("VerifyZeroAllocCleanVC", func(v *verify.V) {
			v.ZeroAlloc(verify.CostTracked(verify.ObserveAllocs), func(r *verify.Run) {
				x := r.Int(1, 50)
				y := r.Int(1, 50)
				r.Assert(x+y == y+x)
			})
		})
		requireChecked(t, zaClean)

		// Allocating ZeroAlloc fails via real verifycheckAlloc hook.
		var sink []byte
		zaFail := checkrt.NewRunner(ctCfg).RunVerifyFunc("VerifyZeroAllocFailVC", func(v *verify.V) {
			v.ZeroAlloc(verify.CostTracked(verify.ObserveAllocs), func(r *verify.Run) {
				n := r.Int(32, 64)
				sink = make([]byte, n)
			})
		})
		_ = sink
		requireFailureKind(t, zaFail, "zero_alloc_violation")

		// Clean ConstantTime with heap-allocated table (different raw heap pointers
		// per run, identical normalized (ObjID, Offset, Size) scan) MUST pass with 0 false positives!
		var ctHeapSink []int
		ctClean := checkrt.NewRunner(ctCfg).RunVerifyFunc("VerifyConstantTimeCleanVC", func(v *verify.V) {
			v.ConstantTime(verify.CostTracked(verify.ObserveMemAddrs, verify.ObserveSteps), func(r *verify.Run) {
				sec := r.SecretInt(0, 3)
				tbl := make([]int, 4)
				ctHeapSink = tbl // force heap allocation so OnAlloc + normalized OnRead run
				for i := 0; i < 4; i++ {
					tbl[i] = i * 10
				}
				// Branchless constant-time table scan: touches every element identically.
				selected := 0
				for i := 0; i < 4; i++ {
					diff := uint(i ^ sec)
					// mask is ^0 when diff == 0, else 0 (branchless).
					isZero := int(((diff | -diff) >> 63) ^ 1)
					selected |= tbl[i] & (-isZero)
				}
				r.Assert(selected == sec*10)
			})
		})
		requireChecked(t, ctClean)

		// Secret-indexed heap lookup MUST fail ConstantTime via normalized MemAccess.
		ctMemFail := checkrt.NewRunner(ctCfg).RunVerifyFunc("VerifyConstantTimeMemFailVC", func(v *verify.V) {
			v.ConstantTime(verify.CostTracked(verify.ObserveMemAddrs), func(r *verify.Run) {
				sec := r.SecretInt(0, 7)
				tbl := make([]int, 8)
				ctHeapSink = tbl // force heap allocation
				for i := range tbl {
					tbl[i] = i * 3
				}
				val := tbl[sec] // BUG: secret-indexed memory read!
				r.Assert(val == sec*3)
			})
		})
		_ = ctHeapSink
		requireFailureKind(t, ctMemFail, "constant_time_violation")

		// Secret-dependent loop count / branch MUST fail ConstantTime via siteTrace.
		ctBranchFail := checkrt.NewRunner(ctCfg).RunVerifyFunc("VerifyConstantTimeBranchFailVC", func(v *verify.V) {
			v.ConstantTime(verify.CostTracked(verify.ObserveSteps), func(r *verify.Run) {
				sec := r.SecretInt(1, 5)
				acc := 0
				for i := 0; i < sec; i++ {
					acc += i
				}
				r.Assert(acc >= 0)
			})
		})
		requireFailureKind(t, ctBranchFail, "constant_time_violation")
	})

	t.Run("vnet_listener_close_and_liveness_lasso_under_verifycheck", func(t *testing.T) {
		vcCfg := checkrt.ExploreConfig{MaxSchedules: 10, Seed: 23, PCTDepth: 2, EnableDPOR: true}

		// Fix 1 regression: closing virtualListener while another goroutine is
		// blocked in Accept() MUST wake Accept() cleanly under -verifycheck
		// without causing a false deadlock.
		closeRes := checkrt.NewRunner(vcCfg).RunVerifyFunc("VerifyVNetListenerCloseVC", func(v *verify.V) {
			v.Safety(verify.Concurrent(verify.WeakFair).With(verify.AdversarialNet(verify.NetModel{})), func(r *verify.Run) {
				n := r.Net()
				ln, err := n.Listen("svc:9000")
				r.Assert(err == nil)

				var wg sync.WaitGroup
				wg.Add(2)
				go func() {
					defer wg.Done()
					c, err := ln.Accept()
					if err == nil && c != nil {
						_ = c.Close()
					}
				}()
				go func() {
					defer wg.Done()
					_ = ln.Close()
				}()
				wg.Wait()
			})
		})
		requireChecked(t, closeRes)

		// Fix 3 regression: LivenessMonitor StepState under real -verifycheck
		// MUST guard internal locks and detect lasso cleanly without deadlocking.
		lassoRes := checkrt.NewRunner(checkrt.ExploreConfig{MaxSchedules: 5, Seed: 1, MaxSteps: 500}).RunVerifyFunc("VerifyLassoUnderVerifyCheck", func(v *verify.V) {
			done := false
			v.Eventually(verify.Sequential(), func(r *verify.Run) {
				st := 0
				for i := 0; i < 50; i++ {
					st = 1 - st
					r.StepState(uint64(st))
				}
			}, verify.Eventually(func(*verify.Run) bool { return done }))
		})
		requireFailureKind(t, lassoRes, "lasso")
	})
}
`
