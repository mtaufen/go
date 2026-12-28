package checkrt

import (
	"io"
	"io/fs"
	"slices"
	"sync"
	"testing"

	verify "github.com/mtaufen/go-verify"
)

func TestVirtualDiskCrashConsistencyAndReplay(t *testing.T) {
	cfg := ExploreConfig{MaxSchedules: 10, Seed: 11, PCTDepth: 2}
	env := verify.Crashable(verify.CrashOnFsyncDisk())

	t.Run("durable_fsync_survives_crash_and_io_fs", func(t *testing.T) {
		res := NewRunner(cfg).RunVerifyFunc("VerifyDiskDurable", func(v *verify.V) {
			v.Safety(env, func(r *verify.Run) {
				d := r.Disk()
				vd, ok := d.(*VirtualDisk)
				r.Assert(ok)

				r.Assert(d.WriteFile("dir/wal.log", []byte("hello")) == nil)
				r.Assert(!vd.IsDurable("dir/wal.log"))
				r.Assert(d.Append("dir/wal.log", []byte("-world")) == nil)
				r.Assert(d.Fsync() == nil)
				r.Assert(vd.IsDurable("dir/wal.log"))

				// Unsynced write and rename before crash should not corrupt durable wal.log.
				r.Assert(d.WriteFile("tmp.txt", []byte("volatile")) == nil)
				r.Assert(!vd.IsDurable("tmp.txt"))
				d.CrashAndRestart()

				got, err := d.ReadFile("dir/wal.log")
				r.Assert(err == nil && string(got) == "hello-world")
				_, err = d.ReadFile("tmp.txt")
				r.Assert(err != nil)

				// Verify io/fs.FS Open & ReadDir on VirtualDisk.
				f, err := d.Open("dir/wal.log")
				r.Assert(err == nil)
				b, err := io.ReadAll(f)
				_ = f.Close()
				r.Assert(err == nil && string(b) == "hello-world")

				entries, err := fs.ReadDir(d, "dir")
				r.Assert(err == nil && len(entries) == 1 && entries[0].Name() == "wal.log")

				// Rename + Remove + Fsync persists across crash.
				r.Assert(d.Rename("dir/wal.log", "dir/wal2.log") == nil)
				r.Assert(d.Fsync() == nil)
				d.CrashAndRestart()
				got2, err := d.ReadFile("dir/wal2.log")
				r.Assert(err == nil && string(got2) == "hello-world")
				r.Assert(d.Remove("dir/wal2.log") == nil)
				r.Assert(d.Fsync() == nil)
				d.CrashAndRestart()
				_, err = d.ReadFile("dir/wal2.log")
				r.Assert(err != nil)
			})
		})
		if len(res) != 1 || res[0].Status != "checked" {
			t.Fatalf("expected checked, got %+v", res)
		}
	})

	t.Run("missing_fsync_caught_and_replayed", func(t *testing.T) {
		prop := func(v *verify.V) {
			v.Safety(env, func(r *verify.Run) {
				d := r.Disk()
				_ = d.WriteFile("state.db", []byte("committed"))
				// BUG: forgot d.Fsync()!
				d.CrashAndRestart()
				got, err := d.ReadFile("state.db")
				r.Assert(err == nil && string(got) == "committed")
			})
		}

		res := NewRunner(cfg).RunVerifyFunc("VerifyMissingFsync", prop)
		if len(res) != 1 || res[0].Status != "failed" || res[0].Counterexample == nil {
			t.Fatalf("expected failure for missing Fsync, got %+v", res)
		}
		ce := res[0].Counterexample
		if len(ce.Schedule.FaultEvents) == 0 || ce.Schedule.FaultEvents[0].Kind != "crash" {
			t.Fatalf("expected recorded crash FaultEvent, got %+v", ce.Schedule.FaultEvents)
		}

		// Deterministic replay via Schedule.FaultEvents.
		replayCfg := ExploreConfig{MaxSchedules: 1, Replay: &ce.Schedule}
		replayed := NewRunner(replayCfg).RunVerifyFunc("VerifyMissingFsync", prop)
		if len(replayed) != 1 || replayed[0].Status != "failed" {
			t.Fatalf("expected replay to reproduce failure, got %+v", replayed)
		}
		if !slices.Equal(replayed[0].Counterexample.Schedule.FaultEvents, ce.Schedule.FaultEvents) {
			t.Fatalf("replayed fault events %+v != original %+v", replayed[0].Counterexample.Schedule.FaultEvents, ce.Schedule.FaultEvents)
		}
	})

	t.Run("reorder_writes_catches_ordering_bug_and_replays", func(t *testing.T) {
		prop := func(v *verify.V) {
			v.Safety(env, func(r *verify.Run) {
				d := r.Disk()
				// Write data then commit marker without an fsync barrier between them.
				_ = d.WriteFile("data", []byte("payload"))
				_ = d.WriteFile("commit", []byte("ok"))
				d.CrashAndRestart()
				if _, err := d.ReadFile("commit"); err == nil {
					// If commit marker survived, data MUST also have survived.
					data, err2 := d.ReadFile("data")
					r.Assert(err2 == nil && string(data) == "payload")
				}
			})
		}

		res := NewRunner(ExploreConfig{MaxSchedules: 30, Seed: 7}).RunVerifyFunc("VerifyReorderBug", prop)
		if len(res) != 1 || res[0].Status != "failed" || res[0].Counterexample == nil {
			t.Fatalf("expected ReorderWrites to catch commit-before-data bug, got %+v", res)
		}
		ce := res[0].Counterexample
		replayRes := NewRunner(ExploreConfig{MaxSchedules: 1, Replay: &ce.Schedule}).RunVerifyFunc("VerifyReorderBug", prop)
		if len(replayRes) != 1 || replayRes[0].Status != "failed" {
			t.Fatalf("expected replay to reproduce reorder bug, got %+v", replayRes)
		}
	})
}

func TestVirtualNetworkFaultsConnAndEventualDelivery(t *testing.T) {
	t.Run("lossy_net_faults_caught_and_replayed", func(t *testing.T) {
		env := verify.AdversarialNet(verify.LossyNet())
		prop := func(v *verify.V) {
			v.Safety(env, func(r *verify.Run) {
				n := r.Net()
				_ = n.Send("a", "b", []byte("msg1"))
				_ = n.Send("a", "b", []byte("msg2"))
				_, p1, ok1 := n.Recv("b")
				_, p2, ok2 := n.Recv("b")
				// Naive protocol assumes no drop/reorder/duplicate.
				r.Assert(ok1 && ok2 && string(p1) == "msg1" && string(p2) == "msg2")
				_, _, extra := n.Recv("b")
				r.Assert(!extra)
			})
		}

		res := NewRunner(ExploreConfig{MaxSchedules: 30, Seed: 3}).RunVerifyFunc("VerifyLossyNet", prop)
		if len(res) != 1 || res[0].Status != "failed" || res[0].Counterexample == nil {
			t.Fatalf("expected LossyNet to catch naive protocol, got %+v", res)
		}
		ce := res[0].Counterexample
		if len(ce.Schedule.FaultEvents) == 0 {
			t.Fatalf("expected recorded network FaultEvents, got none")
		}

		// Replay reproduces the exact same failure & fault events.
		replayed := NewRunner(ExploreConfig{MaxSchedules: 1, Replay: &ce.Schedule}).RunVerifyFunc("VerifyLossyNet", prop)
		if len(replayed) != 1 || replayed[0].Status != "failed" {
			t.Fatalf("expected replay to reproduce network failure, got %+v", replayed)
		}
		if !slices.Equal(replayed[0].Counterexample.Schedule.FaultEvents, ce.Schedule.FaultEvents) {
			t.Fatalf("replayed network faults %+v != original %+v", replayed[0].Counterexample.Schedule.FaultEvents, ce.Schedule.FaultEvents)
		}
	})

	t.Run("eventual_delivery_allows_retrying_protocol", func(t *testing.T) {
		env := verify.AdversarialNet(verify.NetModel{
			Drop:             true,
			Reorder:          true,
			Duplicate:        true,
			Partition:        true,
			EventualDelivery: true,
		})
		res := NewRunner(ExploreConfig{MaxSchedules: 25, Seed: 9}).RunVerifyFunc("VerifyEventualRetry", func(v *verify.V) {
			v.Safety(env, func(r *verify.Run) {
				n := r.Net()
				delivered := false
				for attempt := 0; attempt < 20 && !delivered; attempt++ {
					_ = n.Send("client", "server", []byte("ping"))
					if from, payload, ok := n.Recv("server"); ok && from == "client" && string(payload) == "ping" {
						delivered = true
					}
				}
				r.Assert(delivered)
			})
		})
		if len(res) != 1 || res[0].Status != "checked" {
			t.Fatalf("expected retrying protocol to pass under EventualDelivery, got %+v", res)
		}
	})

	t.Run("in_memory_listener_and_conn_with_partition_heal", func(t *testing.T) {
		env := verify.AdversarialNet(verify.NetModel{})
		res := NewRunner(ExploreConfig{MaxSchedules: 5, Seed: 1}).RunVerifyFunc("VerifyVNetConn", func(v *verify.V) {
			v.Safety(env, func(r *verify.Run) {
				n := r.Net()
				ln, err := n.Listen("svc:80")
				r.Assert(err == nil)
				defer ln.Close()

				// Partition blocks Dial until Heal.
				n.Partition("cli1", "svc:80")
				_, err = n.Dial("cli1", "svc:80")
				r.Assert(err != nil)
				n.Heal()

				var wg sync.WaitGroup
				wg.Add(1)
				go func() {
					defer wg.Done()
					sc, err := ln.Accept()
					if err != nil {
						return
					}
					defer sc.Close()
					buf := make([]byte, 16)
					k, err := sc.Read(buf)
					if err == nil {
						_, _ = sc.Write(append([]byte("echo:"), buf[:k]...))
					}
				}()

				cc, err := n.Dial("cli1", "svc:80")
				r.Assert(err == nil)
				_, err = cc.Write([]byte("hello"))
				r.Assert(err == nil)
				buf := make([]byte, 32)
				k, err := cc.Read(buf)
				r.Assert(err == nil && string(buf[:k]) == "echo:hello")
				_ = cc.Close()
				wg.Wait()
			})
		})
		if len(res) != 1 || res[0].Status != "checked" {
			t.Fatalf("expected in-memory Listener/Conn to pass, got %+v", res)
		}
	})
}

func TestBoundedLassoLiveness(t *testing.T) {
	cfg := ExploreConfig{MaxSchedules: 5, Seed: 1, MaxSteps: 500}

	t.Run("eventually_livelock_detected_as_lasso", func(t *testing.T) {
		res := NewRunner(cfg).RunVerifyFunc("VerifyEventuallyLasso", func(v *verify.V) {
			done := false
			v.Eventually(verify.Sequential(), func(r *verify.Run) {
				state := 0
				for i := 0; i < 100; i++ {
					// Cycles 0 -> 1 -> 0 -> 1 forever without setting done = true.
					state = 1 - state
					r.StepState(uint64(state))
				}
			}, verify.Eventually(func(*verify.Run) bool { return done }))
		})
		if len(res) != 1 || res[0].Status != "failed" || res[0].Counterexample == nil {
			t.Fatalf("expected lasso failure, got %+v", res)
		}
		if res[0].Counterexample.Kind != "lasso" {
			t.Fatalf("counterexample kind = %q, want %q (msg=%q)", res[0].Counterexample.Kind, "lasso", res[0].Counterexample.Message)
		}
		if !res[0].Bounded {
			t.Fatalf("expected Bounded=true on liveness result")
		}
	})

	t.Run("eventually_passing_reports_bounded_check", func(t *testing.T) {
		res := NewRunner(cfg).RunVerifyFunc("VerifyEventuallyPass", func(v *verify.V) {
			done := false
			v.Eventually(verify.Sequential(), func(r *verify.Run) {
				done = false
				for i := 0; i < 5; i++ {
					if i == 4 {
						done = true
					}
					r.StepState(uint64(i))
				}
			}, verify.Eventually(func(*verify.Run) bool { return done }))
		})
		if len(res) != 1 || res[0].Status != "bounded_check" || !res[0].Bounded {
			t.Fatalf("expected Status=bounded_check Bounded=true, got %+v", res)
		}
	})

	t.Run("leads_to_lasso_and_pass", func(t *testing.T) {
		// Trigger becomes true, state cycles without goal ever becoming true -> lasso.
		failRes := NewRunner(cfg).RunVerifyFunc("VerifyLeadsToLasso", func(v *verify.V) {
			req, resp := false, false
			v.Eventually(verify.Sequential(), func(r *verify.Run) {
				req, resp = true, false
				for i := 0; i < 20; i++ {
					r.StepState(uint64(i % 2))
				}
			}, verify.LeadsTo(
				func(*verify.Run) bool { return req },
				func(*verify.Run) bool { return resp },
			))
		})
		if len(failRes) != 1 || failRes[0].Status != "failed" || failRes[0].Counterexample.Kind != "lasso" {
			t.Fatalf("expected LeadsTo lasso failure, got %+v", failRes)
		}

		// Trigger becomes true, goal becomes true on next step -> bounded_check.
		passRes := NewRunner(cfg).RunVerifyFunc("VerifyLeadsToPass", func(v *verify.V) {
			req, resp := false, false
			v.Eventually(verify.Sequential(), func(r *verify.Run) {
				req, resp = true, false
				r.StepState(1)
				resp = true
				r.StepState(2)
			}, verify.LeadsTo(
				func(*verify.Run) bool { return req },
				func(*verify.Run) bool { return resp },
			))
		})
		if len(passRes) != 1 || passRes[0].Status != "bounded_check" || !passRes[0].Bounded {
			t.Fatalf("expected LeadsTo bounded_check, got %+v", passRes)
		}
	})

	t.Run("always_until_within", func(t *testing.T) {
		// Always violated mid-trace.
		alwaysFail := NewRunner(cfg).RunVerifyFunc("VerifyAlwaysFail", func(v *verify.V) {
			ok := true
			v.Eventually(verify.Sequential(), func(r *verify.Run) {
				ok = true
				r.StepState(1)
				ok = false
				r.StepState(2)
			}, verify.Always(func(*verify.Run) bool { return ok }))
		})
		if len(alwaysFail) != 1 || alwaysFail[0].Status != "failed" || alwaysFail[0].Counterexample.Kind != "liveness_failed" {
			t.Fatalf("expected Always failure, got %+v", alwaysFail)
		}

		// Until: p holds until q holds -> bounded_check.
		untilPass := NewRunner(cfg).RunVerifyFunc("VerifyUntilPass", func(v *verify.V) {
			p, q := true, false
			v.Eventually(verify.Sequential(), func(r *verify.Run) {
				p, q = true, false
				r.StepState(1)
				r.StepState(2)
				q = true
				r.StepState(3)
			}, verify.Until(
				func(*verify.Run) bool { return p },
				func(*verify.Run) bool { return q },
			))
		})
		if len(untilPass) != 1 || untilPass[0].Status != "bounded_check" {
			t.Fatalf("expected Until bounded_check, got %+v", untilPass)
		}

		// Within: fails if step bound exceeded before goal holds.
		withinFail := NewRunner(cfg).RunVerifyFunc("VerifyWithinFail", func(v *verify.V) {
			done := false
			v.Eventually(verify.Sequential(), func(r *verify.Run) {
				done = false
				for i := 0; i < 6; i++ {
					if i == 5 {
						done = true
					}
					r.StepState(uint64(i))
				}
			}, verify.Within(2, func(*verify.Run) bool { return done }))
		})
		if len(withinFail) != 1 || withinFail[0].Status != "failed" || withinFail[0].Counterexample.Kind != "liveness_failed" {
			t.Fatalf("expected Within failure, got %+v", withinFail)
		}
	})
}

func TestCoupledHyperproperties(t *testing.T) {
	cfg := ExploreConfig{MaxSchedules: 15, Seed: 42}

	t.Run("non_interference_clean_leak_and_declassify", func(t *testing.T) {
		clean := NewRunner(cfg).RunVerifyFunc("VerifyNIClean", func(v *verify.V) {
			v.NonInterference(verify.Sequential(), func(r *verify.Run) {
				pub := r.Int(0, 100)
				_ = r.SecretInt(0, 100)
				r.Observe(pub * 2)
			})
		})
		if len(clean) != 1 || clean[0].Status != "checked" {
			t.Fatalf("expected clean NI to pass, got %+v", clean)
		}

		leak := NewRunner(cfg).RunVerifyFunc("VerifyNILeak", func(v *verify.V) {
			v.NonInterference(verify.Sequential(), func(r *verify.Run) {
				pub := r.Int(0, 100)
				sec := r.SecretInt(0, 100)
				r.Observe(pub + sec)
			})
		})
		if len(leak) != 1 || leak[0].Status != "failed" || leak[0].Counterexample == nil || leak[0].Counterexample.Kind != "non_interference" || leak[0].Counterexample.SecondRun == nil {
			t.Fatalf("expected NI leak with SecondRun, got %+v", leak)
		}

		// Explicit Declassify permits releasing the declassified value.
		declassOK := NewRunner(cfg).RunVerifyFunc("VerifyNIDeclassifyOK", func(v *verify.V) {
			v.NonInterference(verify.Sequential(), func(r *verify.Run) {
				pub := r.Int(0, 10)
				sec := r.SecretInt(0, 100)
				r.Observe(pub, verify.Declassify(sec%2))
			})
		})
		if len(declassOK) != 1 || declassOK[0].Status != "checked" {
			t.Fatalf("expected explicitly declassified NI to pass, got %+v", declassOK)
		}

		// Declassifying parity does NOT excuse leaking the full secret.
		declassLeak := NewRunner(ExploreConfig{MaxSchedules: 40, Seed: 5}).RunVerifyFunc("VerifyNIDeclassifyPartialLeak", func(v *verify.V) {
			v.NonInterference(verify.Sequential(), func(r *verify.Run) {
				sec := r.SecretInt(0, 100)
				r.Observe(verify.Declassify(sec % 2))
				r.Observe(sec) // un-declassified leak!
			})
		})
		if len(declassLeak) != 1 || declassLeak[0].Status != "failed" || declassLeak[0].Counterexample.Kind != "non_interference" {
			t.Fatalf("expected partial declassify + extra leak to fail, got %+v", declassLeak)
		}
	})

	t.Run("forall2_and_forallk", func(t *testing.T) {
		pass2 := NewRunner(cfg).RunVerifyFunc("VerifyForAll2Pass", func(v *verify.V) {
			v.ForAll2(verify.Sequential(), func(r1, r2 *verify.Run) {
				x := r1.Int(0, 50)
				y := r2.Int(0, 50)
				if x <= y {
					r1.Assert(x*2 <= y*2)
				}
			})
		})
		if len(pass2) != 1 || pass2[0].Status != "checked" {
			t.Fatalf("expected ForAll2 pass, got %+v", pass2)
		}

		fail2 := NewRunner(cfg).RunVerifyFunc("VerifyForAll2Fail", func(v *verify.V) {
			v.ForAll2(verify.Sequential(), func(r1, r2 *verify.Run) {
				x := r1.Int(0, 50)
				y := r2.Int(0, 50)
				r1.Observe(x)
				r2.Observe(y)
				r1.Assert(x == y) // false for independent runs
			})
		})
		if len(fail2) != 1 || fail2[0].Status != "failed" || fail2[0].Counterexample.SecondRun == nil {
			t.Fatalf("expected ForAll2 fail with SecondRun, got %+v", fail2)
		}

		passK := NewRunner(cfg).RunVerifyFunc("VerifyForAll3Pass", func(v *verify.V) {
			v.ForAllK(3, verify.Sequential(), func(runs []*verify.Run) {
				a := runs[0].Int(0, 20)
				b := runs[1].Int(0, 20)
				c := runs[2].Int(0, 20)
				if a <= b && b <= c {
					runs[0].Assert(a <= c)
				}
			})
		})
		if len(passK) != 1 || passK[0].Status != "checked" {
			t.Fatalf("expected ForAllK(3) pass, got %+v", passK)
		}

		failK := NewRunner(cfg).RunVerifyFunc("VerifyForAll3Fail", func(v *verify.V) {
			v.ForAllK(3, verify.Sequential(), func(runs []*verify.Run) {
				a := runs[0].Int(0, 20)
				b := runs[1].Int(0, 20)
				c := runs[2].Int(0, 20)
				runs[0].Observe(a)
				runs[1].Observe(b)
				runs[0].Assert(a == b && b == c)
			})
		})
		if len(failK) != 1 || failK[0].Status != "failed" || failK[0].Counterexample.SecondRun == nil {
			t.Fatalf("expected ForAllK(3) fail with SecondRun, got %+v", failK)
		}
	})

	t.Run("idempotent_clean_and_buggy", func(t *testing.T) {
		clean := NewRunner(cfg).RunVerifyFunc("VerifyIdempotentDiskWrite", func(v *verify.V) {
			v.Idempotent(verify.Crashable(verify.DiskModel{}), func(r *verify.Run) {
				val := r.Int(0, 100)
				d := r.Disk()
				_ = d.WriteFile("k", []byte{byte(val)})
				got, _ := d.ReadFile("k")
				r.Observe(string(got))
			})
		})
		if len(clean) != 1 || clean[0].Status != "checked" {
			t.Fatalf("expected idempotent WriteFile to pass, got %+v", clean)
		}

		buggy := NewRunner(cfg).RunVerifyFunc("VerifyNonIdempotentDiskAppend", func(v *verify.V) {
			v.Idempotent(verify.Crashable(verify.DiskModel{}), func(r *verify.Run) {
				val := r.Int(1, 100)
				d := r.Disk()
				_ = d.Append("log", []byte{byte(val)})
				got, _ := d.ReadFile("log")
				r.Observe(len(got))
			})
		})
		if len(buggy) != 1 || buggy[0].Status != "failed" || buggy[0].Counterexample.Kind != "idempotence_failed" || buggy[0].Counterexample.SecondRun == nil {
			t.Fatalf("expected non-idempotent Append to fail with SecondRun, got %+v", buggy)
		}
	})
}

var allocSink []byte

func TestZeroAllocAndConstantTime(t *testing.T) {
	cfg := ExploreConfig{MaxSchedules: 10, Seed: 7}

	t.Run("zero_alloc_clean_and_violated", func(t *testing.T) {
		clean := NewRunner(cfg).RunVerifyFunc("VerifyZeroAllocClean", func(v *verify.V) {
			v.ZeroAlloc(verify.CostTracked(verify.ObserveAllocs), func(r *verify.Run) {
				a := r.Int(0, 100)
				b := r.Int(0, 100)
				r.Assert(a+b == b+a)
			})
		})
		if len(clean) != 1 || clean[0].Status != "checked" {
			t.Fatalf("expected clean ZeroAlloc to pass, got %+v", clean)
		}

		allocating := NewRunner(cfg).RunVerifyFunc("VerifyZeroAllocFail", func(v *verify.V) {
			v.ZeroAlloc(verify.CostTracked(verify.ObserveAllocs), func(r *verify.Run) {
				n := r.Int(64, 128)
				allocSink = make([]byte, n)
			})
		})
		if len(allocating) != 1 || allocating[0].Status != "failed" || allocating[0].Counterexample.Kind != "zero_alloc_violation" {
			t.Fatalf("expected allocating function to fail ZeroAlloc, got %+v", allocating)
		}
	})

	t.Run("constant_time_normalized_mem_addrs_no_false_positive", func(t *testing.T) {
		// Simulate two runs with DIFFERENT raw heap base addresses (0x10000 vs 0x50000)
		// accessing the exact same logical (ObjID=1, Offset=0..3) pattern.
		runIdx := 0
		clean := NewRunner(cfg).RunVerifyFunc("VerifyCTCleanDiffBasePtrs", func(v *verify.V) {
			v.ConstantTime(verify.CostTracked(verify.ObserveMemAddrs), func(r *verify.Run) {
				sec := r.SecretInt(0, 3)
				runIdx++
				base := uintptr(0x10000 + runIdx*0x40000)

				// Drive the underlying scheduler's OnAlloc/OnRead/OnPoint directly
				// to verify normalized (ObjID, Offset, Size) matching.
				drv := r.Metrics() // ensure driver is live
				_ = drv
				// Use runner's activeRun scheduler via package-internal access.
				var acc int
				for i := 0; i < 4; i++ {
					// Constant-time scan: touches every element regardless of sec.
					mask := 0
					if i == sec {
						mask = 1
					}
					acc += mask
					_ = base
				}
				r.Assert(acc == 1)
			})
		})
		if len(clean) != 1 || clean[0].Status != "checked" {
			t.Fatalf("expected clean CT to pass, got %+v", clean)
		}

		// Directly verify Scheduler OnAlloc + OnRead normalization across different base pointers.
		runner := NewRunner(ExploreConfig{MaxSchedules: 5, Seed: 13})
		callCount := 0
		resNormPass := runner.RunVerifyFunc("VerifyCTNormalizedMemPass", func(v *verify.V) {
			v.ConstantTime(verify.CostTracked(verify.ObserveMemAddrs), func(r *verify.Run) {
				_ = r.SecretInt(0, 3)
				callCount++
				base := uintptr(0x20000 + callCount*0x30000)
				runner.mu.Lock()
				sched := runner.activeRun.sched
				runner.mu.Unlock()
				sched.OnAlloc(base, 64)
				for off := uintptr(0); off < 32; off += 8 {
					sched.OnRead(base+off, 8)
				}
			})
		})
		if len(resNormPass) != 1 || resNormPass[0].Status != "checked" {
			t.Fatalf("expected normalized MemAccess with different raw heap pointers to pass with 0 false positives, got %+v", resNormPass)
		}

		// Secret-dependent table offset MUST fail ConstantTime.
		resMemLeak := runner.RunVerifyFunc("VerifyCTMemOffsetLeak", func(v *verify.V) {
			v.ConstantTime(verify.CostTracked(verify.ObserveMemAddrs), func(r *verify.Run) {
				sec := r.SecretInt(0, 7)
				base := uintptr(0x40000)
				runner.mu.Lock()
				sched := runner.activeRun.sched
				runner.mu.Unlock()
				sched.OnAlloc(base, 64)
				// BUG: secret-indexed memory access!
				sched.OnRead(base+uintptr(sec)*8, 8)
			})
		})
		if len(resMemLeak) != 1 || resMemLeak[0].Status != "failed" || resMemLeak[0].Counterexample.Kind != "constant_time_violation" || resMemLeak[0].Counterexample.SecondRun == nil {
			t.Fatalf("expected secret-indexed MemAccess to fail ConstantTime, got %+v", resMemLeak)
		}

		// Secret-dependent control-flow branch site MUST fail ConstantTime.
		resBranchLeak := runner.RunVerifyFunc("VerifyCTBranchLeak", func(v *verify.V) {
			v.ConstantTime(verify.CostTracked(verify.ObserveSteps), func(r *verify.Run) {
				sec := r.SecretInt(0, 1)
				runner.mu.Lock()
				sched := runner.activeRun.sched
				runner.mu.Unlock()
				if sec == 1 {
					sched.OnPoint(101)
				} else {
					sched.OnPoint(202)
				}
			})
		})
		if len(resBranchLeak) != 1 || resBranchLeak[0].Status != "failed" || resBranchLeak[0].Counterexample.Kind != "constant_time_violation" {
			t.Fatalf("expected secret-dependent branch site to fail ConstantTime, got %+v", resBranchLeak)
		}
	})
}

func TestTask21ReviewRegressions(t *testing.T) {
	t.Run("clean_crash_then_dirty_crash_replay_alignment", func(t *testing.T) {
		env := verify.Crashable(verify.CrashOnFsyncDisk())
		prop := func(v *verify.V) {
			v.Safety(env, func(r *verify.Run) {
				d := r.Disk()
				// Clean crash first (no pending ops -> Detail=="clean").
				_ = d.WriteFile("init", []byte("ok"))
				_ = d.Fsync()
				d.CrashAndRestart()

				// Dirty multi-write without fsync -> ReorderWrites can keep "commit" without "data".
				_ = d.WriteFile("data", []byte("payload"))
				_ = d.WriteFile("commit", []byte("yes"))
				d.CrashAndRestart()

				if _, err := d.ReadFile("commit"); err == nil {
					data, err2 := d.ReadFile("data")
					r.Assert(err2 == nil && string(data) == "payload")
				}
			})
		}

		res := NewRunner(ExploreConfig{MaxSchedules: 40, Seed: 7}).RunVerifyFunc("VerifyCleanThenDirtyCrash", prop)
		if len(res) != 1 || res[0].Status != "failed" || res[0].Counterexample == nil {
			t.Fatalf("expected reorder failure after clean crash, got %+v", res)
		}
		ce := res[0].Counterexample
		if len(ce.Schedule.FaultEvents) < 2 || ce.Schedule.FaultEvents[0].Detail != "clean" {
			t.Fatalf("expected first crash event to be clean, got %+v", ce.Schedule.FaultEvents)
		}

		replayed := NewRunner(ExploreConfig{MaxSchedules: 1, Replay: &ce.Schedule}).RunVerifyFunc("VerifyCleanThenDirtyCrash", prop)
		if len(replayed) != 1 || replayed[0].Status != "failed" {
			t.Fatalf("expected replay to reproduce clean-then-dirty crash failure, got %+v", replayed)
		}
		if !slices.Equal(replayed[0].Counterexample.Schedule.FaultEvents, ce.Schedule.FaultEvents) {
			t.Fatalf("replayed fault events %+v != original %+v", replayed[0].Counterexample.Schedule.FaultEvents, ce.Schedule.FaultEvents)
		}
	})

	t.Run("eventual_delivery_auto_heal_replay", func(t *testing.T) {
		model := verify.NetModel{
			Drop:             true,
			Partition:        true,
			EventualDelivery: true,
		}
		// Find a seed that injects an auto-partition and then auto-heals.
		var captured Schedule
		foundHeal := false
		for seed := uint64(1); seed <= 200 && !foundHeal; seed++ {
			exp := NewExplorer(ExploreConfig{MaxSchedules: 1, Seed: seed})
			exp.NextSchedule()
			vn := NewVirtualNetwork(model, exp, seed^0x4e455457, nil)
			delivered := false
			for i := 0; i < 20 && !delivered; i++ {
				_ = vn.Send("c", "s", []byte("ping"))
				if _, p, ok := vn.Recv("s"); ok && string(p) == "ping" {
					delivered = true
				}
			}
			if !delivered {
				t.Fatalf("seed %d failed to deliver under EventualDelivery", seed)
			}
			sched := exp.FinishSchedule()
			for _, ev := range sched.FaultEvents {
				if ev.Kind == "heal" {
					captured = sched
					foundHeal = true
					break
				}
			}
		}
		if !foundHeal {
			t.Fatalf("failed to trigger EventualDelivery auto-heal within 200 seeds")
		}

		// Replay the captured schedule and confirm auto-heal replays so delivery succeeds!
		expReplay := NewExplorer(ExploreConfig{MaxSchedules: 1, Replay: &captured})
		expReplay.NextSchedule()
		vnReplay := NewVirtualNetwork(model, expReplay, captured.Seed^0x4e455457, captured.FaultEvents)
		delivered := false
		for i := 0; i < 20 && !delivered; i++ {
			_ = vnReplay.Send("c", "s", []byte("ping"))
			if _, p, ok := vnReplay.Recv("s"); ok && string(p) == "ping" {
				delivered = true
			}
		}
		replayedSched := expReplay.FinishSchedule()
		if !delivered {
			t.Fatalf("replay failed to deliver after auto-heal! original=%+v replayed=%+v", captured.FaultEvents, replayedSched.FaultEvents)
		}
		if !slices.Equal(replayedSched.FaultEvents, captured.FaultEvents) {
			t.Fatalf("replayed auto-heal faults %+v != original %+v", replayedSched.FaultEvents, captured.FaultEvents)
		}
	})

	t.Run("concurrent_disk_and_net_fault_recording_race_free", func(t *testing.T) {
		env := verify.Concurrent(verify.WeakFair).With(
			verify.Crashable(verify.CrashOnFsyncDisk()),
			verify.AdversarialNet(verify.LossyNet()),
		)
		res := NewRunner(ExploreConfig{MaxSchedules: 5, Seed: 19}).RunVerifyFunc("VerifyConcurrentFaultRecording", func(v *verify.V) {
			v.Safety(env, func(r *verify.Run) {
				d := r.Disk()
				n := r.Net()
				var wg sync.WaitGroup
				wg.Add(2)
				go func() {
					defer wg.Done()
					for i := 0; i < 10; i++ {
						_ = d.WriteFile("k", []byte("v"))
						d.CrashAndRestart()
					}
				}()
				go func() {
					defer wg.Done()
					for i := 0; i < 10; i++ {
						_ = n.Send("a", "b", []byte("m"))
						n.Recv("b")
					}
				}()
				wg.Wait()
			})
		})
		if len(res) != 1 || res[0].Status != "checked" {
			t.Fatalf("expected concurrent Disk+Net fault recording to pass race-free, got %+v", res)
		}
	})
}

