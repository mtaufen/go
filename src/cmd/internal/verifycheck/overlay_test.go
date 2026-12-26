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
	"sync"
	"testing"
)

func TestEnsureOverlayDeterministicAndHooksAllPrimitives(t *testing.T) {
	goroot := runtime.GOROOT()
	if goroot == "" {
		t.Fatal("runtime.GOROOT() is empty")
	}
	goBin := filepath.Join(goroot, "bin", "go")
	if _, err := os.Stat(goBin); err != nil {
		t.Fatalf("fork go binary not found at %s: %v", goBin, err)
	}

	cacheDir := t.TempDir()
	ov1, err := EnsureOverlay(goroot, cacheDir)
	if err != nil {
		t.Fatalf("EnsureOverlay #1 failed: %v", err)
	}
	ov2, err := EnsureOverlay(goroot, cacheDir)
	if err != nil {
		t.Fatalf("EnsureOverlay #2 failed: %v", err)
	}
	if ov1.ContentHash == "" || len(ov1.ContentHash) < 16 {
		t.Fatalf("invalid ContentHash: %q", ov1.ContentHash)
	}
	if ov1.ContentHash != ov2.ContentHash {
		t.Fatalf("non-deterministic ContentHash: %q vs %q", ov1.ContentHash, ov2.ContentHash)
	}
	if ov1.JSONPath != ov2.JSONPath || ov1.Dir != ov2.Dir {
		t.Fatalf("non-deterministic paths: (%q,%q) vs (%q,%q)", ov1.Dir, ov1.JSONPath, ov2.Dir, ov2.JSONPath)
	}
	wantDir := filepath.Join(cacheDir, "verifycheck-overlay", ov1.ContentHash[:16])
	if ov1.Dir != wantDir {
		t.Fatalf("ov.Dir = %q, want %q", ov1.Dir, wantDir)
	}

	// Verify concurrent EnsureOverlay calls into a fresh cache dir succeed atomically.
	concCache := t.TempDir()
	var wg sync.WaitGroup
	errs := make(chan error, 4)
	hashes := make(chan string, 4)
	for range 4 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			ov, err := EnsureOverlay(goroot, concCache)
			if err != nil {
				errs <- err
				return
			}
			hashes <- ov.ContentHash
		}()
	}
	wg.Wait()
	close(errs)
	close(hashes)
	for err := range errs {
		t.Fatalf("concurrent EnsureOverlay failed: %v", err)
	}
	for h := range hashes {
		if h != ov1.ContentHash {
			t.Fatalf("concurrent ContentHash = %q, want %q", h, ov1.ContentHash)
		}
	}

	// Build and run an instrumented test program exercising all hooks under -overlay and -gcflags=all=-verifycheck.
	modDir := t.TempDir()
	if err := os.WriteFile(filepath.Join(modDir, "go.mod"), []byte("module example.com/verifychecktest\n\ngo 1.28\n"), 0o644); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}
	if err := os.WriteFile(filepath.Join(modDir, "hooks_test.go"), []byte(instrumentedTestProgram), 0o644); err != nil {
		t.Fatalf("write hooks_test.go: %v", err)
	}

	cmd := exec.Command(goBin, "test", "-count=1", "-v", "-overlay="+ov1.JSONPath, "-gcflags=all=-verifycheck", ".")
	cmd.Dir = modDir
	cmd.Env = append(os.Environ(), "GOROOT="+goroot)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("instrumented go test failed: %v\n%s", err, out)
	}
	if !strings.Contains(string(out), "PASS") {
		t.Fatalf("expected PASS in output, got:\n%s", out)
	}
}

const instrumentedTestProgram = `package verifychecktest

import (
	"fmt"
	"runtime"
	"sync"
	"sync/atomic"
	"testing"
)

func TestAllVerifyCheckHooks(t *testing.T) {
	// Ensure fmt and testing compile and run cleanly under the overlay.
	_ = fmt.Sprintf("verifycheck-overlay-%d", 1)

	var (
		pointCount      atomic.Int64
		blockCount      atomic.Int64
		goCount         atomic.Int64
		readCount       atomic.Int64
		writeCount      atomic.Int64
		allocCount      atomic.Int64
		chanSendPre     atomic.Int64
		chanSendPost    atomic.Int64
		chanRecvPre     atomic.Int64
		chanRecvPost    atomic.Int64
		chanClosePre    atomic.Int64
		chanClosePost   atomic.Int64
		selectCount     atomic.Int64
		selectDoneCount atomic.Int64
		mapIterCount    atomic.Int64
		mapReadCount    atomic.Int64
		mapWriteCount   atomic.Int64
		atomicPreCount  atomic.Int64
		atomicPostCount atomic.Int64

		mutexLockCount    atomic.Int64
		mutexTryCount     atomic.Int64
		mutexUnlockCount  atomic.Int64
		rwRLockCount      atomic.Int64
		rwTryRLockCount   atomic.Int64
		rwRUnlockCount    atomic.Int64
		rwLockCount       atomic.Int64
		rwTryLockCount    atomic.Int64
		rwUnlockCount     atomic.Int64
		condWaitCount     atomic.Int64
		condSignalCount   atomic.Int64
		condBcastCount    atomic.Int64
		wgAddCount        atomic.Int64
		wgWaitCount       atomic.Int64
		wgGoCount         atomic.Int64
		onceDoCount       atomic.Int64
		onceInnerPoints   atomic.Int64

		reentrantMu        sync.Mutex
		reentrantViolation atomic.Bool
		untrackedViolation atomic.Bool

		mapEntryOff atomic.Uint64
		mapDirOff   atomic.Uint64
		mapOverride atomic.Bool

		selectMode atomic.Int64 // 0=delegate, 1=default, 2=buffered, 3=closed, 4=unbuffered
		sawNilChan atomic.Bool
		nextGID    atomic.Uint64
	)
	nextGID.Store(1)

	// Start an untracked background goroutine BEFORE tracking the test goroutine.
	// It hammers sync.Mutex, channels, and maps to verify zero deadlock and zero spurious hook calls.
	untrackedStop := make(chan struct{})
	untrackedDone := make(chan struct{})
	var untrackedMu sync.Mutex
	go func() {
		defer close(untrackedDone)
		m := map[int]int{1: 1}
		ch := make(chan int, 1)
		for {
			select {
			case <-untrackedStop:
				return
			default:
			}
			untrackedMu.Lock()
			m[1]++
			ch <- m[1]
			<-ch
			untrackedMu.Unlock()
			runtime.Gosched()
		}
	}()

	hooks := &runtime.VerifyCheckHooks{
		OnPoint: func(site uint32) {
			if _, ok := runtime.VerifyCheckCurrentGID(); !ok {
				untrackedViolation.Store(true)
			}
			pointCount.Add(1)
			// Re-entrancy check: calling sync.Mutex inside a hook must not recurse or deadlock.
			reentrantMu.Lock()
			reentrantMu.Unlock()
		},
		OnBlock: func() {
			blockCount.Add(1)
			runtime.VerifyCheckUntrackCurrent()
			runtime.Goexit()
		},
		OnGo: func(fn func()) func() {
			goCount.Add(1)
			gid := nextGID.Add(1)
			return func() {
				runtime.VerifyCheckTrackCurrent(gid)
				defer runtime.VerifyCheckUntrackCurrent()
				fn()
			}
		},
		OnRead: func(addr, size uintptr) {
			readCount.Add(1)
		},
		OnWrite: func(addr, size uintptr) {
			writeCount.Add(1)
		},
		OnAlloc: func(ptr, size uintptr) {
			if ptr != 0 && size > 0 {
				allocCount.Add(1)
			}
		},
		OnChanSendPre: func(info runtime.VerifyCheckChanInfo) {
			chanSendPre.Add(1)
		},
		OnChanSendPost: func(info runtime.VerifyCheckChanInfo) {
			chanSendPost.Add(1)
		},
		OnChanRecvPre: func(info runtime.VerifyCheckChanInfo) {
			chanRecvPre.Add(1)
		},
		OnChanRecvPost: func(info runtime.VerifyCheckChanInfo) {
			chanRecvPost.Add(1)
		},
		OnChanClosePre: func(info runtime.VerifyCheckChanInfo) {
			chanClosePre.Add(1)
		},
		OnChanClosePost: func(info runtime.VerifyCheckChanInfo) {
			chanClosePost.Add(1)
		},
		OnSelect: func(cases []runtime.VerifyCheckChanInfo, hasDefault bool) int {
			selectCount.Add(1)
			for _, c := range cases {
				if c.Ptr == 0 {
					sawNilChan.Store(true)
				}
			}
			switch selectMode.Load() {
			case 1: // default
				if hasDefault {
					return -1
				}
			case 2: // buffered ready
				for i, c := range cases {
					if c.Ptr != 0 && c.Cap > 0 && c.QCount > 0 && !c.Closed {
						return i
					}
				}
			case 3: // closed
				for i, c := range cases {
					if c.Ptr != 0 && c.Closed {
						return i
					}
				}
			case 4: // unbuffered
				for i, c := range cases {
					if c.Ptr != 0 && c.Cap == 0 && !c.Closed {
						return i
					}
				}
			}
			return -2
		},
		OnSelectDone: func(chosen int, recvOK bool) {
			selectDoneCount.Add(1)
		},
		OnMapIterStart: func(mapPtr uintptr) (uint64, uint64, bool) {
			mapIterCount.Add(1)
			if mapOverride.Load() {
				return mapEntryOff.Load(), mapDirOff.Load(), true
			}
			return 0, 0, false
		},
		OnMapRead: func(mapPtr uintptr) {
			mapReadCount.Add(1)
		},
		OnMapWrite: func(mapPtr uintptr) {
			mapWriteCount.Add(1)
		},
		OnAtomicPre: func(addr uintptr, op uint32) {
			atomicPreCount.Add(1)
		},
		OnAtomicPost: func(addr uintptr, op uint32) {
			atomicPostCount.Add(1)
		},
		OnMutexLock: func(addr uintptr) bool {
			if _, ok := runtime.VerifyCheckCurrentGID(); !ok {
				untrackedViolation.Store(true)
			}
			before := mutexLockCount.Add(1)
			// Re-entrancy check: locking reentrantMu here must NOT re-enter OnMutexLock.
			reentrantMu.Lock()
			if mutexLockCount.Load() != before {
				reentrantViolation.Store(true)
			}
			reentrantMu.Unlock()
			return false
		},
		OnMutexTryLock: func(addr uintptr) (bool, bool) {
			mutexTryCount.Add(1)
			return false, false
		},
		OnMutexUnlock: func(addr uintptr) bool {
			mutexUnlockCount.Add(1)
			return false
		},
		OnRWMutexRLock: func(addr uintptr) bool {
			rwRLockCount.Add(1)
			return false
		},
		OnRWMutexTryRLock: func(addr uintptr) (bool, bool) {
			rwTryRLockCount.Add(1)
			return false, false
		},
		OnRWMutexRUnlock: func(addr uintptr) bool {
			rwRUnlockCount.Add(1)
			return false
		},
		OnRWMutexLock: func(addr uintptr) bool {
			rwLockCount.Add(1)
			return false
		},
		OnRWMutexTryLock: func(addr uintptr) (bool, bool) {
			rwTryLockCount.Add(1)
			return false, false
		},
		OnRWMutexUnlock: func(addr uintptr) bool {
			rwUnlockCount.Add(1)
			return false
		},
		OnCondWait: func(addr uintptr, unlock, lock func()) bool {
			condWaitCount.Add(1)
			return false
		},
		OnCondSignal: func(addr uintptr) bool {
			condSignalCount.Add(1)
			return false
		},
		OnCondBroadcast: func(addr uintptr) bool {
			condBcastCount.Add(1)
			return false
		},
		OnWaitGroupAdd: func(addr uintptr, delta int) bool {
			wgAddCount.Add(1)
			return false
		},
		OnWaitGroupWait: func(addr uintptr) bool {
			wgWaitCount.Add(1)
			return false
		},
		OnWaitGroupGo: func(addr uintptr, fn func()) bool {
			wgGoCount.Add(1)
			return false
		},
		OnOnceDo: func(addr uintptr, fn func()) bool {
			onceDoCount.Add(1)
			return false
		},
	}

	runtime.VerifyCheckSetHooks(hooks)
	runtime.VerifyCheckTrackCurrent(1)
	defer func() {
		runtime.VerifyCheckUntrackCurrent()
		runtime.VerifyCheckSetHooks(nil)
		close(untrackedStop)
		<-untrackedDone
	}()

	// 1. Loop preemption + memory read/write + alloc + copy/append.
	type box struct{ v int }
	b := new(box)
	b.v = 42
	sum := 0
	for i := range 5 {
		sum += b.v + i
	}
	src := []int{1, 2, 3, 4}
	dst := make([]int, len(src))
	copy(dst, src)
	dst = append(dst, sum)
	_ = dst[0]

	// 2. sync.Mutex
	var mu sync.Mutex
	mu.Lock()
	mu.Unlock()
	if !mu.TryLock() {
		t.Fatal("Mutex.TryLock failed")
	}
	mu.Unlock()

	// 3. sync.RWMutex
	var rw sync.RWMutex
	rw.RLock()
	rw.RUnlock()
	if !rw.TryRLock() {
		t.Fatal("RWMutex.TryRLock failed")
	}
	rw.RUnlock()
	rw.Lock()
	rw.Unlock()
	if !rw.TryLock() {
		t.Fatal("RWMutex.TryLock failed")
	}
	rw.Unlock()

	// 4. sync.Cond
	var condMu sync.Mutex
	cond := sync.NewCond(&condMu)
	condReady := false
	condDone := make(chan struct{})
	go func() {
		condMu.Lock()
		for !condReady {
			cond.Wait()
		}
		condMu.Unlock()
		close(condDone)
	}()
	for condWaitCount.Load() == 0 {
		runtime.Gosched()
	}
	condMu.Lock()
	condReady = true
	cond.Signal()
	cond.Broadcast()
	condMu.Unlock()
	<-condDone

	// 5. sync.WaitGroup (Add/Done/Wait + Go)
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
	}()
	wg.Wait()
	wg.Go(func() {})
	wg.Wait()

	// 6. sync.Once (observer mode + virtualized handled=true mode verifying fn runs with instrumentation active)
	var once sync.Once
	ran := 0
	beforeOncePoints := pointCount.Load()
	once.Do(func() {
		ran++
		for range 3 {
			ran++
		}
	})
	onceInnerPoints.Store(pointCount.Load() - beforeOncePoints)
	once.Do(func() {
		ran += 100
	})
	if ran != 4 {
		t.Fatalf("sync.Once ran = %d, want 4", ran)
	}

	// Verify virtualized OnOnceDo (handled=true) executes fn with hook exited and restores hook on return.
	var vOnce sync.Once
	var vRan atomic.Int64
	var vTrackedInside atomic.Bool
	var vTrackedAfter atomic.Bool
	origOnOnceDo := hooks.OnOnceDo
	hooks.OnOnceDo = func(addr uintptr, fn func()) bool {
		onceDoCount.Add(1)
		fn()
		// Hook guard must be restored after fn() returns.
		vTrackedAfter.Store(runtime.VerifyCheckIsTracked())
		return true
	}
	vOnce.Do(func() {
		vTrackedInside.Store(runtime.VerifyCheckIsTracked())
		vRan.Add(1)
	})
	hooks.OnOnceDo = origOnOnceDo
	if vRan.Load() != 1 {
		t.Fatalf("virtualized Once.Do ran = %d, want 1", vRan.Load())
	}
	if !vTrackedInside.Load() {
		t.Fatal("expected VerifyCheckIsTracked() == true inside virtualized Once.Do fn")
	}
	if vTrackedAfter.Load() {
		t.Fatal("expected VerifyCheckIsTracked() == false after fn() returns inside OnOnceDo")
	}

	// 7. sync/atomic
	var av atomic.Int64
	av.Store(10)
	av.Add(5)
	av.Swap(20)
	av.CompareAndSwap(20, 30)
	if av.Load() != 30 {
		t.Fatalf("atomic value = %d, want 30", av.Load())
	}

	// 8. Map read/write/delete/clear/range + deterministic SetVerifyOffsets
	m := make(map[int]int)
	for i := range 8 {
		m[i] = i * 10
	}
	_ = m[3]
	delete(m, 7)

	collectOrder := func(entryOff, dirOff uint64) []int {
		mapEntryOff.Store(entryOff)
		mapDirOff.Store(dirOff)
		mapOverride.Store(true)
		defer mapOverride.Store(false)
		var keys []int
		for k := range m {
			keys = append(keys, k)
		}
		return keys
	}
	orderA1 := collectOrder(0, 0)
	orderA2 := collectOrder(0, 0)
	orderB := collectOrder(3, 0)
	if fmt.Sprint(orderA1) != fmt.Sprint(orderA2) {
		t.Fatalf("same SetVerifyOffsets yielded different orders: %v vs %v", orderA1, orderA2)
	}
	if fmt.Sprint(orderA1) == fmt.Sprint(orderB) {
		t.Fatalf("distinct SetVerifyOffsets yielded identical orders: %v vs %v", orderA1, orderB)
	}
	clear(m)

	// 9. Buffered & unbuffered channel rendezvous + close
	bufCh := make(chan int, 2)
	bufCh <- 7
	if v := <-bufCh; v != 7 {
		t.Fatalf("bufCh got %d, want 7", v)
	}
	unbufCh := make(chan int)
	go func() {
		unbufCh <- 99
	}()
	if v := <-unbufCh; v != 99 {
		t.Fatalf("unbufCh got %d, want 99", v)
	}
	close(bufCh)

	// 10. select: buffered + unbuffered + closed + nil + default
	// 10a. Select choosing default (-1)
	var nilCh chan int
	selBuf := make(chan int, 1)
	selBuf <- 11
	selClosed := make(chan int)
	close(selClosed)

	selectMode.Store(1)
	tookDefault := false
	select {
	case <-selBuf:
	case <-selClosed:
	case <-nilCh:
	default:
		tookDefault = true
	}
	if !tookDefault {
		t.Fatal("expected select to take default when OnSelect returns -1")
	}

	// 10b. Select choosing buffered recv case explicitly via VerifyCheckChanInfo
	selectMode.Store(2)
	gotBuf := 0
	select {
	case v := <-selBuf:
		gotBuf = v
	case <-selClosed:
		t.Fatal("unexpected closed case")
	case <-nilCh:
		t.Fatal("unexpected nil case")
	}
	if gotBuf != 11 {
		t.Fatalf("select buffered recv = %d, want 11", gotBuf)
	}

	// 10c. Select choosing closed recv case explicitly (recvOK must be false)
	selectMode.Store(3)
	closedOK := true
	select {
	case <-selBuf:
		t.Fatal("unexpected selBuf case")
	case _, ok := <-selClosed:
		closedOK = ok
	}
	if closedOK {
		t.Fatal("expected recvOK == false on closed channel")
	}

	// 10d. Select unbuffered rendezvous (chosen explicitly via VerifyCheckChanInfo)
	selUnbuf := make(chan int)
	go func() {
		selUnbuf <- 55
	}()
	selectMode.Store(4)
	gotUnbuf := 0
	select {
	case v := <-selUnbuf:
		gotUnbuf = v
	case <-nilCh:
		t.Fatal("unexpected nil case")
	}
	if gotUnbuf != 55 {
		t.Fatalf("select unbuffered rendezvous = %d, want 55", gotUnbuf)
	}
	if !sawNilChan.Load() {
		t.Fatal("expected OnSelect to observe nil channel (Ptr == 0)")
	}

	// 10e. select {} -> verifycheckBlock
	blockDone := make(chan struct{})
	go func() {
		defer close(blockDone)
		select {}
	}()
	<-blockDone

	// Assertions
	if reentrantViolation.Load() {
		t.Fatal("re-entrancy guard failed: hook re-entered itself")
	}
	if untrackedViolation.Load() {
		t.Fatal("untracked goroutine triggered a hook")
	}
	checks := []struct {
		name string
		val  int64
		min  int64
	}{
		{"OnPoint", pointCount.Load(), 1},
		{"OnBlock", blockCount.Load(), 1},
		{"OnGo", goCount.Load(), 1},
		{"OnRead", readCount.Load(), 1},
		{"OnWrite", writeCount.Load(), 1},
		{"OnAlloc", allocCount.Load(), 1},
		{"OnChanSendPre", chanSendPre.Load(), 2},
		{"OnChanSendPost", chanSendPost.Load(), 2},
		{"OnChanRecvPre", chanRecvPre.Load(), 2},
		{"OnChanRecvPost", chanRecvPost.Load(), 2},
		{"OnChanClosePre", chanClosePre.Load(), 1},
		{"OnChanClosePost", chanClosePost.Load(), 1},
		{"OnSelect", selectCount.Load(), 4},
		{"OnSelectDone", selectDoneCount.Load(), 4},
		{"OnMapIterStart", mapIterCount.Load(), 3},
		{"OnMapRead", mapReadCount.Load(), 1},
		{"OnMapWrite", mapWriteCount.Load(), 1},
		{"OnAtomicPre", atomicPreCount.Load(), 5},
		{"OnAtomicPost", atomicPostCount.Load(), 5},
		{"OnMutexLock", mutexLockCount.Load(), 1},
		{"OnMutexTryLock", mutexTryCount.Load(), 1},
		{"OnMutexUnlock", mutexUnlockCount.Load(), 1},
		{"OnRWMutexRLock", rwRLockCount.Load(), 1},
		{"OnRWMutexTryRLock", rwTryRLockCount.Load(), 1},
		{"OnRWMutexRUnlock", rwRUnlockCount.Load(), 1},
		{"OnRWMutexLock", rwLockCount.Load(), 1},
		{"OnRWMutexTryLock", rwTryLockCount.Load(), 1},
		{"OnRWMutexUnlock", rwUnlockCount.Load(), 1},
		{"OnCondWait", condWaitCount.Load(), 1},
		{"OnCondSignal", condSignalCount.Load(), 1},
		{"OnCondBroadcast", condBcastCount.Load(), 1},
		{"OnWaitGroupAdd", wgAddCount.Load(), 2},
		{"OnWaitGroupWait", wgWaitCount.Load(), 2},
		{"OnWaitGroupGo", wgGoCount.Load(), 1},
		{"OnOnceDo", onceDoCount.Load(), 2},
		{"OnceInnerPoints", onceInnerPoints.Load(), 1},
	}
	for _, c := range checks {
		if c.val < c.min {
			t.Errorf("%s = %d, want >= %d", c.name, c.val, c.min)
		}
	}
}
`
