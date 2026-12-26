// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package verifycheck materializes the content-addressed ephemeral -overlay
// used by `go verify -mode=check` to provide runtime, internal/runtime/maps,
// and AST-spliced sync instrumentation hooks without modifying GOROOT on disk.
package verifycheck

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"sort"
)

// Overlay describes a materialized content-addressed Go build overlay.
type Overlay struct {
	Dir         string
	JSONPath    string
	ContentHash string
}

type overlayJSON struct {
	Replace map[string]string `json:"Replace"`
}

// EnsureOverlay materializes the verifycheck overlay for goroot into a
// deterministic content-addressed directory under
// <cacheRoot>/verifycheck-overlay/<sha256[:16]>.
//
// If the overlay already exists, EnsureOverlay reuses it so cmd/go's build
// cache hits across repeated invocations. Concurrent calls targeting the same
// cacheRoot are safe via atomic directory rename.
func EnsureOverlay(goroot, cacheRoot string) (*Overlay, error) {
	if goroot == "" {
		return nil, fmt.Errorf("verifycheck.EnsureOverlay: empty goroot")
	}
	if cacheRoot == "" {
		return nil, fmt.Errorf("verifycheck.EnsureOverlay: empty cacheRoot")
	}
	goroot = filepath.Clean(goroot)
	cacheRoot = filepath.Clean(cacheRoot)

	files, err := spliceAllSyncFiles(goroot)
	if err != nil {
		return nil, fmt.Errorf("verifycheck.EnsureOverlay: %w", err)
	}
	files["runtime/verifycheck_hooks.go"] = []byte(runtimeVerifyCheckHooksSrc)
	files["internal/runtime/maps/verifycheck_iter.go"] = []byte(mapsVerifyCheckIterSrc)

	relPaths := make([]string, 0, len(files))
	for p := range files {
		relPaths = append(relPaths, p)
	}
	sort.Strings(relPaths)

	h := sha256.New()
	h.Write([]byte("goroot\x00"))
	h.Write([]byte(goroot))
	h.Write([]byte("\x00"))
	for _, rel := range relPaths {
		h.Write([]byte(rel))
		h.Write([]byte("\x00"))
		h.Write(files[rel])
		h.Write([]byte("\x00"))
	}
	contentHash := hex.EncodeToString(h.Sum(nil))

	baseDir := filepath.Join(cacheRoot, "verifycheck-overlay")
	targetDir := filepath.Join(baseDir, contentHash[:16])
	jsonPath := filepath.Join(targetDir, "overlay.json")

	if _, err := os.Stat(jsonPath); err == nil {
		return &Overlay{
			Dir:         targetDir,
			JSONPath:    jsonPath,
			ContentHash: contentHash,
		}, nil
	}

	if err := os.MkdirAll(baseDir, 0o755); err != nil {
		return nil, fmt.Errorf("verifycheck.EnsureOverlay: mkdir %s: %w", baseDir, err)
	}
	tmpDir, err := os.MkdirTemp(baseDir, ".tmp-*")
	if err != nil {
		return nil, fmt.Errorf("verifycheck.EnsureOverlay: mkdirtemp: %w", err)
	}
	cleanupTmp := true
	defer func() {
		if cleanupTmp {
			_ = os.RemoveAll(tmpDir)
		}
	}()

	replace := make(map[string]string, len(relPaths))
	for _, rel := range relPaths {
		dstTmp := filepath.Join(tmpDir, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(dstTmp), 0o755); err != nil {
			return nil, fmt.Errorf("verifycheck.EnsureOverlay: mkdir for %s: %w", rel, err)
		}
		if err := os.WriteFile(dstTmp, files[rel], 0o644); err != nil {
			return nil, fmt.Errorf("verifycheck.EnsureOverlay: write %s: %w", rel, err)
		}
		origPath := filepath.Join(goroot, "src", filepath.FromSlash(rel))
		finalPath := filepath.Join(targetDir, filepath.FromSlash(rel))
		replace[origPath] = finalPath
	}

	rawJSON, err := json.MarshalIndent(overlayJSON{Replace: replace}, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("verifycheck.EnsureOverlay: marshal overlay.json: %w", err)
	}
	if err := os.WriteFile(filepath.Join(tmpDir, "overlay.json"), rawJSON, 0o644); err != nil {
		return nil, fmt.Errorf("verifycheck.EnsureOverlay: write overlay.json: %w", err)
	}

	if err := os.Rename(tmpDir, targetDir); err != nil {
		// Another concurrent process may have materialized targetDir first.
		if _, statErr := os.Stat(jsonPath); statErr == nil {
			return &Overlay{
				Dir:         targetDir,
				JSONPath:    jsonPath,
				ContentHash: contentHash,
			}, nil
		}
		return nil, fmt.Errorf("verifycheck.EnsureOverlay: rename %s -> %s: %w", tmpDir, targetDir, err)
	}
	cleanupTmp = false

	return &Overlay{
		Dir:         targetDir,
		JSONPath:    jsonPath,
		ContentHash: contentHash,
	}, nil
}

const mapsVerifyCheckIterSrc = `// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package maps

// SetVerifyOffsets overrides the randomized starting offsets of an initialized
// map iterator prior to the first call to Next.
func (it *Iter) SetVerifyOffsets(entryOffset, dirOffset uint64) {
	it.entryOffset = entryOffset
	it.dirOffset = dirOffset
}
`

const runtimeVerifyCheckHooksSrc = `// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package runtime

import (
	"internal/abi"
	"internal/runtime/atomic"
	"internal/runtime/maps"
	"internal/runtime/sys"
	"unsafe"
)

// VerifyCheckChanInfo describes a channel inspected during a channel or select
// operation under -verifycheck.
type VerifyCheckChanInfo struct {
	Ptr    uintptr
	Cap    int
	QCount int
	Closed bool
	IsSend bool
}

// VerifyCheckHooks holds callback functions installed by the Rung 1 checker
// runtime. Nil callbacks are treated as no-ops / fall-through to stdlib.
type VerifyCheckHooks struct {
	// Compiler-inserted hooks (18 runtime.verifycheck* symbols).
	OnPoint         func(site uint32)
	OnBlock         func()
	OnGo            func(fn func()) func()
	OnRead          func(addr, size uintptr)
	OnWrite         func(addr, size uintptr)
	OnAlloc         func(ptr, size uintptr)
	OnChanSendPre   func(info VerifyCheckChanInfo)
	OnChanSendPost  func(info VerifyCheckChanInfo)
	OnChanRecvPre   func(info VerifyCheckChanInfo)
	OnChanRecvPost  func(info VerifyCheckChanInfo)
	OnChanClosePre  func(info VerifyCheckChanInfo)
	OnChanClosePost func(info VerifyCheckChanInfo)

	// OnSelect is invoked for multi-case select statements.
	// Return values:
	//   0 <= idx < len(cases): execute only cases[idx] via single-case selectgo
	//   -1 when hasDefault:    take the default branch
	//   -1 when !hasDefault, or any value < -1: delegate to runtime selectgo
	OnSelect     func(cases []VerifyCheckChanInfo, hasDefault bool) int
	OnSelectDone func(chosen int, recvOK bool)

	// OnMapIterStart is invoked after Iter.Init and before Iter.Next.
	// If override is true, the iterator offsets are set to (entryOffset, dirOffset).
	OnMapIterStart func(mapPtr uintptr) (entryOffset, dirOffset uint64, override bool)
	OnMapRead      func(mapPtr uintptr)
	OnMapWrite     func(mapPtr uintptr)
	OnAtomicPre    func(addr uintptr, op uint32)
	OnAtomicPost   func(addr uintptr, op uint32)

	// AST-spliced sync primitive hooks.
	// Returning handled == true bypasses the underlying stdlib sync implementation.
	// Returning handled == false falls through to the real stdlib sync implementation.
	OnMutexLock       func(addr uintptr) (handled bool)
	OnMutexTryLock    func(addr uintptr) (ok, handled bool)
	OnMutexUnlock     func(addr uintptr) (handled bool)
	OnRWMutexRLock    func(addr uintptr) (handled bool)
	OnRWMutexTryRLock func(addr uintptr) (ok, handled bool)
	OnRWMutexRUnlock  func(addr uintptr) (handled bool)
	OnRWMutexLock     func(addr uintptr) (handled bool)
	OnRWMutexTryLock  func(addr uintptr) (ok, handled bool)
	OnRWMutexUnlock   func(addr uintptr) (handled bool)
	OnCondWait        func(addr uintptr, unlock, lock func()) (handled bool)
	OnCondSignal      func(addr uintptr) (handled bool)
	OnCondBroadcast   func(addr uintptr) (handled bool)
	OnWaitGroupAdd    func(addr uintptr, delta int) (handled bool)
	OnWaitGroupWait   func(addr uintptr) (handled bool)
	OnWaitGroupGo     func(addr uintptr, fn func()) (handled bool)
	OnOnceDo          func(addr uintptr, fn func()) (handled bool)
}

const (
	vcTableSize = 4096 // power of 2
	vcTableMask = vcTableSize - 1
)

type verifyCheckGEntry struct {
	gptr   uintptr
	gid    uint64
	inHook bool
}

var (
	vcHooks       atomic.Pointer[VerifyCheckHooks]
	vcActiveCount atomic.Int32
	vcLock        mutex
	vcTable       [vcTableSize]verifyCheckGEntry
)

func vcHash(gptr uintptr) int {
	return int((gptr ^ (gptr >> 12) ^ (gptr >> 24)) & vcTableMask)
}

// VerifyCheckSetHooks installs (or clears when h == nil) the active verifycheck
// hook table.
func VerifyCheckSetHooks(h *VerifyCheckHooks) {
	vcHooks.Store(h)
}

// VerifyCheckTrackCurrent registers the calling goroutine as tracked with the
// given logical goroutine ID.
func VerifyCheckTrackCurrent(gid uint64) {
	gptr := uintptr(unsafe.Pointer(getg()))
	lock(&vcLock)
	idx := vcHash(gptr)
	for range vcTableSize {
		e := &vcTable[idx]
		if e.gptr == gptr {
			e.gid = gid
			e.inHook = false
			unlock(&vcLock)
			return
		}
		if e.gptr == 0 {
			*e = verifyCheckGEntry{gptr: gptr, gid: gid, inHook: false}
			vcActiveCount.Add(1)
			unlock(&vcLock)
			return
		}
		idx = (idx + 1) & vcTableMask
	}
	unlock(&vcLock)
	throw("verifycheck: tracked goroutine table full")
}

// VerifyCheckUntrackCurrent removes the calling goroutine from the tracked set.
func VerifyCheckUntrackCurrent() {
	if vcActiveCount.Load() == 0 {
		return
	}
	gptr := uintptr(unsafe.Pointer(getg()))
	lock(&vcLock)
	idx := vcHash(gptr)
	found := -1
	for range vcTableSize {
		e := &vcTable[idx]
		if e.gptr == 0 {
			break
		}
		if e.gptr == gptr {
			found = idx
			break
		}
		idx = (idx + 1) & vcTableMask
	}
	if found >= 0 {
		// Backward-shift deletion preserves linear-probing chains with zero tombstones.
		hole := found
		j := (found + 1) & vcTableMask
		for j != found && vcTable[j].gptr != 0 {
			k := vcHash(vcTable[j].gptr)
			if (j > hole && (k <= hole || k > j)) || (j < hole && (k <= hole && k > j)) {
				vcTable[hole] = vcTable[j]
				hole = j
			}
			j = (j + 1) & vcTableMask
		}
		vcTable[hole] = verifyCheckGEntry{}
		vcActiveCount.Add(-1)
	}
	unlock(&vcLock)
}

// VerifyCheckCurrentGID returns the logical goroutine ID of the calling
// goroutine if it is tracked (even while currently inside a hook callback).
func VerifyCheckCurrentGID() (uint64, bool) {
	if vcActiveCount.Load() == 0 {
		return 0, false
	}
	gptr := uintptr(unsafe.Pointer(getg()))
	lock(&vcLock)
	idx := vcHash(gptr)
	for range vcTableSize {
		e := &vcTable[idx]
		if e.gptr == 0 {
			break
		}
		if e.gptr == gptr {
			gid := e.gid
			unlock(&vcLock)
			return gid, true
		}
		idx = (idx + 1) & vcTableMask
	}
	unlock(&vcLock)
	return 0, false
}

// VerifyCheckIsTracked reports whether the calling goroutine is tracked and
// not currently executing inside a verifycheck hook callback.
func VerifyCheckIsTracked() bool {
	if vcActiveCount.Load() == 0 {
		return false
	}
	gptr := uintptr(unsafe.Pointer(getg()))
	lock(&vcLock)
	idx := vcHash(gptr)
	for range vcTableSize {
		e := &vcTable[idx]
		if e.gptr == 0 {
			break
		}
		if e.gptr == gptr {
			ok := !e.inHook
			unlock(&vcLock)
			return ok
		}
		idx = (idx + 1) & vcTableMask
	}
	unlock(&vcLock)
	return false
}

// VerifyCheckEnterHook marks the calling tracked goroutine as inside a hook
// callback to prevent re-entrancy. Returns false if the goroutine is untracked
// or already inside a hook.
func VerifyCheckEnterHook() bool {
	if vcActiveCount.Load() == 0 {
		return false
	}
	gptr := uintptr(unsafe.Pointer(getg()))
	lock(&vcLock)
	idx := vcHash(gptr)
	for range vcTableSize {
		e := &vcTable[idx]
		if e.gptr == 0 {
			break
		}
		if e.gptr == gptr {
			if e.inHook {
				unlock(&vcLock)
				return false
			}
			e.inHook = true
			unlock(&vcLock)
			return true
		}
		idx = (idx + 1) & vcTableMask
	}
	unlock(&vcLock)
	return false
}

// VerifyCheckExitHook clears the re-entrancy guard for the calling goroutine.
func VerifyCheckExitHook() {
	if vcActiveCount.Load() == 0 {
		return
	}
	gptr := uintptr(unsafe.Pointer(getg()))
	lock(&vcLock)
	idx := vcHash(gptr)
	for range vcTableSize {
		e := &vcTable[idx]
		if e.gptr == 0 {
			break
		}
		if e.gptr == gptr {
			e.inHook = false
			break
		}
		idx = (idx + 1) & vcTableMask
	}
	unlock(&vcLock)
}

func verifyCheckActive() (*VerifyCheckHooks, bool) {
	if vcActiveCount.Load() == 0 {
		return nil, false
	}
	h := vcHooks.Load()
	if h == nil {
		return nil, false
	}
	if !VerifyCheckIsTracked() {
		return nil, false
	}
	return h, true
}

func vcInspectHchan(c *hchan, isSend bool) VerifyCheckChanInfo {
	if c == nil {
		return VerifyCheckChanInfo{IsSend: isSend}
	}
	lock(&c.lock)
	info := VerifyCheckChanInfo{
		Ptr:    uintptr(unsafe.Pointer(c)),
		Cap:    int(c.dataqsiz),
		QCount: int(c.qcount),
		Closed: c.closed != 0,
		IsSend: isSend,
	}
	unlock(&c.lock)
	return info
}

// VerifyCheckInspectChan inspects a channel pointer (*hchan) safely under its
// internal runtime lock.
func VerifyCheckInspectChan(ch uintptr, isSend bool) VerifyCheckChanInfo {
	if ch == 0 {
		return VerifyCheckChanInfo{IsSend: isSend}
	}
	return vcInspectHchan((*hchan)(unsafe.Pointer(ch)), isSend)
}

// --- 18 Compiler-inserted runtime.verifycheck* hooks ---

func verifycheckPoint(site uint32) {
	h, ok := verifyCheckActive()
	if !ok || h.OnPoint == nil {
		return
	}
	if !VerifyCheckEnterHook() {
		return
	}
	defer VerifyCheckExitHook()
	h.OnPoint(site)
}

func verifycheckBlock() {
	if h, ok := verifyCheckActive(); ok && h.OnBlock != nil {
		if VerifyCheckEnterHook() {
			func() {
				defer VerifyCheckExitHook()
				h.OnBlock()
			}()
		}
	}
	block()
}

func verifycheckGo(fn func()) func() {
	h, ok := verifyCheckActive()
	if !ok || h.OnGo == nil {
		return fn
	}
	if !VerifyCheckEnterHook() {
		return fn
	}
	defer VerifyCheckExitHook()
	if wrapped := h.OnGo(fn); wrapped != nil {
		return wrapped
	}
	return fn
}

func verifycheckRead(addr, size uintptr) {
	h, ok := verifyCheckActive()
	if !ok || h.OnRead == nil {
		return
	}
	if !VerifyCheckEnterHook() {
		return
	}
	defer VerifyCheckExitHook()
	h.OnRead(addr, size)
}

func verifycheckWrite(addr, size uintptr) {
	h, ok := verifyCheckActive()
	if !ok || h.OnWrite == nil {
		return
	}
	if !VerifyCheckEnterHook() {
		return
	}
	defer VerifyCheckExitHook()
	h.OnWrite(addr, size)
}

func verifycheckAlloc(ptr unsafe.Pointer, size uintptr) {
	h, ok := verifyCheckActive()
	if !ok || h.OnAlloc == nil {
		return
	}
	if !VerifyCheckEnterHook() {
		return
	}
	defer VerifyCheckExitHook()
	h.OnAlloc(uintptr(ptr), size)
}

func verifycheckChanSendPre(ch unsafe.Pointer) {
	h, ok := verifyCheckActive()
	if !ok || h.OnChanSendPre == nil {
		return
	}
	if !VerifyCheckEnterHook() {
		return
	}
	defer VerifyCheckExitHook()
	h.OnChanSendPre(vcInspectHchan((*hchan)(ch), true))
}

func verifycheckChanSendPost(ch unsafe.Pointer) {
	h, ok := verifyCheckActive()
	if !ok || h.OnChanSendPost == nil {
		return
	}
	if !VerifyCheckEnterHook() {
		return
	}
	defer VerifyCheckExitHook()
	h.OnChanSendPost(vcInspectHchan((*hchan)(ch), true))
}

func verifycheckChanRecvPre(ch unsafe.Pointer) {
	h, ok := verifyCheckActive()
	if !ok || h.OnChanRecvPre == nil {
		return
	}
	if !VerifyCheckEnterHook() {
		return
	}
	defer VerifyCheckExitHook()
	h.OnChanRecvPre(vcInspectHchan((*hchan)(ch), false))
}

func verifycheckChanRecvPost(ch unsafe.Pointer) {
	h, ok := verifyCheckActive()
	if !ok || h.OnChanRecvPost == nil {
		return
	}
	if !VerifyCheckEnterHook() {
		return
	}
	defer VerifyCheckExitHook()
	h.OnChanRecvPost(vcInspectHchan((*hchan)(ch), false))
}

func verifycheckChanClosePre(ch unsafe.Pointer) {
	h, ok := verifyCheckActive()
	if !ok || h.OnChanClosePre == nil {
		return
	}
	if !VerifyCheckEnterHook() {
		return
	}
	defer VerifyCheckExitHook()
	h.OnChanClosePre(vcInspectHchan((*hchan)(ch), false))
}

func verifycheckChanClosePost(ch unsafe.Pointer) {
	h, ok := verifyCheckActive()
	if !ok || h.OnChanClosePost == nil {
		return
	}
	if !VerifyCheckEnterHook() {
		return
	}
	defer VerifyCheckExitHook()
	h.OnChanClosePost(vcInspectHchan((*hchan)(ch), false))
}

func verifycheckSelectGo(cas0 *byte, order0 *uint16, pc0 *uintptr, nsends, nrecvs int, block bool) (int, bool) {
	scas0 := (*scase)(unsafe.Pointer(cas0))
	h, ok := verifyCheckActive()
	if !ok || h.OnSelect == nil {
		return selectgo(scas0, order0, pc0, nsends, nrecvs, block)
	}

	ncases := nsends + nrecvs
	cas1 := (*[1 << 16]scase)(unsafe.Pointer(cas0))
	scases := cas1[:ncases:ncases]

	infos := make([]VerifyCheckChanInfo, ncases)
	for i := range scases {
		infos[i] = vcInspectHchan(scases[i].c, i < nsends)
	}

	chosen := -2
	if VerifyCheckEnterHook() {
		func() {
			defer VerifyCheckExitHook()
			chosen = h.OnSelect(infos, !block)
		}()
	}

	var recvOK bool
	switch {
	case chosen == -1 && !block:
		// Default branch chosen.
		recvOK = false
	case chosen >= 0 && chosen < ncases:
		// Execute only the chosen case via single-case selectgo so buffered,
		// unbuffered rendezvous, closed, and nil semantics match Go verbatim.
		var singleCase [1]scase
		var singleOrder [2]uint16
		singleCase[0] = scases[chosen]
		var singleSends, singleRecvs int
		if chosen < nsends {
			singleSends = 1
		} else {
			singleRecvs = 1
		}
		var singlePC [1]uintptr
		var singlePC0 *uintptr
		if raceenabled && pc0 != nil {
			pc1 := (*[1 << 16]uintptr)(unsafe.Pointer(pc0))
			singlePC[0] = pc1[chosen]
			singlePC0 = &singlePC[0]
		}
		_, recvOK = selectgo(&singleCase[0], &singleOrder[0], singlePC0, singleSends, singleRecvs, true)
	default:
		chosen, recvOK = selectgo(scas0, order0, pc0, nsends, nrecvs, block)
	}

	if h.OnSelectDone != nil && VerifyCheckEnterHook() {
		func() {
			defer VerifyCheckExitHook()
			h.OnSelectDone(chosen, recvOK)
		}()
	}
	return chosen, recvOK
}

func verifycheckMapIterStart(t *abi.MapType, m *maps.Map, it *maps.Iter) {
	if raceenabled && m != nil {
		callerpc := sys.GetCallerPC()
		racereadpc(unsafe.Pointer(m), callerpc, abi.FuncPCABIInternal(verifycheckMapIterStart))
	}
	it.Init(t, m)
	if h, ok := verifyCheckActive(); ok && h.OnMapIterStart != nil {
		if VerifyCheckEnterHook() {
			var entryOff, dirOff uint64
			var override bool
			func() {
				defer VerifyCheckExitHook()
				entryOff, dirOff, override = h.OnMapIterStart(uintptr(unsafe.Pointer(m)))
			}()
			if override {
				it.SetVerifyOffsets(entryOff, dirOff)
			}
		}
	}
	it.Next()
}

func verifycheckMapRead(m unsafe.Pointer) {
	h, ok := verifyCheckActive()
	if !ok || h.OnMapRead == nil {
		return
	}
	if !VerifyCheckEnterHook() {
		return
	}
	defer VerifyCheckExitHook()
	h.OnMapRead(uintptr(m))
}

func verifycheckMapWrite(m unsafe.Pointer) {
	h, ok := verifyCheckActive()
	if !ok || h.OnMapWrite == nil {
		return
	}
	if !VerifyCheckEnterHook() {
		return
	}
	defer VerifyCheckExitHook()
	h.OnMapWrite(uintptr(m))
}

func verifycheckAtomicPre(addr unsafe.Pointer, op uint32) {
	h, ok := verifyCheckActive()
	if !ok || h.OnAtomicPre == nil {
		return
	}
	if !VerifyCheckEnterHook() {
		return
	}
	defer VerifyCheckExitHook()
	h.OnAtomicPre(uintptr(addr), op)
}

func verifycheckAtomicPost(addr unsafe.Pointer, op uint32) {
	h, ok := verifyCheckActive()
	if !ok || h.OnAtomicPost == nil {
		return
	}
	if !VerifyCheckEnterHook() {
		return
	}
	defer VerifyCheckExitHook()
	h.OnAtomicPost(uintptr(addr), op)
}

// --- AST-spliced sync primitive bridges ---

func VerifyCheckMutexLock(addr uintptr) bool {
	h := vcHooks.Load()
	if h == nil || h.OnMutexLock == nil {
		return false
	}
	if !VerifyCheckEnterHook() {
		return false
	}
	defer VerifyCheckExitHook()
	return h.OnMutexLock(addr)
}

func VerifyCheckMutexTryLock(addr uintptr) (bool, bool) {
	h := vcHooks.Load()
	if h == nil || h.OnMutexTryLock == nil {
		return false, false
	}
	if !VerifyCheckEnterHook() {
		return false, false
	}
	defer VerifyCheckExitHook()
	return h.OnMutexTryLock(addr)
}

func VerifyCheckMutexUnlock(addr uintptr) bool {
	h := vcHooks.Load()
	if h == nil || h.OnMutexUnlock == nil {
		return false
	}
	if !VerifyCheckEnterHook() {
		return false
	}
	defer VerifyCheckExitHook()
	return h.OnMutexUnlock(addr)
}

func VerifyCheckRWMutexRLock(addr uintptr) bool {
	h := vcHooks.Load()
	if h == nil || h.OnRWMutexRLock == nil {
		return false
	}
	if !VerifyCheckEnterHook() {
		return false
	}
	defer VerifyCheckExitHook()
	return h.OnRWMutexRLock(addr)
}

func VerifyCheckRWMutexTryRLock(addr uintptr) (bool, bool) {
	h := vcHooks.Load()
	if h == nil || h.OnRWMutexTryRLock == nil {
		return false, false
	}
	if !VerifyCheckEnterHook() {
		return false, false
	}
	defer VerifyCheckExitHook()
	return h.OnRWMutexTryRLock(addr)
}

func VerifyCheckRWMutexRUnlock(addr uintptr) bool {
	h := vcHooks.Load()
	if h == nil || h.OnRWMutexRUnlock == nil {
		return false
	}
	if !VerifyCheckEnterHook() {
		return false
	}
	defer VerifyCheckExitHook()
	return h.OnRWMutexRUnlock(addr)
}

func VerifyCheckRWMutexLock(addr uintptr) bool {
	h := vcHooks.Load()
	if h == nil || h.OnRWMutexLock == nil {
		return false
	}
	if !VerifyCheckEnterHook() {
		return false
	}
	defer VerifyCheckExitHook()
	return h.OnRWMutexLock(addr)
}

func VerifyCheckRWMutexTryLock(addr uintptr) (bool, bool) {
	h := vcHooks.Load()
	if h == nil || h.OnRWMutexTryLock == nil {
		return false, false
	}
	if !VerifyCheckEnterHook() {
		return false, false
	}
	defer VerifyCheckExitHook()
	return h.OnRWMutexTryLock(addr)
}

func VerifyCheckRWMutexUnlock(addr uintptr) bool {
	h := vcHooks.Load()
	if h == nil || h.OnRWMutexUnlock == nil {
		return false
	}
	if !VerifyCheckEnterHook() {
		return false
	}
	defer VerifyCheckExitHook()
	return h.OnRWMutexUnlock(addr)
}

func VerifyCheckCondWait(addr uintptr, unlock, lock func()) bool {
	h := vcHooks.Load()
	if h == nil || h.OnCondWait == nil {
		return false
	}
	if !VerifyCheckEnterHook() {
		return false
	}
	defer VerifyCheckExitHook()
	return h.OnCondWait(addr, unlock, lock)
}

func VerifyCheckCondSignal(addr uintptr) bool {
	h := vcHooks.Load()
	if h == nil || h.OnCondSignal == nil {
		return false
	}
	if !VerifyCheckEnterHook() {
		return false
	}
	defer VerifyCheckExitHook()
	return h.OnCondSignal(addr)
}

func VerifyCheckCondBroadcast(addr uintptr) bool {
	h := vcHooks.Load()
	if h == nil || h.OnCondBroadcast == nil {
		return false
	}
	if !VerifyCheckEnterHook() {
		return false
	}
	defer VerifyCheckExitHook()
	return h.OnCondBroadcast(addr)
}

func VerifyCheckWaitGroupAdd(addr uintptr, delta int) bool {
	h := vcHooks.Load()
	if h == nil || h.OnWaitGroupAdd == nil {
		return false
	}
	if !VerifyCheckEnterHook() {
		return false
	}
	defer VerifyCheckExitHook()
	return h.OnWaitGroupAdd(addr, delta)
}

func VerifyCheckWaitGroupWait(addr uintptr) bool {
	h := vcHooks.Load()
	if h == nil || h.OnWaitGroupWait == nil {
		return false
	}
	if !VerifyCheckEnterHook() {
		return false
	}
	defer VerifyCheckExitHook()
	return h.OnWaitGroupWait(addr)
}

func VerifyCheckWaitGroupGo(addr uintptr, fn func()) bool {
	h := vcHooks.Load()
	if h == nil || h.OnWaitGroupGo == nil {
		return false
	}
	if !VerifyCheckEnterHook() {
		return false
	}
	defer VerifyCheckExitHook()
	return h.OnWaitGroupGo(addr, fn)
}

func VerifyCheckOnceDo(addr uintptr, fn func()) bool {
	h := vcHooks.Load()
	if h == nil || h.OnOnceDo == nil {
		return false
	}
	if !VerifyCheckEnterHook() {
		return false
	}
	defer VerifyCheckExitHook()
	return h.OnOnceDo(addr, fn)
}
`
