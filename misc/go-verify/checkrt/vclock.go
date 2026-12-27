package checkrt

import (
	"fmt"
	"sort"
	"unsafe"
)

// staticGlobalAnchor sits in this binary's .bss segment and is used to
// distinguish package-level global addresses from Go heap/stack arenas.
var staticGlobalAnchor uintptr

const staticGlobalWindow = 256 << 20 // 256 MiB around .bss/.data

// VClock is a logical vector clock mapping goroutine ID -> logical timestamp.
type VClock map[uint64]uint64

// NewVClock returns an empty VClock.
func NewVClock() VClock {
	return make(VClock)
}

// Clone returns a shallow copy of vc.
func (vc VClock) Clone() VClock {
	if len(vc) == 0 {
		return make(VClock)
	}
	cp := make(VClock, len(vc))
	for k, v := range vc {
		cp[k] = v
	}
	return cp
}

// Get returns the logical timestamp for gid (0 if absent).
func (vc VClock) Get(gid uint64) uint64 {
	return vc[gid]
}

// Tick increments gid's component in vc and returns the new timestamp.
func (vc VClock) Tick(gid uint64) uint64 {
	vc[gid]++
	return vc[gid]
}

// Join merges other into vc by taking the element-wise maximum.
func (vc VClock) Join(other VClock) {
	for k, v := range other {
		if v > vc[k] {
			vc[k] = v
		}
	}
}

// HappensBefore reports whether vc <= other element-wise.
func (vc VClock) HappensBefore(other VClock) bool {
	for k, v := range vc {
		if v > other[k] {
			return false
		}
	}
	return true
}

// RaceReport describes a detected DRF-SC data race between two overlapping
// memory accesses that are not ordered by happens-before.
type RaceReport struct {
	ObjID     uint64  `json:"obj_id"`
	Offset    uintptr `json:"offset"`
	Size      uintptr `json:"size"`
	IsGlobal  bool    `json:"is_global"`
	PrevGID   uint64  `json:"prev_gid"`
	PrevWrite bool    `json:"prev_write"`
	CurrGID   uint64  `json:"curr_gid"`
	CurrWrite bool    `json:"curr_write"`
	Message   string  `json:"message"`
}

type allocEntry struct {
	start uintptr
	end   uintptr
	objID uint64
}

type accessInterval struct {
	off   uintptr
	end   uintptr
	gid   uint64
	clock uint64
	write bool
}

// RaceDetector implements a vector-clock DRF-SC data race detector with:
//   - logical object allocation IDs (allocSeq, offset)
//   - GC-reuse history clearing on Alloc(ptr, size)
//   - byte-range overlap detection for multi-word types (string, slice, interface, copy)
//   - package-level static global write tracking (DirtyGlobals)
type RaceDetector struct {
	nextObjID    uint64
	allocs       []allocEntry // sorted by start, non-overlapping
	accesses     map[uint64][]accessInterval
	globalAccess map[uintptr][]accessInterval
	dirtyGlobals bool
	staticAnchor uintptr
}

// NewRaceDetector creates a fresh RaceDetector.
func NewRaceDetector() *RaceDetector {
	return &RaceDetector{
		nextObjID:    1,
		accesses:     make(map[uint64][]accessInterval),
		globalAccess: make(map[uintptr][]accessInterval),
		staticAnchor: uintptr(unsafe.Pointer(&staticGlobalAnchor)),
	}
}

// Reset clears all tracked allocations, access histories, and the dirtyGlobals flag.
func (rd *RaceDetector) Reset() {
	rd.nextObjID = 1
	rd.allocs = rd.allocs[:0]
	clear(rd.accesses)
	clear(rd.globalAccess)
	rd.dirtyGlobals = false
}

// DirtyGlobals reports whether any write to a package-level static global was
// observed since the last Reset.
func (rd *RaceDetector) DirtyGlobals() bool {
	return rd.dirtyGlobals
}

// Alloc registers a newly allocated memory region [ptr, ptr+size), assigning a
// fresh logical object ID and clearing any stale access history for recycled
// addresses overlapping [ptr, ptr+size).
func (rd *RaceDetector) Alloc(ptr, size uintptr) uint64 {
	if ptr == 0 {
		return 0
	}
	if size == 0 {
		size = 1
	}
	end := ptr + size

	// Remove any existing allocation intervals overlapping [ptr, end) and purge
	// their access histories so GC address reuse cannot cause phantom races.
	if len(rd.allocs) > 0 {
		// Find first entry with end > ptr.
		i := sort.Search(len(rd.allocs), func(idx int) bool {
			return rd.allocs[idx].end > ptr
		})
		j := i
		for j < len(rd.allocs) && rd.allocs[j].start < end {
			delete(rd.accesses, rd.allocs[j].objID)
			j++
		}
		if j > i {
			copy(rd.allocs[i:], rd.allocs[j:])
			rd.allocs = rd.allocs[:len(rd.allocs)-(j-i)]
		}
	}

	id := rd.nextObjID
	rd.nextObjID++
	entry := allocEntry{start: ptr, end: end, objID: id}

	// Insert in sorted order by start.
	pos := sort.Search(len(rd.allocs), func(idx int) bool {
		return rd.allocs[idx].start >= ptr
	})
	rd.allocs = append(rd.allocs, allocEntry{})
	copy(rd.allocs[pos+1:], rd.allocs[pos:])
	rd.allocs[pos] = entry

	return id
}

func (rd *RaceDetector) isLikelyStaticGlobal(addr uintptr) bool {
	if addr == 0 {
		return false
	}
	var dist uintptr
	if addr >= rd.staticAnchor {
		dist = addr - rd.staticAnchor
	} else {
		dist = rd.staticAnchor - addr
	}
	return dist < staticGlobalWindow
}

// Normalize maps a raw memory address to its logical (objID, offset, isGlobal).
// If addr falls inside a tracked heap allocation, isGlobal is false and objID > 0.
// Otherwise, if addr is in the binary's static global segment, isGlobal is true
// and objID is 0 with off = addr.
func (rd *RaceDetector) Normalize(addr uintptr) (objID uint64, off uintptr, isGlobal bool) {
	if addr == 0 {
		return 0, 0, false
	}
	if len(rd.allocs) > 0 {
		// Find first entry with start > addr; candidate is idx-1.
		idx := sort.Search(len(rd.allocs), func(i int) bool {
			return rd.allocs[i].start > addr
		})
		if idx > 0 {
			e := rd.allocs[idx-1]
			if addr >= e.start && addr < e.end {
				return e.objID, addr - e.start, false
			}
		}
	}
	if rd.isLikelyStaticGlobal(addr) {
		return 0, addr, true
	}
	// Untracked address (e.g. stack or pre-existing heap object).
	return 0, addr, false
}

// RecordRead checks for a race against prior writes overlapping [addr, addr+size)
// and records this read in the object's access history.
func (rd *RaceDetector) RecordRead(gid uint64, vc VClock, addr, size uintptr) *RaceReport {
	return rd.recordAccess(gid, vc, addr, size, false)
}

// RecordWrite checks for a race against prior reads or writes overlapping
// [addr, addr+size) and records this write in the object's access history.
func (rd *RaceDetector) RecordWrite(gid uint64, vc VClock, addr, size uintptr) *RaceReport {
	return rd.recordAccess(gid, vc, addr, size, true)
}

func (rd *RaceDetector) recordAccess(gid uint64, vc VClock, addr, size uintptr, isWrite bool) *RaceReport {
	if addr == 0 {
		return nil
	}
	if size == 0 {
		size = 1
	}

	objID, off, isGlobal := rd.Normalize(addr)
	if isGlobal && isWrite {
		rd.dirtyGlobals = true
	}

	endOff := off + size
	if endOff < off {
		return nil
	}

	var hist []accessInterval
	if objID != 0 {
		hist = rd.accesses[objID]
	} else {
		// Bucket untracked/global accesses by 64-byte cacheline so overlapping
		// multi-word accesses on globals/stack are checked against each other.
		bucket := addr &^ 63
		hist = rd.globalAccess[bucket]
		// For accesses spanning a 64-byte boundary, check adjacent buckets too.
		endBucket := (addr + size - 1) &^ 63
		for b := bucket; b <= endBucket; b += 64 {
			if rep := rd.checkHistory(rd.globalAccess[b], gid, vc, objID, off, endOff, size, isGlobal, isWrite); rep != nil {
				return rep
			}
		}
		rec := accessInterval{off: off, end: endOff, gid: gid, clock: vc.Get(gid), write: isWrite}
		for b := bucket; b <= endBucket; b += 64 {
			rd.globalAccess[b] = rd.insertHistory(rd.globalAccess[b], rec, vc)
		}
		return nil
	}

	if rep := rd.checkHistory(hist, gid, vc, objID, off, endOff, size, isGlobal, isWrite); rep != nil {
		return rep
	}
	rec := accessInterval{off: off, end: endOff, gid: gid, clock: vc.Get(gid), write: isWrite}
	rd.accesses[objID] = rd.insertHistory(hist, rec, vc)
	return nil
}

func (rd *RaceDetector) checkHistory(hist []accessInterval, gid uint64, vc VClock, objID uint64, off, endOff, size uintptr, isGlobal, isWrite bool) *RaceReport {
	for i := range hist {
		prev := hist[i]
		if prev.gid == gid {
			continue
		}
		if !isWrite && !prev.write {
			continue
		}
		// Byte-range overlap check: [off, endOff) overlaps [prev.off, prev.end).
		if off >= prev.end || prev.off >= endOff {
			continue
		}
		// Happens-before check: prev happened-before current iff prev.clock <= vc[prev.gid].
		if prev.clock <= vc.Get(prev.gid) {
			continue
		}
		prevKind := "read"
		if prev.write {
			prevKind = "write"
		}
		currKind := "read"
		if isWrite {
			currKind = "write"
		}
		var loc string
		if isGlobal {
			loc = fmt.Sprintf("global@%#x", off)
		} else if objID != 0 {
			loc = fmt.Sprintf("obj#%d+%d", objID, off)
		} else {
			loc = fmt.Sprintf("addr@%#x", off)
		}
		return &RaceReport{
			ObjID:     objID,
			Offset:    off,
			Size:      size,
			IsGlobal:  isGlobal,
			PrevGID:   prev.gid,
			PrevWrite: prev.write,
			CurrGID:   gid,
			CurrWrite: isWrite,
			Message:   fmt.Sprintf("data race on %s (size=%d): G%d %s conflicts with G%d %s", loc, size, currKindToGID(gid), currKind, prev.gid, prevKind),
		}
	}
	return nil
}

func currKindToGID(gid uint64) uint64 { return gid }

func (rd *RaceDetector) insertHistory(hist []accessInterval, rec accessInterval, vc VClock) []accessInterval {
	// Compact: drop entries from the same (gid, write) on the exact same interval,
	// or superseded writes that happened-before rec on the exact same interval.
	out := hist[:0]
	for _, h := range hist {
		if h.off == rec.off && h.end == rec.end {
			if h.gid == rec.gid && (h.write == rec.write || rec.write) {
				continue
			}
			if rec.write && h.clock <= vc.Get(h.gid) {
				continue
			}
		}
		out = append(out, h)
	}
	// Cap history per object to prevent unbounded memory growth in long loops.
	const maxHistPerObj = 128
	if len(out) >= maxHistPerObj {
		copy(out, out[len(out)-maxHistPerObj+1:])
		out = out[:maxHistPerObj-1]
	}
	return append(out, rec)
}
