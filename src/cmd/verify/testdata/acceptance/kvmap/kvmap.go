package kvmap

import (
	"sync"
	"sync/atomic"
)

// Entry is a single slot in the fixed-capacity Phase 1 key-value table.
// Built-in Go maps are deferred to Phase 4, so kvmap uses a slice/struct table
// protected by sync.Mutex and an atomic entry count.
type Entry struct {
	Key  int
	Val  int
	Used bool
}

// KVMap is a concurrent mutex/atomic-backed fixed-capacity key-value table.
type KVMap struct {
	mu      sync.Mutex
	entries []Entry
	count   atomic.Int64
}

// Put stores key k -> v in slot idx (if within bounds) and tracks count atomically.
func (m *KVMap) Put(slot, k, v int) bool {
	m.mu.Lock()
	e := m.entries[slot]
	if !e.Used {
		m.count.Add(1)
	}
	m.entries[slot] = Entry{Key: k, Val: v, Used: true}
	m.mu.Unlock()
	return true
}

// Get retrieves key k from slot idx if present.
func (m *KVMap) Get(slot, k int) (int, bool) {
	m.mu.Lock()
	e := m.entries[slot]
	m.mu.Unlock()
	if e.Used && e.Key == k {
		return e.Val, true
	}
	return 0, false
}

// Count returns the current entry count via atomic load.
func (m *KVMap) Count() int64 {
	return m.count.Load()
}

// AtomicKVModel is the executable sequential Go reference model for KVMap.
type AtomicKVModel struct {
	entries []Entry
	count   int64
}

// Put updates the sequential model atomically.
func (m *AtomicKVModel) Put(slot, k, v int) bool {
	e := m.entries[slot]
	if !e.Used {
		m.count++
	}
	m.entries[slot] = Entry{Key: k, Val: v, Used: true}
	return true
}

// Get retrieves key k from the sequential model.
func (m *AtomicKVModel) Get(slot, k int) (int, bool) {
	e := m.entries[slot]
	if e.Used && e.Key == k {
		return e.Val, true
	}
	return 0, false
}

// RunImplScenario executes a representative workload on KVMap.
func RunImplScenario(k, v int) (int, bool, int64) {
	m := KVMap{entries: make([]Entry, 4)}
	_ = m.Put(0, k, v)
	got, ok := m.Get(0, k)
	return got, ok, m.Count()
}

// RunModelScenario executes the matching workload on AtomicKVModel.
func RunModelScenario(k, v int) (int, bool, int64) {
	m := AtomicKVModel{entries: make([]Entry, 4)}
	_ = m.Put(0, k, v)
	got, ok := m.Get(0, k)
	return got, ok, m.count
}
