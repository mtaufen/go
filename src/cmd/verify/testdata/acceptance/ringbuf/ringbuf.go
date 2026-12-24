package ringbuf

import "sync"

// RingBuf is a concurrent, mutex-protected bounded integer ring buffer.
type RingBuf struct {
	mu    sync.Mutex
	buf   []int
	head  int
	tail  int
	count int
}

// NewRingBuf constructs a bounded RingBuf with the given positive capacity.
func NewRingBuf(capacity int) *RingBuf {
	if capacity <= 0 {
		capacity = 1
	}
	return &RingBuf{
		buf: make([]int, capacity),
	}
}

// Push appends v to the buffer, returning false if the buffer is full.
func (r *RingBuf) Push(v int) bool {
	r.mu.Lock()
	if r.count == len(r.buf) {
		r.mu.Unlock()
		return false
	}
	r.buf[r.tail] = v
	r.tail = (r.tail + 1) % len(r.buf)
	r.count++
	r.mu.Unlock()
	return true
}

// Pop removes and returns the oldest item, returning false if empty.
func (r *RingBuf) Pop() (int, bool) {
	r.mu.Lock()
	if r.count == 0 {
		r.mu.Unlock()
		return 0, false
	}
	v := r.buf[r.head]
	r.buf[r.head] = 0
	r.head = (r.head + 1) % len(r.buf)
	r.count--
	r.mu.Unlock()
	return v, true
}

// Len returns the current number of buffered elements.
func (r *RingBuf) Len() int {
	r.mu.Lock()
	n := r.count
	r.mu.Unlock()
	return n
}

// Cap returns the fixed capacity of the ring buffer.
func (r *RingBuf) Cap() int {
	return len(r.buf)
}
