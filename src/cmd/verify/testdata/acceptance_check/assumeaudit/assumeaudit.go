package assumeaudit

import (
	"context"
	"sync"
)

// ClampPositive clamps negative inputs to 0 while leaving non-negative inputs unchanged.
func ClampPositive(x int) int {
	if x < 0 {
		return 0
	}
	return x
}

// ClonePayload returns a defensive copy of in so callers do not share backing arrays.
func ClonePayload(in []byte) []byte {
	if in == nil {
		return nil
	}
	out := make([]byte, len(in))
	copy(out, in)
	return out
}

var (
	counterMu  sync.Mutex
	counterVal int
)

// IncrementSafe increments a package-level counter under a mutex.
func IncrementSafe(delta int) int {
	counterMu.Lock()
	counterVal += delta
	out := counterVal
	counterMu.Unlock()
	return out
}

// FetchWithContext simulates a brownfield function taking context.Context,
// which cannot be synthetically fuzzed and must cleanly report "audit_skipped".
func FetchWithContext(ctx context.Context, id int) int {
	if ctx != nil && ctx.Err() != nil {
		return -1
	}
	return id * 2
}

// MonotonicScale doubles x while preserving ordering (x1 <= x2 => f(x1) <= f(x2)).
func MonotonicScale(x int) int {
	return x * 2
}

// FastSum computes the sum of xs in a single pass.
func FastSum(xs []int) int {
	total := 0
	for i := 0; i < len(xs); i++ {
		total += xs[i]
	}
	return total
}

// SpecSum is the reference specification model for FastSum.
func SpecSum(xs []int) int {
	var total int
	for _, v := range xs {
		total += v
	}
	return total
}
