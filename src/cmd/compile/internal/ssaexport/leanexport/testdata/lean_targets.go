// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package leantargets

import "slices"

// Clamp restricts x to the closed interval [lo, hi].
func Clamp(x, lo, hi int32) int32 {
	if x < lo {
		return lo
	}
	if x > hi {
		return hi
	}
	return x
}

// SumSlice sums all elements of xs in 64-bit two's complement arithmetic.
func SumSlice(xs []int64) int64 {
	var sum int64
	for i := 0; i < len(xs); i++ {
		sum += xs[i]
	}
	return sum
}

// BinarySearchInt64 instantiates the real stdlib slices.BinarySearch[[]int64, int64].
func BinarySearchInt64(xs []int64, target int64) (int, bool) {
	return slices.BinarySearch(xs, target)
}
