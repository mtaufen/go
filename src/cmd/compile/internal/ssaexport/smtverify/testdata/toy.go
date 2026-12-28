// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package toy

// 1. Bitvector & Two's-Complement Arithmetic

func SafeAdd(a, b int32) (int32, bool) {
	sum := a + b
	overflow := ((a ^ sum) & (b ^ sum)) < 0
	return sum, overflow
}

func SafeAddBuggy(a, b int32) (int32, bool) {
	sum := a + b
	// Bug: misses negative overflow (e.g. MinInt32 + -1).
	overflow := a > 0 && b > 0 && sum < 0
	return sum, overflow
}

func Clamp(x, lo, hi int32) int32 {
	if x < lo {
		return lo
	}
	if x > hi {
		return hi
	}
	return x
}

func AbsDiff(a, b int32) uint32 {
	if a >= b {
		return uint32(a) - uint32(b)
	}
	return uint32(b) - uint32(a)
}

// 2. Slice Indexing & Bounds Safety

func GetSafe(xs []int64, i int) int64 {
	return xs[i]
}

func Swap(xs []int64, i, j int) {
	xs[i], xs[j] = xs[j], xs[i]
}

func SwapBuggy(xs []int64, i, j int) {
	xs[i] = xs[j]
	xs[j] = xs[i]
}

// 3. Structs, Pointers, & Aliasing

type Point struct {
	X, Y int64
}

func (p *Point) Shift(dx, dy int64) {
	p.X += dx
	p.Y += dy
}

func ReadPointY(p *Point) int64 {
	return p.Y
}

func SwapPtrs(p, q *int64) {
	tmp := *p
	*p = *q
	*q = tmp
}

func WriteDisjoint(p, q *int64) {
	*p = 1
	*q = 2
}

// 4. Control Flow & Lowered Go Features

func Max3(a, b, c int64) int64 {
	m := a
	if b > m {
		m = b
	}
	if c > m {
		m = c
	}
	return m
}

func DeferAdjust(x int64) (r int64) {
	r = x
	defer func() {
		r += 1
	}()
	return
}

// 5. Translation Validation targets

func SumFirstTwo(xs []int64) int64 {
	if len(xs) < 2 {
		return 0
	}
	return xs[0] + xs[1]
}

func StrengthReduce(x uint64) uint64 {
	return (x*8)/4 + (x % 8)
}
