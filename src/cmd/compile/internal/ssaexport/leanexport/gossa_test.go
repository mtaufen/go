// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package leanexport_test

import (
	"os"
	"os/exec"
	"path/filepath"
	"testing"
)

func findLean(t *testing.T) string {
	t.Helper()
	if p, err := exec.LookPath("lean"); err == nil {
		return p
	}
	if home, err := os.UserHomeDir(); err == nil {
		cand := filepath.Join(home, ".elan", "bin", "lean")
		if _, err := os.Stat(cand); err == nil {
			return cand
		}
	}
	t.Skip("lean not installed")
	return ""
}

func compileGoSSA(t *testing.T, leanBin, tmpDir string) {
	t.Helper()
	gossaSrc := filepath.Join("lean", "GoSSA.lean")
	gossaOlean := filepath.Join(tmpDir, "GoSSA.olean")
	cmd := exec.Command(leanBin, "-o", gossaOlean, gossaSrc)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("lean compile GoSSA.lean failed: %v\n%s", err, out)
	}
}

func TestGoSSASemantics(t *testing.T) {
	leanBin := findLean(t)
	tmpDir := t.TempDir()
	compileGoSSA(t, leanBin, tmpDir)

	unitLean := `import GoSSA

open GoSSA

-- 1. Parallel Phi swap: a, b := b, a must read simultaneously from incoming env.
def swapPhis : List Phi := [
  { id := 10, preds := [(1, 20)] },
  { id := 20, preds := [(1, 10)] }
]

theorem parallel_phi_swap (a b : BitVec 64) :
    let env0 := Env.set (Env.set Env.empty 10 (.bv64 a)) 20 (.bv64 b)
    match evalPhis (some 1) env0 swapPhis with
    | some env1 => env1 10 = .bv64 b ∧ env1 20 = .bv64 a
    | none => False := by
  simp [swapPhis, evalPhis, collectPhis, evalPhi, applyUpdates, Env.set]

-- 2. NilCheck 4KB guard page: ptr = 8 (< 0x1000) must panic; ptr = 0x1000 must succeed.
theorem nilcheck_guard_panics (m : Mem) :
    evalOp { mem := m } .nilCheck [.bv64 8#64, .mem m] = .panic := by
  simp [evalOp, nilGuardLimit]

theorem nilcheck_at_guard_ok (m : Mem) :
    match evalOp { mem := m } .nilCheck [.bv64 0x1000#64, .mem m] with
    | .ok (.bv64 p) => p = 0x1000#64
    | _ => False := by
  simp [evalOp, nilGuardLimit]

-- 3. Go over-width shift semantics.
theorem go_rsh64_overwidth_neg (m : Mem) :
    match evalOp { mem := m } .rsh64x64 [.bv64 (-1#64), .bv64 64#64] with
    | .ok (.bv64 r) => r = -1#64
    | _ => False := by
  simp [evalOp, goRshS]
  decide

theorem go_rsh64_overwidth_pos (m : Mem) :
    match evalOp { mem := m } .rsh64x64 [.bv64 5#64, .bv64 64#64] with
    | .ok (.bv64 r) => r = 0#64
    | _ => False := by
  simp [evalOp, goRshS]
  decide

theorem go_rsh64u_overwidth (m : Mem) :
    match evalOp { mem := m } .rsh64Ux64 [.bv64 (-1#64), .bv64 64#64] with
    | .ok (.bv64 r) => r = 0#64
    | _ => False := by
  simp [evalOp, goRshU]

theorem go_lsh64_overwidth (m : Mem) :
    match evalOp { mem := m } .lsh64x64 [.bv64 1#64, .bv64 64#64] with
    | .ok (.bv64 r) => r = 0#64
    | _ => False := by
  simp [evalOp, goLsh]
`
	unitPath := filepath.Join(tmpDir, "GoSSATest.lean")
	if err := os.WriteFile(unitPath, []byte(unitLean), 0644); err != nil {
		t.Fatalf("write GoSSATest.lean: %v", err)
	}

	cmd := exec.Command(leanBin, unitPath)
	cmd.Env = append(os.Environ(), "LEAN_PATH="+tmpDir)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("lean check GoSSATest.lean failed: %v\n%s", err, out)
	}
}
