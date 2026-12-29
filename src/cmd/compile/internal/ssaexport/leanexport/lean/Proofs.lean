/-
  Proofs.lean: Machine-checked unbounded inductive proofs over freshly exported
  Go Generic SSA functions in Generated.lean.
  Zero `sorry`s, zero custom axioms (pure Lean 4 stdlib only).
-/
import GoSSA
import Generated

open GoSSA

namespace Proofs

/-! ### 1. Clamp(x, lo, hi int32) int32 -/

theorem clamp_spec (mem : Mem) (x lo hi : BitVec 32)
    (hlo_hi : BitVec.sle lo hi = true) :
    let inp : Inputs := {
      mem := mem,
      regs := fun
        | 0 => .bv32 x
        | 1 => .bv32 lo
        | 2 => .bv32 hi
        | _ => .unit
    }
    ∃ r : BitVec 32,
      execFromEntry fn_Clamp inp 4 = .returned [.bv32 r] mem ∧
      BitVec.sle lo r = true ∧ BitVec.sle r hi = true := by
  intro inp
  cases h1 : BitVec.slt x lo with
  | true =>
    refine ⟨lo, ?_, ?_, hlo_hi⟩
    · simp [execFromEntry, fn_Clamp, exec, findBlock, evalPhis, evalInstrs, evalOp,
            inp, Env.set, h1]
    · simp [BitVec.sle_iff_toInt_le]
  | false =>
    cases h2 : BitVec.slt hi x with
    | true =>
      refine ⟨hi, ?_, hlo_hi, ?_⟩
      · simp [execFromEntry, fn_Clamp, exec, findBlock, evalPhis, evalInstrs, evalOp,
              inp, Env.set, h1, h2]
      · simp [BitVec.sle_iff_toInt_le]
    | false =>
      refine ⟨x, ?_, ?_, ?_⟩
      · simp [execFromEntry, fn_Clamp, exec, findBlock, evalPhis, evalInstrs, evalOp,
              inp, Env.set, h1, h2]
      · rw [BitVec.sle_iff_toInt_le]
        have : ¬ (x.toInt < lo.toInt) := by
          intro h; rw [← BitVec.slt_iff_toInt_lt] at h; rw [h] at h1; cases h1
        omega
      · rw [BitVec.sle_iff_toInt_le]
        have : ¬ (hi.toInt < x.toInt) := by
          intro h; rw [← BitVec.slt_iff_toInt_lt] at h; rw [h] at h2; cases h2
        omega

/-! ### 2. SumSlice(xs []int64) int64 (Unbounded over arbitrary 64-bit len) -/

/-- Recursive specification of the 64-bit wrapping sum of `count` int64 elements
    starting at index `start` in slice `ptr`. -/
def specSumRange (mem : Mem) (ptr : BitVec 64) (start : Nat) : Nat → BitVec 64
  | 0 => 0#64
  | k + 1 => load64 mem (ptr + BitVec.ofNat 64 (start * 8)) + specSumRange mem ptr (start + 1) k

def specSum (mem : Mem) (ptr : BitVec 64) (n : Nat) : BitVec 64 :=
  specSumRange mem ptr 0 n

private theorem bv64_shiftLeft_3 (i : BitVec 64) :
    goLsh i 3#64 = BitVec.ofNat 64 (i.toNat * 8) := by
  simp only [goLsh]
  have h3 : ¬ ((3#64).toNat ≥ 64) := by decide
  rw [ite_eq_right_iff.mpr (fun h => absurd h h3)]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

private theorem bv64_slt_of_toNat_lt {a b : BitVec 64}
    (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) (hlt : a.toNat < b.toNat) :
    BitVec.slt a b = true := by
  rw [BitVec.slt_iff_toInt_lt]
  have hai : a.toInt = (a.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hbi : b.toInt = (b.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  omega

private theorem bv64_slt_false_of_eq (a : BitVec 64) :
    BitVec.slt a a = false := by
  cases h : BitVec.slt a a with
  | false => rfl
  | true =>
    rw [BitVec.slt_iff_toInt_lt] at h
    omega

private theorem bv64_nonneg_toNat_lt {n : BitVec 64} (hn : BitVec.sle 0#64 n = true) :
    n.toNat < 2 ^ 63 := by
  rw [BitVec.sle_iff_toInt_le] at hn
  have h0 : (0#64).toInt = 0 := by decide
  rw [h0, BitVec.toInt_eq_toNat_cond] at hn
  split at hn <;> omega

private theorem sumSlice_loop
    (mem : Mem) (ptr n : BitVec 64) (inp : Inputs)
    (hn : n.toNat < 2 ^ 63) :
    ∀ (k : Nat) (fuel : Nat) (i sum : BitVec 64) (prev : Option Nat) (env : Env),
      i.toNat ≤ n.toNat →
      n.toNat - i.toNat = k →
      fuel ≥ 2 * k + 2 →
      env 1 = .mem mem →
      env 28 = .bv64 ptr →
      env 25 = .bv64 n →
      env 26 = .bv64 1#64 →
      ((prev = some 1 ∧ env 8 = .bv64 i ∧ env 7 = .bv64 sum) ∨
       (prev = some 4 ∧ env 27 = .bv64 i ∧ env 24 = .bv64 sum)) →
      exec fn_SumSlice inp fuel 2 prev env =
        .returned [.bv64 (sum + specSumRange mem ptr i.toNat k)] mem := by
  intro k
  induction k with
  | zero =>
    intro fuel i sum prev env hi_le hk hfuel h1 h28 h25 h26 hprev
    have hi_eq : i = n := BitVec.eq_of_toNat_eq (by omega)
    subst hi_eq
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 2 := ⟨fuel - 2, by omega⟩
    have hphis : evalPhis prev env
        [{ id := 11, preds := [(1, 8), (4, 27)] }, { id := 32, preds := [(1, 7), (4, 24)] }] =
        some (Env.set (Env.set env 11 (.bv64 i)) 32 (.bv64 sum)) := by
      rcases hprev with ⟨rfl, h8, h7⟩ | ⟨rfl, h27, h24⟩
      · simp [evalPhis, collectPhis, evalPhi, applyUpdates, h8, h7]
      · simp [evalPhis, collectPhis, evalPhi, applyUpdates, h27, h24]
    rw [exec_if_false_step (blk := _) (by rfl) hphis
        (by simp [evalInstrs, evalOp, Env.set, h25]; rfl) (by rfl)
        (by simp [Env.set, bv64_slt_false_of_eq])]
    rw [exec_ret_tuple_step (blk := _) (vs := [.bv64 sum]) (m := mem) (by rfl) (by rfl)
        (by simp [evalInstrs, evalOp, Env.set, h1]; rfl) (by rfl)
        (by simp [Env.set])]
    simp [specSumRange]
  | succ k ih =>
    intro fuel i sum prev env hi_le hk hfuel h1 h28 h25 h26 hprev
    have hi_lt : i.toNat < n.toNat := by omega
    have hlt : BitVec.slt i n = true := bv64_slt_of_toNat_lt (by omega) hn hi_lt
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 2 := ⟨fuel - 2, by omega⟩
    have hi1_toNat : (i + 1#64).toNat = i.toNat + 1 := by
      simp [BitVec.toNat_add]
      omega
    have hphis : evalPhis prev env
        [{ id := 11, preds := [(1, 8), (4, 27)] }, { id := 32, preds := [(1, 7), (4, 24)] }] =
        some (Env.set (Env.set env 11 (.bv64 i)) 32 (.bv64 sum)) := by
      rcases hprev with ⟨rfl, h8, h7⟩ | ⟨rfl, h27, h24⟩
      · simp [evalPhis, collectPhis, evalPhi, applyUpdates, h8, h7]
      · simp [evalPhis, collectPhis, evalPhi, applyUpdates, h27, h24]
    -- Step b2 -> b4
    rw [exec_if_true_step (blk := _) (by rfl) hphis
        (by simp [evalInstrs, evalOp, Env.set, h25]; rfl) (by rfl)
        (by simp [Env.set, hlt])]
    -- Step b4 -> b2
    rw [exec_plain_step (blk := _) (by rfl) (by rfl)
        (by simp [evalInstrs, evalOp, Env.set, h1, h28, h26]; rfl) (by rfl)]
    -- Apply IH at b2
    rw [ih f' (i + 1#64) (sum + load64 mem (ptr + goLsh i 3#64)) (some 4) _
        (by omega) (by omega) (by omega)
        (by simp [Env.set, h1])
        (by simp [Env.set, h28])
        (by simp [Env.set, h25])
        (by simp [Env.set, h26])
        (Or.inr ⟨rfl, by simp [Env.set], by simp [Env.set]⟩)]
    rw [bv64_shiftLeft_3 i, hi1_toNat]
    simp only [specSumRange, BitVec.add_assoc]

/-- Unbounded correctness & panic-freedom of `SumSlice` for all non-negative 64-bit slice lengths. -/
theorem sumSlice_spec (mem : Mem) (ptr n cap : BitVec 64)
    (hn : BitVec.sle 0#64 n = true) :
    let inp : Inputs := {
      mem := mem,
      regs := fun
        | 0 => .bv64 ptr
        | 1 => .bv64 n
        | 2 => .bv64 cap
        | _ => .unit
    }
    execFromEntry fn_SumSlice inp (2 * n.toNat + 3) =
      .returned [.bv64 (specSum mem ptr n.toNat)] mem := by
  intro inp
  have hn_lt : n.toNat < 2 ^ 63 := bv64_nonneg_toNat_lt hn
  unfold execFromEntry
  rw [show fn_SumSlice.entry = 1 from rfl]
  rw [exec_plain_step (blk := _) (by rfl) (by rfl)
      (by simp [evalInstrs, evalOp, inp]; rfl) (by rfl)]
  rw [sumSlice_loop mem ptr n inp hn_lt n.toNat (2 * n.toNat + 2) 0#64 0#64 (some 1) _
      (by simp) (by simp) (by omega)
      (by simp [Env.set]) (by simp [Env.set]) (by simp [Env.set]) (by simp [Env.set])
      (Or.inl ⟨rfl, by simp [Env.set], by simp [Env.set]⟩)]
  simp [specSum]

end Proofs

#print axioms Proofs.clamp_spec
#print axioms Proofs.sumSlice_spec
