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

/-! ### 3. Real Stdlib `slices.BinarySearch[go.shape.[]int64,go.shape.int64]` (Unbounded) -/

/-- Element `k` of an `int64` slice starting at `ptr` in memory `mem`. -/
def elemAt (mem : Mem) (ptr : BitVec 64) (k : Nat) : BitVec 64 :=
  load64 mem (ptr + BitVec.ofNat 64 (k * 8))

private theorem bv64_midpoint_toNat {i j : BitVec 64}
    (hi : i.toNat < 2 ^ 63) (hj : j.toNat < 2 ^ 63) :
    (goRshU (i + j) 1#64).toNat = (i.toNat + j.toNat) / 2 := by
  simp only [goRshU]
  have h1 : ¬ ((1#64).toNat ≥ 64) := by decide
  rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add]
  have hsum : i.toNat + j.toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hsum]
  simp [Nat.shiftRight_eq_div_pow]

private theorem bv64_ult_of_toNat_lt {a b : BitVec 64} (h : a.toNat < b.toNat) :
    BitVec.ult a b = true := by
  rw [BitVec.ult_iff_toNat_lt]
  exact h

private theorem bv64_sle_slt_trans {a b c : BitVec 64}
    (h1 : BitVec.sle a b = true) (h2 : BitVec.slt b c = true) :
    BitVec.slt a c = true := by
  rw [BitVec.sle_iff_toInt_le] at h1
  rw [BitVec.slt_iff_toInt_lt] at h2 ⊢
  omega

private theorem bv64_slt_sle_trans {a b c : BitVec 64}
    (h1 : BitVec.slt a b = true) (h2 : BitVec.sle b c = true) :
    BitVec.slt a c = true := by
  rw [BitVec.slt_iff_toInt_lt] at h1 ⊢
  rw [BitVec.sle_iff_toInt_le] at h2
  omega

private theorem bv64_sle_trans {a b c : BitVec 64}
    (h1 : BitVec.sle a b = true) (h2 : BitVec.sle b c = true) :
    BitVec.sle a c = true := by
  rw [BitVec.sle_iff_toInt_le] at h1 h2 ⊢
  omega

private theorem bv64_sle_of_slt_false {a b : BitVec 64}
    (h : BitVec.slt a b = false) :
    BitVec.sle b a = true := by
  rw [BitVec.sle_iff_toInt_le]
  have : ¬ (a.toInt < b.toInt) := by
    intro hlt
    rw [← BitVec.slt_iff_toInt_lt] at hlt
    rw [hlt] at h
    cases h
  omega

private theorem bv64_slt_of_sle_ne {a b : BitVec 64}
    (hle : BitVec.sle a b = true) (hne : (b == a) = false) :
    BitVec.slt a b = true := by
  rw [BitVec.sle_iff_toInt_le] at hle
  rw [BitVec.slt_iff_toInt_lt]
  have hne' : b ≠ a := by
    intro heq
    subst heq
    simp at hne
  have hint : b.toInt ≠ a.toInt := by
    intro heq
    exact hne' (BitVec.eq_of_toInt_eq heq)
  omega

/-- Post-loop execution of `fn_BinarySearch` starting at block `b5` once `i = j`. -/
private theorem binarySearch_exit
    (mem : Mem) (ptr n target : BitVec 64) (inp : Inputs)
    (hn : n.toNat < 2 ^ 63)
    (hsorted : ∀ a b : Nat, a ≤ b → b < n.toNat →
      BitVec.sle (elemAt mem ptr a) (elemAt mem ptr b) = true)
    (fuel : Nat) (i : BitVec 64) (env : Env)
    (hfuel : fuel ≥ 6)
    (hi_le_n : i.toNat ≤ n.toNat)
    (hlo : ∀ k : Nat, k < i.toNat → BitVec.slt (elemAt mem ptr k) target = true)
    (hhi : ∀ k : Nat, i.toNat ≤ k → k < n.toNat → BitVec.sle target (elemAt mem ptr k) = true)
    (e1 : env 1 = .mem mem)
    (e11 : env 11 = .bv64 target)
    (e15 : env 15 = .bv64 i)
    (e113 : env 113 = .bv64 ptr)
    (e115 : env 115 = .bv64 n)
    (e116 : env 116 = .bool false) :
    ∃ found : Bool,
      exec fn_BinarySearch inp fuel 5 (some 2) env = .returned [.bv64 i, .bool found] mem ∧
      (found = true → i.toNat < n.toNat ∧ elemAt mem ptr i.toNat = target ∧
        (∀ k : Nat, k < i.toNat → BitVec.slt (elemAt mem ptr k) target = true)) ∧
      (found = false → i.toNat ≤ n.toNat ∧
        (∀ k : Nat, k < i.toNat → BitVec.slt (elemAt mem ptr k) target = true) ∧
        (∀ k : Nat, i.toNat ≤ k → k < n.toNat → BitVec.slt target (elemAt mem ptr k) = true)) := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 6 := ⟨fuel - 6, by omega⟩
  by_cases hilt : i.toNat < n.toNat
  · -- i < n: take b5 -> b19 -> b20
    have hlt_bv : BitVec.slt i n = true := bv64_slt_of_toNat_lt (by omega) hn hilt
    have hib : BitVec.ult i n = true := bv64_ult_of_toNat_lt hilt
    -- Step b5 -> b19
    have hb5 : exec fn_BinarySearch inp (f' + 6) 5 (some 2) env =
        exec fn_BinarySearch inp (f' + 5) 19 (some 5) (Env.set env 75 (.bool true)) := by
      rw [exec_if_true_step (blk := _) (by rfl) (by rfl)
          (by simp [evalInstrs, evalOp, e15, e115]; rfl) (by rfl)
          (by simp [Env.set, hlt_bv])]
      simp [hlt_bv]
    -- Step b19 -> b20
    have hb19 : exec fn_BinarySearch inp (f' + 5) 19 (some 5) (Env.set env 75 (.bool true)) =
        exec fn_BinarySearch inp (f' + 4) 20 (some 19)
          (Env.set (Env.set env 75 (.bool true)) 79 (.bool true)) := by
      rw [exec_if_true_step (blk := _) (by rfl) (by rfl)
          (by simp [evalInstrs, evalOp, Env.set, e15, e115]; rfl) (by rfl)
          (by simp [Env.set, hib])]
      simp [hib]
    let xi := load64 mem (ptr + goLsh i 3#64)
    have hxi_def : xi = load64 mem (ptr + goLsh i 3#64) := rfl
    have hxi_eq : xi = elemAt mem ptr i.toNat := by
      rw [hxi_def, bv64_shiftLeft_3 i]; rfl
    cases heq : (xi == target) with
    | true =>
      refine ⟨true, ?_, ?_, by intro h; cases h⟩
      · rw [hb5, hb19]
        -- Step b20 -> b22
        rw [exec_if_true_step (blk := _) (by rfl) (by rfl)
            (by simp [evalInstrs, evalOp, Env.set, e1, e11, e15, e113]; rfl) (by rfl)
            (by simp [Env.set, ← hxi_def, heq])]
        -- Step b22 -> b18
        rw [exec_plain_step (blk := _) (by rfl) (by rfl) (by rfl) (by rfl)]
        -- Step b18 -> ret
        rw [exec_ret_tuple_step (blk := _) (vs := [.bv64 i, .bool true]) (m := mem) (by rfl)
            (by simp [evalPhis, collectPhis, evalPhi, applyUpdates, Env.set, ← hxi_def, heq]; rfl)
            (by simp [evalInstrs, evalOp, Env.set, e1, e15]; rfl)
            (by rfl)
            (by simp [Env.set])]
      · intro _
        refine ⟨hilt, ?_, hlo⟩
        rw [← hxi_eq]
        exact beq_iff_eq.mp heq
    | false =>
      refine ⟨false, ?_, (by intro h; cases h), ?_⟩
      · rw [hb5, hb19]
        -- Step b20 -> b27
        rw [exec_if_false_step (blk := _) (by rfl) (by rfl)
            (by simp [evalInstrs, evalOp, Env.set, e1, e11, e15, e113]; rfl) (by rfl)
            (by simp [Env.set, ← hxi_def, heq])]
        -- Step b27 -> b22
        rw [exec_plain_step (blk := _) (by rfl) (by rfl)
            (by simp [evalInstrs, evalOp]; rfl) (by rfl)]
        -- Step b22 -> b18
        rw [exec_plain_step (blk := _) (by rfl) (by rfl) (by rfl) (by rfl)]
        -- Step b18 -> ret
        rw [exec_ret_tuple_step (blk := _) (vs := [.bv64 i, .bool false]) (m := mem) (by rfl)
            (by simp [evalPhis, collectPhis, evalPhi, applyUpdates, Env.set, ← hxi_def, heq]; rfl)
            (by simp [evalInstrs, evalOp, Env.set, e1, e15]; rfl)
            (by rfl)
            (by simp [Env.set])]
      · intro _
        refine ⟨hi_le_n, hlo, ?_⟩
        intro k hk_ge hk_lt
        have hti_le : BitVec.sle target (elemAt mem ptr i.toNat) = true := hhi i.toNat (by omega) hilt
        have hti_lt : BitVec.slt target (elemAt mem ptr i.toNat) = true :=
          bv64_slt_of_sle_ne hti_le (by rw [← hxi_eq]; exact heq)
        exact bv64_slt_sle_trans hti_lt (hsorted i.toNat k hk_ge hk_lt)
  · -- i == n: take b5 -> b18
    have hi_eq : i = n := BitVec.eq_of_toNat_eq (by omega)
    subst hi_eq
    refine ⟨false, ?_, (by intro h; cases h), ?_⟩
    · rw [exec_if_false_step (blk := _) (by rfl) (by rfl)
          (by simp [evalInstrs, evalOp, e15, e115]; rfl) (by rfl)
          (by simp [Env.set, bv64_slt_false_of_eq])]
      rw [exec_ret_tuple_step (blk := _) (vs := [.bv64 i, .bool false]) (m := mem) (by rfl)
          (by simp [evalPhis, collectPhis, evalPhi, applyUpdates, Env.set, e116]; rfl)
          (by simp [evalInstrs, evalOp, Env.set, e1, e15]; rfl)
          (by rfl)
          (by simp [Env.set])]
    · intro _
      refine ⟨hi_le_n, hlo, ?_⟩
      intro k hk_ge hk_lt
      omega

/-- Loop invariant proof for `fn_BinarySearch` by strong induction on `d = j.toNat - i.toNat`. -/
private theorem binarySearch_loop
    (mem : Mem) (dict ptr n target : BitVec 64) (inp : Inputs)
    (hn : n.toNat < 2 ^ 63)
    (hdict : (load64 mem dict).toNat ≥ nilGuardLimit)
    (hsorted : ∀ a b : Nat, a ≤ b → b < n.toNat →
      BitVec.sle (elemAt mem ptr a) (elemAt mem ptr b) = true) :
    ∀ (d : Nat) (fuel : Nat) (i j : BitVec 64) (prev : Option Nat) (env : Env),
      i.toNat ≤ j.toNat →
      j.toNat ≤ n.toNat →
      j.toNat - i.toNat = d →
      fuel ≥ 5 * d + 7 →
      (∀ k : Nat, k < i.toNat → BitVec.slt (elemAt mem ptr k) target = true) →
      (∀ k : Nat, j.toNat ≤ k → k < n.toNat → BitVec.sle target (elemAt mem ptr k) = true) →
      env 1 = .mem mem →
      env 9 = .bv64 dict →
      env 11 = .bv64 target →
      env 22 = .bv64 1#64 →
      env 70 = .bv64 1#64 →
      env 113 = .bv64 ptr →
      env 115 = .bv64 n →
      env 116 = .bool false →
      ((prev = some 1 ∧ env 12 = .bv64 i ∧ env 115 = .bv64 j) ∨
       (prev = some 4 ∧ env 154 = .bv64 i ∧ env 151 = .bv64 j)) →
      ∃ (idx : BitVec 64) (found : Bool),
        exec fn_BinarySearch inp fuel 2 prev env = .returned [.bv64 idx, .bool found] mem ∧
        (found = true → idx.toNat < n.toNat ∧ elemAt mem ptr idx.toNat = target ∧
          (∀ k : Nat, k < idx.toNat → BitVec.slt (elemAt mem ptr k) target = true)) ∧
        (found = false → idx.toNat ≤ n.toNat ∧
          (∀ k : Nat, k < idx.toNat → BitVec.slt (elemAt mem ptr k) target = true) ∧
          (∀ k : Nat, idx.toNat ≤ k → k < n.toNat → BitVec.slt target (elemAt mem ptr k) = true)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro fuel i j prev env hi_le_j hj_le_n hd hfuel hlo hhi
          e1 e9 e11 e22 e70 e113 e115 e116 hprev
    have hphis : evalPhis prev env
        [{ id := 15, preds := [(1, 12), (4, 154)] }, { id := 16, preds := [(1, 115), (4, 151)] }] =
        some (Env.set (Env.set env 15 (.bv64 i)) 16 (.bv64 j)) := by
      rcases hprev with ⟨rfl, h12, h115'⟩ | ⟨rfl, h154, h151⟩
      · simp [evalPhis, collectPhis, evalPhi, applyUpdates, h12, h115']
      · simp [evalPhis, collectPhis, evalPhi, applyUpdates, h154, h151]
    by_cases hdone : d = 0
    · -- Base case: i = j, exit loop via b5
      have hij : i = j := BitVec.eq_of_toNat_eq (by omega)
      subst hij
      obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 7 := ⟨fuel - 7, by omega⟩
      have hb2 : exec fn_BinarySearch inp (f' + 7) 2 prev env =
          exec fn_BinarySearch inp (f' + 6) 5 (some 2)
            (Env.set (Env.set (Env.set env 15 (.bv64 i)) 16 (.bv64 i)) 17 (.bool false)) := by
        rw [exec_if_false_step (blk := _) (by rfl) hphis
            (by simp [evalInstrs, evalOp, Env.set]; rfl) (by rfl)
            (by simp [Env.set, bv64_slt_false_of_eq])]
        simp [bv64_slt_false_of_eq]
      obtain ⟨found, hexec, htrue, hfalse⟩ :=
        binarySearch_exit mem ptr n target inp hn hsorted (f' + 6) i
          (Env.set (Env.set (Env.set env 15 (.bv64 i)) 16 (.bv64 i)) 17 (.bool false))
          (by omega) hj_le_n hlo hhi
          (by simp [Env.set, e1])
          (by simp [Env.set, e11])
          (by simp [Env.set])
          (by simp [Env.set, e113])
          (by simp [Env.set, e115])
          (by simp [Env.set, e116])
      exact ⟨i, found, by rw [hb2]; exact hexec, htrue, hfalse⟩
    · -- Inductive step: i < j
      have hilt_j : i.toNat < j.toNat := by omega
      have hlt_bv : BitVec.slt i j = true := bv64_slt_of_toNat_lt (by omega) (by omega) hilt_j
      obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 5 := ⟨fuel - 5, by omega⟩
      let h : BitVec 64 := goRshU (i + j) 1#64
      have hh_def : h = goRshU (i + j) 1#64 := rfl
      have hh_toNat : h.toNat = (i.toNat + j.toNat) / 2 :=
        bv64_midpoint_toNat (by omega) (by omega)
      have hh_ge_i : i.toNat ≤ h.toNat := by omega
      have hh_lt_j : h.toNat < j.toNat := by omega
      have hh_lt_n : h.toNat < n.toNat := by omega
      have hib : BitVec.ult h n = true := bv64_ult_of_toNat_lt hh_lt_n
      have hdict0 : ¬ ((load64 mem dict).toNat < nilGuardLimit) := by omega
      -- Step b2 -> b3
      have hb2 : exec fn_BinarySearch inp (f' + 5) 2 prev env =
          exec fn_BinarySearch inp (f' + 4) 3 (some 2)
            (Env.set (Env.set (Env.set env 15 (.bv64 i)) 16 (.bv64 j)) 17 (.bool true)) := by
        rw [exec_if_true_step (blk := _) (by rfl) hphis
            (by simp [evalInstrs, evalOp, Env.set]; rfl) (by rfl)
            (by simp [Env.set, hlt_bv])]
        simp [hlt_bv]
      -- Step b3 -> b14
      let env_b3 : Env :=
        Env.set (Env.set (Env.set (Env.set (Env.set (Env.set
          (Env.set (Env.set (Env.set env 15 (.bv64 i)) 16 (.bv64 j)) 17 (.bool true))
          20 (.bv64 (i + j)))
          23 (.bv64 h))
          29 (.bv64 dict))
          30 (.bv64 (load64 mem dict)))
          31 (.bv64 (load64 mem dict)))
          34 (.bool true)
      have henv_b3_def : env_b3 =
        Env.set (Env.set (Env.set (Env.set (Env.set (Env.set
          (Env.set (Env.set (Env.set env 15 (.bv64 i)) 16 (.bv64 j)) 17 (.bool true))
          20 (.bv64 (i + j)))
          23 (.bv64 h))
          29 (.bv64 dict))
          30 (.bv64 (load64 mem dict)))
          31 (.bv64 (load64 mem dict)))
          34 (.bool true) := rfl
      have hb3 : exec fn_BinarySearch inp (f' + 4) 3 (some 2)
            (Env.set (Env.set (Env.set env 15 (.bv64 i)) 16 (.bv64 j)) 17 (.bool true)) =
          exec fn_BinarySearch inp (f' + 3) 14 (some 3) env_b3 := by
        rw [exec_if_true_step (blk := _) (by rfl) (by rfl)
            (by simp [evalInstrs, evalOp, Env.set, e1, e9, e22, e115]; rfl) (by rfl)
            (by simp [Env.set, ← hh_def, hib])]
        simp [henv_b3_def, ← hh_def, hib]
      let xh := load64 mem (ptr + goLsh h 3#64)
      have hxh_def : xh = load64 mem (ptr + goLsh h 3#64) := rfl
      have hxh_eq : xh = elemAt mem ptr h.toNat := by
        rw [hxh_def, bv64_shiftLeft_3 h]; rfl
      cases hcmp : BitVec.slt xh target with
      | true =>
        -- Branch b14 -> b16 -> b4 -> b2 with i' = 1 + h, j' = j
        have hi'_toNat : (1#64 + h).toNat = h.toNat + 1 := by
          simp [BitVec.toNat_add]
          omega
        let env_b4_t : Env :=
          Env.set (Env.set
            (Env.set
              (Env.set (Env.set (Env.set (Env.set (Env.set (Env.set (Env.set (Env.set env_b3
                97 (.bv64 3#64))
                112 (.bv64 (goLsh h 3#64)))
                38 (.bv64 (ptr + goLsh h 3#64)))
                42 .unit)
                44 (.bv64 (load64 mem dict)))
                49 .unit)
                40 (.bv64 xh))
                66 (.bool true))
              71 (.bv64 (1#64 + h)))
            151 (.bv64 j))
            154 (.bv64 (1#64 + h))
        have hstep14 : exec fn_BinarySearch inp (f' + 3) 14 (some 3) env_b3 =
            exec fn_BinarySearch inp f' 2 (some 4) env_b4_t := by
          -- b14 -> b16
          rw [exec_if_true_step (blk := _) (by rfl) (by rfl)
              (by simp [evalInstrs, evalOp, Env.set, henv_b3_def, e1, e11, e113, hdict0]; rfl)
              (by rfl)
              (by simp [Env.set, ← hxh_def, hcmp])]
          -- b16 -> b4
          rw [exec_plain_step (blk := _) (by rfl) (by rfl)
              (by simp [evalInstrs, evalOp, Env.set, e70]; rfl) (by rfl)]
          -- b4 -> b2
          rw [exec_plain_step (blk := _) (by rfl)
              (by simp [evalPhis, collectPhis, evalPhi, applyUpdates, Env.set]; rfl)
              (by rfl) (by rfl)]
          simp [env_b4_t, henv_b3_def, ← hxh_def, hcmp]
        have hlo' : ∀ k : Nat, k < (1#64 + h).toNat → BitVec.slt (elemAt mem ptr k) target = true := by
          intro k hk
          have hk_le_h : k ≤ h.toNat := by omega
          exact bv64_sle_slt_trans (hsorted k h.toNat hk_le_h hh_lt_n) (by rw [← hxh_eq]; exact hcmp)
        have hrec := ih (j.toNat - (1#64 + h).toNat) (by omega) f' (1#64 + h) j (some 4) env_b4_t
          (by omega) hj_le_n rfl (by omega) hlo' hhi
          (by simp [env_b4_t, Env.set, henv_b3_def, e1])
          (by simp [env_b4_t, Env.set, henv_b3_def, e9])
          (by simp [env_b4_t, Env.set, henv_b3_def, e11])
          (by simp [env_b4_t, Env.set, henv_b3_def, e22])
          (by simp [env_b4_t, Env.set, henv_b3_def, e70])
          (by simp [env_b4_t, Env.set, henv_b3_def, e113])
          (by simp [env_b4_t, Env.set, henv_b3_def, e115])
          (by simp [env_b4_t, Env.set, henv_b3_def, e116])
          (Or.inr ⟨rfl, by simp [env_b4_t], by simp [env_b4_t, Env.set]⟩)
        rw [hb2, hb3, hstep14]
        exact hrec
      | false =>
        -- Branch b14 -> b17 -> b4 -> b2 with i' = i, j' = h
        let env_b4_f : Env :=
          Env.set (Env.set
            (Env.set (Env.set (Env.set (Env.set (Env.set (Env.set (Env.set (Env.set env_b3
              97 (.bv64 3#64))
              112 (.bv64 (goLsh h 3#64)))
              38 (.bv64 (ptr + goLsh h 3#64)))
              42 .unit)
              44 (.bv64 (load64 mem dict)))
              49 .unit)
              40 (.bv64 xh))
              66 (.bool false))
            151 (.bv64 h))
            154 (.bv64 i)
        have hstep14 : exec fn_BinarySearch inp (f' + 3) 14 (some 3) env_b3 =
            exec fn_BinarySearch inp f' 2 (some 4) env_b4_f := by
          -- b14 -> b17
          rw [exec_if_false_step (blk := _) (by rfl) (by rfl)
              (by simp [evalInstrs, evalOp, Env.set, henv_b3_def, e1, e11, e113, hdict0]; rfl)
              (by rfl)
              (by simp [Env.set, ← hxh_def, hcmp])]
          -- b17 -> b4
          rw [exec_plain_step (blk := _) (by rfl) (by rfl) (by rfl) (by rfl)]
          -- b4 -> b2
          rw [exec_plain_step (blk := _) (by rfl)
              (by simp [evalPhis, collectPhis, evalPhi, applyUpdates, Env.set]; rfl)
              (by rfl) (by rfl)]
          simp [env_b4_f, henv_b3_def, ← hxh_def, hcmp]
        have hhi' : ∀ k : Nat, h.toNat ≤ k → k < n.toNat → BitVec.sle target (elemAt mem ptr k) = true := by
          intro k hk_ge hk_lt
          have ht_le_xh : BitVec.sle target (elemAt mem ptr h.toNat) = true := by
            rw [← hxh_eq]
            exact bv64_sle_of_slt_false hcmp
          exact bv64_sle_trans ht_le_xh (hsorted h.toNat k hk_ge hk_lt)
        have hrec := ih (h.toNat - i.toNat) (by omega) f' i h (some 4) env_b4_f
          hh_ge_i (by omega) rfl (by omega) hlo hhi'
          (by simp [env_b4_f, Env.set, henv_b3_def, e1])
          (by simp [env_b4_f, Env.set, henv_b3_def, e9])
          (by simp [env_b4_f, Env.set, henv_b3_def, e11])
          (by simp [env_b4_f, Env.set, henv_b3_def, e22])
          (by simp [env_b4_f, Env.set, henv_b3_def, e70])
          (by simp [env_b4_f, Env.set, henv_b3_def, e113])
          (by simp [env_b4_f, Env.set, henv_b3_def, e115])
          (by simp [env_b4_f, Env.set, henv_b3_def, e116])
          (Or.inr ⟨rfl, by simp [env_b4_f], by simp [env_b4_f, Env.set]⟩)
        rw [hb2, hb3, hstep14]
        exact hrec

/-- Unbounded correctness, termination, and panic-freedom of Go's real stdlib
    `slices.BinarySearch[go.shape.[]int64,go.shape.int64]` over arbitrary sorted 64-bit slices. -/
theorem binarySearch_spec (mem : Mem) (dict ptr n cap target : BitVec 64)
    (hn : BitVec.sle 0#64 n = true)
    (hdict : (load64 mem dict).toNat ≥ nilGuardLimit)
    (hsorted : ∀ a b : Nat, a ≤ b → b < n.toNat →
      BitVec.sle (elemAt mem ptr a) (elemAt mem ptr b) = true) :
    let inp : Inputs := {
      mem := mem,
      regs := fun
        | 0 => .bv64 dict
        | 1 => .bv64 ptr
        | 2 => .bv64 n
        | 3 => .bv64 cap
        | 4 => .bv64 target
        | _ => .unit
    }
    ∃ (idx : BitVec 64) (found : Bool),
      execFromEntry fn_BinarySearch inp (5 * n.toNat + 8) =
        .returned [.bv64 idx, .bool found] mem ∧
      (found = true → idx.toNat < n.toNat ∧ elemAt mem ptr idx.toNat = target ∧
        (∀ k : Nat, k < idx.toNat → BitVec.slt (elemAt mem ptr k) target = true)) ∧
      (found = false → idx.toNat ≤ n.toNat ∧
        (∀ k : Nat, k < idx.toNat → BitVec.slt (elemAt mem ptr k) target = true) ∧
        (∀ k : Nat, idx.toNat ≤ k → k < n.toNat → BitVec.slt target (elemAt mem ptr k) = true)) := by
  intro inp
  have hn_lt : n.toNat < 2 ^ 63 := bv64_nonneg_toNat_lt hn
  unfold execFromEntry
  rw [show fn_BinarySearch.entry = 1 from rfl]
  rw [exec_plain_step (blk := _) (by rfl) (by rfl)
      (by simp [evalInstrs, evalOp, inp]; rfl) (by rfl)]
  exact binarySearch_loop mem dict ptr n target inp hn_lt hdict hsorted
    n.toNat (5 * n.toNat + 7) 0#64 n (some 1) _
    (by simp) (by omega) (by simp) (by omega)
    (by intro k hk; simp at hk)
    (by intro k hk1 hk2; omega)
    (by simp [Env.set])
    (by simp [Env.set])
    (by simp [Env.set])
    (by simp [Env.set])
    (by simp [Env.set])
    (by simp [Env.set])
    (by simp [Env.set])
    (by simp [Env.set])
    (Or.inl ⟨rfl, by simp [Env.set], by simp [Env.set]⟩)

end Proofs

#print axioms Proofs.clamp_spec
#print axioms Proofs.sumSlice_spec
#print axioms Proofs.binarySearch_spec
