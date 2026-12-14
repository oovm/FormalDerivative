import FormalDerivativeCollatz.CompanionVisits
import FormalDerivativeCollatz.OffsetRigidity
import FormalDerivativeCollatz.BranchBlock

/-! Swapping equal-length words keeps the multiplier fixed.
The remaining integral offset detects a genuine change of order. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 900000

theorem swap_weight_append (u v : List ℕ) :
    weight (u ++ v) = 3^v.length * weight u + 2^u.sum * weight v := by
  induction u with
  | nil => simp
  | cons b u ih =>
    rw [List.cons_append,weight_cons,weight_cons,ih,List.length_append,List.sum_cons,
      pow_add,pow_add]
    ring

theorem equal_words_of_swap {u v : List ℕ}
    (hu : ∀ t ∈ u, 0 < t) (hv : ∀ t ∈ v, 0 < t)
    (hl : u.length = v.length) (he : weight (u ++ v) = weight (v ++ u)) :
    u = v := by
  have h₁ : ∀ t ∈ u ++ v, 0 < t := by
    intro t ht
    exact (List.mem_append.mp ht).elim (hu t) (hv t)
  have h₂ : ∀ t ∈ v ++ u, 0 < t := by
    intro t ht
    exact (List.mem_append.mp ht).elim (hv t) (hu t)
  have h := word_of_sum_weight h₁ h₂ (by simp [hl]) (by simp [add_comm]) he
  have ht := congrArg (List.take u.length) h
  rw [List.take_left,hl,List.take_left] at ht
  exact ht

variable {a x : ℕ → ℕ} {c : ℕ → ℝ}

theorem MinusCompanion.block_weight (hc : MinusCompanion a c) (i r : ℕ) :
    (weight (branchBlock a i r) : ℝ) =
      3^r * c i - 2^(branchBlock a i r).sum * c (i+r) := by
  induction r generalizing i with
  | zero => simp [branchBlock]
  | succ r ih =>
    rw [branchBlock,weight_cons,branchBlock_length,List.sum_cons]
    push_cast
    rw [ih,show i+1+r = i+(r+1) by omega,pow_succ 3,pow_add]
    linear_combination (3:ℝ)^r * hc.step i

theorem MinusCompanion.close_block_scale (hc : MinusCompanion a c)
    (ha : ∀ i, 0 < a i) {i r : ℕ} (hr : 0 < r)
    (hd : c i - c (i+r) < 1/3) :
    (2:ℝ)^(branchBlock a i r).sum < 3^r := by
  have hb : (3:ℝ)^r ≤ 3 * (weight (branchBlock a i r) : ℝ) := by
    cases r with
    | zero => omega
    | succ r =>
      rw [branchBlock,weight_cons,branchBlock_length]
      push_cast
      rw [pow_succ']
      have hp : 0 ≤ (2:ℝ)^a i * (weight (branchBlock a (i+1) r) : ℝ) := by positivity
      linarith
  rw [hc.block_weight] at hb
  by_contra! hu
  have hh := mul_le_mul_of_nonneg_right hu (zero_le_one.trans (hc.one_le ha (i+r)))
  have ht := mul_lt_mul_of_pos_left hd (by positivity : (0:ℝ) < 3^r)
  linarith

end FormalDerivativeCollatz
