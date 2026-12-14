import FormalDerivativeCollatz.BranchBlock
import FormalDerivativeCollatz.Marked
import FormalDerivativeCollatz.DyadicDivergence

/-! 输入偏导、加一标记与原分支词共用同一条指数表。
所有前缀共用一份实现，等价于全部清分母条件。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem branchBlock_snoc (a : ℕ → ℕ) (i r : ℕ) :
    branchBlock a i (r+1) = branchBlock a i r ++ [a (i+r)] := by
  induction r generalizing i with
  | zero => simp [branchBlock]
  | succ r ih =>
    rw [branchBlock,ih,branchBlock,List.cons_append,show i+1+r=i+(r+1) by omega]

theorem branchBlock_sum_zero (a : ℕ → ℕ) (r : ℕ) :
    (branchBlock a 0 r).sum = ∑ i ∈ range r, a i := by
  induction r with
  | zero => simp [branchBlock]
  | succ r ih => simp [branchBlock_snoc,ih,sum_range_succ]

theorem prefixSlope_eq_marked (a : ℕ → ℕ) (r : ℕ) :
    prefixSlope a r = ((markedForm (branchBlock a 0 r)).c : ℝ) := by
  rw [markedForm_c,branchBlock_length,branchBlock_sum_zero,prefixSlope]
  push_cast
  rfl

private theorem weight_snoc (w : List ℕ) (b : ℕ) :
    weight (w ++ [b]) = 3 * weight w + 2 ^ w.sum := by
  induction w with
  | nil => simp
  | cons t w ih =>
    simp only [List.cons_append,weight_cons,ih,List.length_append,List.length_singleton,
      List.sum_cons,pow_succ,pow_add]
    ring

theorem markedOffset_eq_weight (a : ℕ → ℕ) (r : ℕ) :
    markedOffset a r = weight (branchBlock a 0 r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [markedOffset,ih,branchBlock_snoc,weight_snoc,branchBlock_sum_zero]

theorem commonStart_iff_every_prefix {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) (n : ℕ) :
    CommonStart a n ↔ ∀ r, Realizes (branchBlock a 0 r) n := by
  constructor
  · intro hd
    obtain ⟨x,rfl,h,ho⟩ := (commonStart_iff_orbit ha n).mp hd
    exact fun r => realizes_branchBlock x a h ho 0 r
  · intro hr r
    have hh := iterate_mul_pow_sum _ _ (hr r)
    rw [branchBlock_length,branchBlock_sum_zero,← markedOffset_eq_weight] at hh
    exact ⟨_,hh.symm⟩

end FormalDerivativeCollatz
