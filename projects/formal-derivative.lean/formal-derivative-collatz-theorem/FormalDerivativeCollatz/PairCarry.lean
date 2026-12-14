import FormalDerivativeCollatz.PairOrbitOrder

/-! 总重八是第一次可能进位的情形。原来严格的大小关系仍能向前传递；
发生等号时向后唯一，向前首次分开则必须取到余项的两个极端。 -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {y c d : ℕ → ℕ} {n k l : ℕ}

theorem PairSteps.strict_forward (hy : PairSteps y) (hc : (∑ i ∈ range n, c i) ≤ 8)
    (hlt : shiftedTotal y c n k < shiftedTotal y d n k) (hkl : k ≤ l) :
    shiftedTotal y c n l < shiftedTotal y d n l := by
  induction l, hkl using Nat.le_induction with
  | base => exact hlt
  | succ l _ ih =>
    have := (hy.total_step c n l).2
    have := (hy.total_step d n l).1
    omega

theorem PairSteps.equal_backward (hy : PairSteps y)
    (hc : (∑ i ∈ range n, c i) ≤ 8) (hd : (∑ i ∈ range n, d i) ≤ 8)
    (he : shiftedTotal y c n l = shiftedTotal y d n l) (hkl : k ≤ l) :
    shiftedTotal y c n k = shiftedTotal y d n k := by
  rcases lt_trichotomy (shiftedTotal y c n k) (shiftedTotal y d n k) with ht|ht|ht
  · exact ((hy.strict_forward hc ht hkl).ne he).elim
  · exact ht
  · exact ((hy.strict_forward hd ht hkl).ne he.symm).elim

/-- 平局分开只可能由较大后继一侧的八个余项同时为一造成。 -/
theorem PairSteps.split_extremes (hy : PairSteps y) (hd : (∑ i ∈ range n, d i) ≤ 8)
    (he : shiftedTotal y c n k = shiftedTotal y d n k)
    (hl : shiftedTotal y c n (k+1) < shiftedTotal y d n (k+1)) :
    (∑ i ∈ range n, d i) = 8 ∧
    shiftedTotal y d n (k+1) = shiftedTotal y c n (k+1) + 1 ∧
    8 * shiftedTotal y c n (k+1) = 9 * shiftedTotal y c n k ∧
    8 * shiftedTotal y d n (k+1) = 9 * shiftedTotal y d n k + 8 := by
  have := (hy.total_step c n k).1
  have := (hy.total_step d n k).2
  omega

/-- 偏导和不同的两个短和从某一刻起严格有序。这里不限制总重。 -/
theorem PairSteps.strict_of_height (hy : PairSteps y)
    (hp : pairNumerator c n < pairNumerator d n) (hk : pairNumerator c n < y k) :
    shiftedTotal y c n k < shiftedTotal y d n k := by
  have hm := Nat.mul_le_mul_right (y k) (Nat.succ_le_of_lt hp)
  rw [Nat.succ_mul] at hm
  have hu := (hy.total_bounds c n k).2
  rw [Nat.mul_add, mul_one] at hu
  have hl := (hy.total_bounds d n k).1
  by_contra! hbad
  have := Nat.mul_le_mul_left (8^n) hbad
  omega

/-- 较大偏导和一侧至多八项，原和式就不可能反向；允许暂时相等。 -/
theorem PairSteps.weak_of_numerator (hy : PairSteps y) (h0 : 0 < y 0)
    (hd : (∑ i ∈ range n, d i) ≤ 8) (hp : pairNumerator c n < pairNumerator d n)
    (k : ℕ) : shiftedTotal y c n k ≤ shiftedTotal y d n k := by
  by_contra! ht
  let l := k + pairNumerator c n
  have hh : pairNumerator c n < y l := by have := hy.growth h0 l; omega
  exact (hy.strict_of_height hp hh).not_ge (hy.strict_forward hd ht (by unfold l; omega : k ≤ l)).le

end FormalDerivativeCollatz
