import FormalDerivativeCollatz.PairSumTransport

/-! 把有限多个时刻的输入偏导通分到同一个 8 的幂。
不取极限：对任意平移 k，总高度的上下界只相差一个偏导和。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {y c d : ℕ → ℕ} {n : ℕ}

/-- n 个时刻的带重输入偏导之和，公分母取 8^n。 -/
def pairNumerator (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 8 * pairNumerator c n + 8 * c n * 9^n

theorem PairSteps.sandwich (hy : PairSteps y) (k i : ℕ) :
    9^i * y k ≤ 8^i * y (k+i) ∧
    8^i * (y (k+i)+1) ≤ 9^i * (y k+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hl := Nat.mul_le_mul_left (8^i) (hy (k+i)).1
    have hu := Nat.mul_le_mul_left (8^i)
      (show 8 * (y (k+i+1)+1) ≤ 9 * (y (k+i)+1) by have := hy (k+i); omega)
    rw [Nat.mul_left_comm (8^i) 9, ← Nat.mul_assoc (8^i) 8] at hl hu
    rw [Nat.add_succ, pow_succ' 9, pow_succ 8, Nat.mul_assoc 9, Nat.mul_assoc 9]
    exact ⟨(Nat.mul_le_mul_left 9 ih.1).trans hl, hu.trans (Nat.mul_le_mul_left 9 ih.2)⟩

theorem PairSteps.total_bounds (hy : PairSteps y) (c : ℕ → ℕ) (n k : ℕ) :
    pairNumerator c n * y k ≤ 8^n * shiftedTotal y c n k ∧
    8^n * shiftedTotal y c n k ≤ pairNumerator c n * (y k+1) := by
  induction n with
  | zero => simp [pairNumerator,shiftedTotal]
  | succ n ih =>
    have he : shiftedTotal y c (n+1) k = shiftedTotal y c n k + c n * y (k+n) :=
      sum_range_succ _ _
    have hi := hy.sandwich k n
    have hu := (Nat.mul_le_mul_left (8^n) (Nat.le_succ (y (k+n)))).trans hi.2
    rw [he,pairNumerator,pow_succ 8]
    constructor
    · linear_combination 8 * ih.1 + 8 * c n * hi.1
    · linear_combination 8 * ih.2 + 8 * c n * hu

theorem PairSteps.growth (hy : PairSteps y) (h0 : 0 < y 0) (k : ℕ) : k < y k := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    have := (hy k).1
    omega

/-- 单边只需较小和式的总重不超过七。 -/
theorem PairSteps.propagate_lt (hy : PairSteps y) (hc : (∑ i ∈ range n, c i) < 8)
    (hlt : shiftedTotal y c n 0 < shiftedTotal y d n 0) (k : ℕ) :
    shiftedTotal y c n k < shiftedTotal y d n k := by
  induction k with
  | zero => exact hlt
  | succ k ih =>
    have := (hy.total_step c n k).2
    have := (hy.total_step d n k).1
    omega

theorem PairSteps.numerator_le (hy : PairSteps y) (h0 : 0 < y 0)
    (hle : ∀ k, shiftedTotal y c n k ≤ shiftedTotal y d n k) :
    pairNumerator c n ≤ pairNumerator d n := by
  let k := pairNumerator d n
  have he := (hy.total_bounds c n k).1.trans
    ((Nat.mul_le_mul_left (8^n) (hle k)).trans (hy.total_bounds d n k).2)
  by_contra! hbad
  have hm := Nat.mul_le_mul_right (y k) (show k+1 ≤ pairNumerator c n from hbad)
  have hg := hy.growth h0 k
  change pairNumerator c n * y k ≤ k * (y k + 1) at he
  rw [Nat.add_mul, one_mul] at hm
  rw [Nat.mul_add, mul_one] at he
  omega

theorem PairSteps.numerator_eq (hy : PairSteps y) (h0 : 0 < y 0)
    (hc : (∑ i ∈ range n, c i) < 8) (hd : (∑ i ∈ range n, d i) < 8)
    (he : shiftedTotal y c n 0 = shiftedTotal y d n 0) :
    pairNumerator c n = pairNumerator d n :=
  le_antisymm (hy.numerator_le h0 fun k => (hy.propagate hc hd he k).le)
    (hy.numerator_le h0 fun k => (hy.propagate hc hd he k).ge)

end FormalDerivativeCollatz
