import FormalDerivativeCollatz.PairSumOrder

/-! 用原奇数轨道的偶时刻和标记输入偏导表述短和次序。
两边总重相同时，平移五再除二不改变比较结果。 -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {x a c d : ℕ → ℕ} {n : ℕ}

theorem pairNumerator_eq_slopes (hp : ∀ i, a (2*i) + a (2*i+1) = 3)
    (c : ℕ → ℕ) (n : ℕ) :
    (pairNumerator c n : ℝ) = 8^n * ∑ i ∈ range n, (c i : ℝ) * prefixSlope a (2*i) := by
  induction n with
  | zero => simp [pairNumerator]
  | succ n ih =>
    rw [pairNumerator, sum_range_succ, pair_prefix_slope hp, div_pow]
    push_cast
    rw [ih, pow_succ (8 : ℝ)]
    field_simp

theorem pairHeight_total (ho : ∀ i, Odd (x i)) (c : ℕ → ℕ) (n : ℕ) :
    2 * shiftedTotal (pairHeight x) c n 0 =
      (∑ i ∈ range n, c i * x (2*i)) + 5 * ∑ i ∈ range n, c i := by
  unfold shiftedTotal
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have he : 2 * pairHeight x i = x (2*i) + 5 := by
    have := Nat.odd_iff.mp (ho (2*i))
    unfold pairHeight
    omega
  rw [zero_add, Nat.mul_left_comm, he]
  ring

theorem paired_orbit_short_order (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hp : ∀ i, a (2*i) + a (2*i+1) = 3)
    (hc : (∑ i ∈ range n, c i) < 8) (he : (∑ i ∈ range n, c i) = ∑ i ∈ range n, d i) :
    (∑ i ∈ range n, c i * x (2*i)) < (∑ i ∈ range n, d i * x (2*i)) ↔
      (∑ i ∈ range n, (c i : ℝ) * prefixSlope a (2*i)) <
        ∑ i ∈ range n, (d i : ℝ) * prefixSlope a (2*i) := by
  have hv : 0 < pairHeight x 0 := by unfold pairHeight; omega
  have hs := (pairHeight_steps h ho hp).short_order hv hc (he ▸ hc : (∑ i ∈ range n, d i) < 8)
  have hl := pairHeight_total ho c n
  have hr := pairHeight_total ho d n
  rw [he] at hl
  rw [← mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < 8^n),
    ← pairNumerator_eq_slopes hp, ← pairNumerator_eq_slopes hp, Nat.cast_lt, ← hs]
  omega

theorem paired_orbit_short_unique (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hp : ∀ i, a (2*i) + a (2*i+1) = 3)
    (hc : (∑ i ∈ range n, c i) < 8) (he : (∑ i ∈ range n, c i) = ∑ i ∈ range n, d i)
    (hs : (∑ i ∈ range n, c i * x (2*i)) = ∑ i ∈ range n, d i * x (2*i)) :
    ∀ i < n, c i = d i := by
  have hv : 0 < pairHeight x 0 := by unfold pairHeight; omega
  apply (pairHeight_steps h ho hp).unique_sum hv hc (he ▸ hc : (∑ i ∈ range n, d i) < 8)
  have hl := pairHeight_total ho c n
  rw [hs, he, ← pairHeight_total ho d n] at hl
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hl

end FormalDerivativeCollatz
