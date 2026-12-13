import FormalDerivativeCollatz.OddPacking

/-!
# 同一条轨道的总偏导与真实倍率

令 2^aᵢ xᵢ₊₁ = 3xᵢ+1。将真实倍率除以输入偏导 3/2^aᵢ 后，余项
(3xᵢ+1)/(3xᵢ) 不再含 aᵢ。先沿时间消去中间项，再按大小使用奇数间距。
互异性只要求前 r 个输入，所以允许末端回到起点。
-/

namespace FormalDerivativeCollatz

open Finset

/-- 以自然数乘积表示累计倍率的精确修正，不需要轨道单调。 -/
theorem orbit_product (x a : ℕ → ℕ) (r : ℕ)
    (h : ∀ i < r, 2 ^ a i * x (i + 1) = 3 * x i + 1) :
    (∏ i ∈ range r, (3 * x i + 1) ^ 6) * (3 ^ r * x 0) ^ 6 =
      (∏ i ∈ range r, (3 * x i) ^ 6) * (2 ^ (∑ i ∈ range r, a i) * x r) ^ 6 := by
  induction r with
  | zero => simp
  | succ r ih =>
    specialize ih (fun i hi => h i (by omega))
    rw [prod_range_succ, prod_range_succ, sum_range_succ, pow_add 2, pow_succ 3 r,
      ← h r (by omega)]
    calc
      _ = ((∏ i ∈ range r, (3 * x i + 1) ^ 6) * (3 ^ r * x 0) ^ 6) *
          (3 * (2 ^ a r * x (r + 1))) ^ 6 := by ring
      _ = _ := by rw [ih]; ring

/-- 所有输入互异且为大于 m 的奇数时，实际倍率的六次方至多比偏导的
六次方多一个 (m+2r)/m 因子。这里没有把不同起点的最优估计拼在一起。 -/
theorem orbit_correction_bound (x a : ℕ → ℕ) (r m : ℕ)
    (h : ∀ i < r, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (ho : ∀ i < r, Odd (x i) ∧ m < x i)
    (hi : Set.InjOn x ↑(range r)) :
    m * (2 ^ (∑ i ∈ range r, a i) * x r) ^ 6 ≤
      (m + 2 * r) * (3 ^ r * x 0) ^ 6 := by
  have hp := odd_correction_product ((range r).image x) m (by
    intro y hy
    obtain ⟨i, hmem, rfl⟩ := mem_image.mp hy
    exact ho i (mem_range.mp hmem))
  rw [card_image_of_injOn hi, card_range, prod_image hi, prod_image hi] at hp
  have hpos : 0 < ∏ i ∈ range r, (3 * x i) ^ 6 := by
    refine Finset.prod_pos fun i hmem => ?_
    have hx : 0 < x i := lt_of_le_of_lt (Nat.zero_le m) (ho i (mem_range.mp hmem)).2
    positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    _ = m * ((∏ i ∈ range r, (3 * x i) ^ 6) *
        (2 ^ (∑ i ∈ range r, a i) * x r) ^ 6) := by ac_rfl
    _ = m * (∏ i ∈ range r, (3 * x i + 1) ^ 6) * (3 ^ r * x 0) ^ 6 := by
      rw [← orbit_product x a r h, ← mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ hp
    _ = _ := by ac_rfl

/-- 没有下降的互异前缀必须满足仅含两个乘法方向的限制。 -/
theorem non_descent_budget (x a : ℕ → ℕ) (r m : ℕ)
    (h : ∀ i < r, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (ho : ∀ i < r, Odd (x i) ∧ m < x i)
    (hi : Set.InjOn x ↑(range r)) (hx : 0 < x 0) (hend : x 0 ≤ x r) :
    m * (2 ^ (∑ i ∈ range r, a i)) ^ 6 ≤ (m + 2 * r) * (3 ^ r) ^ 6 := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hx 6)
  rw [mul_assoc, mul_assoc, ← mul_pow, ← mul_pow]
  exact le_trans (Nat.mul_le_mul_left m (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ hend) 6)) (orbit_correction_bound x a r m h ho hi)

end FormalDerivativeCollatz
