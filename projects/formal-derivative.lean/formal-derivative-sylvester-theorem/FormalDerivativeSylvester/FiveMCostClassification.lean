import FormalDerivativeSylvester.FiveLargeExponentCost

/-!
# `m=3` 的导数预算有限分类

这里把四个最小行的内部指数和记为 `b_i`，大点行指数记为 `a_i`。
次数归一化为 `2*x_i=b_i+3*e_i`，故 `e_i∈{0,1}`。
大点行指数守恒给出 `∑a_i=6e`。若 `e=2`，则所有 `e_i=1`，
由 `x_i>0` 得 `a_i≥1`，从而 `∑cost a_i≥8`，与 `<3` 矛盾。
因此 `e=1`。在 `∑a_i=6` 且 `∑cost a_i<3` 下，只能有一个 `3`，
其余三个均为 `1`。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 每个指数的导数代价至少为 `A-1`，零指数也不例外。 -/
theorem sub_one_le_largeDerivativeCost (a : ℕ) : a - 1 ≤ largeDerivativeCost a := by
  by_cases h : Even a
  · simp [largeDerivativeCost, h]
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp h
    simp only [largeDerivativeCost, if_neg h]
    omega

/-- 任意大于一的正指数至少贡献二。 -/
theorem two_le_largeDerivativeCost_of_two_le {a : ℕ} (ha : 2 ≤ a) :
    2 ≤ largeDerivativeCost a := by
  by_cases h : Even a
  · simp [largeDerivativeCost, h, ha]
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp h
    simp only [largeDerivativeCost, if_neg h]
    omega

/-- 至少为四的指数贡献至少四。 -/
theorem four_le_largeDerivativeCost_of_four_le {a : ℕ} (ha : 4 ≤ a) :
    4 ≤ largeDerivativeCost a := by
  by_cases h : Even a
  · simp [largeDerivativeCost, h, ha]
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp h
    simp only [largeDerivativeCost, if_neg h]
    omega

theorem four_cost_sum_lt_three_of_sum_six
    {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hsum : a + b + c + d = 6)
    (hcost : largeDerivativeCost a + largeDerivativeCost b +
      largeDerivativeCost c + largeDerivativeCost d < 3) :
    (a = 3 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
    (b = 3 ∧ a = 1 ∧ c = 1 ∧ d = 1) ∨
    (c = 3 ∧ a = 1 ∧ b = 1 ∧ d = 1) ∨
    (d = 3 ∧ a = 1 ∧ b = 1 ∧ c = 1) := by
  by_cases ha2 : 2 ≤ a
  · have hca := two_le_largeDerivativeCost_of_two_le ha2
    have hb1 : b = 1 := by
      by_contra h; have : 2 ≤ b := by omega
      have := two_le_largeDerivativeCost_of_two_le this
      omega
    have hc1 : c = 1 := by
      by_contra h; have : 2 ≤ c := by omega
      have := two_le_largeDerivativeCost_of_two_le this
      omega
    have hd1 : d = 1 := by
      by_contra h; have : 2 ≤ d := by omega
      have := two_le_largeDerivativeCost_of_two_le this
      omega
    have ha3 : a = 3 := by
      by_contra h
      have ha4 : 4 ≤ a := by omega
      have := four_le_largeDerivativeCost_of_four_le ha4
      omega
    exact Or.inl ⟨ha3, hb1, hc1, hd1⟩
  · have ha1 : a = 1 := by omega
    by_cases hb2 : 2 ≤ b
    · have hcb := two_le_largeDerivativeCost_of_two_le hb2
      have hc1 : c = 1 := by
        by_contra h; have : 2 ≤ c := by omega
        have := two_le_largeDerivativeCost_of_two_le this
        omega
      have hd1 : d = 1 := by
        by_contra h; have : 2 ≤ d := by omega
        have := two_le_largeDerivativeCost_of_two_le this
        omega
      have hb3 : b = 3 := by
        by_contra h
        have hb4 : 4 ≤ b := by omega
        have := four_le_largeDerivativeCost_of_four_le hb4
        omega
      exact Or.inr (Or.inl ⟨hb3, ha1, hc1, hd1⟩)
    · have hb1 : b = 1 := by omega
      by_cases hc2 : 2 ≤ c
      · have hcc := two_le_largeDerivativeCost_of_two_le hc2
        have hd1 : d = 1 := by
          by_contra h; have : 2 ≤ d := by omega
          have := two_le_largeDerivativeCost_of_two_le this
          omega
        have hc3 : c = 3 := by
          by_contra h
          have hc4 : 4 ≤ c := by omega
          have := four_le_largeDerivativeCost_of_four_le hc4
          omega
        exact Or.inr (Or.inr (Or.inl ⟨hc3, ha1, hb1, hd1⟩))
      · have hc1 : c = 1 := by omega
        have hd2 : 2 ≤ d := by omega
        have hcd := two_le_largeDerivativeCost_of_two_le hd2
        have hd3 : d = 3 := by
          by_contra h
          have hd4 : 4 ≤ d := by omega
          have := four_le_largeDerivativeCost_of_four_le hd4
          omega
        exact Or.inr (Or.inr (Or.inr ⟨hd3, ha1, hb1, hc1⟩))

/-- 大点行指数总和为 `6e` 时，导数预算迫使 `e=1`。 -/
theorem e_eq_one_of_sum_six_e_and_cost_lt_three
    {e a b c d : ℕ} (he0 : 0 < e) (hsum : a + b + c + d = 6 * e)
    (hcost : largeDerivativeCost a + largeDerivativeCost b +
      largeDerivativeCost c + largeDerivativeCost d < 3) : e = 1 := by
  have ha := sub_one_le_largeDerivativeCost a
  have hb := sub_one_le_largeDerivativeCost b
  have hc := sub_one_le_largeDerivativeCost c
  have hd := sub_one_le_largeDerivativeCost d
  omega

end

end FormalDerivativeSylvester
