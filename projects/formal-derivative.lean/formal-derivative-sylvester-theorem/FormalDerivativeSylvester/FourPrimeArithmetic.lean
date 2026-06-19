import FormalDerivativeSylvester.DegreeEquations

/-!
# 四因子分支的次数算术

同度情形中，第 `i` 个局部方程约去公共正次数后给出
`2a_i =` 该局部和右侧三个指数之和。
若已知右侧每个指数至多一，则总指数和至多三；又因 `a_i>0`，
得 `2 ≤ 2a_i ≤ 3`，从而 `a_i=1`。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 若三个非负指数均不超过一，则其和至多三。 -/
theorem sum_three_le_three_of_le_one {u v w : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1) :
    u + v + w ≤ 3 := by omega

/-- 同度消去后，正偶数指数 `2n` 被夹在 `2` 与 `3` 之间，故 `n=1`。 -/
theorem eq_one_of_two_mul_pos_le_three {n : ℕ} (hn : 0 < n) (h : 2 * n ≤ 3) : n = 1 := by
  omega

/-- 从同度局部次数方程和右侧指数上界得到原指数为一。 -/
theorem exponent_eq_one_of_same_degree {n u v w δ : ℕ}
    (hδ : 0 < δ) (hn : 0 < n)
    (hdeg : 2 * n * δ = (u + v + w) * δ)
    (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1) : n = 1 := by
  have hsum : 2 * n = u + v + w := Nat.mul_right_cancel hδ hdeg
  have hle : 2 * n ≤ 3 := by
    rw [hsum]
    exact sum_three_le_three_of_le_one hu hv hw
  exact eq_one_of_two_mul_pos_le_three hn hle

end

end FormalDerivativeSylvester
