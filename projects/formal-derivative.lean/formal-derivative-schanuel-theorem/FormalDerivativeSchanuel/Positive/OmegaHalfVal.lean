import FormalDerivativeSchanuel.Positive.OmegaHalf

/-!
# `H = F₂((u^{1/2}))` 上的赋值（25 号 · C∞ 片段的度量层）

定义乘法赋值 `v(x) = exp(−ord x)`（`ord` 为 Hahn 级数的最小指数），
值群为 `WithZero (Multiplicative ℚ)`。本块交付：

* `hVal : Valuation KHalf (WithZero (Multiplicative ℚ))` 与 `Valued` 实例；
* 单项式赋值 `v(u^γ) = exp(−γ)`。

这是后续 `(t−θ^{2^i}) ∣ Ω` 的商级数收敛、以及 ABP 整函数增长条件的度量基础。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open HahnSeries

/-- `exp` 保 `max`。 -/
theorem withZero_exp_max (a b : ℚ) :
    WithZero.exp (max a b) = max (WithZero.exp a) (WithZero.exp b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (WithZero.exp_le_exp.mpr h)]
  · rw [max_eq_left h, max_eq_left (WithZero.exp_le_exp.mpr h)]

/-- `−(min a b) = max (−a) (−b)`。 -/
theorem neg_min_rat (a b : ℚ) : -(min a b) = max (-a) (-b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]

/-- 非零 Hahn 级数的乘法保 `order`。 -/
theorem order_mul_of_ne_zero' {x y : KHalf} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).order = x.order + y.order :=
  HahnSeries.order_mul_of_ne_zero
    (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hx)
      (HahnSeries.leadingCoeff_ne_zero.mpr hy))

/-- 赋值函数：`v(x) = exp(−ord x)`，`v(0) = 0`。 -/
noncomputable def hValFun (x : KHalf) : WithZero (Multiplicative ℚ) := by
  classical
  exact if x = 0 then 0 else WithZero.exp (-(x.order))

@[simp]
theorem hValFun_zero : hValFun 0 = 0 := by
  classical
  simp [hValFun]

@[simp]
theorem hValFun_apply_of_ne {x : KHalf} (hx : x ≠ 0) :
    hValFun x = WithZero.exp (-(x.order)) := by
  classical
  simp [hValFun, hx]

/-- `H` 上的乘法赋值：`v(x) = exp(−ord x)`，`v(0) = 0`。 -/
noncomputable def hVal : Valuation KHalf (WithZero (Multiplicative ℚ)) where
  toFun := hValFun
  map_zero' := hValFun_zero
  map_one' := by
    rw [hValFun_apply_of_ne one_ne_zero, HahnSeries.order_one, neg_zero,
      WithZero.exp_zero]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hValFun, hx]
    by_cases hy : y = 0
    · simp [hValFun, hy]
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    rw [hValFun_apply_of_ne hx, hValFun_apply_of_ne hy, hValFun_apply_of_ne hxy,
      order_mul_of_ne_zero' hx hy, neg_add, WithZero.exp_add]
  map_add_le_max' x y := by
    by_cases hx : x = 0
    · subst hx
      rw [zero_add]
      simp [hValFun]
    by_cases hy : y = 0
    · subst hy
      rw [add_zero]
      simp [hValFun]
    by_cases hxy : x + y = 0
    · simp [hValFun, hxy]
    rw [hValFun_apply_of_ne hx, hValFun_apply_of_ne hy, hValFun_apply_of_ne hxy]
    have hord : min x.order y.order ≤ (x + y).order :=
      HahnSeries.min_order_le_order_add hxy
    have hle : -(x + y).order ≤ max (-x.order) (-y.order) := by
      rw [← neg_min_rat]
      exact neg_le_neg hord
    calc WithZero.exp (-(x + y).order)
        ≤ WithZero.exp (max (-x.order) (-y.order)) := WithZero.exp_le_exp.mpr hle
      _ = max (WithZero.exp (-x.order)) (WithZero.exp (-y.order)) :=
            withZero_exp_max _ _

/-- `H` 的 `Valued` 实例。 -/
noncomputable instance : Valued KHalf (WithZero (Multiplicative ℚ)) :=
  Valued.mk' hVal

/-- 实例的赋值就是 `hVal`。 -/
theorem valued_v_eq_hVal (x : KHalf) : Valued.v x = hVal x := rfl

/-- 单项式的赋值：`v(single γ c) = exp(−γ)`（`c ≠ 0`）。 -/
theorem v_single (γ : ℚ) (c : ZMod 2) (hc : c ≠ 0) :
    Valued.v (HahnSeries.single γ c : KHalf) = WithZero.exp (-γ) := by
  rw [valued_v_eq_hVal]
  change hValFun (HahnSeries.single γ c : KHalf) = WithZero.exp (-γ)
  rw [hValFun_apply_of_ne (HahnSeries.single_ne_zero hc), HahnSeries.order_single hc]

/-- `v(u^{1/2}) = exp(−1/2)`。 -/
theorem v_uHalf : Valued.v uHalf = WithZero.exp (-(1 / 2 : ℚ)) := by
  rw [uHalf]
  exact v_single (1 / 2) 1 one_ne_zero

end Omega
end Positive
end FormalDerivativeSchanuel
