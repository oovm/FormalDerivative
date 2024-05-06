import Mathlib.RingTheory.LaurentSeries

/-!
# 留数障碍：`t⁻¹` 没有 Laurent 级数原函数

本文件把“留数为 1 的微分形式不是精确微分”写成 Laurent 级数的系数命题：

* `t⁻¹` 的 `t⁻¹` 系数为 `1`；
* 任意 Laurent 级数导数的 `t⁻¹` 系数恒为 `0`。

因此 `t⁻¹` 在当前形式 Laurent 域中没有原函数。这是 Ax 配对的**实现障碍**：
它说明某个乘法方向不能写成 `D x`，而不是 Ax 下界本身的反例。

后续若在有理函数域 `C(t)` 上工作，只需再接入有理函数到 Laurent 级数的嵌入与其导数相容性；
本文件先固定最关键的留数计算，不对该嵌入作未经证明的断言。
-/

namespace FormalDerivativeSchanuel

open HahnSeries

/-- Laurent 级数中的 `t⁻¹`。 -/
noncomputable def invX : LaurentSeries ℚ :=
  HahnSeries.single (-1 : ℤ) (1 : ℚ)

/-- Laurent 级数中的 `t`。 -/
noncomputable def X : LaurentSeries ℚ :=
  HahnSeries.single (1 : ℤ) (1 : ℚ)

/-- `t · t⁻¹ = 1`。 -/
theorem X_mul_invX : X * invX = 1 := by
  rw [X, invX, HahnSeries.single_mul_single]
  norm_num

/-- `t⁻¹` 就是 `t` 的逆。 -/
theorem invX_eq_inv_X : X⁻¹ = invX :=
  inv_eq_of_mul_eq_one_right X_mul_invX

/-- `t⁻¹` 没有 Laurent 级数原函数：导数的 `t⁻¹` 系数恒为零，而 `t⁻¹` 的该系数为 `1`。 -/
theorem no_laurent_antiderivative_invX :
    ¬ ∃ f : LaurentSeries ℚ, (LaurentSeries.derivative ℚ) f = invX := by
  rintro ⟨f, hf⟩
  have hcoeff := congrArg (fun g : LaurentSeries ℚ => g.coeff (-1)) hf
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
    invX, HahnSeries.coeff_single] at hcoeff
  have harg : ((-1 : ℤ) + ((1 : ℕ) : ℤ)) = 0 := by norm_num
  rw [harg, Ring.choose_one_right, zero_smul] at hcoeff
  simp at hcoeff

/-- `t` 的对数导数 `t⁻¹` 在 Laurent 级数中没有原函数。 -/
theorem logDeriv_X_not_realizable :
    ¬ ∃ f : LaurentSeries ℚ, (LaurentSeries.derivative ℚ) f = X⁻¹ := by
  rw [invX_eq_inv_X]
  exact no_laurent_antiderivative_invX

end FormalDerivativeSchanuel
