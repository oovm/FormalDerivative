import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# 𝔽₃ 例子的根与临界线

本文件完成 [10 计划](../../../../规划设计/formal-derivative/10-RH从有限域二次特征起步.md)
第一步的最后一段：`L(u) = 1 + 3u²` 的根与零点位置。

* `roots_one_add_three`：`1 + 3u² = 0 ↔ u = i/√3 ∨ u = -i/√3`。
* `norm_root`：两根的模长都是 `3^{-1/2}`。
* `critical_line`：若 `u = 3^{-s}` 是根，则 `Re s = 1/2`。
  推导只用 `‖exp z‖ = exp (Re z)`、`log 3 > 0` 与 `exp` 的单射性；
  没有调用 Weil 界，也没有预设根的模长。

边界：这是单例的零点结论，不是整族 `|a| ≤ 2√q` 的正性论证；
后者（椭圆曲线 Frobenius 次数）是下一项数学判断。
-/

namespace FormalDerivativeRiemann

/-- `i/√3` 的平方为 `-1/3`。 -/
theorem sq_i_div_sqrt3 : (Complex.I / Real.sqrt 3) ^ 2 = (-1 / 3 : ℂ) := by
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = (3 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    norm_num
  rw [div_pow, hs, Complex.I_sq]

/-- `L(u) = 1 + 3u²` 的根恰为 `± i/√3`。 -/
theorem roots_one_add_three (u : ℂ) :
    1 + 3 * u ^ 2 = 0 ↔ u = Complex.I / Real.sqrt 3 ∨ u = -(Complex.I / Real.sqrt 3) := by
  constructor
  · intro h
    have hfac : (u - Complex.I / Real.sqrt 3) * (u + Complex.I / Real.sqrt 3)
        = u ^ 2 - (Complex.I / Real.sqrt 3) ^ 2 := by ring
    rw [sq_i_div_sqrt3] at hfac
    have h0 : (3 : ℂ) * ((u - Complex.I / Real.sqrt 3) * (u + Complex.I / Real.sqrt 3)) = 0 := by
      rw [hfac]
      rw [show (3 : ℂ) * (u ^ 2 - (-1 / 3 : ℂ)) = 3 * u ^ 2 + 1 by ring]
      rw [← h]
      ring
    have hne : (3 : ℂ) ≠ 0 := by norm_num
    have hprod : (u - Complex.I / Real.sqrt 3) * (u + Complex.I / Real.sqrt 3) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hne
    rcases mul_eq_zero.mp hprod with h1 | h1
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (add_eq_zero_iff_eq_neg.mp h1)
  · rintro (rfl | rfl)
    · rw [sq_i_div_sqrt3]
      norm_num
    · rw [neg_sq, sq_i_div_sqrt3]
      norm_num

/-- 根 `i/√3` 的模长为 `3^{-1/2}`。 -/
theorem norm_root : ‖Complex.I / Real.sqrt 3‖ = (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hsqrt : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : ‖Complex.I / Real.sqrt 3‖ = 1 / Real.sqrt 3 := by
    rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_of_lt hsqrt)]
  rw [h1, Real.rpow_neg (show (0 : ℝ) ≤ 3 by norm_num), ← Real.sqrt_eq_rpow]
  field_simp

/-- 根 `-i/√3` 的模长相同。 -/
theorem norm_neg_root : ‖-(Complex.I / Real.sqrt 3)‖ = (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [norm_neg, norm_root]

/-- 零点在临界线上：若 `3^{-s}` 是 `1 + 3u²` 的根，则 `Re s = 1/2`。 -/
theorem critical_line (s : ℂ)
    (h : (3 : ℂ) ^ (-s) = Complex.I / Real.sqrt 3
      ∨ (3 : ℂ) ^ (-s) = -(Complex.I / Real.sqrt 3)) :
    s.re = 1 / 2 := by
  have hexp : ‖(3 : ℂ) ^ (-s)‖ = (3 : ℝ) ^ (-s.re) :=
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 3) (-s)
  rcases h with h | h
  · have h1 := congrArg (fun z : ℂ => ‖z‖) h
    rw [hexp, norm_root] at h1
    have h2 := (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (3 : ℝ) ≠ 1)).mp h1
    linarith
  · have h1 := congrArg (fun z : ℂ => ‖z‖) h
    rw [hexp, norm_neg_root] at h1
    have h2 := (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (3 : ℝ) ≠ 1)).mp h1
    linarith

end FormalDerivativeRiemann
