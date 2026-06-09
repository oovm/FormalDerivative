import FormalDerivative.Algebra.FunctionFieldTwoChartH1
import FormalDerivative.Algebra.FunctionFieldTwoChartEuler
import FormalDerivative.Algebra.FunctionFieldInfinityIdealQuotientDegree
import Mathlib.Algebra.Polynomial.Laurent

/-!
# 两图过渡矩阵的 Smith 指数：局部底环归一化

本文件逐步把 `twoChartH0`、`twoChartH1` 接到有限图整基的 Laurent 坐标。
局部 Smith 因子一律取底 DVR `F[Y]_(Y)` 的参数 `Y` 的指数；不在各点的
uniformizer 上计数，因而不混入剩余次数或分歧指数权重。

当前先证明与函数域无关的 Laurent 系数坐标引理。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors LaurentPolynomial
open Polynomial FunctionField Module Matrix

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false

namespace TwoChartSmith

/-- `X` 在 `RatFunc F` 中作为可逆元。 -/
noncomputable def ratFuncXUnit (F : Type*) [Field F] : (F⟮X⟯)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- Laurent 多项式到有理函数域的自然映射，`T 1 ↦ X`。 -/
noncomputable def laurentToRatFunc (F : Type*) [Field F] : F[T;T⁻¹] →+* F⟮X⟯ :=
  LaurentPolynomial.eval₂ (algebraMap F F⟮X⟯) (ratFuncXUnit F)

@[simp]
theorem laurentToRatFunc_toLaurent (F : Type*) [Field F] (p : F[X]) :
    laurentToRatFunc F p.toLaurent = algebraMap F[X] F⟮X⟯ p := by
  unfold laurentToRatFunc
  rw [LaurentPolynomial.eval₂_toLaurent]
  exact aeval_RatFunc_X F p

@[simp]
theorem laurentToRatFunc_T (F : Type*) [Field F] (n : ℤ) :
    laurentToRatFunc F (LaurentPolynomial.T n) =
      (RatFunc.X ^ n : F⟮X⟯) := by
  unfold laurentToRatFunc
  rw [LaurentPolynomial.eval₂_T]
  simp [ratFuncXUnit, Units.val_zpow_eq_zpow_val]

/-- 自然映射到 `F(X)` 是单射。 -/
theorem laurentToRatFunc_injective (F : Type*) [Field F] :
    Function.Injective (laurentToRatFunc F) := by
  rw [injective_iff_map_eq_zero]
  intro l hl
  induction l using LaurentPolynomial.induction_on_mul_T with
  | _ p n =>
      rw [map_mul, laurentToRatFunc_toLaurent, laurentToRatFunc_T] at hl
      have hXne : (RatFunc.X ^ (-(n : ℤ)) : F⟮X⟯) ≠ 0 :=
        zpow_ne_zero _ RatFunc.X_ne_zero
      have hp : algebraMap F[X] F⟮X⟯ p = 0 := by
        apply (mul_eq_zero.mp hl).resolve_right hXne
      have hp0 : p = 0 := RatFunc.algebraMap_injective F (by simpa using hp)
      subst p
      simp

/-- 一个有理函数可由 Laurent 多项式表示，当且仅当某个 `X^n` 倍是多项式。 -/
theorem mem_range_laurentToRatFunc_iff (F : Type*) [Field F] (q : F⟮X⟯) :
    q ∈ Set.range (laurentToRatFunc F) ↔
      ∃ n : ℕ, ∃ p : F[X], q * RatFunc.X ^ n = algebraMap F[X] F⟮X⟯ p := by
  constructor
  · rintro ⟨l, rfl⟩
    induction l using LaurentPolynomial.induction_on_mul_T with
    | _ p n =>
        refine ⟨n, p, ?_⟩
        rw [map_mul, laurentToRatFunc_toLaurent, laurentToRatFunc_T]
        rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero]
        simp
  · rintro ⟨n, p, hq⟩
    refine ⟨p.toLaurent * LaurentPolynomial.T (-(n : ℤ)), ?_⟩
    rw [map_mul, laurentToRatFunc_toLaurent, laurentToRatFunc_T]
    have hXne : (RatFunc.X ^ n : F⟮X⟯) ≠ 0 := pow_ne_zero n RatFunc.X_ne_zero
    calc
      algebraMap F[X] F⟮X⟯ p * RatFunc.X ^ (-(n : ℤ)) =
          (q * RatFunc.X ^ n) * RatFunc.X ^ (-(n : ℤ)) := by rw [hq]
      _ = q := by
        rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero]
        simp

end TwoChartSmith

end

end FormalDerivative
