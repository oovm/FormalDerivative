import FormalDerivative.Algebra.FunctionFieldDiscriminantDegree
import FormalDerivative.Algebra.FunctionFieldInfinityNorm

/-!
# 有限图判别式在 `Y=0` 的分母阶

把 `disc₀(X)` 看成 `Y=X⁻¹` 的有理函数。若 `d₀=disc₀.natDegree`，则
`disc₀(X)=Y^{-d₀}·disc₀.reverse(Y)`，且 `reverse` 的常数项是原多项式的首项系数，
因而在 `Y=0` 处不为零。这里只记录多项式恒等式及其在无穷图坐标中的非整除性。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 任意多项式在 `X=Y⁻¹` 处的反射恒等式。 -/
theorem aeval_XInv_reverse_mul_pow (p : F[X]) :
    Polynomial.aeval (RatFunc.X⁻¹ : F⟮X⟯) p.reverse *
        (RatFunc.X : F⟮X⟯) ^ p.natDegree =
      algebraMap F[X] F⟮X⟯ p := by
  letI : Invertible (RatFunc.X : F⟮X⟯) := invertibleOfNonzero RatFunc.X_ne_zero
  have h := Polynomial.eval₂_reverse_mul_pow (algebraMap F F⟮X⟯)
    (RatFunc.X : F⟮X⟯) p
  rw [invOf_eq_inv] at h
  rw [show Polynomial.eval₂ (algebraMap F F⟮X⟯) (RatFunc.X : F⟮X⟯) p =
      algebraMap F[X] F⟮X⟯ p from aeval_RatFunc_X F p] at h
  exact h

/-- `reverse p` 在 `Y=0` 的值等于 `p` 的首项系数。 -/
theorem aeval_XInv_reverse_at_zero (p : F[X]) :
    Polynomial.aeval (0 : F⟮X⟯) p.reverse =
      algebraMap F F⟮X⟯ p.leadingCoeff := by
  simp [Polynomial.aeval_def, Polynomial.coeff_zero_reverse]

/-- 非零判别式的反向多项式在 `Y=0` 处非零。 -/
theorem aeval_XInv_reverse_discA_ne_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F[X] (ringOfIntegers F K)) :
    Polynomial.aeval (0 : F⟮X⟯) (discA F K ι b).reverse ≠ 0 := by
  rw [aeval_XInv_reverse_at_zero]
  rw [← map_zero (algebraMap F F⟮X⟯)]
  exact (algebraMap F F⟮X⟯).injective.ne
    (Polynomial.leadingCoeff_ne_zero.mpr (discA_ne_zero F K ι b))

/-- `Y` 不整除 `reverse(disc₀)`，故其在 `(Y)` 的重数为零。 -/
theorem multiplicity_chartX_span_reverse_discA_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F[X] (ringOfIntegers F K)) :
    multiplicity (Ideal.span {infinityChartX F K})
      (Ideal.span {((infinityPolynomialsAlgEquiv F K (discA F K ι b).reverse :
        ↥(infinityPolynomials F K)))}) = 0 := by
  classical
  have hconst : (discA F K ι b).reverse.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_reverse]
    exact Polynomial.leadingCoeff_ne_zero.mpr (discA_ne_zero F K ι b)
  have hnotX : ¬ (Polynomial.X : F[X]) ∣ (discA F K ι b).reverse := by
    rw [Polynomial.X_dvd_iff]
    exact hconst
  have hnotY : ¬ infinityChartX F K ∣
      infinityPolynomialsAlgEquiv F K (discA F K ι b).reverse := by
    intro hdvd
    apply hnotX
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨(infinityPolynomialsAlgEquiv F K).symm q, ?_⟩
    apply (infinityPolynomialsAlgEquiv F K).injective
    rw [map_mul, AlgEquiv.apply_symm_apply]
    exact hq
  exact multiplicity_eq_zero_of_not_dvd (by
    rw [Ideal.span_singleton_dvd_span_singleton_iff_dvd]
    exact hnotY)

#print axioms aeval_XInv_reverse_mul_pow
#print axioms aeval_XInv_reverse_discA_ne_zero
#print axioms multiplicity_chartX_span_reverse_discA_eq_zero

end

end FormalDerivative
