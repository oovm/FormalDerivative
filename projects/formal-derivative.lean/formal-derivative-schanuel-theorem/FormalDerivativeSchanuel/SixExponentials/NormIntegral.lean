import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Analysis.Complex.Basic

/-!
# 六指数定理：非零代数整数的范数下界

第七个逻辑块（第 3.2 步的第一小步）：数域 \(E\) 中非零代数整数的范数是非零整数，
故其复绝对值至少为 \(1\)：

\[
1\le \left\|\operatorname{algebraMap}_{\mathbb Q\to\mathbb C}
\bigl(N_{E/\mathbb Q}(\Delta)\bigr)\right\|.
\]

后续将把共轭上界乘进来，得到 \(|\delta|\) 的下界。
-/

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 非零代数整数的范数复绝对值至少为 1。 -/
theorem one_le_abs_norm_of_isIntegral
    {E : Type*} [Field E] [NumberField E] [Algebra ℚ E]
    (Δ : E) (hΔ : Δ ≠ 0) (hint : IsIntegral ℤ Δ) :
    (1 : ℝ) ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ Δ)‖ := by
  classical
  have hInt : IsIntegral ℤ (Algebra.norm ℚ Δ) :=
    Algebra.isIntegral_norm (K := ℚ) (L := E) hint
  obtain ⟨z, hz⟩ :=
    (isIntegrallyClosed_iff (K := ℚ)).mp inferInstance hInt
  have hnorm_ne : Algebra.norm ℚ Δ ≠ 0 := by
    intro h
    exact hΔ ((Algebra.norm_eq_zero_iff (R := ℚ) (S := E)).mp h)
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hnorm_ne
    rw [← hz, hz0]
    simp
  rw [show algebraMap ℚ ℂ (Algebra.norm ℚ Δ) = (z : ℂ) by
    rw [← hz]
    norm_num]
  exact_mod_cast Int.one_le_abs hz_ne

end SixExponentials
end FormalDerivativeSchanuel
