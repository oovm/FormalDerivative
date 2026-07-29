import FormalDerivativeFermat.Counterexamples.RationalFunction
import FormalDerivativeFermat.Problem.Statements

/-!
# 射影归一化：分量非常数不等于射影非常数

`K⟮X⟯` 中把常数解整体乘以 `X`，三个分量都非常数；但归一化后的
`(a / c, b / c)` 仍是常数。本文件记录这一对照。
-/

namespace FormalDerivative

open scoped RatFunc

/-- 常数解乘 `X` 后，归一化坐标仍是常数。 -/
theorem ratFunc_scaled_projective_constant {K : Type*} [Field K] {a b c : K} :
    ∃ u v : K,
      (RatFunc.C a * RatFunc.X : K⟮X⟯) / (RatFunc.C c * RatFunc.X) = RatFunc.C u ∧
      (RatFunc.C b * RatFunc.X : K⟮X⟯) / (RatFunc.C c * RatFunc.X) = RatFunc.C v := by
  refine ⟨a / c, b / c, ?_, ?_⟩
  · rw [mul_div_mul_right _ _ RatFunc.X_ne_zero, map_div₀]
  · rw [mul_div_mul_right _ _ RatFunc.X_ne_zero, map_div₀]

/-- 缩放后的解不是射影非常数。 -/
theorem projectively_nonconstant_false_of_scaled {K : Type*} [Field K] {a b c : K} :
    ¬ ProjectiveNonconstant (k := K) (K := K⟮X⟯)
      ((RatFunc.C a * RatFunc.X) / (RatFunc.C c * RatFunc.X))
      ((RatFunc.C b * RatFunc.X) / (RatFunc.C c * RatFunc.X)) := by
  obtain ⟨u, v, hu, hv⟩ :=
    ratFunc_scaled_projective_constant (K := K) (a := a) (b := b) (c := c)
  rintro (hbad | hbad)
  · exact hbad ⟨u, hu⟩
  · exact hbad ⟨v, hv⟩

end FormalDerivative
