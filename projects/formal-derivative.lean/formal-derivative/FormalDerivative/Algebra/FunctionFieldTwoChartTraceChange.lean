import FormalDerivative.Algebra.FunctionFieldInfinityIdealQuotientDegree

/-!
# 两图迹行列式的坐标比较

有限图与无穷图的底域 `F(X)`、`F(Y)` 是 `K` 内的同一中间域。
本文件只记录迹在这一识别下的迁移，以及一般基变换的行列式平方公式。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors Matrix
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 标准图迹沿 `F⟮X⟯ ≃ F(x)` 回拉。 -/
theorem trace_standardChart_eq (x : K) :
    Algebra.trace F⟮X⟯ K x =
      (standardChartAlgEquiv F K).symm
        (Algebra.trace ↥(standardChartField F K) K x) := by
  let e : F⟮X⟯ ≃+* ↥(standardChartField F K) := (standardChartAlgEquiv F K).toRingEquiv
  have he : (algebraMap ↥(standardChartField F K) K).comp e = algebraMap F⟮X⟯ K :=
    standardChart_algebraMap_comp F K
  have h := Algebra.trace_eq_of_ringEquiv e he x
  have h' := congrArg e.symm h
  simpa [e] using h'

/-- 无穷图迹与标准图迹在同一 `K` 元素上的识别。 -/
theorem trace_infinityChart_eq (x : K) :
    Algebra.trace ↥(infinityChartField F K) K x =
      (IntermediateField.equivOfEq (infinityChartField_eq_standard F K)).symm
        (Algebra.trace ↥(standardChartField F K) K x) := by
  let e : ↥(infinityChartField F K) ≃+* ↥(standardChartField F K) :=
    (IntermediateField.equivOfEq (infinityChartField_eq_standard F K)).toRingEquiv
  have he : (algebraMap ↥(standardChartField F K) K).comp e =
      algebraMap ↥(infinityChartField F K) K := rfl
  have h := Algebra.trace_eq_of_ringEquiv e he x
  have h' := congrArg e.symm h
  simpa [e] using h'

#print axioms trace_standardChart_eq
#print axioms trace_infinityChart_eq

end

end FormalDerivative
