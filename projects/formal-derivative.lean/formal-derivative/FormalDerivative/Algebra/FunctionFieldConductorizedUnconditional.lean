import FormalDerivative.Algebra.FunctionFieldSharpImpliesConductorized
import FormalDerivative.Algebra.FunctionFieldMasonUnconditional

/-!
# 无条件的 conductor 校正 Mason 定理

此前发布的 `mason_conductorized_full_general` 需要两张图的整本原元、conductor 成员关系
与单原素假设。本文件用已无条件的 Kähler 零化（`hann_fin_unconditional`、
`hann_inf_unconditional`）消去这些假设：conductor 校正除子上的 Mason 不等式对任意
有限可分 `K/F(X)` 与任意非零 `cond, cond'` 都成立。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- **无条件 conductor 校正 Mason**：不再要求 `cond` 属于 conductor、`θ` 为整本原元或
单原素；只要 `cond ≠ 0`、`cond' ≠ 0`，就有

`−(deg(𝔇 + 2·div(cond) + E∞(cond'))) ≤ minDeg + #S`。 -/
theorem mason_conductorized_full_general_unconditional
    (θ cond : ringOfIntegers F K) (hcond0 : cond ≠ 0)
    (θ' cond' : InfinityIntegers F K) (hcond0' : cond' ≠ 0)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0) :
    -(fullDivisorDegree F K (enlargedDifferentDivisor F K θ cond hcond0 +
        (infinityEinftyConductorized F K θ' cond' hcond0').embDomain
          Function.Embedding.inr)) ≤
      minOrderDegree F K a b c + spreadSupportDegree F K a b c :=
  mason_conductorized_of_trace_integral F K θ cond hcond0 θ' cond' hcond0' D hD hDmap
    (trace_integral_of_kaehler_annihilates F K D hD hDmap
      (hann_fin_unconditional F K))
    (infinity_trace_integral_of_kaehler_annihilates F K D hD hDmap
      (hann_inf_unconditional F K))
    ha hb hc hab hW hW0

/-- 旧的 `mason_conductorized_full_general` 的所有假设（conductor 成员、整本原元、
单原素）现在是多余的：它可由无条件版本直接推出。 -/
theorem mason_conductorized_full_general_via_sharp
    {θ cond : ringOfIntegers F K}
    (hcond0 : cond ≠ 0) (hcond : cond ∈ conductor F[X] θ)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤)
    {θ' cond' : InfinityIntegers F K}
    (hcond0' : cond' ≠ 0)
    (hcond' : cond' ∈ conductor ↥(infinityPolynomials F K) θ')
    (hmono' : Algebra.adjoin ↥(infinityChartField F K) {(θ' : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0) :
    -(fullDivisorDegree F K (enlargedDifferentDivisor F K θ cond hcond0 +
        (infinityEinftyConductorized F K θ' cond' hcond0').embDomain
          Function.Embedding.inr)) ≤
      minOrderDegree F K a b c + spreadSupportDegree F K a b c :=
  mason_conductorized_full_general_unconditional F K θ cond hcond0 θ' cond' hcond0'
    D hD hDmap ha hb hc hab hW hW0

end

end FormalDerivative
