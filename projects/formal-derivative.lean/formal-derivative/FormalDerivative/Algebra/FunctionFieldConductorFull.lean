import FormalDerivative.Algebra.FunctionFieldInfinityConductorLocalBound
import FormalDerivative.Algebra.FunctionFieldConductorMasonGeneral

/-!
# 去单原素的完整导子化 Mason–Stothers

本文件同时使用有限图与倒数图的 conductor 校正局部界，得到对任意有限可分
`K/F(X)` 成立的完整导子化不等式：

`−(deg(𝔇 + 2·div(c) + E∞(c'))) ≤ minDeg + #S`。

两个图的环单原素假设都已替换为非零 conductor 元素 `c`、`c'`；`hmono` 只是
域本原元条件，由本原元定理保证。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- **全函数域 abc 的导子化形式（去两图单原素）**：对任意有限可分 `K/F(X)`、
任意整本原元 `θ, θ'` 与各自非零 conductor 元素 `cond, cond'`，

`−(deg(𝔇 + 2·div(cond) + E∞(cond'))) ≤ minDeg + #S`。 -/
theorem mason_conductorized_full_general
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
      minOrderDegree F K a b c + spreadSupportDegree F K a b c := by
  classical
  refine Conductorized.mason_conductorized_general F K hcond0 hcond hmono D hD hDmap
    ha hb hc hab hW hW0 (infinityEinftyConductorized F K θ' cond' hcond0') ?_
  intro Q
  exact ConductorizedInfinity.infinityPlace_localBound_conductor F K
    (θ := θ') (cond := cond') hcond0' hcond' hmono' D hD hDmap
    ha hb hc hab hW hW0 Q

/-- **无辅助数据假设的导子化形式**：对每个加法关系，存在两图的整本原元与
非零 conductor 元素，使 conductor 校正的 Mason 不等式成立。 -/
theorem mason_conductorized_exists
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0) :
    ∃ (θ : ringOfIntegers F K) (cond : ringOfIntegers F K)
      (θ' : InfinityIntegers F K) (cond' : InfinityIntegers F K)
      (hcond0 : cond ≠ 0) (hcond : cond ∈ conductor F[X] θ)
      (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤)
      (hcond0' : cond' ≠ 0)
      (hcond' : cond' ∈ conductor ↥(infinityPolynomials F K) θ')
      (hmono' : Algebra.adjoin ↥(infinityChartField F K) {(θ' : K)} = ⊤),
      -(fullDivisorDegree F K (enlargedDifferentDivisor F K θ cond hcond0 +
          (infinityEinftyConductorized F K θ' cond' hcond0').embDomain
            Function.Embedding.inr)) ≤
        minOrderDegree F K a b c + spreadSupportDegree F K a b c := by
  obtain ⟨θ, hmono⟩ := exists_integral_field_generator F K
  obtain ⟨cond, hcond0, hcond⟩ := exists_mem_conductor_ne_zero F K θ hmono
  obtain ⟨θ', hmono'⟩ := exists_integral_field_generator_infinity F K
  obtain ⟨cond', hcond0', hcond'⟩ := exists_mem_conductor_infinity_ne_zero F K θ' hmono'
  exact ⟨θ, cond, θ', cond', hcond0, hcond, hmono, hcond0', hcond', hmono',
    mason_conductorized_full_general F K hcond0 hcond hmono hcond0' hcond' hmono'
      D hD hDmap ha hb hc hab hW hW0⟩

/-- 两个图的整本原元与 conductor 数据总是存在：`hmono` 与 `cond` 前提可满足。 -/
theorem exists_conductor_data :
    ∃ (θ : ringOfIntegers F K) (cond : ringOfIntegers F K)
      (θ' : InfinityIntegers F K) (cond' : InfinityIntegers F K),
      cond ≠ 0 ∧ cond ∈ conductor F[X] θ ∧
      Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤ ∧
      cond' ≠ 0 ∧ cond' ∈ conductor ↥(infinityPolynomials F K) θ' ∧
      Algebra.adjoin ↥(infinityChartField F K) {(θ' : K)} = ⊤ := by
  obtain ⟨θ, hmono⟩ := exists_integral_field_generator F K
  obtain ⟨cond, hcond0, hcond⟩ := exists_mem_conductor_ne_zero F K θ hmono
  obtain ⟨θ', hmono'⟩ := exists_integral_field_generator_infinity F K
  obtain ⟨cond', hcond0', hcond'⟩ := exists_mem_conductor_infinity_ne_zero F K θ' hmono'
  exact ⟨θ, cond, θ', cond', hcond0, hcond, hmono, hcond0', hcond', hmono'⟩

end

end FormalDerivative
