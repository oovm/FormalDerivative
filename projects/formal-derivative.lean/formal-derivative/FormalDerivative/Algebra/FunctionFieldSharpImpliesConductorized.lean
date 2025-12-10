import FormalDerivative.Algebra.FunctionFieldMasonClassical
import FormalDerivative.Algebra.FunctionFieldConductorFull

/-!
# 锐定理 ⇒ conductor 校正定理（一致性/回归）

`SharpInfinity.mason_sharp_of_trace_integral_both` 使用**无损失**的除子
`𝔇 + infinityEinftySharp`。本文件证明它严格强于此前 conductor 校正版本
`mason_conductorized_full_general`：

`𝔇 + infinityEinftySharp ≤ 𝔇 + 2·div(cond) + E∞(cond')`

逐点成立（`cond ∈ O_K`、`cond' ∈ O_{K,∞}` 故 `v ≥ 0`），于是锐定理的结论
直接推出 conductor 校正版本的结论。这验证了两套除子定义的一致性。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000

/-- 逐点比较：锐除子不超过 conductor 校正除子。 -/
theorem sharp_divisor_le_conductorized
    (θ cond : ringOfIntegers F K) (hcond0 : cond ≠ 0)
    (θ' cond' : InfinityIntegers F K) (hcond0' : cond' ≠ 0) (P : Place F K) :
    (differentDivisor F K) P +
        ((infinityEinftySharp F K).embDomain Function.Embedding.inr) P ≤
      (enlargedDifferentDivisor F K θ cond hcond0) P +
        ((infinityEinftyConductorized F K θ' cond' hcond0').embDomain
          Function.Embedding.inr) P := by
  classical
  rcases P with Q | Q
  · -- 有限位置：`differentDivisor Q ≤ differentDivisor Q + 2·v_Q(cond)`
    rw [show ((infinityEinftySharp F K).embDomain Function.Embedding.inr) (Sum.inl Q) = 0 from
        Finsupp.embDomain_of_notMem_range Function.Embedding.inr (infinityEinftySharp F K)
          (Sum.inl Q) (by rintro ⟨y, hy⟩; cases hy),
      show ((infinityEinftyConductorized F K θ' cond' hcond0').embDomain
          Function.Embedding.inr) (Sum.inl Q) = 0 from
        Finsupp.embDomain_of_notMem_range Function.Embedding.inr
          (infinityEinftyConductorized F K θ' cond' hcond0') (Sum.inl Q)
          (by rintro ⟨y, hy⟩; cases hy)]
    rw [enlargedDifferentDivisor_inl, differentDivisor_inl, enlargedDifferentExponent]
    push_cast
    have hnonneg : (0 : ℤ) ≤ (conductorElementExponent F K cond Q : ℤ) :=
      Nat.cast_nonneg _
    linarith
  · -- 无穷远位置：`E∞_sharp Q ≤ E∞(cond') Q`
    have h1 : (differentDivisor F K) (Sum.inr Q) = 0 := differentDivisor_inr F K Q
    have h2 : (enlargedDifferentDivisor F K θ cond hcond0) (Sum.inr Q) = 0 := by
      rw [enlargedDifferentDivisor_inr]
    have h3 : ((infinityEinftySharp F K).embDomain
          (Function.Embedding.inr (α := FinitePlace F K))) (Sum.inr Q) =
        (infinityEinftySharp F K) Q :=
      Finsupp.embDomain_apply_self (Function.Embedding.inr (α := FinitePlace F K))
        (infinityEinftySharp F K) Q
    have h4 : ((infinityEinftyConductorized F K θ' cond' hcond0').embDomain
          (Function.Embedding.inr (α := FinitePlace F K))) (Sum.inr Q) =
        (infinityEinftyConductorized F K θ' cond' hcond0') Q :=
      Finsupp.embDomain_apply_self (Function.Embedding.inr (α := FinitePlace F K))
        (infinityEinftyConductorized F K θ' cond' hcond0') Q
    rw [h1, h2, h3, h4, zero_add, zero_add]
    rw [infinityEinftySharp_apply F K Q, infinityEinftyConductorized_apply F K θ' cond' hcond0' Q]
    by_cases hP : Q.asIdeal ∈
        (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
    · rw [if_pos hP, if_pos hP]
      have hle : (infinityDifferentExponent F K Q : ℤ) ≤
          (enlargedInfinityDifferentExponent F K θ' cond' Q : ℤ) := by
        rw [enlargedInfinityDifferentExponent]
        push_cast
        have h2 : (0 : ℤ) ≤ (infinityConductorElementExponent F K cond' Q : ℤ) :=
          Nat.cast_nonneg _
        linarith
      linarith
    · rw [if_neg hP, if_neg hP]

/-- **锐定理推出 conductor 校正定理**：在迹积分性假设下，旧版 conductor 校正结论成立。 -/
theorem mason_conductorized_of_trace_integral
    (θ cond : ringOfIntegers F K) (hcond0 : cond ≠ 0)
    (θ' cond' : InfinityIntegers F K) (hcond0' : cond' ≠ 0)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (htr_fin : ∀ z b : ringOfIntegers F K,
      Algebra.trace F⟮X⟯ K (D (z : K) * (b : K)) ∈ (algebraMap F[X] F⟮X⟯).range)
    (htr_inf : ∀ z b : InfinityIntegers F K,
      Algebra.trace ↥(infinityChartField F K) K
        (reciprocalDerivation F K D (z : K) * (b : K)) ∈
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)).range)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0) :
    -(fullDivisorDegree F K (enlargedDifferentDivisor F K θ cond hcond0 +
        (infinityEinftyConductorized F K θ' cond' hcond0').embDomain
          Function.Embedding.inr)) ≤
      minOrderDegree F K a b c + spreadSupportDegree F K a b c := by
  have hsharp := SharpInfinity.mason_sharp_of_trace_integral_both F K D hD hDmap
    htr_fin htr_inf ha hb hc hab hW hW0
  have hle : fullDivisorDegree F K (differentDivisor F K +
        (infinityEinftySharp F K).embDomain Function.Embedding.inr) ≤
      fullDivisorDegree F K (enlargedDifferentDivisor F K θ cond hcond0 +
        (infinityEinftyConductorized F K θ' cond' hcond0').embDomain
          Function.Embedding.inr) :=
    fullDivisorDegree_le_of_apply_le F K
      (sharp_divisor_le_conductorized F K θ cond hcond0 θ' cond' hcond0')
  linarith

end

end FormalDerivative
