import FormalDerivative.Algebra.FunctionFieldRatFuncMasonInfinity

/-!
# 函数域 abc 猜想：有理函数域 `K = F(X)` 的 Mason–Stothers 定理

本文件把此前建立的所有片段装配成完整的 Mason–Stothers 不等式。取典范除子

`E = −2·[∞]`（`deg E = 2g − 2 = −2`，`g = 0`），

并逐位置验证导子化局部界：

* 有限位置：`finitePlace_localBound`（位置分类 `exists_finitePlaceOfIrreducible`）；
* 无穷远位置：`infinityPlace_localBound`；其余无穷远位置（不在 `(y)` 之上）两边均为零。

由抽象装配 `mason_of_local_bounds` 即得
`minDeg + #S ≥ 2`，即 Benedetto 形式的函数域 abc。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open scoped IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

variable {F : Type*} [Field F]

/-- 任何有限位置都来自某个不可约多项式。 -/
theorem exists_finitePlaceOfIrreducible (Q : FinitePlace F (RatFunc F)) :
    ∃ (p : Polynomial F) (hp : Irreducible p), Q = finitePlaceOfIrreducible F p hp := by
  classical
  set J : Ideal (Polynomial F) := Ideal.map (ratFuncIntegersEquiv F) Q.asIdeal with hJ
  have hJeq : J = Ideal.comap (ratFuncIntegersEquiv F).symm Q.asIdeal := by
    rw [hJ]
    exact Ideal.map_comap_of_equiv (ratFuncIntegersEquiv F)
  have hJprime : J.IsPrime := by
    rw [hJeq]
    exact Ideal.IsPrime.comap _
  have hJne : J ≠ ⊥ := by
    rw [hJ, Ne, Ideal.map_eq_bot_iff_of_injective (ratFuncIntegersEquiv F).injective]
    exact Q.ne_bot
  set q : Polynomial F := Submodule.IsPrincipal.generator J with hqdef
  have hq : Ideal.span {q} = J := Ideal.span_singleton_generator J
  have hq0 : q ≠ 0 := by
    intro h0
    apply hJne
    rw [← hq, h0, Ideal.span_singleton_zero]
  have hprime : Prime q := by
    rw [← Ideal.span_singleton_prime hq0, hq]
    exact hJprime
  refine ⟨q, hprime.irreducible, ?_⟩
  apply IsDedekindDomain.HeightOneSpectrum.ext
  show Q.asIdeal = Ideal.comap (ratFuncIntegersEquiv F) (Ideal.span {q})
  have h1 : Ideal.map (ratFuncIntegersEquiv F) Q.asIdeal = Ideal.span {q} := by
    rw [← hJ, ← hq]
  have h2 : Ideal.comap (ratFuncIntegersEquiv F)
      (Ideal.map (ratFuncIntegersEquiv F) Q.asIdeal) =
      Ideal.comap (ratFuncIntegersEquiv F) (Ideal.span {q}) := by rw [h1]
  rw [Ideal.comap_map_of_surjective _ (ratFuncIntegersEquiv F).surjective,
    Ideal.comap_bot_of_injective (f := (ratFuncIntegersEquiv F)) (ratFuncIntegersEquiv F).injective,
    sup_bot_eq] at h2
  exact h2

/-- **Mason–Stothers（函数域 abc），`K = F(X)` 情形**。

对非零 `a + b = c` 且 Wronskian `W = (A'B − AB')/D² ≠ 0`，有
`minDeg(a,b,c) + #S ≥ 2`。 -/
theorem mason_ratFunc {a b c : RatFunc F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a + b = c) (hW : masonWNum a b c ≠ 0) :
    2 ≤ minOrderDegree F (RatFunc F) a b c + spreadSupportDegree F (RatFunc F) a b c := by
  classical
  have hW0 : masonW a b c ≠ 0 := masonW_ne_zero hW
  -- 典范除子 `E = −2·[∞]`
  set E : Place F (RatFunc F) →₀ ℤ := Finsupp.single (Sum.inr (infinityPlace F)) (-2) with hEdef
  have hE : fullDivisorDegree F (RatFunc F) E = 2 * (0 : ℤ) - 2 := by
    rw [hEdef, fullDivisorDegree, Finsupp.sum_single_index (by ring)]
    rw [placeDegreeFull_inr, infinityDegree_infinityPlace]
    ring
  have hlocal : ∀ P : Place F (RatFunc F),
      E P + trueDivisorFinsupp F (RatFunc F) (masonW a b c) P ≥
        localBoundDivisor F (RatFunc F) a b c P := by
    intro P
    rcases P with Q | Q
    · -- 有限位置
      obtain ⟨p, hp, rfl⟩ := exists_finitePlaceOfIrreducible Q
      have hbound := finitePlace_localBound ha hb hc h hW hp
      have hE0 : E (Sum.inl (finitePlaceOfIrreducible F p hp)) = 0 := by
        rw [hEdef]
        exact Finsupp.single_eq_of_ne (by intro hh; cases hh)
      rw [hE0, trueDivisorFinsupp_inl, principalDivisor_eq_placeOrder F (RatFunc F) _ hW0,
        zero_add]
      exact hbound
    · by_cases hQ : Q.asIdeal ∈
          (Ideal.span {infinityChartX F (RatFunc F)}).primesOver (InfinityIntegers F (RatFunc F))
      · -- 唯一的无穷远位置
        have hQP : Q = infinityPlace F := eq_infinityPlace_of_mem_primesOver hQ
        subst hQP
        have hE2 : E (Sum.inr (infinityPlace F)) = -2 := by
          rw [hEdef]
          exact Finsupp.single_eq_same ..
        rw [hE2]
        exact infinityPlace_localBound ha hb hc h hW
      · -- 其余无穷远位置：两边均为零
        have hE0 : E (Sum.inr Q) = 0 := by
          rw [hEdef]
          exact Finsupp.single_eq_of_ne (by
            intro hh
            apply hQ
            rw [Sum.inr_injective hh]
            exact infinityPlace_mem_primesOver (F := F))
        have hWa : trueDivisorFinsupp F (RatFunc F) (masonW a b c) (Sum.inr Q) = 0 := by
          rw [trueDivisorFinsupp_inr, infinityPartFinsupp_apply, if_neg hQ]
        have ha0 : trueDivisorFinsupp F (RatFunc F) a (Sum.inr Q) = 0 := by
          rw [trueDivisorFinsupp_inr, infinityPartFinsupp_apply, if_neg hQ]
        have hb0 : trueDivisorFinsupp F (RatFunc F) b (Sum.inr Q) = 0 := by
          rw [trueDivisorFinsupp_inr, infinityPartFinsupp_apply, if_neg hQ]
        have hc0 : trueDivisorFinsupp F (RatFunc F) c (Sum.inr Q) = 0 := by
          rw [trueDivisorFinsupp_inr, infinityPartFinsupp_apply, if_neg hQ]
        have hspread : divisorSpread F (RatFunc F) (trueDivisorFinsupp F (RatFunc F) a)
            (trueDivisorFinsupp F (RatFunc F) b) (trueDivisorFinsupp F (RatFunc F) c)
            (Sum.inr Q) = 0 := by
          rw [divisorSpread_apply, ha0, hb0, hc0]
          simp
        have hval : localBoundDivisor F (RatFunc F) a b c (Sum.inr Q) = 0 := by
          simp only [localBoundDivisor, Finsupp.add_apply, Finsupp.neg_apply, divisorMax_apply,
            divisorMin_apply, divisorRadical_apply, ha0, hb0, hc0, hspread]
          simp
        rw [hE0, hWa, hval]
        simp
  have hmain := mason_of_local_bounds F (RatFunc F) ha hb hc h hW0 0 E hE hlocal
  simpa using hmain

end

end FormalDerivative
