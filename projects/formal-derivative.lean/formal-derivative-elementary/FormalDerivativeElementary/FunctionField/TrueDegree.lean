import FormalDerivativeElementary.FunctionField.RiemannRochSpace

/-!
# 真实次数与 Riemann–Roch 空间的负次数消失

`Place F K = FinitePlace F K ⊕ InfinityPlace F K` 是两张图表的并集，同一个几何点
（如 `X = 1` 与 `Y = 1` 确定的点）可能在有限图与无穷远图中各出现一次。
`FunctionFieldComplete.fullDivisorDegree` 把两张图整个并起来计数，因此完整主除子的
次数一般不为零；`FunctionFieldDivisor.trueDivisorFinsupp` 已经用 `(y)` 之上的条件
消除了双计数。

本文件给出与之匹配的**权重** `truePlaceDegree`：

* 有限位置的权重是 `placeDegree F K P`；
* 无穷远位置仅当落在 `(y)` 之上（`infinityPartFinsupp` 的判据）时权重为
  `infinityDegree F K Q`，否则权重为零。

于是 `trueDegreeOf (trueDivisorFinsupp x) = 0`（乘积公式），并且
`trueDegreeOf D < 0` 时 Riemann–Roch 空间 `L(D)` 为零。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors Classical
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 800000

/-! ## 真实权重 -/

/-- 完整位置的**真实权重**。

有限位置取剩余次数；无穷远位置只在 `(y)` 之上（即 `infinityPartFinsupp` 保留的
位置）取剩余次数，其余位置权重为零，从而与 `trueDivisorFinsupp` 的支撑匹配。 -/
noncomputable def truePlaceDegree (P : Place F K) : ℤ :=
  match P with
  | Sum.inl P => (placeDegree F K P : ℤ)
  | Sum.inr P =>
      if P.asIdeal ∈ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
      then (infinityDegree F K P : ℤ) else 0

@[simp]
theorem truePlaceDegree_inl (P : FinitePlace F K) :
    truePlaceDegree F K (Sum.inl P) = (placeDegree F K P : ℤ) := rfl

@[simp]
theorem truePlaceDegree_inr (P : InfinityPlace F K) :
    truePlaceDegree F K (Sum.inr P) =
      if P.asIdeal ∈ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
      then (infinityDegree F K P : ℤ) else 0 := rfl

/-- 真实权重非负。 -/
theorem truePlaceDegree_nonneg (P : Place F K) : 0 ≤ truePlaceDegree F K P := by
  rcases P with P | P
  · rw [truePlaceDegree_inl]; positivity
  · rw [truePlaceDegree_inr]; split_ifs with h
    · positivity
    · rfl

/-- 真实次数：系数乘以真实权重后求和。 -/
noncomputable def trueDegreeOf (D : Place F K →₀ ℤ) : ℤ :=
  D.sum fun P c => c * truePlaceDegree F K P

theorem trueDegreeOf_zero : trueDegreeOf F K 0 = 0 := by
  simp [trueDegreeOf]

/-- 真实次数对加法可加。 -/
theorem trueDegreeOf_add (D E : Place F K →₀ ℤ) :
    trueDegreeOf F K (D + E) = trueDegreeOf F K D + trueDegreeOf F K E := by
  unfold trueDegreeOf
  rw [Finsupp.sum_add_index']
  · intro P; simp
  · intro P a b; ring

/-- 逐点非负的除子真实次数非负。 -/
theorem trueDegreeOf_nonneg {D : Place F K →₀ ℤ} (h : ∀ P, 0 ≤ D P) :
    0 ≤ trueDegreeOf F K D := by
  rw [trueDegreeOf]
  refine Finsupp.sum_nonneg ?_
  intro P _
  exact mul_nonneg (h P) (truePlaceDegree_nonneg F K P)

/-- 只在非零权重处要求非负，真实次数仍然非负。 -/
theorem trueDegreeOf_nonneg_of_nonneg_on_weight {D : Place F K →₀ ℤ}
    (h : ∀ P, truePlaceDegree F K P ≠ 0 → 0 ≤ D P) : 0 ≤ trueDegreeOf F K D := by
  rw [trueDegreeOf]
  refine Finsupp.sum_nonneg ?_
  intro P _
  by_cases hw : truePlaceDegree F K P = 0
  · rw [hw, mul_zero]
  · exact mul_nonneg (h P hw) (truePlaceDegree_nonneg F K P)

/-! ## 与 `trueDivisorFinsupp` 对齐 -/

/-- 有限图上嵌入的真实次数等于有限除子次数。 -/
theorem trueDegreeOf_embDomain_inl (g : FinitePlace F K →₀ ℤ) :
    trueDegreeOf F K (g.embDomain Function.Embedding.inl) =
      g.sum fun P c => c * (placeDegree F K P : ℤ) := by
  rw [trueDegreeOf, Finsupp.sum_embDomain]
  rfl

/-- 无穷远图上嵌入的真实次数。

要求 `g` 的非零系数只出现在 `(y)` 之上，此时 `truePlaceDegree` 与
`placeDegreeFull` 一致；其余位置的权重为零，不影响求和。 -/
theorem trueDegreeOf_embDomain_inr (g : InfinityPlace F K →₀ ℤ)
    (hg : ∀ Q, g Q ≠ 0 →
      Q.asIdeal ∈ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)) :
    trueDegreeOf F K (g.embDomain Function.Embedding.inr) =
      g.sum fun P c => c * (infinityDegree F K P : ℤ) := by
  rw [trueDegreeOf, Finsupp.sum_embDomain]
  refine Finsupp.sum_congr ?_
  intro Q hQ
  have hQne : g Q ≠ 0 := Finsupp.mem_support_iff.mp hQ
  change g Q * truePlaceDegree F K (Sum.inr Q) = g Q * (infinityDegree F K Q : ℤ)
  rw [truePlaceDegree_inr, if_pos (hg Q hQne)]

/-- `infinityPartFinsupp` 的非零系数只出现在 `(y)` 之上。 -/
theorem infinityPartFinsupp_mem_primesOver {x : K} {Q : InfinityPlace F K}
    (hQ : infinityPartFinsupp F K x Q ≠ 0) :
    Q.asIdeal ∈ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K) := by
  by_contra hmem
  apply hQ
  rw [infinityPartFinsupp_apply, if_neg hmem]

/-- **真实次数与乘积公式**：非零元素的真实除子真实次数为零。 -/
theorem trueDegreeOf_trueDivisorFinsupp {x : K} (hx : x ≠ 0) :
    trueDegreeOf F K (trueDivisorFinsupp F K x) = 0 := by
  rw [trueDivisorFinsupp, trueDegreeOf_add, trueDegreeOf_embDomain_inl,
    trueDegreeOf_embDomain_inr F K _ fun Q hQ =>
      infinityPartFinsupp_mem_primesOver F K hQ]
  have hpf := productFormula F K hx
  unfold principalDivisorDegree divisorDegree infinityPartDegree at hpf
  exact hpf

/-! ## Riemann–Roch 空间的负次数消失 -/

/-- `f ∈ L(D)` 时 `D + div f` 在真实权重非零处逐点非负。

这是双计数副本的处理要点：在权重为零的无穷远位置上 `trueDivisorFinsupp f`
可能为 `0` 而 `placeOrderFull` 取负值，但这些位置对 `trueDegreeOf` 无贡献。 -/
theorem trueDegreeOf_add_trueDivisorFinsupp_nonneg {D : Place F K →₀ ℤ} {f : K}
    (hf : f ≠ 0) (h : ∀ P, 0 ≤ D P + placeOrderFull F K P f) :
    0 ≤ trueDegreeOf F K (D + trueDivisorFinsupp F K f) := by
  refine trueDegreeOf_nonneg_of_nonneg_on_weight F K ?_
  intro P hP
  rcases P with P | Q
  · rw [Finsupp.add_apply, trueDivisorFinsupp_inl,
      principalDivisor_eq_placeOrder F K P hf, ← placeOrderFull_inl]
    exact h (Sum.inl P)
  · rw [Finsupp.add_apply, trueDivisorFinsupp_inr]
    have hQmem :
        Q.asIdeal ∈ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K) := by
      by_contra hmem
      apply hP
      rw [truePlaceDegree_inr, if_neg hmem]
    rw [infinityPartFinsupp_apply, if_pos hQmem,
      infinityPrincipalDivisor_eq_infinityOrder F K Q hf]
    simpa only [placeOrderFull_inr] using h (Sum.inr Q)

/-- **负次数消失**：`trueDegreeOf D < 0` 时 `L(D) = ⊥`。

若 `0 ≠ f ∈ L(D)`，则 `D + div f` 在真实权重非零处逐点非负，故
`0 ≤ trueDegreeOf (D + div f) = trueDegreeOf D + trueDegreeOf (div f) = trueDegreeOf D`，
与 `trueDegreeOf D < 0` 矛盾。 -/
theorem riemannRochSpace_eq_bot_of_trueDegreeOf_neg {D : Place F K →₀ ℤ}
    (h : trueDegreeOf F K D < 0) : riemannRochSpace F K D = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra hf0
  have hle : ∀ P, 0 ≤ D P + placeOrderFull F K P f :=
    (mem_riemannRochSpace_iff F K (D := D) hf0).mp hf
  have hnonneg := trueDegreeOf_add_trueDivisorFinsupp_nonneg F K hf0 hle
  rw [trueDegreeOf_add, trueDegreeOf_trueDivisorFinsupp F K hf0, add_zero] at hnonneg
  linarith

end

end FormalDerivative
