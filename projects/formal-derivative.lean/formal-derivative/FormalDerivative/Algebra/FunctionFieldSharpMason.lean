import FormalDerivative.Algebra.FunctionFieldSharpLocalBound
import FormalDerivative.Algebra.FunctionFieldInfinityLocalBound

/-!
# 典范锐无穷远修正除子与锐 Mason 定理（去 conductor 损失：装配）

有限图的锐局部界已在 `FunctionFieldSharpLocalBound` 中由迹积分性推出。本文件：

1. 定义**典范锐无穷远修正除子** `infinityEinftySharp`：

   `Q ↦ v_Q(𝔇_∞) − 2·ord_Q(Y)`（当 `Q` 位于 `(Y)` 之上），其余为 `0`。

   其公式与单原素版本 `infinityEinftyFinsupp θ hmon hmono` 一致，但**不需要单原素数据**：
   支撑有限性直接来自 `Ideal.finite_factors`（`𝔇_∞ ≠ 0`）与 `Y` 的主除子支撑。
   并证明它与 `infinityEinftyFinsupp` 相等。

2. 给出**两图形式统一的条件性锐 Mason 定理**：

   迹积分性（有限图） + 无穷远逐位置界（对典范 `infinityEinftySharp`）⇒

   `−(deg(𝔇 + E∞)) ≤ minDeg + #S`。

无穷远逐位置界本身将由倒数图的迹积分性与 T3∞ 链关闭（见计划 26）。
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

/-- **典范锐无穷远修正除子**：真正的无穷远位置 `Q`（`(Y)` 之上）取
`v_Q(𝔇_∞) − 2·ord_Q(Y)`，其余为 `0`。不需要单原素数据。 -/
noncomputable def infinityEinftySharp : InfinityPlace F K →₀ ℤ := by
  classical
  refine Finsupp.ofSupportFinite
    (fun Q => if Q.asIdeal ∈
        (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
      then (infinityDifferentExponent F K Q : ℤ) -
        2 * infinityOrder F K Q (functionFieldXInv F K) else 0) ?_
  -- 支撑有限：`v_Q(𝔇_∞) ≠ 0` 或 `ord_Q(Y) ≠ 0`
  have h1 : {Q : InfinityPlace F K | infinityDifferentExponent F K Q ≠ 0}.Finite := by
    refine Set.Finite.subset (Ideal.finite_factors
      (differentIdeal_ne_bot (A := ↥(infinityPolynomials F K))
        (B := InfinityIntegers F K))) ?_
    intro Q hQ
    exact dvd_of_multiplicity_pos (Nat.pos_of_ne_zero hQ)
  have h2 : {Q : InfinityPlace F K | infinityOrder F K Q (functionFieldXInv F K) ≠ 0}.Finite := by
    classical
    refine Set.Finite.subset (Finset.finite_toSet (Finsupp.support
      (infinityPrincipalDivisorFinsupp F K (functionFieldXInv F K)))) ?_
    intro Q hQ
    simp only [Function.support, Set.mem_setOf_eq] at hQ
    rw [Finset.mem_coe, Finsupp.mem_support_iff, infinityPrincipalDivisorFinsupp_apply]
    change infinityPrincipalDivisor F K (functionFieldX F K)⁻¹ Q ≠ 0
    rw [infinityPrincipalDivisor_eq_infinityOrder F K Q
      (inv_ne_zero (functionFieldX_ne_zero F K))]
    exact hQ
  refine Set.Finite.subset (h1.union h2) ?_
  classical
  intro Q hQ
  simp only [Function.support, Set.mem_setOf_eq] at hQ
  by_cases hP : Q.asIdeal ∈
      (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
  · rw [if_pos hP] at hQ
    by_cases hv : infinityDifferentExponent F K Q = 0
    · right
      intro hord
      rw [hv, hord] at hQ
      norm_num at hQ
    · left
      exact hv
  · rw [if_neg hP] at hQ
    exact absurd rfl hQ

/-- 典范锐无穷远修正除子的逐点值。 -/
theorem infinityEinftySharp_apply (Q : InfinityPlace F K)
    [Decidable (Q.asIdeal ∈
      (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K))] :
    infinityEinftySharp F K Q =
      if Q.asIdeal ∈ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
      then (infinityDifferentExponent F K Q : ℤ) -
        2 * infinityOrder F K Q (functionFieldXInv F K) else 0 := by
  simp only [infinityEinftySharp, Finsupp.ofSupportFinite_coe]
  split_ifs <;> rfl

/-- 典范锐无穷远修正除子与单原素版本一致。 -/
theorem infinityEinftySharp_eq_finsupp (θ : InfinityIntegers F K)
    (hmon : (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
        Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤) :
    infinityEinftySharp F K = infinityEinftyFinsupp F K θ hmon hmono := by
  classical
  ext Q
  rw [infinityEinftySharp_apply, infinityEinftyFinsupp_apply]

/-- **两图形式统一的条件性锐 Mason 定理**：有限图迹积分性 + 无穷远逐位置界
（对典范锐 `infinityEinftySharp`）⇒ `−(deg(𝔇 + E∞)) ≤ minDeg + #S`。 -/
theorem mason_sharp_canonical
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (htr : ∀ z b : ringOfIntegers F K,
      Algebra.trace F⟮X⟯ K (D (z : K) * (b : K)) ∈ (algebraMap F[X] F⟮X⟯).range)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0)
    (hinf : ∀ Q : InfinityPlace F K,
      infinityEinftySharp F K Q + trueDivisorFinsupp F K W (Sum.inr Q) ≥
        localBoundDivisor F K a b c (Sum.inr Q)) :
    -(fullDivisorDegree F K (differentDivisor F K +
        (infinityEinftySharp F K).embDomain Function.Embedding.inr)) ≤
      minOrderDegree F K a b c + spreadSupportDegree F K a b c :=
  Sharp.mason_sharp_of_trace_integral F K D hD hDmap htr ha hb hc hab hW hW0
    (infinityEinftySharp F K) hinf

end

end FormalDerivative
