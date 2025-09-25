import FormalDerivative.Algebra.FunctionFieldInfinityDerivativeOrder
import FormalDerivative.Algebra.FunctionFieldLocalBoundConductor
import FormalDerivative.Algebra.FunctionFieldMasonConductor

/-!
# 无穷远位置的导子化局部界与最终装配（导子化路线第五块终）

装配定理 `mason_conductorized` 的唯一剩余假设 `hinf` 在此关闭。定义无穷远
分歧修正除子（支撑限制在 `(Y)` 之上的真正无穷远位置）：

`Einfty Q = if Q ∈ primesOver (Y) then v_Q(𝔇') − 2·ord_Q(Y) else 0`，

并证明逐位置不等式

`Einfty Q + trueDivisorFinsupp W (inr Q) ≥ localBoundDivisor a b c (inr Q)`。

* `Q ∉ primesOver (Y)`：`trueDivisorFinsupp` 的无穷远分量按定义为零，
  右端 `localBound = 0`，不等式平凡；
* `Q ∈ primesOver (Y)`：全部 `trueDivisorFinsupp (inr Q)` 等于 `ord_Q`。
  关键换算 `W' := c·Δa − a·Δc = −X²·W` 给出
  `Einfty Q + ord_Q(W) = v_Q(𝔇') + ord_Q(W')`，其后与
  `finitePlace_localBound_conductor` 完全同构地三值分情形
  （`conductor_local_bound_arith` / `three_eq_iff_spread_zero` /
  `wronskian_three_pairings` 全部复用，导子换 `Δ`、阶换 `infinityOrder`）。

最后实例化 `mason_conductorized` 得到一般函数域 abc 的导子化完整定理
`mason_conductorized_full`：有限与无穷远两个图的局部界全部关闭。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors Classical
open scoped IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

/-! ## Δ-Wronskian 配对界 -/

/-- **配对界（倒数导子）**：`W' = y·Δu − u·Δy`、`W' ≠ 0` 时
`ord_Q(W') ≥ ord_Q(u) + ord_Q(y) − 1 − v_Q(𝔇')`。 -/
theorem wronskian_pair_ge_infinity
    (θ : InfinityIntegers F K)
    (hmon : (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
        Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (Q : InfinityPlace F K) {u y Wd : K} (hu : u ≠ 0) (hy : y ≠ 0)
    (hW : Wd = y * reciprocalDerivation F K D u - u * reciprocalDerivation F K D y)
    (hW0 : Wd ≠ 0) :
    infinityOrder F K Q Wd ≥
      infinityOrder F K Q u + infinityOrder F K Q y - 1 -
        (infinityDifferentExponent F K Q : ℤ) := by
  classical
  rw [hW]
  by_cases h1 : reciprocalDerivation F K D u = 0
  · have h2 : reciprocalDerivation F K D y ≠ 0 := by
      intro hh
      rw [hW, h1, mul_zero, hh, mul_zero, sub_zero] at hW0
      exact hW0 rfl
    rw [h1, mul_zero, zero_sub, infinityOrder_neg, infinityOrder_mul F K Q hu h2]
    have := infinityOrder_reciprocalDerivation_ge_sub_one F K θ hmon hmono D hD hDmap Q hy h2
    omega
  · by_cases h2 : reciprocalDerivation F K D y = 0
    · rw [h2, mul_zero, sub_zero, infinityOrder_mul F K Q hy h1]
      have := infinityOrder_reciprocalDerivation_ge_sub_one F K θ hmon hmono D hD hDmap Q hu h1
      omega
    · have hmin := infinityOrder_add_ge_min F K Q
        (x := y * reciprocalDerivation F K D u) (y := -(u * reciprocalDerivation F K D y))
        (by intro hh; rw [add_eq_zero_iff_eq_neg, neg_neg] at hh; exact hW0 (by rw [hW]; exact sub_eq_zero.mpr hh))
      have h3 : infinityOrder F K Q (y * reciprocalDerivation F K D u) =
          infinityOrder F K Q y + infinityOrder F K Q (reciprocalDerivation F K D u) :=
        infinityOrder_mul F K Q hy h1
      have h4 : infinityOrder F K Q (-(u * reciprocalDerivation F K D y)) =
          infinityOrder F K Q u + infinityOrder F K Q (reciprocalDerivation F K D y) := by
        rw [infinityOrder_neg, infinityOrder_mul F K Q hu h2]
      have h5 := infinityOrder_reciprocalDerivation_ge_sub_one F K θ hmon hmono D hD hDmap Q hu h1
      have h6 := infinityOrder_reciprocalDerivation_ge_sub_one F K θ hmon hmono D hD hDmap Q hy h2
      rw [h3, h4] at hmin
      simp only [sub_eq_add_neg] at hmin ⊢
      omega

/-! ## 无穷远分歧修正除子 -/

/-- **无穷远分歧修正除子**：真正的无穷远位置（`(Y)` 之上）处取
`v_Q(𝔇') − 2·ord_Q(Y)`，其余位置取 `0`（那里 `trueDivisorFinsupp`
的无穷远分量按定义为零，局部界平凡）。支撑有限：
`v_Q(𝔇') ≠ 0` 经单原素 `𝔇' = (m'(θ))` 落在 `ord_Q(m'(θ)) ≠ 0` 的有限集，
`ord_Q(Y) ≠ 0` 落在 `Y` 主除子的有限支撑。 -/
noncomputable def infinityEinftyFinsupp (θ : InfinityIntegers F K)
    (hmon : (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
        Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤) :
    InfinityPlace F K →₀ ℤ := by
  classical
  set r : InfinityIntegers F K :=
    Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative
  have hrK : algebraMap (InfinityIntegers F K) K r ≠ 0 := by
    intro h
    have h2 : r = 0 :=
      (IsFractionRing.injective (InfinityIntegers F K) K).eq_iff.mp (by rw [map_zero]; exact h)
    have h3 : (r : K) = 0 := by rw [h2]; exact map_zero (algebraMap (InfinityIntegers F K) K)
    exact infinityAeval_minpoly_deriv_ne_zero F K θ
      (by rw [aeval_infinityIntegers_cast]; exact h3)
  refine Finsupp.ofSupportFinite
    (fun Q => if Q.asIdeal ∈ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
      then (infinityDifferentExponent F K Q : ℤ) -
        2 * infinityOrder F K Q (functionFieldXInv F K) else 0) ?_
  refine Set.Finite.subset
    ((Finset.finite_toSet (Finsupp.support
        (infinityPrincipalDivisorFinsupp F K (algebraMap (InfinityIntegers F K) K r)))).union
      (Finset.finite_toSet (Finsupp.support
        (infinityPrincipalDivisorFinsupp F K (functionFieldXInv F K))))) ?_
  intro Q hQ
  simp only [Function.support, Set.mem_setOf_eq] at hQ
  simp only [Finset.mem_coe, Set.mem_union, Finsupp.mem_support_iff]
  by_cases hP : Q.asIdeal ∈
    (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
  · rw [if_pos hP] at hQ
    by_cases hv : (infinityDifferentExponent F K Q : ℤ) = 0
    · right
      have hY : functionFieldXInv F K ≠ 0 := inv_ne_zero (functionFieldX_ne_zero F K)
      intro hh
      rw [infinityPrincipalDivisorFinsupp_apply,
        infinityPrincipalDivisor_eq_infinityOrder F K Q hY] at hh
      rw [hv, hh] at hQ
      omega
    · left
      intro hh
      rw [infinityPrincipalDivisorFinsupp_apply,
        infinityPrincipalDivisor_eq_infinityOrder F K Q hrK] at hh
      rw [← infinityDifferentExponent_eq_infinityOrder_minpoly_deriv F K θ hmon hmono Q] at hh
      exact hv hh
  · rw [if_neg hP] at hQ
    exact absurd rfl hQ

/-- 无穷远分歧修正除子的逐点值。 -/
theorem infinityEinftyFinsupp_apply (θ : InfinityIntegers F K)
    (hmon : (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
        Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤)
    (Q : InfinityPlace F K) :
    infinityEinftyFinsupp F K θ hmon hmono Q =
      if Q.asIdeal ∈ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
      then (infinityDifferentExponent F K Q : ℤ) -
        2 * infinityOrder F K Q (functionFieldXInv F K) else 0 := by
  classical
  exact congrFun Finsupp.ofSupportFinite_coe Q

/-! ## 无穷远位置导子化局部界 -/

/-- **无穷远位置导子化局部界**：装配定理所需的逐位置不等式在无穷远位置成立：

`Einfty Q + trueDivisorFinsupp W (inr Q) ≥ localBoundDivisor a b c (inr Q)`。 -/
theorem infinityPlace_localBound_conductor
    (θ : InfinityIntegers F K)
    (hmon : (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
        Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0) (Q : InfinityPlace F K) :
    infinityEinftyFinsupp F K θ hmon hmono Q +
        trueDivisorFinsupp F K W (Sum.inr Q) ≥
      localBoundDivisor F K a b c (Sum.inr Q) := by
  classical
  have hY : functionFieldXInv F K ≠ 0 := inv_ne_zero (functionFieldX_ne_zero F K)
  have hX2 : functionFieldX F K ^ 2 ≠ 0 := pow_ne_zero 2 (functionFieldX_ne_zero F K)
  rw [infinityEinftyFinsupp_apply F K θ hmon hmono Q]
  rcases Classical.em (Q.asIdeal ∈
      (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)) with hP | hP
  · rw [if_pos hP]
    simp only [localBoundDivisor, Finsupp.add_apply, Finsupp.neg_apply, divisorMax_apply,
      divisorMin_apply, divisorRadical_apply, divisorSpread_apply,
      trueDivisorFinsupp_inr F K a Q, trueDivisorFinsupp_inr F K b Q,
      trueDivisorFinsupp_inr F K c Q, trueDivisorFinsupp_inr F K W Q,
      infinityPartFinsupp_apply]
    rw [if_pos hP, if_pos hP, if_pos hP, if_pos hP,
      infinityPrincipalDivisor_eq_infinityOrder F K Q ha,
      infinityPrincipalDivisor_eq_infinityOrder F K Q hb,
      infinityPrincipalDivisor_eq_infinityOrder F K Q hc,
      infinityPrincipalDivisor_eq_infinityOrder F K Q hW0]
    -- 关键换算：W' = c·Δa − a·Δc = −X²·W，故 Einfty Q + ord_Q(W) = v_Q + ord_Q(W')
    set Δ := reciprocalDerivation F K D
    set Wd : K := c * Δ a - a * Δ c with hWddef
    have hWdW : Wd = -(functionFieldX F K) ^ 2 * W := by
      rw [hWddef, hW]
      have h1 : Δ a = -(functionFieldX F K) ^ 2 * D a := reciprocalDerivation_apply F K D a
      have h2 : Δ c = -(functionFieldX F K) ^ 2 * D c := reciprocalDerivation_apply F K D c
      rw [h1, h2]
      ring
    have hWd0 : Wd ≠ 0 := by rw [hWdW]; exact mul_ne_zero (neg_ne_zero.mpr hX2) hW0
    have hXY : infinityOrder F K Q (functionFieldX F K) =
        -infinityOrder F K Q (functionFieldXInv F K) := by
      have h1 : functionFieldX F K = (functionFieldXInv F K)⁻¹ := by
        rw [functionFieldXInv, inv_inv]
      rw [h1, infinityOrder_inv]
    have hordW : infinityOrder F K Q W =
        infinityOrder F K Q Wd + 2 * infinityOrder F K Q (functionFieldXInv F K) := by
      rw [hWdW, infinityOrder_mul F K Q (neg_ne_zero.mpr hX2) hW0, infinityOrder_neg,
        infinityOrder_pow F K Q (functionFieldX_ne_zero F K) 2, hXY]
      ring
    set n : ℤ := (infinityDifferentExponent F K Q : ℤ) with hn
    set va := infinityOrder F K Q a with hva
    set vb := infinityOrder F K Q b with hvb
    set vc := infinityOrder F K Q c with hvc
    have hsum : a + b ≠ 0 := by rintro hh; exact hc (hab ▸ hh)
    have hvcv : vc ≥ min va vb := by
      have := infinityOrder_add_ge_min F K Q hsum
      rw [hab] at this
      exact this
    have hlhs : n - 2 * infinityOrder F K Q (functionFieldXInv F K) +
        infinityOrder F K Q W = n + infinityOrder F K Q Wd := by
      rw [hordW]
      ring
    rw [hlhs]
    rcases eq_or_ne (max va (max vb vc) - min va (min vb vc)) 0 with hs | hs
    · -- 三值全等（Q ∉ S）：单位界
      rw [if_pos hs]
      obtain ⟨h1, h2⟩ := (three_eq_iff_spread_zero va vb vc).mp hs
      have hu : a / c ≠ 0 := div_ne_zero ha hc
      have hWu : c * Δ a - a * Δ c = c ^ 2 * Δ (a / c) := by
        rw [IsDerivation.map_div Δ (isDerivation_reciprocalDerivation F K D hD) ha hc]
        field_simp [hc]
      have hDinv : Δ (a / c) ≠ 0 := by
        intro hh
        rw [hWddef, hWu, hh, mul_zero] at hWd0
        exact hWd0 rfl
      have hvcva : va = vc := h1.trans h2
      have hvu : infinityOrder F K Q (a / c) = 0 := by
        rw [div_eq_mul_inv, infinityOrder_mul F K Q ha (inv_ne_zero hc), infinityOrder_inv]
        have h1' : infinityOrder F K Q a = va := rfl
        have h2' : infinityOrder F K Q c = vc := rfl
        rw [h1', h2']
        omega
      have hdu : infinityOrder F K Q (Δ (a / c)) ≥ -n :=
        infinityOrder_reciprocalDerivation_unit_ge F K θ hmon hmono D hD hDmap Q hu hvu
      have hWv : infinityOrder F K Q Wd = 2 * vc + infinityOrder F K Q (Δ (a / c)) := by
        rw [hWddef, hWu,
          infinityOrder_mul F K Q (pow_ne_zero 2 hc) hDinv,
          infinityOrder_pow F K Q hc 2, hvc]
        ring
      have hmax : max va (max vb vc) = vc := by
        rw [h1, h2]
        simp
      have hmin : min va (min vb vc) = vc := by
        rw [h1, h2]
        simp
      rw [hWv, hmax, hmin]
      omega
    · -- Q ∈ S：三值不全等，配对界 + 算术引理
      rw [if_neg hs]
      refine conductor_local_bound_arith va vb vc n (infinityOrder F K Q Wd) hvcv ?_ ?_ ?_
      · intro hne
        exact placeOrderFull_eq_min_of_ne F K ha hb hab hc (Sum.inr Q)
          (by simpa [hva, hvb] using hne)
      · intro hne
        have hpair : c * Δ a - a * Δ c = Δ a * b - a * Δ b :=
          (wronskian_three_pairings Δ (isDerivation_reciprocalDerivation F K D hD) hab).1
        have hW' : Wd = b * Δ a - a * Δ b := by
          rw [hWddef, hpair]
          ring
        have := wronskian_pair_ge_infinity F K θ hmon hmono D hD hDmap Q ha hb hW' hWd0
        simpa [hva, hvb] using this
      · intro heq
        have := wronskian_pair_ge_infinity F K θ hmon hmono D hD hDmap Q ha hc
          (by rw [hWddef]) hWd0
        simpa [hva, hvc] using this
  · -- Q ∉ primesOver (Y)：trueDivisor 无穷远分量为零，不等式平凡
    rw [if_neg hP]
    simp only [localBoundDivisor, Finsupp.add_apply, Finsupp.neg_apply, divisorMax_apply,
      divisorMin_apply, divisorRadical_apply, divisorSpread_apply,
      trueDivisorFinsupp_inr F K a Q, trueDivisorFinsupp_inr F K b Q,
      trueDivisorFinsupp_inr F K c Q, trueDivisorFinsupp_inr F K W Q,
      infinityPartFinsupp_apply, if_neg hP]
    simp

/-! ## 最终装配 -/

/-- **导子化 Mason–Stothers（一般函数域，完整形式）**：有限位置的局部界由
`X`-图分歧理想证明（第四块），无穷远位置的局部界由 `Y`-图分歧理想加坐标变换
修正 `−2·ord_Q(Y)` 证明（本块）。典范除子候选

`E = differentDivisor + Einfty.embDomain inr`

无需亏格与奇偶性假设，直接给出

`−deg E ≤ minDeg + #S`。 -/
theorem mason_conductorized_full
    (θ : ringOfIntegers F K)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤)
    (θ' : InfinityIntegers F K)
    (hmon' : (Algebra.adjoin ↥(infinityPolynomials F K) {θ'} :
        Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) = ⊤)
    (hmono' : Algebra.adjoin ↥(infinityChartField F K) {(θ' : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0) :
    -(fullDivisorDegree F K (differentDivisor F K +
        (infinityEinftyFinsupp F K θ' hmon' hmono').embDomain Function.Embedding.inr)) ≤
      minOrderDegree F K a b c + spreadSupportDegree F K a b c :=
  mason_conductorized F K θ hmon hmono D hD hDmap ha hb hc hab hW hW0
    (infinityEinftyFinsupp F K θ' hmon' hmono')
    (infinityPlace_localBound_conductor F K θ' hmon' hmono' D hD hDmap
      ha hb hc hab hW hW0)

end

end FormalDerivative
