import FormalDerivative.Algebra.FunctionFieldInfinityConductorDerivativeOrder
import FormalDerivative.Algebra.FunctionFieldInfinityConductorDerivative
import FormalDerivative.Algebra.FunctionFieldConductorMasonGeneral

/-!
# 倒数图的 conductor 校正局部界与最终装配
-/

namespace FormalDerivative
namespace ConductorizedInfinity

open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField
open Classical

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

variable {θ : InfinityIntegers F K} {cond : InfinityIntegers F K}

noncomputable section

set_option maxHeartbeats 2000000

theorem wronskian_pair_ge_infinity
    (hcond0 : cond ≠ 0) (hcond : cond ∈ conductor ↥(infinityPolynomials F K) θ)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (Q : InfinityPlace F K) {u y Wd : K} (hu : u ≠ 0) (hy : y ≠ 0)
    (hW : Wd = y * reciprocalDerivation F K D u - u * reciprocalDerivation F K D y)
    (hW0 : Wd ≠ 0) :
    infinityOrder F K Q Wd ≥
      infinityOrder F K Q u + infinityOrder F K Q y - 1 -
        (enlargedInfinityDifferentExponent F K θ cond Q : ℤ) := by
  classical
  rw [hW]
  by_cases h1 : reciprocalDerivation F K D u = 0
  · have h2 : reciprocalDerivation F K D y ≠ 0 := by
      intro hh
      rw [hW, h1, mul_zero, hh, mul_zero, sub_zero] at hW0
      exact hW0 rfl
    rw [h1, mul_zero, zero_sub, infinityOrder_neg, infinityOrder_mul F K Q hu h2]
    have := infinityOrder_reciprocalDerivation_ge_sub_one F K hcond0 hcond hmono D hD hDmap Q hy h2
    omega
  · by_cases h2 : reciprocalDerivation F K D y = 0
    · rw [h2, mul_zero, sub_zero, infinityOrder_mul F K Q hy h1]
      have := infinityOrder_reciprocalDerivation_ge_sub_one F K hcond0 hcond hmono D hD hDmap Q hu h1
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
      have h5 := infinityOrder_reciprocalDerivation_ge_sub_one F K hcond0 hcond hmono D hD hDmap Q hu h1
      have h6 := infinityOrder_reciprocalDerivation_ge_sub_one F K hcond0 hcond hmono D hD hDmap Q hy h2
      rw [h3, h4] at hmin
      simp only [sub_eq_add_neg] at hmin ⊢
      omega

/-! ## 无穷远位置导子化局部界 -/

/-- **无穷远位置导子化局部界**：装配定理所需的逐位置不等式在无穷远位置成立：

`Einfty Q + trueDivisorFinsupp W (inr Q) ≥ localBoundDivisor a b c (inr Q)`。 -/
theorem infinityPlace_localBound_conductor
    (hcond0 : cond ≠ 0) (hcond : cond ∈ conductor ↥(infinityPolynomials F K) θ)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0) (Q : InfinityPlace F K) :
    infinityEinftyConductorized F K θ cond hcond0 Q +
        trueDivisorFinsupp F K W (Sum.inr Q) ≥
      localBoundDivisor F K a b c (Sum.inr Q) := by
  classical
  have hY : functionFieldXInv F K ≠ 0 := inv_ne_zero (functionFieldX_ne_zero F K)
  have hX2 : functionFieldX F K ^ 2 ≠ 0 := pow_ne_zero 2 (functionFieldX_ne_zero F K)
  rw [infinityEinftyConductorized_apply F K θ cond hcond0 Q]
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
    set n : ℤ := (enlargedInfinityDifferentExponent F K θ cond Q : ℤ) with hn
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
        infinityOrder_reciprocalDerivation_unit_ge F K hcond0 hcond hmono D hD hDmap Q hu hvu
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
        have := wronskian_pair_ge_infinity F K hcond0 hcond hmono D hD hDmap Q ha hb hW' hWd0
        simpa [hva, hvb] using this
      · intro heq
        have := wronskian_pair_ge_infinity F K hcond0 hcond hmono D hD hDmap Q ha hc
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


end

end ConductorizedInfinity

end FormalDerivative
