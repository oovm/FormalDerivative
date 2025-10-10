import FormalDerivative.Algebra.FunctionFieldConductorDerivativeOrder
import FormalDerivative.Algebra.FunctionFieldWronskian
import FormalDerivative.Algebra.FunctionFieldMason

/-!
# conductor 校正后的导数链（导子化路线第六块续）

本文件把 `FunctionFieldDerivativeOrder` 与 `FunctionFieldLocalBoundConductor` 的导数链
整体搬到 conductor 校正指数 `enlargedDifferentExponent θ c P = v_P(𝔇) + 2·v_P(c)`。
所有定理与原作者同形，只是指数换成 conductor 校正版本，并且不再使用整数环单原素假设。
-/

namespace FormalDerivative
namespace Conductorized

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

variable {θ : ringOfIntegers F K} {cond : ringOfIntegers F K}

noncomputable section

set_option maxHeartbeats 2000000

/-! ## 配对界 -/

/-- **配对界**：`W = y·Du − u·Dy`、`W ≠ 0` 时
`ord_P(W) ≥ ord_P(u) + ord_P(y) − 1 − v_P(𝔇)`。 -/
theorem wronskian_pair_ge
    (hcond0 : cond ≠ 0) (hcond : cond ∈ conductor F[X] θ)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (P : FinitePlace F K) {u y W : K} (hu : u ≠ 0) (hy : y ≠ 0)
    (hW : W = y * D u - u * D y) (hW0 : W ≠ 0) :
    placeOrder F K P W ≥
      placeOrder F K P u + placeOrder F K P y - 1 - (enlargedDifferentExponent F K θ cond P : ℤ) := by
  classical
  rw [hW]
  by_cases h1 : D u = 0
  · have h2 : D y ≠ 0 := by
      intro hh
      rw [hW, h1, mul_zero, hh, mul_zero, sub_zero] at hW0
      exact hW0 rfl
    rw [h1, mul_zero, zero_sub, placeOrder_neg, placeOrder_mul F K P hu h2]
    have := placeOrder_derivative_ge_sub_one F K hcond0 hcond hmon hmono D hD hDmap P hy h2
    omega
  · by_cases h2 : D y = 0
    · rw [h2, mul_zero, sub_zero, placeOrder_mul F K P hy h1]
      have := placeOrder_derivative_ge_sub_one F K hcond0 hcond hmon hmono D hD hDmap P hu h1
      omega
    · have hmin := placeOrder_add_ge_min F K P (x := y * D u) (y := -(u * D y))
        (by intro hh; rw [add_eq_zero_iff_eq_neg, neg_neg] at hh; exact hW0 (by rw [hW]; exact sub_eq_zero.mpr hh))
      have h3 : placeOrder F K P (y * D u) =
          placeOrder F K P y + placeOrder F K P (D u) :=
        placeOrder_mul F K P hy h1
      have h4 : placeOrder F K P (-(u * D y)) =
          placeOrder F K P u + placeOrder F K P (D y) := by
        rw [placeOrder_neg, placeOrder_mul F K P hu h2]
      have h5 := placeOrder_derivative_ge_sub_one F K hcond0 hcond hmon hmono D hD hDmap P hu h1
      have h6 := placeOrder_derivative_ge_sub_one F K hcond0 hcond hmon hmono D hD hDmap P hy h2
      rw [h3, h4] at hmin
      simp only [sub_eq_add_neg] at hmin ⊢
      omega

/-! ## 三值算术 -/

/-- 三值配平的纯算术引理：`vc ≥ min va vb`，`va ≠ vb` 时 `vc = min va vb`。 -/
theorem conductor_local_bound_arith (va vb vc n w : ℤ)
    (hvc : vc ≥ min va vb)
    (hvc2 : va ≠ vb → vc = min va vb)
    (h1 : va ≠ vb → w ≥ va + vb - 1 - n)
    (h2 : va = vb → w ≥ va + vc - 1 - n) :
    n + w ≥ max va (max vb vc) + min va (min vb vc) - 1 := by
  rcases eq_or_ne va vb with hab | hab
  · have hleb : vb ≤ vc := by
      rw [hab, min_self] at hvc
      exact hvc
    have h3 : max va (max vb vc) = vc := by
      rw [max_eq_right hleb, hab, max_eq_right hleb]
    have h4 : min va (min vb vc) = va := by
      rw [min_eq_left hleb, ← hab, min_self]
    rw [h3, h4]
    linarith [h2 hab]
  · have h5 : vc = min va vb := hvc2 hab
    have h6 : max va (max vb vc) = max va vb := by
      rw [h5, ← max_assoc, max_eq_left min_le_max]
    have h7 : min va (min vb vc) = min va vb := by
      rw [h5, ← min_assoc, min_self]
    have h8 : max va vb + min va vb = va + vb := by omega
    rw [h6, h7]
    linarith [h1 hab]

/-- 三值全等判别：`max − min = 0 ↔ 三值相等`。 -/
theorem three_eq_iff_spread_zero (va vb vc : ℤ) :
    (max va (max vb vc) - min va (min vb vc) = 0 ↔ va = vb ∧ vb = vc) := by
  constructor
  · intro h
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    subst h1
    subst h2
    simp

/-! ## 有限位置导子化局部界 -/

/-- **有限位置导子化局部界**：`E = differentDivisor` 时装配定理所需的逐位置不等式
在有限位置成立。 -/
theorem finitePlace_localBound_conductor
    (hcond0 : cond ≠ 0) (hcond : cond ∈ conductor F[X] θ)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0) (P : FinitePlace F K) :
    (enlargedDifferentExponent F K θ cond P : ℤ) +
        trueDivisorFinsupp F K W (Sum.inl P) ≥
      localBoundDivisor F K a b c (Sum.inl P) := by
  classical
  have hsum : a + b ≠ 0 := by rintro hh; exact hc (hab ▸ hh)
  have hvcv' : placeOrder F K P c ≥ min (placeOrder F K P a) (placeOrder F K P b) := by
    have := placeOrder_add_ge_min F K P hsum
    rw [hab] at this
    exact this
  simp only [localBoundDivisor, Finsupp.add_apply, Finsupp.neg_apply,
    divisorMax_apply, divisorMin_apply, divisorRadical_apply, divisorSpread_apply,
    trueDivisorFinsupp_inl F K a P, trueDivisorFinsupp_inl F K b P,
    trueDivisorFinsupp_inl F K c P, trueDivisorFinsupp_inl F K W P,
    principalDivisor_eq_placeOrder F K P hW0, principalDivisor_eq_placeOrder F K P ha,
    principalDivisor_eq_placeOrder F K P hb, principalDivisor_eq_placeOrder F K P hc]
  set n : ℤ := (enlargedDifferentExponent F K θ cond P : ℤ) with hn
  set va := placeOrder F K P a with hva
  set vb := placeOrder F K P b with hvb
  set vc := placeOrder F K P c with hvc
  have hvcv : vc ≥ min va vb := hvcv'
  rcases eq_or_ne (max va (max vb vc) - min va (min vb vc)) 0 with hs | hs
  · -- P ∉ S：三值全等，单位界
    rw [if_pos hs]
    obtain ⟨h1, h2⟩ := (three_eq_iff_spread_zero va vb vc).mp hs
    have hu : a / c ≠ 0 := div_ne_zero ha hc
    have hWu : c * D a - a * D c = c ^ 2 * D (a / c) := by
      rw [IsDerivation.map_div D hD ha hc]
      field_simp [hc]
    have hDinv : D (a / c) ≠ 0 := by
      intro hh
      rw [hW, hWu, hh, mul_zero] at hW0
      exact hW0 rfl
    have hvcva : va = vc := h1.trans h2
    have hvu : placeOrder F K P (a / c) = 0 := by
      rw [div_eq_mul_inv, placeOrder_mul F K P ha (inv_ne_zero hc), placeOrder_inv]
      have h1' : placeOrder F K P a = va := rfl
      have h2' : placeOrder F K P c = vc := rfl
      rw [h1', h2']
      omega
    have hdu : placeOrder F K P (D (a / c)) ≥ -n :=
      placeOrder_derivative_unit_ge F K hcond0 hcond hmon hmono D hD hDmap P hu hvu
    have hWv : placeOrder F K P (c ^ 2 * D (a / c)) =
        2 * vc + placeOrder F K P (D (a / c)) := by
      rw [placeOrder_mul F K P (pow_ne_zero 2 hc) hDinv, placeOrder_pow F K P hc 2, hvc]
      ring
    have hmax : max va (max vb vc) = vc := by
      rw [h1, h2]
      simp
    have hmin : min va (min vb vc) = vc := by
      rw [h1, h2]
      simp
    rw [hW, hWu, hWv, hmax, hmin]
    omega
  · -- P ∈ S：根基 = 1
    rw [if_neg hs]
    refine conductor_local_bound_arith va vb vc n (placeOrder F K P W)
      hvcv ?_ ?_ ?_
    · intro hne
      exact placeOrderFull_eq_min_of_ne F K ha hb hab hc (Sum.inl P)
        (by simpa [hva, hvb] using hne)
    · intro hne
      have hpair : c * D a - a * D c = D a * b - a * D b :=
        (wronskian_three_pairings D hD hab).1
      have hW' : W = b * D a - a * D b := by
        rw [hW, hpair]
        ring
      have := wronskian_pair_ge F K hcond0 hcond hmon hmono D hD hDmap P ha hb hW' hW0
      simpa [hva, hvb] using this
    · intro heq
      have := wronskian_pair_ge F K hcond0 hcond hmon hmono D hD hDmap P ha hc hW hW0
      simpa [hva, hvc] using this


end

end Conductorized

end FormalDerivative
