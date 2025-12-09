import FormalDerivative.Algebra.FunctionFieldDifferentTrace
import FormalDerivative.Algebra.FunctionFieldDerivativeOrder

/-!
# 迹积分性逆桥：锐局部界推出迹对偶成员

`FunctionFieldDifferentTrace` 已完成正向桥：迹对偶成员推出逐位置锐局部界

`ord_P(x) ≥ − v_P(𝔇)`。

本文件补上逆向桥。核心是两条：

1. **无极点 ⇒ 整**：若 `y` 在所有有限位置处阶非负，则 `y` 是 `F[X]` 上的整元素。
   证明直接把阶非负翻成所有 height-one 赋值 `≤ 1`，再用 Mathlib 的
   `HeightOneSpectrum.mem_integers_of_valuation_le_one`（其内部路线正是
   Dedekind 理想分解 `(d) ∣ (n)`）得到 `y` 落在 `algebraMap O_K K` 的像中。
2. **逐位置锐局部界 ⇒ 迹对偶成员**：给定 `ord_P(x) ≥ − v_P(𝔇)`，对任意
   `δ ∈ 𝔇`，有 `ord_P(x · δ) = ord_P(x) + ord_P(δ) ≥ 0`，由 1 得 `x · δ` 整，
   从而 `x · 𝔇 ⊆ 1`，即 `x ∈ 𝔇⁻¹ = (dual 1)`，也就是迹对偶成员。

由此得到有限图形式的等价刻画
`Tr(Dz · b) ∈ F[X] (∀ b ∈ O_K) ↔ ∀ P, ord_P(Dz) ≥ − v_P(𝔇)`。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 2000000

/-! ## 无极点 ⇒ 整 -/

/-- **无极点 ⇒ 整**：若 `y` 在每个有限位置处的阶非负，则 `y` 整于 `F[X]`。 -/
theorem isIntegral_of_forall_placeOrder_nonneg {y : K}
    (h : ∀ P : FinitePlace F K, 0 ≤ placeOrder F K P y) :
    IsIntegral F[X] y := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact isIntegral_zero
  · refine (IsIntegralClosure.isIntegral_iff (A := ringOfIntegers F K)).mpr ?_
    exact IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K y
      (fun P => (placeOrder_nonneg_iff_valuation_le_one F K P hy).mp (h P))

/-! ## 逐位置锐局部界 ⇒ 迹对偶成员 -/

/-- **逐位置锐局部界 ⇒ 迹对偶成员**：若 `ord_P(x) ≥ − v_P(𝔇)` 对所有有限位置成立，
则 `x` 属于迹对偶 `1ᵛ`。 -/
theorem mem_traceDual_of_placeOrder_ge {x : K}
    (hx : ∀ P : FinitePlace F K, placeOrder F K P x ≥ -(differentExponent F K P : ℤ)) :
    x ∈ Submodule.traceDual F[X] F⟮X⟯ (1 : Submodule (ringOfIntegers F K) K) := by
  classical
  rw [← FractionalIdeal.coeToSubmodule_dual_one, FractionalIdeal.mem_coeToSubmodule,
    dual_one_eq_differentIdeal_inv,
    FractionalIdeal.mem_inv_iff (differentIdeal_coe_ne_zero F K)]
  intro y hy
  rw [FractionalIdeal.mem_coeIdeal] at hy
  obtain ⟨δ, hδmem, rfl⟩ := hy
  by_cases hδ0 : δ = 0
  · rw [hδ0, map_zero, mul_zero]
    exact Submodule.zero_mem _
  have hδK : (algebraMap (ringOfIntegers F K) K δ) ≠ 0 := fun h =>
    hδ0 (IsFractionRing.injective (ringOfIntegers F K) K (by simpa using h))
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]
    exact Submodule.zero_mem _
  refine (FractionalIdeal.mem_one_iff (nonZeroDivisors (ringOfIntegers F K))).mpr ?_
  have hInt : IsIntegral F[X] (x * algebraMap (ringOfIntegers F K) K δ) := by
    refine isIntegral_of_forall_placeOrder_nonneg F K ?_
    intro P
    rw [placeOrder_mul F K P hx0 hδK]
    have hvdvd : P.asIdeal ^ differentExponent F K P ∣
        differentIdeal F[X] (ringOfIntegers F K) := by
      rw [differentExponent]
      exact pow_multiplicity_dvd P.asIdeal _
    have hδP : δ ∈ P.asIdeal ^ differentExponent F K P :=
      (Ideal.dvd_iff_le.mp hvdvd) hδmem
    have hspan : P.asIdeal ^ differentExponent F K P ∣ Ideal.span {δ} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hδP)
    have hspan_ne : Ideal.span {δ} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hδ0
    have hfin : FiniteMultiplicity P.asIdeal (Ideal.span {δ}) :=
      FiniteMultiplicity.of_not_isUnit (Ideal.isUnit_iff.not.mpr P.isPrime.ne_top) hspan_ne
    have hle : differentExponent F K P ≤ multiplicity P.asIdeal (Ideal.span {δ}) :=
      hfin.le_multiplicity_of_pow_dvd hspan
    rw [placeOrder_algebraMap_eq_multiplicity F K P hδ0]
    have h1 := hx P
    have h2 : (differentExponent F K P : ℤ) ≤
        (multiplicity P.asIdeal (Ideal.span {δ}) : ℤ) := Nat.cast_le.mpr hle
    linarith
  exact (IsIntegralClosure.isIntegral_iff (A := ringOfIntegers F K)).mp hInt

/-! ## 等价刻画 -/

/-- **有限图形式等价**：`D z` 与所有整元素的迹积都在 `F[X]` 中，当且仅当
`D z` 在每个有限位置处满足锐局部界 `ord_P(D z) ≥ − v_P(𝔇)`。

正向用已有的 `placeOrder_derivative_ge_neg_differentExponent_of_trace_integral`，
逆向用 `mem_traceDual_of_placeOrder_ge` 与迹对偶的展开。 -/
theorem trace_integral_iff_local_bound (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (z : ringOfIntegers F K) :
    (∀ b : ringOfIntegers F K,
      Algebra.trace F⟮X⟯ K (D (z : K) * (b : K)) ∈ (algebraMap F[X] F⟮X⟯).range)
    ↔ (∀ P : FinitePlace F K, placeOrder F K P (D (z : K)) ≥ -(differentExponent F K P : ℤ)) := by
  constructor
  · intro h P
    exact placeOrder_derivative_ge_neg_differentExponent_of_trace_integral F K D hD hDmap z h P
  · intro h b
    have hDz : D (z : K) ∈
        Submodule.traceDual F[X] F⟮X⟯ (1 : Submodule (ringOfIntegers F K) K) :=
      mem_traceDual_of_placeOrder_ge F K h
    rw [Submodule.mem_traceDual] at hDz
    have hb1 : (b : K) ∈ (1 : Submodule (ringOfIntegers F K) K) :=
      Submodule.mem_one.mpr ⟨b, rfl⟩
    have htr := hDz (b : K) hb1
    rwa [Algebra.traceForm_apply] at htr

end

end FormalDerivative
