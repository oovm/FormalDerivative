import FormalDerivative.Algebra.FunctionFieldTraceDualGeneral
import FormalDerivative.Algebra.FunctionFieldInfinityLocalBound
import FormalDerivative.Algebra.FunctionFieldSharpMason

/-!
# 无穷远（倒数）图的锐局部界链（去 conductor 损失，迹积分性版本）

把倒数图单原素链 `FunctionFieldInfinityDerivativeOrder` /
`FunctionFieldInfinityLocalBound` 的假设从「单原素 `θ` + `hmon` + `hmono`」换成
迹积分性

`htr : ∀ z b ∈ O_{K,∞}, Tr_{K/F(Y)}(Δ z · b) ∈ F[Y]`（`Δ = −X²·D`），
结论保持**锐**指数 `infinityDifferentExponent F K Q`，并把装配所需无穷远修正除子
换成典范锐 `infinityEinftySharp`（无单原素数据）。

链条与 `FunctionFieldSharpLocalBound`（有限图）完全平行：

* 基础积分界 `integral_bound`；
* 单位界 `infinityOrder_reciprocalDerivation_unit_ge`；
* 整数环元素界 `infinityOrder_reciprocalDerivation_integers_ge_sub_one`；
* 一般元素界 `infinityOrder_reciprocalDerivation_ge_sub_one`；
* Wronskian 配对界 `wronskian_pair_ge_infinity`；
* 无穷远位置局部界 `infinityPlace_localBound_sharp`；
* 两图迹积分性 ⇒ 经典形式锐 Mason `mason_sharp_of_trace_integral_both`。
-/

namespace FormalDerivative
namespace SharpInfinity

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

/-! ## 基础积分界 -/

/-- 迹积分性给出的倒数图整数环锐积分界（逐位置形式）。 -/
theorem integral_bound
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (htr : ∀ z b : InfinityIntegers F K,
      Algebra.trace ↥(infinityChartField F K) K
        (reciprocalDerivation F K D (z : K) * (b : K)) ∈
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)).range) :
    ∀ (z : InfinityIntegers F K) (Q : InfinityPlace F K),
      infinityOrder F K Q (reciprocalDerivation F K D (z : K)) ≥
        -(infinityDifferentExponent F K Q : ℤ) :=
  fun z Q => infinityOrder_reciprocalDerivation_ge_neg_of_trace_integral F K D hD hDmap z
    (fun b => htr z b) Q

/-! ## 单位界 -/

/-- **单位界（倒数导子，锐）**：`ord_Q(u) = 0` 时 `ord_Q(Δ u) ≥ − v_Q(𝔇')`。 -/
theorem infinityOrder_reciprocalDerivation_unit_ge
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (htr : ∀ z b : InfinityIntegers F K,
      Algebra.trace ↥(infinityChartField F K) K
        (reciprocalDerivation F K D (z : K) * (b : K)) ∈
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)).range)
    (Q : InfinityPlace F K) {u : K} (hu : u ≠ 0)
    (hu0 : infinityOrder F K Q u = 0) :
    infinityOrder F K Q (reciprocalDerivation F K D u) ≥
      -(infinityDifferentExponent F K Q : ℤ) := by
  classical
  set Δ := reciprocalDerivation F K D
  have hΔ : IsDerivation Δ := isDerivation_reciprocalDerivation F K D hD
  obtain ⟨n, d, hnd⟩ := exists_local_fraction_infinity F K Q hu (by rw [hu0])
  have hdP : (d : InfinityIntegers F K) ∉ Q.asIdeal :=
    Ideal.mem_primeCompl_iff.mp d.prop
  have hdnz : (d : InfinityIntegers F K) ≠ 0 := fun h =>
    hdP (by rw [h]; exact Ideal.zero_mem _)
  have hdK : (d : K) ≠ 0 := fun h => hdnz
    ((IsFractionRing.injective (InfinityIntegers F K) K).eq_iff.mp (by simpa using h))
  have hnK : (n : K) ≠ 0 := fun h => hu
    ((eq_zero_or_eq_zero_of_mul_eq_zero (by rw [hnd, h])).resolve_right hdK)
  have hu' : u = (n : K) / (d : K) := by
    rw [div_eq_mul_inv, ← hnd]
    field_simp [hdK]
  have hnotdvd : ¬ Q.asIdeal ∣ Ideal.span {(d : InfinityIntegers F K)} := by
    intro hdiv
    exact hdP ((Ideal.dvd_iff_le.mp hdiv)
      (Ideal.subset_span (Set.mem_singleton (d : InfinityIntegers F K))))
  have hdv : infinityOrder F K Q (d : K) = 0 := by
    show infinityOrder F K Q
        (algebraMap (InfinityIntegers F K) K (d : InfinityIntegers F K)) = 0
    rw [infinityOrder_algebraMap_eq_multiplicity F K Q hdnz,
      multiplicity_eq_zero_of_not_dvd hnotdvd]
    simp
  have hnv : infinityOrder F K Q (n : K) = 0 := by
    rw [← hnd, infinityOrder_mul F K Q hu hdK, hu0, hdv, add_zero]
  have hDn : infinityOrder F K Q (Δ (n : K)) ≥ -(infinityDifferentExponent F K Q : ℤ) :=
    integral_bound F K D hD hDmap htr n Q
  have hDd : infinityOrder F K Q (Δ (d : K)) ≥ -(infinityDifferentExponent F K Q : ℤ) :=
    integral_bound F K D hD hDmap htr d Q
  rw [hu', IsDerivation.map_div Δ hΔ hnK hdK]
  by_cases hnum : Δ (n : K) * (d : K) - (n : K) * Δ (d : K) = 0
  · rw [hnum, zero_div, infinityOrder_zero]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)
  · have hsq : infinityOrder F K Q ((d : K) ^ 2) = 0 := by
      rw [show (d : K) ^ 2 = (d : K) * (d : K) by rw [pow_two],
        infinityOrder_mul F K Q hdK hdK, hdv, add_zero]
    rw [div_eq_mul_inv,
      infinityOrder_mul F K Q hnum (inv_ne_zero (pow_ne_zero 2 hdK)),
      infinityOrder_inv F K Q ((d : K) ^ 2), hsq, neg_zero, add_zero]
    have hmain : infinityOrder F K Q (Δ (n : K) * (d : K) - (n : K) * Δ (d : K)) ≥
        -(infinityDifferentExponent F K Q : ℤ) := by
      by_cases h1 : Δ (n : K) = 0
      · rw [h1, zero_mul, zero_sub, infinityOrder_neg]
        by_cases h2 : Δ (d : K) = 0
        · rw [h2, mul_zero, infinityOrder_zero]
          exact neg_nonpos.mpr (Int.natCast_nonneg _)
        · rw [infinityOrder_mul F K Q hnK h2, hnv, zero_add]
          exact hDd
      · by_cases h2 : (n : K) * Δ (d : K) = 0
        · rw [h2, sub_zero]
          rw [infinityOrder_mul F K Q h1 hdK, hdv, add_zero]
          exact hDn
        · have ht1 : Δ (n : K) * (d : K) ≠ 0 := mul_ne_zero h1 hdK
          have hge1 : -(infinityDifferentExponent F K Q : ℤ) ≤
              infinityOrder F K Q (Δ (n : K) * (d : K)) := by
            rw [infinityOrder_mul F K Q h1 hdK, hdv, add_zero]
            exact hDn
          have hge2 : -(infinityDifferentExponent F K Q : ℤ) ≤
              infinityOrder F K Q (-((n : K) * Δ (d : K))) := by
            rw [infinityOrder_neg]
            by_cases h3 : Δ (d : K) = 0
            · rw [h3, mul_zero, infinityOrder_zero]
              exact neg_nonpos.mpr (Int.natCast_nonneg _)
            · rw [infinityOrder_mul F K Q hnK h3, hnv, zero_add]
              exact hDd
          have hsum : Δ (n : K) * (d : K) + -((n : K) * Δ (d : K)) ≠ 0 := by
            rintro hh
            rw [add_eq_zero_iff_eq_neg] at hh
            exact hnum (sub_eq_zero.mpr (by simpa using hh))
          have hmin := infinityOrder_add_ge_min F K Q
            (x := Δ (n : K) * (d : K)) (y := -((n : K) * Δ (d : K))) hsum
          have hge : -(infinityDifferentExponent F K Q : ℤ) ≤
              min (infinityOrder F K Q (Δ (n : K) * (d : K)))
                (infinityOrder F K Q (-((n : K) * Δ (d : K)))) := le_min hge1 hge2
          have hrew : Δ (n : K) * (d : K) - (n : K) * Δ (d : K) =
              Δ (n : K) * (d : K) + -((n : K) * Δ (d : K)) := by abel
          rw [hrew]
          linarith
    exact hmain

/-! ## C 精化与一般元素界 -/

/-- **C 精化（倒数导子，锐）**：`z ∈ C`、`Δ z ≠ 0` 时
`ord_Q(Δ z) ≥ ord_Q(z) − 1 − v_Q(𝔇')`。 -/
theorem infinityOrder_reciprocalDerivation_integers_ge_sub_one
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (htr : ∀ z b : InfinityIntegers F K,
      Algebra.trace ↥(infinityChartField F K) K
        (reciprocalDerivation F K D (z : K) * (b : K)) ∈
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)).range)
    (Q : InfinityPlace F K) (z : InfinityIntegers F K)
    (hz : reciprocalDerivation F K D (z : K) ≠ 0) :
    infinityOrder F K Q (reciprocalDerivation F K D (z : K)) ≥
      infinityOrder F K Q (z : K) - 1 - (infinityDifferentExponent F K Q : ℤ) := by
  classical
  set Δ := reciprocalDerivation F K D
  have hΔ : IsDerivation Δ := isDerivation_reciprocalDerivation F K D hD
  obtain ⟨t, ht1⟩ := exists_uniformizer_infinity F K Q
  have hz0 : z ≠ 0 := fun h => hz (by rw [h]; exact hΔ.map_zero)
  have htK : (t : K) ≠ 0 := fun h => by
    rw [h, infinityOrder_zero] at ht1
    simp at ht1
  set m : ℕ := multiplicity Q.asIdeal (Ideal.span {z}) with hmdef
  have hvz : infinityOrder F K Q (z : K) = (m : ℤ) :=
    infinityOrder_algebraMap_eq_multiplicity F K Q hz0
  have htv : infinityOrder F K Q ((t : K) ^ m) = (m : ℤ) := by
    rw [infinityOrder_pow F K Q htK m, ht1, mul_one]
  set u : K := (z : K) / (t : K) ^ m with hudef
  have hu0 : u ≠ 0 := div_ne_zero (by simpa using hz0) (pow_ne_zero _ htK)
  have hut : infinityOrder F K Q u = 0 := by
    rw [hudef, div_eq_mul_inv,
      infinityOrder_mul F K Q (by simpa using hz0) (inv_ne_zero (pow_ne_zero _ htK)),
      infinityOrder_inv, htv, hvz]
    abel
  have hz' : (z : K) = (t : K) ^ m * u := by
    rw [hudef]
    field_simp [pow_ne_zero _ htK]
  have hDz : Δ (z : K) = Δ ((t : K) ^ m) * u + (t : K) ^ m * Δ u := by
    rw [hz', hΔ.map_mul]
  have hDt : infinityOrder F K Q (Δ (t : K)) ≥ -(infinityDifferentExponent F K Q : ℤ) :=
    integral_bound F K D hD hDmap htr t Q
  have hDu : infinityOrder F K Q (Δ u) ≥ -(infinityDifferentExponent F K Q : ℤ) :=
    infinityOrder_reciprocalDerivation_unit_ge F K D hD hDmap htr Q hu0 hut
  rw [hvz, hDz]
  by_cases h1 : Δ ((t : K) ^ m) = 0
  · have hDu0 : Δ u ≠ 0 := by
      intro hh
      rw [hDz, h1, zero_mul, hh, mul_zero, add_zero] at hz
      exact hz rfl
    rw [h1, zero_mul, zero_add, infinityOrder_mul F K Q (pow_ne_zero _ htK) hDu0, htv]
    omega
  · have hvt : (m : ℤ) - 1 - (infinityDifferentExponent F K Q : ℤ) ≤
        infinityOrder F K Q (Δ ((t : K) ^ m)) := by
      have hpow : Δ ((t : K) ^ m) = ((m : ℕ) : K) * (t : K) ^ (m - 1) * Δ (t : K) :=
        hΔ.map_pow _ m
      rcases Nat.eq_zero_or_pos m with hm | hm
      · rw [hm, pow_zero, hΔ.map_one] at h1
        exact absurd rfl h1
      · have hmK : ((m : ℕ) : K) ≠ 0 := by
          intro hh
          rw [hh, zero_mul, zero_mul] at hpow
          exact h1 hpow
        have hDt0 : Δ (t : K) ≠ 0 := by
          intro hh
          rw [hpow, hh, mul_zero] at h1
          exact h1 rfl
        have hcast : ((m : ℕ) : K) =
            algebraMap (InfinityIntegers F K) K (m : InfinityIntegers F K) := rfl
        have hmO : (m : InfinityIntegers F K) ≠ 0 := fun hh => hmK
          (by rw [hcast, hh, map_zero])
        have hvm : (0 : ℤ) ≤ infinityOrder F K Q ((m : ℕ) : K) := by
          rw [hcast, infinityOrder_algebraMap_eq_multiplicity F K Q hmO]
          exact_mod_cast Nat.zero_le _
        have hvtm : infinityOrder F K Q ((t : K) ^ (m - 1)) = ((m - 1 : ℕ) : ℤ) := by
          rw [infinityOrder_pow F K Q htK, ht1, mul_one]
        rw [hpow,
          infinityOrder_mul F K Q (mul_ne_zero hmK (pow_ne_zero _ htK)) hDt0,
          infinityOrder_mul F K Q hmK (pow_ne_zero _ htK), hvtm]
        omega
    by_cases h2 : Δ u = 0
    · rw [h2, mul_zero, add_zero, infinityOrder_mul F K Q h1 hu0, hut, add_zero]
      omega
    · have hmin := infinityOrder_add_ge_min F K Q
        (x := Δ ((t : K) ^ m) * u) (y := (t : K) ^ m * Δ u)
        (by rintro hh; exact hz (hDz.trans hh))
      have h1v : (m : ℤ) - 1 - (infinityDifferentExponent F K Q : ℤ) ≤
          infinityOrder F K Q (Δ ((t : K) ^ m) * u) := by
        rw [infinityOrder_mul F K Q h1 hu0, hut, add_zero]
        exact hvt
      have h2v : (m : ℤ) - 1 - (infinityDifferentExponent F K Q : ℤ) ≤
          infinityOrder F K Q ((t : K) ^ m * Δ u) := by
        rw [infinityOrder_mul F K Q (pow_ne_zero _ htK) h2, htv]
        omega
      have hge : (m : ℤ) - 1 - (infinityDifferentExponent F K Q : ℤ) ≤
          min (infinityOrder F K Q (Δ ((t : K) ^ m) * u))
            (infinityOrder F K Q ((t : K) ^ m * Δ u)) := le_min h1v h2v
      linarith

/-- **一般元素界（非负阶，倒数导子，锐）**：`ord_Q(y) ≥ 0`、`Δ y ≠ 0` 时
`ord_Q(Δ y) ≥ ord_Q(y) − 1 − v_Q(𝔇')`。 -/
theorem infinityOrder_reciprocalDerivation_ge_sub_one_of_nonneg
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (htr : ∀ z b : InfinityIntegers F K,
      Algebra.trace ↥(infinityChartField F K) K
        (reciprocalDerivation F K D (z : K) * (b : K)) ∈
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)).range)
    (Q : InfinityPlace F K) {y : K} (hy : y ≠ 0)
    (hdy : reciprocalDerivation F K D y ≠ 0)
    (hy0 : (0 : ℤ) ≤ infinityOrder F K Q y) :
    infinityOrder F K Q (reciprocalDerivation F K D y) ≥
      infinityOrder F K Q y - 1 - (infinityDifferentExponent F K Q : ℤ) := by
  classical
  set Δ := reciprocalDerivation F K D
  have hΔ : IsDerivation Δ := isDerivation_reciprocalDerivation F K D hD
  obtain ⟨n, d, hnd⟩ := exists_local_fraction_infinity F K Q hy hy0
  have hdP : (d : InfinityIntegers F K) ∉ Q.asIdeal :=
    Ideal.mem_primeCompl_iff.mp d.prop
  have hdnz : (d : InfinityIntegers F K) ≠ 0 := fun h =>
    hdP (by rw [h]; exact Ideal.zero_mem _)
  have hdK : (d : K) ≠ 0 := fun h => hdnz
    ((IsFractionRing.injective (InfinityIntegers F K) K).eq_iff.mp (by simpa using h))
  have hnK : (n : K) ≠ 0 := fun h => hy
    ((eq_zero_or_eq_zero_of_mul_eq_zero (by rw [hnd, h])).resolve_right hdK)
  have hdv0 : infinityOrder F K Q (d : K) = 0 := by
    show infinityOrder F K Q
        (algebraMap (InfinityIntegers F K) K (d : InfinityIntegers F K)) = 0
    rw [infinityOrder_algebraMap_eq_multiplicity F K Q hdnz,
      multiplicity_eq_zero_of_not_dvd]
    · rfl
    · intro hdiv
      exact hdP ((Ideal.dvd_iff_le.mp hdiv)
        (Ideal.subset_span (Set.mem_singleton (d : InfinityIntegers F K))))
  have hnv : infinityOrder F K Q (n : K) = infinityOrder F K Q y := by
    have := infinityOrder_mul F K Q hy hdK
    rw [hnd, hdv0, add_zero] at this
    linarith
  have hDd : infinityOrder F K Q (Δ (d : K)) ≥ -(infinityDifferentExponent F K Q : ℤ) :=
    integral_bound F K D hD hDmap htr d Q
  have hDn : Δ (n : K) ≠ 0 → infinityOrder F K Q (Δ (n : K)) ≥
      infinityOrder F K Q (n : K) - 1 - (infinityDifferentExponent F K Q : ℤ) :=
    infinityOrder_reciprocalDerivation_integers_ge_sub_one F K D hD hDmap htr Q n
  have hy' : y = (n : K) / (d : K) := by
    rw [div_eq_mul_inv, ← hnd]
    field_simp [hdK]
  have hnum : Δ (n : K) * (d : K) - (n : K) * Δ (d : K) ≠ 0 := by
    intro hh
    apply hdy
    rw [hy', IsDerivation.map_div Δ hΔ hnK hdK, hh, zero_div]
  rw [hy', IsDerivation.map_div Δ hΔ hnK hdK, div_eq_mul_inv,
    infinityOrder_mul F K Q hnum (inv_ne_zero (pow_ne_zero 2 hdK)),
    infinityOrder_inv F K Q ((d : K) ^ 2)]
  have hv2 : infinityOrder F K Q ((d : K) ^ 2) = 0 := by
    rw [show (d : K) ^ 2 = (d : K) * (d : K) by rw [pow_two],
      infinityOrder_mul F K Q hdK hdK, hdv0, add_zero]
  rw [hv2, neg_zero, add_zero]
  have hdiv0 : infinityOrder F K Q ((n : K) / (d : K)) = infinityOrder F K Q (n : K) := by
    rw [div_eq_mul_inv, infinityOrder_mul F K Q hnK (inv_ne_zero hdK),
      infinityOrder_inv, hdv0, neg_zero, add_zero]
  rw [hdiv0]
  by_cases h1 : Δ (n : K) = 0
  · rw [h1, zero_mul, zero_sub, infinityOrder_neg]
    have h2 : Δ (d : K) ≠ 0 := by
      intro hh
      rw [hh, mul_zero, sub_zero] at hnum
      exact hnum (by rw [h1, zero_mul])
    rw [infinityOrder_mul F K Q hnK h2]
    have := hDd
    omega
  · by_cases h2 : Δ (d : K) = 0
    · rw [h2, mul_zero, sub_zero, infinityOrder_mul F K Q h1 hdK, hdv0, add_zero]
      have := hDn h1
      omega
    · have hmin := infinityOrder_add_ge_min F K Q
        (x := Δ (n : K) * (d : K)) (y := -((n : K) * Δ (d : K)))
        (by intro hh; rw [add_eq_zero_iff_eq_neg, neg_neg] at hh; exact hnum (sub_eq_zero.mpr hh))
      have h1v : infinityOrder F K Q (n : K) - 1 - (infinityDifferentExponent F K Q : ℤ) ≤
          infinityOrder F K Q (Δ (n : K) * (d : K)) := by
        rw [infinityOrder_mul F K Q h1 hdK, hdv0, add_zero]
        exact hDn h1
      have h2v : infinityOrder F K Q (n : K) - 1 - (infinityDifferentExponent F K Q : ℤ) ≤
          infinityOrder F K Q (-((n : K) * Δ (d : K))) := by
        rw [infinityOrder_neg, infinityOrder_mul F K Q hnK h2]
        have := hDd
        omega
      have hge : infinityOrder F K Q (n : K) - 1 - (infinityDifferentExponent F K Q : ℤ) ≤
          min (infinityOrder F K Q (Δ (n : K) * (d : K)))
            (infinityOrder F K Q (-((n : K) * Δ (d : K)))) := le_min h1v h2v
      have hrew : Δ (n : K) * (d : K) - (n : K) * Δ (d : K) =
          Δ (n : K) * (d : K) + -((n : K) * Δ (d : K)) := by abel
      rw [hrew]
      linarith

/-- **一般元素界（倒数导子，锐）**：`Δ y ≠ 0` 时
`ord_Q(Δ y) ≥ ord_Q(y) − 1 − v_Q(𝔇')`。 -/
theorem infinityOrder_reciprocalDerivation_ge_sub_one
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (htr : ∀ z b : InfinityIntegers F K,
      Algebra.trace ↥(infinityChartField F K) K
        (reciprocalDerivation F K D (z : K) * (b : K)) ∈
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)).range)
    (Q : InfinityPlace F K) {y : K} (hy : y ≠ 0)
    (hdy : reciprocalDerivation F K D y ≠ 0) :
    infinityOrder F K Q (reciprocalDerivation F K D y) ≥
      infinityOrder F K Q y - 1 - (infinityDifferentExponent F K Q : ℤ) := by
  classical
  set Δ := reciprocalDerivation F K D
  have hΔ : IsDerivation Δ := isDerivation_reciprocalDerivation F K D hD
  by_cases hy0 : (0 : ℤ) ≤ infinityOrder F K Q y
  · exact infinityOrder_reciprocalDerivation_ge_sub_one_of_nonneg F K D hD hDmap htr
      Q hy hdy hy0
  · have hy1 : infinityOrder F K Q y⁻¹ = -infinityOrder F K Q y := infinityOrder_inv F K Q y
    have hdinv : Δ (y⁻¹) ≠ 0 := by
      intro hh
      have h1 : Δ (y * y⁻¹) = Δ y * y⁻¹ + y * Δ (y⁻¹) := hΔ.map_mul y (y⁻¹)
      rw [mul_inv_cancel₀ hy, hΔ.map_one] at h1
      rw [hh, mul_zero, add_zero] at h1
      exact hdy (mul_eq_zero.mp h1.symm |>.resolve_right (inv_ne_zero hy))
    have hneg : (0 : ℤ) ≤ infinityOrder F K Q y⁻¹ := by
      rw [hy1]; omega
    have h := infinityOrder_reciprocalDerivation_ge_sub_one_of_nonneg F K D hD hDmap htr
      Q (inv_ne_zero hy) hdinv hneg
    have hDy : Δ y = -(y ^ 2) * Δ (y⁻¹) := by
      have h1 : Δ (y * y⁻¹) = Δ y * y⁻¹ + y * Δ (y⁻¹) := hΔ.map_mul y (y⁻¹)
      rw [mul_inv_cancel₀ hy, hΔ.map_one] at h1
      have h1' : Δ y * y⁻¹ + y * Δ (y⁻¹) = 0 := h1.symm
      have h2 : Δ y * y⁻¹ = -(y * Δ (y⁻¹)) := by linear_combination h1'
      calc Δ y = Δ y * 1 := (mul_one _).symm
        _ = Δ y * (y⁻¹ * y) := by rw [inv_mul_cancel₀ hy]
        _ = (Δ y * y⁻¹) * y := by ring
        _ = -(y * Δ (y⁻¹)) * y := by rw [h2]
        _ = -(y ^ 2) * Δ (y⁻¹) := by ring
    have hy2 : infinityOrder F K Q (y ^ 2) = 2 * infinityOrder F K Q y :=
      infinityOrder_pow F K Q hy 2
    rw [hDy, infinityOrder_mul F K Q (neg_ne_zero.mpr (pow_ne_zero 2 hy)) hdinv,
      infinityOrder_neg, hy2]
    rw [hy1] at h
    unfold Δ at ⊢
    omega

/-! ## Δ-Wronskian 配对界 -/

/-- **配对界（倒数导子，锐）**：`W' = y·Δu − u·Δy`、`W' ≠ 0` 时
`ord_Q(W') ≥ ord_Q(u) + ord_Q(y) − 1 − v_Q(𝔇')`。 -/
theorem wronskian_pair_ge_infinity
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (htr : ∀ z b : InfinityIntegers F K,
      Algebra.trace ↥(infinityChartField F K) K
        (reciprocalDerivation F K D (z : K) * (b : K)) ∈
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)).range)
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
    have := infinityOrder_reciprocalDerivation_ge_sub_one F K D hD hDmap htr Q hy h2
    omega
  · by_cases h2 : reciprocalDerivation F K D y = 0
    · rw [h2, mul_zero, sub_zero, infinityOrder_mul F K Q hy h1]
      have := infinityOrder_reciprocalDerivation_ge_sub_one F K D hD hDmap htr Q hu h1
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
      have h5 := infinityOrder_reciprocalDerivation_ge_sub_one F K D hD hDmap htr Q hu h1
      have h6 := infinityOrder_reciprocalDerivation_ge_sub_one F K D hD hDmap htr Q hy h2
      rw [h3, h4] at hmin
      simp only [sub_eq_add_neg] at hmin ⊢
      omega

/-! ## 无穷远位置局部界 -/

/-- **无穷远位置锐局部界**：装配定理所需的逐位置不等式在无穷远位置成立，
无穷远修正除子取典范锐 `infinityEinftySharp`，无 conductor 损失：

`E∞ Q + trueDivisorFinsupp W (inr Q) ≥ localBoundDivisor a b c (inr Q)`。 -/
theorem infinityPlace_localBound_sharp
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (htr : ∀ z b : InfinityIntegers F K,
      Algebra.trace ↥(infinityChartField F K) K
        (reciprocalDerivation F K D (z : K) * (b : K)) ∈
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)).range)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0) (Q : InfinityPlace F K) :
    infinityEinftySharp F K Q +
        trueDivisorFinsupp F K W (Sum.inr Q) ≥
      localBoundDivisor F K a b c (Sum.inr Q) := by
  classical
  have hY : functionFieldXInv F K ≠ 0 := inv_ne_zero (functionFieldX_ne_zero F K)
  have hX2 : functionFieldX F K ^ 2 ≠ 0 := pow_ne_zero 2 (functionFieldX_ne_zero F K)
  rw [infinityEinftySharp_apply F K Q]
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
        infinityOrder_reciprocalDerivation_unit_ge F K D hD hDmap htr Q hu hvu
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
        have := wronskian_pair_ge_infinity F K D hD hDmap htr Q ha hb hW' hWd0
        simpa [hva, hvb] using this
      · intro heq
        have := wronskian_pair_ge_infinity F K D hD hDmap htr Q ha hc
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

/-- **两图迹积分性 ⇒ 经典形式锐 Mason**：有限图与无穷远（倒数）图的迹积分性
同时成立时，局部界链（有限位置 `finitePlace_localBound`、无穷远位置
`infinityPlace_localBound_sharp`）全部关闭，得到

`−(deg(𝔇 + E∞)) ≤ minDeg + #S`，

其中 `E∞ = infinityEinftySharp` 为典范锐无穷远修正除子。 -/
theorem mason_sharp_of_trace_integral_both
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
    -(fullDivisorDegree F K (differentDivisor F K +
        (infinityEinftySharp F K).embDomain Function.Embedding.inr)) ≤
      minOrderDegree F K a b c + spreadSupportDegree F K a b c :=
  mason_sharp_canonical F K D hD hDmap htr_fin ha hb hc hab hW hW0
    (infinityPlace_localBound_sharp F K D hD hDmap htr_inf ha hb hc hab hW hW0)

end

end SharpInfinity

end FormalDerivative
