import FormalDerivative.Algebra.FunctionFieldInfinityMonogenicLocal

/-!
# 倒数图一般元素的导数局部界（导子化路线第五块续）

把上一块的 `ord_Q(Δ z) ≥ − v_Q(𝔇')`（`z ∈ C`，`Δ = −X²·D = d/dY`）升级到
装配定理需要的形式：对 `y ∈ K` 且 `Δ y ≠ 0`，

`ord_Q(Δ y) ≥ ord_Q(y) − 1 − v_Q(𝔇')`。

路线与有限图 `FunctionFieldDerivativeOrder` 完全平行（把 `D` 换成 `Δ`、
`placeOrder` 换成 `infinityOrder`、`differentExponent` 换成
`infinityDifferentExponent`）：

1. **局部分数表示**：`ord_Q(y) ≥ 0` 时 `y = n / d`，`n ∈ C`、`d ∉ Q`；
2. **单位界**：`ord_Q(u) = 0` 时 `ord_Q(Δ u) ≥ − v_Q(𝔇')`；
3. **C 精化**：`z ∈ C`、`Δ z ≠ 0` 时 `ord_Q(Δ z) ≥ ord_Q(z) − 1 − v_Q(𝔇')`；
4. **负阶情形**：`ord_Q(y) < 0` 经 `Δ y = −y² · Δ(y⁻¹)` 折回。

最后经坐标变换 `Δ y = −X² · D y` 得到原导子 `D` 的界：
`ord_Q(D y) ≥ ord_Q(y) − 1 − (v_Q(𝔇') − 2·ord_Q(Y))`，
其中修正项 `−2·ord_Q(Y)` 正是 `dX = −Y⁻²·dY` 在无穷远处的贡献。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open scoped IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

/-! ## 局部分数表示 -/

/-- `ord_Q(y) ≥ 0` 时 `y = n / d`，其中 `n ∈ C`、`d ∉ Q`。 -/
theorem exists_local_fraction_infinity (Q : InfinityPlace F K) {y : K} (hy : y ≠ 0)
    (hy0 : (0 : ℤ) ≤ infinityOrder F K Q y) :
    ∃ (n : InfinityIntegers F K) (d : Q.asIdeal.primeCompl), y * (d : K) = (n : K) := by
  obtain ⟨n, d, hnd⟩ :=
    IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer Q y
      ((infinityOrder_nonneg_iff_valuation_le_one F K Q hy).mp hy0)
  exact ⟨n, d, hnd⟩

/-! ## 单位界 -/

/-- **单位界（倒数导子）**：`ord_Q(u) = 0` 时 `ord_Q(Δ u) ≥ − v_Q(𝔇')`。 -/
theorem infinityOrder_reciprocalDerivation_unit_ge
    (θ : InfinityIntegers F K)
    (hmon : (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
        Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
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
    infinityOrder_reciprocalDerivation_integers_ge_neg F K θ hmon hmono D hD hDmap Q n
  have hDd : infinityOrder F K Q (Δ (d : K)) ≥ -(infinityDifferentExponent F K Q : ℤ) :=
    infinityOrder_reciprocalDerivation_integers_ge_neg F K θ hmon hmono D hD hDmap Q d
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

/-- **C 精化（倒数导子）**：`z ∈ C`、`Δ z ≠ 0` 时
`ord_Q(Δ z) ≥ ord_Q(z) − 1 − v_Q(𝔇')`。 -/
theorem infinityOrder_reciprocalDerivation_integers_ge_sub_one
    (θ : InfinityIntegers F K)
    (hmon : (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
        Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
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
    infinityOrder_reciprocalDerivation_integers_ge_neg F K θ hmon hmono D hD hDmap Q t
  have hDu : infinityOrder F K Q (Δ u) ≥ -(infinityDifferentExponent F K Q : ℤ) :=
    infinityOrder_reciprocalDerivation_unit_ge F K θ hmon hmono D hD hDmap Q hu0 hut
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

/-- **一般元素界（非负阶，倒数导子）**：`ord_Q(y) ≥ 0`、`Δ y ≠ 0` 时
`ord_Q(Δ y) ≥ ord_Q(y) − 1 − v_Q(𝔇')`。 -/
theorem infinityOrder_reciprocalDerivation_ge_sub_one_of_nonneg
    (θ : InfinityIntegers F K)
    (hmon : (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
        Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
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
    infinityOrder_reciprocalDerivation_integers_ge_neg F K θ hmon hmono D hD hDmap Q d
  have hDn : Δ (n : K) ≠ 0 → infinityOrder F K Q (Δ (n : K)) ≥
      infinityOrder F K Q (n : K) - 1 - (infinityDifferentExponent F K Q : ℤ) :=
    infinityOrder_reciprocalDerivation_integers_ge_sub_one F K θ hmon hmono D hD hDmap Q n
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

/-- **一般元素界（倒数导子）**：`Δ y ≠ 0` 时
`ord_Q(Δ y) ≥ ord_Q(y) − 1 − v_Q(𝔇')`。 -/
theorem infinityOrder_reciprocalDerivation_ge_sub_one
    (θ : InfinityIntegers F K)
    (hmon : (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
        Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (Q : InfinityPlace F K) {y : K} (hy : y ≠ 0)
    (hdy : reciprocalDerivation F K D y ≠ 0) :
    infinityOrder F K Q (reciprocalDerivation F K D y) ≥
      infinityOrder F K Q y - 1 - (infinityDifferentExponent F K Q : ℤ) := by
  classical
  set Δ := reciprocalDerivation F K D
  have hΔ : IsDerivation Δ := isDerivation_reciprocalDerivation F K D hD
  by_cases hy0 : (0 : ℤ) ≤ infinityOrder F K Q y
  · exact infinityOrder_reciprocalDerivation_ge_sub_one_of_nonneg F K θ hmon hmono
      D hD hDmap Q hy hdy hy0
  · have hy1 : infinityOrder F K Q y⁻¹ = -infinityOrder F K Q y := infinityOrder_inv F K Q y
    have hdinv : Δ (y⁻¹) ≠ 0 := by
      intro hh
      have h1 : Δ (y * y⁻¹) = Δ y * y⁻¹ + y * Δ (y⁻¹) := hΔ.map_mul y (y⁻¹)
      rw [mul_inv_cancel₀ hy, hΔ.map_one] at h1
      rw [hh, mul_zero, add_zero] at h1
      exact hdy (mul_eq_zero.mp h1.symm |>.resolve_right (inv_ne_zero hy))
    have hneg : (0 : ℤ) ≤ infinityOrder F K Q y⁻¹ := by
      rw [hy1]; omega
    have h := infinityOrder_reciprocalDerivation_ge_sub_one_of_nonneg F K θ hmon hmono
      D hD hDmap Q (inv_ne_zero hy) hdinv hneg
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

/-! ## 坐标变换：原导子 `D` 的无穷远局部界 -/

/-- **原导子的无穷远局部界**：`D y ≠ 0` 时

`ord_Q(D y) ≥ ord_Q(y) − 1 − (v_Q(𝔇') − 2·ord_Q(Y))`。

修正项 `−2·ord_Q(Y)` 来自 `Δ y = −X² · D y`（即 `dX = −Y⁻²·dY`）的坐标变换。 -/
theorem infinityOrder_D_ge_sub_one
    (θ : InfinityIntegers F K)
    (hmon : (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
        Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (Q : InfinityPlace F K) {y : K} (hy : y ≠ 0) (hdy : D y ≠ 0) :
    infinityOrder F K Q (D y) ≥
      infinityOrder F K Q y - 1 -
        ((infinityDifferentExponent F K Q : ℤ) -
          2 * infinityOrder F K Q (functionFieldXInv F K)) := by
  classical
  set Δ := reciprocalDerivation F K D
  have hX2 : functionFieldX F K ^ 2 ≠ 0 := pow_ne_zero 2 (functionFieldX_ne_zero F K)
  have hΔy : Δ y = -(functionFieldX F K) ^ 2 * D y := reciprocalDerivation_apply F K D y
  have hΔynz : Δ y ≠ 0 := by rw [hΔy]; exact mul_ne_zero (neg_ne_zero.mpr hX2) hdy
  have hbound : infinityOrder F K Q (Δ y) ≥
      infinityOrder F K Q y - 1 - (infinityDifferentExponent F K Q : ℤ) :=
    infinityOrder_reciprocalDerivation_ge_sub_one F K θ hmon hmono D hD hDmap Q hy hΔynz
  have hmul : infinityOrder F K Q (Δ y) =
      infinityOrder F K Q (-(functionFieldX F K) ^ 2) + infinityOrder F K Q (D y) := by
    rw [hΔy, infinityOrder_mul F K Q (neg_ne_zero.mpr hX2) hdy, infinityOrder_neg]
  have hX2ord : infinityOrder F K Q (-(functionFieldX F K) ^ 2) =
      2 * infinityOrder F K Q (functionFieldX F K) := by
    rw [infinityOrder_neg, infinityOrder_pow F K Q (functionFieldX_ne_zero F K) 2]
    ring
  have hXY : infinityOrder F K Q (functionFieldX F K) =
      -infinityOrder F K Q (functionFieldXInv F K) := by
    have h1 : functionFieldX F K = (functionFieldXInv F K)⁻¹ := by
      rw [functionFieldXInv, inv_inv]
    rw [h1, infinityOrder_inv]
  rw [hmul, hX2ord, hXY] at hbound
  omega

end

end FormalDerivative
