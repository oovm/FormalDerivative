import FormalDerivative.Algebra.FunctionFieldInfinityMonogenicLocal
import FormalDerivative.Algebra.FunctionFieldInfinityChart
import FormalDerivative.Algebra.FunctionFieldDivisor
import FormalDerivative.Algebra.FunctionFieldIntegralGenerator

/-!
# 倒数图的 conductor 校正导数局部界（导子化路线第六块续）

把有限图的 conductor 校正搬到无穷远图 `F[Y]`（`Y = X⁻¹`）。设 `θ` 是倒数图的整本原元，
`cond ∈ conductor F[Y] θ` 非零。定义

`enlargedInfinityDifferentExponent θ cond Q = v_Q(𝔇') + 2·v_Q(cond)`。

本文件证明 `infinityOrder (Δ z) ≥ −enlargedInfinityDifferentExponent`，其中
`Δ = reciprocalDerivation`，并给出不依赖环单原素的无穷远分歧修正除子。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField
open Classical

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

/-! ## conductor 重数与加性分解 -/

/-- 无穷远位置在 conductor 中的重数。 -/
noncomputable def infinityConductorExponent (θ : InfinityIntegers F K)
    (Q : InfinityPlace F K) : ℕ :=
  multiplicity Q.asIdeal (conductor ↥(infinityPolynomials F K) θ)

/-- 倒数图 conductor 元素的主理想重数；`cond = 0` 时约定为零。 -/
noncomputable def infinityConductorElementExponent (cond : InfinityIntegers F K)
    (Q : InfinityPlace F K) : ℕ := by
  classical
  exact if cond = 0 then 0 else multiplicity Q.asIdeal (Ideal.span {cond})

/-- conductor 校正后的倒数图分歧重数。 -/
noncomputable def enlargedInfinityDifferentExponent (θ cond : InfinityIntegers F K)
    (Q : InfinityPlace F K) : ℕ :=
  infinityDifferentExponent F K Q + 2 * infinityConductorElementExponent F K cond Q

/-- 倒数图 conductor 非零。 -/
theorem infinityConductor_ne_bot (θ : InfinityIntegers F K)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤) :
    conductor ↥(infinityPolynomials F K) θ ≠ ⊥ := by
  obtain ⟨c, hc0, hc⟩ := exists_mem_conductor_infinity_ne_zero F K θ hmono
  intro h
  rw [h] at hc
  exact hc0 (by simpa using hc)

/-- `cond ∈ conductor`、`cond ≠ 0` 时，conductor 重数不超过 `cond` 的主理想重数。 -/
theorem infinityConductorExponent_le_elementExponent (θ cond : InfinityIntegers F K)
    (hcond0 : cond ≠ 0) (hcond : cond ∈ conductor ↥(infinityPolynomials F K) θ)
    (Q : InfinityPlace F K) :
    infinityConductorExponent F K θ Q ≤ infinityConductorElementExponent F K cond Q := by
  classical
  rw [infinityConductorElementExponent, if_neg hcond0, infinityConductorExponent]
  refine IsDedekindDomain.HeightOneSpectrum.multiplicity_le_of_ideal_ge (p := Q) ?_ ?_
  · exact Ideal.span_le.mpr (by simpa using hcond)
  · intro h
    exact hcond0 ((Ideal.span_singleton_eq_bot).mp h)

/-- **倒数图重数加性分解**：`v_Q(𝔇') + v_Q(𝔠) = ord_Q(m'(θ))`。 -/
theorem infinityDifferentExponent_add_conductorExponent_eq_infinityOrder_minpoly_deriv
    (θ : InfinityIntegers F K)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤)
    (Q : InfinityPlace F K) :
    (infinityDifferentExponent F K Q : ℤ) + (infinityConductorExponent F K θ Q : ℤ) =
      infinityOrder F K Q (algebraMap (InfinityIntegers F K) K
        (Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative)) := by
  classical
  set r : InfinityIntegers F K :=
    Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative with hr
  have hr0 : r ≠ 0 := by
    intro h0
    have h1 : Polynomial.aeval (θ : K) (minpoly ↥(infinityPolynomials F K) θ).derivative = 0 := by
      rw [aeval_infinityIntegers_cast]
      exact_mod_cast h0
    exact infinityAeval_minpoly_deriv_ne_zero F K θ h1
  have hprod : conductor ↥(infinityPolynomials F K) θ *
      differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K) = Ideal.span {r} := by
    have h := @conductor_mul_differentIdeal
      (↥(infinityPolynomials F K)) (↥(infinityChartField F K)) K (InfinityIntegers F K)
      inferInstance inferInstance inferInstance inferInstance
      (inferInstance : Algebra ↥(infinityPolynomials F K) ↥(infinityChartField F K))
      inferInstance inferInstance
      (inferInstance : Algebra ↥(infinityChartField F K) K)
      (inferInstance : Algebra ↥(infinityPolynomials F K) K)
      (infinityChart_tower F K)
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      θ hmono
    simpa [hr] using h
  have hprod_ne : conductor ↥(infinityPolynomials F K) θ *
      differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K) ≠ ⊥ := by
    rw [hprod]
    exact (Ideal.span_singleton_eq_bot).not.mpr hr0
  have hfin : FiniteMultiplicity Q.asIdeal
      (conductor ↥(infinityPolynomials F K) θ *
        differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K)) :=
    FiniteMultiplicity.of_not_isUnit (Ideal.isUnit_iff.not.mpr Q.isPrime.ne_top) hprod_ne
  have hprime : Prime Q.asIdeal := Ideal.prime_of_isPrime Q.ne_bot Q.isPrime
  have hmul := multiplicity_mul hprime hfin
  rw [hprod] at hmul
  have hpo : infinityOrder F K Q (algebraMap (InfinityIntegers F K) K r) =
      (multiplicity Q.asIdeal (Ideal.span {r}) : ℤ) :=
    infinityOrder_algebraMap_eq_multiplicity F K Q hr0
  rw [hpo, hmul]
  simp only [infinityConductorExponent, infinityDifferentExponent]
  push_cast
  ring

/-! ## 倒数导子的阶上界 -/

/-- **阶上的倒数导子局部界**：`p ∈ F[Y][X]` 时
`infinityOrder (Δ (aeval θ p)) ≥ −(v_Q(𝔇') + v_Q(𝔠))`。 -/
theorem infinityOrder_reciprocalDerivation_aeval_ge_neg
    (θ : InfinityIntegers F K)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (Q : InfinityPlace F K) (p : (↥(infinityPolynomials F K))[X]) :
    infinityOrder F K Q (reciprocalDerivation F K D (Polynomial.aeval (θ : K) p)) ≥
      -(((infinityDifferentExponent F K Q + infinityConductorExponent F K θ Q : ℕ) : ℤ)) := by
  classical
  set Δ := reciprocalDerivation F K D with hΔdef
  have hΔ : IsDerivation Δ := isDerivation_reciprocalDerivation F K D hD
  have hΔmap : ∀ x : ↥(infinityPolynomials F K),
      Δ (algebraMap ↥(infinityPolynomials F K) K x) =
        algebraMap ↥(infinityPolynomials F K) K (infinityChartDerivative F K x) :=
    reciprocalDerivation_algebraMap F K D hD hDmap
  set m : (↥(infinityPolynomials F K))[X] := minpoly ↥(infinityPolynomials F K) θ with hm
  set dm : K := Polynomial.aeval (θ : K) m.derivative with hdm
  have hdmn : dm ≠ 0 := infinityAeval_minpoly_deriv_ne_zero F K θ
  have hDθ : Δ (θ : K) =
      -(m.sum fun i a =>
          algebraMap ↥(infinityPolynomials F K) K (infinityChartDerivative F K a) *
            (θ : K) ^ i) * dm⁻¹ := by
    have hz0 : Polynomial.aeval (θ : K) m = 0 := by
      rw [aeval_infinityIntegers_cast, hm, minpoly.aeval ↥(infinityPolynomials F K) θ]
      rfl
    have h0 : Δ (Polynomial.aeval (θ : K) m) = 0 := by rw [hz0, hΔ.map_zero]
    have hc := isDerivation_aeval_of_isDerivation (R := ↥(infinityPolynomials F K))
      (A := K) Δ hΔ (infinityChartDerivative F K)
      (isDerivation_infinityChartDerivative F K) (θ : K) hΔmap m
    rw [hc] at h0
    have h2 : dm * Δ (θ : K) +
        m.sum (fun i a =>
          algebraMap ↥(infinityPolynomials F K) K (infinityChartDerivative F K a) *
            (θ : K) ^ i) = 0 := by
      convert h0 using 1
    rw [add_eq_zero_iff_eq_neg] at h2
    rw [← h2, mul_comm dm (Δ (θ : K)), mul_assoc, mul_inv_cancel₀ hdmn, mul_one]
  have hDz : Δ (Polynomial.aeval (θ : K) p) =
      ((p.sum fun i a =>
          algebraMap ↥(infinityPolynomials F K) K (infinityChartDerivative F K a) *
            (θ : K) ^ i) * dm -
        Polynomial.aeval (θ : K) p.derivative *
          (m.sum fun i a =>
            algebraMap ↥(infinityPolynomials F K) K (infinityChartDerivative F K a) *
              (θ : K) ^ i)) * dm⁻¹ := by
    have hc := isDerivation_aeval_of_isDerivation (R := ↥(infinityPolynomials F K))
      (A := K) Δ hΔ (infinityChartDerivative F K)
      (isDerivation_infinityChartDerivative F K) (θ : K) hΔmap p
    rw [hc, hDθ]
    field_simp [hdmn]
    ring
  have hint : ∃ w : InfinityIntegers F K,
      (w : K) = (p.sum fun i a =>
          algebraMap ↥(infinityPolynomials F K) K (infinityChartDerivative F K a) *
            (θ : K) ^ i) * dm -
        Polynomial.aeval (θ : K) p.derivative *
          (m.sum fun i a =>
            algebraMap ↥(infinityPolynomials F K) K (infinityChartDerivative F K a) *
              (θ : K) ^ i) := by
    refine ⟨(p.sum fun i a =>
        algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
          (infinityChartDerivative F K a) * θ ^ i) *
        Polynomial.aeval θ m.derivative -
        Polynomial.aeval θ p.derivative *
          (m.sum fun i a =>
            algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
              (infinityChartDerivative F K a) * θ ^ i), ?_⟩
    simp only [Polynomial.sum_def, dm]
    push_cast
    rw [aeval_infinityIntegers_cast, aeval_infinityIntegers_cast]
  obtain ⟨w, hw⟩ := hint
  rw [hDz, ← hw]
  by_cases hw0 : (w : K) = 0
  · rw [hw0, zero_mul, infinityOrder_zero]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)
  · have hdeq : ((infinityDifferentExponent F K Q + infinityConductorExponent F K θ Q : ℕ) : ℤ) =
        infinityOrder F K Q dm := by
      have h1 : dm = algebraMap (InfinityIntegers F K) K
          (Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative) := by
        rw [hdm, aeval_infinityIntegers_cast]
        rfl
      rw [h1]
      push_cast
      exact infinityDifferentExponent_add_conductorExponent_eq_infinityOrder_minpoly_deriv F K θ hmono Q
    have hinv : infinityOrder F K Q (dm⁻¹) = -infinityOrder F K Q dm :=
      infinityOrder_inv F K Q dm
    have hwne : w ≠ 0 := fun h => hw0 (congrArg (algebraMap (InfinityIntegers F K) K) h)
    have hwge : (0 : ℤ) ≤ infinityOrder F K Q (w : K) := by
      convert Int.natCast_nonneg _ using 1
      exact infinityOrder_algebraMap_eq_multiplicity F K Q hwne
    rw [infinityOrder_mul F K Q hw0 (inv_ne_zero hdmn), hinv, hdeq]
    linarith

/-! ## 整数环上的 conductor 校正界 -/

variable {θ : InfinityIntegers F K} {cond : InfinityIntegers F K}

/-- **倒数图 conductor 校正导数局部界**：`cond ∈ conductor`、`cond ≠ 0` 时，
对任意 `z ∈ O'_K`，`infinityOrder (Δ z) ≥ −(v_Q(𝔇') + 2·v_Q(cond))`。 -/
theorem infinityOrder_reciprocalDerivation_integers_ge_neg_enlarged
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤)
    (hcond0 : cond ≠ 0) (hcond : cond ∈ conductor ↥(infinityPolynomials F K) θ)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (Q : InfinityPlace F K) (z : InfinityIntegers F K) :
    infinityOrder F K Q (reciprocalDerivation F K D (z : K)) ≥
      -(enlargedInfinityDifferentExponent F K θ cond Q : ℤ) := by
  classical
  set Δ := reciprocalDerivation F K D with hΔdef
  have hΔ : IsDerivation Δ := isDerivation_reciprocalDerivation F K D hD
  by_cases hz : (z : K) = 0
  · rw [hz, hΔ.map_zero, infinityOrder_zero]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)
  by_cases hDz : Δ (z : K) = 0
  · rw [hDz, infinityOrder_zero]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)
  have hcz_mem : cond * z ∈
      (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
        Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) :=
    (mem_conductor_iff.mp hcond) z
  have hcz_mem' := hcz_mem
  rw [Algebra.adjoin_singleton_eq_range_aeval ↥(infinityPolynomials F K) θ] at hcz_mem'
  obtain ⟨p, hp⟩ := hcz_mem'
  have hpK : ((cond * z : InfinityIntegers F K) : K) = Polynomial.aeval (θ : K) p := by
    rw [← hp, aeval_infinityIntegers_cast]
    rfl
  have hc_mem : cond ∈
      (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
        Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) :=
    conductor_subset_adjoin hcond
  have hc_mem' := hc_mem
  rw [Algebra.adjoin_singleton_eq_range_aeval ↥(infinityPolynomials F K) θ] at hc_mem'
  obtain ⟨q, hq⟩ := hc_mem'
  have hqK : (cond : K) = Polynomial.aeval (θ : K) q := by
    rw [← hq, aeval_infinityIntegers_cast]
    rfl
  set n : ℤ := ((infinityDifferentExponent F K Q + infinityConductorExponent F K θ Q : ℕ) : ℤ)
    with hn
  have hDcz : infinityOrder F K Q (Δ ((cond : K) * (z : K))) ≥ -n := by
    have h := infinityOrder_reciprocalDerivation_aeval_ge_neg F K θ hmono D hD hDmap Q p
    rw [← hpK] at h
    rw [← hn] at h
    exact h
  have hDc : infinityOrder F K Q (Δ (cond : K)) ≥ -n := by
    have h := infinityOrder_reciprocalDerivation_aeval_ge_neg F K θ hmono D hD hDmap Q q
    rw [← hqK] at h
    rw [← hn] at h
    exact h
  have hrel : (cond : K) * Δ (z : K) =
      Δ ((cond : K) * (z : K)) - (z : K) * Δ (cond : K) := by
    rw [hΔ.map_mul]
    ring
  have hcondK : (cond : K) ≠ 0 := fun h =>
    hcond0 (IsFractionRing.injective (InfinityIntegers F K) K (by simpa using h))
  have hcz : infinityOrder F K Q ((cond : K) * Δ (z : K)) ≥ -n := by
    rw [hrel]
    by_cases hDc0 : Δ (cond : K) = 0
    · rw [hDc0, mul_zero, sub_zero]
      exact hDcz
    · have hzO : z ≠ 0 := fun h => hz (by rw [h]; rfl)
      have hzord : (0 : ℤ) ≤ infinityOrder F K Q (z : K) := by
        convert Int.natCast_nonneg _ using 1
        exact infinityOrder_algebraMap_eq_multiplicity F K Q hzO
      have hsec : infinityOrder F K Q ((z : K) * Δ (cond : K)) ≥ -n := by
        rw [infinityOrder_mul F K Q hz hDc0]
        linarith
      have hsum_eq : Δ ((cond : K) * (z : K)) + -((z : K) * Δ (cond : K)) =
          (cond : K) * Δ (z : K) := by
        rw [hrel]
        ring
      have hsum_ne : Δ ((cond : K) * (z : K)) + -((z : K) * Δ (cond : K)) ≠ 0 := by
        rw [hsum_eq]
        exact mul_ne_zero hcondK hDz
      have hmin := infinityOrder_add_ge_min F K Q
        (x := Δ ((cond : K) * (z : K))) (y := -((z : K) * Δ (cond : K))) hsum_ne
      rw [infinityOrder_neg] at hmin
      have hge : -n ≤ min (infinityOrder F K Q (Δ ((cond : K) * (z : K))))
          (infinityOrder F K Q ((z : K) * Δ (cond : K))) :=
        le_min hDcz hsec
      have hrew : Δ ((cond : K) * (z : K)) - (z : K) * Δ (cond : K) =
          Δ ((cond : K) * (z : K)) + -((z : K) * Δ (cond : K)) := by ring
      rw [hrew]
      linarith [hmin, hge]
  have hcord : infinityOrder F K Q (cond : K) =
      (infinityConductorElementExponent F K cond Q : ℤ) := by
    rw [infinityConductorElementExponent, if_neg hcond0]
    exact infinityOrder_algebraMap_eq_multiplicity F K Q hcond0
  have hsum : infinityOrder F K Q ((cond : K) * Δ (z : K)) =
      infinityOrder F K Q (cond : K) + infinityOrder F K Q (Δ (z : K)) :=
    infinityOrder_mul F K Q (by simpa using hcond0) hDz
  have hle : infinityConductorExponent F K θ Q ≤ infinityConductorElementExponent F K cond Q :=
    infinityConductorExponent_le_elementExponent F K θ cond hcond0 hcond Q
  have henl : (enlargedInfinityDifferentExponent F K θ cond Q : ℤ) =
      (infinityDifferentExponent F K Q : ℤ) + 2 * (infinityConductorElementExponent F K cond Q : ℤ) := by
    rw [enlargedInfinityDifferentExponent]
    push_cast
    ring
  rw [henl]
  have hn_eq : n = (infinityDifferentExponent F K Q : ℤ) + (infinityConductorExponent F K θ Q : ℤ) := by
    rw [hn]
    push_cast
    ring
  rw [hsum, hcord] at hcz
  rw [hn_eq] at hcz
  omega

/-! ## 不依赖单原素的无穷远分歧修正除子 -/

/-- 倒数图 conductor 元素的主理想除子。 -/
noncomputable def infinityConductorElementDivisor (cond : InfinityIntegers F K)
    (hcond0 : cond ≠ 0) : InfinityPlace F K →₀ ℤ :=
  Finsupp.ofSupportFinite
    (fun Q => (infinityConductorElementExponent F K cond Q : ℤ))
    (by
      have hspan : Ideal.span ({cond} : Set (InfinityIntegers F K)) ≠ ⊥ := by
        intro h
        exact hcond0 ((Ideal.span_singleton_eq_bot).mp h)
      have hfin : {Q : InfinityPlace F K | infinityConductorElementExponent F K cond Q ≠ 0}.Finite := by
        refine Set.Finite.subset (Ideal.finite_factors hspan) ?_
        intro Q hQ
        have hQ' : multiplicity Q.asIdeal (Ideal.span {cond}) ≠ 0 := by
          simpa [infinityConductorElementExponent, if_neg hcond0] using hQ
        exact dvd_of_multiplicity_pos (Nat.pos_of_ne_zero hQ')
      simpa [Function.support] using hfin)

/-- **不依赖单原素的无穷远修正除子**：在 `(Y)` 之上的位置取
`(v_Q(𝔇') + 2·v_Q(cond)) − 2·ord_Q(Y)`，其余取零。 -/
noncomputable def infinityEinftyConductorized (θ cond : InfinityIntegers F K)
    (hcond0 : cond ≠ 0) : InfinityPlace F K →₀ ℤ := by
  classical
  have hdiff : {Q : InfinityPlace F K | infinityDifferentExponent F K Q ≠ 0}.Finite := by
    refine Set.Finite.subset
      (Ideal.finite_factors (differentIdeal_ne_bot (A := ↥(infinityPolynomials F K))
        (B := InfinityIntegers F K))) ?_
    intro Q hQ
    exact dvd_of_multiplicity_pos (Nat.pos_of_ne_zero hQ)
  have hcond : {Q : InfinityPlace F K | infinityConductorElementExponent F K cond Q ≠ 0}.Finite := by
    have hspan : Ideal.span ({cond} : Set (InfinityIntegers F K)) ≠ ⊥ := by
      intro h
      exact hcond0 ((Ideal.span_singleton_eq_bot).mp h)
    refine Set.Finite.subset (Ideal.finite_factors hspan) ?_
    intro Q hQ
    have hQ' : multiplicity Q.asIdeal (Ideal.span {cond}) ≠ 0 := by
      simpa [infinityConductorElementExponent, if_neg hcond0] using hQ
    exact dvd_of_multiplicity_pos (Nat.pos_of_ne_zero hQ')
  refine Finsupp.ofSupportFinite
    (fun Q => if Q.asIdeal ∈ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
      then (enlargedInfinityDifferentExponent F K θ cond Q : ℤ) -
        2 * infinityOrder F K Q (functionFieldXInv F K) else 0) ?_
  refine Set.Finite.subset
    ((hdiff.union hcond).union
      (Finset.finite_toSet (Finsupp.support
        (infinityPrincipalDivisorFinsupp F K (functionFieldXInv F K))))) ?_
  intro Q hQ
  simp only [Function.support, Set.mem_setOf_eq] at hQ
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_setOf_eq, Finsupp.mem_support_iff]
  by_cases hP : Q.asIdeal ∈
    (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
  · rw [if_pos hP] at hQ
    by_cases hdiff0 : infinityDifferentExponent F K Q = 0
    · by_cases hcond0' : infinityConductorElementExponent F K cond Q = 0
      · right
        have hY : functionFieldXInv F K ≠ 0 := inv_ne_zero (functionFieldX_ne_zero F K)
        intro hh
        rw [infinityPrincipalDivisorFinsupp_apply,
          infinityPrincipalDivisor_eq_infinityOrder F K Q hY] at hh
        have henl0 : (enlargedInfinityDifferentExponent F K θ cond Q : ℤ) = 0 := by
          rw [enlargedInfinityDifferentExponent, hdiff0, hcond0']
          norm_num
        rw [henl0, hh] at hQ
        omega
      · left
        right
        exact hcond0'
    · left
      left
      exact hdiff0
  · rw [if_neg hP] at hQ
    exact absurd rfl hQ

/-- 无穷远修正除子的逐点值。 -/
theorem infinityEinftyConductorized_apply (θ cond : InfinityIntegers F K)
    (hcond0 : cond ≠ 0) (Q : InfinityPlace F K) :
    infinityEinftyConductorized F K θ cond hcond0 Q =
      if Q.asIdeal ∈ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
      then (enlargedInfinityDifferentExponent F K θ cond Q : ℤ) -
        2 * infinityOrder F K Q (functionFieldXInv F K) else 0 := by
  classical
  exact congrFun Finsupp.ofSupportFinite_coe Q

end

end FormalDerivative
