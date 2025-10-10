import FormalDerivative.Algebra.FunctionFieldConductorDerivative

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

/-! ## 阶与 adic 赋值的换算 -/

/-- `ord_P(x) ≥ 0 ↔ P.valuation K x ≤ 1`（`x ≠ 0`）。 -/
theorem placeOrder_nonneg_iff_valuation_le_one (P : FinitePlace F K) {x : K} (hx : x ≠ 0) :
    (0 : ℤ) ≤ placeOrder F K P x ↔ P.valuation K x ≤ 1 := by
  have hv : P.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hexp : P.valuation K x = WithZero.exp (-(placeOrder F K P x)) := by
    rw [placeOrder, neg_neg, WithZero.exp_log hv]
  constructor
  · intro h
    rw [hexp, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp.mpr (neg_nonpos.mpr h)
  · intro h
    rw [hexp, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
    exact neg_nonpos.mp h

/-! ## 一致化因子 -/

/-- 每个有限位置存在阶为一的整数环元素（一致化因子）。 -/
theorem exists_uniformizer (P : FinitePlace F K) :
    ∃ t : ringOfIntegers F K, placeOrder F K P (t : K) = 1 := by
  obtain ⟨π, hπ⟩ := P.intValuation_exists_uniformizer
  refine ⟨π, ?_⟩
  have h2 : P.valuation K (π : K) = P.intValuation π := P.valuation_of_algebraMap π
  rw [placeOrder, h2, hπ, WithZero.log_exp, neg_neg]

/-! ## 局部表示与商法则 -/

/-- `ord_P(y) ≥ 0` 时 `y = n / d`，其中 `n ∈ O_K`、`d ∉ P`。 -/
theorem exists_local_fraction (P : FinitePlace F K) {y : K} (hy : y ≠ 0)
    (hy0 : (0 : ℤ) ≤ placeOrder F K P y) :
    ∃ (n : ringOfIntegers F K) (d : P.asIdeal.primeCompl), y * (d : K) = (n : K) := by
  obtain ⟨n, d, hnd⟩ :=
    IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer P y
      ((placeOrder_nonneg_iff_valuation_le_one F K P hy).mp hy0)
  exact ⟨n, d, hnd⟩

/-- 域上导子的商法则：`D (x / y) = (D x · y − x · D y) / y²`。 -/
theorem IsDerivation.map_div {L : Type*} [Field L] (D : L → L) (hD : IsDerivation D)
    {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) = (D x * y - x * D y) / y ^ 2 := by
  have h1 : D y * y⁻¹ + y * D y⁻¹ = 0 := by
    have h := hD.map_mul y y⁻¹
    rw [mul_inv_cancel₀ hy, hD.map_one] at h
    exact h.symm
  have h2 : y * D y⁻¹ = -(D y * y⁻¹) := by linear_combination h1
  have h3 : D y⁻¹ = -(D y) * y⁻¹ * y⁻¹ := by
    calc D y⁻¹ = (y * D y⁻¹) * y⁻¹ := by
          rw [mul_assoc, mul_comm (D y⁻¹) y⁻¹, ← mul_assoc, mul_inv_cancel₀ hy, one_mul]
      _ = (-(D y * y⁻¹)) * y⁻¹ := by rw [h2]
      _ = -(D y) * y⁻¹ * y⁻¹ := by ring
  rw [div_eq_mul_inv, hD.map_mul, h3]
  field_simp [hy, hx]
  ring

/-! ## 单位界 -/

set_option maxHeartbeats 2000000 in
/-- **单位界**：`ord_P(u) = 0` 时 `ord_P(D u) ≥ − v_P(𝔇)`。 -/
theorem placeOrder_derivative_unit_ge
    (hcond0 : cond ≠ 0) (hcond : cond ∈ conductor F[X] θ)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (P : FinitePlace F K) {u : K} (hu : u ≠ 0)
    (hu0 : placeOrder F K P u = 0) :
    placeOrder F K P (D u) ≥ -(enlargedDifferentExponent F K θ cond P : ℤ) := by
  classical
  obtain ⟨n, d, hnd⟩ := exists_local_fraction F K P hu (by rw [hu0])
  have hdP : (d : ringOfIntegers F K) ∉ P.asIdeal :=
    Ideal.mem_primeCompl_iff.mp d.prop
  have hdnz : (d : ringOfIntegers F K) ≠ 0 := fun h =>
    hdP (by rw [h]; exact Ideal.zero_mem _)
  have hdK : (d : K) ≠ 0 := fun h => hdnz
    ((IsFractionRing.injective (ringOfIntegers F K) K).eq_iff.mp (by simpa using h))
  have hnK : (n : K) ≠ 0 := fun h => hu
    ((eq_zero_or_eq_zero_of_mul_eq_zero (by rw [hnd, h])).resolve_right hdK)
  have hu' : u = (n : K) / (d : K) := by
    rw [div_eq_mul_inv, ← hnd]
    field_simp [hdK]
  have hnotdvd : ¬ P.asIdeal ∣ Ideal.span {(d : ringOfIntegers F K)} := by
    intro hdiv
    exact hdP ((Ideal.dvd_iff_le.mp hdiv)
      (Ideal.subset_span (Set.mem_singleton (d : ringOfIntegers F K))))
  have hdv : placeOrder F K P (d : K) = 0 := by
    show placeOrder F K P (algebraMap (ringOfIntegers F K) K (d : ringOfIntegers F K)) = 0
    rw [placeOrder_algebraMap_eq_multiplicity F K P hdnz,
      multiplicity_eq_zero_of_not_dvd hnotdvd]
    simp
  have hnv : placeOrder F K P (n : K) = 0 := by
    rw [← hnd, placeOrder_mul F K P hu hdK, hu0, hdv, add_zero]
  have hDn : placeOrder F K P (D (n : K)) ≥ -(enlargedDifferentExponent F K θ cond P : ℤ) :=
    placeOrder_derivative_ge_neg_enlargedDifferentExponent F K hmono hcond0 hcond D hD hDmap P n
  have hDd : placeOrder F K P (D (d : K)) ≥ -(enlargedDifferentExponent F K θ cond P : ℤ) :=
    placeOrder_derivative_ge_neg_enlargedDifferentExponent F K hmono hcond0 hcond D hD hDmap P d
  rw [hu', IsDerivation.map_div D hD hnK hdK]
  by_cases hnum : D (n : K) * (d : K) - (n : K) * D (d : K) = 0
  · rw [hnum, zero_div, placeOrder_zero]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)
  · have hsq : placeOrder F K P ((d : K) ^ 2) = 0 := by
      rw [show (d : K) ^ 2 = (d : K) * (d : K) by rw [pow_two],
        placeOrder_mul F K P hdK hdK, hdv, add_zero]
    rw [div_eq_mul_inv,
      placeOrder_mul F K P hnum (inv_ne_zero (pow_ne_zero 2 hdK)),
      placeOrder_inv F K P ((d : K) ^ 2), hsq, neg_zero, add_zero]
    have hmain : placeOrder F K P (D (n : K) * (d : K) - (n : K) * D (d : K)) ≥
        -(enlargedDifferentExponent F K θ cond P : ℤ) := by
      by_cases h1 : D (n : K) = 0
      · rw [h1, zero_mul, zero_sub, placeOrder_neg]
        by_cases h2 : D (d : K) = 0
        · rw [h2, mul_zero, placeOrder_zero]
          exact neg_nonpos.mpr (Int.natCast_nonneg _)
        · rw [placeOrder_mul F K P hnK h2, hnv, zero_add]
          exact hDd
      · by_cases h2 : (n : K) * D (d : K) = 0
        · rw [h2, sub_zero]
          rw [placeOrder_mul F K P h1 hdK, hdv, add_zero]
          exact hDn
        · have ht1 : D (n : K) * (d : K) ≠ 0 := mul_ne_zero h1 hdK
          have hge1 : -(enlargedDifferentExponent F K θ cond P : ℤ) ≤
              placeOrder F K P (D (n : K) * (d : K)) := by
            rw [placeOrder_mul F K P h1 hdK, hdv, add_zero]
            exact hDn
          have hge2 : -(enlargedDifferentExponent F K θ cond P : ℤ) ≤
              placeOrder F K P (-((n : K) * D (d : K))) := by
            rw [placeOrder_neg]
            by_cases h3 : D (d : K) = 0
            · rw [h3, mul_zero, placeOrder_zero]
              exact neg_nonpos.mpr (Int.natCast_nonneg _)
            · rw [placeOrder_mul F K P hnK h3, hnv, zero_add]
              exact hDd
          have hsum : D (n : K) * (d : K) + -((n : K) * D (d : K)) ≠ 0 := by
            rintro hh
            rw [add_eq_zero_iff_eq_neg] at hh
            exact hnum (sub_eq_zero.mpr (by simpa using hh))
          have hmin := placeOrder_add_ge_min F K P
            (x := D (n : K) * (d : K)) (y := -((n : K) * D (d : K))) hsum
          have hge : -(enlargedDifferentExponent F K θ cond P : ℤ) ≤
              min (placeOrder F K P (D (n : K) * (d : K)))
                (placeOrder F K P (-((n : K) * D (d : K)))) := le_min hge1 hge2
          have hrew : D (n : K) * (d : K) - (n : K) * D (d : K) =
              D (n : K) * (d : K) + -((n : K) * D (d : K)) := by abel
          rw [hrew]
          linarith
    exact hmain

/-! ## O_K 精化与一般元素界 -/

/-- 正元素的幂阶：`ord_P (x ^ n) = n * ord_P x`（`x ≠ 0`）。 -/
theorem placeOrder_pow (P : FinitePlace F K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    placeOrder F K P (x ^ n) = (n : ℤ) * placeOrder F K P x := by
  induction n with
  | zero => rw [pow_zero]; simp [placeOrder_one]
  | succ n ih =>
    rw [pow_succ, placeOrder_mul F K P (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

/-- **O_K 精化**：`z ∈ O_K`、`D z ≠ 0` 时 `ord_P(D z) ≥ ord_P(z) − 1 − v_P(𝔇)`。 -/
theorem placeOrder_derivative_integers_ge_sub_one
    (hcond0 : cond ≠ 0) (hcond : cond ∈ conductor F[X] θ)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (P : FinitePlace F K) (z : ringOfIntegers F K) (hz : D (z : K) ≠ 0) :
    placeOrder F K P (D (z : K)) ≥
      placeOrder F K P (z : K) - 1 - (enlargedDifferentExponent F K θ cond P : ℤ) := by
  classical
  obtain ⟨t, ht1⟩ := exists_uniformizer F K P
  have hz0 : z ≠ 0 := fun h => hz (by rw [h]; exact hD.map_zero)
  have htK : (t : K) ≠ 0 := fun h => by
    rw [h, placeOrder_zero] at ht1
    simp at ht1
  set m : ℕ := multiplicity P.asIdeal (Ideal.span {z}) with hmdef
  have hvz : placeOrder F K P (z : K) = (m : ℤ) :=
    placeOrder_algebraMap_eq_multiplicity F K P hz0
  have htv : placeOrder F K P ((t : K) ^ m) = (m : ℤ) := by
    rw [placeOrder_pow F K P htK m, ht1, mul_one]
  set u : K := (z : K) / (t : K) ^ m with hudef
  have hu0 : u ≠ 0 := div_ne_zero (by simpa using hz0) (pow_ne_zero _ htK)
  have hut : placeOrder F K P u = 0 := by
    rw [hudef, div_eq_mul_inv,
      placeOrder_mul F K P (by simpa using hz0) (inv_ne_zero (pow_ne_zero _ htK)),
      placeOrder_inv, htv, hvz]
    abel
  have hz' : (z : K) = (t : K) ^ m * u := by
    rw [hudef]
    field_simp [pow_ne_zero _ htK]
  have hDz : D (z : K) = D ((t : K) ^ m) * u + (t : K) ^ m * D u := by
    rw [hz', hD.map_mul]
  have hDt : placeOrder F K P (D (t : K)) ≥ -(enlargedDifferentExponent F K θ cond P : ℤ) :=
    placeOrder_derivative_ge_neg_enlargedDifferentExponent F K hmono hcond0 hcond D hD hDmap P t
  have hDu : placeOrder F K P (D u) ≥ -(enlargedDifferentExponent F K θ cond P : ℤ) :=
    placeOrder_derivative_unit_ge F K hcond0 hcond hmon hmono D hD hDmap P hu0 hut
  rw [hvz, hDz]
  by_cases h1 : D ((t : K) ^ m) = 0
  · have hDu0 : D u ≠ 0 := by
      intro hh
      rw [hDz, h1, zero_mul, hh, mul_zero, add_zero] at hz
      exact hz rfl
    rw [h1, zero_mul, zero_add, placeOrder_mul F K P (pow_ne_zero _ htK) hDu0, htv]
    omega
  · -- v (D (t^m)) ≥ m − 1 − n
    have hvt : (m : ℤ) - 1 - (enlargedDifferentExponent F K θ cond P : ℤ) ≤
        placeOrder F K P (D ((t : K) ^ m)) := by
      have hpow : D ((t : K) ^ m) = ((m : ℕ) : K) * (t : K) ^ (m - 1) * D (t : K) :=
        hD.map_pow _ m
      rcases Nat.eq_zero_or_pos m with hm | hm
      · rw [hm, pow_zero, hD.map_one] at h1
        exact absurd rfl h1
      · have hmK : ((m : ℕ) : K) ≠ 0 := by
          intro hh
          rw [hh, zero_mul, zero_mul] at hpow
          exact h1 hpow
        have hDt0 : D (t : K) ≠ 0 := by
          intro hh
          rw [hpow, hh, mul_zero] at h1
          exact h1 rfl
        have hcast : ((m : ℕ) : K) =
            algebraMap (ringOfIntegers F K) K (m : ringOfIntegers F K) := rfl
        have hmO : (m : ringOfIntegers F K) ≠ 0 := fun hh => hmK
          (by rw [hcast, hh, map_zero])
        have hvm : (0 : ℤ) ≤ placeOrder F K P ((m : ℕ) : K) := by
          rw [hcast, placeOrder_algebraMap_eq_multiplicity F K P hmO]
          exact_mod_cast Nat.zero_le _
        have hvtm : placeOrder F K P ((t : K) ^ (m - 1)) = ((m - 1 : ℕ) : ℤ) := by
          rw [placeOrder_pow F K P htK, ht1, mul_one]
        rw [hpow,
          placeOrder_mul F K P (mul_ne_zero hmK (pow_ne_zero _ htK)) hDt0,
          placeOrder_mul F K P hmK (pow_ne_zero _ htK), hvtm]
        omega
    by_cases h2 : D u = 0
    · rw [h2, mul_zero, add_zero, placeOrder_mul F K P h1 hu0, hut, add_zero]
      omega
    · have hmin := placeOrder_add_ge_min F K P
        (x := D ((t : K) ^ m) * u) (y := (t : K) ^ m * D u)
        (by rintro hh; exact hz (hDz.trans hh))
      have h1v : (m : ℤ) - 1 - (enlargedDifferentExponent F K θ cond P : ℤ) ≤
          placeOrder F K P (D ((t : K) ^ m) * u) := by
        rw [placeOrder_mul F K P h1 hu0, hut, add_zero]
        exact hvt
      have h2v : (m : ℤ) - 1 - (enlargedDifferentExponent F K θ cond P : ℤ) ≤
          placeOrder F K P ((t : K) ^ m * D u) := by
        rw [placeOrder_mul F K P (pow_ne_zero _ htK) h2, htv]
        omega
      have hge : (m : ℤ) - 1 - (enlargedDifferentExponent F K θ cond P : ℤ) ≤
          min (placeOrder F K P (D ((t : K) ^ m) * u))
            (placeOrder F K P ((t : K) ^ m * D u)) := le_min h1v h2v
      linarith

/-! ## 一般元素界 -/

/-- **一般元素界（非负阶）**：`ord_P(y) ≥ 0`、`D y ≠ 0` 时
`ord_P(D y) ≥ ord_P(y) − 1 − v_P(𝔇)`。 -/
theorem placeOrder_derivative_ge_sub_one_of_nonneg
    (hcond0 : cond ≠ 0) (hcond : cond ∈ conductor F[X] θ)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (P : FinitePlace F K) {y : K} (hy : y ≠ 0) (hdy : D y ≠ 0)
    (hy0 : (0 : ℤ) ≤ placeOrder F K P y) :
    placeOrder F K P (D y) ≥
      placeOrder F K P y - 1 - (enlargedDifferentExponent F K θ cond P : ℤ) := by
  classical
  obtain ⟨n, d, hnd⟩ := exists_local_fraction F K P hy hy0
  have hdP : (d : ringOfIntegers F K) ∉ P.asIdeal :=
    Ideal.mem_primeCompl_iff.mp d.prop
  have hdnz : (d : ringOfIntegers F K) ≠ 0 := fun h =>
    hdP (by rw [h]; exact Ideal.zero_mem _)
  have hdK : (d : K) ≠ 0 := fun h => hdnz
    ((IsFractionRing.injective (ringOfIntegers F K) K).eq_iff.mp (by simpa using h))
  have hnK : (n : K) ≠ 0 := fun h => hy
    ((eq_zero_or_eq_zero_of_mul_eq_zero (by rw [hnd, h])).resolve_right hdK)
  have hdv0 : placeOrder F K P (d : K) = 0 := by
    show placeOrder F K P (algebraMap (ringOfIntegers F K) K (d : ringOfIntegers F K)) = 0
    rw [placeOrder_algebraMap_eq_multiplicity F K P hdnz,
      multiplicity_eq_zero_of_not_dvd]
    · rfl
    · intro hdiv
      exact hdP ((Ideal.dvd_iff_le.mp hdiv)
        (Ideal.subset_span (Set.mem_singleton (d : ringOfIntegers F K))))
  have hnv : placeOrder F K P (n : K) = placeOrder F K P y := by
    have := placeOrder_mul F K P hy hdK
    rw [hnd, hdv0, add_zero] at this
    linarith
  have hDd : placeOrder F K P (D (d : K)) ≥ -(enlargedDifferentExponent F K θ cond P : ℤ) :=
    placeOrder_derivative_ge_neg_enlargedDifferentExponent F K hmono hcond0 hcond D hD hDmap P d
  have hDn : D (n : K) ≠ 0 → placeOrder F K P (D (n : K)) ≥
      placeOrder F K P (n : K) - 1 - (enlargedDifferentExponent F K θ cond P : ℤ) :=
    placeOrder_derivative_integers_ge_sub_one F K hcond0 hcond hmon hmono D hD hDmap P n
  have hy' : y = (n : K) / (d : K) := by
    rw [div_eq_mul_inv, ← hnd]
    field_simp [hdK]
  have hnum : D (n : K) * (d : K) - (n : K) * D (d : K) ≠ 0 := by
    intro hh
    apply hdy
    rw [hy', IsDerivation.map_div D hD hnK hdK, hh, zero_div]
  rw [hy', IsDerivation.map_div D hD hnK hdK, div_eq_mul_inv,
    placeOrder_mul F K P hnum (inv_ne_zero (pow_ne_zero 2 hdK)),
    placeOrder_inv F K P ((d : K) ^ 2)]
  have hv2 : placeOrder F K P ((d : K) ^ 2) = 0 := by
    rw [show (d : K) ^ 2 = (d : K) * (d : K) by rw [pow_two],
      placeOrder_mul F K P hdK hdK, hdv0, add_zero]
  rw [hv2, neg_zero, add_zero]
  have hdiv0 : placeOrder F K P ((n : K) / (d : K)) = placeOrder F K P (n : K) := by
    rw [div_eq_mul_inv, placeOrder_mul F K P hnK (inv_ne_zero hdK),
      placeOrder_inv, hdv0, neg_zero, add_zero]
  rw [hdiv0]
  by_cases h1 : D (n : K) = 0
  · rw [h1, zero_mul, zero_sub, placeOrder_neg]
    have h2 : D (d : K) ≠ 0 := by
      intro hh
      rw [hh, mul_zero, sub_zero] at hnum
      exact hnum (by rw [h1, zero_mul])
    rw [placeOrder_mul F K P hnK h2]
    have := hDd
    omega
  · by_cases h2 : D (d : K) = 0
    · rw [h2, mul_zero, sub_zero, placeOrder_mul F K P h1 hdK, hdv0, add_zero]
      have := hDn h1
      omega
    · have hmin := placeOrder_add_ge_min F K P
        (x := D (n : K) * (d : K)) (y := -((n : K) * D (d : K)))
        (by intro hh; rw [add_eq_zero_iff_eq_neg, neg_neg] at hh; exact hnum (sub_eq_zero.mpr hh))
      have h1v : placeOrder F K P (n : K) - 1 - (enlargedDifferentExponent F K θ cond P : ℤ) ≤
          placeOrder F K P (D (n : K) * (d : K)) := by
        rw [placeOrder_mul F K P h1 hdK, hdv0, add_zero]
        exact hDn h1
      have h2v : placeOrder F K P (n : K) - 1 - (enlargedDifferentExponent F K θ cond P : ℤ) ≤
          placeOrder F K P (-((n : K) * D (d : K))) := by
        rw [placeOrder_neg, placeOrder_mul F K P hnK h2]
        have := hDd
        omega
      have hge : placeOrder F K P (n : K) - 1 - (enlargedDifferentExponent F K θ cond P : ℤ) ≤
          min (placeOrder F K P (D (n : K) * (d : K)))
            (placeOrder F K P (-((n : K) * D (d : K)))) := le_min h1v h2v
      have hrew : D (n : K) * (d : K) - (n : K) * D (d : K) =
          D (n : K) * (d : K) + -((n : K) * D (d : K)) := by abel
      rw [hrew]
      linarith

/-- **一般元素界**：`D y ≠ 0` 时 `ord_P(D y) ≥ ord_P(y) − 1 − v_P(𝔇)`。 -/
theorem placeOrder_derivative_ge_sub_one
    (hcond0 : cond ≠ 0) (hcond : cond ∈ conductor F[X] θ)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (P : FinitePlace F K) {y : K} (hy : y ≠ 0) (hdy : D y ≠ 0) :
    placeOrder F K P (D y) ≥
      placeOrder F K P y - 1 - (enlargedDifferentExponent F K θ cond P : ℤ) := by
  classical
  by_cases hy0 : (0 : ℤ) ≤ placeOrder F K P y
  · exact placeOrder_derivative_ge_sub_one_of_nonneg F K hcond0 hcond hmon hmono D hD hDmap P hy hdy hy0
  · have hy1 : placeOrder F K P y⁻¹ = -placeOrder F K P y := placeOrder_inv F K P y
    have hdinv : D (y⁻¹) ≠ 0 := by
      intro hh
      have h1 : D (y * y⁻¹) = D y * y⁻¹ + y * D (y⁻¹) := hD.map_mul y (y⁻¹)
      rw [mul_inv_cancel₀ hy, hD.map_one] at h1
      rw [hh, mul_zero, add_zero] at h1
      exact hdy (mul_eq_zero.mp h1.symm |>.resolve_right (inv_ne_zero hy))
    have hneg : (0 : ℤ) ≤ placeOrder F K P y⁻¹ := by
      rw [hy1]; omega
    have h := placeOrder_derivative_ge_sub_one_of_nonneg F K hcond0 hcond hmon hmono D hD hDmap P
      (inv_ne_zero hy) hdinv hneg
    -- D y = −y² · D (y⁻¹)
    have hDy : D y = -(y ^ 2) * D (y⁻¹) := by
      have h1 : D (y * y⁻¹) = D y * y⁻¹ + y * D (y⁻¹) := hD.map_mul y (y⁻¹)
      rw [mul_inv_cancel₀ hy, hD.map_one] at h1
      have h1' : D y * y⁻¹ + y * D (y⁻¹) = 0 := h1.symm
      have h2 : D y * y⁻¹ = -(y * D (y⁻¹)) := by linear_combination h1'
      calc D y = D y * 1 := (mul_one _).symm
        _ = D y * (y⁻¹ * y) := by rw [inv_mul_cancel₀ hy]
        _ = (D y * y⁻¹) * y := by ring
        _ = -(y * D (y⁻¹)) * y := by rw [h2]
        _ = -(y ^ 2) * D (y⁻¹) := by ring
    have hy2 : placeOrder F K P (y ^ 2) = 2 * placeOrder F K P y :=
      placeOrder_pow F K P hy 2
    rw [hDy, placeOrder_mul F K P (neg_ne_zero.mpr (pow_ne_zero 2 hy)) hdinv,
      placeOrder_neg, hy2]
    rw [hy1] at h
    omega

/-! ## 一般元素界 -/


end

end Conductorized

end FormalDerivative
