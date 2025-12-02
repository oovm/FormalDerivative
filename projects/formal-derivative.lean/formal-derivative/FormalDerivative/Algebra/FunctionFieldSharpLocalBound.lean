import FormalDerivative.Algebra.FunctionFieldDifferentTrace
import FormalDerivative.Algebra.FunctionFieldLocalBoundConductor

/-!
# 锐有限局部界链（去 conductor 损失第三块）

在迹积分性假设

`htr : ∀ z b ∈ O_K, Tr_{K/F(X)}(D z · b) ∈ F[X]`

之下，本文件把 `FunctionFieldConductorDerivativeOrder` / `FunctionFieldLocalBoundConductor`
的整条局部界链搬到**无 conductor 损失**的指数 `differentExponent F K P`：

* 单位界 `placeOrder_derivative_unit_ge`；
* 整数环元素界 `placeOrder_derivative_integers_ge_sub_one`；
* 一般元素界 `placeOrder_derivative_ge_sub_one`；
* Wronskian 配对界 `wronskian_pair_ge`；
* 有限位置局部界 `finitePlace_localBound`：`differentDivisor` 直接满足装配所需
  `hlocal`；
* 条件性锐 Mason 定理 `mason_sharp_of_trace_integral`：
  `−(deg(𝔇 + E∞)) ≤ minDeg + #S`，其中无穷远修正 `E∞` 仍作为显式假设 `hinf`
  （待倒数图版本关闭）。

所有证明与 conductor 校正版本的差别仅在于：关键积分界由
`placeOrder_derivative_ge_neg_differentExponent_of_trace_integral`（T2）提供，
指数从 `v_P(𝔇) + 2v_P(c)` 换成 `v_P(𝔇)`。
-/

namespace FormalDerivative
namespace Sharp

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 2000000

/-- 迹积分性给出的整数环锐积分界（逐位置形式）。 -/
theorem integral_bound
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (htr : ∀ z b : ringOfIntegers F K,
      Algebra.trace F⟮X⟯ K (D (z : K) * (b : K)) ∈ (algebraMap F[X] F⟮X⟯).range) :
    ∀ (z : ringOfIntegers F K) (P : FinitePlace F K),
      placeOrder F K P (D (z : K)) ≥ -(differentExponent F K P : ℤ) :=
  fun z P => placeOrder_derivative_ge_neg_differentExponent_of_trace_integral F K
    D hD hDmap z (fun b => htr z b) P

/-! ## 单位界 -/

/-- **单位界（锐）**：`ord_P(u) = 0` 时 `ord_P(D u) ≥ −v_P(𝔇)`。 -/
theorem placeOrder_derivative_unit_ge
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (hint : ∀ (z : ringOfIntegers F K) (P : FinitePlace F K),
      placeOrder F K P (D (z : K)) ≥ -(differentExponent F K P : ℤ))
    (P : FinitePlace F K) {u : K} (hu : u ≠ 0) (hu0 : placeOrder F K P u = 0) :
    placeOrder F K P (D u) ≥ -(differentExponent F K P : ℤ) := by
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
  have hDn : placeOrder F K P (D (n : K)) ≥ -(differentExponent F K P : ℤ) :=
    hint n P
  have hDd : placeOrder F K P (D (d : K)) ≥ -(differentExponent F K P : ℤ) :=
    hint d P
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
        -(differentExponent F K P : ℤ) := by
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
          have hge1 : -(differentExponent F K P : ℤ) ≤
              placeOrder F K P (D (n : K) * (d : K)) := by
            rw [placeOrder_mul F K P h1 hdK, hdv, add_zero]
            exact hDn
          have hge2 : -(differentExponent F K P : ℤ) ≤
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
          have hge : -(differentExponent F K P : ℤ) ≤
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

/-- **O_K 精化（锐）**：`z ∈ O_K`、`D z ≠ 0` 时
`ord_P(D z) ≥ ord_P(z) − 1 − v_P(𝔇)`。 -/
theorem placeOrder_derivative_integers_ge_sub_one
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (hint : ∀ (z : ringOfIntegers F K) (P : FinitePlace F K),
      placeOrder F K P (D (z : K)) ≥ -(differentExponent F K P : ℤ))
    (P : FinitePlace F K) (z : ringOfIntegers F K) (hz : D (z : K) ≠ 0) :
    placeOrder F K P (D (z : K)) ≥
      placeOrder F K P (z : K) - 1 - (differentExponent F K P : ℤ) := by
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
  have hDt : placeOrder F K P (D (t : K)) ≥ -(differentExponent F K P : ℤ) :=
    hint t P
  have hDu : placeOrder F K P (D u) ≥ -(differentExponent F K P : ℤ) :=
    placeOrder_derivative_unit_ge F K D hD hDmap hint P hu0 hut
  rw [hvz, hDz]
  by_cases h1 : D ((t : K) ^ m) = 0
  · have hDu0 : D u ≠ 0 := by
      intro hh
      rw [hDz, h1, zero_mul, hh, mul_zero, add_zero] at hz
      exact hz rfl
    rw [h1, zero_mul, zero_add, placeOrder_mul F K P (pow_ne_zero _ htK) hDu0, htv]
    omega
  · have hvt : (m : ℤ) - 1 - (differentExponent F K P : ℤ) ≤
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
      have h1v : (m : ℤ) - 1 - (differentExponent F K P : ℤ) ≤
          placeOrder F K P (D ((t : K) ^ m) * u) := by
        rw [placeOrder_mul F K P h1 hu0, hut, add_zero]
        exact hvt
      have h2v : (m : ℤ) - 1 - (differentExponent F K P : ℤ) ≤
          placeOrder F K P ((t : K) ^ m * D u) := by
        rw [placeOrder_mul F K P (pow_ne_zero _ htK) h2, htv]
        omega
      have hge : (m : ℤ) - 1 - (differentExponent F K P : ℤ) ≤
          min (placeOrder F K P (D ((t : K) ^ m) * u))
            (placeOrder F K P ((t : K) ^ m * D u)) := le_min h1v h2v
      linarith

/-! ## 一般元素界 -/

/-- **一般元素界（非负阶，锐）**：`ord_P(y) ≥ 0`、`D y ≠ 0` 时
`ord_P(D y) ≥ ord_P(y) − 1 − v_P(𝔇)`。 -/
theorem placeOrder_derivative_ge_sub_one_of_nonneg
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (hint : ∀ (z : ringOfIntegers F K) (P : FinitePlace F K),
      placeOrder F K P (D (z : K)) ≥ -(differentExponent F K P : ℤ))
    (P : FinitePlace F K) {y : K} (hy : y ≠ 0) (hdy : D y ≠ 0)
    (hy0 : (0 : ℤ) ≤ placeOrder F K P y) :
    placeOrder F K P (D y) ≥
      placeOrder F K P y - 1 - (differentExponent F K P : ℤ) := by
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
  have hDd : placeOrder F K P (D (d : K)) ≥ -(differentExponent F K P : ℤ) :=
    hint d P
  have hDn : D (n : K) ≠ 0 → placeOrder F K P (D (n : K)) ≥
      placeOrder F K P (n : K) - 1 - (differentExponent F K P : ℤ) :=
    placeOrder_derivative_integers_ge_sub_one F K D hD hDmap hint P n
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
      have h1v : placeOrder F K P (n : K) - 1 - (differentExponent F K P : ℤ) ≤
          placeOrder F K P (D (n : K) * (d : K)) := by
        rw [placeOrder_mul F K P h1 hdK, hdv0, add_zero]
        exact hDn h1
      have h2v : placeOrder F K P (n : K) - 1 - (differentExponent F K P : ℤ) ≤
          placeOrder F K P (-((n : K) * D (d : K))) := by
        rw [placeOrder_neg, placeOrder_mul F K P hnK h2]
        have := hDd
        omega
      have hge : placeOrder F K P (n : K) - 1 - (differentExponent F K P : ℤ) ≤
          min (placeOrder F K P (D (n : K) * (d : K)))
            (placeOrder F K P (-((n : K) * D (d : K)))) := le_min h1v h2v
      have hrew : D (n : K) * (d : K) - (n : K) * D (d : K) =
          D (n : K) * (d : K) + -((n : K) * D (d : K)) := by abel
      rw [hrew]
      linarith

/-- **一般元素界（锐）**：`D y ≠ 0` 时 `ord_P(D y) ≥ ord_P(y) − 1 − v_P(𝔇)`。 -/
theorem placeOrder_derivative_ge_sub_one
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (hint : ∀ (z : ringOfIntegers F K) (P : FinitePlace F K),
      placeOrder F K P (D (z : K)) ≥ -(differentExponent F K P : ℤ))
    (P : FinitePlace F K) {y : K} (hy : y ≠ 0) (hdy : D y ≠ 0) :
    placeOrder F K P (D y) ≥
      placeOrder F K P y - 1 - (differentExponent F K P : ℤ) := by
  classical
  by_cases hy0 : (0 : ℤ) ≤ placeOrder F K P y
  · exact placeOrder_derivative_ge_sub_one_of_nonneg F K D hD hDmap hint P hy hdy hy0
  · have hy1 : placeOrder F K P y⁻¹ = -placeOrder F K P y := placeOrder_inv F K P y
    have hdinv : D (y⁻¹) ≠ 0 := by
      intro hh
      have h1 : D (y * y⁻¹) = D y * y⁻¹ + y * D (y⁻¹) := hD.map_mul y (y⁻¹)
      rw [mul_inv_cancel₀ hy, hD.map_one] at h1
      rw [hh, mul_zero, add_zero] at h1
      exact hdy (mul_eq_zero.mp h1.symm |>.resolve_right (inv_ne_zero hy))
    have hneg : (0 : ℤ) ≤ placeOrder F K P y⁻¹ := by
      rw [hy1]; omega
    have h := placeOrder_derivative_ge_sub_one_of_nonneg F K D hD hDmap hint P
      (inv_ne_zero hy) hdinv hneg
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

/-! ## Wronskian 配对界 -/

/-- **配对界（锐）**：`W = y·Du − u·Dy`、`W ≠ 0` 时
`ord_P(W) ≥ ord_P(u) + ord_P(y) − 1 − v_P(𝔇)`。 -/
theorem wronskian_pair_ge
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (hint : ∀ (z : ringOfIntegers F K) (P : FinitePlace F K),
      placeOrder F K P (D (z : K)) ≥ -(differentExponent F K P : ℤ))
    (P : FinitePlace F K) {u y W : K} (hu : u ≠ 0) (hy : y ≠ 0)
    (hW : W = y * D u - u * D y) (hW0 : W ≠ 0) :
    placeOrder F K P W ≥
      placeOrder F K P u + placeOrder F K P y - 1 - (differentExponent F K P : ℤ) := by
  classical
  rw [hW]
  by_cases h1 : D u = 0
  · have h2 : D y ≠ 0 := by
      intro hh
      rw [hW, h1, mul_zero, hh, mul_zero, sub_zero] at hW0
      exact hW0 rfl
    rw [h1, mul_zero, zero_sub, placeOrder_neg, placeOrder_mul F K P hu h2]
    have := placeOrder_derivative_ge_sub_one F K D hD hDmap hint P hy h2
    omega
  · by_cases h2 : D y = 0
    · rw [h2, mul_zero, sub_zero, placeOrder_mul F K P hy h1]
      have := placeOrder_derivative_ge_sub_one F K D hD hDmap hint P hu h1
      omega
    · have hmin := placeOrder_add_ge_min F K P (x := y * D u) (y := -(u * D y))
        (by intro hh; rw [add_eq_zero_iff_eq_neg, neg_neg] at hh; exact hW0 (by rw [hW]; exact sub_eq_zero.mpr hh))
      have h3 : placeOrder F K P (y * D u) =
          placeOrder F K P y + placeOrder F K P (D u) :=
        placeOrder_mul F K P hy h1
      have h4 : placeOrder F K P (-(u * D y)) =
          placeOrder F K P u + placeOrder F K P (D y) := by
        rw [placeOrder_neg, placeOrder_mul F K P hu h2]
      have h5 := placeOrder_derivative_ge_sub_one F K D hD hDmap hint P hu h1
      have h6 := placeOrder_derivative_ge_sub_one F K D hD hDmap hint P hy h2
      rw [h3, h4] at hmin
      simp only [sub_eq_add_neg] at hmin ⊢
      omega

/-! ## 有限位置局部界 -/

/-- **有限位置局部界（锐）**：`E = differentDivisor` 时装配定理所需的逐位置不等式
在有限位置成立，无 conductor 损失。 -/
theorem finitePlace_localBound
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (hint : ∀ (z : ringOfIntegers F K) (P : FinitePlace F K),
      placeOrder F K P (D (z : K)) ≥ -(differentExponent F K P : ℤ))
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0) (P : FinitePlace F K) :
    differentDivisor F K (Sum.inl P) +
        trueDivisorFinsupp F K W (Sum.inl P) ≥
      localBoundDivisor F K a b c (Sum.inl P) := by
  classical
  have hsum : a + b ≠ 0 := by rintro hh; exact hc (hab ▸ hh)
  have hvcv' : placeOrder F K P c ≥ min (placeOrder F K P a) (placeOrder F K P b) := by
    have := placeOrder_add_ge_min F K P hsum
    rw [hab] at this
    exact this
  simp only [differentDivisor_inl, localBoundDivisor, Finsupp.add_apply, Finsupp.neg_apply,
    divisorMax_apply, divisorMin_apply, divisorRadical_apply, divisorSpread_apply,
    trueDivisorFinsupp_inl F K a P, trueDivisorFinsupp_inl F K b P,
    trueDivisorFinsupp_inl F K c P, trueDivisorFinsupp_inl F K W P,
    principalDivisor_eq_placeOrder F K P hW0, principalDivisor_eq_placeOrder F K P ha,
    principalDivisor_eq_placeOrder F K P hb, principalDivisor_eq_placeOrder F K P hc]
  set n : ℤ := (differentExponent F K P : ℤ) with hn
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
      placeOrder_derivative_unit_ge F K D hD hDmap hint P hu hvu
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
      have := wronskian_pair_ge F K D hD hDmap hint P ha hb hW' hW0
      simpa [hva, hvb] using this
    · intro heq
      have := wronskian_pair_ge F K D hD hDmap hint P ha hc hW hW0
      simpa [hva, hvc] using this

/-! ## 条件性锐 Mason 定理 -/

/-- **锐 Mason（条件性）**：在迹积分性假设下，有限图的 conductor 损失完全消失：

`−(deg(𝔇 + E∞)) ≤ minDeg + #S`，

其中 `E∞`（无穷远修正）与 `hinf`（无穷远逐位置界）仍为显式假设，待倒数图版本关闭。 -/
theorem mason_sharp_of_trace_integral
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (htr : ∀ z b : ringOfIntegers F K,
      Algebra.trace F⟮X⟯ K (D (z : K) * (b : K)) ∈ (algebraMap F[X] F⟮X⟯).range)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0)
    (Einfty : InfinityPlace F K →₀ ℤ)
    (hinf : ∀ Q : InfinityPlace F K,
      Einfty Q + trueDivisorFinsupp F K W (Sum.inr Q) ≥
        localBoundDivisor F K a b c (Sum.inr Q)) :
    -(fullDivisorDegree F K (differentDivisor F K +
        Einfty.embDomain Function.Embedding.inr)) ≤
      minOrderDegree F K a b c + spreadSupportDegree F K a b c := by
  classical
  refine mason_of_local_bounds_neg F K ha hb hc hab hW0
    (differentDivisor F K + Einfty.embDomain Function.Embedding.inr) ?_
  intro P
  have hint : ∀ (z : ringOfIntegers F K) (P : FinitePlace F K),
      placeOrder F K P (D (z : K)) ≥ -(differentExponent F K P : ℤ) :=
    integral_bound F K D hD hDmap htr
  rcases P with Q | Q
  · rw [Finsupp.add_apply,
      Finsupp.embDomain_of_notMem_range Function.Embedding.inr Einfty (Sum.inl Q)
        (by rintro ⟨y, hy⟩; cases hy),
      add_zero]
    exact finitePlace_localBound F K D hD hDmap hint ha hb hc hab hW hW0 Q
  · have h1 : differentDivisor F K (Sum.inr Q) = 0 := differentDivisor_inr F K Q
    have h2 :
        (Einfty.embDomain (Function.Embedding.inr (α := FinitePlace F K))) (Sum.inr Q) =
          Einfty Q :=
      Finsupp.embDomain_apply_self (Function.Embedding.inr (α := FinitePlace F K)) Einfty Q
    rw [Finsupp.add_apply, h1, h2, zero_add]
    exact hinf Q

end

end Sharp

end FormalDerivative
