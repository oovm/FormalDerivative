import FormalDerivative.Algebra.FunctionFieldConductorDivisor
import FormalDerivative.Algebra.FunctionFieldDerivativeOrder

/-!
# conductor 校正后的导数局部界（导子化路线第六块续）

设 `θ` 是整本原元，`c ∈ conductor F[X] θ` 非零。定义

`enlargedDifferentExponent θ c P = v_P(𝔇) + 2·v_P(c)`。

本文件证明：对任意整数环元素 `z`，

`ord_P(D z) ≥ −enlargedDifferentExponent θ c P`。

路线：`c z` 与 `c` 都落在阶 `F[X][θ]` 内，故可用单原素链式法则得到

`ord_P(D(c z)) ≥ −(v_P(𝔇) + v_P(𝔠))`，`ord_P(D c) ≥ −(v_P(𝔇) + v_P(𝔠))`。

再用 `c·D z = D(c z) − z·D c` 与 `v_P(𝔠) ≤ v_P(c)` 吸收 conductor 损失。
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
set_option synthInstance.maxHeartbeats 400000

/-! ## 定义与基本性质 -/

/-- conductor 元素 `c` 在位置 `P` 的阶（作为主理想重数）。`c = 0` 时约定为零。 -/
noncomputable def conductorElementExponent (c : ringOfIntegers F K)
    (P : FinitePlace F K) : ℕ := by
  classical
  exact if c = 0 then 0 else multiplicity P.asIdeal (Ideal.span {c})

/-- conductor 校正后的分歧重数：`v_P(𝔇) + 2·v_P(c)`。 -/
noncomputable def enlargedDifferentExponent (θ c : ringOfIntegers F K)
    (P : FinitePlace F K) : ℕ :=
  differentExponent F K P + 2 * conductorElementExponent F K c P

/-- conductor 元素的主理想除子：有限位置取 `v_P(c)`，无穷远位置取零。 -/
noncomputable def conductorElementDivisor (c : ringOfIntegers F K) (hc0 : c ≠ 0) :
    Place F K →₀ ℤ :=
  Finsupp.ofSupportFinite
    (fun P => match P with
      | Sum.inl P => (conductorElementExponent F K c P : ℤ)
      | Sum.inr _ => 0)
    (by
      have hspan : Ideal.span ({c} : Set (ringOfIntegers F K)) ≠ ⊥ := by
        intro h
        exact hc0 ((Ideal.span_singleton_eq_bot).mp h)
      have hfin : {Q : FinitePlace F K | conductorElementExponent F K c Q ≠ 0}.Finite := by
        refine Set.Finite.subset (Ideal.finite_factors hspan) ?_
        intro Q hQ
        have hQ' : multiplicity Q.asIdeal (Ideal.span {c}) ≠ 0 := by
          simpa [conductorElementExponent, if_neg hc0] using hQ
        exact dvd_of_multiplicity_pos (Nat.pos_of_ne_zero hQ')
      refine Set.Finite.subset (Set.Finite.image Sum.inl hfin) ?_
      intro P hP
      rcases P with Q | Q
      · refine Set.mem_image_of_mem Sum.inl ?_
        simpa [Function.support] using hP
      · simp at hP)

@[simp]
theorem conductorElementDivisor_inl (c : ringOfIntegers F K) (hc0 : c ≠ 0)
    (P : FinitePlace F K) :
    conductorElementDivisor F K c hc0 (Sum.inl P) =
      (conductorElementExponent F K c P : ℤ) :=
  congrFun Finsupp.ofSupportFinite_coe (Sum.inl P)

@[simp]
theorem conductorElementDivisor_inr (c : ringOfIntegers F K) (hc0 : c ≠ 0)
    (P : InfinityPlace F K) :
    conductorElementDivisor F K c hc0 (Sum.inr P) = 0 :=
  congrFun Finsupp.ofSupportFinite_coe (Sum.inr P)

/-- conductor 校正后的分歧除子：`𝔇 + 2·div(c)`。 -/
noncomputable def enlargedDifferentDivisor (θ c : ringOfIntegers F K) (hc0 : c ≠ 0) :
    Place F K →₀ ℤ :=
  differentDivisor F K + 2 • conductorElementDivisor F K c hc0

@[simp]
theorem enlargedDifferentDivisor_inl (θ c : ringOfIntegers F K) (hc0 : c ≠ 0)
    (P : FinitePlace F K) :
    enlargedDifferentDivisor F K θ c hc0 (Sum.inl P) =
      (enlargedDifferentExponent F K θ c P : ℤ) := by
  simp [enlargedDifferentDivisor, enlargedDifferentExponent]

@[simp]
theorem enlargedDifferentDivisor_inr (θ c : ringOfIntegers F K) (hc0 : c ≠ 0)
    (P : InfinityPlace F K) :
    enlargedDifferentDivisor F K θ c hc0 (Sum.inr P) = 0 := by
  simp [enlargedDifferentDivisor]

/-- `c ∈ conductor`、`c ≠ 0` 时，conductor 重数不超过 `c` 的主理想重数。 -/
theorem conductorExponent_le_conductorElementExponent (θ c : ringOfIntegers F K)
    (hc0 : c ≠ 0) (hc : c ∈ conductor F[X] θ) (P : FinitePlace F K) :
    conductorExponent F K θ P ≤ conductorElementExponent F K c P := by
  classical
  rw [conductorElementExponent, if_neg hc0, conductorExponent]
  refine IsDedekindDomain.HeightOneSpectrum.multiplicity_le_of_ideal_ge (p := P) ?_ ?_
  · exact Ideal.span_le.mpr (by simpa using hc)
  · intro h
    exact hc0 ((Ideal.span_singleton_eq_bot).mp h)

/-! ## 阶上的单原素导数界 -/

/-- **阶上的导数局部界**：`p ∈ F[X][X]` 时，
`ord_P(D (aeval θ p)) ≥ −(v_P(𝔇) + v_P(𝔠))`。

这是 `placeOrder_derivative_ge_neg_differentExponent` 去掉“整数环单原素”后的版本：
分母仍是 `m'(θ)`，其阶由 `conductor_mul_differentIdeal` 给出。 -/
theorem placeOrder_derivative_aeval_ge_neg_differentExponent_add_conductor
    (θ : ringOfIntegers F K)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (P : FinitePlace F K) (p : (F[X])[X]) :
    placeOrder F K P (D (Polynomial.aeval (θ : K) p)) ≥
      -(((differentExponent F K P + conductorExponent F K θ P : ℕ) : ℤ)) := by
  classical
  set m : (F[X])[X] := minpoly F[X] θ with hm
  set dm : K := Polynomial.aeval (θ : K) m.derivative with hdm
  have hdmn : dm ≠ 0 := aeval_minpoly_deriv_ne_zero F K θ
  -- D θ = − coeffD m / dm
  have hDθ : D (θ : K) =
      -(m.sum fun i a => algebraMap F[X] K a.derivative * (θ : K) ^ i) * dm⁻¹ := by
    have hz0 : Polynomial.aeval (θ : K) m = 0 := by
      rw [aeval_integers_cast, hm, minpoly.aeval F[X] θ]
      rfl
    have h0 : D (Polynomial.aeval (θ : K) m) = 0 := by rw [hz0, hD.map_zero]
    have hc := isDerivation_aeval F D hD (θ : K) hDmap m
    rw [hc] at h0
    have h2 : dm * D (θ : K) +
        m.sum (fun i a => algebraMap F[X] K a.derivative * (θ : K) ^ i) = 0 := by
      convert h0 using 1
    rw [add_eq_zero_iff_eq_neg] at h2
    rw [← h2, mul_comm dm (D (θ : K)), mul_assoc, mul_inv_cancel₀ hdmn, mul_one]
  -- D (aeval (θ:K) p) = 分子 / dm
  have hDz : D (Polynomial.aeval (θ : K) p) =
      ((p.sum fun i a => algebraMap F[X] K a.derivative * (θ : K) ^ i) * dm -
        Polynomial.aeval (θ : K) p.derivative *
          (m.sum fun i a => algebraMap F[X] K a.derivative * (θ : K) ^ i)) * dm⁻¹ := by
    have hc := isDerivation_aeval F D hD (θ : K) hDmap p
    rw [hc, hDθ]
    field_simp [hdmn]
    ring
  -- 分子属于 O_K 的像
  have hint : ∃ w : ringOfIntegers F K,
      (w : K) = (p.sum fun i a => algebraMap F[X] K a.derivative * (θ : K) ^ i) * dm -
        Polynomial.aeval (θ : K) p.derivative *
          (m.sum fun i a => algebraMap F[X] K a.derivative * (θ : K) ^ i) := by
    refine ⟨(p.sum fun i a => algebraMap F[X] (ringOfIntegers F K) a.derivative * θ ^ i) *
        Polynomial.aeval θ m.derivative -
        Polynomial.aeval θ p.derivative *
          (m.sum fun i a => algebraMap F[X] (ringOfIntegers F K) a.derivative * θ ^ i), ?_⟩
    simp only [Polynomial.sum_def, dm]
    push_cast
    rw [aeval_integers_cast, aeval_integers_cast]
  obtain ⟨w, hw⟩ := hint
  rw [hDz, ← hw]
  by_cases hw0 : (w : K) = 0
  · rw [hw0, zero_mul, placeOrder_zero]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)
  · have hdeq : ((differentExponent F K P + conductorExponent F K θ P : ℕ) : ℤ) =
        placeOrder F K P dm := by
      have h1 : dm = algebraMap (ringOfIntegers F K) K
          (Polynomial.aeval θ (minpoly F[X] θ).derivative) := by
        rw [hdm, aeval_integers_cast]
        rfl
      rw [h1]
      push_cast
      exact differentExponent_add_conductorExponent_eq_placeOrder_minpoly_deriv F K θ hmono P
    have hinv : placeOrder F K P (dm⁻¹) = -placeOrder F K P dm :=
      placeOrder_inv F K P dm
    have hwne : w ≠ 0 := fun h => hw0 (congrArg (algebraMap (ringOfIntegers F K) K) h)
    have hwge : (0 : ℤ) ≤ placeOrder F K P (w : K) := by
      convert Int.ofNat_nonneg _ using 1
      exact placeOrder_algebraMap_eq_multiplicity F K P hwne
    rw [placeOrder_mul F K P hw0 (inv_ne_zero hdmn), hinv, hdeq]
    linarith

/-! ## 整数环上的 conductor 校正界 -/

variable {θ : ringOfIntegers F K} {c : ringOfIntegers F K}

/-- **conductor 校正的导数局部界**：`c ∈ conductor`、`c ≠ 0` 时，
对任意 `z ∈ O_K`，`ord_P(D z) ≥ −(v_P(𝔇) + 2·v_P(c))`。 -/
theorem placeOrder_derivative_ge_neg_enlargedDifferentExponent
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤)
    (hc0 : c ≠ 0) (hc : c ∈ conductor F[X] θ)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (P : FinitePlace F K) (z : ringOfIntegers F K) :
    placeOrder F K P (D (z : K)) ≥ -(enlargedDifferentExponent F K θ c P : ℤ) := by
  classical
  by_cases hz : (z : K) = 0
  · rw [hz, hD.map_zero, placeOrder_zero]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)
  by_cases hDz : D (z : K) = 0
  · rw [hDz, placeOrder_zero]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)
  -- c z ∈ F[X][θ]
  have hcz_mem : c * z ∈ (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) :=
    (mem_conductor_iff.mp hc) z
  have hcz_mem' := hcz_mem
  rw [Algebra.adjoin_singleton_eq_range_aeval F[X] θ] at hcz_mem'
  obtain ⟨p, hp⟩ := hcz_mem'
  have hpK : ((c * z : ringOfIntegers F K) : K) = Polynomial.aeval (θ : K) p := by
    rw [← hp, aeval_integers_cast]
    rfl
  -- c ∈ F[X][θ]
  have hc_mem : c ∈ (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) :=
    conductor_subset_adjoin hc
  have hc_mem' := hc_mem
  rw [Algebra.adjoin_singleton_eq_range_aeval F[X] θ] at hc_mem'
  obtain ⟨q, hq⟩ := hc_mem'
  have hqK : (c : K) = Polynomial.aeval (θ : K) q := by
    rw [← hq, aeval_integers_cast]
    rfl
  -- 两端阶界
  set n : ℤ := ((differentExponent F K P + conductorExponent F K θ P : ℕ) : ℤ) with hn
  have hDcz : placeOrder F K P (D ((c : K) * (z : K))) ≥ -n := by
    have := placeOrder_derivative_aeval_ge_neg_differentExponent_add_conductor F K θ hmono
      D hD hDmap P p
    rw [← hpK] at this
    rw [← hn] at this
    exact this
  have hDc : placeOrder F K P (D (c : K)) ≥ -n := by
    have := placeOrder_derivative_aeval_ge_neg_differentExponent_add_conductor F K θ hmono
      D hD hDmap P q
    rw [← hqK] at this
    rw [← hn] at this
    exact this
  -- c·Dz = D(cz) − z·Dc
  have hrel : (c : K) * D (z : K) =
      D ((c : K) * (z : K)) - (z : K) * D (c : K) := by
    rw [hD.map_mul]
    ring
  have hcK : (c : K) ≠ 0 := fun h =>
    hc0 (IsFractionRing.injective (ringOfIntegers F K) K (by simpa using h))
  have hcz : placeOrder F K P ((c : K) * D (z : K)) ≥ -n := by
    rw [hrel]
    by_cases hDc : D (c : K) = 0
    · rw [hDc, mul_zero, sub_zero]
      exact hDcz
    · have hzO : z ≠ 0 := fun h => hz (by rw [h]; rfl)
      have hzord : (0 : ℤ) ≤ placeOrder F K P (z : K) := by
        convert Int.natCast_nonneg _ using 1
        exact placeOrder_algebraMap_eq_multiplicity F K P hzO
      have hsec : placeOrder F K P ((z : K) * D (c : K)) ≥ -n := by
        rw [placeOrder_mul F K P hz hDc]
        linarith
      have hsum_eq : D ((c : K) * (z : K)) + -((z : K) * D (c : K)) =
          (c : K) * D (z : K) := by
        rw [hrel]
        ring
      have hsum_ne : D ((c : K) * (z : K)) + -((z : K) * D (c : K)) ≠ 0 := by
        rw [hsum_eq]
        exact mul_ne_zero hcK hDz
      have hmin := placeOrder_add_ge_min F K P
        (x := D ((c : K) * (z : K))) (y := -((z : K) * D (c : K))) hsum_ne
      rw [placeOrder_neg] at hmin
      have hge : -n ≤ min (placeOrder F K P (D ((c : K) * (z : K))))
          (placeOrder F K P ((z : K) * D (c : K))) :=
        le_min hDcz hsec
      have hrew : D ((c : K) * (z : K)) - (z : K) * D (c : K) =
          D ((c : K) * (z : K)) + -((z : K) * D (c : K)) := by ring
      rw [hrew]
      linarith [hmin, hge]
  -- 吸收：v_P(c) + ord(Dz) ≥ −n
  have hcord : placeOrder F K P (c : K) =
      (conductorElementExponent F K c P : ℤ) := by
    rw [conductorElementExponent, if_neg hc0]
    exact placeOrder_algebraMap_eq_multiplicity F K P hc0
  have hsum : placeOrder F K P ((c : K) * D (z : K)) =
      placeOrder F K P (c : K) + placeOrder F K P (D (z : K)) :=
    placeOrder_mul F K P (by simpa using hc0) hDz
  have hle : conductorExponent F K θ P ≤ conductorElementExponent F K c P :=
    conductorExponent_le_conductorElementExponent F K θ c hc0 hc P
  have henl : (enlargedDifferentExponent F K θ c P : ℤ) =
      (differentExponent F K P : ℤ) + 2 * (conductorElementExponent F K c P : ℤ) := by
    rw [enlargedDifferentExponent]
    push_cast
    ring
  rw [henl]
  have hn_eq : n = (differentExponent F K P : ℤ) + (conductorExponent F K θ P : ℤ) := by
    rw [hn]
    push_cast
    ring
  rw [hsum, hcord] at hcz
  rw [hn_eq] at hcz
  omega

end

end FormalDerivative
