import FormalDerivative.Algebra.FunctionFieldInfinityChart

/-!
# 无穷远单原素整数环的导数局部界（导子化路线第五块续）

在倒数图 `F[Y]`（`Y = X⁻¹`）上镜像 `FunctionFieldMonogenicLocal`：
设无穷远整数环单原素 `C = F[Y][θ]`，`K = F(Y)(θ)`，`Δ = −X² · D = d/dY`，
则对无穷远位置 `Q` 与 `z ∈ C`：

`ord_Q(Δ z) ≥ − v_Q(𝔇')`，其中 `𝔇' = differentIdeal F[Y] C`。

证明与有限图完全平行：链式法则（系数导子 = `infinityChartDerivative`）、
极小多项式给出 `Δ θ = −coeffD m / m'(θ)`、单原素 ⇒ `conductor = ⊤` ⇒
`𝔇' = (m'(θ))`、分子整分母显。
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

/-! ## 实例基础设施 -/

/-- 无穷远整数环作为 `F[Y]`-模无挠：`differentIdeal` 定义所需。 -/
noncomputable instance infinityIntegersIsTorsionFree :
    Module.IsTorsionFree ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
  Module.IsTorsionFree.of_smul_eq_zero fun p r h => by
    rw [Algebra.smul_def] at h
    rcases eq_zero_or_eq_zero_of_mul_eq_zero h with h1 | h2
    · exact Or.inl (Subtype.ext
        (congrArg (fun w : InfinityIntegers F K => (w : K)) h1))
    · exact Or.inr h2

/-! ## 求值与极小多项式 -/

/-- 无穷远整数环到 `K` 的代数映射作为 `F[Y]`-代数同态。 -/
noncomputable abbrev infinityIntegersAlgHom :
    InfinityIntegers F K →ₐ[↥(infinityPolynomials F K)] K :=
  IsScalarTower.toAlgHom ↥(infinityPolynomials F K) (InfinityIntegers F K) K

/-- 极小多项式导数值的跨环求值。 -/
theorem aeval_infinityIntegers_cast (θ : InfinityIntegers F K)
    (p : (↥(infinityPolynomials F K))[X]) :
    Polynomial.aeval (θ : K) p = (Polynomial.aeval θ p : K) := by
  have h1 : (θ : K) = infinityIntegersAlgHom F K θ := rfl
  rw [h1, Polynomial.aeval_algHom, AlgHom.comp_apply]
  rfl

/-- 可分扩张中极小多项式导数值非零（倒数图版本）。 -/
theorem infinityAeval_minpoly_deriv_ne_zero (θ : InfinityIntegers F K) :
    Polynomial.aeval (θ : K) (minpoly ↥(infinityPolynomials F K) θ).derivative ≠ 0 := by
  have hint : IsIntegral ↥(infinityPolynomials F K) (θ : K) :=
    (IsIntegralClosure.isIntegral ↥(infinityPolynomials F K) K θ).algebraMap
  have hne : Polynomial.aeval (θ : K)
      (minpoly ↥(infinityChartField F K) (θ : K)).derivative ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ↥(infinityChartField F K) (θ : K)).aeval_derivative_ne_zero
      (minpoly.aeval ↥(infinityChartField F K) (θ : K))
  have hmp : minpoly ↥(infinityChartField F K) (θ : K) =
      (minpoly ↥(infinityPolynomials F K) (θ : K)).map
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)) :=
    @minpoly.isIntegrallyClosed_eq_field_fractions'
      (↥(infinityPolynomials F K)) K inferInstance inferInstance inferInstance
      (inferInstance : Algebra ↥(infinityPolynomials F K) K)
      (↥(infinityChartField F K)) inferInstance
      (inferInstance : Algebra ↥(infinityPolynomials F K) ↥(infinityChartField F K))
      inferInstance inferInstance inferInstance
      (inferInstance : Algebra ↥(infinityChartField F K) K)
      (infinityChart_tower F K) (θ : K) hint
  have hmp2 : minpoly ↥(infinityPolynomials F K) (θ : K) =
      minpoly ↥(infinityPolynomials F K) θ :=
    minpoly.algebraMap_eq (IsFractionRing.injective (InfinityIntegers F K) K) θ
  rw [hmp, hmp2, Polynomial.derivative_map] at hne
  rwa [@Polynomial.aeval_map_algebraMap (↥(infinityPolynomials F K))
      (↥(infinityChartField F K)) K
      inferInstance inferInstance inferInstance
      (inferInstance : Algebra ↥(infinityPolynomials F K) ↥(infinityChartField F K))
      (inferInstance : Algebra ↥(infinityChartField F K) K)
      (inferInstance : Algebra ↥(infinityPolynomials F K) K)
      (infinityChart_tower F K) (θ : K)] at hne

/-! ## 单原素分歧理想（倒数图） -/

/-- **单原素分歧理想（倒数图）**：`C = F[Y][θ]` 且 `K = F(Y)(θ)` 时
`differentIdeal F[Y] C = (aeval θ (minpoly F[Y] θ)')`。 -/
theorem infinityDifferentIdeal_eq_span_minpoly_deriv (θ : InfinityIntegers F K)
    (hmon : (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
        Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤) :
    differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K) =
      Ideal.span {Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative} := by
  have hf : conductor ↥(infinityPolynomials F K) θ = ⊤ :=
    conductor_eq_top_of_adjoin_eq_top hmon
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
  rwa [hf, ← Ideal.one_eq_top, one_mul] at h

/-- 无穷远位置 `Q` 在倒数图分歧理想中的重数。 -/
noncomputable def infinityDifferentExponent (Q : InfinityPlace F K) : ℕ :=
  multiplicity Q.asIdeal (differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K))

/-- 单原素下倒数图分歧重数等于极小多项式导数值的阶。 -/
theorem infinityDifferentExponent_eq_infinityOrder_minpoly_deriv (θ : InfinityIntegers F K)
    (hmon : (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
        Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤)
    (Q : InfinityPlace F K) :
    (infinityDifferentExponent F K Q : ℤ) =
      infinityOrder F K Q (algebraMap (InfinityIntegers F K) K
        (Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative)) := by
  set r : InfinityIntegers F K :=
    Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative with hr
  have hr0 : r ≠ 0 := by
    intro h0
    have h1 : Polynomial.aeval (θ : K) (minpoly ↥(infinityPolynomials F K) θ).derivative = 0 := by
      rw [aeval_infinityIntegers_cast]
      exact_mod_cast h0
    exact infinityAeval_minpoly_deriv_ne_zero F K θ h1
  have hD : infinityDifferentExponent F K Q = multiplicity Q.asIdeal (Ideal.span {r}) := by
    rw [infinityDifferentExponent,
      infinityDifferentIdeal_eq_span_minpoly_deriv F K θ hmon hmono, hr]
  have hpo : infinityOrder F K Q (algebraMap (InfinityIntegers F K) K r) =
      (multiplicity Q.asIdeal (Ideal.span {r}) : ℤ) :=
    infinityOrder_algebraMap_eq_multiplicity F K Q hr0
  rw [hD]
  exact hpo.symm

/-! ## 核心局部界（整数元素，倒数图） -/

/-- **单原素倒数导子局部界**：整数环元素在倒数导子 `Δ = −X² · D` 作用下的阶
不小于倒数图分歧重数的相反数：`ord_Q(Δ z) ≥ − v_Q(𝔇')`。 -/
theorem infinityOrder_reciprocalDerivation_integers_ge_neg
    (θ : InfinityIntegers F K)
    (hmon : (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
        Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (Q : InfinityPlace F K) (z : InfinityIntegers F K) :
    infinityOrder F K Q (reciprocalDerivation F K D (z : K)) ≥
      -(infinityDifferentExponent F K Q : ℤ) := by
  classical
  set Δ := reciprocalDerivation F K D with hΔdef
  have hΔ : IsDerivation Δ := isDerivation_reciprocalDerivation F K D hD
  have hΔmap : ∀ x : ↥(infinityPolynomials F K),
      Δ (algebraMap ↥(infinityPolynomials F K) K x) =
        algebraMap ↥(infinityPolynomials F K) K (infinityChartDerivative F K x) :=
    reciprocalDerivation_algebraMap F K D hD hDmap
  -- z = aeval θ p
  have hsurj : ∃ p : (↥(infinityPolynomials F K))[X],
      (z : K) = Polynomial.aeval (θ : K) p := by
    have hz : z ∈ (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
        Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) := by
      rw [hmon]
      simp
    rw [Algebra.adjoin_singleton_eq_range_aeval ↥(infinityPolynomials F K) θ] at hz
    obtain ⟨p, hp⟩ := hz
    exact ⟨p, by rw [← hp, aeval_infinityIntegers_cast]; rfl⟩
  obtain ⟨p, hp⟩ := hsurj
  rw [hp]
  set m : (↥(infinityPolynomials F K))[X] := minpoly ↥(infinityPolynomials F K) θ with hm
  set dm : K := Polynomial.aeval (θ : K) m.derivative with hdm
  have hdmn : dm ≠ 0 := infinityAeval_minpoly_deriv_ne_zero F K θ
  -- Δ θ = − coeffΔ m / dm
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
  -- Δ (aeval (θ:K) p) = 分子 / dm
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
  -- 分子属于无穷远整数环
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
  · have hdeq : (infinityDifferentExponent F K Q : ℤ) = infinityOrder F K Q dm := by
      have h1 : dm = algebraMap (InfinityIntegers F K) K
          (Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative) := by
        rw [hdm, aeval_infinityIntegers_cast]
        rfl
      rw [h1, infinityDifferentExponent_eq_infinityOrder_minpoly_deriv F K θ hmon hmono]
    have hinv : infinityOrder F K Q (dm⁻¹) = -infinityOrder F K Q dm :=
      infinityOrder_inv F K Q dm
    have hwne : w ≠ 0 := fun h => hw0 (congrArg (algebraMap (InfinityIntegers F K) K) h)
    have hwge : (0 : ℤ) ≤ infinityOrder F K Q (w : K) := by
      convert Int.natCast_nonneg _ using 1
      exact infinityOrder_algebraMap_eq_multiplicity F K Q hwne
    rw [infinityOrder_mul F K Q hw0 (inv_ne_zero hdmn), hinv, hdeq]
    linarith

end

end FormalDerivative
