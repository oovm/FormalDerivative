import FormalDerivative.Algebra.FunctionFieldRatFuncPlace

/-!
# 有理函数域的位置桥接：无穷远图表

本文件把抽象位置 `InfinityPlace F K`（倒数图表 `F[X⁻¹]` 的整数环的 height-one 素理想）
与多项式环对应起来，得到：

* `isFractionRing_infinityPolynomials`：倒数图表的仿射环 `F[y]`（`y = X⁻¹`）以
  `K = F(X)` 为分式域（用“反转多项式”把有理函数写成 `F[y]` 中元素之比）；
* `infinityIntegersEquiv`：无穷远整数环与 `F[X]` 的同构；
* `infinityPlace`：唯一的无穷远位置（`y` 对应的素理想）；
* `infinityOrder_infinityPlace_polynomial`：多项式在无穷远处的阶等于其次数的相反数；
* `infinityDegree_infinityPlace`：无穷远位置的剩余次数为一。

这些事实使典范除子 `E = −2·[∞]` 的次数为 `−2`，并支撑无穷远处的局部界。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open scoped IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

variable (F : Type*) [Field F]

/-- 常数层塔：`F → F[y] → O_∞`。 -/
instance infinityIntegersScalarTower_ratFunc :
    IsScalarTower F ↥(infinityPolynomials F (RatFunc F)) (InfinityIntegers F (RatFunc F)) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-! ## 标准图与倒数图覆盖整个有理函数域 -/

/-- 标准图 `F(x)` 就是整个有理函数域。 -/
theorem standardChartField_ratFunc : standardChartField F (RatFunc F) = ⊤ := by
  refine le_antisymm le_top ?_
  intro z _
  have h := RingHom.congr_fun (standardChart_algebraMap_comp F (RatFunc F)) z
  simp only [RingHom.comp_apply] at h
  have key : z = ((standardChartAlgEquiv F (RatFunc F) z :
      ↥(standardChartField F (RatFunc F))) : RatFunc F) := by
    have h2 : ((standardChartAlgEquiv F (RatFunc F) z :
        ↥(standardChartField F (RatFunc F))) : RatFunc F) = z := by
      simpa using h
    exact h2.symm
  rw [key]
  exact (standardChartAlgEquiv F (RatFunc F) z).2

/-- 倒数图 `F(x⁻¹)` 就是整个有理函数域。 -/
theorem infinityChartField_ratFunc : infinityChartField F (RatFunc F) = ⊤ := by
  rw [infinityChartField_eq_standard]
  exact standardChartField_ratFunc F

/-! ## 有理函数写成 `F[y]` 中元素之比 -/

/-- 倒数图表坐标 `y = X⁻¹` 在 `K` 中非零。 -/
theorem infinityCoord_ratFunc_ne_zero : infinityCoord F (RatFunc F) ≠ 0 := by
  rw [infinityCoord_eq]
  exact inv_ne_zero (functionFieldX_ne_zero F (RatFunc F))

/-- 多项式 `N` 写成 `y` 的幂与反转多项式之积的逆。 -/
theorem algebraMap_polynomial_eq_inv_pow_mul_reverse (N : Polynomial F) :
    algebraMap (Polynomial F) (RatFunc F) N =
      ((infinityCoord F (RatFunc F)) ^ N.natDegree)⁻¹ *
        algebraMap ↥(infinityPolynomials F (RatFunc F)) (RatFunc F) (reverseInY F (RatFunc F) N) := by
  have hy : infinityCoord F (RatFunc F) ≠ 0 := infinityCoord_ratFunc_ne_zero F
  rw [algebraMap_reverseInY F (RatFunc F) N, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hy), one_mul]

/-- 有理函数写成 `F[y]` 中两个元素之比。 -/
theorem exists_fraction_infinityPolynomials (z : RatFunc F) :
    ∃ x : ↥(infinityPolynomials F (RatFunc F)), ∃ y : ↥(infinityPolynomials F (RatFunc F)),
      y ≠ 0 ∧ z = algebraMap _ _ x / algebraMap _ _ y := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, 1, one_ne_zero, by simp⟩
  · have hnum : RatFunc.num z ≠ 0 := RatFunc.num_ne_zero hz
    have hden : RatFunc.denom z ≠ 0 := RatFunc.denom_ne_zero z
    have hy : infinityCoord F (RatFunc F) ≠ 0 := infinityCoord_ratFunc_ne_zero F
    have hYK : algebraMap ↥(infinityPolynomials F (RatFunc F)) (RatFunc F)
        (infinityChartX F (RatFunc F)) ≠ 0 := by
      intro h
      exact infinityChartX_ne_zero F (RatFunc F) (Subtype.ext h)
    have hnum' := algebraMap_polynomial_eq_inv_pow_mul_reverse F (RatFunc.num z)
    have hden' := algebraMap_polynomial_eq_inv_pow_mul_reverse F (RatFunc.denom z)
    have hz' : z = algebraMap (Polynomial F) (RatFunc F) (RatFunc.num z) /
        algebraMap (Polynomial F) (RatFunc F) (RatFunc.denom z) :=
      (RatFunc.num_div_denom z).symm
    rw [hz', hnum', hden']
    -- 令 `n = deg num`，`m = deg denom`，`A = reverseInY num`，`B = reverseInY denom`
    set n := (RatFunc.num z).natDegree with hn
    set m := (RatFunc.denom z).natDegree with hm
    set A := reverseInY F (RatFunc F) (RatFunc.num z) with hA
    set B := reverseInY F (RatFunc F) (RatFunc.denom z) with hB
    have hA0 : A ≠ 0 := reverseInY_ne_zero F (RatFunc F) hnum
    have hB0 : B ≠ 0 := reverseInY_ne_zero F (RatFunc F) hden
    have hAK : algebraMap ↥(infinityPolynomials F (RatFunc F)) (RatFunc F) A ≠ 0 := by
      intro h
      exact hA0 (Subtype.ext h)
    have hBK : algebraMap ↥(infinityPolynomials F (RatFunc F)) (RatFunc F) B ≠ 0 := by
      intro h
      exact hB0 (Subtype.ext h)
    rcases le_total n m with hnm | hmn
    · refine ⟨infinityChartX F (RatFunc F) ^ (m - n) * A, B, hB0, ?_⟩
      have hpow : (infinityCoord F (RatFunc F)) ^ m =
          (infinityCoord F (RatFunc F)) ^ (m - n) * (infinityCoord F (RatFunc F)) ^ n := by
        rw [← pow_add]
        congr 1
        omega
      have hyA : (infinityCoord F (RatFunc F)) =
          algebraMap ↥(infinityPolynomials F (RatFunc F)) (RatFunc F)
            (infinityChartX F (RatFunc F)) := by
        rw [infinityCoord]
        exact IsScalarTower.algebraMap_apply ↥(infinityPolynomials F (RatFunc F)) (InfinityIntegers F (RatFunc F)) (RatFunc F) (infinityChartX F (RatFunc F))
      rw [hpow, hyA, map_mul, map_pow]
      field_simp
    · refine ⟨A, infinityChartX F (RatFunc F) ^ (n - m) * B, ?_, ?_⟩
      · exact mul_ne_zero (pow_ne_zero (n - m) (infinityChartX_ne_zero F (RatFunc F))) hB0
      · have hpow : (infinityCoord F (RatFunc F)) ^ n =
            (infinityCoord F (RatFunc F)) ^ (n - m) * (infinityCoord F (RatFunc F)) ^ m := by
          rw [← pow_add]
          congr 1
          omega
        have hyA : (infinityCoord F (RatFunc F)) =
            algebraMap ↥(infinityPolynomials F (RatFunc F)) (RatFunc F)
              (infinityChartX F (RatFunc F)) := by
          rw [infinityCoord]
          exact IsScalarTower.algebraMap_apply ↥(infinityPolynomials F (RatFunc F)) (InfinityIntegers F (RatFunc F)) (RatFunc F) (infinityChartX F (RatFunc F))
        rw [hpow, hyA, map_mul, map_pow]
        field_simp

/-- 倒数图表的仿射环以 `K` 为分式域。 -/
theorem isFractionRing_infinityPolynomials :
    IsFractionRing ↥(infinityPolynomials F (RatFunc F)) (RatFunc F) := by
  change IsLocalization (nonZeroDivisors ↥(infinityPolynomials F (RatFunc F))) (RatFunc F)
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    have hy : (y : ↥(infinityPolynomials F (RatFunc F))) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
    have hyK : algebraMap ↥(infinityPolynomials F (RatFunc F)) (RatFunc F) y ≠ 0 := by
      intro h
      exact hy (Subtype.ext h)
    exact isUnit_iff_ne_zero.mpr hyK
  · intro z
    obtain ⟨x, y, hy, hxy⟩ := exists_fraction_infinityPolynomials F z
    have hyK : algebraMap ↥(infinityPolynomials F (RatFunc F)) (RatFunc F) y ≠ 0 := by
      intro h
      exact hy (Subtype.ext h)
    refine ⟨(x, ⟨y, mem_nonZeroDivisors_iff_ne_zero.mpr hy⟩), ?_⟩
    rw [hxy, div_mul_cancel₀ _ hyK]
  · intro x y hxy
    exact ⟨1, by simpa using Subtype.ext hxy⟩

/-! ## 无穷远整数环 ≅ 多项式环 -/

theorem infinityIntegers_algebraMap_injective :
    Function.Injective (algebraMap ↥(infinityPolynomials F (RatFunc F))
      (InfinityIntegers F (RatFunc F))) := by
  haveI := isFractionRing_infinityPolynomials F
  intro a b h
  apply IsFractionRing.injective ↥(infinityPolynomials F (RatFunc F)) (RatFunc F)
  have h' := congrArg (algebraMap (InfinityIntegers F (RatFunc F)) (RatFunc F)) h
  rwa [← IsScalarTower.algebraMap_apply ↥(infinityPolynomials F (RatFunc F))
    (InfinityIntegers F (RatFunc F)) (RatFunc F)] at h'

theorem infinityIntegers_algebraMap_surjective :
    Function.Surjective (algebraMap ↥(infinityPolynomials F (RatFunc F))
      (InfinityIntegers F (RatFunc F))) := by
  haveI := isFractionRing_infinityPolynomials F
  intro y
  have hy : IsIntegral ↥(infinityPolynomials F (RatFunc F)) (y : RatFunc F) := y.2
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy
  refine ⟨g, ?_⟩
  apply Subtype.ext
  change algebraMap (InfinityIntegers F (RatFunc F)) (RatFunc F)
    (algebraMap ↥(infinityPolynomials F (RatFunc F)) (InfinityIntegers F (RatFunc F)) g)
    = (y : RatFunc F)
  rw [← IsScalarTower.algebraMap_apply ↥(infinityPolynomials F (RatFunc F))
    (InfinityIntegers F (RatFunc F)) (RatFunc F)]
  exact hg

/-- 无穷远整数环与倒数仿射环的规范同构（`F`-代数等价）。 -/
noncomputable def infinityIntegersAlgEquiv :
    InfinityIntegers F (RatFunc F) ≃ₐ[F] ↥(infinityPolynomials F (RatFunc F)) :=
  (AlgEquiv.ofBijective
    (IsScalarTower.toAlgHom F ↥(infinityPolynomials F (RatFunc F))
      (InfinityIntegers F (RatFunc F)))
    ⟨infinityIntegers_algebraMap_injective F, infinityIntegers_algebraMap_surjective F⟩).symm

/-- 无穷远整数环与多项式环的规范同构（`F`-代数等价）。 -/
noncomputable def infinityIntegersPolyAlgEquiv :
    InfinityIntegers F (RatFunc F) ≃ₐ[F] Polynomial F :=
  (infinityIntegersAlgEquiv F).trans (infinityPolynomialsAlgEquiv F (RatFunc F)).symm

/-- 无穷远整数环与多项式环的规范同构。 -/
noncomputable def infinityIntegersEquiv :
    InfinityIntegers F (RatFunc F) ≃+* Polynomial F :=
  (infinityIntegersPolyAlgEquiv F).toRingEquiv

@[simp]
theorem infinityIntegersEquiv_algebraMap (g : ↥(infinityPolynomials F (RatFunc F))) :
    infinityIntegersEquiv F
      (algebraMap ↥(infinityPolynomials F (RatFunc F)) (InfinityIntegers F (RatFunc F)) g)
      = (infinityPolynomialsAlgEquiv F (RatFunc F)).symm g := by
  have h : infinityIntegersAlgEquiv F
      (algebraMap ↥(infinityPolynomials F (RatFunc F)) (InfinityIntegers F (RatFunc F)) g) = g :=
    AlgEquiv.symm_apply_apply _ _
  simp [infinityIntegersEquiv, infinityIntegersPolyAlgEquiv, h]

/-- 无穷远位置：倒数图表中 `(y)` 对应的位置。 -/
noncomputable def infinityPlace : InfinityPlace F (RatFunc F) where
  asIdeal := Ideal.comap (infinityIntegersEquiv F).toRingHom
    (Ideal.span {(Polynomial.X : Polynomial F)})
  isPrime := by
    haveI : (Ideal.span {(Polynomial.X : Polynomial F)}).IsPrime :=
      (PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X).isPrime
    exact Ideal.IsPrime.comap (infinityIntegersEquiv F).toRingHom
  ne_bot := by
    intro hbot
    have hb : Ideal.span ({(Polynomial.X : Polynomial F)} : Set (Polynomial F)) = ⊥ :=
      Ideal.eq_bot_of_comap_eq_bot' (infinityIntegersEquiv F).surjective hbot
    exact Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp hb)

/-- 无穷远整数环元素在无穷远位置处的阶等于其像的多项式重数。 -/
theorem infinityOrder_infinityPlace_algebraMap {r : InfinityIntegers F (RatFunc F)} (hr : r ≠ 0) :
    infinityOrder F (RatFunc F) (infinityPlace F)
        (algebraMap (InfinityIntegers F (RatFunc F)) (RatFunc F) r) =
      (multiplicity (Polynomial.X : Polynomial F) (infinityIntegersEquiv F r) : ℤ) := by
  rw [infinityOrder_algebraMap_eq_multiplicity F (RatFunc F) (infinityPlace F) hr]
  simp only [infinityPlace, RingEquiv.toRingHom_eq_coe]
  rw [multiplicity_comap_span_eq (infinityIntegersEquiv F) (Polynomial.X) r,
    Ideal.multiplicity_span_eq_multiplicity]

/-- 无穷远图表坐标 `y` 在无穷远位置处的阶为一。 -/
theorem infinityOrder_infinityPlace_infinityCoord :
    infinityOrder F (RatFunc F) (infinityPlace F) (infinityCoord F (RatFunc F)) = 1 := by
  have hX := algebraMap_infinityChartX_ne_zero F (RatFunc F)
  rw [infinityCoord, infinityOrder_infinityPlace_algebraMap F hX]
  have hmap : infinityIntegersEquiv F
      (algebraMap ↥(infinityPolynomials F (RatFunc F)) (InfinityIntegers F (RatFunc F))
        (infinityChartX F (RatFunc F))) = (Polynomial.X : Polynomial F) := by
    rw [infinityIntegersEquiv_algebraMap]
    simp [infinityChartX]
  rw [hmap]
  have hfm : FiniteMultiplicity (Polynomial.X : Polynomial F) (Polynomial.X : Polynomial F) :=
    FiniteMultiplicity.of_prime_left
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp Polynomial.irreducible_X)
      Polynomial.X_ne_zero
  rw [multiplicity_self hfm, Nat.cast_one]

/-- **多项式在无穷远处的阶**：等于其次数的相反数。 -/
theorem infinityOrder_infinityPlace_polynomial {f : Polynomial F} (hf : f ≠ 0) :
    infinityOrder F (RatFunc F) (infinityPlace F) (algebraMap (Polynomial F) (RatFunc F) f)
      = -(f.natDegree : ℤ) := by
  have hy : infinityCoord F (RatFunc F) ≠ 0 := infinityCoord_ratFunc_ne_zero F
  set r : InfinityIntegers F (RatFunc F) :=
    algebraMap ↥(infinityPolynomials F (RatFunc F)) (InfinityIntegers F (RatFunc F))
      (reverseInY F (RatFunc F) f) with hr
  have hr0 : r ≠ 0 := by
    intro h
    have h' : algebraMap ↥(infinityPolynomials F (RatFunc F)) (InfinityIntegers F (RatFunc F))
        (reverseInY F (RatFunc F) f) = 0 := by
      rw [← hr]; exact h
    exact reverseInY_ne_zero F (RatFunc F) hf (infinityIntegers_algebraMap_injective F (by
      rw [h', map_zero]))
  have hrK0 : algebraMap (InfinityIntegers F (RatFunc F)) (RatFunc F) r ≠ 0 :=
    (IsFractionRing.injective (InfinityIntegers F (RatFunc F)) (RatFunc F)).ne hr0
  have hr_ord : infinityOrder F (RatFunc F) (infinityPlace F)
      (algebraMap (InfinityIntegers F (RatFunc F)) (RatFunc F) r) = 0 := by
    rw [infinityOrder_eq_zero_iff F (RatFunc F) (infinityPlace F) hrK0,
      IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro hmem
    have hmem' : infinityIntegersEquiv F r ∈ Ideal.span {(Polynomial.X : Polynomial F)} := by
      rw [infinityPlace] at hmem
      exact hmem
    rw [hr, infinityIntegersEquiv_algebraMap] at hmem'
    have hrev : (infinityPolynomialsAlgEquiv F (RatFunc F)).symm (reverseInY F (RatFunc F) f)
        = f.reverse := AlgEquiv.symm_apply_apply _ _
    rw [hrev] at hmem'
    have hc : f.reverse.coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_reverse]
      exact Polynomial.leadingCoeff_ne_zero.mpr hf
    have hdvd : (Polynomial.X : Polynomial F) ∣ f.reverse :=
      Ideal.mem_span_singleton.mp hmem'
    rw [Polynomial.X_dvd_iff] at hdvd
    exact hc hdvd
  have hy_pow : ∀ n : ℕ, infinityOrder F (RatFunc F) (infinityPlace F)
      ((infinityCoord F (RatFunc F)) ^ n) = (n : ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, infinityOrder_mul F (RatFunc F) _ (pow_ne_zero _ hy) hy, ih,
          infinityOrder_infinityPlace_infinityCoord]
        push_cast
        ring
  rw [algebraMap_polynomial_eq_inv_pow_mul_reverse F f]
  rw [show algebraMap ↥(infinityPolynomials F (RatFunc F)) (RatFunc F) (reverseInY F (RatFunc F) f)
      = algebraMap (InfinityIntegers F (RatFunc F)) (RatFunc F) r from
    (IsScalarTower.algebraMap_apply ↥(infinityPolynomials F (RatFunc F))
      (InfinityIntegers F (RatFunc F)) (RatFunc F) _).symm]
  rw [infinityOrder_mul F (RatFunc F) _ (inv_ne_zero (pow_ne_zero _ hy)) hrK0,
    infinityOrder_inv, hy_pow, hr_ord]
  ring

/-- 无穷远位置的剩余次数为一。 -/
theorem infinityDegree_infinityPlace : infinityDegree F (RatFunc F) (infinityPlace F) = 1 := by
  unfold infinityDegree
  have hIJ : Ideal.span {(Polynomial.X : Polynomial F)} =
      (infinityPlace F).asIdeal.map
        ((infinityIntegersPolyAlgEquiv F) : InfinityIntegers F (RatFunc F) →+* Polynomial F) := by
    have hcoe : ((infinityIntegersPolyAlgEquiv F) : InfinityIntegers F (RatFunc F) →+* Polynomial F) =
        (infinityIntegersEquiv F : InfinityIntegers F (RatFunc F) →+* Polynomial F) := by
      apply RingHom.ext
      intro x
      simp [infinityIntegersEquiv]
    rw [infinityPlace, hcoe]
    simp only [RingEquiv.toRingHom_eq_coe]
    exact (Ideal.map_comap_of_surjective
      (infinityIntegersEquiv F : InfinityIntegers F (RatFunc F) →+* Polynomial F)
      (infinityIntegersEquiv F).surjective
      (Ideal.span {(Polynomial.X : Polynomial F)})).symm
  calc Module.finrank F (InfinityIntegers F (RatFunc F) ⧸ (infinityPlace F).asIdeal)
      = Module.finrank F (Polynomial F ⧸ Ideal.span {(Polynomial.X : Polynomial F)}) :=
        LinearEquiv.finrank_eq
          (Ideal.quotientEquivAlg (infinityPlace F).asIdeal
            (Ideal.span {(Polynomial.X : Polynomial F)}) (infinityIntegersPolyAlgEquiv F)
            hIJ).toLinearEquiv
    _ = Module.finrank F F :=
        LinearEquiv.finrank_eq (quotientSpanXAlgEquiv F).toLinearEquiv
    _ = 1 := Module.finrank_self F

end

end FormalDerivative
