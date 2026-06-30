import FormalDerivative.Algebra.FunctionFieldTwoChartEulerFormula
import FormalDerivative.Algebra.FunctionFieldTransitionDet
import FormalDerivative.Algebra.FunctionFieldInfinityDiscriminantLocal
import FormalDerivative.Algebra.FunctionFieldDiscriminantDegree
import FormalDerivative.Algebra.FunctionFieldDiscriminantAtInfinity
import FormalDerivative.Algebra.FunctionFieldTwoChartTraceChange

/-!
# 两图判别式关系与 Smith 指数和

设 `P` 的列是 `Y^N bInf_j` 在有限图基 `b0` 下的坐标。跨图比较迹判别式得到
`disc₀`、`disc∞`、`det P` 与 `Y` 的幂之间的关系；在 `Y=0` 处取重数，
并用反射多项式在零点的重数为零，得到
`d₀ + δ∞⁰ = 2 (degY detP - rN)`。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors Matrix IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField Module Matrix

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b0 : Module.Basis ι F[X] (ringOfIntegers F K))
  (bInf : Module.Basis ι ↥(infinityPolynomials F K) (InfinityIntegers F K))

local notation "N" => twoChartTransitionN F K ι b0 bInf
local notation "Y" => infinityChartX F K
local notation "P" => twoChartTransitionP F K ι b0 bInf

/-- 若 `a*b` 是 `Y` 的幂，则从 `a` 中取出全部 `Y` 因子后，剩余因子必为单位。 -/
theorem associated_Y_pow_of_mul_eq_Y_pow {a b : ↥(infinityPolynomials F K)}
    (ha : a ≠ 0) {m : ℕ} (h : a * b = Y ^ m) :
    Associated a (Y ^ multiplicity Y a) := by
  have hYprime : Prime (Y : ↥(infinityPolynomials F K)) := infinityChartX_prime F K
  have hfin : FiniteMultiplicity Y a := FiniteMultiplicity.of_prime_left hYprime ha
  obtain ⟨c, hac, hcY⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hc0 : c ≠ 0 := by
    intro hc0
    apply ha
    rw [hac, hc0, mul_zero]
  have hcb : c * (Y ^ multiplicity Y a * b) = Y ^ m := by
    calc
      c * (Y ^ multiplicity Y a * b) = a * b := by
        conv_rhs => rw [hac]
        ring
      _ = Y ^ m := h
  have hc_unit : IsUnit c := by
    by_contra hcne
    obtain ⟨q, hqirr, hqc⟩ := WfDvdMonoid.exists_irreducible_factor hcne hc0
    have hqY : q ∣ Y ^ m := by
      rw [← hcb]
      exact hqc.trans (dvd_mul_right c (Y ^ multiplicity Y a * b))
    have hqprime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hqirr
    have hqYpow : q ∣ Y := hqprime.dvd_of_dvd_pow hqY
    have hqassoc : Associated q Y :=
      hqirr.dvd_irreducible_iff_associated hYprime.irreducible |>.mp hqYpow
    have hYc : Y ∣ c := hqassoc.symm.dvd.trans hqc
    exact hcY hYc
  obtain ⟨u, hu : (u : ↥(infinityPolynomials F K)) = c⟩ := hc_unit
  have hac' : a = Y ^ multiplicity Y a * ↑u := hac.trans (congrArg _ hu.symm)
  refine ⟨u⁻¹, ?_⟩
  calc
    a * ↑u⁻¹ = (Y ^ multiplicity Y a * ↑u) * ↑u⁻¹ := congrArg (· * ↑u⁻¹) hac'
    _ = Y ^ multiplicity Y a := by rw [mul_assoc, Units.mul_inv, mul_one]

/-- `detP` 与 `Y^v` 相伴，其中 `v=multiplicity Y detP`。 -/
theorem detP_associated_Y_pow_multiplicity :
    Associated (twoChartTransitionP F K ι b0 bInf).det
      (Y ^ multiplicity Y (twoChartTransitionP F K ι b0 bInf).det) := by
  have hp0 := twoChartTransition_detP_ne_zero F K b0 bInf
  exact associated_Y_pow_of_mul_eq_Y_pow F K hp0
    (twoChartTransition_detP_mul_detQ F K b0 bInf)

/-- 相伴于 `Y` 的幂的元素，其 `degY` 等于该幂指数。 -/
theorem degY_eq_multiplicity_of_associated_Y_pow {a : ↥(infinityPolynomials F K)}
    (v : ℕ) (ha : Associated a (Y ^ v)) : degY F K a = v := by
  rw [degY_associated F K ha, degY_pow]
  have hYdeg : degY F K Y = 1 := by
    unfold degY infinityChartX
    simp
  rw [hYdeg, mul_one]

/-- **A：`degY detP = multiplicity Y detP`。** -/
theorem degY_detP_eq_multiplicity :
    degY F K (twoChartTransitionP F K ι b0 bInf).det =
      multiplicity Y (twoChartTransitionP F K ι b0 bInf).det :=
  degY_eq_multiplicity_of_associated_Y_pow F K _
    (detP_associated_Y_pow_multiplicity F K b0 bInf)

#print axioms degY_detP_eq_multiplicity

/-- 缩放基 `v_j=Y^N bInf_j` 后，在公共扩域 `K` 中的行列式关系。 -/
theorem twoChart_scaled_discriminant_det_eq_K :
    functionFieldXInv F K ^ (2 * Fintype.card ι * N) *
        algebraMap ↥(infinityPolynomials F K) K (infinityDiscA F K ι bInf) =
      algebraMap ↥(infinityPolynomials F K) K
          (twoChartTransitionP F K ι b0 bInf).det ^ 2 *
        algebraMap F[X] K (discA F K ι b0) := by
  let u : ι → K := fun i => (b0 i : K)
  let v : ι → K := fun j => functionFieldXInv F K ^ N * (bInf j : K)
  let T₀ : Matrix ι ι F⟮X⟯ := traceMatrix F K ι b0
  let U : Matrix ι ι ↥(infinityChartField F K) :=
    (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)).mapMatrix
      (twoChartTransitionP F K ι b0 bInf)
  let Yk : ↥(infinityChartField F K) :=
    algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) Y
  let S : Matrix ι ι ↥(infinityChartField F K) :=
    Algebra.traceMatrix ↥(infinityChartField F K) v
  have hchange : ∀ j, v j = ∑ i, (U i j : K) • u i := by
    intro j
    have hcol := twoChartTransitionP_column_K F K ι b0 bInf j
    calc
      v j = ∑ i, algebraMap ↥(infinityPolynomials F K) K
          (twoChartTransitionP F K ι b0 bInf i j) * (b0 i : K) := hcol.symm
      _ = ∑ i, (U i j : K) • u i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Algebra.smul_def]
        rfl
  have hT₀ : ∀ i j, T₀ i j = Algebra.trace F⟮X⟯ K (u i * u j) := fun _ _ => rfl
  have htr := infinityTraceMatrix_det_map_eq F K u v T₀ U hchange hT₀
  change (S.map (algebraMap ↥(infinityChartField F K) K)).det =
    (algebraMap ↥(infinityChartField F K) K U.det) ^ 2 *
      algebraMap F⟮X⟯ K T₀.det at htr
  have htr' : algebraMap ↥(infinityChartField F K) K S.det =
      algebraMap ↥(infinityChartField F K) K U.det ^ 2 *
        algebraMap F⟮X⟯ K T₀.det := by
    rw [RingHom.map_det]
    exact htr
  have hYkK : algebraMap ↥(infinityChartField F K) K Yk = functionFieldXInv F K := by
    exact transitionY_val F K
  let Sk : Matrix ι ι K := S.map (algebraMap ↥(infinityChartField F K) K)
  have hSk : Sk = functionFieldXInv F K ^ (2 * N) •
      (infinityTraceMatrix F K ι bInf).map (algebraMap ↥(infinityChartField F K) K) := by
    ext i j
    change Algebra.trace ↥(infinityChartField F K) K (v i * v j) =
      functionFieldXInv F K ^ (2 * N) *
        Algebra.trace ↥(infinityChartField F K) K ((bInf i : K) * (bInf j : K))
    have hvi : v i = algebraMap ↥(infinityChartField F K) K (Yk ^ N) * (bInf i : K) := by
      change functionFieldXInv F K ^ N * (bInf i : K) = _
      rw [map_pow, hYkK]
    have hvj : v j = algebraMap ↥(infinityChartField F K) K (Yk ^ N) * (bInf j : K) := by
      change functionFieldXInv F K ^ N * (bInf j : K) = _
      rw [map_pow, hYkK]
    rw [hvi, hvj]
    have hprod : algebraMap ↥(infinityChartField F K) K (Yk ^ N) * (bInf i : K) *
        (algebraMap ↥(infinityChartField F K) K (Yk ^ N) * (bInf j : K)) =
        algebraMap ↥(infinityChartField F K) K (Yk ^ (2 * N)) *
          ((bInf i : K) * (bInf j : K)) := by
      rw [show 2 * N = N + N by omega, pow_add, map_mul]
      ring
    have hY2K : algebraMap ↥(infinityChartField F K) K (Yk ^ (2 * N)) =
        functionFieldXInv F K ^ (2 * N) := by rw [map_pow, hYkK]
    rw [hprod, ← Algebra.smul_def (Yk ^ (2 * N)) ((bInf i : K) * (bInf j : K)),
      map_smul]
    change algebraMap ↥(infinityChartField F K) K
        (Yk ^ (2 * N) * Algebra.trace ↥(infinityChartField F K) K
          ((bInf i : K) * (bInf j : K))) = _
    rw [map_mul, hY2K]
    rfl
  have hdetS : Sk.det = functionFieldXInv F K ^ (2 * Fintype.card ι * N) *
      algebraMap ↥(infinityPolynomials F K) K (infinityDiscA F K ι bInf) := by
    rw [hSk, Matrix.det_smul]
    have hdetInf : ((infinityTraceMatrix F K ι bInf).map
        (algebraMap ↥(infinityChartField F K) K)).det =
        algebraMap ↥(infinityPolynomials F K) K (infinityDiscA F K ι bInf) := by
      have hmapdet := RingHom.map_det (algebraMap ↥(infinityChartField F K) K)
        (infinityTraceMatrix F K ι bInf)
      rw [← infinityDiscA_spec] at hmapdet
      exact hmapdet.symm.trans
        (IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K)
          ↥(infinityChartField F K) K _).symm
    rw [hdetInf]
    congr 1
    rw [← pow_mul]
    congr 1
    ring
  change Sk.det = _ at htr
  rw [hdetS] at htr
  have hUdet : algebraMap ↥(infinityChartField F K) K U.det =
      algebraMap ↥(infinityPolynomials F K) K
        (twoChartTransitionP F K ι b0 bInf).det := by
    rw [← RingHom.map_det]
    rfl
  rw [hUdet] at htr
  have hT₀det : algebraMap F⟮X⟯ K T₀.det = algebraMap F[X] K (discA F K ι b0) := by
    calc
      algebraMap F⟮X⟯ K T₀.det =
          algebraMap F⟮X⟯ K (algebraMap F[X] F⟮X⟯ (discA F K ι b0)) := by
        rw [discA_spec]
      _ = algebraMap F[X] K (discA F K ι b0) :=
        (IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K _).symm
  rw [hT₀det] at htr
  exact htr

/-- 有限图判别式的反射恒等式在公共扩域 `K` 中的形式。 -/
theorem twoChart_discA_reflection_mul_pow_eq_K :
    algebraMap F[X] K (discA F K ι b0) * functionFieldXInv F K ^ (discA F K ι b0).natDegree =
      ((infinityPolynomialsAlgEquiv F K (discA F K ι b0).reverse :
        ↥(infinityPolynomials F K)) : K) := by
  set d₀ : ℕ := (discA F K ι b0).natDegree with hd₀
  have h := congrArg (algebraMap F⟮X⟯ K)
    (aeval_XInv_reverse_mul_pow F (discA F K ι b0))
  rw [map_mul, map_pow] at h
  have hXinv : algebraMap F⟮X⟯ K (RatFunc.X⁻¹ : F⟮X⟯) = functionFieldXInv F K :=
    (functionFieldXInv_eq F K).symm
  have haeval : algebraMap F⟮X⟯ K
      (Polynomial.aeval (RatFunc.X⁻¹ : F⟮X⟯) (discA F K ι b0).reverse) =
      Polynomial.aeval (functionFieldXInv F K) (discA F K ι b0).reverse := by
    rw [← hXinv]
    exact (Polynomial.aeval_algHom_apply
      (IsScalarTower.toAlgHom F F⟮X⟯ K) (RatFunc.X⁻¹ : F⟮X⟯)
      (discA F K ι b0).reverse).symm
  rw [haeval] at h
  have hleft : algebraMap F⟮X⟯ K (algebraMap F[X] F⟮X⟯ (discA F K ι b0)) =
      algebraMap F[X] K (discA F K ι b0) :=
    (IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K _).symm
  rw [hleft] at h
  have hXpow : algebraMap F⟮X⟯ K (RatFunc.X : F⟮X⟯) ^ (discA F K ι b0).natDegree =
      functionFieldX F K ^ (discA F K ι b0).natDegree := rfl
  rw [hXpow] at h
  rw [← hd₀] at h
  rw [infinityPolynomialsAlgEquiv_apply_coe]
  rw [← h, mul_assoc, twoChart_functionFieldX_pow_mul_XInv_pow, mul_one]

/-- 判别式基变换与反射合并后，在公共扩域 `K` 中的多项式等式。 -/
theorem twoChart_discriminant_polynomial_relation_K :
    functionFieldXInv F K ^ (2 * Fintype.card ι * N + (discA F K ι b0).natDegree) *
        algebraMap ↥(infinityPolynomials F K) K (infinityDiscA F K ι bInf) =
      algebraMap ↥(infinityPolynomials F K) K
          (twoChartTransitionP F K ι b0 bInf).det ^ 2 *
        ((infinityPolynomialsAlgEquiv F K (discA F K ι b0).reverse :
          ↥(infinityPolynomials F K)) : K) := by
  let Pdet : ↥(infinityPolynomials F K) :=
    (twoChartTransitionP F K ι b0 bInf).det
  have hdet := twoChart_scaled_discriminant_det_eq_K F K b0 bInf
  have hrefl := twoChart_discA_reflection_mul_pow_eq_K F K b0
  calc
    functionFieldXInv F K ^ (2 * Fintype.card ι * N + (discA F K ι b0).natDegree) *
        algebraMap ↥(infinityPolynomials F K) K (infinityDiscA F K ι bInf) =
      functionFieldXInv F K ^ (discA F K ι b0).natDegree *
        (functionFieldXInv F K ^ (2 * Fintype.card ι * N) *
          algebraMap ↥(infinityPolynomials F K) K (infinityDiscA F K ι bInf)) := by
      rw [pow_add]
      ring
    _ = functionFieldXInv F K ^ (discA F K ι b0).natDegree *
        (algebraMap ↥(infinityPolynomials F K) K Pdet ^ 2 *
          algebraMap F[X] K (discA F K ι b0)) := by rw [hdet]
    _ = algebraMap ↥(infinityPolynomials F K) K Pdet ^ 2 *
        (algebraMap F[X] K (discA F K ι b0) *
          functionFieldXInv F K ^ (discA F K ι b0).natDegree) := by ring
    _ = algebraMap ↥(infinityPolynomials F K) K Pdet ^ 2 *
        ((infinityPolynomialsAlgEquiv F K (discA F K ι b0).reverse :
          ↥(infinityPolynomials F K)) : K) := by rw [hrefl]

/-- 由于 `K` 是多项式环的 faithful 代数，上述等式可收回 `F[Y]`。 -/
theorem twoChart_discriminant_polynomial_relation :
    Y ^ (2 * Fintype.card ι * N + (discA F K ι b0).natDegree) *
        infinityDiscA F K ι bInf =
      (twoChartTransitionP F K ι b0 bInf).det ^ 2 *
        infinityPolynomialsAlgEquiv F K (discA F K ι b0).reverse := by
  apply FaithfulSMul.algebraMap_injective ↥(infinityPolynomials F K) K
  simp only [map_mul, map_pow]
  have hY : algebraMap ↥(infinityPolynomials F K) K Y = functionFieldXInv F K :=
    transitionY_val F K
  rw [hY]
  exact twoChart_discriminant_polynomial_relation_K F K b0 bInf

/-- 取 `v_Y` 后的自然数形式：`2rN+d₀+vY(disc∞)=2vY(detP)`。 -/
theorem twoChart_multiplicity_relation_nat :
    2 * Fintype.card ι * N + (discA F K ι b0).natDegree +
        multiplicity Y (infinityDiscA F K ι bInf) =
      2 * multiplicity Y (twoChartTransitionP F K ι b0 bInf).det := by
  let k : ℕ := 2 * Fintype.card ι * N + (discA F K ι b0).natDegree
  let revY : ↥(infinityPolynomials F K) :=
    infinityPolynomialsAlgEquiv F K (discA F K ι b0).reverse
  let Pdet : ↥(infinityPolynomials F K) :=
    (twoChartTransitionP F K ι b0 bInf).det
  have hYprime : Prime Y := infinityChartX_prime F K
  have hY0 : Y ≠ 0 := transitionY_ne_zero F K
  have hdiscInf0 : infinityDiscA F K ι bInf ≠ 0 := infinityDiscA_ne_zero F K ι bInf
  have hPdet0 : Pdet ≠ 0 := twoChartTransition_detP_ne_zero F K b0 bInf
  have hrev0 : revY ≠ 0 := by
    exact (infinityPolynomialsAlgEquiv F K).injective.ne
      (Polynomial.reverse_eq_zero.not.mpr (discA_ne_zero F K ι b0))
  have hleft0 : Y ^ k * infinityDiscA F K ι bInf ≠ 0 :=
    mul_ne_zero (pow_ne_zero k hY0) hdiscInf0
  have hright0 : Pdet ^ 2 * revY ≠ 0 := mul_ne_zero (pow_ne_zero 2 hPdet0) hrev0
  have hfinLeft : FiniteMultiplicity Y (Y ^ k * infinityDiscA F K ι bInf) :=
    FiniteMultiplicity.of_prime_left hYprime hleft0
  have hfinRight : FiniteMultiplicity Y (Pdet ^ 2 * revY) :=
    FiniteMultiplicity.of_prime_left hYprime hright0
  have hrev : multiplicity Y revY = 0 := by
    have hconst : (discA F K ι b0).reverse.coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_reverse]
      exact Polynomial.leadingCoeff_ne_zero.mpr (discA_ne_zero F K ι b0)
    have hnotX : ¬ (Polynomial.X : F[X]) ∣ (discA F K ι b0).reverse := by
      rw [Polynomial.X_dvd_iff]
      exact hconst
    have hnotY : ¬ Y ∣ revY := by
      intro hdvd
      apply hnotX
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨(infinityPolynomialsAlgEquiv F K).symm q, ?_⟩
      apply (infinityPolynomialsAlgEquiv F K).injective
      rw [map_mul, AlgEquiv.apply_symm_apply]
      exact hq
    exact multiplicity_eq_zero_of_not_dvd hnotY
  have h := congrArg (multiplicity Y) (twoChart_discriminant_polynomial_relation F K b0 bInf)
  change multiplicity Y (Y ^ k * infinityDiscA F K ι bInf) =
    multiplicity Y (Pdet ^ 2 * revY) at h
  rw [multiplicity_mul hYprime hfinLeft, multiplicity_mul hYprime hfinRight,
    multiplicity_pow_self_of_prime hYprime k, multiplicity_pow hYprime, hrev] at h
  simpa [k, Pdet] using h

/-- **显式整数关系**：`d₀ + δ∞⁰ = 2(vY(detP)−rN)`。 -/
theorem twoChart_natDegree_discA_add_infinityZeroPart_eq_two_mul_multiplicity_sub :
    ((discA F K ι b0).natDegree : ℤ) +
        infinityDivisorDegree F K (infinityDifferentZeroPart F K) =
      2 * ((multiplicity Y (twoChartTransitionP F K ι b0 bInf).det : ℤ) -
        (Fintype.card ι * N : ℤ)) := by
  have hnat := twoChart_multiplicity_relation_nat F K b0 bInf
  have hδ : (multiplicity Y (infinityDiscA F K ι bInf) : ℤ) =
      infinityDivisorDegree F K (infinityDifferentZeroPart F K) :=
    int_multiplicity_chartX_discA_eq_degree_zeroPart F K bInf
  have hcast := congrArg (fun n : ℕ => (n : ℤ)) hnat
  push_cast at hcast
  rw [hδ] at hcast
  ring_nf at hcast ⊢
  linarith

/-- **最终 Smith 和关系**：`d₀ + δ∞⁰ = 2S`，其中 `S=degY detP−rN`。 -/
theorem twoChart_discriminant_zeroPart_eq_two_mul_smithSum
    (d₀ δ S : ℤ)
    (hd₀ : d₀ = ((discA F K ι b0).natDegree : ℤ))
    (hδ : δ = infinityDivisorDegree F K (infinityDifferentZeroPart F K))
    (hS : S = (degY F K (twoChartTransitionP F K ι b0 bInf).det : ℤ) -
      (Fintype.card ι * N : ℤ)) :
    d₀ + δ = 2 * S := by
  subst d₀
  subst δ
  subst S
  rw [degY_detP_eq_multiplicity F K b0 bInf]
  exact twoChart_natDegree_discA_add_infinityZeroPart_eq_two_mul_multiplicity_sub F K b0 bInf

/-- 完全展开 `d₀`、`δ`、`S` 的显式最终形式。 -/
theorem twoChart_natDegree_discA_add_infinityZeroPart_eq_two_mul_smithSum :
    ((discA F K ι b0).natDegree : ℤ) +
        infinityDivisorDegree F K (infinityDifferentZeroPart F K) =
      2 * ((degY F K (twoChartTransitionP F K ι b0 bInf).det : ℤ) -
        (Fintype.card ι * twoChartTransitionN F K ι b0 bInf : ℤ)) := by
  exact twoChart_discriminant_zeroPart_eq_two_mul_smithSum F K b0 bInf
    ((discA F K ι b0).natDegree : ℤ)
    (infinityDivisorDegree F K (infinityDifferentZeroPart F K))
    ((degY F K (twoChartTransitionP F K ι b0 bInf).det : ℤ) -
      (Fintype.card ι * twoChartTransitionN F K ι b0 bInf : ℤ))
    rfl rfl rfl

/-- 直接以分歧除子全次数和无穷零部分次数表示的最终等式。 -/
theorem twoChart_fullDivisorDegree_different_add_infinityZeroPart_eq_two_mul_smithSum :
    fullDivisorDegree F K (differentDivisor F K) +
        infinityDivisorDegree F K (infinityDifferentZeroPart F K) =
      2 * ((degY F K (twoChartTransitionP F K ι b0 bInf).det : ℤ) -
        (Fintype.card ι * N : ℤ)) := by
  have hd₀ := natCast_natDegree_discA_eq_fullDivisorDegree_differentDivisor F K ι b0
  have hmain := twoChart_discriminant_zeroPart_eq_two_mul_smithSum F K b0 bInf
    (fullDivisorDegree F K (differentDivisor F K))
    (infinityDivisorDegree F K (infinityDifferentZeroPart F K))
    ((degY F K (twoChartTransitionP F K ι b0 bInf).det : ℤ) -
      (Fintype.card ι * N : ℤ))
    hd₀.symm rfl rfl
  exact hmain

/-- 任务 C 的存在性装配：显式给出 `d₀`、`δ`、`S` 及其定义等式。 -/
theorem exists_twoChart_discriminant_degrees_and_smithSum_relation :
    ∃ d₀ δ S : ℤ,
      fullDivisorDegree F K (differentDivisor F K) = d₀ ∧
      infinityDivisorDegree F K (infinityDifferentZeroPart F K) = δ ∧
      S = (degY F K (twoChartTransitionP F K ι b0 bInf).det : ℤ) -
        (Fintype.card ι * N : ℤ) ∧
      d₀ + δ = 2 * S := by
  refine ⟨fullDivisorDegree F K (differentDivisor F K),
    infinityDivisorDegree F K (infinityDifferentZeroPart F K),
    (degY F K (twoChartTransitionP F K ι b0 bInf).det : ℤ) -
      (Fintype.card ι * N : ℤ), rfl, rfl, rfl, ?_⟩
  exact twoChart_fullDivisorDegree_different_add_infinityZeroPart_eq_two_mul_smithSum
    F K b0 bInf

/-- 有限图次数桥：`d₀=fullDivisorDegree differentDivisor`（反向）。 -/
theorem twoChart_discriminant_d0_eq_fullDivisorDegree :
    ((discA F K ι b0).natDegree : ℤ) = fullDivisorDegree F K (differentDivisor F K) :=
  natCast_natDegree_discA_eq_fullDivisorDegree_differentDivisor F K ι b0

/-- 供 canonical 装配的 `hd₀`：`fullDivisorDegree differentDivisor = d₀`。 -/
theorem twoChart_canonical_hd0 :
    fullDivisorDegree F K (differentDivisor F K) =
      ((discA F K ι b0).natDegree : ℤ) :=
  (twoChart_discriminant_d0_eq_fullDivisorDegree F K b0).symm

/-- 无穷图局部桥：`vY(disc∞)=δ∞⁰`。 -/
theorem twoChart_discriminant_delta_eq_infinityZeroPart :
    (multiplicity Y (infinityDiscA F K ι bInf) : ℤ) =
      infinityDivisorDegree F K (infinityDifferentZeroPart F K) :=
  int_multiplicity_chartX_discA_eq_degree_zeroPart F K bInf

/-- 供 canonical 装配的 `hδ`：`δ∞⁰=vY(disc∞)`。 -/
theorem twoChart_canonical_hdelta :
    infinityDivisorDegree F K (infinityDifferentZeroPart F K) =
      (multiplicity Y (infinityDiscA F K ι bInf) : ℤ) :=
  (twoChart_discriminant_delta_eq_infinityZeroPart F K bInf).symm

/-- 供最终 Smith 和装配使用的 `hS`。 -/
theorem twoChart_smithSum_eq_degY_detP_sub_card_mul_N :
    (degY F K (twoChartTransitionP F K ι b0 bInf).det : ℤ) -
        (Fintype.card ι * N : ℤ) =
      (degY F K (twoChartTransitionP F K ι b0 bInf).det : ℤ) -
        (Fintype.card ι * twoChartTransitionN F K ι b0 bInf : ℤ) := rfl

#print axioms twoChart_discriminant_polynomial_relation
#print axioms twoChart_multiplicity_relation_nat
#print axioms twoChart_discriminant_zeroPart_eq_two_mul_smithSum
#print axioms twoChart_natDegree_discA_add_infinityZeroPart_eq_two_mul_smithSum
#print axioms twoChart_fullDivisorDegree_different_add_infinityZeroPart_eq_two_mul_smithSum
#print axioms exists_twoChart_discriminant_degrees_and_smithSum_relation
#print axioms twoChart_canonical_hd0
#print axioms twoChart_canonical_hdelta

end

end FormalDerivative
