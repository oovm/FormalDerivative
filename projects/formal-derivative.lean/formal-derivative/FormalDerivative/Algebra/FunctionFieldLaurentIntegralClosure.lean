import FormalDerivative.Algebra.FunctionFieldTwoChartH1
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.Integral

/-!
# 公共 Laurent 开集上的整闭包

本文件把 `twoChartB01`（即 `B0[1/X]` 在 `K` 中的像）与 Laurent 多项式底环
`F[X,X⁻¹]` 在 `K` 中的整闭包进行比较。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField LaurentPolynomial

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- `X` 是 `K` 的单位。 -/
theorem twoChart_isUnit_functionFieldX : IsUnit (functionFieldX F K) :=
  IsUnit.mk0 _ (functionFieldX_ne_zero F K)

/-- 把 Laurent 多项式的 `T` 送到 `K` 中的 `X`。 -/
noncomputable def twoChartLaurentEval : LaurentPolynomial F →+* K :=
  LaurentPolynomial.eval₂ (algebraMap F K) (twoChart_isUnit_functionFieldX F K).unit

/-- Laurent 多项式通过 `X ↦ X` 作用于 `K`。 -/
noncomputable instance twoChartLaurentAlgebra : Algebra (LaurentPolynomial F) K :=
  (twoChartLaurentEval F K).toAlgebra

/-- 同一求值映射的 `F`-代数同态版本。 -/
noncomputable def twoChartLaurentEvalAlgHom : LaurentPolynomial F →ₐ[F] K :=
  { twoChartLaurentEval F K with
    commutes' := fun a => by
      change twoChartLaurentEval F K (LaurentPolynomial.C a) = algebraMap F K a
      rw [twoChartLaurentEval, LaurentPolynomial.eval₂_C] }

@[simp] theorem twoChartLaurentEval_toLaurent (p : F[X]) :
    twoChartLaurentEval F K (Polynomial.toLaurent p) = algebraMap F[X] K p := by
  rw [twoChartLaurentEval, LaurentPolynomial.eval₂_toLaurent]
  rw [show ((twoChart_isUnit_functionFieldX F K).unit : K) =
    functionFieldX F K from IsUnit.unit_spec (twoChart_isUnit_functionFieldX F K)]
  exact eval₂_functionFieldX F K p

@[simp] theorem twoChartLaurentEval_T (n : ℤ) :
    twoChartLaurentEval F K (LaurentPolynomial.T n) =
      (((twoChart_isUnit_functionFieldX F K).unit ^ n : Kˣ) : K) := by
  exact LaurentPolynomial.eval₂_T (algebraMap F K)
    (twoChart_isUnit_functionFieldX F K).unit n

@[simp] theorem twoChartLaurentEval_T_nat (n : ℕ) :
    twoChartLaurentEval F K (LaurentPolynomial.T (n : ℤ)) =
      functionFieldX F K ^ n := by
    rw [twoChartLaurentEval_T]
    simp [IsUnit.unit_spec]

/-- `F[X,X⁻¹]` 在 `K` 中的像。 -/
noncomputable def twoChartLaurentPolynomials : Subalgebra F K :=
  (twoChartLaurentEvalAlgHom F K).range

/-- Laurent 底环对 `K` 的代数映射就是包含映射。 -/
noncomputable instance : Algebra ↥(twoChartLaurentPolynomials F K) K :=
  (Subalgebra.val (twoChartLaurentPolynomials F K)).toRingHom.toAlgebra

theorem twoChartLaurentPolynomials_algebraMap_apply
    (a : ↥(twoChartLaurentPolynomials F K)) :
    algebraMap ↥(twoChartLaurentPolynomials F K) K a = (a : K) :=
  rfl

theorem mem_twoChartLaurentPolynomials_iff {z : K} :
    z ∈ twoChartLaurentPolynomials F K ↔
      ∃ p : LaurentPolynomial F, twoChartLaurentEval F K p = z :=
  Iff.rfl

theorem algebraMap_FX_mem_twoChartLaurentPolynomials (p : F[X]) :
    algebraMap F[X] K p ∈ twoChartLaurentPolynomials F K := by
  rw [← twoChartLaurentEval_toLaurent F K p]
  exact ⟨Polynomial.toLaurent p, rfl⟩

theorem functionFieldX_mem_twoChartLaurentPolynomials :
    functionFieldX F K ∈ twoChartLaurentPolynomials F K := by
  rw [← twoChart_algebraMap_X F K]
  exact algebraMap_FX_mem_twoChartLaurentPolynomials F K Polynomial.X

theorem functionFieldXInv_mem_twoChartLaurentPolynomials :
    functionFieldXInv F K ∈ twoChartLaurentPolynomials F K := by
  have h : twoChartLaurentEval F K (LaurentPolynomial.T (-1)) =
      functionFieldXInv F K := by
    rw [twoChartLaurentEval_T]
    simp [functionFieldXInv, IsUnit.unit_spec]
  rw [← h]
  exact ⟨LaurentPolynomial.T (-1), rfl⟩

/-- 由 `X` 在 `K` 中的超越性，`F[X] → K` 为单射。 -/
theorem twoChart_algebraMap_FX_injective :
    Function.Injective (algebraMap F[X] K) := by
  intro p q hpq
  apply (transcendental_iff_injective.mp (transcendental_functionFieldX F K))
  simp only [Polynomial.aeval_def]
  rw [eval₂_functionFieldX, eval₂_functionFieldX]
  exact hpq

/-- Laurent 求值映射的核为零。 -/
theorem twoChartLaurentEval_eq_zero_iff {p : LaurentPolynomial F} :
    twoChartLaurentEval F K p = 0 ↔ p = 0 := by
  constructor
  · intro hp
    obtain ⟨n, p', hp'⟩ := p.exists_T_pow
    have heval : algebraMap F[X] K p' =
        functionFieldX F K ^ n * twoChartLaurentEval F K p := by
      have h := congrArg (twoChartLaurentEval F K) hp'
      rw [twoChartLaurentEval_toLaurent, map_mul, twoChartLaurentEval_T_nat] at h
      exact h.trans (mul_comm _ _)
    rw [hp, mul_zero] at heval
    have hp'0 : p' = 0 := twoChart_algebraMap_FX_injective F K (by
      rw [heval, map_zero])
    have hT : p * LaurentPolynomial.T (n : ℤ) = 0 := by
      rw [← hp', hp'0, map_zero]
    exact (LaurentPolynomial.isUnit_T (n : ℤ)).mul_left_eq_zero.mp hT
  · rintro rfl
    exact map_zero _

/-- Laurent 求值映射为单射。 -/
theorem twoChartLaurentEval_injective :
    Function.Injective (twoChartLaurentEval F K) := by
  intro p q hpq
  have hsub : twoChartLaurentEval F K (p - q) = 0 := by
    rw [map_sub, hpq, sub_self]
  exact sub_eq_zero.mp ((twoChartLaurentEval_eq_zero_iff F K).mp hsub)

/-- Laurent 求值映射到其像的 `F`-代数等价。 -/
noncomputable def twoChartLaurentAlgEquiv :
    LaurentPolynomial F ≃ₐ[F] ↥(twoChartLaurentPolynomials F K) :=
  AlgEquiv.ofBijective (twoChartLaurentEvalAlgHom F K).rangeRestrict
    ⟨fun _ _ h => twoChartLaurentEval_injective F K (congrArg Subtype.val h),
      AlgHom.rangeRestrict_surjective _⟩

/-- `F[X] → F[X,X⁻¹] → K` 与原来的 `F[X] → K` 一致。 -/
noncomputable instance twoChartPolynomialLaurentRingKTower :
    IsScalarTower F[X] (LaurentPolynomial F) K :=
  IsScalarTower.of_algebraMap_eq fun p => (twoChartLaurentEval_toLaurent F K p).symm

/-- `F[X]` 到 Laurent 底环的代数结构。 -/
noncomputable instance twoChartPolynomialLaurentAlgebra :
    Algebra F[X] ↥(twoChartLaurentPolynomials F K) :=
  (algebraMap F[X] K).codRestrict (twoChartLaurentPolynomials F K)
    (algebraMap_FX_mem_twoChartLaurentPolynomials F K) |>.toAlgebra

/-- `F[X] → F[X,X⁻¹] 的像 → K` 与原来的 `F[X] → K` 一致。 -/
noncomputable instance twoChartPolynomialLaurentKTower :
    IsScalarTower F[X] ↥(twoChartLaurentPolynomials F K) K := by
  refine IsScalarTower.of_algebraMap_eq fun p => ?_
  rfl

/-- 直接从 Mathlib 的 Laurent 局部化得到 `LaurentPolynomial F` 上的分母清除。 -/
theorem exists_pow_mul_isIntegral_FX_of_isIntegral_laurentPolynomial
    {z : K} (hz : IsIntegral (LaurentPolynomial F) z) :
    ∃ n : ℕ, IsIntegral F[X] (functionFieldX F K ^ n * z) := by
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (R := F[X]) (M := Submonoid.powers (Polynomial.X : F[X]))
    (Rₘ := LaurentPolynomial F) (S := K) z hz
  obtain ⟨n, hn⟩ := m.property
  have hmn : (m : F[X]) = Polynomial.X ^ n := hn.symm
  refine ⟨n, ?_⟩
  simpa only [Submonoid.smul_def, Algebra.smul_def, hmn, map_pow,
    twoChart_algebraMap_X] using hm

/-- 若 `z` 在 `F[X,X⁻¹]` 上整，则乘以适当的 `X^n` 后在 `F[X]` 上整。 -/
theorem exists_pow_mul_isIntegral_FX_of_isIntegral_laurent
    {z : K} (hz : IsIntegral ↥(twoChartLaurentPolynomials F K) z) :
    ∃ n : ℕ, IsIntegral F[X] (functionFieldX F K ^ n * z) := by
  let e := twoChartLaurentAlgEquiv F K
  have hcomp : (algebraMap ↥(twoChartLaurentPolynomials F K) K).comp
      e.toRingHom = (twoChartLaurentEval F K) := rfl
  have hz' : IsIntegral (LaurentPolynomial F) z :=
    (RingEquiv.isIntegral_iff e.toRingEquiv hcomp z).mpr hz
  exact exists_pow_mul_isIntegral_FX_of_isIntegral_laurentPolynomial F K hz'

/-- `twoChartB01` 包含 Laurent 底环的整闭包：非平凡的分母清除方向。 -/
theorem isIntegral_laurent_iff_exists_pow_mul_isIntegral_FX
    {z : K} :
    IsIntegral ↥(twoChartLaurentPolynomials F K) z ↔
      ∃ n : ℕ, IsIntegral F[X] (functionFieldX F K ^ n * z) := by
  constructor
  · exact exists_pow_mul_isIntegral_FX_of_isIntegral_laurent F K
  · rintro ⟨n, hn⟩
    let u : ↥(twoChartLaurentPolynomials F K) :=
      ⟨functionFieldXInv F K ^ n,
        (twoChartLaurentPolynomials F K).pow_mem
          (functionFieldXInv_mem_twoChartLaurentPolynomials F K) n⟩
    have hcomp : (algebraMap ↥(twoChartLaurentPolynomials F K) K).comp
        (algebraMap F[X] ↥(twoChartLaurentPolynomials F K)) =
        (RingHom.id K).comp (algebraMap F[X] K) := by
      apply Polynomial.ringHom_ext
      · intro a
        rfl
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        rfl
    have hb : IsIntegral ↥(twoChartLaurentPolynomials F K)
        (functionFieldX F K ^ n * z) :=
      hn.map_of_comp_eq (algebraMap F[X] ↥(twoChartLaurentPolynomials F K))
        (RingHom.id K) hcomp
    have hu : IsIntegral ↥(twoChartLaurentPolynomials F K)
        (algebraMap ↥(twoChartLaurentPolynomials F K) K u) :=
      isIntegral_algebraMap
    have huz : algebraMap ↥(twoChartLaurentPolynomials F K) K u *
        (functionFieldX F K ^ n * z) = z := by
      change functionFieldXInv F K ^ n * (functionFieldX F K ^ n * z) = z
      rw [← mul_assoc, mul_comm (functionFieldXInv F K ^ n)
        (functionFieldX F K ^ n), twoChart_functionFieldX_pow_mul_XInv_pow,
        one_mul]
    rw [← huz]
    exact hu.mul hb

/-- `twoChartB01` 恰好是 `F[X,X⁻¹]` 在 `K` 中的整闭包。 -/
theorem mem_twoChartB01_iff_isIntegral_laurent {z : K} :
    z ∈ twoChartB01 F K ↔
      IsIntegral ↥(twoChartLaurentPolynomials F K) z := by
  rw [mem_twoChartB01_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact (isIntegral_laurent_iff_exists_pow_mul_isIntegral_FX F K).mpr
      ⟨n, (mem_twoChartB0 F K).mp hn⟩
  · intro hz
    obtain ⟨n, hn⟩ :=
      (isIntegral_laurent_iff_exists_pow_mul_isIntegral_FX F K).mp hz
    exact ⟨n, (mem_twoChartB0 F K).mpr hn⟩

/-- 作为 `K` 的 `F`-子代数，`B01` 等于 Laurent 底环的整闭包。 -/
theorem twoChartB01_eq_integralClosure_laurent :
    twoChartB01 F K =
      (integralClosure ↥(twoChartLaurentPolynomials F K) K).restrictScalars F := by
  ext z
  exact mem_twoChartB01_iff_isIntegral_laurent F K

/-! ## 与无穷远图表的公共开集比较 -/

/-- `B01` 也可写成 `B∞[1/Y]` 在 `K` 中的像。 -/
theorem mem_twoChartB01_iff_exists_pow_mul_mem_BInf {z : K} :
    z ∈ twoChartB01 F K ↔
      ∃ n : ℕ, functionFieldXInv F K ^ n * z ∈ twoChartBInf F K := by
  constructor
  · intro hz
    obtain ⟨n, hn⟩ := (mem_twoChartB01_iff F K).mp hz
    obtain ⟨N, hN⟩ := exists_pow_functionFieldXInv_mul_mem_BInf_of_mem_B0 F K hn
    refine ⟨N, ?_⟩
    have hY : functionFieldXInv F K ^ n ∈ twoChartBInf F K :=
      twoChartXInvPow_mem_BInf F K n
    have hprod := (twoChartBInf F K).mul_mem hY hN
    rw [show functionFieldXInv F K ^ N * z =
        functionFieldXInv F K ^ n *
          (functionFieldXInv F K ^ N * (functionFieldX F K ^ n * z)) by
      rw [show functionFieldXInv F K ^ n *
          (functionFieldXInv F K ^ N * (functionFieldX F K ^ n * z)) =
        functionFieldXInv F K ^ N *
          ((functionFieldXInv F K ^ n * functionFieldX F K ^ n) * z) by ring]
      rw [twoChart_functionFieldXInv_pow_mul_X_pow, one_mul]]
    exact hprod
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := exists_pow_mul_isIntegral_FX_of_isIntegral_FY F K
      ((mem_twoChartBInf F K).mp hn)
    refine ⟨m, ?_⟩
    have hxz : functionFieldX F K ^ m *
        (functionFieldXInv F K ^ n * z) ∈ twoChartB0 F K :=
      (mem_twoChartB0 F K).mpr hm
    have hX : functionFieldX F K ^ n ∈ twoChartB0 F K :=
      functionFieldX_pow_mem_twoChartB0 F K n
    have hprod := (twoChartB0 F K).mul_mem hX hxz
    rw [show functionFieldX F K ^ m * z =
        functionFieldX F K ^ n *
          (functionFieldX F K ^ m * (functionFieldXInv F K ^ n * z)) by
      rw [show functionFieldX F K ^ n *
          (functionFieldX F K ^ m * (functionFieldXInv F K ^ n * z)) =
        functionFieldX F K ^ m *
          ((functionFieldX F K ^ n * functionFieldXInv F K ^ n) * z) by ring]
      rw [twoChart_functionFieldX_pow_mul_XInv_pow, one_mul]]
    exact hprod

/-- `B0[1/X]` 与 `B∞[1/Y]` 作为 `K` 的子集相等。 -/
theorem twoChartB01_eq_BInfLocalized :
    (twoChartB01 F K : Set K) =
      {z : K | ∃ n : ℕ, functionFieldXInv F K ^ n * z ∈ twoChartBInf F K} := by
  ext z
  exact mem_twoChartB01_iff_exists_pow_mul_mem_BInf F K

/-- 把 `F[Y]` 等同于 `F[X]`，并把 `Y` 对应到 `X` 的环等价。 -/
noncomputable def twoChartInfinityPolynomialsRingEquiv :
    ↥(infinityPolynomials F K) ≃+* F[X] :=
  (infinityPolynomialsAlgEquiv F K).symm.toRingEquiv

/-- `Y` 对应到 `Polynomial.X`。 -/
theorem twoChartInfinityPolynomialsRingEquiv_infinityChartX :
    twoChartInfinityPolynomialsRingEquiv F K (infinityChartX F K) = Polynomial.X := by
  exact (infinityPolynomialsAlgEquiv F K).symm_apply_apply Polynomial.X

/-- `F[Y]` 的 `Y` 生成的乘法子半群对应到 `F[X]` 的 `X` 的幂。 -/
theorem twoChartInfinityPolynomials_map_powers_Y :
    Submonoid.map (twoChartInfinityPolynomialsRingEquiv F K).toMonoidHom
        (Submonoid.powers (infinityChartX F K)) =
      Submonoid.powers (Polynomial.X : F[X]) := by
  rw [Submonoid.map_powers]
  congr 1
  exact twoChartInfinityPolynomialsRingEquiv_infinityChartX F K

/-- `F[Y,1/Y]` 与 `F[X,1/X]` 的环等价。 -/
noncomputable def twoChartInfinityLaurentRingEquiv :
    Localization.Away (infinityChartX F K) ≃+* LaurentPolynomial F :=
  (IsLocalization.ringEquivOfRingEquiv
    (R := ↥(infinityPolynomials F K))
    (S := Localization.Away (infinityChartX F K))
    (P := F[X]) (Q := LaurentPolynomial F)
    (twoChartInfinityPolynomialsRingEquiv F K)
    (twoChartInfinityPolynomials_map_powers_Y F K))

end

end FormalDerivative
