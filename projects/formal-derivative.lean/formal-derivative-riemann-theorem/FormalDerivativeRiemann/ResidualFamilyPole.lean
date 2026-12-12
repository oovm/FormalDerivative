import FormalDerivativeRiemann.BranchMatrixPole

/-!
# 剩余对应的 Hasse 系数：恰好 d-1 个坐标

在 K 上先作平移，再将每个系数送到分支。用乘法矩阵过滤作递推，
最后只保留矩阵作用于 1 的坐标，额外极点除子与投影次数和阶数无关。
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative PowerSeries Finset
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false

variable (F : Type*) {K R ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]
  [CommRing R] [Algebra K R] [Algebra F⟮X⟯ R] [IsScalarTower F⟮X⟯ K R]
  [Fintype ι] [DecidableEq ι]

/-- 不假设 ρ 对 K 线性。X 在底域中，所以它的乘法矩阵是标量矩阵。 -/
theorem branch_family_budget (B : Module.Basis ι K R) (ρ : K →ₐ[F⟮X⟯] R)
    (σ : K →+* PowerSeries K) (h0 : ∀ a, constantCoeff (σ a) = a)
    (hx : σ (algebraMap F⟮X⟯ K RatFunc.X) = C (algebraMap F⟮X⟯ K RatFunc.X) + X)
    (hc : ∀ c : F, σ (algebraMap F⟮X⟯ K (RatFunc.C c)) = C (algebraMap F⟮X⟯ K (RatFunc.C c)))
    {E : Place F K →₀ ℤ} (he : 0 ≤ E)
    (hxe : algebraMap F⟮X⟯ K RatFunc.X ∈ trueRiemannRochSpace F K E)
    {κ : Type*} [Fintype κ] (v : κ → K) :
    ∃ D : Place F K →₀ ℤ, 0 ≤ D ∧ ∀ (N n : ℕ) (i : κ) (k : ℕ), k ≤ N →
      ∀ j, B.repr (ρ (coeff n (σ ((algebraMap F⟮X⟯ K RatFunc.X)^k * v i)))) j ∈
        trueRiemannRochSpace F K (N • E + (n+1) • D) := by
  let P := branchPoleFiltration F B ρ.toRingHom
  have hxE : algebraMap F⟮X⟯ K RatFunc.X ∈ P.level E := by
    apply branch_scalar_section F B ρ.toRingHom _ hxe
    exact (ρ.commutes _).trans (IsScalarTower.algebraMap_apply F⟮X⟯ K R _)
  obtain ⟨D, hd, h⟩ := P.projection_family_budget v σ
    (fun i => P.bounded_projection σ h0 hx hc (v i)) hx he hxE
  obtain ⟨A, ha, hA⟩ := branch_coordinate_budget F B ρ.toRingHom
  refine ⟨D + A, add_nonneg hd ha, fun N n i k hk j => ?_⟩
  have hle : A ≤ (n+1) • A := by
    simpa using nsmul_le_nsmul_left ha (show 1 ≤ n+1 by omega)
  rw [smul_add, ← add_assoc]
  exact trueSection_mono F (add_le_add_right hle _) (hA _ _ (h N n i k hk) j)

/-- 包括 d=1 的空剩余分支，基的长度由泛纤维的次数计算决定。 -/
noncomputable def residualCoordinateBasis (b : PowerBasis F⟮X⟯ K) :
    Module.Basis (Fin (Module.finrank F⟮X⟯ K - 1)) K (ResidualFiber b) := by
  let pb := AdjoinRoot.powerBasis (show residualFactor b ≠ 0 from
    fun h => residualFactor_eval_ne_zero b (by rw [h, Polynomial.eval_zero]))
  letI : Module.Finite K (ResidualFiber b) := Module.Finite.of_basis pb.basis
  exact Module.finBasisOfFinrankEq K (ResidualFiber b) (residualFiber_finrank b)

/-- 从真实可分投影构造带统一坐标界的剩余展开。 -/
theorem exists_residual_family_budget (b : PowerBasis F⟮X⟯ K)
    {E : Place F K →₀ ℤ} (he : 0 ≤ E)
    (hxe : algebraMap F⟮X⟯ K RatFunc.X ∈ trueRiemannRochSpace F K E) :
    ∃ τ : K →+* PowerSeries (ResidualFiber b),
      constantCoeff (τ b.gen) = AdjoinRoot.root (residualFactor b) ∧
      τ (algebraMap F⟮X⟯ K RatFunc.X) =
        C (algebraMap F⟮X⟯ (ResidualFiber b) RatFunc.X) + X ∧
      (∀ c : F, τ (algebraMap F⟮X⟯ K (RatFunc.C c)) =
        C (algebraMap F⟮X⟯ (ResidualFiber b) (RatFunc.C c))) ∧
      ∃ D : Place F K →₀ ℤ, 0 ≤ D ∧ ∀ (N n : ℕ) (i : Fin b.dim) (k : ℕ), k ≤ N →
        ∀ j : Fin (Module.finrank F⟮X⟯ K - 1), (residualCoordinateBasis F b).repr
          (coeff n (τ ((algebraMap F⟮X⟯ K RatFunc.X)^k * b.basis i))) j ∈
          trueRiemannRochSpace F K (N • E + (n+1) • D) := by
  obtain ⟨ρ, hρ⟩ := exists_residual_branch b
  obtain ⟨σ, h0, hx, hc⟩ := exists_projection_taylor b (AlgHom.id F⟮X⟯ K)
  have hσ (a : K) : constantCoeff (σ a) = a := DFunLike.congr_fun h0 a
  obtain ⟨D, hd, h⟩ := branch_family_budget F (residualCoordinateBasis F b) ρ σ hσ hx hc he hxe b.basis
  refine ⟨(PowerSeries.map ρ.toRingHom).comp σ, ?_, ?_, ?_, D, hd, ?_⟩
  · rw [RingHom.comp_apply, ← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hσ]
    exact hρ
  · rw [RingHom.comp_apply, hx, map_add, map_C, map_X]
    exact congrArg (fun z => C z + X) (ρ.commutes _)
  · intro c
    rw [RingHom.comp_apply, hc, map_C]
    exact congrArg C (ρ.commutes _)
  · intro N n i k hk j
    rw [RingHom.comp_apply, coeff_map]
    exact h N n i k hk j

end FormalDerivativeRiemann.GeneralFunctionField
