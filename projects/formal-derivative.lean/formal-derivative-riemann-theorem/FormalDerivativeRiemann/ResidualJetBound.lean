import FormalDerivativeRiemann.JetCoordinates

/-!
# 剩余对应在真实截面空间上的逐阶余维

固定一个展开和一个极点除子后，同时处理全部截断次数与展开阶数。
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative PowerSeries Finset
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

variable (F : Type*) {K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]


/-- 第二因子取投影单项式乘完整幂基；前一因子的截面随后选择。 -/
noncomputable def residualJetFamily (b : PowerBasis F⟮X⟯ K)
    (τ : K →+* PowerSeries (ResidualFiber b)) (N : ℕ)
    (i : Fin b.dim × Fin (N+1)) : PowerSeries (ResidualFiber b) :=
  τ ((algebraMap F⟮X⟯ K RatFunc.X)^i.2.val * b.basis i.1)

/-- 同一个 τ,D 控制每个 V_n 的真实底域维数损失，无需假设限制映射满射。 -/
theorem exists_residual_jet_bound (hfull : FullConstantField F K)
    (b : PowerBasis F⟮X⟯ K) {E : Place F K →₀ ℤ} (he : 0 ≤ E)
    (hxe : algebraMap F⟮X⟯ K RatFunc.X ∈ trueRiemannRochSpace F K E) :
    ∃ τ : K →+* PowerSeries (ResidualFiber b),
      constantCoeff (τ b.gen) = AdjoinRoot.root (residualFactor b) ∧
      τ (algebraMap F⟮X⟯ K RatFunc.X) =
        C (algebraMap F⟮X⟯ (ResidualFiber b) RatFunc.X) + X ∧
      (∀ c : F, τ (algebraMap F⟮X⟯ K (RatFunc.C c)) =
        C (algebraMap F⟮X⟯ (ResidualFiber b) (RatFunc.C c))) ∧
      ∃ D : Place F K →₀ ℤ, 0 ≤ D ∧ ∀ A : Place F K →₀ ℤ, 0 ≤ A → ∀ N n : ℕ,
        let V := jetVanishing F A (residualCoordinateBasis F b) (residualJetFamily F b τ N)
        Module.finrank F (V n) ≤ Module.finrank F (V (n+1)) +
          (Module.finrank F⟮X⟯ K - 1) *
            Module.finrank F (trueRiemannRochSpace F K (A + (N • E + (n+1) • D))) := by
  obtain ⟨τ, h₀, hx, hc, D, hd, h⟩ := exists_residual_family_budget F b he hxe
  refine ⟨τ, h₀, hx, hc, D, hd, fun A ha N n => ?_⟩
  have hpos : 0 ≤ N • E + (n+1) • D :=
    add_nonneg (smul_nonneg (Nat.zero_le _) he) (smul_nonneg (Nat.zero_le _) hd)
  have hs := jetVanishing_step F A (residualCoordinateBasis F b)
    (residualJetFamily F b τ N) hfull ha hpos n
    (fun i j => h N n i.1 i.2.val (Nat.le_of_lt_succ i.2.isLt) j)
  rw [Fintype.card_fin] at hs
  exact hs

end FormalDerivativeRiemann.GeneralFunctionField
