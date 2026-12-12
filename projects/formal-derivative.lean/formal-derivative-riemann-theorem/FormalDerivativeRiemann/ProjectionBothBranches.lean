import FormalDerivativeRiemann.ProjectionWitness

/-!
# 对角线和剩余分支上的非零辅助函数
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset PowerSeries
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

variable {K}

/-- 对角线：按一个方向选择辅助函数，阈值和常数先于扩域层数固定。 -/
theorem exists_diagonal_projection_witness (hfull : FullConstantField F K)
    (b : PowerBasis F⟮X⟯ K) :
    ∃ τ : K →+* PowerSeries K, (∀ a, constantCoeff (τ a) = a) ∧
      τ (algebraMap F⟮X⟯ K RatFunc.X) = C (algebraMap F⟮X⟯ K RatFunc.X) + X ∧
      (∀ c : F, τ (algebraMap F⟮X⟯ K (RatFunc.C c)) = C (algebraMap F⟮X⟯ K (RatFunc.C c))) ∧
      ∃ c M : ℕ, ∀ m r : ℕ, M ≤ m → Fintype.card F ^ r = m^2 →
        HasProjectionWitness F b τ 1 m c := by
  obtain ⟨E, he, hE, hx⟩ := exists_projection_pole F K
  obtain ⟨τ, h0, hX, hc, D, hd, ht⟩ := exists_powerBasis_family_budget F b he hx
  refine ⟨τ, h0, hX, hc, ?_⟩
  let U := Module.Basis.singleton Unit K
  have hu (a : K) (l : Unit) : U.repr a l = a := by
    exact Module.Basis.singleton_repr Unit K a l
  have h := exists_projection_witness F hfull b τ U he hE hx hd
    (fun N j i k hk l => by rw [hu]; exact ht N j i k hk)
  simpa only [Fintype.card_unit] using h

/-- 剩余分支：坐标数取实际剩余次数，不输入维数、消失或图上非零假设。 -/
theorem exists_residual_projection_witness (hfull : FullConstantField F K)
    (b : PowerBasis F⟮X⟯ K) :
    ∃ τ : K →+* PowerSeries (ResidualFiber b),
      constantCoeff (τ b.gen) = AdjoinRoot.root (residualFactor b) ∧
      τ (algebraMap F⟮X⟯ K RatFunc.X) =
        C (algebraMap F⟮X⟯ (ResidualFiber b) RatFunc.X) + X ∧
      (∀ c : F, τ (algebraMap F⟮X⟯ K (RatFunc.C c)) =
        C (algebraMap F⟮X⟯ (ResidualFiber b) (RatFunc.C c))) ∧
      ∃ c M : ℕ, ∀ m r : ℕ, M ≤ m → Fintype.card F ^ r = m^2 →
        HasProjectionWitness F b τ (Module.finrank F⟮X⟯ K - 1) m c := by
  obtain ⟨E, he, hE, hx⟩ := exists_projection_pole F K
  obtain ⟨τ, h0, hX, hc, D, hd, ht⟩ := exists_residual_family_budget F b he hx
  refine ⟨τ, h0, hX, hc, ?_⟩
  have h := exists_projection_witness F hfull b τ (residualCoordinateBasis F b) he hE hx hd ht
  simpa only [Fintype.card_fin] using h

end FormalDerivativeRiemann.GeneralFunctionField
