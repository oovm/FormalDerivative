import FormalDerivativeRiemann.TaylorPole

/-!
# 投影的 Hasse 展开在所有真实位置上的极点控制

分母方程和最小多项式逐次给出简根，逆导数的极点由同一个有效除子支付。
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative PowerSeries
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

theorem linearTaylorPoles_of_quotient {u v w : PowerSeries K} (hu : LinearTaylorPoles F u)
    (hv : LinearTaylorPoles F v) (hv0 : constantCoeff v ≠ 0) (he : v*w = u) :
    LinearTaylorPoles F w :=
  PoleFiltration.bounded_of_quotient (P := sectionFiltration F) hu hv hv0 he

variable (F) (σ : K →+* PowerSeries K)

theorem linearTaylorPoles_projection
    (h0 : ∀ a : K, constantCoeff (σ a) = a)
    (hx : σ (algebraMap F⟮X⟯ K RatFunc.X) =
      C (algebraMap F⟮X⟯ K RatFunc.X) + X)
    (hc : ∀ c : F, σ (algebraMap F⟮X⟯ K (RatFunc.C c)) =
      C (algebraMap F⟮X⟯ K (RatFunc.C c))) (a : K) :
    LinearTaylorPoles F (σ a) :=
  (sectionFiltration F).bounded_projection σ h0 hx hc a

/-- 从可分投影本身取得全阶展开及其真实位置预算。 -/
theorem exists_projection_taylor_with_poles (b : PowerBasis F⟮X⟯ K) :
    ∃ τ : K →+* PowerSeries K, (∀ a, constantCoeff (τ a) = a) ∧
      τ (algebraMap F⟮X⟯ K RatFunc.X) = C (algebraMap F⟮X⟯ K RatFunc.X) + X ∧
      (∀ c : F, τ (algebraMap F⟮X⟯ K (RatFunc.C c)) = C (algebraMap F⟮X⟯ K (RatFunc.C c))) ∧
      ∀ a : K, LinearTaylorPoles F (τ a) := by
  obtain ⟨τ, hτ, hx, hc⟩ := exists_projection_taylor b (AlgHom.id F⟮X⟯ K)
  have h0 (a : K) : constantCoeff (τ a) = a := DFunLike.congr_fun hτ a
  exact ⟨τ, h0, hx, hc, linearTaylorPoles_projection F τ h0 hx hc⟩

end FormalDerivativeRiemann.GeneralFunctionField
