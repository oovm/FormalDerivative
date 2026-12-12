import FormalDerivativeRiemann.ResidualJetMultiple

/-!
# 把剩余分支的消失条件转回原始辅助函数的系数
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

variable {F K} {P : Place F K} {a b : ℤ} {x y : K} {m : ℕ}


variable (b : PowerBasis F⟮X⟯ K)
    (τ : K →+* PowerSeries K) (σ : K →+* PowerSeries (ResidualFiber b))

theorem projection_taylor_agree
    (hx : τ (algebraMap F⟮X⟯ K RatFunc.X) = C (algebraMap F⟮X⟯ K RatFunc.X) + X)
    (hc : ∀ c : F, τ (algebraMap F⟮X⟯ K (RatFunc.C c)) = C (algebraMap F⟮X⟯ K (RatFunc.C c)))
    (sx : σ (algebraMap F⟮X⟯ K RatFunc.X) =
      C (algebraMap F⟮X⟯ (ResidualFiber b) RatFunc.X) + X)
    (sc : ∀ c : F, σ (algebraMap F⟮X⟯ K (RatFunc.C c)) =
      C (algebraMap F⟮X⟯ (ResidualFiber b) (RatFunc.C c))) (a : F⟮X⟯) :
    PowerSeries.map (algebraMap K (ResidualFiber b)) (τ (algebraMap F⟮X⟯ K a)) =
      σ (algebraMap F⟮X⟯ K a) := by
  let j := algebraMap F⟮X⟯ K
  let ι := algebraMap F[X] F⟮X⟯
  let θ := (PowerSeries.map (algebraMap K (ResidualFiber b))).comp τ
  have he : (θ.comp j).comp ι = (σ.comp j).comp ι := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [θ, j, ι, RingHom.comp_apply, RatFunc.algebraMap_C, hc, sc,
        PowerSeries.map_C, ← IsScalarTower.algebraMap_apply F⟮X⟯ K (ResidualFiber b)]
    · simp only [θ, j, ι, RingHom.comp_apply, RatFunc.algebraMap_X, hx, sx,
        map_add, PowerSeries.map_C, PowerSeries.map_X,
        ← IsScalarTower.algebraMap_apply F⟮X⟯ K (ResidualFiber b)]
  have hh : θ.comp j = σ.comp j := IsLocalization.ringHom_ext (nonZeroDivisors F[X]) he
  exact DFunLike.congr_fun hh a

variable {N : ℕ}

noncomputable def projectionRow {d : ℕ} (a : Fin d × Fin (N+1) → K)
    (x : K) (i : Fin d) : PowerSeries K :=
  ∑ l : Fin (N+1), C (a (i,l)) * (C x + X)^l.val

theorem branchEval_projectionRow
    (sx : σ (algebraMap F⟮X⟯ K RatFunc.X) =
      C (algebraMap F⟮X⟯ (ResidualFiber b) RatFunc.X) + X)
    (a : Fin b.dim × Fin (N+1) → K) (j : ℕ) :
    coeff j (branchEval (projectionRow a (functionFieldX F K)) (σ b.gen)) =
      ∑ i, a i • coeff j (σ (projectionFamily F b N i)) := by
  rw [branchEval, map_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [projectionRow, map_sum, sum_mul, map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [map_mul (PowerSeries.map _), PowerSeries.map_C, mul_assoc, coeff_C_mul,
    map_pow (PowerSeries.map _), map_add (PowerSeries.map _),
    PowerSeries.map_C, PowerSeries.map_X, projectionFamily, PowerBasis.coe_basis,
    map_mul σ, map_pow σ, map_pow σ, sx, Algebra.smul_def,
    IsScalarTower.algebraMap_apply F⟮X⟯ K (ResidualFiber b)]
  rfl

theorem projectionRow_multiple
    (h0 : ∀ a : K, constantCoeff (τ a) = a)
    (hx : τ (algebraMap F⟮X⟯ K RatFunc.X) = C (algebraMap F⟮X⟯ K RatFunc.X) + X)
    (hc : ∀ c : F, τ (algebraMap F⟮X⟯ K (RatFunc.C c)) = C (algebraMap F⟮X⟯ K (RatFunc.C c)))
    (sv : constantCoeff (σ b.gen) = AdjoinRoot.root (residualFactor b))
    (sx : σ (algebraMap F⟮X⟯ K RatFunc.X) =
      C (algebraMap F⟮X⟯ (ResidualFiber b) RatFunc.X) + X)
    (sc : ∀ c : F, σ (algebraMap F⟮X⟯ K (RatFunc.C c)) =
      C (algebraMap F⟮X⟯ (ResidualFiber b) (RatFunc.C c)))
    (a : Fin b.dim × Fin (N+1) → K)
    (hv : ∀ j < m, ∑ i, a i • coeff j (σ (projectionFamily F b N i)) = 0) :
    ∃ t : Fin b.dim, ∀ j < m, ∀ i : Fin b.dim,
      coeff j (projectionRow a (functionFieldX F K) i) =
        coeff j (projectionRow a (functionFieldX F K) t * τ ((residualFactor b).coeff i.val)) := by
  have hg := residual_eval₂_zero b τ σ (h0 _) sv (projection_taylor_agree b τ σ hx hc sx sc)
  exact residual_jet_multiple b τ _ sv hg _ fun j hj =>
    (branchEval_projectionRow b σ sx a j).trans (hv j hj)

end FormalDerivativeRiemann.GeneralFunctionField
