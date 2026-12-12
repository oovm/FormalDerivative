import FormalDerivativeRiemann.ResidualJetUnique

/-!
# 剩余分支上消去对角线与统一的最高次项
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset PowerSeries
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

open scoped nonZeroDivisors

variable (b : PowerBasis k K)

theorem residualFactor_monic : (residualFactor b).Monic := by
  have h : (fiberPolynomial b).Monic := (minpoly.monic b.isIntegral_gen).map _
  rw [← fiber_factorization] at h
  exact Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C b.gen) h

variable [Algebra.IsSeparable k K]

theorem residual_root_sub_isUnit : IsUnit (AdjoinRoot.root (residualFactor b) -
    algebraMap K (ResidualFiber b) b.gen) := by
  obtain ⟨s, t, h⟩ := residualFactor_coprime b
  have hh := congrArg (AdjoinRoot.mk (residualFactor b)) h
  rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero,
    map_sub, map_one] at hh
  exact ⟨⟨_, AdjoinRoot.mk (residualFactor b) s, (mul_comm _ _).trans hh, hh⟩, rfl⟩

theorem residual_eval₂_zero (τ : K →+* PowerSeries K) (σ : K →+* PowerSeries (ResidualFiber b))
    (h0 : constantCoeff (τ b.gen) = b.gen)
    (hv : constantCoeff (σ b.gen) = AdjoinRoot.root (residualFactor b))
    (hb : ∀ a : k, PowerSeries.map (algebraMap K (ResidualFiber b)) (τ (algebraMap k K a)) =
      σ (algebraMap k K a)) :
    (residualFactor b).eval₂ ((PowerSeries.map (algebraMap K (ResidualFiber b))).comp τ)
      (σ b.gen) = 0 := by
  let θ := (PowerSeries.map (algebraMap K (ResidualFiber b))).comp τ
  have he : θ.comp (algebraMap k K) = σ.comp (algebraMap k K) := RingHom.ext hb
  have hu : IsUnit (σ b.gen - θ b.gen) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [map_sub, hv, RingHom.comp_apply, ← coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_map, coeff_zero_eq_constantCoeff, h0]
    exact residual_root_sub_isUnit b
  have hf : (fiberPolynomial b).eval₂ θ (σ b.gen) = 0 := by
    rw [fiberPolynomial, Polynomial.eval₂_map, he, ← Polynomial.eval_map]
    exact taylor_minpoly_eq_zero b σ
  rw [← fiber_factorization, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
    Polynomial.eval₂_X, Polynomial.eval₂_C] at hf
  exact hu.mul_left_cancel (hf.trans (mul_zero _).symm)

variable [FiniteDimensional k K] {R : Type*} [CommRing R] [Algebra K R]

theorem branchEval_residual (τ : K →+* PowerSeries K) (v : PowerSeries R) :
    branchEval (fun i : Fin b.dim => τ ((residualFactor b).coeff i.val)) v =
      (residualFactor b).eval₂ ((PowerSeries.map (algebraMap K R)).comp τ) v := by
  have hd : 0 < b.dim := by rw [← b.finrank]; exact Module.finrank_pos
  rw [Polynomial.eval₂_eq_sum_range' _ (n := b.dim) (by rw [residualFactor_natDegree, b.finrank]; omega), ← Fin.sum_univ_eq_sum_range]
  rfl

/-- 最高系数确定唯一的倍数；所有其余系数同阶一致。 -/
theorem residual_jet_multiple (τ : K →+* PowerSeries K)
    (v : PowerSeries (ResidualFiber b)) (hv : constantCoeff v = AdjoinRoot.root (residualFactor b))
    (hg : (residualFactor b).eval₂ ((PowerSeries.map (algebraMap K (ResidualFiber b))).comp τ) v = 0)
    (u : Fin b.dim → PowerSeries K) {m : ℕ}
    (h : ∀ j < m, coeff j (branchEval u v) = 0) :
    ∃ t : Fin b.dim, ∀ j < m, ∀ i : Fin b.dim,
      coeff j (u i) = coeff j (u t * τ ((residualFactor b).coeff i.val)) := by
  have hd : 0 < b.dim := by rw [← b.finrank]; exact Module.finrank_pos
  let t : Fin b.dim := ⟨b.dim - 1, by omega⟩
  let w := fun i : Fin b.dim => τ ((residualFactor b).coeff i.val)
  have hw : branchEval w v = 0 := (branchEval_residual b τ v).trans hg
  let z := fun i => u i - u t * w i
  have htop (i : Fin b.dim) (hi : i.val = b.dim - 1) : z i = 0 := by
    have ht : i = t := Fin.ext hi
    have he : w i = 1 := by
      unfold w
      rw [hi, ← b.finrank, ← residualFactor_natDegree, ← Polynomial.leadingCoeff,
        (residualFactor_monic b).leadingCoeff, map_one]
    unfold z
    rw [he, ht, mul_one, sub_self]
  have he : branchEval z v = branchEval u v := by
    have eq : branchEval z v = branchEval u v -
        PowerSeries.map (algebraMap K (ResidualFiber b)) (u t) * branchEval w v := by
      simp only [branchEval, z, map_sub, map_mul, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
    rw [eq, hw, mul_zero, sub_zero]
  refine ⟨t, fun j hj i => ?_⟩
  have hz := residual_jet_unique b z v hv htop (m := m) (by rwa [he]) j hj i
  exact sub_eq_zero.mp (by rwa [← map_sub])

end FormalDerivativeRiemann.GeneralFunctionField
