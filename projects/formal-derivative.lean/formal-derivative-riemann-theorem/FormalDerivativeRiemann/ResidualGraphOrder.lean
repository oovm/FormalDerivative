import FormalDerivativeRiemann.ResidualProjectionRows

/-!
# 在最高行扣去剩余因子后转回标量展开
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


variable (b : PowerBasis F⟮X⟯ K) (τ : K →+* PowerSeries K)
    {N : ℕ} (a : Fin b.dim × Fin (N+1) → K)

noncomputable def correctedPower (y : K) (t i : Fin b.dim) : PowerSeries K :=
  (C y)^i.val - if i = t then ((residualFactor b).map τ).eval (C y) else 0

theorem corrected_rows_vanish (x y : K) (t : Fin b.dim)
    (h : ∀ j < m, ∀ i : Fin b.dim, coeff j (projectionRow a x i) =
      coeff j (projectionRow a x t * τ ((residualFactor b).coeff i.val))) :
    ∀ j < m, ∑ i : Fin b.dim × Fin (N+1), a i •
      coeff j ((C x + X)^i.2.val * correctedPower b τ y t i.1) = 0 := by
  have hd : 0 < b.dim := by rw [← b.finrank]; exact Module.finrank_pos
  have he : ((residualFactor b).map τ).eval (C y) =
      ∑ i : Fin b.dim, τ ((residualFactor b).coeff i.val) * (C y)^i.val := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' _ (n := b.dim)
      (by rw [residualFactor_natDegree, b.finrank]; omega), ← Fin.sum_univ_eq_sum_range]
  intro j hj
  have hz : coeff j (∑ i : Fin b.dim, projectionRow a x i * correctedPower b τ y t i) = 0 := by
    simp only [correctedPower, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq',
      mem_univ, ite_true, he, mul_sum, ← mul_assoc, map_sub, map_sum]
    apply sub_eq_zero.mpr
    refine sum_congr rfl fun i _ => ?_
    rw [← map_pow C, coeff_mul_C, coeff_mul_C, h j hj i]
  rw [Fintype.sum_prod_type]
  rw [map_sum] at hz
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hz
  rw [projectionRow, sum_mul, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, coeff_C_mul, smul_eq_mul]

theorem correctedPower_match (y z : K) (t i : Fin b.dim)
    (hy : orderAtLeast F K P 0 y) (hm : 0 < m)
    (hg : JetIntegral P (((residualFactor b).map τ).eval (C y)))
    (he : orderAtLeast F K P m (jetValue z m (((residualFactor b).map τ).eval (C y)))) :
    JetMatch P z m (correctedPower b τ y t i) (y^i.val) := by
  have hw := jetMatch_const (hy.pow_integral i.val) z hm
  rw [map_pow] at hw
  unfold correctedPower
  split
  · refine ⟨fun j => by rw [map_sub]; exact (hw.series j).sub (hg j), hw.value, ?_⟩
    rw [jetValue_eq_eval, map_sub, Polynomial.eval_sub, ← jetValue_eq_eval,
      ← jetValue_eq_eval, sub_sub_eq_add_sub]
    convert hw.error.add he using 1
    ring
  · rwa [sub_zero]

theorem residual_graph_order (t : Fin b.dim) {Q : ℕ} (hm : 2 ≤ m)
    (h : ∀ j < m, ∀ i : Fin b.dim, coeff j (projectionRow a (functionFieldX F K) i) =
      coeff j (projectionRow a (functionFieldX F K) t * τ ((residualFactor b).coeff i.val)))
    (hx : orderAtLeast F K P 0 (functionFieldX F K))
    (hy : orderAtLeast F K P 0 (b.gen^Q))
    (hz : orderAtLeast F K P 1 ((functionFieldX F K)^Q - functionFieldX F K))
    (hg : JetIntegral P (((residualFactor b).map τ).eval (C (b.gen^Q))))
    (he : orderAtLeast F K P m (jetValue ((functionFieldX F K)^Q - functionFieldX F K) m
      (((residualFactor b).map τ).eval (C (b.gen^Q)))))
    {A : Place F K →₀ ℤ} (ha : ∀ i, a i ∈ trueRiemannRochSpace F K A) :
    orderAtLeast F K P ((m : ℤ) - A P) (∑ i, a i * (projectionFamily F b N i)^Q) := by
  have hs := jetMatch_shift hx hz hm
  rw [add_sub_cancel] at hs
  refine diagonal_graph_order_of_jet_approx a
    (fun i => (C (functionFieldX F K) + X)^i.2.val * correctedPower b τ (b.gen^Q) t i.1)
    (fun i => (projectionFamily F b N i)^Q) ((functionFieldX F K)^Q - functionFieldX F K) ha
    (corrected_rows_vanish b τ a _ _ t h) ?_
  intro i
  have hpow := (hs.pow hz (by omega) i.2.val).mul
    (correctedPower_match b τ _ _ t i.1 hy (by omega : 0 < m) hg he) hz
  rw [projectionFamily, PowerBasis.coe_basis, mul_pow, pow_right_comm _ i.2.val Q,
    pow_right_comm _ i.1.val Q]
  exact hpow.error

end FormalDerivativeRiemann.GeneralFunctionField
