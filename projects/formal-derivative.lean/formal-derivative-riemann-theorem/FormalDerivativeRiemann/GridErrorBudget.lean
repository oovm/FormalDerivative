import FormalDerivativeRiemann.ReciprocalGridIntegral

/-!
# 同一组权重的有限误差上界与零点检验
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] {w : ι → ℂ} {d : ι → ℕ} {a : ℝ}

noncomputable def gridTailBound (a : ℝ) (w : ι → ℂ) (N : ℕ) : ℝ :=
  ((N : ℝ)+1)^(-a) / a * (1 + ∑ i, ‖w i‖)

noncomputable def gridBudget (a : ℝ) (w : ι → ℂ) (d : ι → ℕ) (N : ℕ) : ℝ :=
  gridPrefix a w d N + gridTailBound a w N

theorem gridTail_le
    (hd : ∀ i, 0 < d i) (hb : ∑ i, w i * (recipScale d i : ℂ) = 0) (ha : 0 < a) (N : ℕ) :
    gridTail a w d N ≤ gridTailBound a w N := by
  have hi := (blendError_integrable (recipScale_bounds hd) hb ha).mono_set
    (Set.Ioi_subset_Ioi (show (1 : ℝ) ≤ N+1 by simp))
  have ht : -a-1 < -1 := by linarith
  have hu : 0 < (N : ℝ)+1 := by positivity
  have hg := (integrableOn_Ioi_rpow_of_lt ht hu).mul_const (1 + ∑ i, ‖w i‖)
  unfold gridTail
  refine (setIntegral_mono_on hi hg measurableSet_Ioi ?_).trans_eq ?_
  · intro t h
    have ht' : 0 < t := hu.trans h
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
      (le_of_eq norm_one) (floorBlend_bound (recipScale_bounds hd) hb t))) (by positivity)
  rw [integral_mul_const, integral_Ioi_rpow_of_lt ht hu, sub_add_cancel, neg_div_neg_eq]
  rfl

theorem blendError_le_gridBudget
    (hd : ∀ i, 0 < d i) (hb : ∑ i, w i * (recipScale d i : ℂ) = 0) (ha : 0 < a) (N : ℕ) :
    blendError a w (recipScale d) ≤ gridBudget a w d N := by
  rw [blendError_eq_prefix_add_tail hd hb ha N, gridBudget]
  exact add_le_add_right (gridTail_le hd hb ha N) _

theorem gridBudget_lower_of_zero
    (hd : ∀ i, 0 < d i) (hb : ∑ i, w i * (recipScale d i : ℂ) = 0) (ha : 0 < a) {ρ : ℂ} (hz : riemannZeta ρ = 0) (hr : a ≤ ρ.re) (N : ℕ) :
    ‖ρ‖⁻¹ ≤ gridBudget a w d N :=
  (blendError_lower_of_zero (recipScale_bounds hd) hb hz ha hr).trans
    (blendError_le_gridBudget hd hb ha N)

/-- 维数和截断点可独立选取，但两项必须使用同一组权重。 -/
theorem rh_of_gridBudget
    (h : ∀ a : ℝ, 1 / 2 < a → a < 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (m N : ℕ) (w : Fin m → ℂ) (d : Fin m → ℕ),
        (∀ i, 0 < d i) ∧ (∑ i, w i * (recipScale d i : ℂ)) = 0 ∧ gridBudget a w d N < ε) :
    RiemannHypothesis := by
  apply rh_of_blend_approximation
  intro a ha ha' ε he
  obtain ⟨m,N,w,d,hd,hb,hl⟩ := h a ha ha' ε he
  exact ⟨m,w,recipScale d,recipScale_bounds hd,hb,
    (blendError_le_gridBudget hd hb (by linarith : 0 < a) N).trans_lt hl⟩

end FormalDerivativeRiemann.ClassicalZeta
