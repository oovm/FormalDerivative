import FormalDerivativeSzpiro.MarkedSquareBudget

/-! The degree-four loss in the slope is harmless for the full family
of positive margins. The exceptional points all have height zero. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

theorem squareBudget_switch {δ C : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hb : squareBudget K (δ/4) C) : SwitchBound K δ := by
  let S := {z : K | logHeight₁ z ≤ 0}
  have hS : S.Finite := NumberField.finite_setOfPred_logHeight₁_le K 0
  refine switch_outside_finite hd hd' hS
    (B := C + 3 * archError K + (1-δ/4)*coverCost K + coverCost K / 2) ?_
  intro z hz h0 h1
  have hp : 0 < logHeight₁ (z^2) := by
    rw [logHeight₁_pow]
    exact mul_pos (by norm_num) (lt_of_not_ge hz)
  have hn : 1-z^2 ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h,logHeight₁_one] at hp
    exact lt_irrefl _ hp
  have ht : 1+z^2 ≠ 0 := by
    intro h
    have he : z^2 = -1 := by linear_combination h
    rw [he,logHeight₁_neg,logHeight₁_one] at hp
    exact lt_irrefl _ hp
  have h := squareBudget_pullback (by linarith : δ/4 ≤ 1) hb h0 h1 hn ht
  rw [show 4 * (δ/4) = δ by ring] at h
  exact (le_add_of_nonneg_right (branchSaving_nonneg z)).trans h

theorem curves_of_squareBudget
    (h : ∀ ε : ℝ, 0 < ε → ε < 1/4 → ∃ C, squareBudget K ε C) :
    ∀ L : ℝ, 6 < L → CurveBound K L := by
  apply curves_of_switch
  intro δ hd hu
  obtain ⟨C,hC⟩ := h (δ/4) (by linarith) (by linarith)
  exact squareBudget_switch hd.le hu.le hC

theorem squareBudget_failure {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hf : ¬ SwitchBound K δ) (C : ℝ) :
    ∃ t : K, t ≠ 0 ∧ t+1 ≠ 0 ∧ (∀ i, ∃ x : K, chart t i = x^2) ∧
      (2+δ/4) * logHeight (affine t) + C < ∑ i, repeatMass (chart t i) := by
  have h : ¬ squareBudget K (δ/4) C := fun h => hf (squareBudget_switch hd hu h)
  unfold squareBudget at h
  push Not at h
  exact h

end FormalDerivative.Szpiro.FieldProfile.Line
