import FormalDerivativeRiemann.DedekindFrobVerticalInverse
import FormalDerivativeElementary.GaussianVerticalCut

/-! Uniform control of the actual place series on every positive vertical line. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

open scoped NNReal

variable {L : Type*} [Field L] [NumberField L]

open scoped Real

noncomputable def placeAbsMass (g : L ≃ₐ[ℚ] L) (σ : ℝ) : ℝ :=
  ∑' p : ℕ, placeLogWeight g p * Real.exp (-σ * Real.log p)

theorem placeAbsMass_nonneg (g : L ≃ₐ[ℚ] L) (σ : ℝ) : 0 ≤ placeAbsMass g σ :=
  tsum_nonneg fun p => mul_nonneg (placeLogWeight_mem g p).1 (Real.exp_pos _).le

theorem placeLaplace_term_norm (g : L ≃ₐ[ℚ] L) (σ t : ℝ) (p : ℕ) :
    ‖(placeLogWeight g p : ℂ) * Complex.exp (-verticalPoint σ t * Real.log p)‖ =
      placeLogWeight g p * Real.exp (-σ * Real.log p) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (placeLogWeight_mem g p).1]
  simp only [Complex.norm_exp,Complex.mul_re,Complex.neg_re,verticalPoint_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem placeLaplace_line_bound (g : L ≃ₐ[ℚ] L) {σ : ℝ} (hs : 0 < σ) (t : ℝ) :
    ‖placeLaplace g (verticalPoint σ t)‖ ≤ placeAbsMass g σ := by
  have h := placeLaplace_summable g (z := verticalPoint σ t) (by simpa using hs)
  apply (norm_tsum_le_tsum_norm h.norm).trans
  exact le_of_eq (tsum_congr (placeLaplace_term_norm g σ t))

theorem placeLaplace_line_continuous (g : L ≃ₐ[ℚ] L) {σ : ℝ} (hs : 0 < σ) :
    Continuous (fun t : ℝ => placeLaplace g (verticalPoint σ t)) := by
  unfold placeLaplace
  refine continuous_tsum (fun p => ?_) (placeLogWeight_summable g hs)
    (fun p t => (placeLaplace_term_norm g σ t p).le)
  unfold verticalPoint
  fun_prop

theorem placeVertical_bound (g : L ≃ₐ[ℚ] L) (v : ℝ≥0) {b σ : ℝ} (hb : 0 ≤ b)
    (hs : 0 < σ) (Y t : ℝ) :
    ‖placeVertical g v b σ Y t‖ ≤
      (placeAbsMass g σ * b * Real.exp ((v:ℝ)*σ^2/2 + σ*Y)) * Real.exp (-((v:ℝ)/2)*t^2) := by
  rw [placeVertical,norm_mul,norm_mul,verticalPoint_exp_norm,Real.exp_add]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (placeLaplace_line_bound g hs t)
    (windowVertical_bound v hb hs.le t) (norm_nonneg _) (placeAbsMass_nonneg g σ))
    (Real.exp_pos _).le).trans_eq ?_
  ring

end FormalDerivativeRiemann.Dedekind
