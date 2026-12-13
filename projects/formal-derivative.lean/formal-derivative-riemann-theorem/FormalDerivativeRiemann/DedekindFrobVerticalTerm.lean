import FormalDerivativeRiemann.DedekindFrobLaplace
import FormalDerivativeElementary.NormalWindowInversion

/-! Factor every absolute vertical integral into the same window integral times the convergent prime mass. -/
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

noncomputable def placeVerticalTerm (g : L ≃ₐ[ℚ] L) (v : ℝ≥0) (b σ Y : ℝ) (p : ℕ) (t : ℝ) : ℂ :=
  (placeLogWeight g p : ℂ) * ((Complex.exp (-verticalPoint σ t * Real.log p) *
    windowVertical v b σ t) * Complex.exp (verticalPoint σ t * Y))

theorem placeVerticalTerm_norm (g : L ≃ₐ[ℚ] L) (v : ℝ≥0) (b σ Y : ℝ) (p : ℕ) (t : ℝ) :
    ‖placeVerticalTerm g v b σ Y p t‖ =
      (placeLogWeight g p * Real.exp (-σ * Real.log p)) *
        (Real.exp (σ*Y) * ‖windowVertical v b σ t‖) := by
  have h : ‖(placeLogWeight g p : ℂ)‖ = placeLogWeight g p := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (placeLogWeight_mem g p).1]
  simp only [placeVerticalTerm,norm_mul,h,Complex.norm_exp,
    Complex.mul_re,Complex.neg_re,verticalPoint_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
  ring

theorem placeVerticalTerm_integrable (g : L ≃ₐ[ℚ] L) {v : ℝ≥0} (hv : 0 < (v:ℝ))
    {b σ : ℝ} (hb : 0 ≤ b) (hs : 0 < σ) (Y : ℝ) (p : ℕ) :
    Integrable (placeVerticalTerm g v b σ Y p) := by
  have hc : Continuous (verticalPoint σ) := by unfold verticalPoint; fun_prop
  have hw := windowVertical_continuous v b hs
  refine (((windowVertical_integrable hv hb hs).norm.const_mul (Real.exp (σ*Y))).const_mul
    (placeLogWeight g p * Real.exp (-σ * Real.log p))).mono'
    (by unfold placeVerticalTerm; fun_prop) ?_
  exact Filter.Eventually.of_forall fun t => (placeVerticalTerm_norm g v b σ Y p t).le

theorem placeVerticalTerm_summable (g : L ≃ₐ[ℚ] L) (v : ℝ≥0) (b : ℝ) {σ : ℝ} (hs : 0 < σ)
    (Y : ℝ) : Summable fun p : ℕ => ∫ t : ℝ, ‖placeVerticalTerm g v b σ Y p t‖ := by
  simp_rw [placeVerticalTerm_norm, integral_const_mul]
  exact (placeLogWeight_summable g hs).mul_right _

end FormalDerivativeRiemann.Dedekind
