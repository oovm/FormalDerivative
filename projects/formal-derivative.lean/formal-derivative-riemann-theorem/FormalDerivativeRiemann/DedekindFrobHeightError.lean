import FormalDerivativeRiemann.DedekindFrobVerticalBound

/-! Compare the exact moving prime sum with the finite vertical integral before shifting the contour. -/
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

noncomputable def placeFiniteLine (g : L ≃ₐ[ℚ] L) (v : ℝ≥0) (b σ Y H : ℝ) : ℂ :=
  ((2*π : ℝ)⁻¹ : ℝ) • ∫ t in Set.Icc (-H) H, placeVertical g v b σ Y t

noncomputable def placeTailConstant (g : L ≃ₐ[ℚ] L) (b σ : ℝ) : ℝ :=
  (2*π)⁻¹ * (placeAbsMass g σ * b) * gaussianTailMass

theorem placeTailConstant_nonneg (g : L ≃ₐ[ℚ] L) {b : ℝ} (hb : 0 ≤ b) (σ : ℝ) :
    0 ≤ placeTailConstant g b σ :=
  mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (placeAbsMass_nonneg g σ) hb))
    gaussianTailMass_nonneg

theorem movingPlace_height_error (g : L ≃ₐ[ℚ] L) {v : ℝ≥0} (hv : 1 ≤ (v:ℝ))
    {b σ H : ℝ} (hb : 0 ≤ b) (hs : 0 < σ) (hH : 0 ≤ H) (Y : ℝ) :
    ‖((∑' p : ℕ, movingPlaceTerm g v b Y p : ℝ) : ℂ) - placeFiniteLine g v b σ Y H‖ ≤
      placeTailConstant g b σ * Real.exp ((v:ℝ)*σ^2/2 + σ*Y - (v:ℝ)*H^2/4) := by
  have hc : Continuous (placeVertical g v b σ Y) := by
    have hz : Continuous (verticalPoint σ) := by unfold verticalPoint; fun_prop
    exact ((placeLaplace_line_continuous g hs).mul (windowVertical_continuous v b hs)).mul
      (by fun_prop)
  have h := gaussian_vertical_cut hc.aestronglyMeasurable
    (mul_nonneg (mul_nonneg (placeAbsMass_nonneg g σ) hb) (Real.exp_pos _).le)
    hv hH (placeVertical_bound g v hb hs Y)
  rw [movingPlace_inversion g hv hb hs,placeFiniteLine,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (2*π:ℝ)⁻¹)]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2*π:ℝ)⁻¹)).trans_eq
  rw [placeTailConstant,sub_eq_add_neg,Real.exp_add (_ + _) _,neg_mul,neg_div]
  ring

end FormalDerivativeRiemann.Dedekind
