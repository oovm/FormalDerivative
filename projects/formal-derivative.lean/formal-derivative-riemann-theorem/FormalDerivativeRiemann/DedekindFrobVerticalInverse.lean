import FormalDerivativeRiemann.DedekindFrobVerticalTerm

/-! Pointwise inversion of the unramified place series on an arbitrary positive vertical line. -/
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

noncomputable def placeVertical (g : L ≃ₐ[ℚ] L) (v : ℝ≥0) (b σ Y t : ℝ) : ℂ :=
  placeLaplace g (verticalPoint σ t) * windowVertical v b σ t *
    Complex.exp (verticalPoint σ t * Y)

theorem placeVertical_eq_tsum (g : L ≃ₐ[ℚ] L) (v : ℝ≥0) (b σ Y t : ℝ) :
    placeVertical g v b σ Y t = ∑' p : ℕ, placeVerticalTerm g v b σ Y p t := by
  rw [placeVertical, placeLaplace, ← tsum_mul_right, ← tsum_mul_right]
  exact tsum_congr fun p => by simp only [placeVerticalTerm,mul_assoc]

theorem movingPlace_inversion (g : L ≃ₐ[ℚ] L) {v : ℝ≥0} (hv : 1 ≤ (v:ℝ))
    {b σ : ℝ} (hb : 0 ≤ b) (hs : 0 < σ) (Y : ℝ) :
    ((∑' p : ℕ, movingPlaceTerm g v b Y p : ℝ) : ℂ) =
      ((2*π : ℝ)⁻¹ : ℝ) • ∫ t : ℝ, placeVertical g v b σ Y t := by
  simp_rw [placeVertical_eq_tsum g v b σ Y]
  rw [← integral_tsum_of_summable_integral_norm
    (placeVerticalTerm_integrable g (zero_lt_one.trans_le hv) hb hs Y)
    (placeVerticalTerm_summable g v b hs Y), Complex.ofReal_tsum,
    Complex.real_smul, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [movingPlaceTerm, Complex.ofReal_mul, normalWindow_inversion hv hb hs (Real.log p) Y,
    Complex.real_smul, mul_left_comm]
  simp only [placeVerticalTerm,integral_const_mul]

end FormalDerivativeRiemann.Dedekind
