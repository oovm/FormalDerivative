module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

public section

/-! Convert real Fourier inversion to an upward vertical line at a fixed exponential tilt. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory FourierTransform
open scoped Real

@[expose] noncomputable def verticalPoint (σ t : ℝ) : ℂ := σ + (t:ℂ) * Complex.I

theorem fourier_vertical_eq (f : ℝ → ℂ) (σ w : ℝ) :
    𝓕 (fun y : ℝ => f y * Complex.exp (-(σ:ℂ) * y)) w =
      ∫ y : ℝ, f y * Complex.exp (-verticalPoint σ (2*π*w) * y) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, verticalPoint, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat]
  rw [mul_left_comm, ← Complex.exp_add]
  ring_nf

theorem vertical_inversion {f : ℝ → ℂ} {σ : ℝ} {G : ℝ → ℂ}
    (hi : Integrable (fun y : ℝ => f y * Complex.exp (-(σ:ℂ) * y)))
    (ht : ∀ t : ℝ, (∫ y : ℝ, f y * Complex.exp (-verticalPoint σ t * y)) = G t)
    (hg : Integrable G) {Y : ℝ} (hc : ContinuousAt f Y) :
    f Y = ((2 * π : ℝ)⁻¹ : ℝ) • ∫ t : ℝ, G t * Complex.exp (verticalPoint σ t * Y) := by
  let F := fun y : ℝ => f y * Complex.exp (-(σ:ℂ) * y)
  have hF : 𝓕 F = fun w : ℝ => G (2*π*w) := by
    funext w
    exact (fourier_vertical_eq f σ w).trans (ht _)
  have hi' : Integrable (𝓕 F) := by
    rw [hF]
    exact hg.comp_mul_left' (by positivity)
  have h := hi.fourierInv_fourier_eq hi' (v := Y) (hc.mul (by fun_prop))
  change 𝓕⁻ (𝓕 F) Y = F Y at h
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul,hF] at h
  have hπ : 0 < 2 * π := by positivity
  have hsc := Measure.integral_comp_mul_left
    (fun t : ℝ => G t * Complex.exp (verticalPoint σ t * Y)) (2*π)
  rw [abs_of_pos (inv_pos.mpr hπ)] at hsc
  rw [← hsc]
  calc
    f Y = F Y * Complex.exp ((σ:ℂ)*Y) := by
      dsimp only [F]
      rw [mul_assoc, ← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero,mul_one]
    _ = _ := by
      rw [← h, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only [smul_eq_mul,verticalPoint,Complex.ofReal_mul,Complex.ofReal_neg,
        Complex.ofReal_ofNat]
      rw [mul_comm (Complex.exp _) (G _),mul_assoc,← Complex.exp_add]
      ring_nf

end FormalDerivativeElementary
