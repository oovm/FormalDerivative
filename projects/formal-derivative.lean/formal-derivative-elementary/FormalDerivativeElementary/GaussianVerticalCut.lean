module

public import FormalDerivativeElementary.WindowVerticalBound
import Mathlib.Tactic

public section

/-! Separate the height loss from a single integrable envelope independent of the variance. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory
open scoped NNReal Real

@[expose] noncomputable def gaussianTailMass : ℝ := ∫ t : ℝ, Real.exp (-(1/4:ℝ) * t^2)

theorem gaussianTailMass_nonneg : 0 ≤ gaussianTailMass :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem gaussian_vertical_cut {f : ℝ → ℂ} {B v H : ℝ}
    (hf : AEStronglyMeasurable f) (hB : 0 ≤ B) (hv : 1 ≤ v) (hH : 0 ≤ H)
    (hn : ∀ t : ℝ, ‖f t‖ ≤ B * Real.exp (-(v/2)*t^2)) :
    ‖(∫ t : ℝ, f t) - ∫ t in Set.Icc (-H) H, f t‖ ≤
      B * Real.exp (-v*H^2/4) * gaussianTailMass := by
  have hi : Integrable f := ((integrable_exp_neg_mul_sq
    (half_pos (zero_lt_one.trans_le hv))).const_mul B).mono' hf (Filter.Eventually.of_forall hn)
  rw [← integral_add_compl (s := Set.Icc (-H) H) measurableSet_Icc hi, add_sub_cancel_left]
  let C := B * Real.exp (-v*H^2/4)
  have hg := (integrable_exp_neg_mul_sq (show (0:ℝ) < 1/4 by norm_num)).const_mul C
  have hc : 0 ≤ C := mul_nonneg hB (Real.exp_pos _).le
  have hm : 0 ≤ᵐ[volume] (fun t : ℝ => C * Real.exp (-(1/4:ℝ) * t^2)) :=
    ae_of_all _ fun _ => mul_nonneg hc (Real.exp_pos _).le
  apply le_trans _ ((setIntegral_le_integral (s := (Set.Icc (-H) H)ᶜ) hg hm).trans_eq
    (integral_const_mul _ _))
  refine norm_integral_le_of_norm_le hg.integrableOn ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc (a := -H) (b := H)).compl] with t ht
  have hh : H < |t| := lt_of_not_ge fun h => ht (abs_le.mp h)
  have hsq : H^2 ≤ t^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hH hh.le 2
  apply (hn t).trans
  change _ ≤ B * Real.exp (-v*H^2/4) * Real.exp (-(1/4:ℝ) * t^2)
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
  nlinarith only [mul_le_mul_of_nonneg_left hsq (zero_le_one.trans hv),
    mul_le_mul_of_nonneg_right hv (sq_nonneg t)]

end FormalDerivativeElementary
