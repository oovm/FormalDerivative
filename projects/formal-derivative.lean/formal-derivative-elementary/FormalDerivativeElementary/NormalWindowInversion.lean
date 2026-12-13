module

public import FormalDerivativeElementary.WindowVerticalBound
import Mathlib.Tactic

public section

/-! Pointwise inversion of each translated window using absolute Gaussian decay. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory
open scoped NNReal Real

theorem windowVertical_continuous (v : ℝ≥0) (b : ℝ) {σ : ℝ} (hs : 0 < σ) :
    Continuous (windowVertical v b σ) := by
  have h (t : ℝ) : verticalPoint σ t ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [verticalPoint_re,Complex.zero_re] at this
    exact hs.ne' this
  unfold windowVertical
  simp_rw [logIntervalFactor_eq b (h _)]
  have hc : Continuous (verticalPoint σ) := by unfold verticalPoint; fun_prop
  exact Continuous.mul (Continuous.div (by fun_prop) hc h) (by fun_prop)

theorem windowVertical_integrable {v : ℝ≥0} (hv : 0 < (v:ℝ)) {b σ : ℝ}
    (hb : 0 ≤ b) (hs : 0 < σ) : Integrable (windowVertical v b σ) := by
  apply ((integrable_exp_neg_mul_sq (half_pos hv)).const_mul
    (b * Real.exp ((v:ℝ)*σ^2/2))).mono'
    (windowVertical_continuous v b hs).aestronglyMeasurable
  exact Filter.Eventually.of_forall (windowVertical_bound v hb hs.le)

theorem normalWindow_continuous {v : ℝ≥0} (hv : 1 ≤ (v:ℝ)) (b : ℝ) :
    Continuous (normalWindow v b) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y => ?_)
  simpa only [Real.dist_eq,NNReal.coe_one, one_mul] using normalWindow_move hv b x y

theorem normalWindow_inversion {v : ℝ≥0} (hv : 1 ≤ (v:ℝ)) {b σ : ℝ} (hb : 0 ≤ b)
    (hs : 0 < σ) (y Y : ℝ) :
    (normalWindow v b (y-Y) : ℂ) =
      ((2 * π : ℝ)⁻¹ : ℝ) • ∫ t : ℝ,
        (Complex.exp (-verticalPoint σ t * y) * windowVertical v b σ t) *
          Complex.exp (verticalPoint σ t * Y) := by
  have hv' := zero_lt_one.trans_le hv
  have h0 : v ≠ 0 := by exact_mod_cast hv'.ne'
  refine vertical_inversion (f := fun a : ℝ => (normalWindow v b (y-a) : ℂ))
    (G := fun t => Complex.exp (-verticalPoint σ t * y) * windowVertical v b σ t)
    (normalWindow_reflect_integrable h0 hb y (σ:ℂ))
    (fun t => normalWindow_reflect_transform h0 hb y _) ?_ ?_
  · have hc : Continuous (verticalPoint σ) := by unfold verticalPoint; fun_prop
    have hw := windowVertical_continuous v b hs
    refine ((windowVertical_integrable hv' hb hs).norm.const_mul (Real.exp (-σ*y))).mono'
      (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    simp [Complex.norm_exp,Complex.mul_re]
  · have hw := normalWindow_continuous hv b
    fun_prop

end FormalDerivativeElementary
