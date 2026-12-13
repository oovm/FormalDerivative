module

public import FormalDerivativeElementary.WindowVerticalBound
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

public section

/-! A positively oriented rectangle and logarithm primitives on each side of an interior pole. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex MeasureTheory Filter Topology
open scoped Real

@[expose] noncomputable def rectLoop (l r d u : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x in l..r, f (verticalPoint x d)) - (∫ x in l..r, f (verticalPoint x u)) +
  I * (∫ y in d..u, f (verticalPoint r y)) - I * (∫ y in d..u, f (verticalPoint l y))

theorem rectLoop_zero {l r d u : ℝ} (hx : l ≤ r) (hy : d ≤ u) {f : ℂ → ℂ}
    (hf : ∀ z ∈ Set.Icc l r ×ℂ Set.Icc d u, AnalyticAt ℂ f z) :
    rectLoop l r d u f = 0 := by
  have h : DifferentiableOn ℂ f (Set.uIcc l r ×ℂ Set.uIcc d u) := by
    rw [Set.uIcc_of_le hx, Set.uIcc_of_le hy]
    exact fun z hz => (hf z hz).differentiableAt.differentiableWithinAt
  exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨l,d⟩ ⟨r,u⟩ h

theorem log_edge_integral {a b : ℝ} {g : ℝ → ℂ} {w : ℂ}
    (hd : ∀ t, HasDerivAt g w t) (h : ∀ t, g t ∈ Complex.slitPlane) :
    w * (∫ t in a..b, (g t)⁻¹) = Complex.log (g b) - Complex.log (g a) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    simpa only [div_eq_mul_inv] using (hd t).clog_real (h t)
  · have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    exact (continuous_const.mul (hc.inv₀ fun t => slitPlane_ne_zero (h t))).intervalIntegrable _ _

theorem horizontal_edge_inv (p : ℂ) {y : ℝ} (hy : y ≠ p.im) (l r : ℝ) :
    (∫ x in l..r, (verticalPoint x y - p)⁻¹) =
      Complex.log (verticalPoint r y - p) - Complex.log (verticalPoint l y - p) := by
  rw [← one_mul (∫ x in l..r, (verticalPoint x y - p)⁻¹)]
  apply log_edge_integral
  · intro t
    simpa [verticalPoint] using
      (((hasDerivAt_id' t).ofReal_comp.add_const ((y:ℂ)*I)).sub_const p)
  · exact fun t => Or.inr (by simp [sub_im,sub_ne_zero.mpr hy])

theorem vertical_edge_deriv (p : ℂ) (x t : ℝ) :
    HasDerivAt (fun y : ℝ => verticalPoint x y - p) I t := by
  simpa [verticalPoint] using
    ((((hasDerivAt_id' t).ofReal_comp.mul_const I).const_add (x:ℂ)).sub_const p)

theorem vertical_edge_inv (p : ℂ) {x : ℝ} (hx : p.re < x) (d u : ℝ) :
    I * (∫ y in d..u, (verticalPoint x y - p)⁻¹) =
      Complex.log (verticalPoint x u - p) - Complex.log (verticalPoint x d - p) := by
  exact log_edge_integral (vertical_edge_deriv p x)
    (fun t => Or.inl (by simpa [sub_re] using sub_pos.mpr hx))

theorem left_edge_inv (p : ℂ) {x : ℝ} (hx : x < p.re) (d u : ℝ) :
    I * (∫ y in d..u, (verticalPoint x y - p)⁻¹) =
      Complex.log (-(verticalPoint x u - p)) - Complex.log (-(verticalPoint x d - p)) := by
  have h := log_edge_integral (a := d) (b := u)
    (fun t => (vertical_edge_deriv p x t).neg)
    (fun t => Or.inl (by simp [sub_re,hx] : 0 < (-(verticalPoint x t - p)).re))
  simpa only [Pi.neg_apply,inv_neg,intervalIntegral.integral_neg,neg_mul_neg] using h

end FormalDerivativeElementary
