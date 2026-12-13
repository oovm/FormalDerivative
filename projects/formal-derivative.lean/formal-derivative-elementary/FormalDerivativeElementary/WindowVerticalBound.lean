module

public import FormalDerivativeElementary.VerticalInversion
public import FormalDerivativeElementary.NormalWindowReflection
import Mathlib.Tactic

public section

/-! Factor the exact Gaussian decay on an upward vertical line and bound the interval multiplier. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory
open scoped NNReal Real

@[simp] theorem verticalPoint_re (σ t : ℝ) : (verticalPoint σ t).re = σ := by
  simp [verticalPoint]

@[simp] theorem verticalPoint_im (σ t : ℝ) : (verticalPoint σ t).im = t := by
  simp [verticalPoint]

theorem verticalPoint_exp_norm (σ t x : ℝ) :
    ‖Complex.exp (verticalPoint σ t * x)‖ = Real.exp (σ*x) := by
  simp [Complex.norm_exp, Complex.mul_re]

theorem verticalPoint_gaussian_norm (v : ℝ≥0) (σ t : ℝ) :
    ‖Complex.exp ((v:ℂ) * (verticalPoint σ t)^2 / 2)‖ =
      Real.exp ((v:ℝ)*σ^2/2) * Real.exp (-((v:ℝ)/2)*t^2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp [sq,Complex.mul_re,Complex.div_ofNat_re]
  ring

theorem logIntervalFactor_bound {b : ℝ} (hb : 0 ≤ b) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖logIntervalFactor b z‖ ≤ b := by
  have h (x : ℝ) (hx : x ∈ Set.uIoc 0 b) : ‖Complex.exp (-z * x)‖ ≤ 1 := by
    rw [Set.uIoc_of_le hb] at hx
    rw [Complex.norm_exp,Real.exp_le_one_iff,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hx.1.le
  simpa only [logIntervalFactor,one_mul,sub_zero,abs_of_nonneg hb] using
    intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x : ℝ => Complex.exp (-z * x)) h

@[expose] noncomputable def windowVertical (v : ℝ≥0) (b σ t : ℝ) : ℂ :=
  logIntervalFactor b (verticalPoint σ t) * Complex.exp ((v:ℂ)*(verticalPoint σ t)^2/2)

theorem windowVertical_bound (v : ℝ≥0) {b σ : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ σ) (t : ℝ) :
    ‖windowVertical v b σ t‖ ≤
      (b * Real.exp ((v:ℝ)*σ^2/2)) * Real.exp (-((v:ℝ)/2)*t^2) := by
  rw [windowVertical,norm_mul,verticalPoint_gaussian_norm,mul_assoc]
  exact mul_le_mul_of_nonneg_right (logIntervalFactor_bound hb (by simpa using hs)) (by positivity)

end FormalDerivativeElementary
