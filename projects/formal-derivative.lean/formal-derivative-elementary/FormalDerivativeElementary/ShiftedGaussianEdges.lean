module

public import FormalDerivativeElementary.LogIntervalAnalytic
import Mathlib.Tactic

public section

/-! Pointwise Gaussian decay on the three new sides of a shifted vertical integral. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped NNReal
open Filter

theorem shiftedGaussian_norm (v : ℝ≥0) (Y : ℝ) (z : ℂ) :
    ‖Complex.exp ((v:ℂ)*z^2/2) * Complex.exp (z*Y)‖ =
      Real.exp ((v:ℝ)*(z.re^2-z.im^2)/2 + z.re*Y) := by
  rw [norm_mul,Complex.norm_exp,Complex.norm_exp,← Real.exp_add]
  congr 1
  simp [sq,Complex.mul_re,Complex.div_ofNat_re]

theorem shiftedGaussian_left {c T u l : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hT : 0 ≤ T) (hu : u ≤ T/2) (hl : -(1/2) < l) (hl' : l < 0) (t : ℝ) :
    c*T*(l^2-t^2)/2 + l*(T-u) ≤ l*T/4 := by
  have h₁ : c*l^2 ≤ -l/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hc' (sq_nonneg l),
      mul_nonpos_of_nonpos_of_nonneg hl'.le (sub_nonneg.mpr hl.le)]
  linarith only [mul_le_mul_of_nonneg_right h₁ hT, mul_nonneg (mul_nonneg hc.le hT) (sq_nonneg t),
    mul_le_mul_of_nonpos_left hu hl'.le]

theorem shiftedGaussian_height {c σ : ℝ} (hc : 0 < c) :
    ∀ᶠ H : ℝ in atTop, c*(σ^2+1)/2 + 2*σ + 1 ≤ c*H^2/2 := by
  let A := (c*(σ^2+1)/2 + 2*σ + 1)*2/c
  filter_upwards [eventually_ge_atTop (Real.sqrt A)] with H hH
  have h := (Real.sqrt_le_iff.mp hH).2
  unfold A at h
  rw [div_le_iff₀ hc] at h
  linarith only [h]

theorem shiftedGaussian_horizontal {c T u σ x t H : ℝ} (hc : 0 < c)
    (hu : |u| ≤ T) (hs : 0 < σ) (hx : -(1/2) ≤ x) (hx' : x ≤ σ) (ht : |t| = H)
    (hH : c*(σ^2+1)/2 + 2*σ + 1 ≤ c*H^2/2) :
    c*T*(x^2-t^2)/2 + x*(T-u) ≤ -T := by
  have hT := (abs_nonneg u).trans hu
  have hsq : x^2 ≤ σ^2+1 := by
    by_cases h : 0 ≤ x
    · nlinarith only [sq_le_sq' (by linarith : -σ ≤ x) hx']
    · nlinarith only [hx,h,sq_nonneg σ]
  rw [← ht,sq_abs] at hH
  have h₁ := mul_le_mul_of_nonneg_right hx' (sub_nonneg.mpr (abs_le.mp hu).2)
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hu).1 hs.le
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hsq (mul_nonneg hc.le hT),
    mul_le_mul_of_nonneg_right hH hT]

end FormalDerivativeElementary
