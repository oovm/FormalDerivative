module

public import FormalDerivativeElementary.NormalLogWindow
import Mathlib.Tactic

public section

/-! Exponential tilting gives a summable tail in the multiplicative variable without counting primes. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped NNReal
open ProbabilityTheory

/-- The tilt pays for both the cutoff radius and two powers of the prime. -/
theorem normalWindow_tilt {v : ℝ≥0} (hv : 1 ≤ (v:ℝ))
    {a b R x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : R < |x|) :
    normalWindow v b x ≤ b * Real.exp ((2+a)^2 * v / 2 - a*(R-b) - 2*x) := by
  let E : ℝ := (2+a)^2 * v / 2 - a*(R-b) - 2*x
  have hd (t : ℝ) (ht : t ∈ Set.Icc x (x+b)) : gaussianPDFReal 0 v t ≤ Real.exp E := by
    have hπ : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
    have hs : 1 ≤ Real.sqrt (2 * Real.pi * v) :=
      Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hπ hv)
    rw [gaussianPDFReal,sub_zero]
    apply le_trans (mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ hs))
    rw [Real.exp_le_exp]
    have ht' : R-b ≤ |t| := by
      rcases lt_abs.mp hx with h | h
      · linarith only [h,hb,ht.1,le_abs_self t]
      · linarith only [h,ht.2,neg_le_abs t]
    have hy : -(t ^ 2) / (2*(v:ℝ)) ≤ (2+a)^2 * v / 2 - (2+a)*|t| := by
      rw [div_le_iff₀ (by linarith only [hv] : 0 < 2*(v:ℝ))]
      nlinarith only [sq_nonneg (|t| - (2+a)*(v:ℝ)), sq_abs t]
    unfold E
    linarith only [hy, mul_le_mul_of_nonneg_left ht' ha,ht.1,le_abs_self t]
  rw [normalWindow,normalMass_sub]
  have h := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hb)
    ((integrable_gaussianPDFReal 0 v).intervalIntegrable (a := x) (b := x+b))
    (intervalIntegrable_const (c := Real.exp E)) hd
  simpa only [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,E] using h

end FormalDerivativeElementary
