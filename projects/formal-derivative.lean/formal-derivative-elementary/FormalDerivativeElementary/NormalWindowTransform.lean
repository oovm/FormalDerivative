module

public import FormalDerivativeElementary.NormalWindowShear
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

public section

/-! The left endpoint convention fixes the sign of the interval factor in the bilateral Laplace transform. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

@[expose] noncomputable def logIntervalFactor (b : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..b, Complex.exp (-z * t)

theorem logIntervalFactor_zero (b : ℝ) : logIntervalFactor b 0 = b := by
  simp [logIntervalFactor]

theorem logIntervalFactor_eq (b : ℝ) {z : ℂ} (hz : z ≠ 0) :
    logIntervalFactor b z = (1 - Complex.exp (-z * b)) / z := by
  rw [logIntervalFactor,integral_exp_mul_complex (neg_ne_zero.mpr hz)]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,div_neg,← neg_div,neg_sub]

theorem normalDensity_translate {v : ℝ≥0} (hv : v ≠ 0) (z : ℂ) (t : ℝ) :
    (∫ x : ℝ, (gaussianPDFReal 0 v (t+x) : ℂ) * Complex.exp (z * x)) =
      Complex.exp (-z * t) * Complex.exp ((v:ℂ) * z^2 / 2) := by
  rw [← normalDensity_transform hv z,
    ← integral_add_left_eq_self (fun x : ℝ => (gaussianPDFReal 0 v x : ℂ) * Complex.exp (z * x)) t,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [mul_left_comm (Complex.exp _),← Complex.exp_add,Complex.ofReal_add]
  ring_nf

theorem normalWindow_transform {v : ℝ≥0} (hv : v ≠ 0) {b : ℝ} (hb : 0 ≤ b) (z : ℂ) :
    (∫ x : ℝ, (normalWindow v b x : ℂ) * Complex.exp (z * x)) =
      logIntervalFactor b z * Complex.exp ((v:ℂ) * z^2 / 2) := by
  simp_rw [normalWindow_as_integral hb]
  rw [← integral_integral_swap (f := fun t x : ℝ =>
      (gaussianPDFReal 0 v (t+x) : ℂ) * Complex.exp (z * x)) (normalWindow_joint hv b z)]
  simp_rw [normalDensity_translate hv z]
  rw [integral_mul_const,logIntervalFactor,intervalIntegral.integral_of_le hb]

end FormalDerivativeElementary
