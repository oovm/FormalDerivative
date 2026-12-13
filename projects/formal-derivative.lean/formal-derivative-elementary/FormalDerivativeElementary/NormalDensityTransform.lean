module

public import FormalDerivativeElementary.NormalLogWindow
import Mathlib.Tactic

public section

/-! The Gaussian exponential moment is nonzero, so the Bochner integral cannot be the undefined value. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

theorem normalDensity_transform {v : ℝ≥0} (hv : v ≠ 0) (z : ℂ) :
    (∫ x : ℝ, (gaussianPDFReal 0 v x : ℂ) * Complex.exp (z * x)) =
      Complex.exp ((v:ℂ) * z^2 / 2) := by
  have h := complexMGF_id_gaussianReal (μ := 0) (v := v) z
  unfold complexMGF at h
  rw [integral_gaussianReal_eq_integral_smul hv] at h
  simpa only [Complex.real_smul, id_eq, Complex.ofReal_zero, mul_zero, zero_add] using h

theorem normalDensity_integrable_exp {v : ℝ≥0} (hv : v ≠ 0) (z : ℂ) :
    Integrable (fun x : ℝ => (gaussianPDFReal 0 v x : ℂ) * Complex.exp (z * x)) := by
  by_contra h
  exact Complex.exp_ne_zero _ ((normalDensity_transform hv z).symm.trans (integral_undef h))

end FormalDerivativeElementary
