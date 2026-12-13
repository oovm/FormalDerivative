module

public import FormalDerivativeElementary.NormalDensityTransform
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

public section

/-! Shear the product of the finite interval and the tilted density to justify exchanging both integrations. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

theorem normalWindow_joint {v : ℝ≥0} (hv : v ≠ 0) (b : ℝ) (z : ℂ) :
    Integrable (fun q : ℝ × ℝ =>
      (gaussianPDFReal 0 v (q.1 + q.2) : ℂ) * Complex.exp (z * q.2))
      ((volume.restrict (Set.Ioc 0 b)).prod volume) := by
  have hi : IntegrableOn (fun t : ℝ => Complex.exp (-z * t)) (Set.Ioc 0 b) :=
    (show Continuous (fun t : ℝ => Complex.exp (-z * t)) by fun_prop).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hp := (measurePreserving_prod_add (volume.restrict (Set.Ioc 0 b)) volume).integrable_comp_of_integrable
    (Integrable.mul_prod hi (normalDensity_integrable_exp hv z))
  refine hp.congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [Function.comp_apply,Complex.ofReal_add]
  rw [mul_left_comm, ← Complex.exp_add, show -z * (q.1:ℂ) + z * (q.1 + (q.2:ℂ)) = z * q.2 by ring]

theorem normalWindow_as_integral {v : ℝ≥0} {b : ℝ} (hb : 0 ≤ b) (x : ℝ) (z : ℂ) :
    (normalWindow v b x : ℂ) * Complex.exp (z * x) =
      ∫ t in Set.Ioc 0 b, (gaussianPDFReal 0 v (t+x) : ℂ) * Complex.exp (z * x) := by
  rw [integral_mul_const,integral_complex_ofReal, ← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_comp_add_right,zero_add,add_comm b x,normalWindow,normalMass_sub]

theorem normalWindow_integrable_exp {v : ℝ≥0} (hv : v ≠ 0) {b : ℝ} (hb : 0 ≤ b) (z : ℂ) :
    Integrable (fun x : ℝ => (normalWindow v b x : ℂ) * Complex.exp (z * x)) := by
  simp_rw [normalWindow_as_integral hb]
  exact (normalWindow_joint hv b z).integral_prod_right

end FormalDerivativeElementary
