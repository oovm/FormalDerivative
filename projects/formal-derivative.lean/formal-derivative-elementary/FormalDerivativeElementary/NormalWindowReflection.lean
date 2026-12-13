module

public import FormalDerivativeElementary.LogIntervalSpectrum
import Mathlib.Tactic

public section

/-! Transform in the moving center rather than the prime coordinate; record the norm identity for summation. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

theorem normalWindow_reflect_eq (v : ℝ≥0) (b y : ℝ) (z : ℂ) (Y : ℝ) :
    (normalWindow v b (y-Y) : ℂ) * Complex.exp (-z * Y) =
      Complex.exp (-z*y) * ((normalWindow v b (y-Y) : ℂ) * Complex.exp (z * (↑(y-Y) : ℂ))) := by
  rw [mul_left_comm (Complex.exp _),← Complex.exp_add,Complex.ofReal_sub]
  ring_nf

theorem normalWindow_reflect_integrable {v : ℝ≥0} (hv : v ≠ 0) {b : ℝ} (hb : 0 ≤ b)
    (y : ℝ) (z : ℂ) :
    Integrable (fun Y : ℝ => (normalWindow v b (y-Y) : ℂ) * Complex.exp (-z * Y)) := by
  simp_rw [normalWindow_reflect_eq]
  exact ((volume.measurePreserving_sub_left y).integrable_comp_of_integrable
    (normalWindow_integrable_exp hv hb z)).const_mul _

theorem normalWindow_reflect_transform {v : ℝ≥0} (hv : v ≠ 0) {b : ℝ} (hb : 0 ≤ b)
    (y : ℝ) (z : ℂ) :
    (∫ Y : ℝ, (normalWindow v b (y-Y) : ℂ) * Complex.exp (-z * Y)) =
      Complex.exp (-z*y) * (logIntervalFactor b z * Complex.exp ((v:ℂ)*z^2/2)) := by
  simp_rw [normalWindow_reflect_eq]
  rw [integral_const_mul, ← normalWindow_transform hv hb z]
  congr 1
  exact (volume.measurePreserving_sub_left y).integral_comp
    (Homeomorph.subLeft y).isClosedEmbedding.measurableEmbedding
    (fun x : ℝ => (normalWindow v b x : ℂ) * Complex.exp (z * x))

theorem normalWindow_reflect_norm (v : ℝ≥0) (b y : ℝ) (z : ℂ) :
    (∫ Y : ℝ, ‖(normalWindow v b (y-Y) : ℂ) * Complex.exp (-z * Y)‖) =
      Real.exp (-z.re*y) * ∫ x : ℝ, ‖(normalWindow v b x : ℂ) * Complex.exp (z * x)‖ := by
  simp_rw [normalWindow_reflect_eq, norm_mul (Complex.exp _) _, Complex.norm_exp,
    Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [integral_const_mul]
  congr 1
  exact (volume.measurePreserving_sub_left y).integral_comp
    (Homeomorph.subLeft y).isClosedEmbedding.measurableEmbedding
    (fun x : ℝ => ‖(normalWindow v b x : ℂ) * Complex.exp (z * x)‖)

end FormalDerivativeElementary
