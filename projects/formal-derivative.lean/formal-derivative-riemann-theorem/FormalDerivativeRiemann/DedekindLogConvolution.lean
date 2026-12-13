import FormalDerivativeRiemann.DedekindPlaceDensity

/-! On the positive norm line the Jacobian cancels the multiplicative
denominator. Reflection interchanges the free and the residual coordinate. -/

namespace FormalDerivativeRiemann.Dedekind

open MeasureTheory FormalDerivativeElementary
set_option autoImplicit false
set_option maxHeartbeats 750000

theorem mellinProduct_log_right (f g : ℝ → ℂ) (s : ℝ) :
    mellinProduct f g (Real.exp s) =
      ∫ v : ℝ, f (Real.exp (s - v)) * g (Real.exp v) := by
  rw [mellinProduct, ← integral_comp_exp]
  apply integral_congr_ae
  filter_upwards with v
  rw [Real.exp_sub, div_eq_inv_mul, Complex.real_smul]
  have hv : (Real.exp v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  field_simp

theorem mellinProduct_log_left (f g : ℝ → ℂ) (s : ℝ) :
    mellinProduct f g (Real.exp s) =
      ∫ v : ℝ, f (Real.exp v) * g (Real.exp (s - v)) := by
  rw [mellinProduct_log_right, ← integral_sub_left_eq_self
    (fun v : ℝ => f (Real.exp (s - v)) * g (Real.exp v)) volume s]
  simp only [sub_sub_cancel]

theorem mellinProduct_exp_comm (f g : ℝ → ℂ) (s : ℝ) :
    mellinProduct f g (Real.exp s) = mellinProduct g f (Real.exp s) := by
  rw [mellinProduct_log_left, mellinProduct_log_right]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

end FormalDerivativeRiemann.Dedekind
