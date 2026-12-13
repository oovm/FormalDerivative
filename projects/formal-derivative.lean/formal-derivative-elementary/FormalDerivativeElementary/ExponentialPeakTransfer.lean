module

public import FormalDerivativeElementary.ExponentialShiftPeak
import Mathlib.Tactic

public section

/-! Transfer a peak to real samples when the complex approximation has a fixed exponential saving. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter

theorem exponential_peak_transfer {k δ D : ℝ} (hk : 0 < k) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ (E E' X b : ℝ) (A : ℂ), E' ≤ E →
      k * Real.exp E ≤ ‖A - (b:ℂ)‖ → ‖(X:ℂ) - A‖ ≤ D * Real.exp (E' - δ*T) →
      k/2 * Real.exp E ≤ |X-b| := by
  have hk' := half_pos hk
  filter_upwards [eventually_ge_atTop (D/(k/2)/δ)] with T hT
  have h₁ : D/(k/2) ≤ Real.exp (δ*T) := by
    have hh := (div_le_iff₀ hδ).mp hT
    linarith only [hh,Real.add_one_le_exp (δ*T)]
  have h₂ := (div_le_iff₀ hk').mp h₁
  intro E E' X b A he hpeak herr
  have hsmall : ‖(X:ℂ)-A‖ ≤ k/2 * Real.exp E := by
    apply herr.trans
    apply (mul_le_mul h₂ (Real.exp_le_exp.mpr (show E' - δ*T ≤ E - δ*T by linarith only [he]))
      (Real.exp_pos _).le (by positivity)).trans_eq
    rw [mul_comm (Real.exp _),mul_assoc,← Real.exp_add,add_sub_cancel]
  have ht := norm_sub_le_norm_sub_add_norm_sub A (X:ℂ) (b:ℂ)
  rw [norm_sub_rev A (X:ℂ),← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at ht
  linarith only [ht,hpeak,hsmall]

end FormalDerivativeElementary
