module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

public section

/-! An exponential signal on a padded square scale dominates the integer rounding loss. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter

/-- Choose the exponent before the base. The extra exponent is independent of the base. -/
theorem eventually_power_margin {β : ℝ} (hβ : β < 1/2) (H : ℕ) :
    ∀ᶠ J : ℕ in atTop, β * (2*(J:ℝ) + H) ≤ (J:ℝ) - 2 := by
  have hp : 0 < 1 - 2*β := by linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((β*H + 2) / (1 - 2*β)))] with J hJ
  linarith only [(div_le_iff₀ hp).mp hJ]

theorem log_padded_power {B : ℕ} (hB : 0 < B) (J H : ℕ) :
    Real.log (((B^J : ℕ) : ℝ)^2 * (B:ℝ)^H) =
      (2*(J:ℝ) + H) * Real.log B := by
  rw [Nat.cast_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  ring

theorem exp_padded_margin {β : ℝ} {J H B : ℕ}
    (hJ : β * (2*(J:ℝ) + H) ≤ (J:ℝ) - 2) (hB : 2 ≤ B) :
    2 * ((B:ℝ) / (B^J : ℕ)) ≤ (B:ℝ)^2 / (B^J : ℕ) ∧
    (B:ℝ)^2 / (B^J : ℕ) ≤ Real.exp (-β * Real.log (((B^J : ℕ) : ℝ)^2 * (B:ℝ)^H)) := by
  have hB' : 0 < B := by omega
  have hb : (2:ℝ) ≤ B := by exact_mod_cast hB
  have hl : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  constructor
  · rw [← mul_div_assoc,sq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity)
  · rw [log_padded_power hB',← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
      Real.log_exp,Real.log_div (by positivity) (by positivity),Nat.cast_pow,
      Real.log_pow,Real.log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hJ hl]

end FormalDerivativeElementary
