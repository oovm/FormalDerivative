module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

public section

/-! Explicit logarithmic separation up to an arbitrary real cutoff. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A positive integer gap remains visible in logarithmic coordinates on a
bounded sample. No distributional hypothesis on the integers is needed. -/
theorem nat_log_gap_lower {p r : ℕ} (hp : 0 < p) (hpr : p < r) :
    1 ≤ (r:ℝ) * (Real.log r - Real.log p) := by
  have hr := hp.trans hpr
  have hr' : 0 < (r:ℝ) := by positivity
  have hg : (p:ℝ) + 1 ≤ r := by exact_mod_cast (Nat.succ_le_of_lt hpr)
  have h := Real.log_le_sub_one_of_pos (show 0 < (p:ℝ)/r by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h
  have h' := mul_le_mul_of_nonneg_right h hr'.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hr'.ne'] at h'
  linarith only [h',hg]

theorem nat_log_close_eq {p r : ℕ} {U δ : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hpu : (p:ℝ) ≤ U) (hru : (r:ℝ) ≤ U) (hδ : U*δ < 1)
    (hc : |Real.log p - Real.log r| ≤ δ) : p = r := by
  have h0 := (abs_nonneg _).trans hc
  have hs := abs_le.mp hc
  rcases lt_trichotomy p r with h | h | h
  · have ha := mul_le_mul_of_nonneg_left (show Real.log r - Real.log p ≤ δ by
      linarith only [hs.1]) (Nat.cast_nonneg (α := ℝ) r)
    exact ((nat_log_gap_lower hp h).not_gt
      ((ha.trans (mul_le_mul_of_nonneg_right hru h0)).trans_lt hδ)).elim
  · exact h
  · have ha := mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg (α := ℝ) p)
    exact ((nat_log_gap_lower hr h).not_gt
      ((ha.trans (mul_le_mul_of_nonneg_right hpu h0)).trans_lt hδ)).elim

end FormalDerivativeElementary
