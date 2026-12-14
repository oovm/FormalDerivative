import FormalDerivativeCollatz.CycleVisits
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! 对同一互异周期，把偏导与全部加一修正相乘。周期内所有数至少为
32^p 时，乘法失配的对数至多为 992 (31/32)^p，与周期长度无关。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {x a : ℕ → ℕ} {r : ℕ}

theorem odd_cycle_slope (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hr : 0 < r) (hc : x r = x 0)
    (hi : Set.InjOn x ↑(range r)) (p : ℕ) (hl : ∀ i < r, 32 ^ p ≤ x i) :
    1 < (prefixSlope a r)⁻¹ ∧
    (prefixSlope a r)⁻¹ ≤ Real.exp (992 * (31/32 : ℝ) ^ p) := by
  have hx : 0 < (x 0 : ℝ) := by
    have := Nat.odd_iff.mp (ho 0)
    exact_mod_cast (show 0 < x 0 by omega)
  constructor
  · have hsum : 0 < ∑ i ∈ range r, (prefixSlope a i)⁻¹ :=
      sum_pos (fun i _ => inv_pos.mpr (prefixSlope_pos _ _)) (nonempty_range_iff.mpr hr.ne')
    have hu := normalized_prefix h r
    rw [hc,div_eq_mul_inv] at hu
    apply lt_of_mul_lt_mul_left _ hx.le
    rw [mul_one,hu]
    exact lt_add_of_pos_right _ (by positivity)
  · have hu := normalized_upper h ho r
    rw [hc,div_eq_mul_inv] at hu
    have hb := odd_cycle_reciprocal_bound h ho hr hc hi p hl
    refine (le_of_mul_le_mul_left hu hx).trans (Real.exp_le_exp.mpr ?_)
    linarith

theorem odd_cycle_log_gap (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hr : 0 < r) (hc : x r = x 0)
    (hi : Set.InjOn x ↑(range r)) (p : ℕ) (hl : ∀ i < r, 32 ^ p ≤ x i) :
    let gap := (∑ i ∈ range r, a i : ℕ) * Real.log 2 - r * Real.log 3
    0 < gap ∧ gap ≤ 992 * (31/32 : ℝ) ^ p := by
  obtain ⟨h₁,h₂⟩ := odd_cycle_slope h ho hr hc hi p hl
  have hh := And.intro (Real.log_pos h₁) (Real.log_le_log (zero_lt_one.trans h₁) h₂)
  rw [prefixSlope,inv_div,Real.log_div (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_exp] at hh
  exact hh

end FormalDerivativeCollatz
