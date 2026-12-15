import FormalDerivativeCollatz.CoupledTileAlignment
import FormalDerivativeCollatz.CoupledLateError

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Ternary log phase at the fine clock: the odd count is an integral
    number of turns. Only the actual additions displace the rotation. -/
theorem ternary_drift {x t H : ℕ} (hx : 0 < x) (hH : 0 < H)
    (hh : ∀ j < t, H ≤ shortcut^[j] x) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ (t:ℝ)/(3*H) ∧
      log (shortcut^[t] x) = log x - t * log 2 + oddSteps t x * log 3 + u := by
  refine ⟨pathError x t, (pathError_between hx t).1, pathError_high hH hx hh, ?_⟩
  unfold pathError
  ring

/-- Separate successive positive integers in logarithmic coordinates,
    using both the lower and the upper integer as possible reference. -/
theorem ternary_log_gap {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    1 / ((a:ℝ)+1) ≤ log b - log a ∧ 1 / (b:ℝ) ≤ log b - log a := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
  have hpos : (0:ℝ) < b := by linarith
  have hp := one_sub_inv_le_log_of_pos (show (0:ℝ) < ((a:ℝ)+1)/a by positivity)
  rw [log_div (by positivity) (by positivity), inv_div] at hp
  have h₁ : 1 / ((a:ℝ)+1) ≤ log b - log a := by
    rw [show (1:ℝ) / (a+1:ℝ) = 1 - (a:ℝ)/(a+1) by field_simp; ring]
    exact hp.trans (sub_le_sub (log_le_log (by positivity) hb') (le_refl _))
  exact ⟨h₁, (one_div_le_one_div_of_le (by positivity) hb').trans h₁⟩

/-- No Diophantine approximation theorem is needed on a window shorter
    than the available input height. -/
theorem ternary_turn_gap {d : ℕ} (hd : 0 < d) (p : ℤ) :
    1 / ((2:ℝ)^d+1) ≤ |(d:ℝ)*log 2 - p*log 3| := by
  have h₂ : (1:ℕ) < 2^d := one_lt_pow₀ (by decide) hd.ne'
  by_cases hp : 0 ≤ p
  · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hp
    have hne : (2:ℕ)^d ≠ 3^m := by
      have he : Even ((2:ℕ)^d) := (by decide : Even (2:ℕ)).pow_of_ne_zero hd.ne'
      have ho : Odd ((3:ℕ)^m) := (by decide : Odd (3:ℕ)).pow
      exact fun heq => (Nat.not_even_iff_odd.mpr ho) (heq ▸ he)
    push_cast
    rcases lt_or_gt_of_ne hne with h|h
    · have hl := (ternary_log_gap (by positivity) h).1
      push_cast at hl
      rw [log_pow,log_pow] at hl
      exact (show 1 / ((2:ℝ)^d+1) ≤ -((d:ℝ)*log 2 - m*log 3) by linarith).trans
        (neg_le_abs _)
    · have hl := (ternary_log_gap (by positivity) h).2
      push_cast at hl
      rw [log_pow,log_pow] at hl
      exact ((one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right
        (show (0:ℝ) ≤ 1 by norm_num))).trans hl).trans (le_abs_self _)
  have hl := (ternary_log_gap (by decide) h₂).2
  push_cast at hl
  rw [log_pow,log_one,sub_zero] at hl
  have hneg : (p:ℝ)*log 3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (by exact_mod_cast (le_of_not_ge hp)) (log_nonneg (by norm_num))
  have he : 1 / ((2:ℝ)^d+1) ≤ 1 / (2:ℝ)^d :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact (he.trans (hl.trans (by linarith : (d:ℝ)*log 2 ≤ d*log 2 - p*log 3))).trans
    (le_abs_self _)

end FormalDerivativeCollatz.Coupling
