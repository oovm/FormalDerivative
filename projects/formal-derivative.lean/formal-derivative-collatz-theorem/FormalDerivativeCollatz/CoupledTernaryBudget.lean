import FormalDerivativeCollatz.CoupledNinthExclusion

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

theorem LeastMiss.floor {x : ℕ} (hx : LeastMiss x) (t : ℕ) : x ≤ shortcut^[t] x := by
  by_contra! h
  exact hx.miss ((hits_shortcut x t).mpr (hx.below _ (shortcut_pos_iterate hx.pos t) h))

theorem LeastMiss.shifted_budget {x : ℕ} (hx : LeastMiss x) (t : ℕ) :
    log ((shortcut^[t] x:ℝ)+1) - log ((x:ℝ)+1) +
      (t:ℝ)*log 2 ≤ (oddSteps t x:ℝ)*log 3 +
        ((t:ℝ)-oddSteps t x)*log (((x:ℝ)+2)/(x+1)) := by
  induction t with
  | zero => simp [oddSteps]
  | succ t ih =>
    rw [iterate_succ_apply',oddSteps_succ]
    push_cast
    let y := shortcut^[t] x
    have hp : 0 < x := hx.pos
    have hm : (x:ℝ) ≤ y := by exact_mod_cast hx.floor t
    have hy : 0 < (y:ℝ) := by exact_mod_cast shortcut_pos_iterate hp t
    change log ((shortcut y:ℝ)+1) - log ((x:ℝ)+1) + _ ≤
      ((oddSteps t x:ℝ)+((y%2:ℕ):ℝ))*_ + ((t:ℝ)+1-((oddSteps t x:ℝ)+((y%2:ℕ):ℝ)))*_
    change log ((y:ℝ)+1) - _ + _ ≤ _ at ih
    rcases Nat.mod_two_eq_zero_or_one y with he|he
    · have ht : (2:ℝ)*((shortcut y:ℝ)+1) = (y:ℝ)+2 := by
        exact_mod_cast (show 2*(shortcut y+1) = y+2 by simp [shortcut,he]; omega)
      have hr : (2:ℝ)*((shortcut y:ℝ)+1) ≤ ((y:ℝ)+1)*(((x:ℝ)+2)/(x+1)) := by
        rw [ht,← mul_div_assoc,le_div_iff₀ (by positivity)]
        nlinarith
      have hl := log_le_log (by positivity) hr
      rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hl
      rw [he,Nat.cast_zero]
      linarith only [ih,hl]
    · have ht : (2:ℝ)*((shortcut y:ℝ)+1) = 3*((y:ℝ)+1) := by
        exact_mod_cast (show 2*(shortcut y+1) = 3*(y+1) by simp [shortcut,he]; omega)
      have hl := congrArg log ht
      rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hl
      rw [he,Nat.cast_one]
      linarith only [ih,hl]

end FormalDerivativeCollatz.Coupling
