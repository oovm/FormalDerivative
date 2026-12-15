import FormalDerivativeCollatz.CoupledSlopeOptimal

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

theorem gain_eq_clocks {x y t s : ℕ} (h : gain x t = gain y s) :
    t = s ∧ oddSteps t x = oddSteps s y := by
  have ht : t = s := by
    by_contra hn
    have hl := late_lag_gap (x := x) (y := y) hn
    rw [clockForm_eq_gain, h, sub_self, abs_zero] at hl
    exact (not_lt_of_ge hl) (by positivity)
  subst s
  unfold gain at h
  have he := mul_right_cancel₀ (ne_of_gt (log_pos (by norm_num : (1:ℝ) < 3)))
    (sub_left_inj.mp h)
  exact ⟨rfl, by exact_mod_cast he⟩

theorem SlopeOptimal.sync {x y t s : ℕ} (hx : SlopeOptimal x) (hy : SlopeOptimal y)
    (h : shortcut^[t] x = shortcut^[s] y) :
    t = s ∧ oddSteps t x = oddSteps s y :=
  gain_eq_clocks (le_antisymm (hy.2 x t s hx.1 h) (hx.2 y s t hy.1 h.symm))

theorem SlopeOptimal.injective {x : ℕ} (hx : SlopeOptimal x) :
    Injective (fun r : ℕ => shortcut^[r] x) :=
  fun _ _ he => (hx.sync hx he).1

theorem SlopeOptimal.positive {x t : ℕ} (hx : SlopeOptimal x) (ht : 0 < t) :
    0 < gain x t := by
  have hb := hx.2 _ 0 t (shortcut_pos_iterate hx.1 t) rfl
  rw [gain_zero] at hb
  exact hb.lt_of_ne fun he => ht.ne (gain_eq_clocks ((gain_zero x).trans he)).1

theorem SlopeOptimal.odd {x : ℕ} (hx : SlopeOptimal x) : Odd x := by
  have hp := hx.positive (show 0 < 1 by decide)
  rw [Nat.odd_iff]
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · simp [gain, oddSteps, h] at hp
    linarith [log_pos (by norm_num : (1:ℝ) < 2)]
  exact h

end FormalDerivativeCollatz.Coupling
