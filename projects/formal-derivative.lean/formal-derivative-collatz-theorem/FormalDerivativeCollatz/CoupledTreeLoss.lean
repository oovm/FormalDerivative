import FormalDerivativeCollatz.CoupledTreeCopy

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- A copied branch ends at the main target after k additional
halvings, reaching its even predecessor one step earlier. -/
theorem copied_fork_arrival {x t v k : ℕ} (ho : shortcut^[t] x % 2 = 1)
    (hw : inputWord (t+1) v = inputWord (t+1) x)
    (he : shortcut^[t+1] v = 2^(k+1) * shortcut^[t+1] x) :
    shortcut^[t+1+k] v = 3*shortcut^[t] x+1 ∧
    oddSteps (t+1+k) v = oddSteps t x + 1 ∧
    gain v (t+1+k) = gain x (t+1) - k * log 2 := by
  have hh := twice_shortcut (shortcut^[t] x)
  rw [ho, pow_one, ← iterate_succ_apply' shortcut t] at hh
  rw [pow_succ, mul_assoc, hh] at he
  have hr : oddSteps (t+1+k) v = oddSteps (t+1) x := by
    rw [oddSteps_concat, he, oddSteps_even_run, add_zero, word_count_eq hw]
  refine ⟨?_, by rw [hr, oddSteps_succ, ho], ?_⟩
  · rw [add_comm (t+1), iterate_add_apply, he, shortcut_even_run]
  unfold gain
  rw [hr, Nat.cast_add (t+1) k]
  ring

/-- The price of complete copying exceeds the gain even of an empty
path on the even side. This is independent of the size of x. -/
theorem copied_fork_loss {x t v k : ℕ} (hx : 0 < x) (ho : shortcut^[t] x % 2 = 1)
    (hw : inputWord (t+1) v = inputWord (t+1) x)
    (he : shortcut^[t+1] v = 2^(k+1) * shortcut^[t+1] x) :
    2*3^oddSteps t x ∣ k+1 ∧ gain v (t+1+k) < 0 ∧
      gain v (t+1+k) < bestGain (3*shortcut^[t] x+1) := by
  have hr : oddSteps (t+1) x = oddSteps t x + 1 := by rw [oddSteps_succ, ho]
  have hd := (same_word_power_iff hx hr (Nat.succ_pos k)).mp ⟨v, hw, he⟩
  have hk := Nat.le_of_dvd (Nat.succ_pos k) hd
  have h₁ : oddSteps t x ≤ t := by
    suffices ∀ m, oddSteps m x ≤ m from this t
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [oddSteps_succ]; omega
  have h₂ : oddSteps t x < 3^oddSteps t x := Nat.lt_pow_self (by decide)
  have hh : 3^(oddSteps t x + 1) < 2^(t+1+k) := by
    have hl : 2*(oddSteps t x+1) ≤ t+1+k := by omega
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) hl)
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (Nat.succ_ne_zero _)
  have hg : gain v (t+1+k) < 0 := by
    rw [← gain_zero x, lt_iff_not_ge, gain_le_iff_products, (copied_fork_arrival ho hw he).2.1]
    simpa [oddSteps] using hh
  have hb := (bestGain_spec (Nat.succ_pos (3*shortcut^[t] x))).2 _ 0 (Nat.succ_pos _) rfl
  rw [gain_zero] at hb
  exact ⟨hd, hg, hg.trans_le hb⟩

end FormalDerivativeCollatz.Coupling
