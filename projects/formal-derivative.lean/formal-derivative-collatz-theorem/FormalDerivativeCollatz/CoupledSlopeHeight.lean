import FormalDerivativeCollatz.CoupledSlopeMargins

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The shifted input pays for the entire initial odd block. -/
theorem pure_odd_height {v s : ℕ} (ho : oddSteps s v = s) :
    shortcut^[s] v + 1 ≤ (v+1)^2 := by
  have he := odd_arrival_scale ho rfl
  have hd : 2^s ∣ v+1 := by
    apply ((show Nat.Coprime 2 3 by decide).pow_left s |>.pow_right s).dvd_of_dvd_mul_left
    exact ⟨_, he.symm⟩
  have hh := Nat.le_of_dvd (by omega : 0 < v+1) hd
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos s)
  rw [he]
  calc
    _ ≤ (2*2)^s*(v+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) s)
    _ = 2^s*(2^s*(v+1)) := by rw [mul_pow, mul_assoc]
    _ ≤ 2^s*((v+1)^2) := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh)

/-- Stop before the first even input or at the end of the path. -/
theorem initial_odd_or_even (v s : ℕ) :
    oddSteps s v = s ∨ ∃ j b : ℕ, s = j+1+b ∧ oddSteps j v = j ∧
      shortcut^[j] v % 2 = 0 := by
  induction s with
  | zero => exact .inl rfl
  | succ s ih =>
    rcases ih with h|⟨j, b, hb, ho, he⟩
    · rcases Nat.mod_two_eq_zero_or_one (shortcut^[s] v) with he|he
      · exact .inr ⟨s, 0, rfl, h, he⟩
      exact .inl (by rw [oddSteps_succ, h, he])
    exact .inr ⟨j, b+1, by omega, ho, he⟩

/-- Uniform height bound with R even inputs and arbitrarily many odd
inputs. It uses only integer arithmetic, with no escape assumption. -/
theorem sparse_even_height {v s R : ℕ} (hr : s ≤ oddSteps s v + R) :
    shortcut^[s] v + 1 ≤ (v+1)^(2^(R+1)) := by
  induction R generalizing v s with
  | zero =>
    have hl : oddSteps s v ≤ s := by
      clear hr
      induction s with
      | zero => rfl
      | succ s ih => rw [oddSteps_succ]; omega
    simpa using pure_odd_height (show oddSteps s v = s by omega)
  | succ R ih =>
    rcases initial_odd_or_even v s with h|⟨j, b, rfl, ho, he⟩
    · apply (pure_odd_height h).trans
      exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 1 ≤ R+1+1 by omega))
    rw [oddSteps_concat, oddSteps_succ, he, ho] at hr
    rw [add_comm (j+1), iterate_add_apply]
    have hu : shortcut^[j+1] v + 1 ≤ (v+1)^2 := by
      apply le_trans _ (pure_odd_height ho)
      rw [iterate_succ_apply', shortcut]
      simp only [he, ↓reduceIte]
      omega
    refine (ih (v := shortcut^[j+1] v) (s := b) (by omega)).trans ?_
    rw [pow_succ' 2 (R+1), pow_mul]
    exact Nat.pow_le_pow_left hu _

end FormalDerivativeCollatz.Coupling
