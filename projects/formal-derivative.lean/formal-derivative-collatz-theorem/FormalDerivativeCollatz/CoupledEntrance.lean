import FormalDerivativeCollatz.CoupledSeparatedFamily

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- An odd predecessor is unique. Any competing entrance from the even
    predecessor has to use a second even step immediately before it. -/
theorem split_entrance {x v s : ℕ} (hx : x%2 = 1)
    (he : shortcut^[s+2] v = shortcut x) :
    shortcut^[s+1] v = x ∨ shortcut^[s] v = 4*shortcut x := by
  rw [iterate_succ_apply'] at he
  have ht : 2*shortcut x = 3*x+1 := by rw [twice_shortcut,hx]; simp
  have h₁ := twice_shortcut (shortcut^[s+1] v)
  rw [he] at h₁
  rcases Nat.mod_two_eq_zero_or_one (shortcut^[s+1] v) with h|h
  · right
    rw [h,pow_zero,one_mul] at h₁
    have h₂ := twice_shortcut (shortcut^[s] v)
    rw [iterate_succ_apply'] at h₁
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[s] v) with h'|h' <;>
      rw [h'] at h₂ <;> norm_num at h₂ <;> omega
  · left
    rw [h,pow_one] at h₁
    omega

theorem offset_min (s v : ℕ) :
    3^oddSteps s v ≤ fineOffset s v + 2^oddSteps s v := by
  induction s with
  | zero => simp [oddSteps,fineOffset]
  | succ s ih =>
    have ho : oddSteps s v ≤ s := by
      clear ih
      induction s with
      | zero => rfl
      | succ i hi => rw [oddSteps_succ]; omega
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) ho
    rw [oddSteps_succ,fineOffset]
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[s] v) with h|h
    · simpa [h] using ih
    · rw [h,pow_one,pow_succ 3 (oddSteps s v),pow_succ 2 (oddSteps s v),mul_one]
      omega

theorem terminal_two_even {v t y : ℕ} (he : shortcut^[t] v = 4*y) :
    shortcut^[t+2] v = y ∧ oddSteps (t+2) v = oddSteps t v ∧
      fineOffset (t+2) v = fineOffset t v := by
  have h₁ : shortcut^[t+1] v = 2*y := by rw [iterate_succ_apply',he,shortcut]; split <;> omega
  have h₂ : shortcut^[t+2] v = y := by rw [iterate_succ_apply',h₁]; simp [shortcut]
  have h₃ : shortcut^[t+1] v % 2 = 0 := by omega
  have h₄ : shortcut^[t] v % 2 = 0 := by omega
  refine ⟨h₂,?_,?_⟩
  · rw [oddSteps_succ,oddSteps_succ,h₃,h₄]; simp
  · rw [fineOffset,fineOffset,h₃,h₄]; simp

end FormalDerivativeCollatz.Coupling
