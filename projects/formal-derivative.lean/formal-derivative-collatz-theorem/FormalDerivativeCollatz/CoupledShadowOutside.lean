import FormalDerivativeCollatz.CoupledShadowTwo

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A companion with a first aligned meeting at t must stay outside the
whole cycle up to that time, including the j steps before alignment begins. -/
theorem shadow_before {d j t : ℕ} (ht : 0 < t)
    (he : shadowNext^[t+j] d = shadowNext^[t] 5)
    (hm : ∀ i < t, shadowNext^[i+j] d ≠ shadowNext^[i] 5)
    (a : ℕ) (ha : a < t+j) : 5 ≤ shadowNext^[a] d ∧ ¬ InFive (shadowNext^[a] d) := by
  have hf : InFive (shadowNext^[t+j] d) := by rw [he]; exact five_iterate (Or.inl rfl) _
  constructor
  · apply five_floor (t := t+j-a)
    rw [← iterate_add_apply,Nat.sub_add_cancel ha.le]
    exact hf
  intro hc
  let i := a-j
  have hi : i < t := by unfold i; omega
  have h₁ : InFive (shadowNext^[i+j] d) := by
    have hh := five_iterate hc (i+j-a)
    rw [← iterate_add_apply,Nat.sub_add_cancel (by unfold i; omega : a ≤ i+j)] at hh
    exact hh
  apply hm i hi
  apply five_cancel (t := t-i) h₁ (five_iterate (Or.inl rfl) i)
  rw [← iterate_add_apply,← iterate_add_apply,show t-i+(i+j) = t+j by omega,
    Nat.sub_add_cancel hi.le,he]

theorem shadow_outside_growth {w d s : ℕ} (hd : 0 < d) (hh : 2^s ∣ w+d)
    (hf : ∀ i < s, 5 ≤ shadowNext^[i] d ∧ ¬ InFive (shadowNext^[i] d)) :
    26^oddSteps s w*d ≤ 9^oddSteps s w*2^s*shadowNext^[s] d := by
  induction s with
  | zero => simp [oddSteps]
  | succ s ih =>
    have hb := ih ((pow_dvd_pow _ (by omega : s ≤ s+1)).trans hh)
      (fun i hi => hf i (by omega))
    obtain ⟨_,hm⟩ := shadow_sum_tail hd hh s (by omega)
    rw [Nat.add_sub_cancel_left,pow_one] at hm
    obtain ⟨hp,hc⟩ := hf s (by omega)
    unfold InFive at hc
    rw [iterate_succ_apply',oddSteps_succ,pow_succ 2 s]
    let y := shadowNext^[s] d
    change 5 ≤ y at hp
    change ¬ (y = 5 ∨ y = 7 ∨ y = 10) at hc
    change 2 ∣ shortcut^[s] w+y at hm
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[s] w) with h|h
    · have he : 2*shadowNext y = y := by unfold shadowNext; split <;> omega
      rw [h,add_zero,mul_assoc (9^oddSteps s w),mul_assoc (2^s),he,← mul_assoc]
      exact hb
    · have he : 26*y ≤ 9*(2*shadowNext y) := by unfold shadowNext; split <;> omega
      rw [h,pow_succ' 26,pow_succ' 9,mul_assoc 26]
      calc
        _ ≤ 26*(9^oddSteps s w*2^s*y) := Nat.mul_le_mul_left _ hb
        _ = 9^oddSteps s w*2^s*(26*y) := by ring
        _ ≤ 9^oddSteps s w*2^s*(9*(2*shadowNext y)) := Nat.mul_le_mul_left _ he
        _ = _ := by ring

end FormalDerivativeCollatz.Coupling
