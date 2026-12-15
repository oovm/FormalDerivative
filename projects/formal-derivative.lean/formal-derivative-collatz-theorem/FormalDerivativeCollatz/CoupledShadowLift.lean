import FormalDerivativeCollatz.CoupledShadowExact

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Absolute value of the shortcut on negative integers. -/
def shadowNext (d : ℕ) : ℕ := if d%2 = 0 then d/2 else (3*d-1)/2

/-- Retain the actual initial companion instead of discarding it in the
comparison at the origin. Both the scale and the length are exact. -/
theorem shadow_lift_path {v s c : ℕ} (hc : 5 ≤ c)
    (hd : 3^oddSteps s v ∣ shortcut^[s] v+c) :
    ∃ d : ℕ, 5 ≤ d ∧ shadowNext^[s] d = c ∧
      2^s*(shortcut^[s] v+c) = 3^oddSteps s v*(v+d) ∧
      8^oddSteps s v*shadowWeight d ≤ 4^s*shadowWeight c := by
  induction s generalizing c with
  | zero => exact ⟨c,hc,rfl,by simp [oddSteps],by simp [oddSteps]⟩
  | succ s ih =>
    rw [oddSteps_succ,iterate_succ_apply'] at hd ⊢
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[s] v) with h|h
    · rw [h,add_zero] at hd ⊢
      have he : 2*(shortcut (shortcut^[s] v)+c) = shortcut^[s] v+2*c := by
        have hh := twice_shortcut (shortcut^[s] v)
        rw [h,pow_zero,one_mul] at hh
        omega
      obtain ⟨d,hp,ht,ha,hw⟩ := ih (c := 2*c) (by omega)
        (by rw [← he]; exact dvd_mul_of_dvd_right hd _)
      refine ⟨d,hp,?_,?_,?_⟩
      · rw [iterate_succ_apply',ht]; simp [shadowNext]
      · rw [pow_succ,mul_assoc,he,ha]
      · rw [pow_succ 4,mul_assoc]
        exact hw.trans (Nat.mul_le_mul_left _ (shadow_even c))
    · rw [h] at hd ⊢
      obtain ⟨e,hp,hc',hd',he,hw⟩ := shadow_back hc h hd
      obtain ⟨d,hp',ht,ha,hw'⟩ := ih hp hd'
      refine ⟨d,hp',?_,?_,?_⟩
      · rw [iterate_succ_apply',ht]
        unfold shadowNext
        split <;> omega
      · rw [pow_succ 2,mul_assoc,he,mul_left_comm,ha,pow_succ' 3,mul_assoc]
      · rw [pow_succ' 8,pow_succ' 4,mul_assoc,mul_assoc]
        calc
          _ ≤ 8*(4^s*shadowWeight e) := Nat.mul_le_mul_left _ hw'
          _ = 4*(4^s*(2*shadowWeight e)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw)

end FormalDerivativeCollatz.Coupling
