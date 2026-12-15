import FormalDerivativeCollatz.CoupledShadowWeight

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The weight pays only for odd inputs, regardless of the number,
location, or adjacency of the halvings. -/
theorem shadow_comparison {v c s : ℕ} (hc : 5 ≤ c)
    (hd : 3^oddSteps s v ∣ shortcut^[s] v+c) :
    25*(shortcut^[s] v+c)^2*8^oddSteps s v ≤ (v+5)^2*9^oddSteps s v*shadowWeight c := by
  induction s generalizing c with
  | zero => simpa [oddSteps] using shadow_origin hc v
  | succ s ih =>
    rw [oddSteps_succ,iterate_succ_apply'] at hd ⊢
    let y := shortcut^[s] v
    let r := oddSteps s v
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[s] v) with h|h
    · rw [h,add_zero] at hd ⊢
      have he : 2*(shortcut y+c) = y+2*c := by
        have hh := twice_shortcut y
        change y%2 = 0 at h
        rw [h,pow_zero,one_mul] at hh
        omega
      have hh := ih (c := 2*c) (by omega) (by rw [← show 2*(shortcut y+c) = shortcut^[s] v+2*c from he]; exact dvd_mul_of_dvd_right hd _)
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      calc
        _ = 25*(2*(shortcut y+c))^2*8^r := by ring
        _ = 25*(y+2*c)^2*8^r := by rw [he]
        _ ≤ (v+5)^2*9^r*shadowWeight (2*c) := hh
        _ ≤ (v+5)^2*9^r*(4*shadowWeight c) := Nat.mul_le_mul_left _ (shadow_even c)
        _ = _ := by ring
    · rw [h] at hd ⊢
      obtain ⟨d,hp,_,hd',he,hw⟩ := shadow_back hc h hd
      have hh := ih hp hd'
      rw [pow_succ 8,pow_succ 9]
      calc
        _ = 18*(25*(y+d)^2*8^r) := by
          change 25*(shortcut y+c)^2*(8^r*8) = _
          change 2*(shortcut y+c) = 3*(y+d) at he
          rw [show 25*(shortcut y+c)^2*(8^r*8) = 2*(25*(2*(shortcut y+c))^2*8^r) by ring,he]
          ring
        _ ≤ 18*((v+5)^2*9^r*shadowWeight d) := Nat.mul_le_mul_left _ hh
        _ = (v+5)^2*(9^r*9)*(2*shadowWeight d) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hw

theorem shadow_odd_budget {v c s R : ℕ} (hc : 5 ≤ c)
    (hd : 3^R ∣ shortcut^[s] v+c) (hr : oddSteps s v ≤ R) :
    25*(shortcut^[s] v+c)^2*8^R ≤ (v+5)^2*9^R*shadowWeight c := by
  have hh := shadow_comparison hc ((pow_dvd_pow 3 hr).trans hd)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [pow_add,pow_add,← mul_assoc,← mul_assoc,mul_right_comm _ (9^k)]
  exact Nat.mul_le_mul hh (Nat.pow_le_pow_left (by decide) _)

end FormalDerivativeCollatz.Coupling
