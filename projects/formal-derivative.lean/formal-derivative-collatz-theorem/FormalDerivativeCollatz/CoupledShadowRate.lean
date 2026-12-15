import FormalDerivativeCollatz.CoupledShadowOutside

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The main word 110 repeated has at least two odd inputs per three
steps, including incomplete final turns. -/
theorem shadow_rate {n k t : ℕ} (hd : 8^k ∣ n+5) (ht : t ≤ 3*k) :
    2*t ≤ 3*oddSteps t n := by
  let q := t/3
  obtain ⟨hs,hh,_,ho⟩ := shadow_turns hd q (by unfold q; omega)
  by_cases h : t = 3*q
  · rw [h,ho]; omega
  have hp : 8 ∣ 8^(k-q) := dvd_pow_self _ (by unfold q at *; omega)
  obtain ⟨ha,hb,_⟩ := shadow_triple hs (hp.trans hh)
  rcases (show t = 3*q+1 ∨ t = 3*q+2 by unfold q at *; omega) with he|he
  · rw [he,oddSteps_succ,ha,ho]; omega
  · rw [he,oddSteps_succ,oddSteps_succ,ha,hb,ho]; omega

theorem shadow_log_bound {r t j : ℕ} (hr : 2*t ≤ 3*r)
    (h : 26^r ≤ 9^r*2^(t+j+1)) : t < 51*(j+1) := by
  have ratio (a b : ℕ) (hab : a ≤ b) : 26^a*9^b ≤ 9^a*26^b := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add,pow_add,← mul_assoc,← mul_assoc,mul_comm (9^a) (26^a)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have hj : 676^t ≤ 648^t*2^(3*(j+1)) := by
    have ha := Nat.pow_le_pow_left h 3
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm r 3] at ha
    have hb := (ratio _ _ hr).trans (Nat.mul_le_mul_left _ ha)
    rw [mul_left_comm (9^(2*t))] at hb
    have hg := Nat.le_of_mul_le_mul_right
      (show 26^(2*t)*9^(3*r) ≤ (9^(2*t)*(2^(t+j+1))^3)*9^(3*r) by
        exact hb.trans_eq (mul_comm _ _)) (by positivity)
    rw [show (676:ℕ) = 26^2 by decide,show (648:ℕ) = 9^2*2^3 by decide,mul_pow,
      ← pow_mul,← pow_mul,← pow_mul,mul_assoc,← pow_add,
      show 3*t+3*(j+1) = (t+j+1)*3 by omega,pow_mul (2:ℕ) (t+j+1)]
    exact hg
  by_contra! hh
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show 17*(3*(j+1)) ≤ t by omega)
  have hp := Nat.pow_lt_pow_left (by decide : (648:ℕ)^17*2 < 676^17)
    (by omega : 3*(j+1) ≠ 0)
  rw [mul_pow,← pow_mul,← pow_mul] at hp
  rw [hl,pow_add,pow_add,mul_right_comm _ (648^l)] at hj
  exact hj.not_gt (Nat.mul_lt_mul_of_lt_of_le hp (Nat.pow_le_pow_left (by decide) _) (by positivity))

end FormalDerivativeCollatz.Coupling
