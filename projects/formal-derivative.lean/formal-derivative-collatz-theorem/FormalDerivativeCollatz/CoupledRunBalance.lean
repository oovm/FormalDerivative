import FormalDerivativeCollatz.CoupledRunThreshold
import FormalDerivativeCollatz.SourceParameters

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Choose the first odd length which pays for all b halvings. -/
theorem run_balance {b : ℕ} (hb : 0 < b) :
    ∃ m : ℕ, b ≤ m ∧ 2^(m+b) ≤ 3^m ∧ 2*3^m < 3*2^(m+b) := by
  obtain ⟨d,hlo,hhi⟩ := source_power_bracket hb
  refine ⟨d+1,?_,hhi,?_⟩
  · have h : 2^(d+1+b) ≤ 2^(2*(d+1)) := by
      rw [pow_mul]
      exact hhi.trans (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
    omega
  · rw [show d+1+b = d+b+1 by omega,pow_succ 2,pow_succ 3]
    omega

theorem balanced_run_endpoint {m b u z : ℕ} (hu : 0 < u)
    (hd : 2^m ∣ u+1) (he : shortcut^[m] u = 2^b*z)
    (hl : 2^(m+b) ≤ 3^m) (hr : 2*3^m < 3*2^(m+b)) :
    u ≤ z ∧ z+1 < 2*(u+1) := by
  obtain ⟨w,hw⟩ := hd
  have hw' : 0 < w := Nat.pos_of_ne_zero (by intro h; simp [h] at hw)
  have hp := odd_shift_run hw
  rw [he] at hp
  have ha := Nat.mul_le_mul_right w hl
  have hb := Nat.mul_lt_mul_of_pos_right hr hw'
  rw [pow_add,mul_comm (2^m),mul_assoc,← hw,← hp] at ha
  rw [pow_add,mul_comm (2^m),mul_assoc 3,mul_assoc 2,mul_assoc (2^b),← hw,← hp] at hb
  have hc := Nat.le_mul_of_pos_right (2^b) (show 1 ≤ u by omega)
  have hh : 0 < 2^b := by positivity
  rw [mul_add,mul_one] at ha
  rw [mul_add (2^b),mul_one] at hb
  constructor
  · exact Nat.le_of_mul_le_mul_left (show 2^b*u ≤ 2^b*z by omega) hh
  · refine Nat.lt_of_mul_lt_mul_left (show 2^b*(z+1) < 2^b*(2*(u+1)) from ?_)
    rw [mul_left_comm (2^b) 2,mul_add (2^b),mul_one,mul_add (2^b),mul_one]
    omega

theorem run_floor {m b u z : ℕ} (hd : 2^m ∣ u+1) (he : shortcut^[m] u = 2^b*z)
    (hz : u ≤ z) (i : ℕ) (hi : i ≤ m+b) : u ≤ shortcut^[i] u := by
  by_cases h : i ≤ m
  · have hs := odd_shift_prefix hd h
    have hle := Nat.mul_le_mul_right (u+1) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) i)
    rw [← hs] at hle
    have := Nat.le_of_mul_le_mul_left hle (by positivity)
    omega
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (show j ≤ b by omega)
    rw [add_comm m,iterate_add_apply,he,hq,pow_add,mul_assoc,shortcut_even_run]
    exact hz.trans (Nat.le_mul_of_pos_left _ (by positivity))

end FormalDerivativeCollatz.Coupling
