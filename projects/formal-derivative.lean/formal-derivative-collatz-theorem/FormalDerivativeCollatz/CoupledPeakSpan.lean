import FormalDerivativeCollatz.CoupledPeakFirst

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A common time and count, with location loss less than one target unit. -/
structure TimedSpan (s q y w : ℕ) : Prop where
  lower : 2^s*(y-1) ≤ 3^q*(w-1)
  upper : 3^q*w ≤ 2^s*y
  endpoint : ordinary^[s+q] w = y
  count : ordinaryOdds (s+q) w = q

theorem TimedSpan.comp {s q y z a b w : ℕ} (h : TimedSpan s q y z)
    (g : TimedSpan a b z w) : TimedSpan (a+s) (b+q) y w := by
  constructor
  · calc
      _ = 2^a*(2^s*(y-1)) := by rw [pow_add,mul_assoc]
      _ ≤ 2^a*(3^q*(z-1)) := Nat.mul_le_mul_left _ h.lower
      _ = 3^q*(2^a*(z-1)) := by ac_rfl
      _ ≤ 3^q*(3^b*(w-1)) := Nat.mul_le_mul_left _ g.lower
      _ = _ := by rw [add_comm b,pow_add,mul_assoc]
  · calc
      _ = 3^q*(3^b*w) := by rw [add_comm b,pow_add,mul_assoc]
      _ ≤ 3^q*(2^a*z) := Nat.mul_le_mul_left _ g.upper
      _ = 2^a*(3^q*z) := by ac_rfl
      _ ≤ 2^a*(2^s*y) := Nat.mul_le_mul_left _ h.upper
      _ = _ := by rw [pow_add,mul_assoc]
  · rw [show a+s+(b+q) = s+q+(a+b) by omega,iterate_add_apply,g.endpoint,h.endpoint]
  · rw [show a+s+(b+q) = a+b+(s+q) by omega,ordinaryOdds_concat,g.endpoint,g.count,h.count]

theorem six_step_unit {y : ℕ} (hy : y%3 ≠ 0) :
    ∃ w : ℕ, w%3 ≠ 0 ∧ TimedSpan 6 1 y w := by
  have hm : y%9 = 1 ∨ y%9 = 2 ∨ y%9 = 4 ∨ y%9 = 5 ∨ y%9 = 7 ∨ y%9 = 8 := by omega
  obtain ⟨j,w,hj,hw,he⟩ : ∃ j w : ℕ, j ≤ 4 ∧ w%3 ≠ 0 ∧ 2^6*y = 2^j+3*w := by
    rcases hm with hm|hm|hm|hm|hm|hm
    · exact ⟨4,(64*y-16)/3,by omega⟩
    · exact ⟨3,(64*y-8)/3,by omega⟩
    · exact ⟨4,(64*y-16)/3,by omega⟩
    · exact ⟨3,(64*y-8)/3,by omega⟩
    · exact ⟨2,(64*y-4)/3,by omega⟩
    · exact ⟨1,(64*y-2)/3,by omega⟩
  obtain ⟨ht,hc⟩ := one_odd_bridge (by omega : j < 6) he
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hp : 0 < (2:ℕ)^j := by positivity
  have hwpos : 0 < w := by omega
  have hypos : 0 < y := by omega
  refine ⟨w,hw,?_,?_,ht,hc⟩ <;> simp only [pow_one,Nat.mul_sub,Nat.mul_one] <;> omega

theorem six_step_chain {y : ℕ} (hy : y%3 ≠ 0) (r : ℕ) :
    ∃ w : ℕ, w%3 ≠ 0 ∧ TimedSpan (6*r) r y w := by
  induction r with
  | zero => exact ⟨y,hy,by simp,by simp,by simp,by simp [ordinaryOdds]⟩
  | succ r ih =>
    obtain ⟨z,hz,h⟩ := ih
    obtain ⟨w,hw,g⟩ := six_step_unit hz
    refine ⟨w,hw,?_⟩
    simpa only [Nat.mul_succ,add_comm 6,add_comm 1] using h.comp g

end FormalDerivativeCollatz.Coupling
