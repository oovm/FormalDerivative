import FormalDerivativeCollatz.UniformBridge

/-! A fixed inverse step with one odd input sends every unit modulo three
to a unit again. Its affine error stays below one input unit under iteration. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 800000

structure UnitRelay (S q y z : ℕ) : Prop where
  unit : z%3 ≠ 0
  lower : 2^(S*q)*(y-1) ≤ 3^q*(z-1)
  upper : 3^q*z ≤ 2^(S*q)*y
  endpoint : ordinary^[(S+1)*q] z = y
  count : ordinaryOdds ((S+1)*q) z = q

theorem fixed_unit_relay :
    ∃ S : ℕ, ∀ y : ℕ, y%3 ≠ 0 → ∃ z : ℕ, UnitRelay S 1 y z := by
  obtain ⟨J,h⟩ := uniform_one_odd_bridge 1 1
  let S := J+1+2^J+3
  have hs : 2^J + 3*1 ≤ 2^S :=
    (show 2^J+3*1 ≤ S by unfold S; omega).trans (Nat.lt_pow_self (by decide : 1 < 2)).le
  refine ⟨S,fun y hy => ?_⟩
  have hJ : J < S := (Nat.lt_succ_self J).trans_le
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  obtain ⟨t,j,hj,he,hf,hc⟩ := h S hJ hs y hy
  have hjp : 0 < 2^j := by positivity
  have hpow := Nat.pow_le_pow_right (show 0 < 2 by decide) hj
  refine ⟨1+3^1*t,?_,?_,?_,?_,?_⟩
  · simp
  · rw [mul_one,pow_one,Nat.mul_sub,Nat.mul_one]
    omega
  · rw [mul_one,pow_one]
    omega
  · rwa [mul_one]
  · rwa [mul_one]

theorem iterated_unit_relay :
    ∃ S : ℕ, ∀ q y : ℕ, y%3 ≠ 0 → ∃ z : ℕ, UnitRelay S q y z := by
  obtain ⟨S,hS⟩ := fixed_unit_relay
  refine ⟨S,fun q y hy => ?_⟩
  induction q with
  | zero => exact ⟨y,hy,by simp,by simp,by simp,by simp [ordinaryOdds]⟩
  | succ q ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨w,hw⟩ := hS z hz.unit
    have hl := hw.lower
    have hu := hw.upper
    simp only [mul_one,pow_one] at hl hu
    refine ⟨w,hw.unit,?_,?_,?_,?_⟩
    · calc
        _ = 2^S*(2^(S*q)*(y-1)) := by rw [Nat.mul_succ,add_comm (S*q),pow_add,mul_assoc]
        _ ≤ 2^S*(3^q*(z-1)) := Nat.mul_le_mul_left _ hz.lower
        _ = 3^q*(2^S*(z-1)) := by ac_rfl
        _ ≤ 3^q*(3*(w-1)) := Nat.mul_le_mul_left _ hl
        _ = _ := by rw [pow_succ,mul_assoc]
    · calc
        _ = 3^q*(3*w) := by rw [pow_succ,mul_assoc]
        _ ≤ 3^q*(2^S*z) := Nat.mul_le_mul_left _ hu
        _ = 2^S*(3^q*z) := by ac_rfl
        _ ≤ 2^S*(2^(S*q)*y) := Nat.mul_le_mul_left _ hz.upper
        _ = _ := by rw [Nat.mul_succ,add_comm (S*q),pow_add,mul_assoc]
    · rw [mul_add,iterate_add_apply,hw.endpoint,hz.endpoint]
    · rw [mul_add,add_comm,ordinaryOdds_concat,hw.endpoint,hw.count,hz.count,add_comm]

end FormalDerivativeCollatz
