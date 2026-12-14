import FormalDerivativeCollatz.Shortcut

/-! Multiply a target by powers of two to enter any prescribed unit class
modulo a power of three, with an arbitrarily large quotient. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 900000

theorem ternary_turn (j : ℕ) :
    ∃ u : ℕ, u%3 = 1 ∧ 2^(2*3^j) = 1 + 3^(j+1)*u := by
  induction j with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ j ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨u + 3*(3^j*u^2 + (3^j)^2*u^3),by omega,?_⟩
    rw [show 2*3^(j+1) = 2*3^j*3 by ring,pow_mul,he]
    ring

private theorem lift_once {j y c h t : ℕ} (he : 2^h*y = c+3^(j+1)*t) :
    ∃ t' ≥ t, 2^(h+2*3^j)*y = c+3^(j+1)*t' ∧ t'%3 = (t+c)%3 := by
  obtain ⟨u,hu,hpow⟩ := ternary_turn j
  refine ⟨t + u*(c+3^(j+1)*t),by omega,?_,?_⟩
  · rw [pow_add,mul_right_comm,he,hpow]
    ring
  · have hp : (c+3^(j+1)*t)%3 = c%3 := by
      rw [pow_succ',mul_assoc,Nat.add_mul_mod_self_left]
    rw [Nat.add_mod t,Nat.mul_mod,hu,hp,one_mul,Nat.mod_mod,← Nat.add_mod]

private theorem hit_ternary_one {y c : ℕ} (hy : y%3 ≠ 0) (hc : c%3 ≠ 0) (B : ℕ) :
    ∃ h t : ℕ, B ≤ t ∧ 2^h*y = c+3*t := by
  let k := c+3*B
  have hp : k < 2^k*y := (Nat.lt_pow_self (by decide : 1 < 2)).trans_le
    (Nat.le_mul_of_pos_right _ (by omega))
  have hu : (2^k*y)%3 ≠ 0 := by
    intro e
    have h := (Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero e))
    rcases h with h|h
    · have := Nat.prime_three.dvd_of_dvd_pow h
      omega
    · exact hy (Nat.mod_eq_zero_of_dvd h)
  unfold k at hp hu
  by_cases he : (2^(c+3*B)*y)%3 = c%3
  · exact ⟨k,(2^k*y-c)/3,by unfold k; omega,by unfold k; omega⟩
  · have h₂ : 2^(k+1)*y = 2*(2^k*y) := by rw [pow_succ',mul_assoc]
    have he' : (2*(2^(c+3*B)*y))%3 = c%3 := by
      rw [Nat.mul_mod]
      rcases show (2^(c+3*B)*y)%3 = 1 ∨ (2^(c+3*B)*y)%3 = 2 by omega with h|h <;>
        rw [h] <;> omega
    refine ⟨k+1,(2^(k+1)*y-c)/3,?_,?_⟩ <;> rw [h₂] <;> unfold k <;> omega

theorem hit_ternary_target {y c : ℕ} (hy : y%3 ≠ 0) (hc : c%3 ≠ 0) (r B : ℕ) :
    ∃ h t : ℕ, B ≤ t ∧ 2^h*y = c+3^r*t := by
  suffices aux : ∀ j D : ℕ, ∃ h t : ℕ, D ≤ t ∧ 2^h*y = c+3^(j+1)*t by
    obtain ⟨h,t,ht,he⟩ := aux r B
    rw [pow_succ,mul_assoc] at he
    exact ⟨h,3*t,by omega,he⟩
  intro j
  induction j with
  | zero => exact hit_ternary_one hy hc
  | succ j ih =>
    intro D
    obtain ⟨h,t,ht,he⟩ := ih (3*D)
    obtain ⟨v,hv,hev,hv'⟩ := lift_once he
    obtain ⟨w,hw,hew,hw'⟩ := lift_once hev
    have finish (a b : ℕ) (hb : 3*D ≤ b) (hm : b%3 = 0)
        (hh : 2^a*y = c+3^(j+1)*b) :
        ∃ h t : ℕ, D ≤ t ∧ 2^h*y = c+3^(j+1+1)*t := by
      refine ⟨a,b/3,by omega,?_⟩
      rw [pow_succ 3 (j+1),mul_assoc,show 3*(b/3) = b by omega,hh]
    have hits : t%3 = 0 ∨ v%3 = 0 ∨ w%3 = 0 := by
      rw [Nat.add_mod] at hv' hw'
      rw [hw',hv']
      rcases show c%3 = 1 ∨ c%3 = 2 by omega with h|h <;> rw [h] <;>
        rcases show t%3 = 0 ∨ t%3 = 1 ∨ t%3 = 2 by omega with ht'|ht'|ht' <;>
        rw [ht'] <;> decide
    rcases hits with hm|hm|hm
    · exact finish h t ht hm he
    · exact finish _ v (by omega) hm hev
    · exact finish _ w (by omega) hm hew

end FormalDerivativeCollatz
