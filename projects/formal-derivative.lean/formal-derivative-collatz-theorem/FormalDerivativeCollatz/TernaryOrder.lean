import FormalDerivativeCollatz.TernaryTarget
import FormalDerivativeCollatz.Realization

/-! Exact ternary order of two. A full turn advances the next
ternary digit by one; no shorter period is lost in the lift. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem ternary_turn_multiple (r t : ℕ) :
    ∃ v : ℕ, 2^((2*3^r)*t) = 1 + 3^(r+1)*v ∧ v%3 = t%3 := by
  obtain ⟨u,hu,he⟩ := ternary_turn r
  induction t with
  | zero => exact ⟨0,by simp,rfl⟩
  | succ t ih =>
    obtain ⟨v,hv,hm⟩ := ih
    refine ⟨v+u+3^(r+1)*v*u,?_,?_⟩
    · rw [Nat.mul_succ,pow_add,hv,he]; ring
    · rw [pow_succ' 3,mul_assoc 3,mul_assoc 3]
      omega

theorem ternary_order_two (r d : ℕ) :
    2^d ≡ 1 [MOD 3^(r+1)] ↔ 2*3^r ∣ d := by
  constructor
  · induction r with
    | zero =>
      intro hd
      have he : 2^(2*(d/2)) ≡ 1 [MOD 3] := by
        rw [pow_mul]
        simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow (d/2)
      rw [pow_zero,mul_one]
      by_contra hn
      rw [show d = 2*(d/2)+1 by omega,pow_succ 2 (2*(d/2)),pow_one] at hd
      have hf : 2 ≡ 1 [MOD 3] := by simpa using (he.mul_right 2).symm.trans hd
      exact (by decide : ¬ 2 ≡ 1 [MOD 3]) hf
    | succ r ih =>
      intro hd
      have hl := ih (hd.of_dvd (pow_dvd_pow 3 (by omega)))
      obtain ⟨t,ht⟩ := hl
      obtain ⟨v,hv,hm⟩ := ternary_turn_multiple r t
      rw [ht,hv,pow_succ 3 (r+1)] at hd
      have he : 3^(r+1)*v ≡ 3^(r+1)*0 [MOD 3^(r+1)*3] :=
        Nat.ModEq.add_left_cancel' 1 (by simpa using hd)
      have hz : v ≡ 0 [MOD 3] :=
        (Nat.ModEq.mul_left_cancel_iff' (by positivity : (3:ℕ)^(r+1) ≠ 0)).mp he
      have hzero : v%3 = 0 := hz
      obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero (by omega : t%3 = 0)
      exact ⟨k,by rw [ht,hk,pow_succ]; ring⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨v,hv,_⟩ := ternary_turn_multiple r t
    rw [hv,Nat.ModEq,Nat.add_mul_mod_self_left]

theorem ternary_power_gap (r b d : ℕ) :
    2^(b+d) ≡ 2^b [MOD 3^(r+1)] ↔ 2*3^r ∣ d := by
  rw [pow_add 2 b d,← ternary_order_two]
  constructor
  · intro h
    apply modEq_of_mul_left_cancel ((coprime_two_pow_three b).pow_right (r+1))
    simpa using h
  · intro h
    simpa using h.mul_left (2^b)

end FormalDerivativeCollatz
