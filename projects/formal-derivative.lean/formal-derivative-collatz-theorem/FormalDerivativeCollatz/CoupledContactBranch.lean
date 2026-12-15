import FormalDerivativeCollatz.CoupledContactDelay

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The last inverse step deliberately leaves the units modulo three.
    The previous target is recovered in seven shortcut steps. -/
theorem three_hit_tree (h q : ℕ) :
    ∃ W : Finset ℕ, W.card = 2^q ∧ ∀ w ∈ W, 3 ∣ w ∧ 0 < w ∧
      2^(7*(q+1))*(2^h-1) ≤ 3^(q+1)*(w-1) ∧
      3^(q+1)*w ≤ 2^(7*(q+1))*2^h ∧ ByTick w (7+8*q+h) := by
  have hu : (2^h:ℕ)%3 ≠ 0 := by
    intro he
    have ht := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero he)
    omega
  obtain ⟨s,hc,hs⟩ := binary_unit_relays hu q
  choose! f hd hl hr he using fun z hz => inverse_multiple_three (hs z hz).unit
  have hi : Set.InjOn f (↑s : Set ℕ) := by
    intro z hz y hy hh
    exact (he z hz).symm.trans ((congrArg (shortcut^[7]) hh).trans (he y hy))
  refine ⟨s.image f,(card_image_of_injOn hi).trans hc,?_⟩
  intro w hw
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  have hn := hs z hz
  have hp : 0 < f z := by
    by_contra! h
    have ht := he z hz
    rw [show f z = 0 by omega] at ht
    have ha : shortcut^[7] 0 = 0 := rfl
    have := hn.unit
    omega
  refine ⟨hd z hz,hp,?_,?_,?_⟩
  · calc
      _ = 2^7*(2^(7*q)*(2^h-1)) := by rw [Nat.mul_succ,add_comm (7*q),pow_add,mul_assoc]
      _ ≤ 2^7*(3^q*(z-1)) := Nat.mul_le_mul_left _ hn.lower
      _ = 3^q*(2^7*(z-1)) := by ac_rfl
      _ ≤ 3^q*(3*(f z-1)) := Nat.mul_le_mul_left _ (hl z hz)
      _ = _ := by rw [pow_succ,mul_assoc]
  · calc
      _ = 3^q*(3*f z) := by rw [pow_succ,mul_assoc]
      _ ≤ 3^q*(2^7*z) := Nat.mul_le_mul_left _ (hr z hz)
      _ = 2^7*(3^q*z) := by ac_rfl
      _ ≤ 2^7*(2^(7*q)*2^h) := Nat.mul_le_mul_left _ hn.upper
      _ = _ := by rw [Nat.mul_succ,add_comm (7*q),pow_add,mul_assoc]
  · have ht : ordinary^[8*q+h] z = 1 := by
      rw [add_comm,iterate_add_apply,show ordinary^[8*q] z = 2^h from hn.endpoint]
      simpa using ordinary_even_run h 1
    obtain ⟨j,hj,hj'⟩ := ordinary_implies_byTick ht
    exact ⟨j+7,by omega,by rw [iterate_add_apply,he z hz,hj']⟩

end FormalDerivativeCollatz.Coupling
