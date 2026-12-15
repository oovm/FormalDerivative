import FormalDerivativeCollatz.CoupledContactForcing
import FormalDerivativeCollatz.BinaryUnitRelay

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem ordinary_implies_byTick {x D : ℕ} (he : ordinary^[D] x = 1) : ByTick x D := by
  classical
  have hh : ∃ j : ℕ, ordinary^[j] x = 1 := ⟨D,he⟩
  have hm := Nat.find_min' hh he
  obtain ⟨k,hk,_,h,_⟩ := ordinary_first_hit_counts (Nat.find_spec hh) (fun j hj => Nat.find_min hh hj)
  exact ⟨k,by omega,h⟩

/-- All even endpoints of this family have a common certified deadline.
    Their odd left neighbors are the inputs whose behavior is still unknown. -/
theorem adjacent_hit_tree (A h q : ℕ) :
    ∃ S : Finset ℕ, S.card = 2^q ∧ ∀ u ∈ S, ∃ w : ℕ,
      0 < w ∧ u+1 = 2^A*w ∧ 2^(7*q)*(2^h-1) ≤ 3^q*(w-1) ∧
      3^q*w ≤ 2^(7*q)*2^h ∧ ByTick (u+1) (A+8*q+h) ∧
      shortcut^[A] u + 1 = 3^A*w := by
  have hu : (2^h:ℕ)%3 ≠ 0 := by
    intro he
    have ht := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero he)
    omega
  obtain ⟨s,hc,hs⟩ := binary_unit_relays hu q
  let f := fun w : ℕ => 2^A*w-1
  have hp (w : ℕ) (hw : w ∈ s) : 0 < w := by
    have := (hs w hw).unit
    omega
  have hf (w : ℕ) (hw : w ∈ s) : f w+1 = 2^A*w := by
    have := hp w hw
    exact Nat.sub_add_cancel (show 0 < 2^A*w by positivity)
  have hi : Set.InjOn f (↑s : Set ℕ) := by
    intro u h₁ v h₂ he
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos A)
      (by rw [← hf u h₁,← hf v h₂,he])
  refine ⟨s.image f,(card_image_of_injOn hi).trans hc,?_⟩
  intro u hu'
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu'
  have hc' := hs w hw
  refine ⟨w,hp w hw,hf w hw,hc'.lower,hc'.upper,?_,(shifted_odd_run A (hf w hw)).1⟩
  apply ordinary_implies_byTick
  have he : ordinary^[8*q] w = 2^h := hc'.endpoint
  rw [hf w hw,show A+8*q+h = h+(8*q+A) by omega,iterate_add_apply,
    iterate_add_apply,ordinary_even_run,he]
  simpa using ordinary_even_run h 1

theorem left_early_floor {u A w j : ℕ} (hu : u+1 = 2^A*w) (hj : A ≤ j) :
    3^A*w-1 ≤ 2^(j-A)*shortcut^[j] u := by
  have he := (shifted_odd_run A hu).1
  rw [← he,Nat.add_sub_cancel]
  have hb := side_envelope (shortcut^[A] u) (j-A)
  rw [← iterate_add_apply,Nat.sub_add_cancel hj] at hb
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans hb

end FormalDerivativeCollatz.Coupling
