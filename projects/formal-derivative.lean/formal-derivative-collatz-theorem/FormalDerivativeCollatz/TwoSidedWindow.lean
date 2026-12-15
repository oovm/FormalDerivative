import FormalDerivativeCollatz.ArrivalStrip
import FormalDerivativeCollatz.VisitCount

/-! The past supplies a ternary residue; the future supplies a binary
residue of the same integer. Neither independence nor a height cap is needed. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

def WindowPass (p q y : ℕ) : Prop :=
  (∃ w ∈ arrivalWords (40*p) (25*p), 2^w.sum*y ≡ weight w [MOD 3^(25*p)]) ∧
    25*q ≤ oddSteps (40*q) y

theorem two_sided_window_count {s : Finset ℕ} {b p q : ℕ}
    (hs : s ⊆ Ico b (b+2^(40*q)*3^(25*p))) (hp : ∀ y ∈ s, WindowPass p q y) :
    s.card * 2^(25*p) ≤ 31^(8*q) * 3^(40*p) := by
  have hw (y : ℕ) (hy : y ∈ s) := (hp y hy).1
  choose! w hm he using hw
  let f := fun y : ℕ => y % 2^(40*q)
  have hlow : (s.image f).card ≤ 31^(8*q) := by
    apply many_odd_card
    · intro z hz
      obtain ⟨y,_,rfl⟩ := mem_image.mp hz
      apply mem_range.mpr
      have ht : (32:ℕ)^(8*q) = 2^(40*q) := by
        rw [show (32:ℕ) = 2^5 by decide,← pow_mul]; congr 1; omega
      rw [ht]
      exact Nat.mod_lt _ (by positivity)
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      have hh := (shortcut_lift (40*q) (f y) (y / 2^(40*q))).1
      unfold f at hh ⊢
      rw [Nat.mod_add_div] at hh
      rw [show 5*(8*q) = 40*q by omega,← hh]
      exact le_trans (by omega : 3*(8*q) ≤ 25*q) (hp y hy).2
  have hc : s.card ≤ (s.image f ×ˢ arrivalWords (40*p) (25*p)).card := by
    apply card_le_card_of_injOn (fun y => (f y,w y))
      (fun y hy => mem_product.mpr ⟨mem_image_of_mem f (show y ∈ s from hy),hm _ hy⟩)
    intro y hy z hz eq
    obtain ⟨hf,hw'⟩ := Prod.mk.inj eq
    have ht := he y hy
    rw [hw'] at ht
    have h₃ := modEq_of_mul_left_cancel ((coprime_two_pow_three (w z).sum).pow_right (25*p))
      (ht.trans (he z hz).symm)
    have h₂ : y ≡ z [MOD 2^(40*q)] := hf
    have htot := (Nat.modEq_and_modEq_iff_modEq_mul
      ((coprime_two_pow_three (40*q)).pow_right (25*p))).mp ⟨h₂,h₃⟩
    obtain ⟨_,_⟩ := mem_Ico.mp (hs hy)
    obtain ⟨_,_⟩ := mem_Ico.mp (hs hz)
    rcases lt_trichotomy y z with h|h|h
    · have := htot.add_le_of_lt h; omega
    · exact h
    · have := htot.symm.add_le_of_lt h; omega
  rw [card_product] at hc
  have ht := Nat.mul_le_mul_right (2^(25*p)) hc
  rw [mul_assoc] at ht
  exact ht.trans (Nat.mul_le_mul hlow (arrivalWords_card _ _))

end FormalDerivativeCollatz
