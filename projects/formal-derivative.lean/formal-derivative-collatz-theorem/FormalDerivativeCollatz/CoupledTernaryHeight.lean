import FormalDerivativeCollatz.CoupledNinthJump

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A lower bound for *each visit* to a given ternary class along the least missed orbit. -/
structure LeastMiss (x : ℕ) : Prop where
  pos : 0 < x
  miss : ¬HitsOne x
  below : ∀ n : ℕ, 0 < n → n < x → HitsOne n

theorem leastMiss_exists (h : ¬IntegerCollatz) : ∃ x, LeastMiss x := by
  classical
  have hex : ∃ n, 0 < n ∧ ¬HitsOne n := by
    by_contra! hf
    exact h hf
  obtain ⟨hp,hn⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex,hp,hn,fun n h₁ h₂ => by_contra fun h₃ => Nat.find_min hex h₂ ⟨h₁,h₃⟩⟩

theorem LeastMiss.ternary_height {x : ℕ} (hx : LeastMiss x) (t b a : ℕ)
    (hd : 3^a ∣ 2^b*shortcut^[t] x+1) :
    3^a*(x+1) ≤ 2^a*(2^b*shortcut^[t] x+1) := by
  obtain ⟨w,hw⟩ := hd
  have hp := shortcut_pos_iterate hx.pos t
  have hp' : 0 < 2^b*shortcut^[t] x := by positivity
  have hw' : 0 < w := by
    by_contra! hn
    rw [show w = 0 by omega,mul_zero] at hw
    omega
  have hz : 1 < 2^a*w := by
    by_cases ha : a = 0
    · rw [ha,pow_zero,one_mul] at hw ⊢
      omega
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a by omega)
    have := Nat.le_mul_of_pos_right (2^a) hw'
    omega
  let z := 2^a*w-1
  have he : z+1 = 2^a*w := Nat.sub_add_cancel (by omega)
  have hs : shortcut^[b+a] z = shortcut^[t] x := by
    have ht := (shifted_odd_run a he).1
    rw [← hw] at ht
    rw [iterate_add_apply,Nat.add_right_cancel ht,shortcut_even_run]
  have hl : x ≤ z := by
    by_contra! hn
    exact hx.miss ((hits_shortcut x t).mpr (hs ▸ (hits_shortcut z (b+a)).mp
      (hx.below z (by omega) hn)))
  rw [hw,mul_left_comm (2^a),← he]
  exact Nat.mul_le_mul_left _ (by omega)

end FormalDerivativeCollatz.Coupling
