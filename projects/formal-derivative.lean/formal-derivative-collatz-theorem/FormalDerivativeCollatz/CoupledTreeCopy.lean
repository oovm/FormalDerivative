import FormalDerivativeCollatz.CoupledTreeScale

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Keeping the entire input word, a larger endpoint has exactly one
possible input. Its displacement is the inverse formal derivative. -/
theorem same_word_larger {x v t z : ℕ} (hz : shortcut^[t] x < z)
    (hw : inputWord t v = inputWord t x) (he : shortcut^[t] v = z) :
    ∃ d : ℕ, 0 < d ∧ v = x+2^t*d ∧ z = shortcut^[t] x+3^oddSteps t x*d := by
  have hc := inputWord_eq_iff.mp hw
  have hl : x ≤ v := by
    by_contra! h
    obtain ⟨d, hd⟩ := (Nat.modEq_iff_exists_eq_add h.le).mp hc
    have hh := (shortcut_lift t v d).2
    rw [← hd, he] at hh
    omega
  obtain ⟨d, hd⟩ := (Nat.modEq_iff_exists_eq_add hl).mp hc.symm
  have hh := (shortcut_lift t x d).2
  rw [← hd, he] at hh
  exact ⟨d, by by_contra! h; rw [show d = 0 by omega, mul_zero] at hh; omega, hd, hh⟩

/-- Copying a parity word and then appending only halvings is possible
at precisely the multiples of the full ternary order. -/
theorem same_word_power_iff {x t r k : ℕ} (hx : 0 < x)
    (hr : oddSteps t x = r+1) (hk : 0 < k) :
    (∃ v : ℕ, inputWord t v = inputWord t x ∧
      shortcut^[t] v = 2^k * shortcut^[t] x) ↔ 2*3^r ∣ k := by
  have hu := shortcut_pos_iterate hx t
  have hp : 1 < 2^k := Nat.one_lt_two_pow hk.ne'
  have hh : shortcut^[t] x < 2^k * shortcut^[t] x := by
    simpa using Nat.mul_lt_mul_of_pos_right hp hu
  have hc : Nat.Coprime 3 (shortcut^[t] x) := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
    exact fun h => shortcut_unit_of_odd_step (by omega : 0 < oddSteps t x) (Nat.mod_eq_zero_of_dvd h)
  rw [← ternary_period_exact]
  constructor
  · rintro ⟨v, hw, he⟩
    obtain ⟨d, _, _, hd⟩ := same_word_larger hh hw he
    rw [hr] at hd
    apply (hc.pow_left (r+1)).dvd_of_dvd_mul_right
    refine ⟨d, ?_⟩
    rw [Nat.sub_mul, one_mul, hd, Nat.add_sub_cancel_left]
  · rintro ⟨d, hd⟩
    refine ⟨x+2^t*(d*shortcut^[t] x), inputWord_lift _ _ _, ?_⟩
    rw [(shortcut_lift _ _ _).2, hr, ← mul_assoc, ← hd, Nat.sub_mul, one_mul]
    omega

end FormalDerivativeCollatz.Coupling
