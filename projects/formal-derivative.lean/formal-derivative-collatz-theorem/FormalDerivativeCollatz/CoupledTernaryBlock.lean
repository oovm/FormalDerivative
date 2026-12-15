import FormalDerivativeCollatz.CoupledSpectrumCritical

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- With the input word fixed, the binary block index of the source is
exactly the ternary block index of the target. -/
theorem terminal_block (s v : ℕ) :
    shortcut^[s] v / 3^oddSteps s v = v / 2^s ∧
    shortcut^[s] v % 3^oddSteps s v = shortcut^[s] (v % 2^s) ∧
    oddSteps s (v % 2^s) = oddSteps s v ∧
    inputWord s (v % 2^s) = inputWord s v := by
  have h := shortcut_lift s (v % 2^s) (v / 2^s)
  have hw := inputWord_lift s (v % 2^s) (v / 2^s)
  rw [Nat.mod_add_div] at h hw
  have hl : shortcut^[s] (v % 2^s) < 3^oddSteps s (v % 2^s) := by
    simpa only [Nat.mul_one] using strict_block_endpoint (c := 1)
      (v := v % 2^s) (k := s) (by rw [Nat.mul_one]; exact Nat.mod_lt _ (by positivity))
  rw [h.1, h.2]
  refine ⟨?_, ?_, rfl, hw.symm⟩
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]

/-- An arrival word can be transferred to any positive terminal value
in the same ternary residue, including a smaller one. -/
theorem terminal_word_transfer {v s z : ℕ} (hz : 0 < z)
    (hc : shortcut^[s] v ≡ z [MOD 3^oddSteps s v]) :
    ∃ u : ℕ, 0 < u ∧ shortcut^[s] u = z ∧ oddSteps s u = oddSteps s v ∧
      inputWord s u = inputWord s v ∧
      u = v % 2^s + 2^s*(z / 3^oddSteps s v) := by
  obtain ⟨_, hr, ho, hw⟩ := terminal_block s v
  let d := z / 3^oddSteps s v
  have h := shortcut_lift s (v % 2^s) d
  have he : shortcut^[s] (v % 2^s + 2^s*d) = z := by
    rw [h.2, ho, ← hr, show shortcut^[s] v % 3^oddSteps s v = z % 3^oddSteps s v from hc]
    exact Nat.mod_add_div _ _
  refine ⟨_, ?_, he, h.1.trans ho, (inputWord_lift _ _ _).trans hw, rfl⟩
  by_contra! hl
  rw [show v % 2^s + 2^s*d = 0 by omega] at he
  have h0 : shortcut^[s] 0 = 0 := iterate_fixed (by decide : shortcut 0 = 0) s
  omega

end FormalDerivativeCollatz.Coupling
