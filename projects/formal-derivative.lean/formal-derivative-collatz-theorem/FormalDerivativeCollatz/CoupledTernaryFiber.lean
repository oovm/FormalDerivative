import FormalDerivativeCollatz.CoupledTernaryBlock

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The actual clocks realizable at a positive target, with no bound
on the initial positive integer. -/
def Arrival (z s b : ℕ) : Prop :=
  ∃ v : ℕ, 0 < v ∧ shortcut^[s] v = z ∧ oddSteps s v = b

/-- A finite binary interval suffices for the inverse question at any
given pair of clocks. Zero is needed for the purely even word. -/
theorem arrival_iff_binary {z s b : ℕ} (hz : 0 < z) :
    Arrival z s b ↔ ∃ u < 2^s, shortcut^[s] u = z % 3^b ∧ oddSteps s u = b := by
  constructor
  · rintro ⟨v, _, he, rfl⟩
    obtain ⟨_, hr, ho, _⟩ := terminal_block s v
    exact ⟨v % 2^s, Nat.mod_lt _ (by positivity), by rw [← he, hr], ho⟩
  · rintro ⟨u, _, he, ho⟩
    have hc : shortcut^[s] u ≡ z [MOD 3^oddSteps s u] := by
      rw [ho, he]
      exact Nat.mod_mod _ _
    obtain ⟨v, hv, hm, hv', _⟩ := terminal_word_transfer hz hc
    exact ⟨v, hv, hm, hv'.trans ho⟩

theorem arrival_ternary_iff {z w s b : ℕ} (hz : 0 < z) (hw : 0 < w)
    (hc : z ≡ w [MOD 3^b]) : Arrival z s b ↔ Arrival w s b := by
  rw [arrival_iff_binary hz, arrival_iff_binary hw, show z % 3^b = w % 3^b from hc]

theorem Arrival.extend {z s b : ℕ} (h : Arrival z s b) {t : ℕ} (hst : s ≤ t) :
    Arrival z t b := by
  obtain ⟨v, hv, he, ho⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  refine ⟨2^d*v, by positivity, ?_, ?_⟩
  · rw [iterate_add_apply, shortcut_even_run, he]
  · rw [add_comm, oddSteps_concat, oddSteps_even_run, shortcut_even_run, zero_add, ho]

theorem Arrival.trim {z s b : ℕ} (h : Arrival z s b) {c : ℕ} (hc : c ≤ b) :
    ∃ t : ℕ, t + (b-c) ≤ s ∧ Arrival z t c := by
  obtain ⟨v, hv, he, ho⟩ := h
  by_cases hbc : b = c
  · exact ⟨s, by omega, v, hv, he, ho.trans hbc⟩
  obtain ⟨p, t, rfl, hp, hle, _⟩ := cut_at_odd (show 0 < b-c by omega)
    (by omega : b-c ≤ oddSteps s v)
  rw [oddSteps_concat, hp] at ho
  refine ⟨t, by omega, shortcut^[p] v, shortcut_pos_iterate hv _, ?_, by omega⟩
  rw [← iterate_add_apply, add_comm, he]

end FormalDerivativeCollatz.Coupling
