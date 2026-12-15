import FormalDerivativeCollatz.CoupledSlopeBellman

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A path with no strict step is injective, even if the maximizing
arrival at its initial point came from a different source. -/
theorem tight_orbit_injective {x : ℕ} (hx : 0 < x)
    (ht : ∀ t : ℕ, advantage x (t+1) ≤ advantage x t) :
    Injective (fun r : ℕ => shortcut^[r] x) := by
  apply (escape_iff_eventually_tight hx).mpr
  refine ⟨0, fun t _ => le_antisymm (le_of_not_gt fun h =>
    (ht t).not_gt ((strict_step_iff_advantage t).mpr h)) ?_⟩
  rw [iterate_succ_apply']
  exact bestGain_step (shortcut_pos_iterate hx t)

theorem no_escape_iff_one_strict_step :
    NoSummableEscape ↔ ∀ x : ℕ, 0 < x → ∃ t : ℕ, advantage x t < advantage x (t+1) := by
  rw [no_escape_iff_no_slopeOptimal]
  constructor
  · intro hn x hx
    by_contra! hh
    obtain ⟨y, _, _, _, hy⟩ := escape_has_slopeOptimal hx (tight_orbit_injective hx hh)
    exact hn ⟨y, hy⟩
  · rintro hall ⟨y, hy⟩
    obtain ⟨t, ht⟩ := hall y hy.1
    simp only [advantage, hy.attains, sub_self, lt_self_iff_false] at ht

/-- Testing only the integer maximizing time is sufficient. The clocks
are defined on endpoints, independently of the start under test. -/
theorem integerCollatz_iff_clock_break :
    IntegerCollatz ↔ OnlyUnitCycle ∧ ∀ x : ℕ, 0 < x → ∃ t : ℕ,
      (bestClocks (shortcut^[t+1] x)).1 ≠ (bestClocks (shortcut^[t] x)).1 + 1 := by
  rw [integerCollatz_iff_escape_and_cycles, and_comm, no_escape_iff_no_slopeOptimal]
  apply and_congr_right
  intro _
  constructor
  · intro hn x hx
    by_contra! hh
    have hi := (escape_iff_bestClock hx).mpr ⟨0, fun t _ => hh t⟩
    obtain ⟨y, _, _, _, hy⟩ := escape_has_slopeOptimal hx hi
    exact hn ⟨y, hy⟩
  · rintro hall ⟨y, hy⟩
    obtain ⟨t, hh⟩ := hall y hy.1
    have he (i : ℕ) := (bestClocks_eq (shortcut_pos_iterate hy.1 i) (hy.attains i).symm).1
    exact hh (by rw [he, he])

end FormalDerivativeCollatz.Coupling
