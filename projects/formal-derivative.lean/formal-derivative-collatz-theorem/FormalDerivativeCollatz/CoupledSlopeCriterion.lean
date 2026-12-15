import FormalDerivativeCollatz.CoupledSlopeSync

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem no_escape_iff_no_slopeOptimal :
    NoSummableEscape ↔ ¬ ∃ y : ℕ, SlopeOptimal y := by
  constructor
  · rintro hne ⟨y, hy⟩
    obtain ⟨x, a, hx, h, ho⟩ := odd_orbit_exists hy.odd
    apply hne x a h ho
    apply (injective_iff_inverse_slope_summable h ho).mp
    have ht : StrictMono (fun r : ℕ => ∑ j ∈ range r, a j) := by
      refine strictMono_nat_of_lt_succ fun r => ?_
      rw [sum_range_succ]
      exact Nat.lt_add_of_pos_right (shortcut_odd_run (ho r) (h r) (ho _)).1
    intro i j he
    rw [← odd_clock_realization h ho i, ← odd_clock_realization h ho j, hx] at he
    exact ht.injective (hy.injective he)
  · intro hn x a h ho hs
    have hi := odd_orbit_forces_injective h ho ((injective_iff_inverse_slope_summable h ho).mpr hs)
    have hp : 0 < x 0 := by have := Nat.odd_iff.mp (ho 0); omega
    obtain ⟨y, _, _, _, hy⟩ := escape_has_slopeOptimal hp hi
    exact hn ⟨y, hy⟩

/-- A strict derivative improvement at just one endpoint of each positive
start suffices for the escape part. Cycles remain a separate condition. -/
theorem integerCollatz_iff_slope_competition :
    IntegerCollatz ↔ OnlyUnitCycle ∧
      ∀ y : ℕ, 0 < y → ∃ v s t : ℕ, 0 < v ∧ shortcut^[s] v = shortcut^[t] y ∧
        gain y t < gain v s := by
  rw [integerCollatz_iff_escape_and_cycles, no_escape_iff_no_slopeOptimal, and_comm]
  unfold SlopeOptimal
  push Not
  rfl

end FormalDerivativeCollatz.Coupling
