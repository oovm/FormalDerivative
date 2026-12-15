import FormalDerivativeCollatz.CoupledSlopeRecord

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Every optimal arrival either is empty, or comes by extending an
optimal arrival to an actual one-step predecessor. -/
theorem bestGain_last {z : ℕ} (hz : 0 < z) :
    bestGain z = 0 ∨ ∃ u : ℕ, 0 < u ∧ shortcut u = z ∧
      bestGain z = bestGain u + gain u 1 := by
  obtain ⟨v, hv, he, hg⟩ := (bestGain_spec hz).1
  generalize (bestClocks z).1 = s at he hg
  cases s with
  | zero => exact Or.inl (hg.symm.trans (gain_zero _))
  | succ s =>
    rw [iterate_succ_apply'] at he
    rw [gain_add] at hg
    have hp := shortcut_pos_iterate hv s
    have hu := bestGain_step hp
    rw [he] at hu
    refine Or.inr ⟨_, hp, he, le_antisymm ?_ hu⟩
    rw [← hg]
    exact add_le_add_left ((bestGain_spec hp).2 _ _ hv rfl) _

/-- A strict step is detected by the empty path or by the other
one-step predecessor. Each alternative is also sufficient. -/
theorem strict_step_iff {z : ℕ} (hz : 0 < z) :
    bestGain z + gain z 1 < bestGain (shortcut z) ↔
    bestGain z + gain z 1 < 0 ∨
      ∃ u : ℕ, 0 < u ∧ u ≠ z ∧ shortcut u = shortcut z ∧
        bestGain z + gain z 1 < bestGain u + gain u 1 := by
  constructor
  · intro hh
    rcases bestGain_last (shortcut_pos hz) with h|⟨u, hu, hm, he⟩
    · exact .inl (hh.trans_eq h)
    rw [he] at hh
    exact .inr ⟨u, hu, by rintro rfl; exact (lt_irrefl _ hh), hm, hh⟩
  · rintro (h|⟨u, hu, _, hm, he⟩)
    · exact h.trans_le ((gain_zero _).symm.trans_le
        ((bestGain_spec (shortcut_pos hz)).2 _ 0 (shortcut_pos hz) rfl))
    exact he.trans_le ((bestGain_step hu).trans_eq (congrArg bestGain hm))

theorem strict_step_iff_advantage {x : ℕ} (t : ℕ) :
    advantage x t < advantage x (t+1) ↔
    bestGain (shortcut^[t] x) + gain (shortcut^[t] x) 1 < bestGain (shortcut^[t+1] x) := by
  unfold advantage
  rw [gain_add]
  constructor <;> intro h <;> linarith

end FormalDerivativeCollatz.Coupling
