import FormalDerivativeCollatz.CoupledSlopeDichotomy

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Compare the best arrival at a visit to the derivative of the actual
prefix. This difference increases precisely at strict steps. -/
noncomputable def advantage (x t : ℕ) : ℝ :=
  bestGain (shortcut^[t] x) - gain x t

theorem advantage_mono {x : ℕ} (hx : 0 < x) : Monotone (advantage x) := by
  refine monotone_nat_of_le_succ fun t => ?_
  unfold advantage
  rw [iterate_succ_apply', gain_add]
  linarith [bestGain_step (shortcut_pos_iterate hx t)]

theorem advantage_nonneg {x : ℕ} (hx : 0 < x) (t : ℕ) : 0 ≤ advantage x t :=
  sub_nonneg.mpr ((bestGain_spec (shortcut_pos_iterate hx t)).2 _ _ hx rfl)

theorem advantage_source {x : ℕ} (hx : 0 < x) (t : ℕ) :
    ∃ v s : ℕ, 0 < v ∧ shortcut^[s] v = shortcut^[t] x ∧
    gain v s - gain x t = advantage x t ∧ gain v s = bestGain (shortcut^[t] x) := by
  obtain ⟨v, hv, hm, hg⟩ := (bestGain_spec (shortcut_pos_iterate hx t)).1
  exact ⟨v, _, hv, hm, by rw [hg, advantage], hg⟩

/-- A maximizing path through an earlier visit could instead take the
original suffix. It would then meet the current endpoint no later. -/
theorem strict_step_fresh {x t v s : ℕ} (hx : 0 < x) (hv : 0 < v)
    (hi : Set.InjOn (fun j => shortcut^[j] x) (Set.Iic (t+1)))
    (ha : advantage x t < advantage x (t+1))
    (hm : shortcut^[s] v = shortcut^[t+1] x)
    (hg : gain v s = bestGain (shortcut^[t+1] x)) :
    FreshMeeting x (t+1) v s := by
  refine ⟨hm, fun i hi' j hj he => ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi'
  have hh : shortcut^[j+d] v = shortcut^[t+1] x := by
    rw [add_comm j, iterate_add_apply, he, ← iterate_add_apply, add_comm d, ← hd]
  have hl : j+d ≤ s := by
    by_contra! h
    have hu : shortcut^[s-j+i] x = shortcut^[t+1] x := by
      rw [iterate_add_apply, ← he, ← iterate_add_apply, Nat.sub_add_cancel hj, hm]
    have : s-j+i = t+1 := hi (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr le_rfl) hu
    omega
  have hp := earlier_arrival_gain hv hl (hm.trans hh.symm)
  have hq := (bestGain_spec (shortcut_pos_iterate hx (t+1))).2 v (j+d) hv hh
  have heq := le_antisymm hp (hq.trans_eq hg.symm)
  have hs := (gain_eq_clocks heq).1
  have hj' := (bestGain_spec (shortcut_pos_iterate hx i)).2 v j hv he
  have had : advantage x (t+1) ≤ advantage x i := by
    unfold advantage
    rw [← hg, heq, gain_add v, he, hd, gain_add x]
    linarith
  have ht : i = t+1 := by
    by_contra hn
    exact ha.not_ge (had.trans (advantage_mono hx (by omega : i ≤ t)))
  exact ⟨ht, by omega⟩

end FormalDerivativeCollatz.Coupling
