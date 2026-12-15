import FormalDerivativeCollatz.CoupledTreeLoss

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- Least positive integer that reaches w, including w itself. -/
noncomputable def originMin (w : ℕ) : ℕ := by
  classical
  exact sInf {v : ℕ | 0 < v ∧ ∃ j : ℕ, shortcut^[j] v = w}

theorem originMin_le {v w s : ℕ} (hv : 0 < v) (he : shortcut^[s] v = w) :
    originMin w ≤ v := Nat.sInf_le (s := {u : ℕ | 0 < u ∧ ∃ j : ℕ, shortcut^[j] u = w})
      ⟨hv, s, he⟩

theorem originMin_spec {w : ℕ} (hw : 0 < w) :
    0 < originMin w ∧ ∃ s : ℕ, shortcut^[s] (originMin w) = w :=
  Nat.sInf_mem (s := {u : ℕ | 0 < u ∧ ∃ j : ℕ, shortcut^[j] u = w}) ⟨w, hw, 0, rfl⟩

theorem originMin_path {w : ℕ} (hw : 0 < w) :
    ∃ s : ℕ, shortcut^[s] (originMin w) = w ∧
      Set.InjOn (fun i => shortcut^[i] (originMin w)) (Set.Iio s) ∧
      ∀ j < s, originMin w ≤ shortcut^[j] (originMin w) := by
  classical
  obtain ⟨hv, hh⟩ := originMin_spec hw
  have hm := Nat.find_spec hh
  refine ⟨Nat.find hh, hm, ?_, ?_⟩
  · have hl : FreshMeeting w 0 (originMin w) (Nat.find hh) := by
      refine ⟨hm, fun i hi j hj he => ?_⟩
      have : i = 0 := by omega
      subst i
      exact ⟨rfl, le_antisymm hj (Nat.find_min' hh he)⟩
    exact hl.simple.2.mono Set.Iio_subset_Iic_self
  · intro j hj
    apply originMin_le (s := Nat.find hh-j) (shortcut_pos_iterate hv j)
    rw [← iterate_add_apply, Nat.sub_add_cancel hj.le, hm]

/-- The derivative optimum and the reciprocal of the minimum source have
a uniform relative log error controlled by the minimum alone. -/
theorem originMin_sandwich {w p : ℕ} (hw : 0 < w) (hp : 32^p ≤ originMin w) :
    0 ≤ log w - log (originMin w) - bestGain w ∧
      log w - log (originMin w) - bestGain w ≤ joinError p := by
  have hv := (originMin_spec hw).1
  obtain ⟨s, hm, hi, hf⟩ := originMin_path hw
  constructor
  · obtain ⟨u, hu, he, hg⟩ := best_tree_source hw
    have hh := log_le_log (by positivity : (0:ℝ) < originMin w)
      (by exact_mod_cast originMin_le hu he : (originMin w:ℝ) ≤ u)
    linarith
  · have h := pathError_tail hv hi (fun j hj => hp.trans (hf j hj))
    have hb := (bestGain_spec hw).2 _ _ hv hm
    unfold pathError at h
    rw [hm] at h
    unfold gain at hb
    linarith

end FormalDerivativeCollatz.Coupling
