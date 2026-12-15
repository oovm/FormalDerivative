import FormalDerivativeCollatz.CoupledTreeCriterion

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A point on an orbit with two distinct predecessors on that orbit
must be its first periodic point. -/
theorem fork_cycle_gate {x i j : ℕ} (hi : i < j)
    (he : shortcut^[i+1] x = shortcut^[j+1] x) (hn : shortcut^[i] x ≠ shortcut^[j] x) :
    ¬ Returns (shortcut^[i] x) ∧ Returns (shortcut^[i+1] x) := by
  have h : Returns (shortcut^[i+1] x) := by
    refine ⟨j-i, by omega, ?_⟩
    change shortcut^[j-i] (shortcut^[i+1] x) = _
    rw [← iterate_add_apply, show j-i+(i+1) = j+1 by omega, he]
  refine ⟨fun hr => hn (cycle_spine.inj hr ?_ ?_), h⟩
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
    obtain ⟨p, hp, hm⟩ := h
    rw [hd, add_comm, iterate_add_apply]
    exact ⟨p, hp, hm.apply_iterate _⟩
  rwa [iterate_succ_apply', iterate_succ_apply'] at he

theorem orbit_gate_unique {x i j : ℕ}
    (hi : ¬ Returns (shortcut^[i] x) ∧ Returns (shortcut^[i+1] x))
    (hj : ¬ Returns (shortcut^[j] x) ∧ Returns (shortcut^[j+1] x)) : i = j := by
  have aux {a b : ℕ} (h : Returns (shortcut^[a+1] x)) (g : ¬ Returns (shortcut^[b] x)) :
      b ≤ a := by
    by_contra! hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ b by omega)
    obtain ⟨p, hp, hm⟩ := h
    apply g
    rw [add_comm, iterate_add_apply]
    exact ⟨p, hp, hm.apply_iterate _⟩
  exact le_antisymm (aux hj.2 hi.1) (aux hi.2 hj.1)

theorem orbit_fork_exception {x t : ℕ} (ho : shortcut^[t] x % 2 = 1)
    (hh : 3*shortcut^[t] x + 1 ∈ Set.range (fun i : ℕ => shortcut^[i] x)) :
    ∃ j : ℕ, (¬ Returns (shortcut^[j] x) ∧ Returns (shortcut^[j+1] x)) ∧
      shortcut^[j+1] x = shortcut^[t+1] x := by
  obtain ⟨i, hi⟩ := hh
  change shortcut^[i] x = 3*shortcut^[t] x+1 at hi
  have hn : shortcut^[i] x ≠ shortcut^[t] x := by omega
  have he : shortcut^[i+1] x = shortcut^[t+1] x := by
    rw [iterate_succ_apply', iterate_succ_apply', hi, shortcut, shortcut]
    split <;> split <;> omega
  rcases lt_trichotomy i t with hl|hl|hl
  · exact ⟨i, fork_cycle_gate hl he hn, he⟩
  · exact (hn (by rw [hl])).elim
  exact ⟨t, fork_cycle_gate hl he.symm hn.symm, rfl⟩

end FormalDerivativeCollatz.Coupling
