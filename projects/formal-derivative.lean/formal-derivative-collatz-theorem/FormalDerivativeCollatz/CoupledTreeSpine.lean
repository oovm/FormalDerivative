import FormalDerivativeCollatz.CoupledTreeTail

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Any path ending outside S one edge before S enters S for the first
time on that edge. This uses closure, not a bound on the path length. -/
theorem ForwardSpine.first {S : Set ℕ} (hs : ForwardSpine S) {v s w z : ℕ}
    (hw : w ∉ S) (hm : shortcut^[s] v = w) (he : shortcut w = z) (hz : z ∈ S) :
    FirstEntry S v (s+1) z := by
  refine ⟨hz, by rw [iterate_succ_apply', hm, he], fun j hj h => hw ?_⟩
  have h' (k : ℕ) : shortcut^[k] (shortcut^[j] v) ∈ S := by
    induction k with
    | zero => exact h
    | succ k ih => rw [iterate_succ_apply']; exact hs.step ih
  have hh := h' (s-j)
  rwa [← iterate_add_apply, Nat.sub_add_cancel (show j ≤ s by omega), hm] at hh

theorem escape_spine {x : ℕ} (hi : Injective (fun t : ℕ => shortcut^[t] x)) :
    ForwardSpine (Set.range (fun t : ℕ => shortcut^[t] x)) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact ⟨i+1, iterate_succ_apply' _ _ _⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ he
    have h : i+1 = j+1 := hi (by
      change shortcut^[i+1] x = shortcut^[j+1] x
      rw [iterate_succ_apply', iterate_succ_apply']
      exact he)
    rw [Nat.succ.inj h]

theorem cycle_spine : ForwardSpine {n : ℕ | Returns n} := by
  constructor
  · rintro n ⟨p, hp, he⟩
    exact ⟨p, hp, he.apply_iterate 1⟩
  · intro x hx y hy he
    have h : ∀ n ∈ ({x,y} : Finset ℕ), Returns n := by
      intro n hn
      rcases mem_insert.mp hn with rfl|h
      · exact hx
      rw [mem_singleton.mp h]
      exact hy
    exact periodic_visits_separated h 1 (by simp) (by simp) he

theorem ForwardSpine.odd_side {S : Set ℕ} (hs : ForwardSpine S)
    {u : ℕ} (hu : u ∈ S) (ho : u%2 = 1) :
    3*u+1 ∉ S ∧ shortcut (3*u+1) = shortcut u := by
  have he : shortcut (3*u+1) = shortcut u := by
    have hh : (3*u+1)%2 = 0 := by omega
    simp [shortcut, hh, ho]
  exact ⟨fun h => by have := hs.inj h hu he; omega, he⟩

end FormalDerivativeCollatz.Coupling
