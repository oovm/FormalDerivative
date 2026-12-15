import FormalDerivativeCollatz.CoupledSlopeClock

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem SlopeOptimal.attains {y : ℕ} (hy : SlopeOptimal y) (t : ℕ) :
    bestGain (shortcut^[t] y) = gain y t := by
  obtain ⟨⟨v, hv, he, hg⟩, hm⟩ := bestGain_spec (shortcut_pos_iterate hy.1 t)
  exact le_antisymm (hg.symm.trans_le (hy.2 _ _ _ hv he)) (hm _ _ hy.1 rfl)

/-- The same maximizing path continues forever after the two orbits meet. -/
theorem escape_eventually_tight {x : ℕ} (hx : 0 < x)
    (hi : Injective (fun r : ℕ => shortcut^[r] x)) :
    ∃ N : ℕ, ∀ t ≥ N, bestGain (shortcut^[t+1] x) =
      bestGain (shortcut^[t] x) + gain (shortcut^[t] x) 1 := by
  obtain ⟨y, N, s, hm, hy⟩ := escape_has_slopeOptimal hx hi
  refine ⟨N, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  have he (k : ℕ) : shortcut^[N+k] x = shortcut^[s+k] y := by
    rw [add_comm N, add_comm s, iterate_add_apply, iterate_add_apply, hm]
  rw [he d, add_assoc, he, ← add_assoc, hy.attains, hy.attains, gain_add y (s+d)]

/-- A single integer clock detects escape. Each equality step increases
the maximizing arrival time by one. Any repetition forbids such a tail. -/
theorem escape_iff_bestClock {x : ℕ} (hx : 0 < x) :
    Injective (fun r : ℕ => shortcut^[r] x) ↔
    ∃ N : ℕ, ∀ t ≥ N, (bestClocks (shortcut^[t+1] x)).1 =
      (bestClocks (shortcut^[t] x)).1 + 1 := by
  constructor
  · intro hi
    obtain ⟨N, hn⟩ := escape_eventually_tight hx hi
    refine ⟨N, fun t ht => ?_⟩
    have he := hn t ht
    rw [iterate_succ_apply'] at he ⊢
    exact (bestGain_tight_clocks (shortcut_pos_iterate hx t) he).1
  · rintro ⟨N, hn⟩
    have ht : StrictMono (fun j : ℕ => (bestClocks (shortcut^[N+j] x)).1) := by
      refine strictMono_nat_of_lt_succ fun j => ?_
      rw [← add_assoc, hn _ (by omega)]
      exact Nat.lt_succ_self _
    intro i j he
    apply ht.injective
    dsimp only
    rw [iterate_add_apply, iterate_add_apply, show shortcut^[i] x = shortcut^[j] x from he]

theorem escape_iff_eventually_tight {x : ℕ} (hx : 0 < x) :
    Injective (fun r : ℕ => shortcut^[r] x) ↔
    ∃ N : ℕ, ∀ t ≥ N, bestGain (shortcut^[t+1] x) =
      bestGain (shortcut^[t] x) + gain (shortcut^[t] x) 1 := by
  refine ⟨escape_eventually_tight hx, ?_⟩
  rintro ⟨N, hn⟩
  apply (escape_iff_bestClock hx).mpr
  refine ⟨N, fun t ht => ?_⟩
  have he := hn t ht
  rw [iterate_succ_apply'] at he ⊢
  exact (bestGain_tight_clocks (shortcut_pos_iterate hx t) he).1

end FormalDerivativeCollatz.Coupling
