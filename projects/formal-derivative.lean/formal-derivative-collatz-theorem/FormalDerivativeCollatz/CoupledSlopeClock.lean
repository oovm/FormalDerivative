import FormalDerivativeCollatz.CoupledSlopeEndpoint

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Fix a maximizing pair of clocks, without fixing the maximizing source. -/
private theorem endpoint_clocks (z : ℕ) :
    ∃ p : ℕ × ℕ, 0 < z → ∃ v : ℕ, 0 < v ∧ shortcut^[p.1] v = z ∧
      oddSteps p.1 v = p.2 ∧
      ∀ u i : ℕ, 0 < u → shortcut^[i] u = z → gain u i ≤ gain v p.1 := by
  by_cases hz : 0 < z
  · obtain ⟨v, s, hv, he, hm⟩ := endpoint_gain_max hz
    exact ⟨(s, oddSteps s v), fun _ => ⟨v, hv, he, rfl, hm⟩⟩
  exact ⟨(0,0), fun h => (hz h).elim⟩

noncomputable def bestClocks (z : ℕ) : ℕ × ℕ := Classical.choose (endpoint_clocks z)

noncomputable def bestGain (z : ℕ) : ℝ :=
  ((bestClocks z).2 : ℝ) * Real.log 3 - ((bestClocks z).1 : ℝ) * Real.log 2

theorem bestGain_spec {z : ℕ} (hz : 0 < z) :
    (∃ v : ℕ, 0 < v ∧ shortcut^[(bestClocks z).1] v = z ∧
      gain v (bestClocks z).1 = bestGain z) ∧
    ∀ u i : ℕ, 0 < u → shortcut^[i] u = z → gain u i ≤ bestGain z := by
  obtain ⟨v, hv, he, ho, hm⟩ := Classical.choose_spec (endpoint_clocks z) hz
  have hg : gain v (bestClocks z).1 = bestGain z := by
    unfold gain bestGain
    rw [show oddSteps (bestClocks z).1 v = (bestClocks z).2 from ho]
  exact ⟨⟨v, hv, he, hg⟩, fun u i hu h => (hm u i hu h).trans_eq hg⟩

theorem bestClocks_eq {z u i : ℕ} (hz : 0 < z) (he : gain u i = bestGain z) :
    (bestClocks z).1 = i ∧ (bestClocks z).2 = oddSteps i u := by
  obtain ⟨v, _, _, ho, _⟩ := Classical.choose_spec (endpoint_clocks z) hz
  have hg : gain v (bestClocks z).1 = bestGain z := by
    unfold gain bestGain
    rw [show oddSteps (bestClocks z).1 v = (bestClocks z).2 from ho]
  obtain ⟨ht, hr⟩ := gain_eq_clocks (hg.trans he.symm)
  exact ⟨ht, ho.symm.trans hr⟩

theorem bestGain_step {z : ℕ} (hz : 0 < z) :
    bestGain z + gain z 1 ≤ bestGain (shortcut z) := by
  obtain ⟨v, hv, he, hg⟩ := (bestGain_spec hz).1
  have hm := (bestGain_spec (shortcut_pos hz)).2 v ((bestClocks z).1+1) hv
    (by rw [iterate_succ_apply', he])
  rwa [gain_add, he, hg] at hm

theorem bestGain_tight_clocks {z : ℕ} (hz : 0 < z)
    (ht : bestGain (shortcut z) = bestGain z + gain z 1) :
    (bestClocks (shortcut z)).1 = (bestClocks z).1 + 1 ∧
    (bestClocks (shortcut z)).2 = (bestClocks z).2 + z%2 := by
  obtain ⟨v, _, he, hg⟩ := (bestGain_spec hz).1
  have hh : gain v ((bestClocks z).1+1) = bestGain (shortcut z) := by
    rw [gain_add, he, hg, ht]
  have hc := bestClocks_eq (shortcut_pos hz) hh
  rwa [oddSteps_succ, he, ← (bestClocks_eq hz hg).2] at hc

end FormalDerivativeCollatz.Coupling
