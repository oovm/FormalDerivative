import FormalDerivativeCollatz.CoupledSlopeEven

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- A uniformly bounded number of even inputs makes the relative
derivative tend to zero, even with no bound on the number of odd inputs. -/
theorem sparse_even_gain_gap {x : ℕ} (hx : 0 < x)
    (hi : Injective (fun r : ℕ => shortcut^[r] x)) (C : ℝ) (R : ℕ) :
    ∃ N : ℕ, ∀ t ≥ N, ∀ v s : ℕ, 0 < v → shortcut^[s] v = shortcut^[t] x →
      s ≤ oddSteps s v + R → gain v s + C < gain x t := by
  obtain ⟨N, hn⟩ := competitive_even_inputs hx hi (-C) (R+1)
  refine ⟨N, fun t ht v s hv he hr => ?_⟩
  by_contra! h
  have := hn t ht v s hv he.symm (by linarith)
  omega

/-- The two ternary tests hold simultaneously for every admissible depth
at every late endpoint, with any prescribed additive margin in log scale. -/
theorem escape_ternary_margins {x : ℕ} (hx : 0 < x)
    (hi : Injective (fun r : ℕ => shortcut^[r] x)) (C : ℝ) :
    ∃ N : ℕ, ∀ t ≥ N,
      (∀ a : ℕ, 3^a ∣ shortcut^[t] x + 1 →
        a * (log 3 - log 2) + C < gain x t) ∧
      (∀ E : ℕ, 4 ≤ E → 3^(E+3) ∣ 64*shortcut^[t] x - 11 →
        (E+3 : ℝ) * log 3 - (E+6 : ℝ) * log 2 + C < gain x t) := by
  obtain ⟨N, hn⟩ := sparse_even_gain_gap hx hi C 3
  refine ⟨N, fun t ht => ⟨?_, ?_⟩⟩
  · rintro (_|k) hd
    · have h := hn t ht _ 0 (shortcut_pos_iterate hx t) rfl (by omega)
      simpa [gain_zero] using h
    obtain ⟨v, hv, ho, hm⟩ := (all_odd_source_iff k _).mpr hd
    have h := hn t ht v (k+1) hv hm (by omega)
    rw [gain, ho, ← mul_sub] at h
    exact h
  · rintro E he ⟨w, hw⟩
    obtain ⟨hv, _, hm, ho, _⟩ := target_root_minimum (shortcut_pos_iterate hx t) he hw
    have h := hn t ht _ _ hv hm (by omega)
    rw [gain, ho] at h
    push_cast at h
    exact h

end FormalDerivativeCollatz.Coupling
