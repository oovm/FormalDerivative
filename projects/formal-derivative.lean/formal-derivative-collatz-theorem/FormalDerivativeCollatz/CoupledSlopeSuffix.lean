import FormalDerivativeCollatz.CoupledSlopeExample

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

theorem competitive_source_bound {x : ℕ} (hx : 0 < x)
    (hi : Injective (fun r : ℕ => shortcut^[r] x)) (c : ℝ) :
    ∃ B : ℕ, ∀ v t s : ℕ, 0 < v → shortcut^[t] x = shortcut^[s] v →
      c ≤ gain v s - gain x t → v ≤ B := by
  refine ⟨⌈exp (log x + joinError 0 - c)⌉₊, fun v t s hv hm hc => ?_⟩
  have hf : ∀ j < t, 32^0 ≤ shortcut^[j] x := fun j _ =>
    by simpa using (show 1 ≤ shortcut^[j] x from shortcut_pos_iterate hx j)
  have hb : (v : ℝ) ≤ exp (log x + joinError 0 - c) := by
    apply (log_le_iff_le_exp (by positivity : (0:ℝ) < v)).mp
    linarith [gain_source_bound hx hv hi hf hm]
  exact_mod_cast hb.trans (Nat.le_ceil _)

/-- For a fixed source all meetings have one lag. A later meeting is
obtained from any earlier one by continuing both paths identically. -/
theorem injective_meet_lag {x v t s i j : ℕ} (hi : Injective (fun r : ℕ => shortcut^[r] x))
    (hm : shortcut^[t] x = shortcut^[s] v) (ha : shortcut^[i] x = shortcut^[j] v) :
    t+j = i+s :=
  hi (gain_meet_comp hm ha.symm).1

/-- Above any fixed ratio, every pair of paths has an identical suffix
after dropping uniformly bounded prefixes from the two paths. -/
theorem competitive_common_suffix {x : ℕ} (hx : 0 < x)
    (hi : Injective (fun r : ℕ => shortcut^[r] x)) (c : ℝ) :
    ∃ K : ℕ, ∀ v t s : ℕ, 0 < v → shortcut^[t] x = shortcut^[s] v →
      c ≤ gain v s - gain x t →
      ∃ i ≤ K, ∃ j ≤ K, ∃ d : ℕ, t = i+d ∧ s = j+d ∧ shortcut^[i] x = shortcut^[j] v := by
  classical
  obtain ⟨B, hb⟩ := competitive_source_bound hx hi c
  have hh (v : ℕ) : ∃ i j : ℕ, (∃ a b : ℕ, shortcut^[a] x = shortcut^[b] v) →
      shortcut^[i] x = shortcut^[j] v := by
    by_cases h : ∃ a b : ℕ, shortcut^[a] x = shortcut^[b] v
    · obtain ⟨i, j, he⟩ := h
      exact ⟨i, j, fun _ => he⟩
    exact ⟨0, 0, fun he => (h he).elim⟩
  choose i j h using hh
  let K := (range (B+1)).sup (fun v => i v + j v)
  refine ⟨K, fun v t s hv hm hc => ?_⟩
  have hv' : v ∈ range (B+1) := mem_range.mpr (Nat.lt_succ_of_le (hb v t s hv hm hc))
  have hk : i v + j v ≤ K := le_sup (f := fun v => i v + j v) hv'
  have ha := h v ⟨t, s, hm⟩
  have hl := injective_meet_lag hi hm ha
  by_cases ht : i v ≤ t
  · exact ⟨i v, by omega, j v, by omega, t-i v, by omega, by omega, ha⟩
  exact ⟨t, by omega, s, by omega, 0, rfl, rfl, hm⟩

end FormalDerivativeCollatz.Coupling
