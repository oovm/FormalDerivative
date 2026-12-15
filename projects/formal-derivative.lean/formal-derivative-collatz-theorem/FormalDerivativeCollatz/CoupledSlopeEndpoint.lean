import FormalDerivativeCollatz.CoupledSlopePacking

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Appending a return to a positive point never improves the derivative. -/
theorem return_gain_nonpos {x p : ℕ} (hx : 0 < x) (h : shortcut^[p] x = x) :
    gain x p ≤ 0 := by
  have he := side_envelope x p
  rw [h] at he
  have hb := Nat.le_of_mul_le_mul_right he hx
  rw [← gain_zero x, gain_le_iff_products]
  simpa [oddSteps] using hb

theorem earlier_arrival_gain {v i s : ℕ} (hv : 0 < v) (hi : i ≤ s)
    (he : shortcut^[s] v = shortcut^[i] v) : gain v s ≤ gain v i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm i, iterate_add_apply] at he
  rw [gain_add]
  exact add_le_of_nonpos_right (return_gain_nonpos (shortcut_pos_iterate hv i) he)

/-- At each positive endpoint the optimum is attained. Only starts up to
the endpoint and the first arrival from each start need be considered. -/
theorem endpoint_gain_max {z : ℕ} (hz : 0 < z) :
    ∃ v s : ℕ, 0 < v ∧ shortcut^[s] v = z ∧
      ∀ u i : ℕ, 0 < u → shortcut^[i] u = z → gain u i ≤ gain v s := by
  classical
  let scores := fun v : ℕ => {d : ℝ | ∃ s : ℕ, 0 < v ∧ shortcut^[s] v = z ∧
    (∀ j < s, shortcut^[j] v ≠ z) ∧ gain v s = d}
  have hs (v : ℕ) : (scores v).Subsingleton := by
    rintro _ ⟨s, _, hm, hf, rfl⟩ _ ⟨j, _, hh, hk, rfl⟩
    rcases lt_trichotomy s j with h|h|h
    · exact (hk s h hm).elim
    · rw [h]
    · exact (hf j h hh).elim
  have hf := (Set.finite_Iic z).biUnion (fun v _ => (hs v).finite)
  have h₀ : (0:ℝ) ∈ hf.toFinset := hf.mem_toFinset.mpr
    (Set.mem_biUnion (Set.mem_Iic.mpr (le_refl z)) ⟨0, hz, rfl, by simp, gain_zero z⟩)
  have ha := hf.mem_toFinset.mp (Finset.max'_mem _ ⟨0, h₀⟩)
  obtain ⟨v, _, s, hv, hm, _, hd⟩ := Set.mem_iUnion₂.mp ha
  refine ⟨v, s, hv, hm, fun u i hu he => ?_⟩
  rw [hd]
  by_cases h : gain u i ≤ 0
  · exact h.trans (Finset.le_max' _ _ h₀)
  have hb : u ≤ z := by
    have hl := side_envelope u i
    rw [he] at hl
    have hq := gain_le_iff_products.mp ((gain_zero u).trans_le (le_of_not_ge h))
    simp [oddSteps] at hq
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hq).trans hl) (Nat.two_pow_pos i)
  have hh : ∃ j : ℕ, shortcut^[j] u = z := ⟨i, he⟩
  have hj := Nat.find_spec hh
  apply (earlier_arrival_gain hu (Nat.find_min' hh he) (he.trans hj.symm)).trans
  apply Finset.le_max'
  exact hf.mem_toFinset.mpr (Set.mem_biUnion (Set.mem_Iic.mpr hb)
    ⟨Nat.find hh, hu, hj, fun j hlt => Nat.find_min hh hlt, rfl⟩)

end FormalDerivativeCollatz.Coupling
