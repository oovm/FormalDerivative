import FormalDerivativeCollatz.CoupledTernaryFiber

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- In at most four inverse steps we can add one odd input while
keeping the new source a unit modulo three. -/
theorem unit_predecessor {z : ℕ} (hz : z%3 ≠ 0) :
    ∃ v k : ℕ, v%3 ≠ 0 ∧ k ≤ 4 ∧ shortcut^[k] v = z ∧ oddSteps k v = 1 := by
  have aux (d : ℕ) (hd : d ≤ 3) (ha : (2^(d+1)*z)%3 = 1)
      (hb : (2^(d+1)*z)%9 ≠ 1) :
      ∃ v k : ℕ, v%3 ≠ 0 ∧ k ≤ 4 ∧ shortcut^[k] v = z ∧ oddSteps k v = 1 := by
    let v := (2^(d+1)*z-1)/3
    have he : 3*v+1 = 2^(d+1)*z := by unfold v; omega
    have hv : v%3 ≠ 0 := by omega
    rw [pow_succ', mul_assoc] at he
    have ho : v%2 = 1 := by omega
    have ht : shortcut v = 2^d*z := by simp [shortcut, ho]; omega
    refine ⟨v, d+1, hv, by omega, ?_, ?_⟩
    · rw [iterate_succ_apply, ht, shortcut_even_run]
    · rw [oddSteps_head, ht, oddSteps_even_run, ho, add_zero]
  by_cases h : z%3 = 1
  · by_cases h' : z%9 = 7
    · exact aux 3 (by decide) (by norm_num; omega) (by norm_num; omega)
    exact aux 1 (by decide) (by norm_num; omega) (by norm_num; omega)
  by_cases h' : z%9 = 5
  · exact aux 2 (by decide) (by norm_num; omega) (by norm_num; omega)
  exact aux 0 (by decide) (by norm_num; omega) (by norm_num; omega)

theorem arrival_exists_unit {z : ℕ} (hz : z%3 ≠ 0) (b : ℕ) :
    ∃ s ≤ 4*b, Arrival z s b := by
  induction b generalizing z with
  | zero => exact ⟨0, by omega, z, by omega, rfl, rfl⟩
  | succ b ih =>
    obtain ⟨w, k, hw, hk, he, ho⟩ := unit_predecessor hz
    obtain ⟨s, hs, v, hv, hm, hb⟩ := ih hw
    refine ⟨s+k, by omega, v, hv, ?_, ?_⟩
    · rw [add_comm, iterate_add_apply, hm, he]
    · rw [oddSteps_concat, hm, hb, ho]

end FormalDerivativeCollatz.Coupling
