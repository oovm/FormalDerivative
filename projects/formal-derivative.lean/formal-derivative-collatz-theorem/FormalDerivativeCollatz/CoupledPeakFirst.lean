import FormalDerivativeCollatz.CoupledPeakTarget
import FormalDerivativeCollatz.CoupledMiddleFirst

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem first_via_power {n a h q : ℕ} (hh : 3 ≤ h) (hq : q ≤ a)
    (he : ordinary^[a] n = 2^h) (ho : ordinaryOdds a n = q) :
    FineFirst n (a+h-q) ∧ oddSteps (a+h-q) n = q := by
  have ht : ordinary^[a+h] n = 1 := by
    rw [add_comm,iterate_add_apply,he]
    simpa using ordinary_even_run h 1
  have hf : ∀ i < a+h, ordinary^[i] n ≠ 1 := by
    intro i hi hj
    by_cases hl : i ≤ a
    · have hc (k : ℕ) : ordinary^[k] 1 = 1 ∨ ordinary^[k] 1 = 2 ∨ ordinary^[k] 1 = 4 := by
        induction k with
        | zero => exact Or.inl rfl
        | succ k ih =>
          rw [iterate_succ_apply']
          rcases ih with h|h|h <;> rw [h] <;> decide
      have hs := hc (a-i)
      have ha : ordinary^[a-i] 1 = 2^h := by
        rw [← hj,← iterate_add_apply,Nat.sub_add_cancel hl,he]
      have hb := Nat.pow_le_pow_right (by decide : 0 < 2) hh
      omega
    · let j := i-a
      have hj' : j < h := by unfold j; omega
      have hk : ordinary^[j] (2^h) = 1 := by
        rw [← he,← iterate_add_apply,show j+a = i by unfold j; omega,hj]
      rw [← Nat.add_sub_of_le hj'.le,pow_add,ordinary_even_run] at hk
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ h-j by omega)
      omega
  have hm : ordinaryOdds (a+h) n = q := by
    rw [ordinaryOdds_concat,ho,he,← mul_one (2^h),even_run_count,add_zero]
  obtain ⟨k,hk,hc,h₁,h₂⟩ := ordinary_first_hit_counts ht hf
  rw [show a+h-q = k by omega]
  exact ⟨⟨h₁,h₂⟩,by omega⟩

end FormalDerivativeCollatz.Coupling
