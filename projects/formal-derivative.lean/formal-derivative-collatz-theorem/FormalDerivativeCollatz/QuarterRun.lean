import FormalDerivativeCollatz.HistoryLastStep

/-! A run of exponent two contracts in the coordinate x-1. Its
numerator also keeps the trajectory out of the small exceptional strip. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {x : ℕ → ℕ} {N : ℕ}

theorem quarter_run_transport (hx : 1 < x 0)
    (h : ∀ j < N, 4*x (j+1) = 3*x j+1) (j : ℕ) (hj : j ≤ N) :
    1 < x j ∧ 4^j*(x j-1) = 3^j*(x 0-1) := by
  induction j with
  | zero => simp [hx]
  | succ j ih =>
    obtain ⟨hl,he⟩ := ih (by omega)
    have hs := h j hj
    have ht : 4*(x (j+1)-1) = 3*(x j-1) := by omega
    refine ⟨by omega,?_⟩
    rw [pow_succ,mul_assoc,ht,mul_left_comm,he,← mul_assoc,← pow_succ']

theorem quarter_run_avoids_history (hx : 1000000 ≤ x 0)
    (h : ∀ j < N, 4*x (j+1) = 3*x j+1) :
    ∀ j < N, x (j+1) < x j ∧ 486 ≤ x (j+1) ∧ ¬ HistoryPeak (x (j+1)) := by
  intro j hj
  have hs := h j hj
  obtain ⟨hl,he⟩ := quarter_run_transport (by omega : 1 < x 0) h (j+1) hj
  have hh : 486 ≤ x (j+1) := by
    rcases le_or_gt 6 (j+1) with hu|hu
    · have hd : 3^(j+1) ∣ x (j+1)-1 := by
        apply (((show Nat.Coprime 3 4 by decide).pow_left (j+1)).pow_right (j+1)).dvd_of_dvd_mul_left
        rw [he]
        exact dvd_mul_right _ _
      have hp := (Nat.pow_le_pow_right (by decide : 0 < 3) hu).trans
        (Nat.le_of_dvd (by omega) hd)
      norm_num at hp
      omega
    · have ha := Nat.mul_le_mul_right (x (j+1)-1)
        (Nat.pow_le_pow_right (by decide : 0 < 4) (show j+1 ≤ 5 by omega))
      have hb := Nat.mul_le_mul_right (x 0-1) (Nat.one_le_pow (j+1) 3 (by decide))
      norm_num at ha hb
      omega
  exact ⟨by omega,hh,quarter_step_not_history hs hh⟩

end FormalDerivativeCollatz
