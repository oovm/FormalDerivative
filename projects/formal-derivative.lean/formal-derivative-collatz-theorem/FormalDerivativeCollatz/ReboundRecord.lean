import FormalDerivativeCollatz.ReboundLength

/-! Rebounds from a record keep making records. Their intervening
drops cannot be alternate history hits above the small strip. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {x a : ℕ → ℕ} {m n : ℕ}

theorem ReboundRun.record (hr : ReboundRun x m n)
    (hm : ∀ j < m, x j ≤ x m) : ∀ j < m+2*n, x j ≤ x (m+2*n) := by
  induction n with
  | zero => simpa using hm
  | succ n ih =>
    have hp := hr n (by omega)
    have hi := ih (fun j hj => hr j (by omega))
    rw [show m+2*(n+1) = m+2*n+2 by omega]
    intro j hj
    rcases lt_trichotomy j (m+2*n) with h|h|h
    · exact (hi j h).trans hp.2
    · rw [h]; exact hp.2
    · rw [show j = m+2*n+1 by omega]; exact hp.1.le.trans hp.2

theorem ReboundRun.history (hr : ReboundRun x m n)
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (ht : x m < 3^(m+1)) (hm : ∀ j < m, x j ≤ x m) :
    HistoryPeak (x (m+2*n)) :=
  history_record h ho ht (by omega) (hr.record hm)

theorem ReboundRun.first_returns (hr : ReboundRun x m n)
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (ht : x m < 3^(m+1)) (hm : ∀ j < m, x j ≤ x m) (hl : 648 ≤ x m) :
    ∀ j < n, let t := m+2*j
             HistoryPeak (x t) ∧ x (t+1) < x t ∧ ¬ HistoryPeak (x (t+1)) ∧
             HistoryPeak (x (t+2)) ∧ x t < x (t+2) := by
  intro j hj
  dsimp only
  have hjr : ReboundRun x m j := fun i hi => hr i (by omega)
  have hjs : ReboundRun x m (j+1) := fun i hi => hr i (by omega)
  have hgt : x m ≤ x (m+2*j) := by
    by_cases hz : j = 0
    · simp [hz]
    exact hjr.record hm m (by omega)
  obtain ⟨he,_,hg⟩ := rebound_shift h ho (hr j hj)
  refine ⟨hjr.history h ho ht hm,(hr j hj).1,quarter_step_not_history he (by omega),?_,hg⟩
  rw [show m+2*j+2 = m+2*(j+1) by omega]
  exact hjs.history h ho ht hm

end FormalDerivativeCollatz
