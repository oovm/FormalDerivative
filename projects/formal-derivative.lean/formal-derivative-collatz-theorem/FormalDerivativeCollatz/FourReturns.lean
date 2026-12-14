import FormalDerivativeCollatz.HistoryTriple

/-! Four-step upward first returns survive deletion of immediate
rebounds. The final two exponents ensure membership at the last hit. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 1200000

def fourWord : ℕ → List ℕ
  | 0 => [2,2]
  | n+1 => 2 :: 2 :: 1 :: 1 :: fourWord n

def FourReturns (x : ℕ → ℕ) (m : ℕ) : ℕ → Prop
  | 0 => ExitPeak (x m)
  | n+1 => ExitPeak (x m) ∧
      (∀ j, 0 < j → j < 4 → x (m+j) < x m ∧ ¬ HistoryPeak (x (m+j))) ∧
      x m < x (m+4) ∧ FourReturns x (m+4) n

variable {x a : ℕ → ℕ}

private theorem two_drops_exit (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {m : ℕ} (hp : HistoryPeak (x m)) (hb : a (m+1) = 2) :
    ExitPeak (x m) := by
  refine ⟨hp,fun hd => ?_⟩
  have := ((rebound_pair h ho m).mp ((rebound_digit h ho m).mpr hd)).2
  omega

theorem four_returns_of_word (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) {m n : ℕ} (hl : 1000 ≤ x m) (ht : x m < 3^(m+1))
    (hm : ∀ j < m, x j ≤ x m) (hw : branchBlock a m (fourWord n).length = fourWord n) :
    FourReturns x m n := by
  have hp := history_record h ho ht le_rfl hm
  induction n generalizing m with
  | zero =>
    simp only [fourWord,List.length_cons,List.length_nil,branchBlock,List.cons.injEq,and_true] at hw
    exact two_drops_exit h ho hp hw.2
  | succ n ih =>
    simp only [fourWord,List.length_cons,branchBlock,List.cons.injEq] at hw
    obtain ⟨ha,hb,hc,hd,hw⟩ := hw
    have h1 := h m
    have h2 : 2^a (m+1)*x (m+2) = 3*x (m+1)+1 := h (m+1)
    have h3 : 2^a (m+2)*x (m+3) = 3*x (m+2)+1 := h (m+2)
    have h4 : 2^a (m+3)*x (m+4) = 3*x (m+3)+1 := h (m+3)
    change a (m+2) = 1 at hc
    change a (m+3) = 1 at hd
    rw [ha,show (2:ℕ)^2 = 4 by decide] at h1
    rw [hb,show (2:ℕ)^2 = 4 by decide] at h2
    rw [hc,pow_one] at h3
    rw [hd,pow_one] at h4
    have hg : x m < x (m+4) := by omega
    refine ⟨two_drops_exit h ho hp hb,?_,hg,?_⟩
    · intro j hj hj'
      rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl
      · exact ⟨by omega,quarter_step_not_history h1 (by omega)⟩
      · exact ⟨by omega,quarter_step_not_history h2 (by omega)⟩
      · exact ⟨by omega,history_triple_obstruction h1 h2 h3 (by omega)⟩
    · have hr (j : ℕ) (hj : j < m+4) : x j ≤ x (m+4) := by
        by_cases he : j < m
        · exact (hm j he).trans hg.le
        rcases (show j = m ∨ j = m+1 ∨ j = m+2 ∨ j = m+3 by omega) with
          rfl|rfl|rfl|rfl <;> omega
      exact ih (m := m+4) (by omega) (history_time_bound h ht (by omega)) hr hw
        (history_record h ho ht (by omega) hr)

end FormalDerivativeCollatz
