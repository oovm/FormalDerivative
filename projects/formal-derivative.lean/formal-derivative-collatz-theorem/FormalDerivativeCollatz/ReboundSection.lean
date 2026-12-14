import FormalDerivativeCollatz.ReboundRecord

/-! Removing every immediate rebound start still leaves an odd section.
A recurrent maximum handles bounded orbits; a record followed to its
first non-rebounding successor handles unbounded orbits. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000

def ExitPeak (y : ℕ) : Prop := HistoryPeak y ∧ ¬ 16 ∣ y+7

variable {x a : ℕ → ℕ}

theorem bounded_exit_peak (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (B : ℕ) (hb : ∀ i, x i ≤ B) : ∃ t, ExitPeak (x t) := by
  induction B generalizing x a with
  | zero =>
    have := Nat.odd_iff.mp (ho 0)
    have := hb 0
    omega
  | succ B ih =>
    by_cases he : ∃ t ≥ B+1, x t = B+1
    · obtain ⟨t,ht,hx⟩ := he
      have hlo : x t < 3^(t+1) := by
        have : t+1 < 3^(t+1) := Nat.lt_pow_self (by decide)
        omega
      refine ⟨t,history_record h ho hlo le_rfl (fun j _ => (hb j).trans hx.ge),?_⟩
      intro hd
      have hg := (rebound_shift h ho ((rebound_digit h ho t).mpr hd)).2.2
      have := hb (t+2)
      omega
    · have hl (j : ℕ) : x (B+1+j) ≤ B := by
        have := hb (B+1+j)
        exact Nat.le_of_lt_succ (lt_of_le_of_ne this (fun e => he ⟨B+1+j,by omega,e⟩))
      obtain ⟨j,hj⟩ := ih (x := fun j => x (B+1+j)) (a := fun j => a (B+1+j))
        (fun j => by rw [← add_assoc]; exact h _) (fun _ => ho _) hl
      exact ⟨B+1+j,hj⟩

theorem high_exit_peak (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {p : ℕ} (hp : x 0 < p) (hh : ∃ t, 2*3^(5*p) ≤ x t) :
    ∃ t, 2*3^(5*p) ≤ x t ∧ ExitPeak (x t) := by
  obtain ⟨m,hm,ha,_⟩ := high_exact_arrival h ho hp hh
  have hu := (mem_Ico.mp (mem_filter.mp (ha.mem_strip (by omega))).1).2
  have htime : 5*p ≤ m := by
    by_contra! hl
    have hs := shifted_orbit_envelope x a h ho (5*p) m hl.le
    have h0 : x 0+1 ≤ 2^(5*p) :=
      (show x 0+1 ≤ 5*p by omega).trans (Nat.lt_two_pow_self (n := 5*p)).le
    have hb := hs.trans (Nat.mul_le_mul_left _ h0)
    rw [mul_comm (3^(5*p))] at hb
    have := Nat.le_of_mul_le_mul_left hb (Nat.two_pow_pos _)
    have := ha.1
    omega
  have ht : x m < 3^(m+1) := by
    rw [pow_succ']
    exact hu.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) htime))
  have hr (j : ℕ) (hj : j < m) := (hm j hj).le.trans ha.1
  obtain ⟨n,hn,hd⟩ := rebound_exit h ho m
  refine ⟨m+2*n,ha.1.trans ?_,hn.history h ho ht hr,hd⟩
  by_cases hz : n = 0
  · simp [hz]
  exact hn.record hr m (by omega)

theorem exit_peak_section : OddSection ExitPeak := by
  intro x a h ho
  by_cases hb : ∃ B, ∀ i, x i ≤ B
  · obtain ⟨B,hB⟩ := hb
    exact bounded_exit_peak h ho B hB
  push Not at hb
  obtain ⟨j,hj⟩ := hb (2*3^(5*(x 0+1)))
  obtain ⟨t,_,ht⟩ := high_exit_peak h ho (Nat.lt_succ_self _) ⟨j,hj.le⟩
  exact ⟨t,ht⟩

theorem integerCollatz_iff_exit_peak_descent : IntegerCollatz ↔ SectionDescent ExitPeak :=
  exit_peak_section.collatz_iff_descent

theorem no_escape_iff_exit_peak_contraction : NoSummableEscape ↔ SectionContraction ExitPeak :=
  exit_peak_section.no_escape_iff_contraction

end FormalDerivativeCollatz
