import FormalDerivativeCollatz.ExactArrival
import FormalDerivativeCollatz.TriadicSection

/-! The stronger section only admits points with a genuine history
below their own height (ties allowed, so short cycles are retained). -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

def HistoryPeak (y : ℕ) : Prop :=
  y = 1 ∨ ∃ p, 2*3^(5*p) ≤ y ∧ y < 486*3^(5*p) ∧ CappedArrival p (y+1) y

theorem HistoryPeak.subset {y : ℕ} (hy : HistoryPeak y) : TriadicPeak y := by
  rcases hy with h|⟨p,hl,hu,hc⟩
  · exact Or.inl h
  · exact Or.inr ⟨p,mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hu⟩,hc.residue⟩⟩

variable {x a : ℕ → ℕ}

theorem high_exact_arrival (h : ∀ k, 2^a k*x (k+1) = 3*x k+1) (ho : ∀ k, Odd (x k))
    {p : ℕ} (hp : x 0 < p) (hh : ∃ t, 2*3^(5*p) ≤ x t) :
    ∃ t, (∀ j < t, x j < 2*3^(5*p)) ∧ ExactArrival p (x t) ∧ HistoryPeak (x t) := by
  classical
  let t := Nat.find hh
  have hy : 2*3^(5*p) ≤ x t := Nat.find_spec hh
  have hl (j : ℕ) (hj : j < t) : x j < 2*3^(5*p) := lt_of_not_ge (Nat.find_min hh hj)
  have ht : 5*p ≤ t := by
    by_contra! he
    have hb := shifted_orbit_envelope x a h ho (5*p) t he.le
    have hs : x 0 + 1 ≤ 2^(5*p) :=
      (show x 0 + 1 ≤ 5*p by omega).trans (Nat.lt_two_pow_self (n := 5*p)).le
    have hu := hb.trans (Nat.mul_le_mul_left _ hs)
    rw [mul_comm (3^(5*p))] at hu
    have := Nat.le_of_mul_le_mul_left hu (Nat.two_pow_pos _)
    omega
  have ha := arrival_of_crossing h ho ht hl hy (by omega)
  have hu := (mem_Ico.mp (mem_filter.mp ha).1).2
  have hw (j : ℕ) (hj : j < 5*p) : x (t-5*p+j) < 2*3^(5*p) := hl _ (by omega)
  refine ⟨t,hl,⟨hy,capped_at_time h ho ht hy (by omega) hw⟩,
    Or.inr ⟨p,hy,by omega,capped_at_time h ho ht hy le_rfl ?_⟩⟩
  intro j hj
  exact (hw j hj).trans_le (by omega)

theorem bounded_history_peak (h : ∀ k, 2^a k*x (k+1) = 3*x k+1) (ho : ∀ k, Odd (x k))
    (B : ℕ) (hb : ∀ k, x k ≤ B) : ∃ t, HistoryPeak (x t) := by
  induction B generalizing x a with
  | zero =>
    have := Nat.odd_iff.mp (ho 0)
    have := hb 0
    omega
  | succ B ih =>
    by_contra hn
    have lower (j : ℕ) : x (B+1+j) ≤ B := by
      by_contra! hg
      let t := B+1+j
      have ht : x t = B+1 := le_antisymm (hb _) hg
      have hne : x t ≠ 1 := fun e => hn ⟨t,Or.inl e⟩
      obtain ⟨p,hl,hu⟩ := peak_height_index (show 2 ≤ x t by omega)
      have hi : 5*p ≤ t := by
        have hh : 5*p < 3^(5*p) := Nat.lt_pow_self (by decide)
        unfold t at *
        omega
      have he := capped_at_time (H := x t+1) h ho hi hl le_rfl
        (fun j _ => Nat.lt_succ_of_le ((hb _).trans ht.ge))
      exact hn ⟨t,Or.inr ⟨p,hl,hu,he⟩⟩
    obtain ⟨t,he⟩ := ih (x := fun j => x (B+1+j)) (a := fun j => a (B+1+j))
      (fun j => by rw [← add_assoc]; exact h _) (fun j => ho _) lower
    exact hn ⟨B+1+t,he⟩

theorem history_peak_section : OddSection HistoryPeak := by
  intro x a h ho
  by_cases hb : ∃ B, ∀ k, x k ≤ B
  · obtain ⟨B,hB⟩ := hb
    exact bounded_history_peak h ho B hB
  push Not at hb
  let p := x 0+1
  obtain ⟨t,ht⟩ := hb (2*3^(5*p))
  obtain ⟨j,_,_,hj⟩ := high_exact_arrival h ho (show x 0 < p by omega) ⟨t,ht.le⟩
  exact ⟨j,hj⟩

theorem integerCollatz_iff_history_peak_descent : IntegerCollatz ↔ SectionDescent HistoryPeak :=
  history_peak_section.collatz_iff_descent

theorem no_escape_iff_history_peak_contraction : NoSummableEscape ↔ SectionContraction HistoryPeak :=
  history_peak_section.no_escape_iff_contraction

end FormalDerivativeCollatz
