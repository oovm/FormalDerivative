import FormalDerivativeCollatz.ArrivalPeaks
import FormalDerivativeCollatz.OddSection

/-! One arithmetic section catches both unbounded paths and bounded
tails. No assumption on the size, period or first passage time is used. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {x a : ℕ → ℕ}

theorem high_arrival (h : ∀ k, 2^a k*x (k+1) = 3*x k+1) (ho : ∀ k, Odd (x k))
    {p : ℕ} (hp : x 0 < p) (hh : ∃ t, 2*3^(5*p) ≤ x t) :
    ∃ t, x t ∈ arrivalStrip p ∧ x t ∈ peakStrip p := by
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
  obtain ⟨hb,hw⟩ := mem_filter.mp ha
  have hu := (mem_Ico.mp hb).2
  exact ⟨t,ha,mem_filter.mpr ⟨mem_Ico.mpr ⟨hy,by omega⟩,hw⟩⟩

theorem bounded_peak (h : ∀ k, 2^a k*x (k+1) = 3*x k+1) (ho : ∀ k, Odd (x k))
    (B : ℕ) (hb : ∀ k, x k ≤ B) : ∃ t, TriadicPeak (x t) := by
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
      have he := peak_of_block h ho hi hl hu ((hb _).trans ht.ge)
      exact hn ⟨t,Or.inr ⟨p,he⟩⟩
    obtain ⟨t,he⟩ := ih (x := fun j => x (B+1+j)) (a := fun j => a (B+1+j))
      (fun j => by rw [← add_assoc]; exact h _) (fun j => ho _) lower
    exact hn ⟨B+1+t,he⟩

theorem triadic_peak_section : OddSection TriadicPeak := by
  intro x a h ho
  by_cases hb : ∃ B, ∀ k, x k ≤ B
  · obtain ⟨B,hB⟩ := hb
    exact bounded_peak h ho B hB
  push Not at hb
  let p := x 0+1
  obtain ⟨t,ht⟩ := hb (2*3^(5*p))
  obtain ⟨j,_,hj⟩ := high_arrival h ho (show x 0 < p by omega) ⟨t,ht.le⟩
  exact ⟨j,Or.inr ⟨p,hj⟩⟩

theorem integerCollatz_iff_triadic_descent : IntegerCollatz ↔ SectionDescent TriadicPeak :=
  triadic_peak_section.collatz_iff_descent

theorem no_escape_iff_triadic_contraction : NoSummableEscape ↔ SectionContraction TriadicPeak :=
  triadic_peak_section.no_escape_iff_contraction

end FormalDerivativeCollatz
