import FormalDerivativeRiemann.DedekindFrobRealCells

/-! Keep the very same primes after changing from logarithmic to multiplicative coordinates. -/
namespace FormalDerivativeRiemann.Dedekind
open Finset FormalDerivativeElementary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096


theorem real_cell_prime_filter {B m : ℕ} (hb : 0 < B) (hm : 0 < m)
    {s : ℝ} (hs : 0 < s) (N : ℕ) (L r : ℝ) (c : ℕ → ℝ) (f : ℕ → ℤ) :
    (commonPrimeSample B m).filter (fun p : ℕ =>
      s / ((m:ℝ)^2 * (B:ℝ)^100) * p ∈ realLiftCells N L r c f) =
    (commonPrimeSample B m).filter (fun p : ℕ =>
      Real.log p - logPrimeScale B m + Real.log s ∈ bufferedLogCells N L r c f) := by
  refine filter_congr fun p hp => ?_
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hp).2.pos
  have hX : 0 < (m:ℝ)^2 * (B:ℝ)^100 := by positivity
  rw [realLiftCells.mem_iff (mul_pos (div_pos hs hX) hp'),
    Real.log_mul (div_pos hs hX).ne' hp'.ne',Real.log_div hs.ne' hX.ne',logPrimeScale]
  rw [show Real.log s - Real.log ((m:ℝ)^2*(B:ℝ)^100) + Real.log p =
    Real.log p - Real.log ((m:ℝ)^2*(B:ℝ)^100) + Real.log s by ring]

theorem real_cell_all_primes {B m : ℕ} {s : ℝ} {A : Set ℝ}
    (hb : 1 ≤ (B:ℝ)) (hm : 0 < m) (hs : s ∈ Set.Icc 1 (B:ℝ))
    (ha : A ⊆ Set.Icc (1/(B:ℝ)) B) (p : ℕ) :
    p ∈ (commonPrimeSample B m).filter (fun p : ℕ =>
      s / ((m:ℝ)^2 * (B:ℝ)^100) * p ∈ A) ↔
    p.Prime ∧ s / ((m:ℝ)^2 * (B:ℝ)^100) * p ∈ A := by
  rw [mem_filter,commonPrimeSample,mem_filter,mem_Icc]
  refine ⟨fun h => ⟨h.1.2,h.2⟩,?_⟩
  rintro ⟨hpr,hh⟩
  have bp := zero_lt_one.trans_le hb
  have sp := zero_lt_one.trans_le hs.1
  have hX : 0 < (m:ℝ)^2 * (B:ℝ)^100 := by positivity
  obtain ⟨hl,hu⟩ := ha hh
  rw [div_mul_eq_mul_div] at hl hu
  have hl' := (div_le_div_iff₀ bp hX).mp hl
  have hu' := (div_le_iff₀ hX).mp hu
  have pp : 0 ≤ (p:ℝ) := Nat.cast_nonneg p
  refine ⟨⟨⟨?_,?_⟩,hpr⟩,hh⟩
  · have ht : (m:ℝ)^2 * (B:ℝ)^98 * ((B:ℝ)*B) ≤ (p:ℝ) * ((B:ℝ)*B) := by
      calc
        _ = 1 * ((m:ℝ)^2 * (B:ℝ)^100) := by ring
        _ ≤ _ := hl'
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs.2 pp) bp.le
        _ = _ := by ring
    exact_mod_cast (le_of_mul_le_mul_right ht (mul_pos bp bp))
  · have ht : (p:ℝ) ≤ (m:ℝ)^2 * (B:ℝ)^101 := by
      calc
        _ ≤ s*p := le_mul_of_one_le_left pp hs.1
        _ ≤ _ := hu'
        _ = _ := by ring
    exact_mod_cast ht

end FormalDerivativeRiemann.Dedekind
