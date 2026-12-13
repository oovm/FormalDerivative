import FormalDerivativeRiemann.DedekindBandOscillation

/-! The direction is fixed before the threshold. Endpoints can move simultaneously through two intervals of power length on the same scale. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem primeBand_direction {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a : ℝ} (ha : 1/2 < a) (hρ : a < ρ.re) :
    ∃ positive : Bool, ∀ C : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
      ∃ i, n/2 ≤ i ∧ i ≤ n ∧ C * (n:ℝ)^(a-1) <
        if positive then primeBandError K i - primeBandError K (n/2)
        else primeBandError K (n/2) - primeBandError K i := by
  by_cases h : ∀ C : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
      ∃ i, n/2 ≤ i ∧ i ≤ n ∧ C * (n:ℝ)^(a-1) <
        primeBandError K i - primeBandError K (n/2)
  · exact ⟨true,h⟩
  push Not at h
  obtain ⟨D,M,hM⟩ := h
  refine ⟨false,fun C N => ?_⟩
  obtain ⟨n,hn,hn2,i,hi,hi',he⟩ := primeBand_oscillation K hz hlt ha hρ (max C D) (max N M)
  obtain ⟨hn',hm⟩ := max_le_iff.mp hn
  refine ⟨n,hn',hn2,i,hi,hi',?_⟩
  have hp := Real.rpow_nonneg (Nat.cast_nonneg n) (a-1)
  have hl := (hM n hm hn2 i hi hi').trans (mul_le_mul_of_nonneg_right (le_max_right C D) hp)
  rcases lt_abs.mp he with h1|h1
  · exact False.elim (hl.not_gt h1)
  · simp only [Bool.false_eq_true,↓reduceIte]
    linarith only [h1,mul_le_mul_of_nonneg_right (le_max_left C D) hp]

noncomputable def bandRadius (n : ℕ) (a : ℝ) := ⌊(n:ℝ)^a/12⌋₊

theorem bandRadius_le {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : a ≤ 1) :
    12 * bandRadius n a ≤ n := by
  have hv := Nat.floor_le (show 0 ≤ (n:ℝ)^a/12 by positivity)
  have hpow := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1 ≤ n by omega)) ha
  rw [Real.rpow_one] at hpow
  unfold bandRadius
  exact_mod_cast (show 12 * (⌊(n:ℝ)^a/12⌋₊:ℝ) ≤ n by linarith)

theorem primeBand_shift {a : ℝ} {n i j : ℕ} (hn : 2 ≤ n) (hi : n ≤ 6*i)
    (hij : i ≤ j) (hl : j ≤ i + 2*bandRadius n a) :
    primeBandError K i - primeBandError K j ≤ (n:ℝ)^(a-1) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hip : 0 < i := by omega
  have hrad : (bandRadius n a : ℝ) ≤ (n:ℝ)^a/12 := Nat.floor_le (by positivity)
  have hl' : (j:ℝ) ≤ i + 2*(bandRadius n a:ℝ) := by exact_mod_cast hl
  have hi' : (n:ℝ) ≤ 6*i := by exact_mod_cast hi
  refine (primeBand_drift K hip hij).trans ?_
  rw [Real.rpow_sub_one hp.ne',div_le_div_iff₀ (by positivity) hp]
  linarith only [mul_le_mul_of_nonneg_right hl' hp.le,mul_le_mul_of_nonneg_right hrad hp.le,
    mul_le_mul_of_nonneg_left hi' (Real.rpow_nonneg hp.le a)]

end FormalDerivativeRiemann.Dedekind
