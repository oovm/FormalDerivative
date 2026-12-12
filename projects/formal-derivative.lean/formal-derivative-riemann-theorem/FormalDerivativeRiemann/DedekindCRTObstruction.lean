import FormalDerivativeRiemann.DedekindSplitCRT

/-!
# 中心化的双素数读数：下界无条件成立，右侧零点迫使上界反复失效
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset NumberField Complex Filter Topology Asymptotics MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem splitDiagonal_rpow {a : ℝ} (ha : 1/2 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n →
      splitDiagonal K n ≤ D * ((n : ℝ)^a)^2 := by
  let ε := a+a-1
  have he : 0 < ε := by unfold ε; linarith
  let L := (Module.finrank ℚ K : ℝ)^2 * Real.log 4
  have hL : 0 ≤ L := mul_nonneg (sq_nonneg _) (Real.log_nonneg (by norm_num))
  refine ⟨L / ε, div_nonneg hL he.le, fun n hn => ?_⟩
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hw : (n : ℝ) * (n : ℝ)^ε = ((n : ℝ)^a)^2 := by
    rw [sq, ← Real.rpow_add hp, show a+a = 1 + ε by unfold ε; ring,
      Real.rpow_add hp, Real.rpow_one]
  refine (splitDiagonal_le K hn).trans ?_
  calc
    L * n * Real.log n ≤ L * n * ((n : ℝ)^ε / ε) :=
      mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hp.le he) (mul_nonneg hL hp.le)
    _ = _ := by rw [← hw]; ring

theorem centeredCRT_lower {n : ℕ} (hn : 1 ≤ n) :
    -((Module.finrank ℚ K : ℝ)^2 * Real.log 4 * n * Real.log n) ≤ centeredCRT K n := by
  linarith only [splitDiagonal_le K hn, centeredCRT_identity K n, sq_nonneg ‖degreeOneError K n‖]

theorem centeredCRT_exceeds {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a : ℝ} (ha : 1/2 < a) (hρ : a < ρ.re) (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ C * ((n : ℝ)^a)^2 < centeredCRT K n := by
  obtain ⟨D,_,hD⟩ := splitDiagonal_rpow K ha
  obtain ⟨n,hn,h⟩ := degreeOneError_exceeds K hz hlt ha hρ (Real.sqrt (C+D)) (max N 1)
  obtain ⟨hn',hn1⟩ := max_le_iff.mp hn
  have hCD : C + D ≤ Real.sqrt (C+D)^2 := by
    rcases le_total 0 (C+D) with hp | hm
    · exact (Real.sq_sqrt hp).symm.le
    · exact hm.trans (sq_nonneg _)
  have hh := pow_lt_pow_left₀ h (by positivity) (by decide : (2 : ℕ) ≠ 0)
  rw [mul_pow, ← centeredCRT_identity] at hh
  have ht := (mul_le_mul_of_nonneg_right hCD (sq_nonneg ((n : ℝ)^a))).trans_lt hh
  rw [add_mul] at ht
  exact ⟨n,hn',by linarith only [ht,hD n hn1]⟩

theorem centeredCRT_right_half_exclusion
    (h : ∀ a : ℝ, 1/2 < a → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      centeredCRT K n ≤ C * ((n : ℝ)^a)^2)
    {ρ : ℂ} (hr : 1/2 < ρ.re) (hne : ρ ≠ 1) : continuedZeta K ρ ≠ 0 := by
  rcases lt_or_ge ρ.re 1 with hlt | hge
  · intro hz
    obtain ⟨a,ha,hρ⟩ := exists_between hr
    obtain ⟨C,hC⟩ := h a ha
    obtain ⟨N,hN⟩ := eventually_atTop.mp hC
    obtain ⟨n,hn,h'⟩ := centeredCRT_exceeds K hz hlt ha hρ C N
    exact (not_lt_of_ge (hN n hn)) h'
  exact continuedZeta_ne_zero_of_one_le K hge hne

end FormalDerivativeRiemann.Dedekind
