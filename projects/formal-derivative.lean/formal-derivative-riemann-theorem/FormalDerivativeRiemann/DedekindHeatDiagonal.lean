import FormalDerivativeRiemann.DedekindSquareSum

/-!
# 平滑和的对角项不可能产生右半带零点所需的增长
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def heatDiagonal (t : ℝ) := ∑' n, ‖heatTerm K n t‖ ^ 2

theorem heatTerm_rpow_le {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ‖heatTerm K n t‖ ≤ ‖LSeries.term (primeDeviation K) (a : ℂ) n‖ * t ^ (-a) := by
  by_cases hn : n = 0
  · simp [hn, heatTerm, heatCoeff]
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hle : ((n : ℝ) * t) ^ a ≤ Real.exp ((n : ℝ) * t) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rcases le_total ((n : ℝ) * t) 1 with h | h
    · exact (Real.rpow_le_one (by positivity) h ha).trans (by linarith [mul_pos hp ht])
    · calc
        _ ≤ ((n : ℝ) * t) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h ha'
        _ ≤ _ := by rw [Real.rpow_one]; linarith
  rw [heatTerm, heatCoeff, ite_eq_right hn, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul, Real.exp_neg,
    LSeries.norm_term_eq, ite_eq_right hn, ofReal_re, Real.rpow_neg ht.le, div_eq_mul_inv,
    mul_assoc, ← mul_inv, ← Real.mul_rpow hp.le ht.le]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hle) (norm_nonneg _)

theorem heatDiagonal_bound {a : ℝ} (ha : 1/2 < a) (ha' : a ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 < t → heatDiagonal K t ≤ D * (t ^ (-a)) ^ 2 := by
  have hs := deviation_square_summable K ha
  refine ⟨∑' n, ‖LSeries.term (primeDeviation K) (a : ℂ) n‖ ^ 2,
    tsum_nonneg (fun _ => sq_nonneg _), fun t ht => ?_⟩
  have h (n : ℕ) : ‖heatTerm K n t‖ ^ 2 ≤
      ‖LSeries.term (primeDeviation K) (a : ℂ) n‖ ^ 2 * (t ^ (-a)) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (heatTerm_rpow_le K (by linarith) ha' ht n) 2
  have hr := hs.mul_right ((t ^ (-a)) ^ 2)
  rw [← tsum_mul_right]
  exact (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) h hr).tsum_le_tsum h hr

noncomputable def heatCross (t : ℝ) : ℝ := ‖primeHeat K t‖ ^ 2 - heatDiagonal K t

theorem heatCross_exceeds {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a : ℝ} (ha : 1/2 < a) (hρ : a < ρ.re) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ C * (t ^ (-a)) ^ 2 < heatCross K t := by
  obtain ⟨D,_,hD⟩ := heatDiagonal_bound K ha (hρ.trans hlt).le
  obtain ⟨t,ht,htδ,h⟩ := primeHeat_exceeds K hz hlt (by linarith : 0 ≤ a) hρ
    (Real.sqrt (C+D)) hδ
  have hCD : C + D ≤ Real.sqrt (C + D) ^ 2 := by
    rcases le_total 0 (C + D) with hp | hn
    · exact (Real.sq_sqrt hp).symm.le
    · exact hn.trans (sq_nonneg _)
  have hsq := pow_lt_pow_left₀ h (by positivity) (by decide : (2 : ℕ) ≠ 0)
  rw [mul_pow] at hsq
  refine ⟨t,ht,htδ,?_⟩
  rw [heatCross, lt_sub_iff_add_lt]
  calc
    _ ≤ C * (t ^ (-a)) ^ 2 + D * (t ^ (-a)) ^ 2 := add_le_add_right (hD t ht) _
    _ < _ := by
      rw [← add_mul]
      exact (mul_le_mul_of_nonneg_right hCD (sq_nonneg _)).trans_lt hsq

end FormalDerivativeRiemann.Dedekind
