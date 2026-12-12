import FormalDerivativeRiemann.DedekindMangoldtBound

/-!
# 任意数域素理想幂偏差的平方可和范围
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem heatCoeff_rpow_bound {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ‖heatCoeff K n‖ ≤ ((Module.finrank ℚ K : ℝ) / ε + 1) * (n : ℝ) ^ ε := by
  by_cases hn : n = 0
  · simp [hn, heatCoeff, Real.zero_rpow hε.ne']
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [heatCoeff, ite_eq_right hn, primeDeviation, Pi.sub_apply, Pi.one_apply]
  calc
    _ ≤ ‖normMangoldt K n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ (Module.finrank ℚ K : ℝ) * ((n : ℝ) ^ ε / ε) + (n : ℝ) ^ ε := by
      rw [norm_one]
      exact add_le_add ((normMangoldt_le_log K n).trans (mul_le_mul_of_nonneg_left
        (Real.log_le_rpow_div (Nat.cast_nonneg n) hε) (Nat.cast_nonneg _)))
        (Real.one_le_rpow hn1 hε.le)
    _ = _ := by ring

theorem deviation_square_summable {a : ℝ} (ha : 1/2 < a) :
    Summable (fun n => ‖LSeries.term (primeDeviation K) (a : ℂ) n‖ ^ 2) := by
  let b : ℝ := a + 1/2
  let ε : ℝ := a - 1/2
  have he : 0 < ε := sub_pos.mpr ha
  have hb : 1 < (b : ℂ).re := by rw [ofReal_re]; unfold b; linarith
  let C := (Module.finrank ℚ K : ℝ) / ε + 1
  have hs := (primeDeviation_summable K hb).norm.mul_left C
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) hs
  by_cases hn : n = 0
  · simp [hn]
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hp : (n : ℝ)^a * (n : ℝ)^a = (n : ℝ)^b * (n : ℝ)^ε := by
    rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, show a + a = b + ε by unfold b ε; ring]
  have h : ‖primeDeviation K n‖ ≤ C * (n : ℝ)^ε := by
    simpa only [heatCoeff, ite_eq_right hn] using heatCoeff_rpow_bound K he n
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right hn, ite_eq_right hn,
    ofReal_re, ofReal_re, div_pow, sq ((n : ℝ)^a), hp]
  calc
    _ ≤ (‖primeDeviation K n‖ * (C * (n : ℝ)^ε)) / ((n : ℝ)^b * (n : ℝ)^ε) :=
      div_le_div_of_nonneg_right (by rw [sq]; exact mul_le_mul_of_nonneg_left h (norm_nonneg _))
        (by positivity)
    _ = _ := by
      have hnε : (n : ℝ)^ε ≠ 0 := by positivity
      rw [← mul_assoc, mul_div_mul_right _ _ hnε, mul_comm _ C, mul_div_assoc]

end FormalDerivativeRiemann.Dedekind
