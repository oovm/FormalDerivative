import FormalDerivativeRiemann.DedekindAvoidingError
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
# 素理想幂偏差的指数平滑：正半轴上的收敛与衰减
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def heatCoeff (n : ℕ) : ℂ := if n = 0 then 0 else primeDeviation K n

noncomputable def heatTerm (n : ℕ) (t : ℝ) : ℂ :=
  heatCoeff K n * (Real.exp (-(n : ℝ) * t) : ℂ)

noncomputable def primeHeat (t : ℝ) : ℂ := ∑' n, heatTerm K n t

theorem heatTerm_bound (k n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖heatTerm K n t‖ ≤ ‖LSeries.term (primeDeviation K) (k : ℂ) n‖ *
      ((k.factorial : ℝ) / t ^ k) := by
  by_cases hn : n = 0
  · simp [heatTerm, heatCoeff, hn]
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have he := Real.pow_div_factorial_le_exp _ (mul_pos hn' ht).le k
  have hfac : 0 < (k.factorial : ℝ) := by positivity
  have hp : ((n : ℝ) * t) ^ k ≤ Real.exp ((n : ℝ) * t) * k.factorial :=
    (div_le_iff₀ hfac).mp he
  rw [heatTerm, heatCoeff, ite_eq_right hn, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (Real.exp_pos _).le, neg_mul, Real.exp_neg, LSeries.norm_term_eq, ite_eq_right hn,
    Complex.natCast_re, Real.rpow_natCast]
  calc
    _ ≤ ‖primeDeviation K n‖ * ((k.factorial : ℝ) / ((n : ℝ) * t) ^ k) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (k.factorial : ℝ)]
      exact hp
    _ = _ := by rw [mul_pow]; ring

theorem heatTerm_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun n => heatTerm K n t) := by
  have h : Summable (LSeries.term (primeDeviation K) ((2 : ℕ) : ℂ)) :=
    primeDeviation_summable K (by norm_num)
  exact (h.norm.mul_right _).of_norm_bounded (fun n => heatTerm_bound K 2 n ht)

theorem primeHeat_continuous : ContinuousOn (primeHeat K) (Set.Ioi 0) := by
  intro t ht
  change 0 < t at ht
  have hu : 0 < t / 2 := half_pos ht
  have h : Summable (LSeries.term (primeDeviation K) ((2 : ℕ) : ℂ)) :=
    primeDeviation_summable K (by norm_num)
  have hc : ContinuousOn (primeHeat K) (Set.Ioi (t/2)) := by
    refine continuousOn_tsum (f := heatTerm K) (fun n => ?_)
      (h.norm.mul_right (((2 : ℕ).factorial : ℝ) / (t/2)^2)) ?_
    · unfold heatTerm
      fun_prop
    intro n x hx
    change t/2 < x at hx
    refine (heatTerm_bound K 2 n (hu.trans hx)).trans ?_
    gcongr
  exact (hc.continuousAt (isOpen_Ioi.mem_nhds (show t ∈ Set.Ioi (t/2) from
    half_lt_self ht))).continuousWithinAt

theorem primeHeat_decay {k : ℕ} (hk : 1 < k) :
    primeHeat K =O[atTop] fun t : ℝ => t ^ (-(k : ℝ)) := by
  have h : Summable (LSeries.term (primeDeviation K) (k : ℂ)) :=
    primeDeviation_summable K (by rw [Complex.natCast_re]; exact_mod_cast hk)
  refine Asymptotics.IsBigO.of_bound
    ((∑' n, ‖LSeries.term (primeDeviation K) (k : ℂ) n‖) * k.factorial) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  refine (norm_tsum_le_tsum_norm (heatTerm_summable K ht).norm).trans ?_
  refine ((heatTerm_summable K ht).norm.tsum_le_tsum (fun n => heatTerm_bound K k n ht)
    (h.norm.mul_right _)).trans ?_
  rw [tsum_mul_right, Real.rpow_neg ht.le, Real.rpow_natCast, Real.norm_of_nonneg (by positivity),
    div_eq_mul_inv, mul_assoc]

end FormalDerivativeRiemann.Dedekind
