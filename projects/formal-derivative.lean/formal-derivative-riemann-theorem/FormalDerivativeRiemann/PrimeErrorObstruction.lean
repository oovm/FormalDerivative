import FormalDerivativeRiemann.CenteredPrimeMellin

/-!
# 经典 ζ 的任意右侧零点强制素幂误差反复越界
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000


theorem centeredSum_growth {a : ℝ} (ha : 0 ≤ a)
    (h : (fun n : ℕ => Chebyshev.psi n - (n : ℝ)) =O[atTop] fun n => (n : ℝ)^a) :
    centeredSum =O[atTop] fun t : ℝ => t^a := by
  have ho := (h.comp_tendsto tendsto_nat_floor_atTop).trans
    (isEquivalent_nat_floor.isBigO.rpow ha (eventually_ge_atTop 0))
  rw [← isBigO_norm_left]
  refine (isBigO_norm_left.mpr ho).congr_left ?_
  intro t
  rw [centeredSum_eq, Complex.norm_real]
  simp only [Function.comp_apply, Chebyshev.psi, Nat.floor_natCast]

theorem centeredMellin_analytic {a : ℝ} (ha : 0 ≤ a)
    (h : (fun n : ℕ => Chebyshev.psi n - (n : ℝ)) =O[atTop] fun n => (n : ℝ)^a) :
    AnalyticOnNhd ℂ (fun s : ℂ => s * mellin centeredSum (-s)) {s | a < s.re} := by
  have ht : centeredSum =O[atTop] fun t : ℝ => t^(-(-a)) := by
    simpa only [neg_neg] using centeredSum_growth ha h
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const continuous_re)
  intro s hs
  change a < s.re at hs
  have hb : centeredSum =O[𝓝[>] 0] (fun t : ℝ => t^(-(-s.re-1))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht'
    rw [centeredSum_below_one ht', norm_zero, one_mul]
    exact norm_nonneg _
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) (a := -a) (b := -s.re-1)
    centeredSum_locallyIntegrable ht (by rw [neg_re]; linarith) hb (by rw [neg_re]; linarith)
  exact (differentiableAt_id.mul (hd.comp s differentiableAt_id.neg)).differentiableWithinAt

theorem psi_error_not_isBigO_of_zero {ρ : ℂ} (hz : riemannZeta ρ = 0)
    {a : ℝ} (ha : 0 ≤ a) (hρ : a < ρ.re) :
    ¬ ((fun n : ℕ => Chebyshev.psi n - (n : ℝ)) =O[atTop] fun n => (n : ℝ)^a) := by
  intro h
  have hlt : ρ.re < 1 := lt_of_not_ge (fun h' => riemannZeta_ne_zero_of_one_le_re h' hz)
  exact no_analytic_readout_of_zero hz hρ (centeredMellin_analytic ha h)
    (fun _ hs => centeredReadout_eq_mellin ha h hs (by linarith))

/-- 不是单次或固定截断处的失败：任意阈值之后仍有违反给定常数的实际整数。 -/
theorem psi_error_exceeds_of_zero {ρ : ℂ} (hz : riemannZeta ρ = 0)
    {a : ℝ} (ha : 0 ≤ a) (hρ : a < ρ.re) (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ C * (n : ℝ)^a < |Chebyshev.psi n - (n : ℝ)| := by
  by_contra! h
  apply psi_error_not_isBigO_of_zero hz ha hρ
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)^a)]
  exact h n hn

end FormalDerivativeRiemann.ClassicalZeta
