import FormalDerivativeRiemann.DedekindBandKernel

/-! The unconditional mean controls the step integral on the original half-plane before any one-sided assumption. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Asymptotics MeasureTheory

variable (K : Type*) [Field K] [NumberField K]

theorem primeError_linear : primeError K =O[atTop] fun n : ℕ => (n:ℝ)^(1:ℝ) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [(primeError_mean K).eventually (Metric.ball_mem_nhds _ zero_lt_one),
    eventually_gt_atTop (0:ℕ)] with n hn hp
  rw [dist_zero_right,norm_div,Complex.norm_natCast] at hn
  rw [Real.rpow_one,Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr hp : 0 < (n:ℝ))).mp hn).le

theorem primeStep_tail_integrable {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => primeStep K t * (t:ℂ)^(-(s+1))) (Set.Ioi 1) volume := by
  have ht : primeStep K =O[atTop] fun t : ℝ => t^(-(-(1:ℝ))) := by
    rw [neg_neg]
    exact ((primeError_linear K).comp_tendsto tendsto_nat_floor_atTop).trans
      (isEquivalent_nat_floor.isBigO.rpow zero_le_one (eventually_ge_atTop 0))
  have hb : primeStep K =O[𝓝[>] 0] (fun t : ℝ => t^(-(-s.re-1))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht'
    rw [primeStep_small K ht',norm_zero,one_mul]
    exact norm_nonneg _
  have hi := mellinConvergent_of_isBigO_rpow (s := -s) (a := -1) (b := -s.re-1)
    (primeStep_integrable K) ht (by rw [neg_re]; linarith) hb (by rw [neg_re]; linarith)
  unfold MellinConvergent at hi
  simp only [smul_eq_mul,mul_comm _ (primeStep K _)] at hi
  rw [show -(s+1) = -s-1 by ring]
  exact hi.mono_set (Set.Ioi_subset_Ioi zero_le_one)

theorem primeStep_tail_series {s : ℂ} (hs : 1 < s.re) :
    s * (∫ t in Set.Ioi (1:ℝ), primeStep K t * (t:ℂ)^(-(s+1))) =
      LSeries (primeDeviation K) s := by
  rw [LSeries_eq_mul_integral _ zero_le_one hs (primeDeviation_summable K hs) (primeError_linear K)]
  rfl

end FormalDerivativeRiemann.Dedekind
