import FormalDerivativeRiemann.DedekindBilinearObstruction

/-! Absolute convergence of the Mellin readout of the inverse coefficients. -/
namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem inversePartial_linear :
    inversePartial K =O[atTop] fun n => (n : ℝ) ^ (1:ℝ) :=
  isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using inversePartial_mean K)

theorem inverseStep_converges {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (inverseStep K) (-s) := by
  have ht : inverseStep K =O[atTop] fun t => t^(-(-1:ℝ)) := by
    rw [neg_neg]
    exact ((inversePartial_linear K).comp_tendsto tendsto_nat_floor_atTop).trans
      (isEquivalent_nat_floor.isBigO.rpow zero_le_one (eventually_ge_atTop 0))
  have hb : inverseStep K =O[𝓝[>] 0] fun t => t^(-(-s.re-1)) := by
    apply IsBigO.of_bound 1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with t ht'
    rw [inverseStep_small K ht', norm_zero, one_mul]
    exact norm_nonneg _
  exact mellinConvergent_of_isBigO_rpow (a := -1) (b := -s.re-1)
    (inverseStep_integrable K) ht (by rw [neg_re]; linarith) hb (by rw [neg_re]; linarith)

theorem inverseStep_mellin_value {s : ℂ} (hs : 1 < s.re) :
    s * mellin (inverseStep K) (-s) = (continuedZeta K s)⁻¹ := by
  rw [← normInverse_eq_reciprocal K hs,
    LSeries_eq_mul_integral (normInverse K) zero_le_one hs
      (normInverse_summable K hs) (inversePartial_linear K),inverseStep_mellin]
  rfl

end FormalDerivativeRiemann.Dedekind
