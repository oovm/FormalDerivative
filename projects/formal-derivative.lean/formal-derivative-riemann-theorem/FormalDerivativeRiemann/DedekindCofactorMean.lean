import FormalDerivativeRiemann.DedekindCofactorWindow

/-! Remove the logarithmic prime weight only after fixing the cofactor cutoff. The error is bounded by log d times the actual prime mass. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def cofactorMass (N d m : ℕ) : ℝ :=
  ∑ p ∈ cofactorPrimes N d m, ‖normCount K p‖

theorem cofactorMass_error {N d m : ℕ} (hm : 0 < m) (hle : m ≤ d) :
    |Real.log N * cofactorMass K N d m - (splitTheta K (N/m) - splitTheta K (N/d))| ≤
      Real.log d * cofactorMass K N d m := by
  have hd := hm.trans_le hle
  rw [← cofactorPrimes_log K hm hle,cofactorMass,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  obtain ⟨hpr,hlo,hhi⟩ := cofactorPrimes_mem.mp hp
  have hn := hhi.trans (Nat.div_le_self _ _)
  have hnd : N < p*d := (Nat.div_lt_iff_lt_mul hd).mp hlo
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hpr.pos
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hl := Real.log_le_log (hp'.trans_le (Nat.cast_le.mpr hn))
    (show (N:ℝ) ≤ p * (d:ℝ) by exact_mod_cast hnd.le)
  rw [Real.log_mul hp'.ne' hd'.ne'] at hl
  rw [← sub_mul,abs_mul,abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp' (Nat.cast_le.mpr hn)))]
  exact mul_le_mul_of_nonneg_right (by linarith only [hl]) (norm_nonneg _)

theorem cofactorMass_mean {d m : ℕ} (hm : 0 < m) (hle : m ≤ d) :
    Tendsto (fun N : ℕ => Real.log N * cofactorMass K N d m / N) atTop
      (𝓝 (1/(m:ℝ) - 1/(d:ℝ))) := by
  have hd := hm.trans_le hle
  have hz : Tendsto (fun N : ℕ => cofactorMass K N d m / N) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [largePrime_cost K (half_pos he),eventually_ge_atTop (d*d),
      eventually_gt_atTop 0] with N h hN hp
    have hv : 0 ≤ cofactorMass K N d m := sum_nonneg fun _ _ => norm_nonneg _
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
    exact lt_of_le_of_lt ((div_le_iff₀ (by positivity : (0:ℝ) < N)).mpr
      (h _ fun _ hmem => cofactorPrimes_large hd hN hmem)) (half_lt_self he)
  have hz' := hz.const_mul (Real.log d)
  rw [mul_zero] at hz'
  have he : Tendsto (fun N : ℕ => (Real.log N * cofactorMass K N d m -
      (splitTheta K (N/m) - splitTheta K (N/d))) / N) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun N => ?_) hz'
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N),← mul_div_assoc]
    exact div_le_div_of_nonneg_right (cofactorMass_error K hm hle) (Nat.cast_nonneg _)
  have h := he.add ((splitTheta_scale K hm).sub (splitTheta_scale K hd))
  rw [zero_add] at h
  exact h.congr fun n => by rw [← sub_div,← add_div,sub_add_cancel]

end FormalDerivativeRiemann.Dedekind
