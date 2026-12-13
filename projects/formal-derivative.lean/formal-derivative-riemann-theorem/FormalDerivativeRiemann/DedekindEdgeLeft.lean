import FormalDerivativeRiemann.DedekindEdgeRight

/-! On the left semicircle only a fixed initial segment depends on the disk. Its damped contribution is uniform even next to the vertical diameter. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem edge_damping {x a : ℝ} (hx : 1 < x) (ha : a ≤ 0) :
    x^a * |a| ≤ 1 / Real.log x := by
  apply (le_div_iff₀ (Real.log_pos hx)).mpr
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hx),abs_of_nonpos ha]
  have h := Real.mul_exp_neg_le_exp_neg_one (- (Real.log x * a))
  rw [neg_neg] at h
  have h1 := Real.exp_le_one_iff.mpr (show (-1:ℝ) ≤ 0 by norm_num)
  linarith only [h,h1]

variable (K : Type*) [Field K] [NumberField K]

theorem edge_left {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) (hn1 : 1 < (n:ℝ))
    {ε : ℝ} (he : 0 ≤ ε) (hM : ∀ i ≥ m, ‖inversePartial K i‖ ≤ ε * i)
    {z : ℂ} (hz : ‖z‖ < 1) (hr : z.re ≤ 0) {B : ℝ}
    (hb : ‖edgeValue K z - edgeCut K m z‖ ≤ B) :
    (n:ℝ)^z.re * (|z.re| * ‖edgeValue K z - edgeCut K n z‖) ≤ 8 * ε + B / Real.log n := by
  have hp := zero_lt_one.trans hn1
  have hu := Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hn)
    (neg_nonneg.mpr hr)
  have hh := edgeCut_variation K hm hn he hM hz
  rw [abs_of_nonneg (sub_nonneg.mpr hu)] at hh
  have hl := hh.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg m) _)) (by positivity))
  have htail := mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hp.le z.re)
  rw [Real.rpow_neg hp.le,mul_left_comm ((n:ℝ)^z.re) (8*ε),mul_inv_cancel₀ (by positivity),
    mul_one,norm_sub_rev] at htail
  have hf := mul_le_mul (edge_damping hn1 hr) hb (norm_nonneg _)
    (one_div_nonneg.mpr (Real.log_pos hn1).le)
  have ht := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub
    (edgeValue K z) (edgeCut K m z) (edgeCut K n z))
    (mul_nonneg (Real.rpow_nonneg hp.le z.re) (abs_nonneg z.re))
  rw [one_div,inv_mul_eq_div] at hf
  linarith only [ht,htail,hf]

theorem edge_uniform {r : ℝ} (hr : r < 1)
    (hc : ContinuousOn (edgeValue K) (Metric.closedBall 0 r)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ r →
      (n:ℝ)^z.re * (|z.re| * ‖edgeValue K z - edgeCut K n z‖) ≤ 9 * ε := by
  have he' : ∀ᶠ n : ℕ in atTop, ‖inversePartial K n‖ ≤ ε * n := by
    filter_upwards [(inversePartial_mean K).norm.eventually
      (gt_mem_nhds (by simpa using he : ‖(0:ℂ)‖ < ε)),eventually_gt_atTop 0] with n h hn
    rw [norm_div,norm_natCast] at h
    exact ((div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp h).le
  obtain ⟨m,hm⟩ := eventually_atTop.mp (he'.and (eventually_gt_atTop 0))
  have hm0 := (hm m le_rfl).2
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn
    (hc.sub (edgeCut_entire K hm0).continuous.continuousOn)
  have ht : Tendsto (fun n : ℕ => B / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (gt_mem_nhds he),eventually_ge_atTop m,eventually_gt_atTop 1]
    with n hn hn' hn1
  intro z hz
  rcases lt_or_ge 0 z.re with h|h
  · exact (edge_right K (hm n hn').2 he.le (fun i hi => (hm i (hn'.trans hi)).1)
      (hz.trans_lt hr) h).trans (by linarith)
  · have hv := edge_left K hm0 hn' (by exact_mod_cast hn1) he.le (fun i hi => (hm i hi).1)
      (hz.trans_lt hr) h (hB z (by simpa using hz))
    linarith only [hv,hn]

end FormalDerivativeRiemann.Dedekind
