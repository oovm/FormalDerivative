import FormalDerivativeRiemann.DedekindEdgeCut

/-! Identify the limit on the right half of the circle from the original absolutely convergent Dirichlet series. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def edgeValue (z : ℂ) : ℂ := z / regularZeta K (1+z)

theorem edgeValue_analytic : AnalyticAt ℂ (edgeValue K) 0 := by
  have ht : AnalyticAt ℂ (fun z : ℂ => 1+z) 0 := analyticAt_const.add analyticAt_id
  have hg := regularZeta_analytic K (1+0) (by simp)
  exact analyticAt_id.div (hg.comp ht) (regularZeta_nonzero K (by simp : 1 ≤ (1+(0:ℂ)).re))

theorem edgeValue_series {z : ℂ} (hz : 0 < z.re) :
    edgeValue K z = LSeries (normInverse K) (1+z) := by
  have hr : 1 < (1+z).re := by simpa using hz
  have hn : 1+z ≠ 1 := by intro h; rw [h,one_re] at hr; exact lt_irrefl _ hr
  have h0 : z ≠ 0 := by intro h; simp [h] at hz
  rw [edgeValue,normInverse_eq_reciprocal K hr,(regularZeta_near K hn).eq_of_nhds,
    add_sub_cancel_left]
  have hv := continuedZeta_ne_zero_of_one_le K hr.le hn
  field_simp

theorem edgeCut_tendsto {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n => edgeCut K n z) atTop (𝓝 (edgeValue K z)) := by
  have hr : 1 < (1+z).re := by simpa using hz
  have hS : HasSum (LSeries.term (normInverse K) (1+z)) (edgeValue K z) := by
    rw [edgeValue_series K hz]
    exact (normInverse_summable K hr).hasSum
  have ht : Tendsto (fun n : ℕ => ∑ k ∈ Icc 1 n, normInverse K k * (k:ℂ)^(-z-1))
      atTop (𝓝 (edgeValue K z)) := by
    refine (hS.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [show range (n+1) = Icc 0 n by ext; simp,← Finset.sum_Ioc_add_eq_sum_Icc (Nat.zero_le n),
      show Icc 1 n = Ioc 0 n from Icc_succ_left_eq_Ioc _ _,LSeries.term_zero,add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [LSeries.term_of_ne_zero (mem_Ioc.mp hi).1.ne',div_eq_mul_inv,← cpow_neg,
      show -(1+z) = -z-1 by ring]
  have hu : Tendsto (fun n : ℕ => inversePartial K n * (n:ℂ)^(-z-1)) atTop (𝓝 0) := by
    have h := (inversePartial_mean K).norm.mul
      ((tendsto_rpow_neg_atTop hz).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [norm_zero,zero_mul] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp only [Function.comp_apply,norm_mul,norm_div,norm_natCast,
      Complex.norm_natCast_cpow_of_pos hn,sub_re,neg_re,one_re,
      Real.rpow_sub_one (Nat.cast_ne_zero.mpr hn.ne' : (n:ℝ) ≠ 0)]
    exact le_of_eq (by ring)
  simpa only [edgeCut,sub_zero] using ht.sub hu

theorem edge_right {m : ℕ} (hm : 0 < m) {ε : ℝ} (he : 0 ≤ ε)
    (hM : ∀ i ≥ m, ‖inversePartial K i‖ ≤ ε * i)
    {z : ℂ} (hz : ‖z‖ < 1) (hr : 0 < z.re) :
    (m:ℝ)^z.re * (|z.re| * ‖edgeValue K z - edgeCut K m z‖) ≤ 8 * ε := by
  have h := ((edgeCut_tendsto K hr).sub_const (edgeCut K m z)).norm.const_mul |z.re|
  apply le_of_tendsto (h.const_mul ((m:ℝ)^z.re))
  filter_upwards [eventually_ge_atTop m] with n hn
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hu := Real.rpow_le_rpow_of_nonpos hp (Nat.cast_le.mpr hn) (neg_nonpos.mpr hr.le)
  have hb := edgeCut_variation K hm hn he hM hz
  rw [abs_of_nonpos (sub_nonpos.mpr hu),neg_sub] at hb
  have hl := hb.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (by positivity))
  refine (mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hp.le z.re)).trans ?_
  rw [Real.rpow_neg hp.le,mul_left_comm,mul_inv_cancel₀ (by positivity),mul_one]

end FormalDerivativeRiemann.Dedekind
