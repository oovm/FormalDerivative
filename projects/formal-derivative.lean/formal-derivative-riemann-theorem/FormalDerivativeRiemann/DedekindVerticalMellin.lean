import FormalDerivativeRiemann.DedekindIdealError

/-!
# 用实轴累计误差控制任意高度的理想 Mellin 变换
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


theorem centeredIdeal_LSeries {s : ℂ} (hs : 1 < s.re) :
    LSeries (centeredIdeal K) s = dedekindZeta K s -
      (dedekindZeta_residue K : ℂ) * riemannZeta s := by
  rw [centeredIdeal, LSeries_sub ((normCount_summable_iff K).mpr hs)
    ((LSeriesSummable_one_iff.mpr hs).smul _), LSeries_smul, LSeries_one_eq_riemannZeta hs,
    normCount_LSeries]

theorem centeredIdeal_mellin_le {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (centeredIdeal K) s‖ ≤ ‖s‖ * ‖LSeries (errorStep K) s.re‖ := by
  have hf : (fun n => ∑ k ∈ Icc 1 n, centeredIdeal K k) =O[atTop] fun n => (n : ℝ) ^ (1 : ℝ) :=
    isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa [idealError] using idealError_mean K)
  have hg : (fun n => ∑ k ∈ Icc 1 n, errorStep K k) =O[atTop] fun n => (n : ℝ) ^ (1 : ℝ) :=
    isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using errorStep_mean K)
  rw [LSeries_eq_mul_integral _ zero_le_one hs (centeredIdeal_summable K hs) hf,
    LSeries_eq_mul_integral _ zero_le_one (s := s.re) hs (errorStep_summable K hs) hg,
    norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let f := fun t : ℝ => idealError K ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))
  have he : (∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, errorStep K k) *
      (t : ℂ) ^ (-((s.re : ℂ) + 1))) = ((∫ t in Set.Ioi (1 : ℝ), ‖f t‖ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := lt_trans zero_lt_one ht
    simp only [f, errorStep_partial, norm_mul, norm_cpow_eq_rpow_re_of_pos ht', ofReal_mul,
      ofReal_cpow ht'.le, neg_re, add_re, one_re, ofReal_neg, ofReal_add, ofReal_one]
  rw [he]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm f).trans ?_
  have hσ : 1 ≤ |s.re| := hs.le.trans (le_abs_self _)
  exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) hσ)

theorem centeredIdeal_abel_shift {z : ℂ} (hz : z.re = 0) :
    Tendsto (fun σ : ℝ => (σ-1) * LSeries (centeredIdeal K) (σ+z)) (𝓝[>] 1) (𝓝 0) := by
  have h : Tendsto (fun σ : ℝ => ‖(σ:ℂ)+z‖ * ‖((σ:ℂ)-1) * LSeries (errorStep K) σ‖)
      (𝓝[>] 1) (𝓝 0) := by
    have ht : Continuous (fun σ : ℝ => ‖(σ:ℂ)+z‖) := by fun_prop
    simpa only [norm_zero, mul_zero] using
      ((ht.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))).mul (errorStep_abel K).norm
  refine squeeze_zero_norm' ?_ h
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hs : 1 < σ := hσ
  have he := centeredIdeal_mellin_le K (s := σ+z) (by simpa [hz])
  rw [add_re, ofReal_re, hz, add_zero] at he
  rw [norm_mul, norm_mul, mul_left_comm ‖(σ:ℂ)+z‖]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

/-- 非零高度处没有主极点量级的增长。不使用 Dedekind ζ 的解析延拓。 -/
theorem dedekindZeta_vertical_abel {z : ℂ} (hz : z.re = 0) (hz0 : z ≠ 0) :
    Tendsto (fun σ : ℝ => ((σ:ℂ)-1) * dedekindZeta K (σ+z)) (𝓝[>] 1) (𝓝 0) := by
  have hn : (1 : ℂ) + z ≠ 1 := by simpa
  have ht : Tendsto (fun σ : ℝ => (σ:ℂ)+z) (𝓝[>] 1) (𝓝 (1+z)) := by
    simpa using (((continuous_ofReal.tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))).add_const z)
  have hr := (differentiableAt_riemannZeta hn).continuousAt.tendsto.comp ht
  have h0 : Tendsto (fun σ : ℝ => (σ:ℂ)-1) (𝓝[>] 1) (𝓝 0) := by
    simpa using (((continuous_ofReal.tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))).sub_const 1)
  have h := (centeredIdeal_abel_shift K hz).add
    (h0.mul (hr.const_mul (dedekindZeta_residue K : ℂ)))
  rw [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hs : 1 < σ := hσ
  simp only [Function.comp_apply, centeredIdeal_LSeries K (s := σ+z) (by simpa [hz])]
  ring

end FormalDerivativeRiemann.Dedekind
