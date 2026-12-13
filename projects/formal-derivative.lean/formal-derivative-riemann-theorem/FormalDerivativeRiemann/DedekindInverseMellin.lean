import FormalDerivativeRiemann.DedekindInverseSeries

/-!
# 理想计数逆元的部分和及其 Mellin 延拓
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def inversePartial (n : ℕ) : ℂ := ∑ k ∈ Icc 1 n, normInverse K k

noncomputable def inverseStep (t : ℝ) : ℂ := inversePartial K ⌊t⌋₊

theorem inverseStep_small {t : ℝ} (ht : t < 1) : inverseStep K t = 0 := by
  simp [inverseStep, inversePartial, Nat.floor_eq_zero.mpr ht]

theorem inverseStep_integrable :
    LocallyIntegrableOn (inverseStep K) (Set.Ioi 0) volume := by
  have h := locallyIntegrableOn_mul_sum_Icc (normInverse K) (m := 1)
    (le_refl (0 : ℝ)) (locallyIntegrableOn_const (1 : ℂ) (μ := volume))
  simpa only [one_mul] using! h.mono_set Set.Ioi_subset_Ici_self

theorem inverseStep_mellin (s : ℂ) :
    mellin (inverseStep K) (-s) =
      ∫ t in Set.Ioi (1 : ℝ), inverseStep K t * (t : ℂ) ^ (-(s+1)) := by
  unfold mellin
  simp only [smul_eq_mul, neg_add_rev, show -(1 : ℂ) + -s = -s - 1 by ring,
    mul_comm _ (inverseStep K _)]
  have h (t : ℝ) (ht : t ∉ Set.Ici (1 : ℝ)) :
      inverseStep K t * (t : ℂ) ^ (-s-1) = 0 := by
    rw [inverseStep_small K (lt_of_not_ge ht), zero_mul]
  conv_rhs => rw [← integral_Ici_eq_integral_Ioi, setIntegral_eq_integral_of_forall_compl_eq_zero h]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
    h t (fun h1 => ht (show (0 : ℝ) < t from zero_lt_one.trans_le (show (1 : ℝ) ≤ t from h1))))

theorem inverseStep_analytic {a : ℝ} (ha : 0 ≤ a)
    (h : inversePartial K =O[atTop] fun n => (n : ℝ)^a) :
    AnalyticOnNhd ℂ (fun s : ℂ => s * mellin (inverseStep K) (-s)) {s | a < s.re} := by
  have ht : inverseStep K =O[atTop] fun t : ℝ => t^(-(-a)) := by
    rw [neg_neg]
    exact (h.comp_tendsto tendsto_nat_floor_atTop).trans
      (isEquivalent_nat_floor.isBigO.rpow ha (eventually_ge_atTop 0))
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const continuous_re)
  intro s hs
  change a < s.re at hs
  have hb : inverseStep K =O[𝓝[>] 0] (fun t : ℝ => t^(-(-s.re-1))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht'
    rw [inverseStep_small K ht', norm_zero, one_mul]
    exact norm_nonneg _
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) (a := -a) (b := -s.re-1)
    (inverseStep_integrable K) ht (by rw [neg_re]; linarith) hb (by rw [neg_re]; linarith)
  exact (differentiableAt_id.mul (hd.comp s differentiableAt_id.neg)).differentiableWithinAt

theorem inversePartial_regular_product {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (h : inversePartial K =O[atTop] fun n => (n : ℝ)^a)
    {s : ℂ} (hs : a < s.re) :
    (s * mellin (inverseStep K) (-s)) * regularZeta K s = s-1 := by
  let U := {z : ℂ | a < z.re}
  have hc : Convex ℝ U := convex_halfSpace_gt reLm.isLinear a
  have hf : AnalyticOnNhd ℂ (fun z : ℂ =>
      (z * mellin (inverseStep K) (-z)) * regularZeta K z) U :=
    fun z hz => (inverseStep_analytic K ha h z hz).mul (regularZeta_analytic K z (ha.trans_lt hz))
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => z-1) U :=
    fun _ _ => analyticAt_id.sub analyticAt_const
  have ht : (2:ℂ) ∈ U := by change a < (2:ℂ).re; norm_num; linarith
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg hc.isPreconnected ht ?_ hs
  filter_upwards [show ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re from
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)] with z hz
  have hn : z ≠ 1 := by rintro rfl; simp at hz
  have he := LSeries_eq_mul_integral (normInverse K) ha (show a < z.re by linarith)
    (normInverse_summable K hz) h
  have hM : z * mellin (inverseStep K) (-z) = LSeries (normInverse K) z := by
    rw [he,inverseStep_mellin]
    rfl
  rw [hM,(regularZeta_near K hn).eq_of_nhds,mul_left_comm,
    normInverse_mul_zeta K hz,mul_one]

end FormalDerivativeRiemann.Dedekind
