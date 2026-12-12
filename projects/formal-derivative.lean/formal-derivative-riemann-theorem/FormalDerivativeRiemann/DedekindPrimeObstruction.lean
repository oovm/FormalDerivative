import FormalDerivativeRiemann.DedekindPrimeDeviation

/-!
# 任意数域的素理想幂误差与带内零点

若 ρ 是零点，则对每个 0 ≤ a < Re ρ，每个常数的 n^a 误差预算均在任意远处失败。
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology NumberField Asymptotics MeasureTheory Finset
set_option autoImplicit false
set_option maxHeartbeats 850000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def primeStep (t : ℝ) : ℂ := primeError K ⌊t⌋₊

theorem primeStep_small {t : ℝ} (ht : t < 1) : primeStep K t = 0 := by
  simp [primeStep, primeError, Nat.floor_eq_zero.mpr ht]

theorem primeStep_integrable :
    LocallyIntegrableOn (primeStep K) (Set.Ioi 0) volume := by
  have h := locallyIntegrableOn_mul_sum_Icc (primeDeviation K) (m := 1)
    (le_refl (0 : ℝ)) (locallyIntegrableOn_const (1 : ℂ) (μ := volume))
  simpa only [one_mul] using! h.mono_set Set.Ioi_subset_Ici_self

theorem primeStep_mellin (s : ℂ) :
    mellin (primeStep K) (-s) =
      ∫ t in Set.Ioi (1 : ℝ), primeStep K t * (t : ℂ) ^ (-(s+1)) := by
  unfold mellin
  simp only [smul_eq_mul, neg_add_rev, show -(1 : ℂ) + -s = -s - 1 by ring,
    mul_comm _ (primeStep K _)]
  have h (t : ℝ) (ht : t ∉ Set.Ici (1 : ℝ)) :
      primeStep K t * (t : ℂ) ^ (-s-1) = 0 := by
    rw [primeStep_small K (lt_of_not_ge ht), zero_mul]
  conv_rhs => rw [← integral_Ici_eq_integral_Ioi, setIntegral_eq_integral_of_forall_compl_eq_zero h]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
    h t (fun h1 => ht (show (0 : ℝ) < t from zero_lt_one.trans_le (show (1 : ℝ) ≤ t from h1))))

theorem primeStep_analytic {a : ℝ} (ha : 0 ≤ a)
    (h : primeError K =O[atTop] fun n => (n : ℝ)^a) :
    AnalyticOnNhd ℂ (fun s : ℂ => s * mellin (primeStep K) (-s)) {s | a < s.re} := by
  have ht : primeStep K =O[atTop] fun t : ℝ => t^(-(-a)) := by
    rw [neg_neg]
    exact (h.comp_tendsto tendsto_nat_floor_atTop).trans
      (isEquivalent_nat_floor.isBigO.rpow ha (eventually_ge_atTop 0))
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const continuous_re)
  intro s hs
  change a < s.re at hs
  have hb : primeStep K =O[𝓝[>] 0] (fun t : ℝ => t^(-(-s.re-1))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht'
    rw [primeStep_small K ht', norm_zero, one_mul]
    exact norm_nonneg _
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) (a := -a) (b := -s.re-1)
    (primeStep_integrable K) ht (by rw [neg_re]; linarith) hb (by rw [neg_re]; linarith)
  exact (differentiableAt_id.mul (hd.comp s differentiableAt_id.neg)).differentiableWithinAt

theorem primeError_not_isBigO {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a : ℝ} (ha : 0 ≤ a) (hρ : a < ρ.re) :
    ¬ (primeError K =O[atTop] fun n => (n : ℝ)^a) := by
  intro h
  refine primeDeviation_no_extension K ha hρ hlt hz (primeStep_analytic K ha h) ?_
  intro s hs
  rw [LSeries_eq_mul_integral _ ha (show a < s.re by linarith)
    (primeDeviation_summable K hs) h, primeStep_mellin]
  rfl

theorem primeError_exceeds {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a : ℝ} (ha : 0 ≤ a) (hρ : a < ρ.re) (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ C * (n : ℝ)^a < ‖(∑ j ∈ Icc 1 n, normMangoldt K j) - (n : ℂ)‖ := by
  by_contra! h
  apply primeError_not_isBigO K hz hlt ha hρ
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [primeError_eq, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)^a)]
  exact h n hn

theorem primeError_right_half_exclusion
    (h : ∀ a : ℝ, 1/2 < a → primeError K =O[atTop] fun n => (n : ℝ)^a)
    {ρ : ℂ} (hr : 1/2 < ρ.re) (hne : ρ ≠ 1) : continuedZeta K ρ ≠ 0 := by
  rcases lt_or_ge ρ.re 1 with hlt | hge
  · obtain ⟨a,ha,hρ⟩ := exists_between hr
    exact fun hz => primeError_not_isBigO K hz hlt (by linarith) hρ (h a ha)
  exact continuedZeta_ne_zero_of_one_le K hge hne

end FormalDerivativeRiemann.Dedekind
