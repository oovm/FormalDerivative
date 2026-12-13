import FormalDerivativeRiemann.DedekindBilinearExclusion

/-! A moving multiplicative window. Absolute convergence is checked on
the product before interchanging the scale and the Mellin variable. -/
namespace FormalDerivativeRiemann.Dedekind
open Complex MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable def scaleWindow (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ u in Set.Ioc (1:ℝ) 2, f (u*x)

theorem scaleWindow_mellin {f : ℝ → ℂ} (hf : Measurable f) {s : ℂ}
    (hs : 1 < s.re) (hc : MellinConvergent f (-s)) :
    HasMellin (scaleWindow f) (-s)
      (((2:ℂ)^(s+1) - 1) / (s+1) * mellin f (-s)) := by
  let g := fun (x u : ℝ) => (x:ℂ)^(-s-1) • f (u*x)
  have hm : Measurable (Function.uncurry g) := by
    unfold Function.uncurry g
    fun_prop
  have prod : Integrable (Function.uncurry g)
      ((volume.restrict (Set.Ioi (0:ℝ))).prod (volume.restrict (Set.Ioc (1:ℝ) 2))) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (1:ℝ)) (b := 2))] with u hu
      exact (MellinConvergent.comp_mul_left (zero_lt_one.trans hu.1)).mpr hc
    · let A := ∫ x in Set.Ioi (0:ℝ), ‖(x:ℂ)^(-s-1) • f x‖
      have hcont : ContinuousOn (fun u : ℝ => u^s.re * A) (Set.Icc 1 2) :=
        ((continuousOn_id : ContinuousOn id (Set.Icc (1:ℝ) 2)).rpow_const (fun u hu => Or.inl (zero_lt_one.trans_le hu.1).ne')).mul
          continuousOn_const
      apply (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun _ measurableSet_Ioc
      intro u hu
      have hu' := zero_lt_one.trans hu.1
      let b := fun x : ℝ => ((x:ℂ)^(-s-1) • f x : ℂ)
      have eq : Set.EqOn (fun x => ‖g x u‖)
          (fun x => ‖(u:ℂ)^(s+1)‖ * ‖b (u*x)‖) (Set.Ioi 0) := by
        intro x hx
        dsimp only [g,b]
        rw [← norm_mul, smul_eq_mul, smul_eq_mul, ofReal_mul,
          mul_cpow_ofReal_nonneg hu'.le (le_of_lt hx), ← mul_assoc, ← mul_assoc,
          ← cpow_add _ _ (ofReal_ne_zero.mpr hu'.ne')]
        ring_nf
        simp
      dsimp only [Function.uncurry]
      rw [setIntegral_congr_fun measurableSet_Ioi eq, integral_const_mul,
        integral_comp_mul_left_Ioi (fun x => ‖b x‖) 0 hu', mul_zero,
        norm_cpow_eq_rpow_re_of_pos hu', add_re, one_re, Real.rpow_add_one hu'.ne',
        smul_eq_mul, mul_assoc, mul_inv_cancel_left₀ hu'.ne']
  have inner (x : ℝ) : (∫ u in Set.Ioc (1:ℝ) 2, g x u) =
      (x:ℂ)^(-s-1) • scaleWindow f x := by
    unfold g scaleWindow
    rw [integral_smul]
  constructor
  · unfold MellinConvergent
    simp_rw [← inner]
    exact prod.integral_prod_left
  · unfold mellin
    simp_rw [← inner]
    rw [integral_integral_swap prod]
    have h : Set.EqOn (fun u => ∫ x in Set.Ioi (0:ℝ), g x u)
        (fun u : ℝ => (u:ℂ)^s * mellin f (-s)) (Set.Ioc (1:ℝ) 2) := by
      intro u hu
      simpa only [neg_neg,smul_eq_mul,mellin,g] using
        mellin_comp_mul_left f (-s) (zero_lt_one.trans hu.1)
    rw [setIntegral_congr_fun measurableSet_Ioc h, integral_mul_const,
      ← intervalIntegral.integral_of_le (show (1:ℝ) ≤ 2 by norm_num),
      integral_cpow (Or.inl (by linarith : -1 < s.re))]
    norm_num [mellin,smul_eq_mul]

end FormalDerivativeRiemann.Dedekind
