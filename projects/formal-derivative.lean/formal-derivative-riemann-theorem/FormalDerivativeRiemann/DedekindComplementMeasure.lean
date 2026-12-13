import FormalDerivativeRiemann.DedekindComplementBuffer

/-! The two one-sided bounds give a positive rational majorant even when the original field has real zeros. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem complementKernel_bound {a : ℝ} (ha : 1/2 < a) (ha' : a ≤ 1)
    (h : ¬ bandSurplus (complementBand K) a) {C : ℝ}
    (hn : ∀ t : ℝ, 1 ≤ t → 0 ≤ primeBandKernel K a C t) :
    ∃ D : ℝ, (∀ t : ℝ, 1 ≤ t → 0 ≤ primeBandKernel ℚ a D t) ∧
      ∀ t : ℝ, 1 ≤ t → primeBandKernel K a C t ≤
        (Module.finrank ℚ K:ℝ) * primeBandKernel ℚ a D t := by
  obtain ⟨B,_,hb⟩ := complementStep_upper K ha ha' h
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hu (t : ℝ) (ht : 1 ≤ t) :
      primeBandKernel K a C t ≤ d * primeBandKernel ℚ a ((C+B)/d) t := by
    unfold primeBandKernel
    rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ hd.ne']
    unfold d
    linarith only [hb t ht]
  refine ⟨(C+B)/d,fun t ht => ?_,hu⟩
  exact nonneg_of_mul_nonneg_right ((hn t ht).trans (hu t ht)) hd

theorem bandMeasure_le_rational {a C D : ℝ}
    (h : ∀ t : ℝ, 1 ≤ t → primeBandKernel K a C t ≤
      (Module.finrank ℚ K:ℝ) * primeBandKernel ℚ a D t) :
    bandMeasure K a C ≤ ENNReal.ofReal (Module.finrank ℚ K:ℝ) • bandMeasure ℚ a D := by
  unfold bandMeasure
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Pi.smul_apply,smul_eq_mul,bandDensity,bandDensity,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (h t (le_of_lt ht))

end FormalDerivativeRiemann.Dedekind
