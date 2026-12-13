import FormalDerivativeRiemann.DedekindBandContinuation
import FormalDerivativeElementary.PositiveExpBoundary

/-! Realize the Euler tail as an exponential moment of log t. The density is used only on t > 1. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def bandDensity (a C t : ℝ) : ENNReal :=
  ENNReal.ofReal (primeBandKernel K a C t)

noncomputable def bandMeasure (a C : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 1)).withDensity (bandDensity K a C)

theorem bandDensity_measurable {a : ℝ} (ha : 0 ≤ a) (C : ℝ) :
    AEMeasurable (bandDensity K a C) (volume.restrict (Set.Ioi 1)) := by
  have hk := (primeBandKernel_local K ha C).mono_set (Set.Ioi_subset_Ioi zero_le_one)
  exact hk.aestronglyMeasurable.aemeasurable.ennreal_ofReal

theorem bandDensity_finite (a C : ℝ) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi (1:ℝ)), bandDensity K a C t < ⊤ :=
  Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

theorem bandMeasure_log_nonneg (a C : ℝ) : ∀ᵐ t ∂bandMeasure K a C, 0 ≤ Real.log t := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact Real.log_nonneg (le_of_lt ht)

theorem bandDensity_integrand {a C : ℝ} (hn : ∀ t : ℝ, 1 ≤ t → 0 ≤ primeBandKernel K a C t)
    (s : ℂ) :
    (fun t : ℝ => (bandDensity K a C t).toReal • Complex.exp (-(s+1) * (Real.log t : ℂ)))
      =ᵐ[volume.restrict (Set.Ioi (1:ℝ))] bandIntegrand K a C s := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := zero_lt_one.trans ht
  rw [bandDensity,ENNReal.toReal_ofReal (hn t (le_of_lt ht)),Complex.real_smul,bandIntegrand,
    Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht'.ne'), ← Complex.ofReal_log ht'.le,
    mul_comm (-(s+1))]

theorem bandMeasure_mgf {a C : ℝ} (ha : 0 ≤ a)
    (hn : ∀ t : ℝ, 1 ≤ t → 0 ≤ primeBandKernel K a C t) (s : ℂ) :
    complexMGF Real.log (bandMeasure K a C) (-(s+1)) =
      ∫ t in Set.Ioi (1:ℝ), bandIntegrand K a C s t := by
  rw [complexMGF,bandMeasure,integral_withDensity_eq_integral_toReal_smul₀
    (bandDensity_measurable K ha C) (bandDensity_finite K a C)]
  exact integral_congr_ae (bandDensity_integrand K hn s)

theorem bandMeasure_integrable_iff {a C : ℝ} (ha : 0 ≤ a)
    (hn : ∀ t : ℝ, 1 ≤ t → 0 ≤ primeBandKernel K a C t) (s : ℂ) :
    Integrable (fun t : ℝ => Complex.exp (-(s+1) * (Real.log t : ℂ))) (bandMeasure K a C) ↔
      IntegrableOn (bandIntegrand K a C s) (Set.Ioi 1) volume := by
  rw [bandMeasure,integrable_withDensity_iff_integrable_smul₀'
    (bandDensity_measurable K ha C) (bandDensity_finite K a C)]
  exact integrable_congr (bandDensity_integrand K hn s)

end FormalDerivativeRiemann.Dedekind
