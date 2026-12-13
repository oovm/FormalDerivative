import FormalDerivativeRiemann.DedekindBandAxis

/-! Absolute convergence and analyticity of the original nonnegative Mellin integral to the right of the real obstruction. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]
variable {a C : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hn : ∀ t : ℝ, 1 ≤ t → 0 ≤ primeBandKernel K a C t)
    (hz : ∀ x : ℝ, a < x → regularZeta K (x:ℂ) ≠ 0)

include ha ha' hn hz

theorem bandMeasure_halfPlane {s : ℂ} (hs : a < s.re) :
    (-(s+1)).re ∈ interior (integrableExpSet Real.log (bandMeasure K a C)) := by
  apply bandMeasure_interior K ha ha' hn hz
  rw [neg_re, add_re, one_re]
  linarith

theorem bandIntegrand_halfPlane {s : ℂ} (hs : a < s.re) :
    IntegrableOn (bandIntegrand K a C s) (Set.Ioi 1) volume := by
  exact (bandMeasure_integrable_iff K ha hn s).mp
    (integrable_cexp_mul_of_re_mem_interior_integrableExpSet
      (z := -(s+1)) (bandMeasure_halfPlane K ha ha' hn hz hs))

theorem bandMeasure_analytic :
    AnalyticOnNhd ℂ (fun s : ℂ => complexMGF Real.log (bandMeasure K a C) (-(s+1)))
      {s | a < s.re} := by
  intro s hs
  have hm := analyticAt_complexMGF (z := -(s+1))
    (bandMeasure_halfPlane K ha ha' hn hz hs)
  exact AnalyticAt.comp (f := fun z : ℂ => -(z+1))
    (g := complexMGF Real.log (bandMeasure K a C)) hm (by fun_prop)

end FormalDerivativeRiemann.Dedekind
