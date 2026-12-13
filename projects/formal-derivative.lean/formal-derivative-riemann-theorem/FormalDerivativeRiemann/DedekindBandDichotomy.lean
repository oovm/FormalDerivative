import FormalDerivativeRiemann.DedekindComplementMeasure

/-! Every right-strip zero, including a real one, forces persistent positive excess for one of the two complementary nonnegative prime multiplicities. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem bandMeasure_analytic_of_complement {a C : ℝ} (ha : 1/2 < a) (ha' : a ≤ 1)
    (hn : ∀ t : ℝ, 1 ≤ t → 0 ≤ primeBandKernel K a C t)
    (hc : ¬ bandSurplus (complementBand K) a) :
    AnalyticOnNhd ℂ (fun s : ℂ => complexMGF Real.log (bandMeasure K a C) (-(s+1)))
      {s | a < s.re} := by
  obtain ⟨D,hD,hd⟩ := complementKernel_bound K ha ha' hc hn
  have hμ := bandMeasure_le_rational K hd
  have hsub : integrableExpSet Real.log (bandMeasure ℚ a D) ⊆
      integrableExpSet Real.log (bandMeasure K a C) := by
    intro y hy
    change Integrable (fun t => Real.exp (y * Real.log t)) (bandMeasure ℚ a D) at hy
    exact (hy.smul_measure ENNReal.ofReal_ne_top).mono_measure hμ
  intro s hs
  have hr := bandMeasure_halfPlane ℚ (by linarith : 0 ≤ a) ha' hD
    (fun _ hx => rational_regular_nonzero (by linarith)) (s := s) hs
  have hm := analyticAt_complexMGF (z := -(s+1)) (interior_mono hsub hr)
  exact AnalyticAt.comp (f := fun z : ℂ => -(z+1))
    (g := complexMGF Real.log (bandMeasure K a C)) hm (by fun_prop)

theorem bandSurplus_dichotomy {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a : ℝ} (ha : 1/2 < a) (hρ : a < ρ.re) :
    bandSurplus (primeBandError K) a ∨ bandSurplus (complementBand K) a := by
  by_contra! hf
  have ha' := (hρ.trans hlt).le
  obtain ⟨C,_,hn⟩ := primeBandKernel_nonneg K ha ha' hf.1
  exact bandMeasure_no_zero K (by linarith : 0 ≤ a) hn
    (bandMeasure_analytic_of_complement K ha ha' hn hf.2) hρ hlt hz

end FormalDerivativeRiemann.Dedekind
