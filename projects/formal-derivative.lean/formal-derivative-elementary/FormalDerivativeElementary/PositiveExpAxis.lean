module

public import FormalDerivativeElementary.PositiveExpDisk
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic

public section

/-! Transport the equality of analytic germs along the real interval of convergence. -/
namespace FormalDerivativeElementary

open MeasureTheory ProbabilityTheory Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

theorem exp_germ_along_axis {b c : ℝ} {G : ℂ → ℂ}
    (hbc : b ≤ c) (hb : b ∈ interior (integrableExpSet X μ))
    (hc : c ∈ interior (integrableExpSet X μ))
    (hg : ∀ x ∈ Set.Icc b c, AnalyticAt ℂ G (x:ℂ))
    (he : G =ᶠ[𝓝 (b:ℂ)] complexMGF X μ) :
    G =ᶠ[𝓝 (c:ℂ)] complexMGF X μ := by
  let S := Complex.ofReal '' Set.Icc b c
  have hS : IsPreconnected S := isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  have h₁ : (b:ℂ) ∈ S := ⟨b,⟨le_rfl,hbc⟩,rfl⟩
  have h₂ : (c:ℂ) ∈ S := ⟨c,⟨hbc,le_rfl⟩,rfl⟩
  have hG : AnalyticOnNhd ℂ G S := by
    rintro _ ⟨x,hx,rfl⟩
    exact hg x hx
  have hM : AnalyticOnNhd ℂ (complexMGF X μ) S := by
    rintro _ ⟨x,hx,rfl⟩
    exact analyticAt_complexMGF (convex_integrableExpSet.interior.ordConnected.out hb hc hx)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (((hG _ h₂).eventually_analyticAt).and (hM _ h₂).eventually_analyticAt)
  have hU := hS.union (c:ℂ) h₂ (Metric.mem_ball_self hr)
    (convex_ball (c:ℂ) r).isPreconnected
  have hG' : AnalyticOnNhd ℂ G (S ∪ Metric.ball (c:ℂ) r) :=
    fun z hz => hz.elim (hG z) (fun h => (hball h).1)
  have hM' : AnalyticOnNhd ℂ (complexMGF X μ) (S ∪ Metric.ball (c:ℂ) r) :=
    fun z hz => hz.elim (hM z) (fun h => (hball h).2)
  have hEq := hG'.eqOn_of_preconnected_of_eventuallyEq hM' hU (Or.inl h₁) he
  filter_upwards [Metric.ball_mem_nhds (c:ℂ) hr] with z hz using hEq (Or.inr hz)

end FormalDerivativeElementary
