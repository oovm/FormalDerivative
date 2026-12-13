module

public import FormalDerivativeElementary.PositiveExpMoment
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic

public section

/-! Recover the exponential integral at every forward real displacement inside an analytic disk. -/
namespace FormalDerivativeElementary

open MeasureTheory ProbabilityTheory Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

theorem exp_integrable_of_disk {c h R : ℝ} {G : ℂ → ℂ}
    (hX : ∀ᵐ w ∂μ, 0 ≤ X w) (hc : c ∈ interior (integrableExpSet X μ))
    (hg : DifferentiableOn ℂ G (Metric.ball (c:ℂ) R))
    (he : G =ᶠ[𝓝 (c:ℂ)] complexMGF X μ) (hh : 0 ≤ h) (hr : h < R) :
    c+h ∈ integrableExpSet X μ := by
  have hm : ((c:ℂ)+(h:ℂ)) ∈ Metric.ball (c:ℂ) R := by
    simpa [Metric.mem_ball,dist_eq_norm,Real.norm_of_nonneg hh] using hr
  have ht := Complex.hasSum_taylorSeries_on_ball hg hm
  have heq (n : ℕ) : iteratedDeriv n G (c:ℂ) =
      ((∫ w, X w ^ n * Real.exp (c * X w) ∂μ : ℝ) : ℂ) := by
    rw [he.iteratedDeriv_eq n,iteratedDeriv_complexMGF (z := (c:ℂ)) (μ := μ) (X := X) hc,
      ← integral_complex_ofReal]
    simp [Complex.ofReal_exp]
  apply exp_integrable_of_moment_sum hX hh hc
  have ht' := Complex.reCLM.hasSum ht
  refine ht'.summable.congr fun n => ?_
  simp only [Complex.reCLM_apply,add_sub_cancel_left,smul_eq_mul,heq]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

end FormalDerivativeElementary
