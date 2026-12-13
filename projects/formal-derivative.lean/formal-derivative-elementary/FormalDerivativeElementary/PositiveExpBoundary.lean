module

public import FormalDerivativeElementary.PositiveExpAxis
import Mathlib.Tactic

public section

/-! A finite endpoint for nonnegative exponential moments obstructs analytic continuation along the real axis. -/
namespace FormalDerivativeElementary

open MeasureTheory ProbabilityTheory Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

theorem exp_interior_of_axis {b c : ℝ} {G : ℂ → ℂ}
    (hX : ∀ᵐ w ∂μ, 0 ≤ X w) (hbc : b ≤ c)
    (hb : b ∈ interior (integrableExpSet X μ))
    (hg : ∀ x ∈ Set.Icc b c, AnalyticAt ℂ G (x:ℂ))
    (he : G =ᶠ[𝓝 (b:ℂ)] complexMGF X μ) :
    c ∈ interior (integrableExpSet X μ) := by
  by_contra hc
  let S := interior (integrableExpSet X μ)
  have ub : c ∈ upperBounds S := by
    intro y hy
    by_contra! h
    exact hc (convex_integrableExpSet.interior.ordConnected.out hb hy ⟨hbc,h.le⟩)
  have hne : S.Nonempty := ⟨b,hb⟩
  have hbd : BddAbove S := ⟨c,ub⟩
  let d := sSup S
  have h₁ : b ≤ d := le_csSup hbd hb
  have h₂ : d ≤ c := csSup_le hne ub
  obtain ⟨r,hr,ha⟩ := (hg d ⟨h₁,h₂⟩).exists_ball_analyticOnNhd
  obtain ⟨y,hy,hy'⟩ := exists_lt_of_lt_csSup hne (show d-r/4 < sSup S by change d-r/4 < d; linarith)
  let u := max b y
  have hu : u ∈ S := by
    rcases max_choice b y with h|h
    · exact (show u = b from h).symm ▸ (show b ∈ S from hb)
    · exact (show u = y from h).symm ▸ hy
  have hbu : b ≤ u := le_max_left _ _
  have hud : u ≤ d := le_csSup hbd hu
  have hu' : d-r/4 < u := hy'.trans_le (le_max_right _ _)
  have hdist : dist (u:ℂ) (d:ℂ) < r/4 := by
    rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hud)]
    linarith
  have hd : DifferentiableOn ℂ G (Metric.ball (u:ℂ) (3*r/4)) := by
    intro z hz
    apply (ha z ?_).differentiableAt.differentiableWithinAt
    rw [Metric.mem_ball] at hz ⊢
    linarith only [hz,hdist,dist_triangle z (u:ℂ) (d:ℂ)]
  have hm := exp_germ_along_axis hbu hb hu (fun x hx =>
    hg x ⟨hx.1,hx.2.trans (hud.trans h₂)⟩) he
  have hf := exp_integrable_of_disk hX hu hd hm (by linarith : 0 ≤ r/2) (by linarith)
  have ht : Set.Ioo u (u+r/2) ⊆ integrableExpSet X μ := fun _ hx =>
    convex_integrableExpSet.ordConnected.out (interior_subset hu) hf ⟨hx.1.le,hx.2.le⟩
  have hmid : u+r/3 ∈ S := interior_maximal ht isOpen_Ioo ⟨by linarith,by linarith⟩
  have hle : u+r/3 ≤ d := le_csSup hbd hmid
  linarith

end FormalDerivativeElementary
