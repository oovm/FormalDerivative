import FormalDerivativeRiemann.RationalNormCount
import FormalDerivativeRiemann.RationalParityMellin
import FormalDerivativeRiemann.DedekindRegularZeta

/-! Identify the rational continuation in the strip and exclude real zeros of the regularized function on the whole positive axis. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem rational_continuation_strip {s : ℂ} (hs : 0 < s.re) (ht : s.re < 1) :
    continuedZeta ℚ s = riemannZeta s := by
  let U := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}
  let V := {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1}
  have hc : IsPreconnected (U ∪ V) := by
    have h₁ : Convex ℝ {z : ℂ | 0 < z.re} := convex_halfSpace_gt reLm.isLinear 0
    have h₂ : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_gt imLm.isLinear 0
    have h₃ : Convex ℝ {z : ℂ | z.re < 1} := convex_halfSpace_lt reLm.isLinear 1
    apply (h₁.inter h₂).isPreconnected.union (s.re + I) _ _ (h₁.inter h₃).isPreconnected
    · simp [hs]
    · simp [hs,ht]
  have hn : ∀ z ∈ U ∪ V, z ≠ (1:ℂ) := by
    rintro z hz rfl
    simp [U,V] at hz
  have hl : AnalyticOnNhd ℂ (continuedZeta ℚ) (U ∪ V) := fun z hz =>
    continuedZeta_analytic ℚ z ⟨hz.elim And.left And.left,hn z hz⟩
  have hr : AnalyticOnNhd ℂ riemannZeta (U ∪ V) := fun z hz => analyticOn_riemannZeta z (hn z hz)
  have he : (2 + I : ℂ) ∈ U ∪ V := Or.inl (by norm_num [U])
  refine hl.eqOn_of_preconnected_of_eventuallyEq hr hc he ?_ (show s ∈ U ∪ V from Or.inr ⟨hs,ht⟩)
  filter_upwards [(show ∀ᶠ z : ℂ in 𝓝 (2+I), 1 < z.re from
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num))] with z hz
  exact (continuedZeta_eq_series ℚ hz).trans (rational_series hz)

theorem rational_regular_nonzero {x : ℝ} (hx : 0 < x) : regularZeta ℚ (x:ℂ) ≠ 0 := by
  rcases lt_or_ge x 1 with h|h
  · have he : (x:ℂ) ≠ 1 := by exact_mod_cast h.ne
    rw [(regularZeta_near ℚ he).eq_of_nhds, rational_continuation_strip (s := (x:ℂ)) hx h]
    exact mul_ne_zero (sub_ne_zero.mpr he) (rational_zeta_real_nonzero hx)
  · exact regularZeta_nonzero ℚ h

end FormalDerivativeRiemann.Dedekind
