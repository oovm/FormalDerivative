import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Tactic
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# 经典 ζ 的零点必阻止中心化素幂读数的解析延拓
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000


/-- 从 Λ(n) 减去常数 1 后，Dirichlet 读数在绝对收敛区的延拓。 -/
noncomputable def centeredReadout (s : ℂ) : ℂ := -logDeriv riemannZeta s - riemannZeta s

theorem logDeriv_pole_of_zero {ρ : ℂ} (hz : riemannZeta ρ = 0) :
    meromorphicOrderAt (logDeriv riemannZeta) ρ = -1 := by
  have hn : ρ ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero hz
  have ha : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hn
  apply meromorphicOrderAt_logDeriv_eq_neg_one
  · intro h
    obtain ⟨c, hc, ht⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero ha.meromorphicAt h
    exact hc ((tendsto_nhds_unique ht ha.continuousAt.continuousWithinAt).trans hz)
  · apply (analyticOn_riemannZeta.meromorphicOn).meromorphicOrderAt_ne_top_of_isPreconnected
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
      (show (2 : ℂ) ∈ ({1} : Set ℂ)ᶜ by simp) hn
    rw [ne_eq, meromorphicOrderAt_eq_top_iff]
    intro hz'
    obtain ⟨z, he, hh⟩ := (hz'.and (eventually_nhdsWithin_of_eventually_nhds
      (show ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re from
        (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)))).exists
    exact riemannZeta_ne_zero_of_one_lt_re hh he

/-- 右侧有一处零点，就不可能把读数从 Re s > 1 解析延拓到整个右半平面。
绕开 s=1 所用的两个凸域只依赖于零点实部所在的区间。 -/
theorem no_analytic_readout_of_zero {ρ : ℂ} {a : ℝ} (hz : riemannZeta ρ = 0)
    (hρ : a < ρ.re) {G : ℂ → ℂ} (ha : ∀ z : ℂ, a < z.re → AnalyticAt ℂ G z)
    (he : ∀ z : ℂ, 1 < z.re → G z = centeredReadout z) : False := by
  have hlt : ρ.re < 1 := lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hz)
  let U := {z : ℂ | a < z.re} ∩ {z : ℂ | 0 < z.im}
  let V := {z : ℂ | a < z.re} ∩ {z : ℂ | z.re < 1}
  have hs : IsPreconnected (U ∪ V) := by
    have h₁ : Convex ℝ {z : ℂ | a < z.re} := convex_halfSpace_gt reLm.isLinear a
    have h₂ : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_gt imLm.isLinear 0
    have h₃ : Convex ℝ {z : ℂ | z.re < 1} := convex_halfSpace_lt reLm.isLinear 1
    apply (h₁.inter h₂).isPreconnected.union (ρ.re + I) _ _ (h₁.inter h₃).isPreconnected
    · simp [hρ]
    · simp [hρ, hlt]
  have hr : ρ ∈ U ∪ V := Or.inr ⟨hρ, hlt⟩
  have hb : (2 + I : ℂ) ∈ U ∪ V := Or.inl ⟨by simp; linarith, by simp⟩
  let H := fun z => -(G z + riemannZeta z)
  have hm : MeromorphicOn (logDeriv riemannZeta - H) (U ∪ V) := by
    intro z hz'
    have ht : a < z.re ∧ z ≠ 1 := by
      rcases hz' with ⟨h,hi⟩|⟨h,hi⟩
      · exact ⟨h, by rintro rfl; simp at hi⟩
      · exact ⟨h, by rintro rfl; simp at hi⟩
    have hu := analyticOn_riemannZeta z ht.2
    exact hu.meromorphicAt.logDeriv.sub ((ha z ht.1).add hu).neg.meromorphicAt
  have heq : logDeriv riemannZeta =ᶠ[𝓝[≠] ρ] H := by
    have hh : meromorphicOrderAt (logDeriv riemannZeta - H) (2+I) = ⊤ := by
      rw [meromorphicOrderAt_eq_top_iff]
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (show ∀ᶠ z : ℂ in 𝓝 (2 + I), 1 < z.re from
         (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num))] with z hz'
      simp [H, he z hz', centeredReadout]
    change ∀ᶠ z in 𝓝[≠] ρ, logDeriv riemannZeta z = H z
    simpa only [meromorphicOrderAt_eq_top_iff, Pi.sub_apply, sub_eq_zero] using
      hm.meromorphicOrderAt_eq_top_of_isPreconnected hs hb hr hh
  have ht : ρ ≠ 1 := by rintro rfl; simp at hlt
  have han : AnalyticAt ℂ H ρ := ((ha ρ hρ).add (analyticOn_riemannZeta ρ ht)).neg
  have h := han.meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr heq, logDeriv_pole_of_zero hz] at h
  exact (not_le_of_gt (show (-1 : WithTop ℤ) < 0 from by decide)) h

end FormalDerivativeRiemann.ClassicalZeta
