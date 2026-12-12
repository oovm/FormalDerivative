import FormalDerivativeRiemann.DedekindContinuation
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.LSeries.ZetaZeros

/-!
# 实际延拓函数的对数导数与按范数聚合的素理想幂
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology NumberField
set_option autoImplicit false
set_option maxHeartbeats 780000

variable (K : Type*) [Field K] [NumberField K]

theorem continued_logDeriv_series {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (normMangoldt K) s (-logDeriv (continuedZeta K) s) := by
  have h : continuedZeta K =ᶠ[𝓝 s] dedekindZeta K := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    exact continuedZeta_eq_series K hz
  rw [(logDeriv_congr_nhds h).eq_of_nhds]
  exact normMangoldt_hasSum K hs

theorem formalLog_continued_hasSum {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (FormalDerivative.logDerivative (fun n => Complex.log n)
      (normCount K) (normInverse K)) s (-logDeriv (continuedZeta K) s) := by
  rw [logDerivative_normCount]
  exact continued_logDeriv_series K hs

/-- This connected region reaches any point of the left strip from above the point 1. -/
def readoutRegion (a : ℝ) : Set ℂ :=
  ({z : ℂ | a < z.re} ∩ {z : ℂ | 0 < z.im}) ∪
    ({z : ℂ | a < z.re} ∩ {z : ℂ | z.re < 1})

theorem readoutRegion_preconnected {a : ℝ} {ρ : ℂ} (hρ : a < ρ.re) (hlt : ρ.re < 1) :
    IsPreconnected (readoutRegion a) := by
  have h₁ : Convex ℝ {z : ℂ | a < z.re} := convex_halfSpace_gt reLm.isLinear a
  have h₂ : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_gt imLm.isLinear 0
  have h₃ : Convex ℝ {z : ℂ | z.re < 1} := convex_halfSpace_lt reLm.isLinear 1
  apply (h₁.inter h₂).isPreconnected.union (ρ.re + I) _ _ (h₁.inter h₃).isPreconnected
  · simp [hρ]
  · simp [hρ, hlt]

theorem readoutRegion_spec {a : ℝ} {s : ℂ} (hs : s ∈ readoutRegion a) :
    a < s.re ∧ s ≠ 1 := by
  rcases hs with ⟨h,hi⟩|⟨h,hi⟩
  · exact ⟨h, by rintro rfl; simp at hi⟩
  · exact ⟨h, by rintro rfl; simp at hi⟩

theorem continued_logDeriv_pole {ρ : ℂ} (hp : 0 < ρ.re) (hlt : ρ.re < 1)
    (hz : continuedZeta K ρ = 0) :
    meromorphicOrderAt (logDeriv (continuedZeta K)) ρ = -1 := by
  have hne : ρ ≠ 1 := fun he => hlt.ne (by rw [he, one_re])
  have ha := continuedZeta_analytic K ρ ⟨hp, hne⟩
  apply meromorphicOrderAt_logDeriv_eq_neg_one
  · intro h
    obtain ⟨c, hc, ht⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero ha.meromorphicAt h
    exact hc ((tendsto_nhds_unique ht ha.continuousAt.continuousWithinAt).trans hz)
  · have hm : MeromorphicOn (continuedZeta K) (readoutRegion 0) :=
      fun z h => (continuedZeta_analytic K z (readoutRegion_spec h)).meromorphicAt
    have hb : (2 + I : ℂ) ∈ readoutRegion 0 := Or.inl ⟨by norm_num, by simp⟩
    have hr : ρ ∈ readoutRegion 0 := Or.inr ⟨hp,hlt⟩
    apply hm.meromorphicOrderAt_ne_top_of_isPreconnected (readoutRegion_preconnected hp hlt) hb hr
    rw [ne_eq, meromorphicOrderAt_eq_top_iff]
    intro h
    obtain ⟨s, he, hs⟩ := (h.and (eventually_nhdsWithin_of_eventually_nhds
      (show ∀ᶠ z : ℂ in 𝓝 (2+I), 1 < z.re from
        (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)))).exists
    exact dedekindZeta_ne_zero K hs ((continuedZeta_eq_series K hs).symm.trans he)

end FormalDerivativeRiemann.Dedekind
