import FormalDerivativeRiemann.DedekindProperMass

/-!
# 非单位卷积的障碍不依赖选取的延拓；允许在 1 处有奇点
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem properFold_no_extension {a : ℝ} (ha : 0 ≤ a)
    {ρ : ℂ} (hρ : a < ρ.re) (hlt : ρ.re < 1) (hz : continuedZeta K ρ = 0)
    {G : ℂ → ℂ} (hg : AnalyticOnNhd ℂ G {s | a < s.re ∧ s ≠ 1})
    (he : ∀ s : ℂ, 1 < s.re → G s = LSeries (properFold K) s) : False := by
  have hm : MeromorphicOn (properContinuation K - G) (readoutRegion a) := by
    intro z h
    obtain ⟨ht,hn⟩ := readoutRegion_spec h
    have hz' := continuedZeta_analytic K z ⟨ha.trans_lt ht,hn⟩
    have hf := foldedContinuation_analytic K z ⟨ha.trans_lt ht,hn⟩
    exact (hz'.meromorphicAt.logDeriv.add (hf.add (analyticOn_riemannZeta z hn)).meromorphicAt).sub
      (hg z ⟨ht,hn⟩).meromorphicAt
  have hb : (2 + I : ℂ) ∈ readoutRegion a := Or.inl ⟨by simp; linarith, by simp⟩
  have hr : ρ ∈ readoutRegion a := Or.inr ⟨hρ,hlt⟩
  have hh : meromorphicOrderAt (properContinuation K - G) (2+I) = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (show ∀ᶠ z : ℂ in 𝓝 (2+I), 1 < z.re from
        (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num))] with z h
    rw [Pi.sub_apply, he z h, sub_eq_zero]
    exact (properFold_hasSum K h).tsum_eq.symm
  have heq : properContinuation K =ᶠ[𝓝[≠] ρ] G := by
    change ∀ᶠ z in 𝓝[≠] ρ, properContinuation K z = G z
    simpa only [meromorphicOrderAt_eq_top_iff, Pi.sub_apply, sub_eq_zero] using
      hm.meromorphicOrderAt_eq_top_of_isPreconnected (readoutRegion_preconnected hρ hlt) hb hr hh
  have h := (hg ρ (readoutRegion_spec hr)).meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr heq, properContinuation_pole K (ha.trans_lt hρ) hlt hz] at h
  exact (not_le_of_gt (show (-1 : WithTop ℤ) < 0 from by decide)) h

theorem properFold_right_half_exclusion
    {G : ℂ → ℂ} (hg : AnalyticOnNhd ℂ G {s | 1/2 < s.re ∧ s ≠ 1})
    (he : ∀ s : ℂ, 1 < s.re → G s = LSeries (properFold K) s)
    {ρ : ℂ} (hr : 1/2 < ρ.re) (hne : ρ ≠ 1) : continuedZeta K ρ ≠ 0 := by
  rcases lt_or_ge ρ.re 1 with hlt | hge
  · exact fun hz => properFold_no_extension K (by norm_num) hr hlt hz hg he
  exact continuedZeta_ne_zero_of_one_le K hge hne

end FormalDerivativeRiemann.Dedekind
