import FormalDerivativeRiemann.DedekindLogPole
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.MellinTransform

/-!
# 素理想幂的中心化读数与解析障碍
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology NumberField Asymptotics MeasureTheory Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def primeDeviation : ℕ → ℂ := (fun n => normMangoldt K n) - 1

noncomputable def primeError (n : ℕ) : ℂ := ∑ k ∈ Icc 1 n, primeDeviation K k

theorem primeError_eq (n : ℕ) :
    primeError K n = (∑ k ∈ Icc 1 n, normMangoldt K k) - (n : ℂ) := by
  simp [primeError, primeDeviation, sum_sub_distrib]

theorem primeDeviation_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (primeDeviation K) s :=
  (show LSeriesSummable (normMangoldt K) s from (continued_logDeriv_series K hs).summable).sub
    (LSeriesSummable_one_iff.mpr hs)

theorem primeDeviation_series {s : ℂ} (hs : 1 < s.re) :
    LSeries (primeDeviation K) s = -logDeriv (continuedZeta K) s - riemannZeta s := by
  have hm : LSeriesSummable (normMangoldt K) s := (continued_logDeriv_series K hs).summable
  rw [primeDeviation, LSeries_sub hm (LSeriesSummable_one_iff.mpr hs), LSeries_one_eq_riemannZeta hs]
  exact congrArg (fun z => z - riemannZeta s) (continued_logDeriv_series K hs).tsum_eq

theorem primeDeviation_no_extension {a : ℝ} (ha : 0 ≤ a) {ρ : ℂ} (hρ : a < ρ.re)
    (hlt : ρ.re < 1) (hz : continuedZeta K ρ = 0)
    {G : ℂ → ℂ} (hg : AnalyticOnNhd ℂ G {s | a < s.re})
    (he : ∀ s : ℂ, 1 < s.re → G s = LSeries (primeDeviation K) s) : False := by
  let H := fun z => -(G z + riemannZeta z)
  have hH (z : ℂ) (h : z ∈ readoutRegion a) : AnalyticAt ℂ H z := by
    obtain ⟨ht,hn⟩ := readoutRegion_spec h
    exact ((hg z ht).add (analyticOn_riemannZeta z hn)).neg
  have hm : MeromorphicOn (logDeriv (continuedZeta K) - H) (readoutRegion a) := by
    intro z h
    obtain ⟨ht,hn⟩ := readoutRegion_spec h
    exact (continuedZeta_analytic K z ⟨ha.trans_lt ht,hn⟩).meromorphicAt.logDeriv.sub
      (hH z h).meromorphicAt
  have hb : (2 + I : ℂ) ∈ readoutRegion a := Or.inl ⟨by simp; linarith, by simp⟩
  have hr : ρ ∈ readoutRegion a := Or.inr ⟨hρ,hlt⟩
  have heq : logDeriv (continuedZeta K) =ᶠ[𝓝[≠] ρ] H := by
    have hh : meromorphicOrderAt (logDeriv (continuedZeta K) - H) (2+I) = ⊤ := by
      rw [meromorphicOrderAt_eq_top_iff]
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (show ∀ᶠ z : ℂ in 𝓝 (2 + I), 1 < z.re from
          (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num))] with z h
      simp [H, he z h, primeDeviation_series K h]
    change ∀ᶠ z in 𝓝[≠] ρ, logDeriv (continuedZeta K) z = H z
    simpa only [meromorphicOrderAt_eq_top_iff, Pi.sub_apply, sub_eq_zero] using
      hm.meromorphicOrderAt_eq_top_of_isPreconnected (readoutRegion_preconnected hρ hlt) hb hr hh
  have h := (hH ρ hr).meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr heq, continued_logDeriv_pole K (ha.trans_lt hρ) hlt hz] at h
  exact (not_le_of_gt (show (-1 : WithTop ℤ) < 0 from by decide)) h

end FormalDerivativeRiemann.Dedekind
