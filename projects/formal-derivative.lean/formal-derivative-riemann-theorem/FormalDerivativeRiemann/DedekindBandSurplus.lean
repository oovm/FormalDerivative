import FormalDerivativeRiemann.DedekindBandHalfPlane

/-! A zero beyond a regular real ray forces positive excess on all endpoint pairs in arbitrarily late bands. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem bandMeasure_no_zero {a C : ℝ} (ha₀ : 0 ≤ a)
    (hn : ∀ t : ℝ, 1 ≤ t → 0 ≤ primeBandKernel K a C t)
    (hm : AnalyticOnNhd ℂ (fun s : ℂ => complexMGF Real.log (bandMeasure K a C) (-(s+1)))
      {s | a < s.re})
    {ρ : ℂ} (hρ : a < ρ.re) (hlt : ρ.re < 1) (hz : continuedZeta K ρ = 0) : False := by
  have ha' := (hρ.trans hlt).le
  let M (s : ℂ) := complexMGF Real.log (bandMeasure K a C) (-(s+1))
  change AnalyticOnNhd ℂ M {s | a < s.re} at hm
  let G (s : ℂ) := s * ((C:ℂ)/(s-a) - M s)
  refine primeDeviation_no_extension K ha₀ hρ hlt hz (G := G) ?_ ?_
  · intro s hs
    have hne : s - (a:ℂ) ≠ 0 := by
      apply sub_ne_zero.mpr
      exact fun he => (show a < s.re from hs).ne (by rw [he, ofReal_re])
    exact analyticAt_id.mul (((analyticAt_const.div
      (analyticAt_id.sub analyticAt_const) hne)).sub (hm s hs))
  · intro s hs
    have hne : s ≠ 0 := by rintro rfl; norm_num at hs
    unfold G M
    rw [bandMeasure_mgf K ha₀ hn, bandMellin_formula K C hs (ha'.trans_lt hs),
      primeDeviation_series K hs]
    rw [sub_add_cancel_left, mul_neg, mul_div_cancel₀ _ hne]
    ring

theorem bandSurplus_of_zero {a : ℝ} (ha : 1/2 < a)
    (hreal : ∀ x : ℝ, a < x → regularZeta K (x:ℂ) ≠ 0)
    {ρ : ℂ} (hρ : a < ρ.re) (hlt : ρ.re < 1) (hz : continuedZeta K ρ = 0) :
    bandSurplus (primeBandError K) a := by
  by_contra h
  have ha' := (hρ.trans hlt).le
  have ha₀ : 0 ≤ a := by linarith
  obtain ⟨C,_,hn⟩ := primeBandKernel_nonneg K ha ha' h
  exact bandMeasure_no_zero K ha₀ hn (bandMeasure_analytic K ha₀ ha' hn hreal) hρ hlt hz

theorem rational_bandSurplus_of_zero {a : ℝ} (ha : 1/2 < a)
    {ρ : ℂ} (hρ : a < ρ.re) (hlt : ρ.re < 1) (hz : continuedZeta ℚ ρ = 0) :
    bandSurplus (primeBandError ℚ) a :=
  bandSurplus_of_zero ℚ ha (fun _ hx => rational_regular_nonzero (by linarith)) hρ hlt hz

end FormalDerivativeRiemann.Dedekind
