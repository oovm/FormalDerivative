import FormalDerivativeRiemann.DedekindBandMellin
import FormalDerivativeRiemann.RationalFinitePart

/-! The pole terms cancel before evaluating at one. Along the rational real axis the remaining logarithmic derivative has no singularity. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory
variable (K : Type*) [Field K] [NumberField K]

noncomputable def bandContinuation (a C : ℝ) (s : ℂ) : ℂ :=
  (C:ℂ)/(s-a) + (rationalFinitePart s - primeBoundary K s)/s

theorem bandContinuation_eq_integral {a : ℝ} (C : ℝ) {s : ℂ} (hs : 1 < s.re) (ha : a < s.re) :
    bandContinuation K a C s = ∫ t in Set.Ioi (1:ℝ), bandIntegrand K a C s t := by
  have hn : s ≠ 1 := by rintro rfl; norm_num at hs
  have he : LSeries (normMangoldt K) s = -logDeriv (continuedZeta K) s :=
    (continued_logDeriv_series K hs).tsum_eq
  rw [bandMellin_formula K C hs ha,bandContinuation,primeBoundary_series K hs,
    rationalFinitePart_eq hn,he]
  ring

theorem bandContinuation_analytic {a : ℝ} (C : ℝ) {s : ℂ} (hp : 0 < s.re) (ha : a < s.re)
    (hn : regularZeta K s ≠ 0) : AnalyticAt ℂ (bandContinuation K a C) s := by
  have hz : s ≠ 0 := by rintro rfl; norm_num at hp
  have hs : s - (a:ℂ) ≠ 0 := sub_ne_zero.mpr fun he => ha.ne (by rw [he,ofReal_re])
  have hr := regularZeta_analytic K s hp
  have hb : AnalyticAt ℂ (primeBoundary K) s := (hr.deriv.div hr hn).neg
  have hd : AnalyticAt ℂ (fun z : ℂ => z-a) s := analyticAt_id.sub analyticAt_const
  exact ((show AnalyticAt ℂ (fun _ : ℂ => (C:ℂ)) s from analyticAt_const).div hd hs).add (((rationalFinitePart_analytic s).sub hb).div analyticAt_id hz)

theorem rational_bandContinuation_axis {a : ℝ} (ha : 0 ≤ a) (C : ℝ) {x : ℝ} (hx : a < x) :
    AnalyticAt ℂ (bandContinuation ℚ a C) (x:ℂ) :=
  bandContinuation_analytic ℚ C (ha.trans_lt hx) hx (rational_regular_nonzero (ha.trans_lt hx))

end FormalDerivativeRiemann.Dedekind
