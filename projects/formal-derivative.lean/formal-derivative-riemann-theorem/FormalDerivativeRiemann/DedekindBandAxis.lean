import FormalDerivativeRiemann.DedekindBandMeasure

/-! Transport the initial exponential moments to the half-plane using only the absence of real zeros on the relevant ray. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem bandMeasure_initial {a C : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hn : ∀ t : ℝ, 1 ≤ t → 0 ≤ primeBandKernel K a C t) {x : ℝ} (hx : x < -2) :
    x ∈ interior (integrableExpSet Real.log (bandMeasure K a C)) := by
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [gt_mem_nhds hx] with y hy
  let s : ℂ := -(y:ℂ)-1
  have hr : 1 < s.re := by simp only [s,sub_re,neg_re,ofReal_re,one_re]; linarith
  have hi := (bandMeasure_integrable_iff K ha hn s).mpr
    (bandIntegrand_integrable K C hr (ha'.trans_lt hr))
  rw [show -(s+1) = (y:ℂ) by unfold s; ring] at hi
  change Integrable (fun t => Real.exp (y * Real.log t)) (bandMeasure K a C)
  simpa only [Complex.norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using hi.norm

theorem bandMeasure_interior {a C : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hn : ∀ t : ℝ, 1 ≤ t → 0 ≤ primeBandKernel K a C t)
    (hz : ∀ x : ℝ, a < x → regularZeta K (x:ℂ) ≠ 0)
    {y : ℝ} (hy : y < -a-1) :
    y ∈ interior (integrableExpSet Real.log (bandMeasure K a C)) := by
  by_cases h : y < -2
  · exact bandMeasure_initial K ha ha' hn h
  let G (z : ℂ) := bandContinuation K a C (-z-1)
  refine FormalDerivativeElementary.exp_interior_of_axis (G := G)
    (bandMeasure_log_nonneg K a C) (by linarith : (-3:ℝ) ≤ y)
    (bandMeasure_initial K ha ha' hn (by norm_num)) ?_ ?_
  · intro x hx
    have hax : a < -x-1 := by linarith [hx.2]
    have hg := bandContinuation_analytic K C (s := ((-x-1:ℝ):ℂ))
      (ha.trans_lt hax) hax (hz _ hax)
    rw [ofReal_sub,ofReal_neg,ofReal_one] at hg
    have hlin : AnalyticAt ℂ (fun z : ℂ => -z-1) (x:ℂ) := by fun_prop
    exact AnalyticAt.comp (f := fun z : ℂ => -z-1) (g := bandContinuation K a C) hg hlin
  · have hh : ∀ᶠ z : ℂ in 𝓝 ((-3:ℝ):ℂ), z.re < -2 :=
      continuous_re.continuousAt.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hh] with z hz'
    have hr : 1 < (-z-1).re := by rw [sub_re,neg_re,one_re]; linarith
    unfold G
    rw [bandContinuation_eq_integral K C hr (ha'.trans_lt hr),← bandMeasure_mgf K ha hn,
      show -(-z-1+1) = z by ring]

end FormalDerivativeRiemann.Dedekind
