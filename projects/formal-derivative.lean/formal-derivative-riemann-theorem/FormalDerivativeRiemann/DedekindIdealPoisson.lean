import FormalDerivativeRiemann.DedekindTraceUnique
import FormalDerivativeRiemann.DedekindTraceSeries

/-! The trace readings determine the full translated Gaussian period.
At the origin this exchanges the ideal with its trace partner and inverts
every archimedean scale, with the arithmetic volume factor retained. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
open MeasureTheory

theorem idealPeriod_coset (a : InfinitePlace K → ℝ) (x z : mixedSpace K)
    (hx : x - z ∈ idealLattice K I) : idealPeriod I a x = idealPeriod I a z := by
  let u : idealLattice K I := ⟨x - z, hx⟩
  unfold idealPeriod
  refine Eq.trans ?_ ((Equiv.addRight u).tsum_eq
    (fun v : idealLattice K I => mixedGaussian a (v.val + z)))
  apply tsum_congr
  intro v
  change mixedGaussian a (v.val + x) = mixedGaussian a ((v.val + (x - z)) + z)
  rw [add_assoc, sub_add_cancel]

theorem traceSeries_coset (c : idealLattice K (tracePartner I) → ℂ) (x z : mixedSpace K)
    (hx : x - z ∈ idealLattice K I) : traceSeries I c x = traceSeries I c z := by
  unfold traceSeries
  apply tsum_congr
  intro y
  have he := (trace_phase_coset_iff I x z).mpr hx (-y)
  simp only [Submodule.coe_neg, traceReadout_comm x (-y.val), traceReadout_comm z (-y.val),
    map_neg, traceReadout_comm y.val x, traceReadout_comm y.val z] at he
  rw [he]

/-- Fourier inversion on the actual mixed space, including all boundary points. -/
theorem idealGaussian_fourier_inversion (a : InfinitePlace K → ℝ) (ha : ∀ w, 0 < a w) :
    idealPeriod I a = traceSeries I (reciprocalCoeffs I a) := by
  have hp := idealPeriod_continuous I a ha
  have hd := traceSeries_continuous I _ (reciprocalCoeffs_summable I a ha)
  have hs := fundamentalDomain_idealLattice K I
  apply sub_eq_zero.mp
  refine trace_period_unique I hs _ (hp.sub hd) ?_ ?_
  · intro x z hx
    simp only [Pi.sub_apply, idealPeriod_coset I a x z hx, traceSeries_coset I _ x z hx]
  · intro y
    have hc : Continuous (fun x => tracePhase (traceReadout y.val x)) := by
      have ht : Continuous tracePhase := by unfold tracePhase; fun_prop
      exact ht.comp (traceReadout y.val).continuous_of_finiteDimensional
    have hb := (ZSpan.fundamentalDomain_isBounded (fractionalIdealLatticeBasis K I)).isCompact_closure
    have hi := ((hc.mul hp).continuousOn.integrableOn_compact (μ := volume) hb).mono_set
      subset_closure
    have hj := ((hc.mul hd).continuousOn.integrableOn_compact (μ := volume) hb).mono_set
      subset_closure
    simp only [Pi.sub_apply, mul_sub]
    have hsub := integral_sub hi hj
    simp only [Pi.mul_apply] at hsub
    exact hsub.trans (sub_eq_zero.mpr (reciprocalSeries_matching I a ha y hs).symm)

/-- Multidimensional Gaussian Poisson summation for any nonzero fractional ideal. -/
theorem idealGaussian_poisson (a : InfinitePlace K → ℝ) (ha : ∀ w, 0 < a w) :
    (∑' u : idealLattice K I, mixedGaussian a u.val) =
      (thetaScale I a : ℂ)⁻¹ * ∑' y : idealLattice K (tracePartner I), mixedGaussian a⁻¹ y.val := by
  simpa only [idealPeriod, add_zero] using
    (congrFun (idealGaussian_fourier_inversion I a ha) 0).trans (reciprocalSeries_zero I a)

end FormalDerivativeRiemann.Dedekind
