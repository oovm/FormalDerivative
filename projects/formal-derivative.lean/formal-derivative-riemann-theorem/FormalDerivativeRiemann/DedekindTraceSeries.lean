import FormalDerivativeRiemann.DedekindPeriodConvergence
import FormalDerivativeRiemann.DedekindTraceOrthogonal

/-! Reconstruct an absolutely summable trace series and test it on the original
ideal cell. Orthogonality identifies its coefficients, not yet its point values
with those of the original period. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary MeasureTheory
open scoped Classical nonZeroDivisors ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

noncomputable def traceSeries (c : idealLattice K (tracePartner I) → ℂ)
    (x : mixedSpace K) : ℂ :=
  ∑' z, tracePhase (-traceReadout z.val x) * c z

private theorem phase_norm (t : ℝ) : ‖tracePhase t‖ = 1 := by
  simp [tracePhase, Complex.norm_exp]

private theorem phase_cont : Continuous tracePhase := by
  unfold tracePhase
  fun_prop

theorem traceSeries_continuous (c : idealLattice K (tracePartner I) → ℂ)
    (hc : Summable (fun z => ‖c z‖)) : Continuous (traceSeries I c) := by
  unfold traceSeries
  refine continuous_tsum (fun z => ?_) hc (fun z x => ?_)
  · exact (phase_cont.comp (traceReadout z.val).continuous_of_finiteDimensional.neg).mul
      continuous_const
  · simp only [norm_mul, phase_norm, one_mul, le_refl]

theorem traceSeries_coefficient (c : idealLattice K (tracePartner I) → ℂ)
    (hc : Summable (fun z => ‖c z‖)) (y : idealLattice K (tracePartner I))
    {s : Set (mixedSpace K)} (hs : IsAddFundamentalDomain (idealLattice K I) s) :
    (∫ x in s, tracePhase (traceReadout y.val x) * traceSeries I c x) /
      (ZLattice.covolume (idealLattice K I) : ℂ) = c y := by
  have hv := ZLattice.covolume_ne_zero (idealLattice K I) volume
  have hfin : volume s ≠ ∞ := by
    intro htop
    apply hv
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ hs, measureReal_def, htop,
      ENNReal.toReal_top]
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hfin
  let F := fun (z : idealLattice K (tracePartner I)) (x : mixedSpace K) =>
    tracePhase (traceReadout y.val x) * tracePhase (-traceReadout z.val x) * c z
  have hn (z : idealLattice K (tracePartner I)) (x : mixedSpace K) : ‖F z x‖ = ‖c z‖ := by
    simp only [F, norm_mul, phase_norm, one_mul]
  have hint (z) : Integrable (F z) (volume.restrict s) := by
    have hcont : Continuous (F z) :=
      ((phase_cont.comp (traceReadout y.val).continuous_of_finiteDimensional).mul
        (phase_cont.comp (traceReadout z.val).continuous_of_finiteDimensional.neg)).mul
        continuous_const
    exact (integrable_const ‖c z‖).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (hn z x).le)
  have hsum : Summable (fun z => ∫ x in s, ‖F z x‖) := by
    simp_rw [hn, setIntegral_const, smul_eq_mul]
    exact hc.mul_left _
  have he (x : mixedSpace K) :
      tracePhase (traceReadout y.val x) * traceSeries I c x = ∑' z, F z x := by
    simp only [traceSeries, F, mul_assoc, tsum_mul_left]
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hint hsum, tsum_eq_single y]
  · simp only [F, integral_mul_const, dual_phase_orthogonal I y y hs, ite_true]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hv)
  · intro z hz
    simp only [F, integral_mul_const, dual_phase_orthogonal I y z hs, ite_eq_right (Ne.symm hz),
      zero_mul]

noncomputable def reciprocalCoeffs (a : InfinitePlace K → ℝ)
    (z : idealLattice K (tracePartner I)) : ℂ :=
  (thetaScale I a : ℂ)⁻¹ * mixedGaussian a⁻¹ z.val

theorem reciprocalCoeffs_summable (a : InfinitePlace K → ℝ) (ha : ∀ w, 0 < a w) :
    Summable (fun z => ‖reciprocalCoeffs I a z‖) := by
  have h := idealPeriod_summable (tracePartner I) a⁻¹ (fun w => inv_pos.mpr (ha w)) 0
  simpa only [reciprocalCoeffs, norm_mul, add_zero] using h.mul_left ‖(thetaScale I a : ℂ)⁻¹‖

theorem reciprocalSeries_matching (a : InfinitePlace K → ℝ) (ha : ∀ w, 0 < a w)
    (y : idealLattice K (tracePartner I)) {s : Set (mixedSpace K)}
    (hs : IsAddFundamentalDomain (idealLattice K I) s) :
    (∫ x in s, tracePhase (traceReadout y.val x) * traceSeries I (reciprocalCoeffs I a) x) =
      ∫ x in s, tracePhase (traceReadout y.val x) * idealPeriod I a x := by
  have hv := Complex.ofReal_ne_zero.mpr (ZLattice.covolume_ne_zero (idealLattice K I) volume)
  apply (div_left_inj₀ hv).mp
  exact (traceSeries_coefficient I _ (reciprocalCoeffs_summable I a ha) y hs).trans
    (idealPeriod_coefficient I a ha y hs).symm

theorem reciprocalSeries_zero (a : InfinitePlace K → ℝ) :
    traceSeries I (reciprocalCoeffs I a) 0 =
      (thetaScale I a : ℂ)⁻¹ * idealPeriod (tracePartner I) a⁻¹ 0 := by
  simp [traceSeries, reciprocalCoeffs, idealPeriod, tracePhase, tsum_mul_left]

end FormalDerivativeRiemann.Dedekind
