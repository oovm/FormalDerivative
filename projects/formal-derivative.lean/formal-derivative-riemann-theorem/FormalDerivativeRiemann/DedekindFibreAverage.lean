import FormalDerivativeRiemann.DedekindFibreContinuity

/-! Average the two orientations of the unit logarithms. This keeps the same
partition on both sides of reciprocity without choosing boundary representatives. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
open NumberField.Units.dirichletUnitTheorem MeasureTheory

theorem logWeight_mul_integrable (b : LogWeight K) {f : logSpace K → ℂ} (hf : Continuous f) :
    Integrable (fun x => (b.val x : ℂ) * f x) := by
  have hc := (Complex.continuous_ofReal.comp b.smooth.continuous).mul hf
  apply hc.integrable_of_hasCompactSupport
  apply Bornology.IsBounded.isCompact_closure
  apply b.bounded.subset
  intro x hx
  exact fun h => hx (by simp [h])

noncomputable def fibrePair (t : ℝ) (x : logSpace K) : ℂ :=
  (fibreTheta I t x + fibreTheta I t (-x)) / 2

theorem fibrePair_continuous (t : ℝ) : Continuous (fibrePair I t) := by
  have h := fibreTheta_continuous I t
  exact (h.add (h.comp continuous_neg)).div_const _

theorem fibrePair_reciprocal {t : ℝ} (ht : 0 < t) (x : logSpace K) :
    fibrePair I (1 / t) x + 1 = (t : ℂ) * (fibrePair (tracePartner I) t x + 1) := by
  have h := fibreTheta_reciprocal I ht (-x)
  rw [neg_neg] at h
  unfold fibrePair
  linear_combination (fibreTheta_reciprocal I ht x + h) / 2

noncomputable def fibreAverage (b : LogWeight K) (t : ℝ) : ℂ :=
  ∫ x : logSpace K, (b.val x : ℂ) * fibrePair I t x

noncomputable def logMass (b : LogWeight K) : ℂ :=
  ∫ x : logSpace K, (b.val x : ℂ)

/-- The constant is independent of the ideal and the radial scale. -/
theorem fibreAverage_reciprocal (b : LogWeight K) {t : ℝ} (ht : 0 < t) :
    fibreAverage I b (1 / t) + logMass b =
      (t : ℂ) * (fibreAverage (tracePartner I) b t + logMass b) := by
  have hb : Integrable (fun x => (b.val x : ℂ)) := by
    simpa only [mul_one] using logWeight_mul_integrable b (continuous_const (y := (1 : ℂ)))
  unfold fibreAverage logMass
  rw [← integral_add (logWeight_mul_integrable b (fibrePair_continuous I _)) hb,
    ← integral_add (logWeight_mul_integrable b (fibrePair_continuous (tracePartner I) _)) hb,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simpa only [mul_add, mul_one, mul_left_comm (t : ℂ) (b.val x : ℂ),
    mul_comm (t : ℂ) (b.val x : ℂ)] using
    congrArg (fun z : ℂ => (b.val x : ℂ) * z) (fibrePair_reciprocal I ht x)

end FormalDerivativeRiemann.Dedekind
