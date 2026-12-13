import FormalDerivativeRiemann.DedekindFibreAverage
import Mathlib.NumberTheory.NumberField.Units.Regulator

/-! Unfold an integrable function along the unit lattice. The partition has
mass equal to the regulator, including when the logarithmic space is zero. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
open NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory

theorem integral_logTranslate {s : Set (logSpace K)}
    (hs : IsAddFundamentalDomain (unitLattice K) s)
    (f : logSpace K → ℂ) (hf : Integrable f) :
    (∫ x in s, ∑' l : unitLattice K, f (l.val + x)) = ∫ x, f x := by
  have : VAddInvariantMeasure (unitLattice K) (logSpace K) volume :=
    inferInstanceAs (VAddInvariantMeasure (unitLattice K).toAddSubgroup (logSpace K) volume)
  rw [integral_tsum]
  · exact (hs.integral_eq_tsum'' f hf).symm
  · intro l
    exact (hf.1.comp_quasiMeasurePreserving
      (measurePreserving_add_left volume l.val).quasiMeasurePreserving).restrict
  · exact ne_of_lt ((hs.lintegral_eq_tsum'' (fun x => ‖f x‖ₑ)).symm.trans_lt hf.2)

theorem logWeight_integral_eq_domain (b : LogWeight K) {s : Set (logSpace K)}
    (hs : IsAddFundamentalDomain (unitLattice K) s)
    {f : logSpace K → ℂ} (hf : Continuous f)
    (hp : ∀ (l : unitLattice K) x, f (l.val + x) = f x) :
    (∫ x, (b.val x : ℂ) * f x) = ∫ x in s, f x := by
  rw [← integral_logTranslate hs _ (logWeight_mul_integrable b hf)]
  apply setIntegral_congr_fun₀ hs.nullMeasurableSet
  intro x _
  simp only [hp, tsum_mul_right, ← Complex.ofReal_tsum, (b.partition x).tsum_eq,
    Complex.ofReal_one, one_mul]

theorem logMass_eq_regulator (b : LogWeight K) :
    logMass b = (regulator K : ℂ) := by
  have hs := ZLattice.isAddFundamentalDomain (basisUnitLattice K) volume
  have he := logWeight_integral_eq_domain b hs (continuous_const (y := (1 : ℂ)))
    (fun _ _ => rfl)
  rw [regulator, ZLattice.covolume_eq_measure_fundamentalDomain _ _ hs]
  simpa only [logMass, mul_one, setIntegral_const, Complex.real_smul, measureReal_def] using he

theorem fibreAverage_regulator (b : LogWeight K) {t : ℝ} (ht : 0 < t) :
    fibreAverage I b (1 / t) + (regulator K : ℂ) =
      (t : ℂ) * (fibreAverage (tracePartner I) b t + (regulator K : ℂ)) := by
  simpa only [logMass_eq_regulator] using fibreAverage_reciprocal I b ht

end FormalDerivativeRiemann.Dedekind
