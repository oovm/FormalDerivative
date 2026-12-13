import FormalDerivativeRiemann.DedekindTraceDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Use the dense trace span with the original cell measure. Vanishing against
the conjugate of the error gives zero energy; lattice translates and continuity
then recover every point, even if the chosen cell omits the origin. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
open MeasureTheory
open scoped Pointwise ENNReal

variable {s : Set (mixedSpace K)}

private theorem cell_finite (hs : IsAddFundamentalDomain (idealLattice K I) s) :
    IsFiniteMeasure (volume.restrict s) := by
  apply isFiniteMeasure_restrict.mpr
  intro he
  apply ZLattice.covolume_ne_zero (idealLattice K I) volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ hs, measureReal_def, he,
    ENNReal.toReal_top]

private theorem cell_int (hs : IsAddFundamentalDomain (idealLattice K I) s)
    (g : C(IdealTorus I, ℂ)) :
    Integrable (fun x : mixedSpace K => g (QuotientAddGroup.mk x)) (volume.restrict s) := by
  have : CompactSpace (IdealTorus I) := idealTorus_compact I
  have := cell_finite I hs
  have hc : Continuous (QuotientAddGroup.mk : mixedSpace K → IdealTorus I) :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous
  exact (integrable_const ‖g‖).mono' (g.continuous.comp hc).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => g.norm_coe_le_norm _)

private noncomputable def cellIntegral (hs : IsAddFundamentalDomain (idealLattice K I) s) :
    C(IdealTorus I, ℂ) →L[ℂ] ℂ := by
  have : CompactSpace (IdealTorus I) := idealTorus_compact I
  have := cell_finite I hs
  let L : C(IdealTorus I, ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun g => ∫ x in s, g (QuotientAddGroup.mk x)
    map_add' := fun f g => integral_add (cell_int I hs f) (cell_int I hs g)
    map_smul' := by
      intro c g
      simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul, integral_const_mul] }
  apply L.mkContinuous ((volume.restrict s).real Set.univ)
  intro g
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall
    fun x => g.norm_coe_le_norm (QuotientAddGroup.mk x))

theorem trace_tests_extend (hs : IsAddFundamentalDomain (idealLattice K I) s)
    (f : C(IdealTorus I, ℂ))
    (hf : ∀ y : idealLattice K (tracePartner I),
      (∫ x in s, tracePhase (traceReadout y.val x) * f (QuotientAddGroup.mk x)) = 0)
    (g : C(IdealTorus I, ℂ)) :
    (∫ x in s, g (QuotientAddGroup.mk x) * f (QuotientAddGroup.mk x)) = 0 := by
  have : CompactSpace (IdealTorus I) := idealTorus_compact I
  let L := (cellIntegral I hs).comp (ContinuousLinearMap.mul ℂ C(IdealTorus I, ℂ) f)
  have hd : Dense (Submodule.span ℂ (Set.range (traceCharacter I)) : Set C(IdealTorus I, ℂ)) := by
    intro p
    change p ∈ (Submodule.span ℂ (Set.range (traceCharacter I))).topologicalClosure
    rw [traceCharacter_span_dense]
    exact Submodule.mem_top
  have he : L = 0 := by
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨y, rfl⟩
    change (cellIntegral I hs) (f * traceCharacter I y) = 0
    rw [mul_comm]
    exact hf y
  have hz : (cellIntegral I hs) (f * g) = 0 := DFunLike.congr_fun he g
  rw [mul_comm] at hz
  exact hz

theorem trace_period_unique (hs : IsAddFundamentalDomain (idealLattice K I) s)
    (f : mixedSpace K → ℂ) (hc : Continuous f)
    (hp : ∀ x z, x - z ∈ idealLattice K I → f x = f z)
    (hf : ∀ y : idealLattice K (tracePartner I),
      (∫ x in s, tracePhase (traceReadout y.val x) * f x) = 0) :
    f = 0 := by
  let F := torusLift I f hc hp
  have he := trace_tests_extend I hs F hf (star F)
  change (∫ x in s, conj (f x) * f x) = 0 at he
  have hn (x : mixedSpace K) : conj (f x) * f x = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [hn] at he
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at he
  have hint := (cell_int I hs (star F * F)).norm
  change Integrable (fun x => ‖conj (f x) * f x‖) (volume.restrict s) at hint
  simp only [norm_mul, Complex.norm_conj, ← pow_two] at hint
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖f x‖) hint).mp he
  have hz : f =ᵐ[volume.restrict s] 0 := by
    filter_upwards [hae] with x hx
    simpa using hx
  have : VAddInvariantMeasure (idealLattice K I) (mixedSpace K) volume :=
    inferInstanceAs (VAddInvariantMeasure (idealLattice K I).toAddSubgroup (mixedSpace K) volume)
  apply Measure.eq_of_ae_eq (μ := volume) _ hc continuous_zero
  rw [Filter.EventuallyEq, ae_iff] at hz ⊢
  apply hs.measure_zero_of_invariant
  · intro u
    ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    change (¬ f ((-u).val + x) = 0) ↔ (¬ f x = 0)
    rw [hp _ x (by rw [add_sub_cancel_right]; exact (-u).property)]
  · change (volume.restrict s) (f ⁻¹' ({0} : Set ℂ)ᶜ) = 0 at hz
    rw [Measure.restrict_apply (hc.measurable (measurableSet_singleton 0).compl)] at hz
    exact hz

end FormalDerivativeRiemann.Dedekind
