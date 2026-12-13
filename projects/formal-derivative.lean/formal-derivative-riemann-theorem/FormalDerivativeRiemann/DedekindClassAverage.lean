import FormalDerivativeRiemann.DedekindPrincipalTheta

/-! Passing between representatives translates the unit cell by a fixed
vector. Trace duality therefore acts on classes even when the trace partner
of the chosen integral representative is fractional. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
variable {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {q : K}
open NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory
open NumberField.mixedEmbedding.fundamentalCone
open scoped Pointwise

theorem fibreAverage_same_class (h : ClassGroup.mk K I = ClassGroup.mk K J)
    (b c : LogWeight K) {t : ℝ} (ht : 0 < t) :
    fibreAverage I b t = fibreAverage J c t := by
  have : VAddInvariantMeasure (unitLattice K) (logSpace K) volume :=
    inferInstanceAs (VAddInvariantMeasure (unitLattice K).toAddSubgroup (logSpace K) volume)
  have : VAddCommClass (logSpace K) (unitLattice K) (logSpace K) :=
    ⟨fun w u x => add_left_comm w u.val x⟩
  have hs : IsAddFundamentalDomain (unitLattice K) (unitCell K) :=
    ZLattice.isAddFundamentalDomain (basisUnitLattice K) volume
  obtain ⟨v, hv⟩ := fibreTheta_class_translate h
  rw [fibreAverage_eq_domain I b t (hs.vadd_of_comm v), fibreAverage_eq_domain J c t hs]
  calc
    _ = ∫ x in unitCell K, fibreTheta I t (v + x) :=
      (measurePreserving_add_left volume v).setIntegral_image_emb
        (measurableEmbedding_const_vadd v) _ _
    _ = _ := by simp_rw [hv t ht]

noncomputable def classAverage (b : LogWeight K) (C : ClassGroup (𝓞 K)) (t : ℝ) : ℂ :=
  fibreAverage (FractionalIdeal.mk0 K (inverseRep K C)) b t

theorem classAverage_of_label (b c : LogWeight K) {C : ClassGroup (𝓞 K)}
    (h : C = (ClassGroup.mk K I)⁻¹) {t : ℝ} (ht : 0 < t) :
    classAverage b C t = fibreAverage I c t := by
  apply fibreAverage_same_class _ b c ht
  rw [ClassGroup.mk_mk0, inverseRep_mk, h, inv_inv]

theorem classAverage_reciprocal (b : LogWeight K) (C : ClassGroup (𝓞 K))
    {t : ℝ} (ht : 0 < t) :
    classAverage b C (1 / t) + (regulator K : ℂ) =
      (t : ℂ) * (classAverage b (traceClass K C) t + (regulator K : ℂ)) := by
  rw [classAverage_of_label b b (traceClass_inverseRep K C) ht]
  exact fibreAverage_regulator _ b ht

theorem classAverage_cone_hasSum (b : LogWeight K) {C : ClassGroup (𝓞 K)}
    {A : (Ideal (𝓞 K))⁰} (hA : ClassGroup.mk0 A = C⁻¹) {t : ℝ} (ht : 0 < t) :
    HasSum (fun a : idealSet K A => ∫ x, coneGaussian t a x) (classAverage b C t) := by
  have he : C = (ClassGroup.mk K (FractionalIdeal.mk0 K A))⁻¹ := by
    rw [ClassGroup.mk_mk0, hA, inv_inv]
  rw [classAverage_of_label b b he ht]
  exact fibreAverage_cone_hasSum A b t

end FormalDerivativeRiemann.Dedekind
