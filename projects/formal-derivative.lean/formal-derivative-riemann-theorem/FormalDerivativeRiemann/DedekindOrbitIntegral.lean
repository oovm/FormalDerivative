import FormalDerivativeRiemann.DedekindOrbitBounds

/-! An individual orbit inherits summability from the joint lattice bound.
Unfolding its translates turns the cell integral into an integral on the
entire logarithmic space, without a second torsion factor. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
open NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory
open NumberField.mixedEmbedding.fundamentalCone

variable {J : (Ideal (𝓞 K))⁰}

theorem coneGaussian_integrable (t : ℝ) (a : idealSet K J) :
    Integrable (coneGaussian t a) := by
  have hs : IsAddFundamentalDomain (unitLattice K) (unitCell K) :=
    ZLattice.isAddFundamentalDomain (basisUnitLattice K) volume
  have : VAddInvariantMeasure (unitLattice K) (logSpace K) volume :=
    inferInstanceAs (VAddInvariantMeasure (unitLattice K).toAddSubgroup (logSpace K) volume)
  have hpair : Function.Injective (fun l : unitLattice K => (a,l)) :=
    fun _ _ h => congrArg Prod.snd h
  have hn := (coneGaussian_cell_summable J t).comp_injective hpair
  simp only [Function.comp_def] at hn
  have he (l : unitLattice K) :
      (∫⁻ x in unitCell K, ‖coneGaussian t a (l.val + x)‖ₑ) =
        ENNReal.ofReal (∫ x in unitCell K, ‖coneGaussian t a (l.val + x)‖) :=
    (ofReal_integral_norm_eq_lintegral_eNorm (coneGaussian_cell_integrable t (a,l))).symm
  refine ⟨(coneGaussian_continuous t a).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, hs.lintegral_eq_tsum'' (fun x => ‖coneGaussian t a x‖ₑ)]
  change (∑' l : unitLattice K, ∫⁻ x in unitCell K, ‖coneGaussian t a (l.val + x)‖ₑ) < ⊤
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => integral_nonneg (fun _ => norm_nonneg _)) hn]
  exact ENNReal.ofReal_lt_top

theorem coneGaussian_orbit_hasSum (t : ℝ) (a : idealSet K J) :
    HasSum (fun l : unitLattice K => ∫ x in unitCell K, coneGaussian t a (l.val + x))
      (∫ x, coneGaussian t a x) := by
  have hs : IsAddFundamentalDomain (unitLattice K) (unitCell K) :=
    ZLattice.isAddFundamentalDomain (basisUnitLattice K) volume
  have : VAddInvariantMeasure (unitLattice K) (logSpace K) volume :=
    inferInstanceAs (VAddInvariantMeasure (unitLattice K).toAddSubgroup (logSpace K) volume)
  obtain ⟨b⟩ := logWeight_nonempty K
  have hpair : Function.Injective (fun l : unitLattice K => (a,l)) :=
    fun _ _ h => congrArg Prod.snd h
  have hn := (coneGaussian_cell_hasSum J t b).summable.comp_injective hpair
  simp only [Function.comp_def] at hn
  exact hn.hasSum_iff.mpr (hs.integral_eq_tsum'' _ (coneGaussian_integrable t a)).symm

theorem fibreAverage_cone_hasSum (J : (Ideal (𝓞 K))⁰) (b : LogWeight K) (t : ℝ) :
    HasSum (fun a : idealSet K J => ∫ x, coneGaussian t a x)
      (fibreAverage (FractionalIdeal.mk0 K J) b t) :=
  (coneGaussian_cell_hasSum J t b).prod_fiberwise (coneGaussian_orbit_hasSum t)

theorem fibreAverage_cone (J : (Ideal (𝓞 K))⁰) (b : LogWeight K) (t : ℝ) :
    fibreAverage (FractionalIdeal.mk0 K J) b t =
      ∑' a : idealSet K J, ∫ x, coneGaussian t a x :=
  (fibreAverage_cone_hasSum J b t).tsum_eq.symm

end FormalDerivativeRiemann.Dedekind
