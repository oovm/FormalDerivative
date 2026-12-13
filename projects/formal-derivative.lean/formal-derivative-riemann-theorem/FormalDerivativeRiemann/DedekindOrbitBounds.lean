import FormalDerivativeRiemann.DedekindFibreOrbits

/-! A single compact majorant bounds the integrals of the norms over all
cone points and all translates. This justifies regrouping by unit orbits. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
open NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory
open NumberField.mixedEmbedding.fundamentalCone

variable {J : (Ideal (𝓞 K))⁰}

theorem coneGaussian_continuous (t : ℝ) (a : idealSet K J) : Continuous (coneGaussian t a) :=
  (gaussian_scale_cont a.val).comp
    (continuous_pi (fibreScale_continuous (FractionalIdeal.mk0 K J) t))

noncomputable def unitCell (K : Type*) [Field K] [NumberField K] : Set (logSpace K) :=
  ZSpan.fundamentalDomain ((basisUnitLattice K).ofZLatticeBasis ℝ)

theorem coneGaussian_cell_integrable (t : ℝ) (p : idealSet K J × unitLattice K) :
    IntegrableOn (fun x => coneGaussian t p.1 (p.2.val + x)) (unitCell K) := by
  have hc : Continuous (fun x => coneGaussian t p.1 (p.2.val + x)) :=
    (coneGaussian_continuous t p.1).comp (continuous_const.add continuous_id)
  exact (hc.continuousOn.integrableOn_compact
    (ZSpan.fundamentalDomain_isBounded ((basisUnitLattice K).ofZLatticeBasis ℝ)).isCompact_closure
      (μ := volume)).mono_set subset_closure

theorem coneGaussian_cell_summable (J : (Ideal (𝓞 K))⁰) (t : ℝ) :
    Summable (fun p : idealSet K J × unitLattice K =>
      ∫ x in unitCell K, ‖coneGaussian t p.1 (p.2.val + x)‖) := by
  have hc : IsCompact (closure (unitCell K)) :=
    (ZSpan.fundamentalDomain_isBounded ((basisUnitLattice K).ofZLatticeBasis ℝ)).isCompact_closure
  have hc' := hc.insert (0 : logSpace K)
  obtain ⟨g, hg, hb⟩ := fibreTheta_majorant (FractionalIdeal.mk0 K J) t hc'
    ⟨0, Set.mem_insert _ _⟩
  have hv : volume (unitCell K) < ⊤ :=
    lt_of_le_of_lt (measure_mono subset_closure) hc.measure_lt_top
  refine ((hg.comp_injective (coneUnitEquiv J).injective).mul_right
    (volume.real (unitCell K))).of_norm_bounded ?_
  intro p
  apply norm_setIntegral_le_of_norm_le_const hv
  intro x hx
  rw [norm_norm, coneGaussian_translate]
  exact hb (coneUnitEquiv J p) x (Set.mem_insert_of_mem _ (subset_closure hx))

theorem coneGaussian_cell_hasSum (J : (Ideal (𝓞 K))⁰) (t : ℝ) (b : LogWeight K) :
    HasSum (fun p : idealSet K J × unitLattice K =>
      ∫ x in unitCell K, coneGaussian t p.1 (p.2.val + x))
      (fibreAverage (FractionalIdeal.mk0 K J) b t) := by
  letI : Countable (idealSet K J × unitLattice K) :=
    (coneUnitEquiv J).injective.countable
  have hs : IsAddFundamentalDomain (unitLattice K) (unitCell K) :=
    ZLattice.isAddFundamentalDomain (basisUnitLattice K) volume
  rw [fibreAverage_eq_domain _ _ _ hs]
  have he := hasSum_integral_of_summable_integral_norm
    (F := fun (p : idealSet K J × unitLattice K) x => coneGaussian t p.1 (p.2.val + x))
    (μ := volume.restrict (unitCell K))
    (coneGaussian_cell_integrable t) (coneGaussian_cell_summable J t)
  simp only [(coneGaussian_hasSum J t _).tsum_eq] at he
  exact he

end FormalDerivativeRiemann.Dedekind
