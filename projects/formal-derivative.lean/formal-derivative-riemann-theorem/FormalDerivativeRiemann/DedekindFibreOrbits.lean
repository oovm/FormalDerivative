import FormalDerivativeRiemann.DedekindFibreDomain
import FormalDerivativeRiemann.DedekindUnfoldCone

/-! Every nonzero embedded ideal element has nonzero norm. Thus the cone
decomposition misses exactly the zero mode. Torsion is already in the cone. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
open NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding.fundamentalCone

variable {J : (Ideal (𝓞 K))⁰}

theorem archLattice_norm_nonzero (y : ArchLattice K J) (hy : y ≠ 0) :
    mixedEmbedding.norm y.val ≠ 0 := by
  obtain ⟨a, _, ha⟩ := (mem_idealLattice K _).mp y.property
  exact fun hz => hy (Subtype.ext ((norm_eq_zero_iff' ⟨a, ha⟩).mp hz))

private noncomputable def coneUnitPoint (p : idealSet K J × unitLattice K) :
    {y : ArchLattice K J // y ≠ 0} :=
  ⟨unfoldCone p, by
    intro h
    have hn := unfoldCone_norm p.1 p.2
    change mixedEmbedding.norm (unfoldCone p).val = _ at hn
    rw [h, Submodule.coe_zero, map_zero] at hn
    exact p.1.property.1.2 hn.symm⟩

noncomputable def coneUnitEquiv (J : (Ideal (𝓞 K))⁰) :
    (idealSet K J × unitLattice K) ≃ {y : ArchLattice K J // y ≠ 0} :=
  Equiv.ofBijective coneUnitPoint (by
    constructor
    · exact fun _ _ h => unfoldCone_injective J (congrArg Subtype.val h)
    · intro y
      obtain ⟨p, hp⟩ := mem_range_unfoldCone y.val (archLattice_norm_nonzero y.val y.property)
      exact ⟨p, Subtype.ext hp⟩)

theorem coneUnitEquiv_apply (a : idealSet K J) (l : unitLattice K) :
    (coneUnitEquiv J (a,l)).val.val = logUnit l • a.val := rfl

noncomputable def coneGaussian (t : ℝ) (a : idealSet K J) (x : logSpace K) : ℂ :=
  mixedGaussian (fibreScale (FractionalIdeal.mk0 K J) t x) a.val

theorem coneGaussian_translate (t : ℝ) (x : logSpace K) (a : idealSet K J) (l : unitLattice K) :
    coneGaussian t a (l.val + x) =
      mixedGaussian (fibreScale (FractionalIdeal.mk0 K J) t x) (coneUnitEquiv J (a,l)).val.val := by
  rw [coneUnitEquiv_apply, ← fibreGaussian_unit, logUnit_spec, coneGaussian]

theorem coneGaussian_hasSum (J : (Ideal (𝓞 K))⁰) (t : ℝ) (x : logSpace K) :
    HasSum (fun p : idealSet K J × unitLattice K => coneGaussian t p.1 (p.2.val + x))
      (fibreTheta (FractionalIdeal.mk0 K J) t x) := by
  let I := FractionalIdeal.mk0 K J
  have hs := (puncturedTheta_summable I _ (fibreScale_pos I t x)).of_norm.hasSum
  refine ((coneUnitEquiv J).hasSum_iff.mpr hs).congr_fun ?_
  rintro ⟨a,l⟩
  exact coneGaussian_translate t x a l

theorem fibreTheta_orbits (J : (Ideal (𝓞 K))⁰) (t : ℝ) (x : logSpace K) :
    fibreTheta (FractionalIdeal.mk0 K J) t x =
      ∑' a : idealSet K J, ∑' l : unitLattice K, coneGaussian t a (l.val + x) := by
  have hs := coneGaussian_hasSum J t x
  exact hs.tsum_eq.symm.trans hs.summable.tsum_prod

end FormalDerivativeRiemann.Dedekind
