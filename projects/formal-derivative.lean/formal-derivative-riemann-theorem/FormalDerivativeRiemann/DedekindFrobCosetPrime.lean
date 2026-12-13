import FormalDerivativeRiemann.DedekindFrobCosetInterval
import FormalDerivativeRiemann.DedekindPrimitivePolynomial
import FormalDerivativeElementary.CosetInteger

/-! Read one and the same Frobenius distribution on every coset space.
The fixed field is not assumed normal over the rationals. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Polynomial FormalDerivativeElementary Filter Finset MulAction
open scoped Classical
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {A : ℤ[X]} {P : ℚ[X]} (hm : A.Monic) (hP : A.map (algebraMap ℤ ℚ) = P)
  (hi : Irreducible P)
local notation "L" => P.SplittingField
variable (H : Subgroup (P.SplittingField ≃ₐ[ℚ] P.SplittingField))

include hi in
theorem coset_fixed_linear (θ : 𝓞 (IntermediateField.fixedField H))
    (hd : (minpoly ℚ (θ : IntermediateField.fixedField H)).natDegree =
      Module.finrank ℚ (IntermediateField.fixedField H)) (he : 0 < θ.exponent)
    {p : ℕ} (hp : p.Prime) (hidx : θ.exponent < p)
    (hs : separationNorm (cosetInteger H θ) < p) (g : L ≃ₐ[ℚ] L)
    (hg : IsRootFrobenius P p g) :
    Nat.card (fixedBy ((L ≃ₐ[ℚ] L) ⧸ H) g) =
      linearMultiplicity (IntermediateField.fixedField H) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : IsGalois ℚ L := IsGalois.of_separable_splitting_field hi.separable
  obtain ⟨Q,hQ,_,hc,hf⟩ := hg.place
  let _ := Ideal.Quotient.field Q
  have hn : ¬p ∣ θ.exponent := fun h => hidx.not_ge (Nat.le_of_dvd he h)
  rw [linearMultiplicity_eq_root_count θ hp hn]
  exact (coset_fixed_count H θ hd hs (Ideal.Quotient.mk Q) g hf).symm

include hm hP hi in
theorem coset_prime_eq_linear :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      cosetMoment (fun g => placePrimeMass L g p) H =
        (linearMultiplicity (IntermediateField.fixedField H) p : ℝ) := by
  obtain ⟨θ,hmon,_,hd,he⟩ := exists_primitive_polynomial (IntermediateField.fixedField H)
  have hd' : (minpoly ℚ (θ : IntermediateField.fixedField H)).natDegree =
      Module.finrank ℚ (IntermediateField.fixedField H) := by
    rw [← integer_minpoly_map θ, hmon.natDegree_map, hd]
  filter_upwards [eventually_gt_atTop θ.exponent,
    eventually_gt_atTop (separationNorm (cosetInteger H θ)),
    eventually_gt_atTop (separationNorm (integralConjugate hm hP))] with p hidx hs ht hp
  let _ : Fact p.Prime := ⟨hp⟩
  have hsum : ∑ g : L ≃ₐ[ℚ] L, rationalPlaceMass L p g = 1 :=
    rootPlaceMass_sum hm hP hi ht
  unfold cosetMoment
  trans ∑ g : L ≃ₐ[ℚ] L, (linearMultiplicity (IntermediateField.fixedField H) p : ℝ) *
    rationalPlaceMass L p g
  · refine sum_congr rfl fun g _ => ?_
    simp only [placePrimeMass, dite_eq_left hp]
    by_cases hg : IsRootFrobenius P p g
    · rw [coset_fixed_linear hi H θ hd' he hp hidx hs g hg]
    · have hz : rationalPlaceMass L p g = 0 := rootPlaceMass_zero hg
      simp only [hz, mul_zero]
  · rw [← Finset.mul_sum, hsum, mul_one]

end FormalDerivativeRiemann.Dedekind
