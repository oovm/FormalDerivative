import FormalDerivativeRiemann.DedekindFrobIntervalLower
import FormalDerivativeRiemann.DedekindSplitPrimeInterval

/-! The identity class admits a direct lower bound. A degree-one place of
the splitting field forces all Frobenius lifts to be the identity, so no
class-by-class distribution result is needed for this one class. -/
namespace FormalDerivativeRiemann.Dedekind
open Finset Filter Topology NumberField Polynomial FormalDerivativeElementary
open scoped Classical
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {A : ℤ[X]} {P : ℚ[X]} (hm : A.Monic) (hP : A.map (algebraMap ℤ ℚ) = P)
    (hi : Irreducible P)

include hi in
theorem identity_mass_of_linear {p : ℕ} (hp : p.Prime)
    (ht : separationNorm (integralConjugate hm hP) < p)
    (hl : linearMultiplicity P.SplittingField p ≠ 0) :
    placePrimeMass P.SplittingField 1 p = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q,hQ⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hl :
    0 < (linearPrimes P.SplittingField p).card)
  let π := (reductionEquiv P.SplittingField hp).symm ⟨Q,hQ⟩
  have hone := auxiliary_split_of_reduction P hp π
  unfold placePrimeMass
  rw [dite_eq_left hp]
  have hs := rootPlaceMass_sum hm hP hi ht
  refine Eq.trans (Finset.sum_eq_single_of_mem
    (f := fun g : P.Gal => rationalPlaceMass P.SplittingField p g)
    (1 : P.Gal) (mem_univ _) ?_).symm hs
  intro g _ hg
  apply rootPlaceMass_zero
  intro h
  have hc := rootFrobenius_isConj hm hP hi ht h hone
  exact hg (by simpa using hc)

include hi in
theorem identity_weight_dominates {p : ℕ}
    (ht : separationNorm (integralConjugate hm hP) < p) :
    linearLogWeight P.SplittingField p ≤
      (Module.finrank ℚ P.SplittingField : ℝ) * placeLogWeight (1 : P.Gal) p := by
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ P.SplittingField))
    (placeLogWeight_mem (1 : P.Gal) p).1
  by_cases hp : p.Prime
  · by_cases hl : linearMultiplicity P.SplittingField p = 0
    · simpa [linearLogWeight,hp,hl] using hn
    have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    have hd : (linearMultiplicity P.SplittingField p : ℝ) ≤ Module.finrank ℚ P.SplittingField :=
      Nat.cast_le.mpr (linearMultiplicity_le _ hp)
    have ht' := identity_mass_of_linear hm hP hi hp ht hl
    unfold linearLogWeight placeLogWeight
    rw [ite_eq_left hp]
    erw [ht']
    rw [one_mul, ← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (Real.log_nonneg hp'))
        (sub_nonneg.mpr hp')) (sq_nonneg _)
  · simpa [linearLogWeight,hp] using hn

include hm hP hi in
theorem identity_interval_lower {a b c : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : c < (Real.log b - Real.log a) / Module.finrank ℚ P.SplittingField) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, c < ∑ p ∈ scaledInterval a b s, placeLogWeight (1 : P.Gal) p := by
  let D := (Module.finrank ℚ P.SplittingField : ℝ)
  have hd : 0 < D := by unfold D; exact_mod_cast Module.finrank_pos
  have hlim : Tendsto (fun s : ℝ => ⌊a*s⁻¹⌋₊) (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop ha)
  filter_upwards [linear_interval_lower P.SplittingField ha hab ((lt_div_iff₀ hd).mp hc),
    hlim.eventually (eventually_ge_atTop (separationNorm (integralConjugate hm hP)))]
    with s hs ht
  apply (mul_lt_mul_iff_left₀ hd).mp
  rw [mul_comm c, mul_comm _ D, Finset.mul_sum]
  rw [mul_comm c] at hs
  exact hs.trans_le (sum_le_sum fun p h =>
    identity_weight_dominates hm hP hi (ht.trans_lt (mem_Ioc.mp h).1))

end FormalDerivativeRiemann.Dedekind
