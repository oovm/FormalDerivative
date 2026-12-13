module

public import FormalDerivativeElementary.RootPlaceMassSum
public import FormalDerivativeElementary.ConjugacyFiberMass
import Mathlib.Tactic

public section

/-! Convert actual place masses to the rational prime indicator without an asymptotic density hypothesis. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Polynomial Ideal
open scoped Classical Pointwise
attribute [local instance] complexSplitLift splittingLiftField

variable {A : ℤ[X]} {P : ℚ[X]} (hm : A.Monic) (hP : A.map (algebraMap ℤ ℚ) = P)

theorem rootPlaceMass_zero {p : ℕ} [Fact p.Prime] {g : P.Gal}
    (hn : ¬ IsRootFrobenius P p g) : rationalPlaceMass P.SplittingField p g = 0 := by
  unfold rationalPlaceMass
  refine sum_eq_zero fun Q _ => ite_eq_right (fun h => ?_)
  exact hn (IsRootFrobenius.of_place Q.val Q.property.2.over.symm h.2)

theorem rootPlaceMass_indicator (hi : Irreducible P) {p : ℕ} [Fact p.Prime]
    (hp : separationNorm (integralConjugate hm hP) < p) (g : P.Gal) :
    (Module.finrank ℚ P.SplittingField : ℝ) * conjugacyMass (ConjClasses.mk g) *
        rationalPlaceMass P.SplittingField p g =
      ((if IsRootFrobenius P p g then 1 else 0 : ℕ):ℝ) := by
  split
  · rename_i hg
    have hgal : IsGalois ℚ P.SplittingField := IsGalois.of_separable_splitting_field hi.separable
    have hcard : Fintype.card P.Gal = Module.finrank ℚ P.SplittingField := by
      rw [← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ P.SplittingField
    rw [Nat.cast_one,← hcard]
    apply conjugacyFiber_normalize (fun t : P.Gal => rationalPlaceMass P.SplittingField p t)
      (rootPlaceMass_sum hm hP hi hp) (fun _ _ h => rationalPlaceMass_conj p h)
    intro t ht
    exact rootPlaceMass_zero (fun hf => ht (rootFrobenius_isConj hm hP hi hp hf hg))
  · rename_i hg
    rw [rootPlaceMass_zero hg,mul_zero,Nat.cast_zero]

end FormalDerivativeElementary
