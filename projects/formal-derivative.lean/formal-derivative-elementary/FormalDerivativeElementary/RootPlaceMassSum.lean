module

public import FormalDerivativeElementary.RootFrobeniusFiber
import Mathlib.Tactic

public section

/-! Every place contributes to exactly one automorphism. The sum of the normalized local degrees is one. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Polynomial Ideal
open scoped Classical Pointwise
attribute [local instance] complexSplitLift splittingLiftField

variable {A : ℤ[X]} {P : ℚ[X]} (hm : A.Monic) (hP : A.map (algebraMap ℤ ℚ) = P)

theorem rootPlaceMass_sum (hi : Irreducible P) {p : ℕ} [Fact p.Prime]
    (hp : separationNorm (integralConjugate hm hP) < p) :
    ∑ g : P.Gal, rationalPlaceMass P.SplittingField p g = 1 := by
  let _ := IsIntegralClosure.MulSemiringAction ℤ ℚ P.SplittingField (𝓞 P.SplittingField)
  let I := Ideal.span {(p:ℤ)}
  let _ := Fintype.ofFinite (I.primesOver (𝓞 P.SplittingField))
  have hd : (Module.finrank ℚ P.SplittingField : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := P.SplittingField)).ne'
  unfold rationalPlaceMass
  dsimp only
  rw [sum_comm]
  trans ∑ Q : I.primesOver (𝓞 P.SplittingField),
    ((Q.val.ramificationIdx ℤ * Q.val.inertiaDeg ℤ : ℕ) : ℝ) / Module.finrank ℚ P.SplittingField
  · refine sum_congr rfl fun Q _ => ?_
    obtain ⟨g,hg,huniq⟩ := rootFrobenius_unique_at_place hm hP hi hp Q
    have he := root_unramified hm hP hi hp Q.val Q.property.2.over.symm
    rw [sum_eq_single_of_mem (show P.Gal from g) (mem_univ _)]
    · exact ite_eq_left ⟨he,hg⟩
    · intro t _ ht
      exact ite_eq_right (fun h => ht (huniq t h.2))
  · rw [← Finset.sum_div, ← Nat.cast_sum, Ideal.sum_ramification_inertia_eq_finrank,
      RingOfIntegers.rank,div_self hd]

end FormalDerivativeElementary
