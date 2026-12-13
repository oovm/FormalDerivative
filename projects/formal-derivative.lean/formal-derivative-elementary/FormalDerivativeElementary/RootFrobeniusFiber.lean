module

public import FormalDerivativeElementary.RationalPlaceMass
import Mathlib.Tactic

public section

/-! Existence and uniqueness at every prescribed place, not just at some place over the given prime. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Polynomial Ideal
open scoped Classical Pointwise
attribute [local instance] complexSplitLift splittingLiftField

variable {A : ℤ[X]} {P : ℚ[X]} (hm : A.Monic) (hP : A.map (algebraMap ℤ ℚ) = P)

theorem rootFrobenius_unique_at_place (hi : Irreducible P) {p : ℕ} [Fact p.Prime]
    (hp : separationNorm (integralConjugate hm hP) < p)
    (Q : (Ideal.span {(p:ℤ)}).primesOver (𝓞 P.SplittingField)) :
    let _ := IsIntegralClosure.MulSemiringAction ℤ ℚ P.SplittingField (𝓞 P.SplittingField)
    ∃! g : P.SplittingField ≃ₐ[ℚ] P.SplittingField, IsArithFrobAt ℤ g Q.val := by
  let _ := IsIntegralClosure.MulSemiringAction ℤ ℚ P.SplittingField (𝓞 P.SplittingField)
  have hgal : IsGalois ℚ P.SplittingField := IsGalois.of_separable_splitting_field hi.separable
  have hinv := Algebra.isInvariant_of_isGalois ℤ ℚ P.SplittingField (𝓞 P.SplittingField)
  have hu := Q.property.2.over.symm
  have hc : CharP (𝓞 P.SplittingField ⧸ Q.val) p := ringChar.of_eq (by
    rw [Ideal.ringChar_quot,Ideal.absNorm_apply,Submodule.cardQuot_apply,hu,Int.card_ideal_quot])
  have hne : Q.val ≠ ⊥ := by
    have he := Ideal.natCast_mem_of_charP_quotient p Q.val
    intro hh
    rw [hh,Ideal.mem_bot] at he
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) he
  have hfin : Finite (𝓞 P.SplittingField ⧸ Q.val) := Ring.HasFiniteQuotients.finiteQuotient hne
  obtain ⟨g,hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ
    (P.SplittingField ≃ₐ[ℚ] P.SplittingField) Q.val
  refine ⟨g,hg,fun t ht => ?_⟩
  exact rootFrobenius_unique hm hP hp (Q := Q.val) (g := t) (h := g)
    (fun y => (ht.mk_apply y).trans (hg.mk_apply y).symm)

end FormalDerivativeElementary
