module

public import FormalDerivativeElementary.RootFrobeniusConjugacy
public import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Tactic

public section

/-! The same root separation bound which makes the Frobenius unique also kills every inertia group. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Polynomial Ideal
open scoped Classical Pointwise
attribute [local instance] complexSplitLift splittingLiftField

variable {A : ℤ[X]} {P : ℚ[X]} (hm : A.Monic) (hP : A.map (algebraMap ℤ ℚ) = P)

theorem root_unramified (hi : Irreducible P) {p : ℕ} [Fact p.Prime]
    (hp : separationNorm (integralConjugate hm hP) < p)
    (Q : Ideal (𝓞 P.SplittingField)) [Q.IsMaximal] (hu : Q.under ℤ = Ideal.span {(p:ℤ)}) :
    Q.ramificationIdx ℤ = 1 := by
  let I := Ideal.span ({(p:ℤ)} : Set ℤ)
  have hq : Q.LiesOver I := ⟨hu.symm⟩
  have hchar : CharP (𝓞 P.SplittingField ⧸ Q) p := ringChar.of_eq (by
    rw [Ideal.ringChar_quot,Ideal.absNorm_apply,Submodule.cardQuot_apply,hu,Int.card_ideal_quot])
  have hgal : IsGalois ℚ P.SplittingField := IsGalois.of_separable_splitting_field hi.separable
  let _ := IsIntegralClosure.MulSemiringAction ℤ ℚ P.SplittingField (𝓞 P.SplittingField)
  have hG : IsGaloisGroup (P.SplittingField ≃ₐ[ℚ] P.SplittingField) ℤ (𝓞 P.SplittingField) :=
    .of_isFractionRing _ _ _ ℚ P.SplittingField
  have ht : Q.inertia (P.SplittingField ≃ₐ[ℚ] P.SplittingField) = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    change g = 1
    apply rootFrobenius_unique hm hP hp (Q := Q)
    intro y
    change Ideal.Quotient.mk Q (g • y) =
      Ideal.Quotient.mk Q ((1 : P.SplittingField ≃ₐ[ℚ] P.SplittingField) • y)
    rw [one_smul,Ideal.Quotient.eq]
    exact hg y
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx I Q (P.SplittingField ≃ₐ[ℚ] P.SplittingField),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := P.SplittingField ≃ₐ[ℚ] P.SplittingField) I Q,
    ht]
  simp

end FormalDerivativeElementary
