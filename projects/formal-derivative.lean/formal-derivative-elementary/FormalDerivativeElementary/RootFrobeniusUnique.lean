module

public import FormalDerivativeElementary.RootFrobeniusLift
import Mathlib.Tactic

public section

/-! Separation of the integral root labels makes the residue action faithful at every sufficiently large prime. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Polynomial NumberField

attribute [local instance] complexSplitLift splittingLiftField

variable {A : ℤ[X]} {P : ℚ[X]} (hm : A.Monic) (hP : A.map (algebraMap ℤ ℚ) = P)

theorem rootFrobenius_unique {p : ℕ} (hp : separationNorm (integralConjugate hm hP) < p)
    {Q : Ideal (𝓞 P.SplittingField)} [Q.IsMaximal] [CharP (𝓞 P.SplittingField ⧸ Q) p]
    {g h : P.Gal}
    (he : ∀ y : 𝓞 P.SplittingField,
      Ideal.Quotient.mk Q (galRestrict ℤ ℚ P.SplittingField (𝓞 P.SplittingField) g y) =
      Ideal.Quotient.mk Q (galRestrict ℤ ℚ P.SplittingField (𝓞 P.SplittingField) h y)) :
    g = h := by
  let _ := Ideal.Quotient.field Q
  have hinj := integral_reduction_injective _ (integralConjugate_injective hm hP)
    hp (Ideal.Quotient.mk Q)
  apply Polynomial.Gal.galActionHom_injective P ℂ
  apply Equiv.ext
  intro x
  change g • x = h • x
  apply hinj
  simp only [integralConjugate_action]
  exact he _

end FormalDerivativeElementary
