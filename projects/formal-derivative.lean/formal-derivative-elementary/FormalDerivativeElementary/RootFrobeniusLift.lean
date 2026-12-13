module

public import FormalDerivativeElementary.ArithmeticFrobeniusPlace
import Mathlib.Tactic

public section

/-! Every sufficiently large prime has a genuine place and a Frobenius lift whose fixed points count the roots of the given integral polynomial. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Polynomial NumberField

local instance complexSplitLift (P : ℚ[X]) : Fact ((P.map (algebraMap ℚ ℂ)).Splits) :=
  ⟨IsAlgClosed.splits _⟩
local instance splittingLiftField (P : ℚ[X]) : NumberField P.SplittingField :=
  NumberField.of_module_finite ℚ _

variable {A : ℤ[X]} {P : ℚ[X]} (hm : A.Monic) (hP : A.map (algebraMap ℤ ℚ) = P)

def IsRootFrobenius (P : ℚ[X]) (p : ℕ) (g : P.Gal) : Prop :=
  ∃ Q : Ideal (𝓞 P.SplittingField), Q.IsMaximal ∧
    Q.under ℤ = Ideal.span {(p:ℤ)} ∧ CharP (𝓞 P.SplittingField ⧸ Q) p ∧
    ∀ y : 𝓞 P.SplittingField,
      Ideal.Quotient.mk Q (galRestrict ℤ ℚ P.SplittingField (𝓞 P.SplittingField) g y) =
        (Ideal.Quotient.mk Q y)^p

theorem IsRootFrobenius.place {p : ℕ} {g : P.Gal} (hg : IsRootFrobenius P p g) :
  ∃ Q : Ideal (𝓞 P.SplittingField), Q.IsMaximal ∧
    Q.under ℤ = Ideal.span {(p:ℤ)} ∧ CharP (𝓞 P.SplittingField ⧸ Q) p ∧
    ∀ y : 𝓞 P.SplittingField,
      Ideal.Quotient.mk Q (galRestrict ℤ ℚ P.SplittingField (𝓞 P.SplittingField) g y) =
        (Ideal.Quotient.mk Q y)^p := hg

theorem rootFrobenius_exists (hi : Irreducible P) (p : ℕ) [Fact p.Prime] :
    ∃ g : P.Gal, IsRootFrobenius P p g := by
  have hg : IsGalois ℚ P.SplittingField := IsGalois.of_separable_splitting_field hi.separable
  obtain ⟨Q,g,hQ,hu,hc,hf⟩ := arithmetic_place_exists P.SplittingField p
  exact ⟨g,Q,hQ,hu,hc,hf⟩

theorem rootFrobenius_count (hi : Irreducible P) {p : ℕ} [Fact p.Prime]
    (hp : separationNorm (integralConjugate hm hP) < p) {g : P.Gal}
    (hf : IsRootFrobenius P p g) :
    Nat.card {x : ZMod p // (A.map (Int.castRingHom (ZMod p))).eval x = 0} =
      Nat.card (MulAction.fixedBy (P.rootSet ℂ) g) := by
  obtain ⟨Q,hQ,_,hc,hg⟩ := hf
  let _ := Ideal.Quotient.field Q
  exact conjugate_fixed_count hm hP hi hp (Ideal.Quotient.mk Q) g hg

end FormalDerivativeElementary
