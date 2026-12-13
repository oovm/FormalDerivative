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

theorem IsRootFrobenius.of_place {p : ℕ} {g : P.Gal}
    (Q : Ideal (𝓞 P.SplittingField)) [Q.IsMaximal] (hu : Q.under ℤ = Ideal.span {(p:ℤ)})
    (hf : let _ := IsIntegralClosure.MulSemiringAction ℤ ℚ P.SplittingField (𝓞 P.SplittingField)
          IsArithFrobAt ℤ (show P.SplittingField ≃ₐ[ℚ] P.SplittingField from g) Q) :
    IsRootFrobenius P p g := by
  let _ := IsIntegralClosure.MulSemiringAction ℤ ℚ P.SplittingField (𝓞 P.SplittingField)
  have hc : CharP (𝓞 P.SplittingField ⧸ Q) p := ringChar.of_eq (by
    rw [Ideal.ringChar_quot,Ideal.absNorm_apply,Submodule.cardQuot_apply,hu,Int.card_ideal_quot])
  refine ⟨Q,inferInstance,hu,hc,fun y => ?_⟩
  have he := hf.mk_apply y
  rw [hu,Int.card_ideal_quot] at he
  exact he

theorem IsRootFrobenius.place {p : ℕ} {g : P.Gal} (hg : IsRootFrobenius P p g) :
  ∃ Q : Ideal (𝓞 P.SplittingField), Q.IsMaximal ∧
    Q.under ℤ = Ideal.span {(p:ℤ)} ∧ CharP (𝓞 P.SplittingField ⧸ Q) p ∧
    ∀ y : 𝓞 P.SplittingField,
      Ideal.Quotient.mk Q (galRestrict ℤ ℚ P.SplittingField (𝓞 P.SplittingField) g y) =
        (Ideal.Quotient.mk Q y)^p := hg

open scoped Pointwise

theorem IsRootFrobenius.of_isConj {p : ℕ} {g h : P.Gal}
    (hg : IsRootFrobenius P p g) (he : IsConj g h) : IsRootFrobenius P p h := by
  obtain ⟨Q,hQ,hq,_,hf⟩ := hg
  obtain ⟨τ,rfl⟩ := isConj_iff.mp he
  let _ := IsIntegralClosure.MulSemiringAction ℤ ℚ P.SplittingField (𝓞 P.SplittingField)
  let t := (show P.SplittingField ≃ₐ[ℚ] P.SplittingField from τ)
  let R := t • Q
  have hr : R.under ℤ = Ideal.span {(p:ℤ)} := (Q.under_smul ℤ t).trans hq
  have hR : R.IsMaximal := by
    unfold R
    rw [Ideal.pointwise_smul_def]
    exact hQ.map_bijective (MulSemiringAction.toRingEquiv _ (𝓞 P.SplittingField) t)
      (MulSemiringAction.toRingEquiv _ (𝓞 P.SplittingField) t).bijective
  have hc : CharP (𝓞 P.SplittingField ⧸ R) p := ringChar.of_eq (by
    rw [Ideal.ringChar_quot,Ideal.absNorm_apply,Submodule.cardQuot_apply,hr,Int.card_ideal_quot])
  have hF : IsArithFrobAt ℤ (show P.SplittingField ≃ₐ[ℚ] P.SplittingField from g) Q := by
    intro y
    rw [hq,Int.card_ideal_quot,← Ideal.Quotient.eq,map_pow]
    exact hf y
  refine ⟨R,hR,hr,hc,fun y => ?_⟩
  have ht := (IsArithFrobAt.conj hF t).mk_apply y
  rw [Q.under_smul ℤ t,hq,Int.card_ideal_quot] at ht
  exact ht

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
