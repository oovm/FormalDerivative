module

public import FormalDerivativeElementary.RootFrobeniusUnique
import Mathlib.Tactic

public section

/-! Moving between places changes a sufficiently large arithmetic Frobenius lift only by conjugation. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Polynomial NumberField

attribute [local instance] complexSplitLift splittingLiftField

variable {A : ℤ[X]} {P : ℚ[X]} (hm : A.Monic) (hP : A.map (algebraMap ℤ ℚ) = P)

open scoped Pointwise

theorem rootFrobenius_isConj (hi : Irreducible P) {p : ℕ}
    (hp : separationNorm (integralConjugate hm hP) < p)
    {g h : P.Gal} (hg : IsRootFrobenius P p g) (hh : IsRootFrobenius P p h) :
    IsConj g h := by
  obtain ⟨Q,hQ,hq,_,h₁⟩ := hg.place
  obtain ⟨R,hR,hr,hc,h₂⟩ := hh.place
  have hgalois : IsGalois ℚ P.SplittingField := IsGalois.of_separable_splitting_field hi.separable
  let _ := IsIntegralClosure.MulSemiringAction ℤ ℚ P.SplittingField (𝓞 P.SplittingField)
  have hinv := Algebra.isInvariant_of_isGalois ℤ ℚ P.SplittingField (𝓞 P.SplittingField)
  obtain ⟨τ,hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 P.SplittingField)
    (P.SplittingField ≃ₐ[ℚ] P.SplittingField) Q R (hq.trans hr.symm)
  have hF : IsArithFrobAt ℤ (show P.SplittingField ≃ₐ[ℚ] P.SplittingField from g) Q := by
    intro y
    rw [hq,Int.card_ideal_quot,← Ideal.Quotient.eq,map_pow]
    exact h₁ y
  have ht := IsArithFrobAt.conj hF τ
  rw [← hτ] at ht
  refine isConj_iff.mpr ⟨τ,rootFrobenius_unique hm hP hp (Q := R) (fun y => ?_)⟩
  have he := ht.mk_apply y
  rw [hr,Int.card_ideal_quot] at he
  exact he.trans (h₂ y).symm

end FormalDerivativeElementary
