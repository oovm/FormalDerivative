module

public import FormalDerivativeElementary.GaloisRootShare
public import FormalDerivativeElementary.IntegralReductionSeparation
public import Mathlib.RingTheory.Invariant.Galois
import Mathlib.Tactic

public section

/-! Index integral conjugates in the splitting field by the very same complex roots used for the Galois proportions. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Polynomial NumberField

local instance complexSplit (P : ℚ[X]) : Fact ((P.map (algebraMap ℚ ℂ)).Splits) :=
  ⟨IsAlgClosed.splits _⟩
local instance splittingNumberField (P : ℚ[X]) : NumberField P.SplittingField :=
  NumberField.of_module_finite ℚ _

variable {A : ℤ[X]} {P : ℚ[X]} (hm : A.Monic) (hP : A.map (algebraMap ℤ ℚ) = P)

include hP in
theorem conjugate_aeval (x : P.rootSet ℂ) :
    aeval ((Polynomial.Gal.rootsEquivRootsAux P ℂ).symm x).val A = 0 := by
  have hx := (mem_rootSet.mp ((Polynomial.Gal.rootsEquivRootsAux P ℂ).symm x).property).2
  rw [← aeval_map_algebraMap ℚ,hP]
  exact hx

noncomputable def integralConjugate (x : P.rootSet ℂ) : 𝓞 P.SplittingField :=
  ⟨((Polynomial.Gal.rootsEquivRootsAux P ℂ).symm x).val, A, hm, conjugate_aeval hP x⟩

theorem integralConjugate_val (x : P.rootSet ℂ) :
    algebraMap (𝓞 P.SplittingField) P.SplittingField (integralConjugate hm hP x) =
      ((Polynomial.Gal.rootsEquivRootsAux P ℂ).symm x).val := by
  unfold integralConjugate
  rfl

theorem integralConjugate_injective : Function.Injective (integralConjugate hm hP) := by
  intro x y he
  exact (Polynomial.Gal.rootsEquivRootsAux P ℂ).symm.injective (Subtype.ext
    (congrArg (fun a : 𝓞 P.SplittingField => (a : P.SplittingField)) he))

theorem integralConjugate_action (g : P.Gal) (x : P.rootSet ℂ) :
    integralConjugate hm hP (g • x) =
      galRestrict ℤ ℚ P.SplittingField (𝓞 P.SplittingField) g (integralConjugate hm hP x) := by
  apply Subtype.ext
  refine Eq.trans ?_ (algebraMap_galRestrict_apply ℤ
    (show P.SplittingField ≃ₐ[ℚ] P.SplittingField from g) (integralConjugate hm hP x)).symm
  rw [Polynomial.Gal.smul_def]
  unfold integralConjugate
  simp only [Equiv.symm_apply_apply]
  rfl

end FormalDerivativeElementary
