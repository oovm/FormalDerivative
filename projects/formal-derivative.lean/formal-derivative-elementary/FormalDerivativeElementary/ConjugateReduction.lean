module

public import FormalDerivativeElementary.IntegralConjugate
public import FormalDerivativeElementary.RootListExhaustion
import Mathlib.Tactic

public section

/-! At every residue map of sufficiently large characteristic, the arithmetic Frobenius congruence counts the prime-field roots. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Polynomial NumberField

local instance complexSplitReduction (P : ℚ[X]) : Fact ((P.map (algebraMap ℚ ℂ)).Splits) :=
  ⟨IsAlgClosed.splits _⟩
local instance splittingReductionField (P : ℚ[X]) : NumberField P.SplittingField :=
  NumberField.of_module_finite ℚ _

variable {A : ℤ[X]} {P : ℚ[X]} (hm : A.Monic) (hP : A.map (algebraMap ℤ ℚ) = P)

theorem integralConjugate_eval (x : P.rootSet ℂ) :
    (A.map (Int.castRingHom (𝓞 P.SplittingField))).eval (integralConjugate hm hP x) = 0 := by
  let f := algebraMap (𝓞 P.SplittingField) P.SplittingField
  have hf : Function.Injective f := FaithfulSMul.algebraMap_injective _ _
  apply hf
  rw [map_zero,← Polynomial.eval_map_apply,Polynomial.map_map]
  have he : f.comp (Int.castRingHom (𝓞 P.SplittingField)) = algebraMap ℤ P.SplittingField :=
    Subsingleton.elim _ _
  rw [he,eval_map_algebraMap]
  unfold f
  rw [integralConjugate_val]
  exact conjugate_aeval hP x

theorem conjugate_fixed_count (hi : Irreducible P) {p : ℕ} [Fact p.Prime]
    (hp : separationNorm (integralConjugate hm hP) < p)
    {E : Type*} [Field E] [CharP E p] (π : 𝓞 P.SplittingField →+* E) (g : P.Gal)
    (hf : ∀ y : 𝓞 P.SplittingField,
      π (galRestrict ℤ ℚ P.SplittingField (𝓞 P.SplittingField) g y) = π y ^ p) :
    Nat.card {x : ZMod p // (A.map (Int.castRingHom (ZMod p))).eval x = 0} =
      Nat.card (MulAction.fixedBy (P.rootSet ℂ) g) := by
  let r := integralConjugate hm hP
  have hd := card_rootSet_eq_natDegree hi.separable (IsAlgClosed.splits (P.map (algebraMap ℚ ℂ)))
  refine primeField_fixed_of_degree (fun x : P.rootSet ℂ => g • x) (fun x => π (r x))
    (integral_reduction_injective r (integralConjugate_injective hm hP) hp π)
    (fun x => ?_) _ (hm.map _) ?_ ?_
  · unfold r
    rw [integralConjugate_action, hf]
  · rw [hd,← hP,hm.natDegree_map,hm.natDegree_map]
  · intro i
    have he := congrArg π (integralConjugate_eval hm hP i)
    rw [map_zero,← Polynomial.eval_map_apply,Polynomial.map_map] at he
    rw [Polynomial.map_map]
    have hc : (ZMod.castHom (dvd_refl p) E).comp (Int.castRingHom (ZMod p)) =
        π.comp (Int.castRingHom (𝓞 P.SplittingField)) := Subsingleton.elim _ _
    rw [hc]
    exact he

end FormalDerivativeElementary
