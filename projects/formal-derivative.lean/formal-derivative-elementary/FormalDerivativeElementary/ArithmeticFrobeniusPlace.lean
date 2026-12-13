module

public import FormalDerivativeElementary.ConjugateReduction
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Tactic

public section

/-! An actual place above every rational prime and a Galois element acting by the rational prime power on its entire residue ring. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Polynomial NumberField

open Ideal

variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

theorem arithmetic_place_exists (p : ℕ) [Fact p.Prime] :
    ∃ (Q : Ideal (𝓞 L)) (g : L ≃ₐ[ℚ] L), Q.IsMaximal ∧
      Q.under ℤ = Ideal.span {(p:ℤ)} ∧ CharP (𝓞 L ⧸ Q) p ∧
      ∀ y : 𝓞 L, Ideal.Quotient.mk Q (galRestrict ℤ ℚ L (𝓞 L) g y) =
        (Ideal.Quotient.mk Q y)^p := by
  obtain ⟨Q,hQ,hq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 L) (Ideal.span {(p:ℤ)})
  have hu : Q.under ℤ = Ideal.span {(p:ℤ)} := hq.over.symm
  have hc : Nat.card (ℤ ⧸ Q.under ℤ) = p := by rw [hu,Int.card_ideal_quot]
  have hchar : CharP (𝓞 L ⧸ Q) p := ringChar.of_eq (by
    rw [Ideal.ringChar_quot,Ideal.absNorm_apply,Submodule.cardQuot_apply,hc])
  have hne : Q ≠ ⊥ := by
    have he := Ideal.natCast_mem_of_charP_quotient p Q
    intro hh
    rw [hh,Ideal.mem_bot] at he
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) he
  have hfin : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hne
  let _ := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
  have hinv := Algebra.isInvariant_of_isGalois ℤ ℚ L (𝓞 L)
  obtain ⟨g,hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) Q
  refine ⟨Q,g,hQ,hu,hchar,fun y => ?_⟩
  have he := hg.mk_apply y
  rw [hc] at he
  exact he

end FormalDerivativeElementary
