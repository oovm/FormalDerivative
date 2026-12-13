import FormalDerivativeSzpiro.MarkedSlotSubstitute
import Mathlib.RingTheory.Ideal.Operations

/-! Transfer ordinary contact to any ideal. Each translated slot lands
in the same ideal, so a product of e slots lies in its e-th power. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial Finset
open scoped Classical

variable {I K A : Type*} [Field K] [CommRing A]

theorem slot_ideal_contact {w : I → ℕ} {R L m : ℕ} {F : MvPolynomial I K}
    (hw : ∀ i, 1 ≤ w i) (hF : slotHigh w R F)
    (hl : slotLossCap w R L F) (hm : L + m ≤ R+1)
    (f : K →+* A) {g : I → A} {J : Ideal A} (hg : ∀ i, g i ∈ J) :
    eval₂Hom f g F ∈ J ^ m := by
  have aux (a : I →₀ ℕ) (s : Finset I) :
      (∏ i ∈ s, g i ^ a i) ∈ J ^ (∑ i ∈ s, a i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,prod_insert hi,pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hg i) _) ih
  rw [coe_eval₂Hom,eval₂_eq]
  apply Ideal.sum_mem
  intro a ha
  have he : slotCost w a = slotCost (fun i => w i - 1) a + ∑ i ∈ a.support, a i := by
    unfold slotCost
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show (w i - 1)*a i + a i = (w i - 1 + 1)*a i by ring,Nat.sub_add_cancel (hw i)]
  have hle : m ≤ ∑ i ∈ a.support, a i := by
    by_contra! hshort
    have hb := hl a ha (by omega)
    have hh := hF a ha
    omega
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hle (aux a a.support))

end FormalDerivative.Szpiro.FieldProfile.Line
