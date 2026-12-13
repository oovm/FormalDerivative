import FormalDerivativeSzpiro.MarkedSlotAlgebra

/-! A change of polynomial variables respects the degree budget if
the cost of each substituted variable fits its original slot. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial Finset
open scoped Classical

variable {I J K : Type*} [CommRing K]

theorem slotCap.substitute {w : I → ℕ} {v : J → ℕ} {D : ℕ}
    {F : MvPolynomial I K} {g : I → MvPolynomial J K}
    (hF : slotCap w D F) (hg : ∀ i, slotCap v (w i) (g i)) :
    slotCap v D (eval₂Hom C g F) := by
  have aux (a : I →₀ ℕ) (s : Finset I) :
      slotCap v (∑ i ∈ s, w i * a i) (∏ i ∈ s, g i ^ a i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [prod_empty,← map_one (C : K →+* MvPolynomial J K)]
      exact slotCap.const _
    | @insert i s hi ih =>
      rw [sum_insert hi,prod_insert hi]
      exact ((hg i).pow (a i)).mul ih
  rw [coe_eval₂Hom,eval₂_eq]
  apply slotCap.sum
  intro a ha
  have hc : slotCap v 0 (C (F.coeff a) : MvPolynomial J K) := slotCap.const _
  have h := hc.mul (aux a a.support)
  rw [zero_add] at h
  exact fun b hb => (h b hb).trans (hF a ha)

end FormalDerivative.Szpiro.FieldProfile.Line
