import FormalDerivativeSzpiro.MarkedSlotCurve

/-! The same polynomial pair and curve must work at all nodes, on
the differences as well as on the complete target normalization. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial

variable {I A K : Type*} [Field K] [CommRing A] {n p : ℕ} [Fact p.Prime]

def slotTests (c : Fin n → I → WittVector p K) (u v : Fin n → K)
    (P Q : MvPolynomial (I × ℕ) K) (t : Fin n)
    (test : MvPolynomial (I × ℕ) K → Prop) : Prop :=
  (∀ j, test (slotShift (c j) (MvPolynomial.C (u j) * P - MvPolynomial.C (v j) * Q))) ∧
    test (slotShift (c t) (MvPolynomial.C (v t) * Q - 1))

theorem slot_pair_restrict {R L D m : ℕ} {f : A →+* K} {z x y : Fin n → A} {t : Fin n}
    {c : Fin n → I → WittVector p K} {P Q : MvPolynomial (I × ℕ) K}
    {a : I → WittVector p K[X]} (ha : ∀ j i, WittVector.map (evalRingHom (f (z j))) (a i) = c j i)
    {w : I × ℕ → ℕ} (ha' : ∀ i : I × ℕ, ((a i.1).coeff i.2).natDegree ≤ w i)
    (hp : slotCap w D P) (hq : slotCap w D Q)
    (hjet : slotTests c (f ∘ x) (f ∘ y) P Q t (slotHigh (fun i => p^i.2) R))
    (hl : slotTests c (f ∘ x) (f ∘ y) P Q t (slotLossCap (fun i => p^i.2) R L))
    (hm : L + m ≤ R+1) :
    pairJets f D z x y (fun _ => m) t := by
  refine ⟨slotRead a P,slotRead a Q,slot_curve_degree hp ha',slot_curve_degree hq ha',?_,?_⟩
  · intro j
    have ht := slot_shift_contact (ha j) (hjet.1 j) (hl.1 j) hm
    rw [map_sub,map_mul,map_mul] at ht
    simp only [slotRead,MvPolynomial.eval₂Hom_C,Function.comp_apply] at ht
    exact (jet_difference_iff _ _ _ _ _ _).mp ht
  · have ht := slot_shift_contact (ha t) hjet.2 hl.2 hm
    rw [map_sub,map_mul,map_one] at ht
    simp only [slotRead,MvPolynomial.eval₂Hom_C,Function.comp_apply] at ht
    intro k hk
    have h1 := (jet_difference_iff (f (z t)) (f (y t)) 1 (slotRead a Q) 1 m).mp
      (by rw [map_one,one_mul]; exact ht) k hk
    rw [h1,one_mul,← taylor_coeff,taylor_one,coeff_C]

end FormalDerivative.Szpiro.FieldProfile.Line
