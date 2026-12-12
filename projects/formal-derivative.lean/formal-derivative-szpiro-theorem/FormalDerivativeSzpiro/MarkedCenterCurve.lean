import FormalDerivativeSzpiro.MarkedCenterRow
import FormalDerivativeSzpiro.MarkedSlotPair

/-! Restrict a row of Witt polynomials without spending any higher
order contact on the target normalization. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial

variable {A I J S K : Type*} [CommRing A] [Field K] [Fintype I] {p : ℕ} [Fact p.Prime]
variable {f : A →+* K} {a : S → WittVector p K[X]}

noncomputable def centerForm (f : A →+* K) (G : I → MvPolynomial (S × ℕ) K) (v : I → A) :=
  ∑ i, MvPolynomial.C (f (v i)) * G i

theorem center_slot_value {c : S → WittVector p K} {z : K} {F : MvPolynomial (S × ℕ) K}
    (ha : ∀ i, WittVector.map (evalRingHom z) (a i) = c i)
    (h : slotHigh (fun i => p^i.2) 0 (slotShift c (F - 1))) :
    eval z (slotRead a F) = 1 := by
  have hl : slotLossCap (fun i => p^i.2) 0 0 (slotShift c (F - 1)) := by
    intro b hb he
    have he' : ∑ i ∈ b.support, b i = 0 := by omega
    have hz : b = 0 := by
      ext i
      by_cases hi : i ∈ b.support
      · exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp he' i hi
      · exact Finsupp.notMem_support_iff.mp hi
    simp [hz,slotCost]
  have hc := slot_shift_contact (m := 1) ha h hl le_rfl
  rw [pow_one,dvd_iff_isRoot,IsRoot,map_sub,map_one,eval_sub,eval_one,sub_eq_zero] at hc
  exact hc

theorem center_curve_row {z : J → A} {u : J → I → A} {t : A} {v : I → A}
    {w : S × ℕ → ℕ} {G : I → MvPolynomial (S × ℕ) K} {m D L R : ℕ}
    {c : J → S → WittVector p K} {ct : S → WittVector p K}
    (ha : ∀ j i, WittVector.map (evalRingHom (f (z j))) (a i) = c j i)
    (hat : ∀ i, WittVector.map (evalRingHom (f t)) (a i) = ct i)
    (hw : ∀ i : S × ℕ, ((a i.1).coeff i.2).natDegree ≤ w i)
    (hg : ∀ i, slotCap w D (G i))
    (hh : ∀ j, slotHigh (fun i => p^i.2) R (slotShift (c j) (centerForm f G (u j))))
    (ht : slotHigh (fun i => p^i.2) 0 (slotShift ct (centerForm f G v - 1)))
    (hl : ∀ j, slotLossCap (fun i => p^i.2) R L (slotShift (c j) (centerForm f G (u j))))
    (hm : L+m ≤ R+1) : centerRow f D m z u t v := by
  refine ⟨fun i => slotRead a (G i),fun i => slot_curve_degree (hg i) hw,?_,?_⟩
  · intro j
    have hj := slot_shift_contact (ha j) (hh j) (hl j) hm
    simpa only [centerForm,map_sum,map_mul,slotRead,MvPolynomial.eval₂Hom_C,smul_eq_C_mul]
      using hj
  · have hv := center_slot_value hat ht
    simpa only [centerForm,map_sum,map_mul,slotRead,MvPolynomial.eval₂Hom_C,eval_finsetSum,
      eval_mul,eval_C] using hv

end FormalDerivative.Szpiro.FieldProfile.Line
