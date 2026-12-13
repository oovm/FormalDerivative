import FormalDerivativeSzpiro.MarkedSlotSubstitute

/-! Separate each pair using a coordinate where that pair differs.
The separating coordinate may vary with the pair. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial Finset
open scoped Classical

variable {I K : Type*} [Field K] {n : ℕ} {z : Fin n → I → K}

theorem point_basis (hz : Function.Injective z) (t : Fin n) :
    ∃ P : MvPolynomial I K, slotCap (fun _ => 1) (n-1) P ∧
      ∀ j, eval (z j) P = if j = t then 1 else 0 := by
  have sep (j : Fin n) : ∃ P : MvPolynomial I K, slotCap (fun _ => 1) 1 P ∧
      eval (z t) P = 1 ∧ (j ≠ t → eval (z j) P = 0) := by
    by_cases h : j = t
    · exact ⟨C 1,slotCap.const _,by simp,fun he => (he h).elim⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hz.ne (Ne.symm h))
    refine ⟨C (z t i - z j i)⁻¹ * (X i - C (z j i)),?_,?_,?_⟩
    · have hx : slotCap (fun _ : I => 1) 1 (X i : MvPolynomial I K) :=
        slotCap.var (w := fun _ => 1) i
      simpa only [zero_add] using (slotCap.const (D := 0) (z t i - z j i)⁻¹).mul
        (hx.sub (slotCap.const (z j i)))
    · simp [sub_ne_zero.mpr hi]
    · simp
  choose P hP ht hj using sep
  have cap (s : Finset (Fin n)) :
      slotCap (fun _ => 1) s.card (∏ j ∈ s, P j) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [prod_empty,← map_one (C : K →+* MvPolynomial I K)]
      exact slotCap.const _
    | @insert i s hi ih =>
      rw [prod_insert hi,card_insert_of_notMem hi,Nat.add_comm]
      exact (hP i).mul ih
  refine ⟨∏ j ∈ univ.erase t, P j,?_,?_⟩
  · simpa only [card_erase_of_mem (mem_univ t),card_univ,Fintype.card_fin] using
      cap (univ.erase t)
  · intro j
    rw [map_prod]
    by_cases h : j = t
    · subst j
      exact (prod_eq_one (fun i _ => ht i)).trans (ite_eq_left rfl).symm
    · rw [ite_eq_right h]
      exact prod_eq_zero (mem_erase.mpr ⟨h,mem_univ j⟩) (hj j h)

theorem point_interpolate (hz : Function.Injective z) (v : Fin n → K) :
    ∃ P : MvPolynomial I K, slotCap (fun _ => 1) (n-1) P ∧
      ∀ j, eval (z j) P = v j := by
  choose P hP he using point_basis hz
  refine ⟨∑ t, C (v t) * P t,slotCap.sum _ _ (fun t _ => ?_),?_⟩
  · simpa only [zero_add] using (slotCap.const (D := 0) (v t)).mul (hP t)
  · intro j
    simp [he]

end FormalDerivative.Szpiro.FieldProfile.Line
