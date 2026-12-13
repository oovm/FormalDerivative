import FormalDerivativeSzpiro.MarkedMinorJetPrice

/-! Extend an old basis using only actual new tests. The number charged
at the new height is the rank increment, even if the two sets overlap. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Module Submodule Finset
open scoped Classical

theorem minor_extend_price (K : Type*) [Field K] {W : Type*}
    {S T : Set (W → K)} (hs : S.Finite) (ht : T.Finite)
    (cost : (W → K) → ℝ) {L H : ℝ}
    (hL : ∀ x ∈ S, x ≠ 0 → cost x ≤ L) (hH : ∀ x ∈ T, x ≠ 0 → cost x ≤ H) :
    ∃ b : Finset (W → K), (↑b : Set (W → K)) ⊆ S ∪ T ∧
      LinearIndepOn K id (↑b : Set (W → K)) ∧
      span K (↑b : Set (W → K)) = span K (S ∪ T) ∧
      (∑ x ∈ b, cost x) ≤ (finrank K (span K S) : ℝ) * L +
        ((finrank K (span K (S ∪ T)) - finrank K (span K S) : ℕ) : ℝ) * H := by
  obtain ⟨a,ha,ea,ia⟩ := exists_linearIndependent K S
  have hsub : a ∪ T ⊆ S ∪ T := Set.union_subset_union ha (Set.Subset.refl _)
  obtain ⟨b,hb,hab,hsp,ib⟩ := exists_linearIndepOn_id_extension
    (s := a) (K := K) ia (Set.subset_union_left (t := T))
  have eb : span K b = span K (S ∪ T) := by
    refine le_antisymm (span_mono (hb.trans hsub)) ?_
    rw [span_union,← ea,← span_union]
    exact span_le.mpr hsp
  let A := (hs.subset ha).toFinset
  let B := ((hs.union ht).subset (hb.trans hsub)).toFinset
  have eA : (↑A : Set (W → K)) = a := Set.Finite.coe_toFinset _
  have eB : (↑B : Set (W → K)) = b := Set.Finite.coe_toFinset _
  have hAB : A ⊆ B := by rwa [← Finset.coe_subset,eA,eB]
  have hzero (x : W → K) (hx : x ∈ B) : x ≠ 0 :=
    ib.ne_zero (show x ∈ b by rwa [← eB])
  have ca : finrank K (span K S) = A.card := by
    rw [← ea,← eA]
    exact finrank_span_finset_eq_card (by rw [eA]; exact ia)
  have cb : finrank K (span K (S ∪ T)) = B.card := by
    rw [← eb,← eB]
    exact finrank_span_finset_eq_card (by rw [eB]; exact ib)
  refine ⟨B,by rw [eB]; exact hb.trans hsub,by rw [eB]; exact ib,by rw [eB]; exact eb,?_⟩
  have old : ∑ x ∈ A, cost x ≤ ∑ _x ∈ A, L := sum_le_sum fun x hx =>
    hL x (ha (by rwa [← eA])) (hzero x (hAB hx))
  have new : ∑ x ∈ B \ A, cost x ≤ ∑ _x ∈ B \ A, H := by
    refine sum_le_sum fun x hx => ?_
    obtain ⟨hxB,hxA⟩ := mem_sdiff.mp hx
    have hxT := (hb (show x ∈ b by rwa [← eB])).resolve_left (by rwa [← eA])
    exact hH x hxT (hzero x hxB)
  rw [ca,cb,← sum_sdiff hAB,add_comm]
  simpa only [sum_const,nsmul_eq_mul,card_sdiff_of_subset hAB] using add_le_add old new

end FormalDerivative.Szpiro.FieldProfile.Line
