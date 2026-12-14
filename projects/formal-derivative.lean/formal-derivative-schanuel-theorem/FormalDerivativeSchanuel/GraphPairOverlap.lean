import FormalDerivativeSchanuel.GraphTripleCapacity

/-! If a shared input already contributes one new direction, two
independent tests in the joined graphs force a second original direction.
The argument uses neither an energy identity nor any analytic chain rule. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem joined_pair_escape {A S : Set ℂ} {u p q : ℂ}
    (hu : conj u ∈ graphClosure (insert u A))
    (hp : p ∉ graphClosure (A ∪ conj '' A))
    (hq : q ∉ graphClosure (insert p (A ∪ conj '' A)))
    (hr : p ∈ graphClosure (S ∪ conj '' S)) (hs : q ∈ graphClosure (S ∪ conj '' S)) :
    ∃ v ∈ S, v ∉ graphClosure (insert u A) := by
  by_contra! hall
  let T := insert u (A ∪ conj '' A)
  have hT : T ⊆ graphClosure T := (matroid ℚ ℂ).subset_closure _
  have hA : insert u A ⊆ T := Set.insert_subset_insert Set.subset_union_left
  have hsub : S ∪ conj '' S ⊆ graphClosure T := by
    rintro v (h|⟨w,hw,rfl⟩)
    · exact (matroid ℚ ℂ).closure_subset_closure hA (hall v h)
    · refine conj_graphClosure ?_ (hall w hw)
      rintro a (rfl|ha)
      · exact (matroid ℚ ℂ).closure_subset_closure hA hu
      · exact hT (.inr (.inr ⟨a,ha,rfl⟩))
  exact hq (one_parameter_exchange hp (graphClosure_trans hsub hr)
    (graphClosure_trans hsub hs))

theorem joined_pair_rank (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    {n : ℕ} {a : Fin n → ℂ} {S : Set ℂ} {u p q : ℂ}
    (hi : AlgebraicIndependent ℚ a) (ha : Set.range a ⊆ S)
    (hu : u ∈ S) (hn : u ∉ graphClosure (Set.range a))
    (hc : conj u ∈ graphClosure (insert u (Set.range a)))
    (hp : p ∉ graphClosure (Set.range a ∪ conj '' Set.range a))
    (hq : q ∉ graphClosure (insert p (Set.range a ∪ conj '' Set.range a)))
    (hr : p ∈ graphClosure (S ∪ conj '' S)) (hs : q ∈ graphClosure (S ∪ conj '' S)) :
    (n : Cardinal) + 2 ≤ Algebra.trdeg K ↥(IntermediateField.adjoin K S) := by
  obtain ⟨v,hv,hnew⟩ := joined_pair_escape hc hp hq hr hs
  let b : Option (Fin n) → ℂ := fun i => i.elim u a
  have hb : AlgebraicIndependent ℚ b :=
    option_iff.mpr ⟨hi,fun h => hn (mem_graphClosure.mpr h)⟩
  have hbr : Set.range b ⊆ insert u (Set.range a) := by
    rintro _ ⟨_|i,rfl⟩
    · exact Set.mem_insert _ _
    · exact .inr (Set.mem_range_self i)
  have hn' : v ∉ graphClosure (Set.range b) :=
    fun h => hnew ((matroid ℚ ℂ).closure_subset_closure hbr h)
  have h := rank_gain_of_escape (L := IntermediateField.adjoin K S) hb hn'
    (fun i => IntermediateField.subset_adjoin K S (by
      cases i with
      | none => exact hu
      | some j => exact ha (Set.mem_range_self j)))
    (IntermediateField.subset_adjoin K S hv)
  rw [Cardinal.mk_option,Cardinal.mk_fin] at h
  convert h using 1
  ring

theorem transverse_input_escape {A : Set ℂ} {u : ℂ}
    (hi : (matroid ℚ ℂ).Indep (A ∪ conj '' A)) (hd : A ∩ conj '' A = ∅)
    (ht : Transcendental ℚ u)
    (hc' : conj u ∈ graphClosure {u}) : u ∉ graphClosure A := by
  intro h
  have hb : conj u ∈ graphClosure A := graphClosure_trans
    (Set.singleton_subset_iff.mpr h) hc'
  have hbar : conj (conj u) ∈ graphClosure (conj '' A) :=
    conj_graphClosure (fun a ha => (matroid ℚ ℂ).mem_closure_of_mem
      (Set.mem_image_of_mem _ ha)) hb
  rw [Complex.conj_conj] at hbar
  have he : u ∈ graphClosure (A ∩ conj '' A) := by
    rw [graphClosure,hi.closure_inter_eq_inter_closure]
    exact ⟨h,hbar⟩
  rw [hd] at he
  exact ht (algebraic_of_empty_support he)

end FormalDerivativeSchanuel.GraphHermitian
