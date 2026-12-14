import FormalDerivativeSchanuel.GraphPairOverlap

/-! A transcendental reading and its conjugate in the same algebraic
closure already force additional rank over a transverse family.
Neither reading needs to be a chosen graph generator. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent Complex Submodule
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem transverse_shared_escape {A : Set ℂ} {u : ℂ}
    (hi : (matroid ℚ ℂ).Indep (A ∪ conj '' A)) (hd : A ∩ conj '' A = ∅)
    (ht : Transcendental ℚ u) (hu : u ∈ graphClosure A) (hc : conj u ∈ graphClosure A) :
    False := by
  have hbar : conj (conj u) ∈ graphClosure (conj '' A) :=
    conj_graphClosure (fun a ha => (matroid ℚ ℂ).mem_closure_of_mem
      (Set.mem_image_of_mem _ ha)) hc
  rw [conj_conj] at hbar
  have he : u ∈ graphClosure (A ∩ conj '' A) := by
    rw [graphClosure,hi.closure_inter_eq_inter_closure]
    exact ⟨hu,hbar⟩
  rw [hd] at he
  exact ht (algebraic_of_empty_support he)

variable (K : Type) [Field K] [NumberField K] [Algebra K ℂ] {n : ℕ} {a : Fin n → ℂ}

theorem transverse_graph_reading {S : Set ℂ} {u : ℂ}
    (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hi : LinearIndependent ℚ (Sum.elim a (conj ∘ a)))
    (hs : Set.range (exp ∘ a) ⊆ graphClosure S)
    (ht : Transcendental ℚ u) (hu : u ∈ graphClosure S) (hc : conj u ∈ graphClosure S) :
    (n : Cardinal) + 1 ≤ Algebra.trdeg K ↥(IntermediateField.adjoin K S) := by
  obtain ⟨hI,hd⟩ := exp_disjoint_support ha hi
  have hnew : ∃ v ∈ S, v ∉ graphClosure (Set.range (exp ∘ a)) := by
    by_contra! hall
    have hsub := graphClosure_trans (show S ⊆ graphClosure (Set.range (exp ∘ a))
      from fun v hv => hall v hv)
    exact transverse_shared_escape hI hd ht (hsub hu) (hsub hc)
  obtain ⟨v,hv,hn⟩ := hnew
  let y : Option (Fin n) → ℂ := fun i => i.elim v (exp ∘ a)
  have hy : AlgebraicIndependent ℚ y :=
    option_iff.mpr ⟨exp_independent ha (hi.comp Sum.inl Sum.inl_injective),
      fun h => hn (mem_graphClosure.mpr h)⟩
  have hmem : ∀ j, y j ∈ graphClosure S := by
    rintro (_|j)
    · exact (matroid ℚ ℂ).mem_closure_of_mem hv
    · exact hs (Set.mem_range_self j)
  simpa only [Cardinal.mk_option,Cardinal.mk_fin] using rank_of_recovered_readings K hy hmem

theorem curve_input_schanuel {z : ℂ}
    (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hi : LinearIndependent ℚ (Sum.elim a (conj ∘ a)))
    (hz : z ∉ span ℚ (Set.range a)) (hc : conj z ∈ graphClosure {z}) :
    (n : Cardinal) + 1 ≤ Algebra.trdeg K ↥(IntermediateField.adjoin K (mixedGraph a z)) := by
  have hs : Set.range (exp ∘ a) ⊆ mixedGraph a z := fun _ h => .inl (.inr h)
  have hu : z ∈ mixedGraph a z := .inr (.inl rfl)
  by_cases hal : IsAlgebraic ℚ z
  · have hn : exp z ∉ graphClosure (Set.range (exp ∘ a)) := by
      rw [Set.range_comp]
      exact mt (exp_mem_iff_span (A := Set.range a) (by rintro _ ⟨i,rfl⟩; exact ha i) hal).mp hz
    have h := rank_gain_of_escape (L := IntermediateField.adjoin K (mixedGraph a z))
      (exp_independent ha (hi.comp Sum.inl Sum.inl_injective)) hn
      (fun i => IntermediateField.subset_adjoin K _ (hs (Set.mem_range_self i)))
      (IntermediateField.subset_adjoin K _ (.inr (.inr rfl)))
    simpa only [Cardinal.mk_fin] using h
  exact transverse_graph_reading K ha hi (hs.trans ((matroid ℚ ℂ).subset_closure _))
    hal ((matroid ℚ ℂ).mem_closure_of_mem hu)
    ((matroid ℚ ℂ).closure_subset_closure (Set.singleton_subset_iff.mpr hu) hc)

end FormalDerivativeSchanuel.GraphHermitian
