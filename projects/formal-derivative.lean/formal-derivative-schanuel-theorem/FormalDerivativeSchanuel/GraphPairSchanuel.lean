import FormalDerivativeSchanuel.GraphPairOverlap

/-! Two separated algebraic projections suffice with a shared input
outside the original exponential base. In the transverse case the
alternative is handled by Lindemann–Weierstrass on the inputs. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent Complex Submodule
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem joined_exp_projection {S : Set ℂ} {z b : ℂ} (hx : exp z ∈ S)
    (hp : b = z + conj z ∨ b = z - conj z) :
    exp b ∈ graphClosure (S ∪ conj '' S) := by
  have hs : S ∪ conj '' S ⊆ graphClosure (S ∪ conj '' S) :=
    (matroid ℚ ℂ).subset_closure _
  have h := mem_graphClosure.mp (hs (.inl hx))
  have h' := mem_graphClosure.mp (hs (.inr ⟨_,hx,rfl⟩))
  apply mem_graphClosure.mpr
  rcases hp with rfl|rfl
  · rw [exp_add,exp_conj]
    exact h.mul h'
  · rw [exp_sub,exp_conj,div_eq_mul_inv]
    exact h.mul h'.inv

variable (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
  {n : ℕ} {a : Fin n → ℂ} {z b : Fin 2 → ℂ}

theorem shared_pair_schanuel
    (ha : ∀ i, IsAlgebraic ℚ (a i)) (hi : LinearIndependent ℚ a)
    (hb : ∀ j, IsAlgebraic ℚ (b j))
    (hp : ∀ j, b j = z j + conj (z j) ∨ b j = z j - conj (z j))
    (hsep : let A := Set.range a ∪ conj '' Set.range a
            b 0 ∉ span ℚ A ∧ b 1 ∉ span ℚ (insert (b 0) A))
    (hn : ∃ j, z j ∉ graphClosure (Set.range (exp ∘ a))) :
    let u := Sum.elim a z
    (n : Cardinal) + 2 ≤ Algebra.trdeg K
      ↥(IntermediateField.adjoin K (Set.range u ∪ Set.range (exp ∘ u))) := by
  let A := Set.range a ∪ conj '' Set.range a
  let B := Set.range (exp ∘ a)
  let u := Sum.elim a z
  let S := Set.range u ∪ Set.range (exp ∘ u)
  have hA : ∀ v ∈ A, IsAlgebraic ℚ v := by
    rintro _ (⟨i,rfl⟩|⟨_,⟨i,rfl⟩,rfl⟩)
    · exact ha i
    · exact (ha i).algHom (conjAe.restrictScalars ℚ).toAlgHom
  have hA' : ∀ v ∈ insert (b 0) A, IsAlgebraic ℚ v := by
    rintro v (rfl|hv)
    · exact hb 0
    · exact hA v hv
  have hB : B ∪ conj '' B ⊆ exp '' A := by
    rintro _ (⟨i,rfl⟩|⟨_,⟨i,rfl⟩,rfl⟩)
    · exact ⟨a i,.inl (Set.mem_range_self i),rfl⟩
    · exact ⟨conj (a i),.inr ⟨_,Set.mem_range_self i,rfl⟩,exp_conj _⟩
  have hB' : insert (exp (b 0)) (B ∪ conj '' B) ⊆ exp '' insert (b 0) A := by
    rintro v (rfl|hv)
    · exact ⟨_,.inl rfl,rfl⟩
    · exact Set.image_mono (Set.subset_insert _ _) (hB hv)
  have hr (j) : exp (b j) ∈ graphClosure (S ∪ conj '' S) :=
    joined_exp_projection (z := z j) (.inr ⟨.inr j,rfl⟩) (hp j)
  obtain ⟨j,hj⟩ := hn
  refine joined_pair_rank K (exp_independent ha hi) ?_ (.inl ⟨.inr j,rfl⟩) hj
    (projection_conj_mem (Set.mem_insert _ _) (hb j) (hp j)) ?_ ?_ (hr 0) (hr 1)
  · rintro _ ⟨l,rfl⟩
    exact .inr ⟨.inl l,rfl⟩
  · exact fun h => hsep.1 ((exp_mem_iff_span hA (hb 0)).mp
      ((matroid ℚ ℂ).closure_subset_closure hB h))
  · exact fun h => hsep.2 ((exp_mem_iff_span hA' (hb 1)).mp
      ((matroid ℚ ℂ).closure_subset_closure hB' h))

theorem transverse_pair_schanuel
    (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hi : LinearIndependent ℚ (Sum.elim a (conj ∘ a)))
    (hu : LinearIndependent ℚ (Sum.elim a z))
    (hb : ∀ j, IsAlgebraic ℚ (b j))
    (hp : ∀ j, b j = z j + conj (z j) ∨ b j = z j - conj (z j))
    (hsep : let A := Set.range a ∪ conj '' Set.range a
            b 0 ∉ span ℚ A ∧ b 1 ∉ span ℚ (insert (b 0) A)) :
    let u := Sum.elim a z
    (n : Cardinal) + 2 ≤ Algebra.trdeg K
      ↥(IntermediateField.adjoin K (Set.range u ∪ Set.range (exp ∘ u))) := by
  by_cases hz : ∀ j, IsAlgebraic ℚ (z j)
  · have h : ∀ j, IsAlgebraic ℚ (Sum.elim a z j) := by
      rintro (i|i)
      · exact ha i
      · exact hz i
    have hr := rank_of_graph_readings K (exp_independent h hu)
      (S := Set.range (Sum.elim a z) ∪ Set.range (exp ∘ Sum.elim a z))
      (fun j => .inr (Set.mem_range_self j))
    simpa using hr
  push Not at hz
  obtain ⟨j,hj⟩ := hz
  obtain ⟨hI,hd⟩ := exp_disjoint_support ha hi
  exact shared_pair_schanuel K ha (hi.comp Sum.inl Sum.inl_injective) hb hp hsep
    ⟨j,transverse_input_escape hI hd hj
      (projection_conj_mem (Set.mem_singleton _) (hb j) (hp j))⟩

end FormalDerivativeSchanuel.GraphHermitian
