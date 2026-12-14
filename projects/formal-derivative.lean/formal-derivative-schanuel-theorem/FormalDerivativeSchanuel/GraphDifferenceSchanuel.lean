import FormalDerivativeSchanuel.GraphNormDifference

/-! A nonzero algebraic difference of squared moduli forces an
additional direction over a transverse algebraic exponential family. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent Complex
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem difference_algebraic {S : Set ℂ} {x y : ℂ}
    (hi : (matroid ℚ ℂ).Indep (S ∪ conj '' S)) (hd : S ∩ conj '' S = ∅)
    (hx : x ∈ graphClosure S) (hy : y ∈ graphClosure S)
    (ha : IsAlgebraic ℚ (x * conj x - y * conj y))
    (hn : x * conj x - y * conj y ≠ 0) : IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y := by
  have hdel (s : S) : x ∈ graphClosure (S \ {s.val}) ∧ y ∈ graphClosure (S \ {s.val}) := by
    refine difference_delete hx hy ha hn s.property ?_
    intro h
    have hns : s.val ∉ conj '' S := fun hs =>
      Set.notMem_empty _ (hd ▸ (show s.val ∈ S ∩ conj '' S from ⟨s.property,hs⟩))
    apply hi.notMem_closure_sdiff_of_mem (show s.val ∈ S ∪ conj '' S from .inl s.property)
    exact (matroid ℚ ℂ).closure_subset_closure (by grind) h
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    exact ⟨algebraic_of_empty_support hx,algebraic_of_empty_support hy⟩
  let _ : Nonempty S := h.to_subtype
  have hI : (matroid ℚ ℂ).Indep S := hi.subset Set.subset_union_left
  have h0 : (⋂ s : S, S \ {s.val}) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨a,ha'⟩ := h
    have hm : v ∈ S := (Set.mem_iInter.mp hv ⟨a,ha'⟩).1
    exact (Set.mem_iInter.mp hv ⟨v,hm⟩).2 rfl
  have hcl : graphClosure ∅ = ⋂ s : S, graphClosure (S \ {s.val}) := by
    rw [← h0,graphClosure,hI.closure_iInter_eq_biInter_closure_of_forall_subset
      (fun _ => Set.sdiff_subset)]
  constructor
  · apply algebraic_of_empty_support
    rw [hcl]
    exact Set.mem_iInter.mpr fun s => (hdel s).1
  · apply algebraic_of_empty_support
    rw [hcl]
    exact Set.mem_iInter.mpr fun s => (hdel s).2

theorem difference_schanuel (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    {n : ℕ} {a : Fin n → ℂ} {z : ℂ}
    (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hi : LinearIndependent ℚ (Sum.elim a (conj ∘ a))) (hz : z ≠ 0)
    (he : IsAlgebraic ℚ ((normSq z - normSq (exp z) : ℝ) : ℂ))
    (hne : normSq z ≠ normSq (exp z)) :
    (n : Cardinal) + 1 ≤ Algebra.trdeg K ↥(IntermediateField.adjoin K (mixedGraph a z)) := by
  rw [← Cardinal.succ_natCast,Order.succ_le_iff]
  by_contra! hlow
  have h := (low_rank_iff K ha (hi.comp Sum.inl Sum.inl_injective) z).mp hlow
  rw [exp_closure_span] at h
  obtain ⟨hI,hd⟩ := exp_disjoint_support ha hi
  obtain ⟨hx,hy⟩ := difference_algebraic (x := z) (y := exp z) hI hd
    (h (.inl rfl)) (h (.inr rfl))
    (by simpa only [mul_conj,ofReal_sub] using he)
    (by rw [mul_conj,mul_conj,sub_ne_zero,Ne,ofReal_inj]; exact hne)
  exact nonzero_graph_not_algebraic hz hx hy

end FormalDerivativeSchanuel.GraphHermitian
