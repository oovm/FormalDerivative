import FormalDerivativeSchanuel.GraphProjectionEscape

/-! Count the common and the joined algebraic information in the
same matroid. Only the original set contributes to the target field. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem conjugate_rank_le (S : Set ℂ) :
    (matroid ℚ ℂ).cRk (conj '' S) ≤ (matroid ℚ ℂ).cRk S := by
  obtain ⟨B,hB⟩ := (matroid ℚ ℂ).exists_isBasis' S
  have hsub : conj '' S ⊆ graphClosure (conj '' B) := by
    rintro _ ⟨x,hx,rfl⟩
    have hx' : x ∈ graphClosure B := by
      rw [graphClosure,hB.closure_eq_closure]
      exact (matroid ℚ ℂ).mem_closure_of_mem hx
    exact conj_graphClosure (fun b hb => (matroid ℚ ℂ).mem_closure_of_mem
      (Set.mem_image_of_mem _ hb)) hx'
  refine ((matroid ℚ ℂ).cRk_mono hsub).trans ?_
  rw [graphClosure,Matroid.cRk_closure,← hB.cardinalMk_eq_cRk]
  exact ((matroid ℚ ℂ).cRk_le_cardinalMk _).trans Cardinal.mk_image_le

theorem graph_rank_le_trdeg (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (S : Set ℂ) :
    (matroid ℚ ℂ).cRk S ≤ Algebra.trdeg K ↥(IntermediateField.adjoin K S) := by
  obtain ⟨B,hB⟩ := (matroid ℚ ℂ).exists_isBasis' S
  rw [← hB.cardinalMk_eq_cRk]
  exact rank_of_graph_readings K (matroid_indep_iff.mp hB.indep)
    (fun b : B => hB.subset b.property)

theorem joined_rank_budget (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    {S : Set ℂ} {ι κ : Type} {p : ι → ℂ} {q : κ → ℂ}
    (hp : AlgebraicIndependent ℚ p) (hq : AlgebraicIndependent ℚ q)
    (h₁ : ∀ i, p i ∈ graphClosure S)
    (h₂ : ∀ i, conj (p i) ∈ graphClosure S)
    (h₃ : ∀ j, q j ∈ graphClosure (S ∪ conj '' S)) :
    Cardinal.mk ι + Cardinal.mk κ ≤
      2 * Algebra.trdeg K ↥(IntermediateField.adjoin K S) := by
  let M := matroid ℚ ℂ
  have hpi : M.Indep (Set.range p) := matroid_indep_iff.mpr hp.coe_range
  have hqi : M.Indep (Set.range q) := matroid_indep_iff.mpr hq.coe_range
  have hps : Set.range p ⊆ M.closure S ∩ M.closure (conj '' S) := by
    rintro _ ⟨i,rfl⟩
    have h := conj_graphClosure (A := S) (B := conj '' S)
      (fun x hx => M.mem_closure_of_mem (Set.mem_image_of_mem _ hx)) (h₂ i)
    rw [Complex.conj_conj] at h
    exact ⟨h₁ i,h⟩
  have hqs : Set.range q ⊆ M.closure (S ∪ conj '' S) := Set.range_subset_iff.mpr h₃
  have hp' := hpi.cardinalMk_le_cRk_of_subset hps
  have hq' := hqi.cardinalMk_le_cRk_of_subset hqs
  rw [Cardinal.mk_range_eq p hp.injective] at hp'
  rw [Cardinal.mk_range_eq q hq.injective,M.cRk_closure] at hq'
  have h := M.cRk_inter_add_cRk_union_le (M.closure S) (M.closure (conj '' S))
  rw [Matroid.cRk_union_closure_eq,M.cRk_closure,M.cRk_closure] at h
  rw [two_mul]
  exact (add_le_add hp' hq').trans (h.trans
    (add_le_add (graph_rank_le_trdeg K S) ((conjugate_rank_le S).trans (graph_rank_le_trdeg K S))))

end FormalDerivativeSchanuel.GraphHermitian
