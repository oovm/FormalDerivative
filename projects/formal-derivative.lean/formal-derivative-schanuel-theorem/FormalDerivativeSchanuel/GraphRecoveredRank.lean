import FormalDerivativeSchanuel.GraphMultiSchanuel

/-! Auxiliary exponentials may be algebraic over the graph without
belonging to its field. Count them using a basis inside the graph. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex
variable (K : Type) [Field K] [NumberField K] [Algebra K ℂ] {ι : Type}

theorem rank_of_recovered_readings {x : ι → ℂ} (h : AlgebraicIndependent ℚ x)
    {S : Set ℂ} (hs : ∀ i, x i ∈ graphClosure S) :
    Cardinal.mk ι ≤ Algebra.trdeg K ↥(IntermediateField.adjoin K S) := by
  obtain ⟨B,hB⟩ := (matroid ℚ ℂ).exists_isBasis' S
  have hi : (matroid ℚ ℂ).Indep (Set.range x) := matroid_indep_iff.mpr h.coe_range
  have hsub : Set.range x ⊆ graphClosure S := Set.range_subset_iff.mpr hs
  refine le_trans ?_ (rank_of_graph_readings K (matroid_indep_iff.mp hB.indep)
    (fun b : B => hB.subset b.property))
  rw [← Cardinal.mk_range_eq x h.injective, hB.cardinalMk_eq_cRk]
  exact (hi.cardinalMk_le_cRk_of_subset hsub).trans_eq ((matroid ℚ ℂ).cRk_closure S)

theorem rank_of_exponential_tests {x : ι → ℂ} (ha : ∀ i, IsAlgebraic ℚ (x i))
    (hi : LinearIndependent ℚ x) {A S : Set ℂ}
    (hs : ∀ a ∈ A, exp a ∈ graphClosure S) (hx : ∀ i, x i ∈ Submodule.span ℚ A) :
    Cardinal.mk ι ≤ Algebra.trdeg K ↥(IntermediateField.adjoin K S) := by
  have hsub : exp '' A ⊆ graphClosure S := by
    rintro _ ⟨a,h,rfl⟩
    exact hs a h
  exact rank_of_recovered_readings K (exp_independent ha hi)
    (fun i => graphClosure_trans hsub (exp_mem_of_span (hx i)))

end FormalDerivativeSchanuel.GraphHermitian
