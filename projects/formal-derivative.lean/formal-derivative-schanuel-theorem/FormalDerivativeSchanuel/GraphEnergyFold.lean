import FormalDerivativeSchanuel.GraphSignedEnergy

/-! A Hermitian identity prevents the last graph generator and its
conjugate from contributing two independent directions. No stability
of the original base under conjugation is required. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem conj_graphClosure {A B : Set ℂ} (h : ∀ a ∈ A, conj a ∈ graphClosure B)
    {x : ℂ} (hx : x ∈ graphClosure A) : conj x ∈ graphClosure B := by
  by_contra hn
  obtain ⟨D,hd,hk⟩ := exists_graph_partial hn
  have hz : reflected D x = 0 :=
    kills_graphClosure _ (fun a ha => by
      rw [reflected_apply,kills_graphClosure D hk (h a ha),map_zero]) hx
  rw [reflected_apply,hd,map_one] at hz
  exact one_ne_zero hz

theorem energy_fold {ι : Type*} [Fintype ι] {B : Set ℂ} {x : ι → ℂ} {w v : ℂ}
    (j : ι) (hx : ∀ i, x i ∈ graphClosure (insert (x j) B))
    (hw : w ∈ graphClosure (insert (x j) B)) (hv : v ∈ graphClosure (insert (x j) B))
    (he : ∑ i, x i * conj (x i) = w + conj v) :
    conj (x j) ∈ graphClosure (insert (x j) (B ∪ conj '' B)) := by
  by_contra hn
  have hsub := (matroid ℚ ℂ).subset_closure (insert (x j) (B ∪ conj '' B))
  have hbase (b : ℂ) (hb : b ∈ B) : conj b ∈ graphClosure (insert (x j) (B ∪ conj '' B)) :=
    hsub (.inr (.inr ⟨b,hb,rfl⟩))
  have hnew : x j ∉ graphClosure B := fun h => hn (conj_graphClosure hbase h)
  apply hnew
  have hdel : insert (x j) B \ {x j} ⊆ B := fun _ h => h.1.resolve_left h.2
  refine (matroid ℚ ℂ).closure_subset_closure hdel
    (energy_delete_free hx hw hv he (Set.mem_insert _ _) ?_ j)
  intro hm
  apply hn
  refine conj_graphClosure ?_ hm
  rintro a (⟨ha,hn'⟩|⟨b,hb,rfl⟩)
  · exact hbase a (ha.resolve_left hn')
  · rw [Complex.conj_conj]
    exact hsub (Set.insert_subset_insert Set.subset_union_left hb)

end FormalDerivativeSchanuel.GraphHermitian
