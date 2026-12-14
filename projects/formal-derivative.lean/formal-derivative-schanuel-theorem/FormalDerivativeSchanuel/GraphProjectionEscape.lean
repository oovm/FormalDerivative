import FormalDerivativeSchanuel.GraphPairSchanuel

/-! One algebraic direction in the joined inputs can certify the
independence of a specific exponential before adjoining any conjugates.
The algebraic base need not be transverse to its conjugate. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent Complex Submodule
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem joined_exp_closure {A : Set ℂ} {z : ℂ} (h : exp z ∈ graphClosure (exp '' A)) :
    exp (conj z) ∈ graphClosure (exp '' (A ∪ conj '' A)) := by
  rw [exp_conj]
  refine conj_graphClosure ?_ h
  rintro _ ⟨a,ha,rfl⟩
  exact (matroid ℚ ℂ).mem_closure_of_mem ⟨conj a,.inr ⟨a,ha,rfl⟩,exp_conj _⟩

theorem outside_joined_span {A : Set ℂ} (ha : ∀ a ∈ A, IsAlgebraic ℚ a)
    {z b : ℂ} (hb : IsAlgebraic ℚ b) (hn : b ∉ span ℚ (A ∪ conj '' A))
    (hspan : b ∈ span ℚ (insert z (insert (conj z) (A ∪ conj '' A)))) :
    exp z ∉ graphClosure (exp '' A) := by
  intro h
  have hu : ∀ a ∈ A ∪ conj '' A, IsAlgebraic ℚ a := by
    rintro a (h'|⟨u,hu,rfl⟩)
    · exact ha a h'
    · exact (ha u hu).algHom (conjAe.restrictScalars ℚ).toAlgHom
  apply hn
  apply (exp_mem_iff_span hu hb).mp
  refine graphClosure_trans ?_ (exp_mem_of_span hspan)
  rintro _ ⟨w,hw,rfl⟩
  rcases hw with rfl|rfl|hw
  · exact (matroid ℚ ℂ).closure_subset_closure (Set.image_mono Set.subset_union_left) h
  · exact joined_exp_closure h
  · exact (matroid ℚ ℂ).mem_closure_of_mem (Set.mem_image_of_mem _ hw)

theorem projection_escape {A : Set ℂ} (ha : ∀ a ∈ A, IsAlgebraic ℚ a)
    {z b : ℂ} (hb : IsAlgebraic ℚ b) (hn : b ∉ span ℚ (A ∪ conj '' A))
    (hp : b = z + conj z ∨ b = z - conj z) :
    exp z ∉ graphClosure (exp '' A) := by
  let T := span ℚ (insert z (insert (conj z) (A ∪ conj '' A)))
  have h : z ∈ T := subset_span (.inl rfl)
  have hc : conj z ∈ T := subset_span (.inr (.inl rfl))
  apply outside_joined_span ha hb hn
  rcases hp with rfl|rfl
  · exact T.add_mem h hc
  · exact T.sub_mem h hc

theorem projection_exp_independent {ι : Type*} {a : ι → ℂ} {z b : ℂ}
    (ha : ∀ i, IsAlgebraic ℚ (a i)) (hi : LinearIndependent ℚ a)
    (hb : IsAlgebraic ℚ b) (hn : b ∉ span ℚ (Set.range a ∪ conj '' Set.range a))
    (hp : b = z + conj z ∨ b = z - conj z) :
    AlgebraicIndependent ℚ (fun i : Option ι => i.elim (exp z) (exp ∘ a)) := by
  apply option_iff.mpr
  refine ⟨exp_independent ha hi,fun h => ?_⟩
  have hm := mem_graphClosure.mpr h
  rw [Set.range_comp] at hm
  exact projection_escape (by rintro _ ⟨i,rfl⟩; exact ha i) hb hn hp hm

end FormalDerivativeSchanuel.GraphHermitian
