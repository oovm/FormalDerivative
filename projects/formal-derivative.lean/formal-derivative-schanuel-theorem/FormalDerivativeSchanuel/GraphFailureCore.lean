import FormalDerivativeSchanuel.GraphRankTest

/-! Descending to a basis of the common space preserves the precise
rank threshold for the same complex input and its actual exponential. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex Submodule
variable (K : Type) [Field K] [NumberField K] [Algebra K ℂ] {n m : ℕ}
  {a : Fin n → ℂ} {z w v : ℂ}

theorem split_low_rank_iff_core (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hi : LinearIndependent ℚ a)
    (hw : w ∈ graphClosure (Set.range (exp ∘ a) ∪ {z,exp z}))
    (hv : v ∈ graphClosure (Set.range (exp ∘ a) ∪ {z,exp z}))
    (he : z * conj z + exp z * conj (exp z) = w + conj v) :
    Algebra.trdeg K ↥(IntermediateField.adjoin K (mixedGraph a z)) ≤ (n : Cardinal) ↔
      ({z,exp z} : Set ℂ) ⊆ graphClosure
        (exp '' (conjugateCore (span ℚ (Set.range a)) : Set ℂ)) := by
  rw [low_rank_iff K ha hi]
  constructor
  · intro hz
    let x : Fin 2 → ℂ := ![z,exp z]
    have hr : Set.range x = {z,exp z} := by
      ext t
      simp [x,or_comm]
    have ha' : ∀ b ∈ Set.range a, IsAlgebraic ℚ b := by
      rintro _ ⟨i,rfl⟩
      exact ha i
    have hsub : Set.range (exp ∘ a) ∪ {z,exp z} ⊆
        graphClosure (exp '' (span ℚ (Set.range a) : Set ℂ)) := by
      refine Set.union_subset ?_ hz
      rw [exp_closure_span]
      exact (matroid ℚ ℂ).subset_closure _
    have hcl := (matroid ℚ ℂ).closure_subset_closure hsub
    unfold graphClosure at hcl
    rw [Matroid.closure_closure] at hcl
    rw [← hr] at hz ⊢
    have hsum : ∑ i, x i * conj (x i) = w + conj v := by
      rw [Fin.sum_univ_two]
      exact he
    rintro _ ⟨i,rfl⟩
    exact energy_over_core (algebraic_span ha') (fun j => hz (Set.mem_range_self j))
      (hcl hw) (hcl hv) hsum i
  · intro h
    exact h.trans ((matroid ℚ ℂ).closure_subset_closure (Set.image_mono (fun _ hm => hm.1)))

theorem energy_low_rank_iff_core (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hi : LinearIndependent ℚ a)
    (he : IsAlgebraic ℚ ((normSq z + normSq (exp z) : ℝ) : ℂ)) :
    Algebra.trdeg K ↥(IntermediateField.adjoin K (mixedGraph a z)) ≤ (n : Cardinal) ↔
      ({z,exp z} : Set ℂ) ⊆ graphClosure
        (exp '' (conjugateCore (span ℚ (Set.range a)) : Set ℂ)) := by
  refine split_low_rank_iff_core K ha hi (algebraic_mem_graphClosure he _)
    (algebraic_mem_graphClosure (isAlgebraic_zero (R := ℚ) (A := ℂ)) _) ?_
  rw [mul_conj,mul_conj,ofReal_add,map_zero,add_zero]

theorem energy_low_rank_iff_smaller (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hi : LinearIndependent ℚ a)
    (he : IsAlgebraic ℚ ((normSq z + normSq (exp z) : ℝ) : ℂ))
    {c : Fin m → ℂ} (hci : LinearIndependent ℚ c)
    (hc : span ℚ (Set.range c) = conjugateCore (span ℚ (Set.range a))) :
    Algebra.trdeg K ↥(IntermediateField.adjoin K (mixedGraph a z)) ≤ (n : Cardinal) ↔
      Algebra.trdeg K ↥(IntermediateField.adjoin K (mixedGraph c z)) ≤ (m : Cardinal) := by
  have hca : ∀ i, IsAlgebraic ℚ (c i) := by
    intro i
    have hm : c i ∈ span ℚ (Set.range c) := subset_span (Set.mem_range_self i)
    rw [hc] at hm
    refine algebraic_span (A := Set.range a) ?_ _ hm.1
    rintro _ ⟨j,rfl⟩
    exact ha j
  rw [energy_low_rank_iff_core K ha hi he,low_rank_iff K hca hci,hc]

end FormalDerivativeSchanuel.GraphHermitian
