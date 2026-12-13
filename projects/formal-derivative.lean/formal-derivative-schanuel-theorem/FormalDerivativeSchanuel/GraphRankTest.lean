import FormalDerivativeSchanuel.GraphRankCeiling

/-! Test a single extra input against an independent algebraic family.
Both coordinates must be accounted for in the *same* closure. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex Submodule

variable {n : ℕ}

noncomputable def mixedGraph (a : Fin n → ℂ) (z : ℂ) : Set ℂ :=
  Set.range a ∪ Set.range (exp ∘ a) ∪ {z,exp z}

theorem exp_closure_span (a : Fin n → ℂ) :
    graphClosure (exp '' (span ℚ (Set.range a) : Set ℂ)) =
      graphClosure (Set.range (exp ∘ a)) := by
  rw [Set.range_comp]
  refine Set.Subset.antisymm ?_
    ((matroid ℚ ℂ).closure_subset_closure (Set.image_mono subset_span))
  have hs : exp '' (span ℚ (Set.range a) : Set ℂ) ⊆ graphClosure (exp '' Set.range a) := by
    rintro _ ⟨b,hb,rfl⟩
    exact exp_mem_of_span hb
  have h := (matroid ℚ ℂ).closure_subset_closure hs
  unfold graphClosure at h
  rwa [Matroid.closure_closure] at h

variable (K : Type) [Field K] [NumberField K] [Algebra K ℂ]

theorem low_rank_iff {a : Fin n → ℂ} (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hi : LinearIndependent ℚ a) (z : ℂ) :
    Algebra.trdeg K ↥(IntermediateField.adjoin K (mixedGraph a z)) ≤ (n : Cardinal) ↔
      ({z,exp z} : Set ℂ) ⊆ graphClosure (exp '' (span ℚ (Set.range a) : Set ℂ)) := by
  rw [exp_closure_span]
  constructor
  · intro hlow x hx
    by_contra hn
    have hg := rank_gain_of_escape (L := IntermediateField.adjoin K (mixedGraph a z))
      (exp_independent ha hi) hn
      (fun i => IntermediateField.subset_adjoin K _ (.inl (.inr (Set.mem_range_self i))))
      (IntermediateField.subset_adjoin K _ (.inr hx))
    rw [Cardinal.mk_fin,← Cardinal.succ_natCast] at hg
    exact (Order.lt_succ _).not_ge (hg.trans hlow)
  · intro hz
    have hs : mixedGraph a z ⊆ graphClosure (Set.range (exp ∘ a)) := by
      refine Set.union_subset (Set.union_subset ?_ ((matroid ℚ ℂ).subset_closure _)) hz
      rintro _ ⟨i,rfl⟩
      exact algebraic_mem_graphClosure (ha i) _
    exact (rank_le_of_graphClosure K hs).trans
      (Cardinal.mk_range_le.trans_eq (Cardinal.mk_fin n))

end FormalDerivativeSchanuel.GraphHermitian
