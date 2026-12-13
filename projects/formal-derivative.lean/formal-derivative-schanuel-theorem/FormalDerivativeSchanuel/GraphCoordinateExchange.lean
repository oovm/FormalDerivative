import FormalDerivativeSchanuel.GraphFailureCore

/-! If each coordinate determines an independent reading algebraically,
the coordinates themselves are independent. No global inverse is needed. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem graphClosure_trans {A B : Set ℂ} (h : A ⊆ graphClosure B) :
    graphClosure A ⊆ graphClosure B := by
  have hcl := (matroid ℚ ℂ).closure_subset_closure h
  unfold graphClosure at hcl
  rwa [Matroid.closure_closure] at hcl

theorem independent_of_coordinate_recovery {ι : Type*} {x y : ι → ℂ}
    (hy : AlgebraicIndependent ℚ y) (h : ∀ i, y i ∈ graphClosure {x i}) :
    AlgebraicIndependent ℚ x := by
  have hx (i : ι) : x i ∈ graphClosure {y i} := by
    have hn : y i ∉ graphClosure ∅ := by
      intro he
      apply hy.transcendental_adjoin (s := ∅) (i := i) (Set.notMem_empty i)
      rw [Set.image_empty]
      exact mem_graphClosure.mp he
    have he := Matroid.closure_exchange (M := matroid ℚ ℂ) (X := ∅) (e := y i) (f := x i)
    simp only [insert_empty_eq] at he
    exact (he ⟨h i,hn⟩).1
  apply algebraicIndependent_of_finite_type' (algebraMap ℚ ℂ).injective
  intro t _ _ i hi hal
  have hs : x '' t ⊆ graphClosure (y '' t) := by
    rintro _ ⟨j,hj,rfl⟩
    exact (matroid ℚ ℂ).closure_subset_closure
      (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem y hj)) (hx j)
  have hm := graphClosure_trans hs (mem_graphClosure.mpr hal)
  exact (hy.transcendental_adjoin hi) (mem_graphClosure.mp
    (graphClosure_trans (Set.singleton_subset_iff.mpr hm) (h i)))

end FormalDerivativeSchanuel.GraphHermitian
