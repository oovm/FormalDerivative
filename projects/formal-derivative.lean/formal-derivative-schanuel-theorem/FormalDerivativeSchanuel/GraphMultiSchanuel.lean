import FormalDerivativeSchanuel.GraphTupleRank

/-! A mixed Schanuel family with arbitrarily many new inputs.
The independent witnesses are the old exponentials and the new inputs;
the new exponential endpoints are not counted a second time. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex
variable (K : Type) [Field K] [NumberField K] [Algebra K ℂ] {n m : ℕ}

theorem energy_trace_schanuel {a : Fin n → ℂ} {z : Fin m → ℂ}
    (ha : ∀ i, IsAlgebraic ℚ (a i)) (ht : ∀ j, IsAlgebraic ℚ (z j + conj (z j)))
    (he : ∀ j, IsAlgebraic ℚ ((normSq (z j) + normSq (exp (z j)) : ℝ) : ℂ))
    (hi : LinearIndependent ℚ (Sum.elim a (fun j => z j + conj (z j)))) :
    let u := Sum.elim a z
    LinearIndependent ℚ u ∧ (n : Cardinal) + m ≤ Algebra.trdeg K
      ↥(IntermediateField.adjoin K (Set.range u ∪ Set.range (exp ∘ u))) := by
  have h := energy_trace_independent ha ht he hi
  refine ⟨independent_mixed_inputs ha (hi.comp Sum.inl Sum.inl_injective)
    (h.comp Sum.inr Sum.inr_injective),?_⟩
  rw [show (n : Cardinal) + m = Cardinal.mk (Fin n ⊕ Fin m) by simp [Cardinal.mk_sum]]
  apply rank_of_graph_readings K h
  rintro (i|j)
  · exact .inr ⟨.inl i,rfl⟩
  · exact .inl ⟨.inr j,rfl⟩

end FormalDerivativeSchanuel.GraphHermitian
