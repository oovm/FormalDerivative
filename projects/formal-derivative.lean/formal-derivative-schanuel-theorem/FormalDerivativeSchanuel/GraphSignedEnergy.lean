import FormalDerivativeSchanuel.GraphReflectedTests

/-! The real or imaginary projection may be chosen separately for each
point. The conclusion is a lower bound on the original graph, without
assuming that the conjugate family belongs to its field. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex Submodule

theorem projection_conj_mem {S : Set ℂ} {z b : ℂ} (hz : z ∈ S)
    (hb : IsAlgebraic ℚ b) (hp : b = z + conj z ∨ b = z - conj z) :
    conj z ∈ graphClosure S := by
  have hs : S ⊆ graphClosure S := (matroid ℚ ℂ).subset_closure _
  have h := mem_graphClosure.mp (hs hz)
  have h' := mem_graphClosure.mp (algebraic_mem_graphClosure hb S)
  apply mem_graphClosure.mpr
  rcases hp with rfl|rfl
  · simpa only [add_sub_cancel_left] using h'.sub h
  · simpa only [sub_sub_cancel] using h.sub h'

theorem signed_energy_schanuel (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    {n m : ℕ} {a : Fin n → ℂ} {z b : Fin m → ℂ}
    (ha : ∀ i, IsAlgebraic ℚ (a i)) (hb : ∀ j, IsAlgebraic ℚ (b j))
    (hp : ∀ j, b j = z j + conj (z j) ∨ b j = z j - conj (z j))
    (he : ∀ j, IsAlgebraic ℚ ((normSq (z j) + normSq (exp (z j)) : ℝ) : ℂ))
    (hi : LinearIndependent ℚ (Sum.elim a b)) :
    let u := Sum.elim a z
    (n : Cardinal) + m ≤ Algebra.trdeg K
      ↥(IntermediateField.adjoin K (Set.range u ∪ Set.range (exp ∘ u))) := by
  let u := Sum.elim a z
  have hz (j) : z j ∈ Set.range u := ⟨.inr j,rfl⟩
  rw [show (n : Cardinal) + m = Cardinal.mk (Fin n ⊕ Fin m) by simp]
  refine rank_of_reflected_tests K hz (fun j =>
    projection_conj_mem (.inl (hz j)) (hb j) (hp j))
    (fun j => algebraic_mem_graphClosure (he j) _) ?_ hi ?_
  · rintro (i|j)
    · exact ha i
    · exact hb j
  · rintro (i|j)
    · exact subset_span (.inl ⟨.inl i,rfl⟩)
    · let V := span ℚ (Set.range u ∪ Set.range (conj ∘ z))
      have h₁ : z j ∈ V := subset_span (.inl (hz j))
      have h₂ : conj (z j) ∈ V := subset_span (.inr ⟨j,rfl⟩)
      change b j ∈ V
      rcases hp j with h|h
      · rw [h]
        exact V.add_mem h₁ h₂
      · rw [h]
        exact V.sub_mem h₁ h₂

end FormalDerivativeSchanuel.GraphHermitian
