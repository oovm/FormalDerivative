import FormalDerivativeSchanuel.GraphJoinedRank

/-! Algebraic real or imaginary projections supply independent exponentials
on the joined graph. Inputs with such projections count in the overlap.
All degrees in the conclusion refer to the original graph. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent Complex Submodule
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem two_rank_round_up {r : Cardinal} {n : ℕ}
    (h : (n : Cardinal) + (n + 1 : Cardinal) ≤ 2 * r) :
    (n : Cardinal) + 1 ≤ r := by
  rw [Cardinal.natCast_add_one_le_iff]
  by_contra! hn
  rw [two_mul] at h
  have ht := h.trans (add_le_add hn hn)
  rw [← add_assoc,← Nat.cast_add] at ht
  exact (lt_irrefl _ (Cardinal.natCast_add_one_le_iff.mp ht))

variable (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
  {n m s : ℕ} {a : Fin n → ℂ} {z b : Fin m → ℂ}

theorem projected_graph_budget
    (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hc : ∀ i, conj (a i) ∈ span ℚ (Set.range a))
    (hb : ∀ j, IsAlgebraic ℚ (b j))
    (hp : ∀ j, b j = z j + conj (z j) ∨ b j = z j - conj (z j))
    (hi : LinearIndependent ℚ (Sum.elim a b))
    (f : Fin s → Fin m)
    (hs : AlgebraicIndependent ℚ (Sum.elim (exp ∘ a) (z ∘ f))) :
    let u := Sum.elim a z
    ((n : Cardinal) + s) + (n + m : Cardinal) ≤ 2 * Algebra.trdeg K
      ↥(IntermediateField.adjoin K (Set.range u ∪ Set.range (exp ∘ u))) := by
  let u := Sum.elim a z
  let S := Set.range u ∪ Set.range (exp ∘ u)
  have hq : ∀ k, IsAlgebraic ℚ (Sum.elim a b k) := by
    rintro (i|j)
    · exact ha i
    · exact hb j
  have hmem : exp '' Set.range a ⊆ S := by
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact .inr ⟨.inl i,rfl⟩
  have h₁ : ∀ k, Sum.elim (exp ∘ a) (z ∘ f) k ∈ graphClosure S := by
    intro k
    apply (matroid ℚ ℂ).mem_closure_of_mem
    cases k with
    | inl i => exact .inr ⟨.inl i,rfl⟩
    | inr j => exact .inl ⟨.inr (f j),rfl⟩
  have h₂ : ∀ k, conj (Sum.elim (exp ∘ a) (z ∘ f) k) ∈ graphClosure S := by
    rintro (i|j)
    · change conj (exp (a i)) ∈ graphClosure S
      rw [← exp_conj]
      exact (matroid ℚ ℂ).closure_subset_closure hmem (exp_mem_of_span (hc i))
    · exact projection_conj_mem (z := z (f j)) (.inl ⟨.inr (f j),rfl⟩) (hb _) (hp _)
  have h₃ : ∀ k, exp (Sum.elim a b k) ∈ graphClosure (S ∪ conj '' S) := by
    rintro (i|j)
    · exact (matroid ℚ ℂ).mem_closure_of_mem (.inl (.inr ⟨.inl i,rfl⟩))
    · exact joined_exp_projection (z := z j) (.inr ⟨.inr j,rfl⟩) (hp j)
  simpa only [Cardinal.mk_sum,Cardinal.mk_fin,Cardinal.lift_id] using
    joined_rank_budget K hs (exp_independent hq hi) h₁ h₂ h₃

theorem projected_graph_schanuel {z b : Fin (m + 1) → ℂ}
    (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hc : ∀ i, conj (a i) ∈ span ℚ (Set.range a))
    (hb : ∀ j, IsAlgebraic ℚ (b j))
    (hp : ∀ j, b j = z j + conj (z j) ∨ b j = z j - conj (z j))
    (hi : LinearIndependent ℚ (Sum.elim a b))
    (f : Fin m → Fin (m + 1))
    (hs : AlgebraicIndependent ℚ (Sum.elim (exp ∘ a) (z ∘ f))) :
    let u := Sum.elim a z
    (n : Cardinal) + (m + 1 : Cardinal) ≤ Algebra.trdeg K
      ↥(IntermediateField.adjoin K (Set.range u ∪ Set.range (exp ∘ u))) := by
  have h := projected_graph_budget K ha hc hb hp hi f hs
  simp only [Nat.cast_add,Nat.cast_one,← add_assoc] at h ⊢
  have ht := two_rank_round_up (n := n + m) (r := Algebra.trdeg K
    ↥(IntermediateField.adjoin K
      (Set.range (Sum.elim a z) ∪ Set.range (exp ∘ Sum.elim a z)))) (by
        simpa only [Nat.cast_add,← add_assoc] using h)
  simpa only [Nat.cast_add] using ht

end FormalDerivativeSchanuel.GraphHermitian
