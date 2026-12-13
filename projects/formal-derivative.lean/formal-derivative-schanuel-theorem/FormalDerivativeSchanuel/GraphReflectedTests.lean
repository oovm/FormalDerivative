import FormalDerivativeSchanuel.GraphRecoveredRank

/-! A conjugate coordinate is not automatically available. Recover
its exponential from the Hermitian identity before using it in a test.
Only the selected inputs need to admit this recovery. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex

theorem reflected_exp_recovery {S : Set ℂ} {z : ℂ} (hz : z ∈ S) (hx : exp z ∈ S)
    (hc : conj z ∈ graphClosure S)
    (he : ((normSq z + normSq (exp z) : ℝ) : ℂ) ∈ graphClosure S) :
    exp (conj z) ∈ graphClosure S := by
  have h : S ⊆ graphClosure S := (matroid ℚ ℂ).subset_closure _
  have hm := (mem_graphClosure.mp he).sub
    ((mem_graphClosure.mp (h hz)).mul (mem_graphClosure.mp hc))
  rw [ofReal_add,mul_conj,add_sub_cancel_left,← mul_conj,← exp_conj] at hm
  have hr := hm.mul (mem_graphClosure.mp (h hx)).inv
  rw [mul_comm _ (exp (conj z)),mul_assoc,mul_inv_cancel₀ (exp_ne_zero _),mul_one] at hr
  exact mem_graphClosure.mpr hr

theorem rank_of_reflected_tests (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    {ι κ μ : Type} {u : ι → ℂ} {z : κ → ℂ} {x : μ → ℂ}
    (hz : ∀ j, z j ∈ Set.range u)
    (hc : ∀ j, conj (z j) ∈ graphClosure (Set.range u ∪ Set.range (exp ∘ u)))
    (he : ∀ j, ((normSq (z j) + normSq (exp (z j)) : ℝ) : ℂ) ∈
      graphClosure (Set.range u ∪ Set.range (exp ∘ u)))
    (ha : ∀ i, IsAlgebraic ℚ (x i)) (hi : LinearIndependent ℚ x)
    (hx : ∀ i, x i ∈ Submodule.span ℚ (Set.range u ∪ Set.range (conj ∘ z))) :
    Cardinal.mk μ ≤ Algebra.trdeg K
      ↥(IntermediateField.adjoin K (Set.range u ∪ Set.range (exp ∘ u))) := by
  refine rank_of_exponential_tests K ha hi ?_ hx
  rintro _ (⟨i,rfl⟩|⟨j,rfl⟩)
  · have h : Set.range u ∪ Set.range (exp ∘ u) ⊆ graphClosure
        (Set.range u ∪ Set.range (exp ∘ u)) := (matroid ℚ ℂ).subset_closure _
    exact h (.inr (Set.mem_range_self i))
  · refine reflected_exp_recovery (.inl (hz j)) (.inr ?_) (hc j) (he j)
    rw [Set.range_comp]
    exact Set.mem_image_of_mem exp (hz j)

end FormalDerivativeSchanuel.GraphHermitian
