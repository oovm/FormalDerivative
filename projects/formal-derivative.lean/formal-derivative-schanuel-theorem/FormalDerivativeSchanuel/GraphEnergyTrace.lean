import FormalDerivativeSchanuel.GraphCoordinateExchange

/-! For a point of algebraic trace and energy, the input alone recovers
the exponential of the trace up to algebraicity. This works for any
number of extra inputs, including over conjugation-stable directions. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex

theorem trace_exp_recovery {z : ℂ} (ht : IsAlgebraic ℚ (z + conj z))
    (he : IsAlgebraic ℚ ((normSq z + normSq (exp z) : ℝ) : ℂ)) :
    exp (z + conj z) ∈ graphClosure {z} := by
  have hz := mem_graphClosure.mp (show z ∈ graphClosure {z} from
    (show ({z} : Set ℂ) ⊆ graphClosure {z} from (matroid ℚ ℂ).subset_closure _) (Set.mem_singleton z))
  have hc := (mem_graphClosure.mp (algebraic_mem_graphClosure ht {z})).sub hz
  rw [add_sub_cancel_left] at hc
  have h := (mem_graphClosure.mp (algebraic_mem_graphClosure he {z})).sub (hz.mul hc)
  rw [ofReal_add,mul_conj,add_sub_cancel_left] at h
  rw [exp_add,exp_conj,mul_conj]
  exact mem_graphClosure.mpr h

theorem energy_trace_independent {ι κ : Type*} {a : ι → ℂ} {z : κ → ℂ}
    (ha : ∀ i, IsAlgebraic ℚ (a i)) (ht : ∀ j, IsAlgebraic ℚ (z j + conj (z j)))
    (he : ∀ j, IsAlgebraic ℚ ((normSq (z j) + normSq (exp (z j)) : ℝ) : ℂ))
    (hi : LinearIndependent ℚ (Sum.elim a (fun j => z j + conj (z j)))) :
    AlgebraicIndependent ℚ (Sum.elim (exp ∘ a) z) := by
  have h := exp_independent (fun i => show IsAlgebraic ℚ
      (Sum.elim a (fun j => z j + conj (z j)) i) by
    cases i with
    | inl j => exact ha j
    | inr j => exact ht j) hi
  apply independent_of_coordinate_recovery h
  rintro (i|j)
  · exact Set.singleton_subset_iff.mp ((matroid ℚ ℂ).subset_closure {exp (a i)})
  · exact trace_exp_recovery (ht j) (he j)

end FormalDerivativeSchanuel.GraphHermitian
