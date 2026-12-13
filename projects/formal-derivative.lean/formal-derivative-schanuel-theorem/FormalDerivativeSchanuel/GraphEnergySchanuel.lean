import FormalDerivativeSchanuel.GraphHermitianRank
import FormalDerivativeSchanuel.GraphExponentialSupport

/-! A mixed family of the number-field Schanuel bound. The last
input need not be real, purely imaginary, algebraic, or the logarithm
of an algebraic number. Its two graph coordinates are tested jointly. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex
variable (K : Type) [Field K] [NumberField K] [Algebra K ℂ] {n : ℕ}

theorem split_energy_schanuel {a : Fin n → ℂ} (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hi : LinearIndependent ℚ (Sum.elim a (conj ∘ a))) {z w v : ℂ} (hz : z ≠ 0)
    (hw : w ∈ graphClosure (Set.range (exp ∘ a) ∪ {z,exp z}))
    (hv : v ∈ graphClosure (Set.range (exp ∘ a) ∪ {z,exp z}))
    (he : z * conj z + exp z * conj (exp z) = w + conj v) :
    (n : Cardinal) + 1 ≤ Algebra.trdeg K
      ↥(IntermediateField.adjoin K (Set.range a ∪ Set.range (exp ∘ a) ∪ {z,exp z})) := by
  let x : Fin 2 → ℂ := ![z,exp z]
  have hr : Set.range x = {z,exp z} := by
    ext t
    simp [x,or_comm]
  have hb : AlgebraicIndependent ℚ (exp ∘ a) :=
    (exp_conjugate_independent ha hi).comp Sum.inl Sum.inl_injective
  obtain ⟨hU,hdis⟩ := exp_disjoint_support ha hi
  have hnew : ∃ i, x i ∉ graphClosure (Set.range (exp ∘ a) ∩ conj '' Set.range (exp ∘ a)) := by
    rw [hdis]
    by_contra! h
    exact nonzero_graph_not_algebraic hz (algebraic_of_empty_support (h 0))
      (algebraic_of_empty_support (h 1))
  rw [← hr] at hw hv
  have hsum : ∑ i, x i * conj (x i) = w + conj v := by
    rw [Fin.sum_univ_two]
    exact he
  rw [← Cardinal.mk_fin n]
  refine energy_rank_gain hb hU hnew hw hv hsum ?_ ?_
  · exact fun i => IntermediateField.subset_adjoin K _ (.inl (.inr (Set.mem_range_self i)))
  · intro i
    apply IntermediateField.subset_adjoin
    exact .inr (hr ▸ Set.mem_range_self (f := x) i)

theorem algebraic_mem_graphClosure {z : ℂ} (ha : IsAlgebraic ℚ z) (S : Set ℂ) :
    z ∈ graphClosure S :=
  mem_graphClosure.mpr (ha.extendScalars (algebraMap ℚ (Algebra.adjoin ℚ S)).injective)

theorem algebraic_energy_schanuel {a : Fin n → ℂ} (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hi : LinearIndependent ℚ (Sum.elim a (conj ∘ a))) {z : ℂ} (hz : z ≠ 0)
    (he : IsAlgebraic ℚ ((normSq z + normSq (exp z) : ℝ) : ℂ)) :
    (n : Cardinal) + 1 ≤ Algebra.trdeg K
      ↥(IntermediateField.adjoin K (Set.range a ∪ Set.range (exp ∘ a) ∪ {z,exp z})) := by
  refine split_energy_schanuel K ha hi hz (algebraic_mem_graphClosure he _)
    (algebraic_mem_graphClosure (isAlgebraic_zero (R := ℚ) (A := ℂ)) _) ?_
  rw [mul_conj,mul_conj,ofReal_add,map_zero,add_zero]

end FormalDerivativeSchanuel.GraphHermitian
