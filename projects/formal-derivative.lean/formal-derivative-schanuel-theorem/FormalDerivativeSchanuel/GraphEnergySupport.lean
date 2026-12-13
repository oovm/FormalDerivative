import FormalDerivativeSchanuel.GraphEnergyDrop

/-! No finiteness assumption on the independent coordinate block.
A split Hermitian identity descends to precisely the shared support,
without identifying the two halves of the exponential graph. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem energy_over_common {ι : Type*} [Fintype ι] {S : Set ℂ} {x : ι → ℂ} {w v : ℂ}
    (hi : (matroid ℚ ℂ).Indep (S ∪ conj '' S))
    (hx : ∀ i, x i ∈ graphClosure S) (hw : w ∈ graphClosure S) (hv : v ∈ graphClosure S)
    (he : ∑ i, x i * conj (x i) = w + conj v) (i : ι) :
    x i ∈ graphClosure (S ∩ conj '' S) := by
  classical
  let U : ℂ → Set ℂ := fun s => if s ∈ S \ (conj '' S) then S \ {s} else S
  have hu (s : ℂ) : U s ⊆ S := by unfold U; split <;> grind
  have hu' : (⋂ s, U s) = S ∩ conj '' S := by
    ext a
    rw [Set.mem_iInter]
    constructor
    · intro h
      have hS := hu a (h a)
      refine ⟨hS,?_⟩
      by_contra hn
      have hm := h a
      rw [show U a = S \ {a} from ite_eq_left (show a ∈ S \ (conj '' S) from ⟨hS,hn⟩)] at hm
      exact hm.2 rfl
    · rintro ⟨ha,hc⟩ s
      unfold U
      split
      next hs =>
        exact ⟨ha,fun h => hs.2 (Set.mem_singleton_iff.mp h ▸ hc)⟩
      exact ha
  have hind := hi.subset (Set.subset_union_left (s := S) (t := conj '' S))
  rw [← hu',graphClosure,hind.closure_iInter_eq_biInter_closure_of_forall_subset hu]
  refine Set.mem_iInter.mpr fun s => ?_
  unfold U
  split
  next hs => exact energy_delete hi hx hw hv he hs.1 hs.2 i
  exact hx i

theorem algebraic_of_empty_support {z : ℂ} (hz : z ∈ graphClosure ∅) :
    IsAlgebraic ℚ z := by
  by_contra ht
  have hi : (matroid ℚ ℂ).Indep {z} := matroid_indep_iff.mpr
    ((algebraicIndependent_singleton_iff (R := ℚ)
      (x := (Subtype.val : ↥({z} : Set ℂ) → ℂ)) ⟨z,rfl⟩).mpr ht)
  have h := hi.notMem_closure_sdiff_of_mem (Set.mem_singleton z)
  rw [Set.sdiff_self] at h
  exact h hz

end FormalDerivativeSchanuel.GraphHermitian
