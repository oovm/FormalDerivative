import FormalDerivativeSchanuel.GraphEnergyTrace

/-! Independent transcendental inputs cannot participate in a rational
linear relation with algebraic inputs. Count only coordinates actually
present in the original graph when passing to a number field. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex
variable {ι κ : Type}

theorem independent_mixed_inputs [Fintype ι] [Fintype κ] {a : ι → ℂ} {z : κ → ℂ}
    (ha : ∀ i, IsAlgebraic ℚ (a i)) (hi : LinearIndependent ℚ a)
    (hz : AlgebraicIndependent ℚ z) : LinearIndependent ℚ (Sum.elim a z) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g h j
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl,Sum.elim_inr] at h
  have hg (k : κ) : g (.inr k) = 0 := by
    have hn : z k ∉ graphClosure (z '' {k}ᶜ) := fun hm =>
      hz.transcendental_adjoin (s := {k}ᶜ) (i := k) (by simp) (mem_graphClosure.mp hm)
    obtain ⟨D,hd,hk⟩ := exists_graph_partial hn
    have hD (i : ι) : D (a i) = 0 :=
      kills_graphClosure D hk (algebraic_mem_graphClosure (ha i) _)
    have H := congrArg D h
    rw [map_add,map_sum,map_sum,map_zero] at H
    simp only [map_rat_smul,hD,smul_zero,Finset.sum_const_zero,zero_add] at H
    rw [Finset.sum_eq_single k,hd,smul_eq_zero] at H
    · exact H.resolve_right one_ne_zero
    · intro b _ hb
      rw [hk _ ⟨b,hb,rfl⟩,smul_zero]
    · simp
  rcases j with i|k
  · apply Fintype.linearIndependent_iff.mp hi (fun i => g (.inl i)) _ i
    simpa only [hg,zero_smul,Finset.sum_const_zero,add_zero] using h
  · exact hg k

theorem rank_of_graph_readings (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    {x : ι → ℂ} (h : AlgebraicIndependent ℚ x) {S : Set ℂ} (hs : ∀ i, x i ∈ S) :
    Cardinal.mk ι ≤ Algebra.trdeg K ↥(IntermediateField.adjoin K S) := by
  let L := IntermediateField.adjoin K S
  let y : ι → L := fun i => ⟨x i,IntermediateField.subset_adjoin K S (hs i)⟩
  have hy : AlgebraicIndependent K y := AlgebraicIndependent.of_comp L.val (h.extendScalars K)
  exact hy.cardinalMk_le_trdeg

end FormalDerivativeSchanuel.GraphHermitian
