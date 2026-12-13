import FormalDerivativeSchanuel.GraphConjugateCore

/-! Conjugation may mix any number of algebraic input directions.
After descent, only the intersection of the two rational subspaces
can support a low-rank graph satisfying the Hermitian relation. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex Submodule

theorem energy_over_core {ι : Type*} [Fintype ι] {x : ι → ℂ} {w v : ℂ}
    {V : Submodule ℚ ℂ} (ha : ∀ a ∈ V, IsAlgebraic ℚ a)
    (hx : ∀ i, x i ∈ graphClosure (exp '' (V : Set ℂ)))
    (hw : w ∈ graphClosure (exp '' (V : Set ℂ))) (hv : v ∈ graphClosure (exp '' (V : Set ℂ)))
    (he : ∑ i, x i * conj (x i) = w + conj v) (i : ι) :
    x i ∈ graphClosure (exp '' (conjugateCore V : Set ℂ)) := by
  obtain ⟨C,hC,hW,hci⟩ := exists_linearIndependent ℚ (conjugateCore V : Set ℂ)
  rw [span_eq] at hW
  have hcv : C ⊆ (V : Set ℂ) := fun c hc => (hC hc).1
  obtain ⟨B,hB,hCB,hVB,hbi⟩ :=
    exists_linearIndepOn_id_extension (show LinearIndepOn ℚ id C from hci) hcv
  have hi : (matroid ℚ ℂ).Indep (exp '' B) := by
    have hind := exp_independent (fun b : B => ha b.val (hB b.property))
      (show LinearIndependent ℚ (Subtype.val : B → ℂ) from hbi)
    have h := hind.coe_range
    rw [Set.range_comp,Subtype.range_val] at h
    exact matroid_indep_iff.mpr h
  have hsub : exp '' (V : Set ℂ) ⊆ graphClosure (exp '' B) := by
    rintro _ ⟨a,ha',rfl⟩
    exact exp_mem_of_span (hVB ha')
  have hcl := (matroid ℚ ℂ).closure_subset_closure hsub
  unfold graphClosure at hcl
  rw [Matroid.closure_closure] at hcl
  exact (matroid ℚ ℂ).closure_subset_closure Set.inter_subset_right
    (energy_over_subset hi (free_exp_outside_core ha hB hbi hCB hW)
      (fun j => hcl (hx j)) (hcl hw) (hcl hv) he i)

theorem algebraic_span {A : Set ℂ} (ha : ∀ a ∈ A, IsAlgebraic ℚ a) :
    ∀ a ∈ span ℚ A, IsAlgebraic ℚ a := by
  have h : span ℚ A ≤ (Subalgebra.algebraicClosure ℚ ℂ).toSubmodule :=
    span_le.mpr fun a hm => (Subalgebra.mem_algebraicClosure ℚ ℂ).mpr (ha a hm)
  exact fun _ hm => (Subalgebra.mem_algebraicClosure ℚ ℂ).mp (h hm)

end FormalDerivativeSchanuel.GraphHermitian
