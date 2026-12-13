import FormalDerivativeSchanuel.GraphExponentialSupport
import Mathlib.Algebra.Module.LinearMap.Rat

/-! The formal logarithmic reading on actual exponentials respects
the rational span of the inputs, even for a completely discontinuous
derivation. On algebraic inputs the converse is arithmetic. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex

noncomputable def expWeight (D : Derivation ℤ ℂ ℂ) : ℂ →ₗ[ℚ] ℂ :=
  AddMonoidHom.toRatLinearMap
    { toFun := fun z => D (exp z) / exp z
      map_zero' := by simp
      map_add' := by
        intro x y
        rw [exp_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
        field_simp [exp_ne_zero]
        <;> ring }

theorem exp_mem_of_span {A : Set ℂ} {z : ℂ} (hz : z ∈ Submodule.span ℚ A) :
    exp z ∈ graphClosure (exp '' A) := by
  by_contra hn
  obtain ⟨D,hd,hk⟩ := exists_graph_partial hn
  have hsub : Submodule.span ℚ A ≤ LinearMap.ker (expWeight D) := by
    refine Submodule.span_le.mpr fun a ha => ?_
    change D (exp a) / exp a = 0
    rw [hk _ ⟨a,ha,rfl⟩,zero_div]
  have hh : D (exp z) / exp z = 0 := hsub hz
  rw [hd] at hh
  exact (div_ne_zero one_ne_zero (exp_ne_zero z)) hh

theorem exp_mem_iff_span {A : Set ℂ} (ha : ∀ a ∈ A, IsAlgebraic ℚ a)
    {z : ℂ} (hz : IsAlgebraic ℚ z) :
    exp z ∈ graphClosure (exp '' A) ↔ z ∈ Submodule.span ℚ A := by
  refine ⟨fun he => ?_,exp_mem_of_span⟩
  by_contra hn
  obtain ⟨B,hBA,hB,hli⟩ := exists_linearIndependent ℚ A
  have hzB : z ∉ Submodule.span ℚ (Set.range (Subtype.val : B → ℂ)) := by
    rwa [Subtype.range_val,hB]
  have hi := exp_independent (fun i => show IsAlgebraic ℚ (Option.casesOn' i z
    (Subtype.val : B → ℂ)) by cases i with
      | none => exact hz
      | some a => exact ha _ (hBA a.property)) (hli.option hzB)
  have hin : AlgebraicIndependent ℚ
      (fun i : Option B => i.elim (exp z) (exp ∘ (Subtype.val : B → ℂ))) := by
    convert hi using 1
    funext i
    cases i <;> rfl
  have ht := (option_iff.mp hin).2
  rw [Set.range_comp,Subtype.range_val] at ht
  apply ht
  refine (mem_graphClosure.mp he).adjoin_of_forall_isAlgebraic ?_
  rintro _ ⟨⟨a,h,rfl⟩,_⟩
  exact mem_graphClosure.mp (exp_mem_of_span (by rw [hB]; exact Submodule.subset_span h))

end FormalDerivativeSchanuel.GraphHermitian
