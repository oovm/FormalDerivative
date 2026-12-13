import FormalDerivativeSchanuel.GraphEnergySupport
import FormalDerivativeSchanuel.Lindemann.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! The arithmetic input here is the existing Lindemann–Weierstrass
theorem (see Lindemann/README.md). Only the ordinary complex conjugation
is used to move exponential values; it commutes with the actual exp. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {ι : Type*}

theorem exp_independent {a : ι → ℂ} (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hi : LinearIndependent ℚ a) : AlgebraicIndependent ℚ (Complex.exp ∘ a) := by
  let u : ι → integralClosure ℚ ℂ := fun i => ⟨a i,(ha i).isIntegral⟩
  have hu : LinearIndependent ℚ u :=
    LinearIndependent.of_comp (integralClosure ℚ ℂ).val.toLinearMap hi
  exact (algebraicIndependent_exp u (hu.restrict_scalars' ℕ)).restrictScalars
    (algebraMap ℚ (integralClosure ℚ ℂ)).injective

theorem exp_conjugate_independent {a : ι → ℂ} (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hi : LinearIndependent ℚ (Sum.elim a (conj ∘ a))) :
    AlgebraicIndependent ℚ
      (Sum.elim (Complex.exp ∘ a) (conj ∘ (Complex.exp ∘ a))) := by
  have hal : ∀ j, IsAlgebraic ℚ (Sum.elim a (conj ∘ a) j) := by
    rintro (i|i)
    · exact ha i
    · exact (ha i).algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom
  convert exp_independent hal hi using 1
  funext j
  cases j <;> simp [Complex.exp_conj]

theorem exp_disjoint_support {a : ι → ℂ} (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hi : LinearIndependent ℚ (Sum.elim a (conj ∘ a))) :
    let S := Set.range (Complex.exp ∘ a)
    (matroid ℚ ℂ).Indep (S ∪ conj '' S) ∧ S ∩ conj '' S = ∅ := by
  have h := exp_conjugate_independent ha hi
  dsimp only
  constructor
  · rw [← Set.range_comp,← Set.Sum.elim_range]
    exact matroid_indep_iff.mpr h.coe_range
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨⟨i,rfl⟩,_,⟨j,rfl⟩,he⟩
    have heq : (Sum.inr j : ι ⊕ ι) = Sum.inl i := h.injective he
    cases heq

theorem nonzero_graph_not_algebraic {z : ℂ} (hz : z ≠ 0)
    (ha : IsAlgebraic ℚ z) : Transcendental ℚ (Complex.exp z) := by
  have hl : LinearIndependent ℚ (fun _ : Unit => z) :=
    linearIndependent_unique_iff.mpr hz
  exact (exp_independent (fun _ => ha) hl).transcendental ()

end FormalDerivativeSchanuel.GraphHermitian
