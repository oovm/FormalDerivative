import FormalDerivativeSzpiro.MarkedMinorPrice
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Choose the same set of columns before making any local choices. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Matrix
open scoped Classical

variable {K R B W : Type*} [Field K] [Fintype R] [Fintype B] [Fintype W]

theorem minor_select (D : R → W → K) (P : B → W → K)
    (hi : LinearIndependent K (Sum.elim D P)) :
    ∃ σ : R ⊕ B → W, Function.Injective σ ∧ (jointMinor D P σ).det ≠ 0 := by
  let M : Matrix (R ⊕ B) W K := Matrix.of (Sum.elim D P)
  have hr : M.rank = Fintype.card (R ⊕ B) := LinearIndependent.rank_matrix (M := M) hi
  obtain ⟨J,a,ha,hspan,hcol⟩ := exists_linearIndependent' K M.col
  haveI : Finite J := Finite.of_injective a ha
  letI := Fintype.ofFinite J
  have he : Fintype.card (R ⊕ B) = Fintype.card J := by
    rw [← hr,rank_eq_finrank_span_cols,← hspan,finrank_span_eq_card hcol]
  let e := Fintype.equivOfCardEq he
  refine ⟨a ∘ e,ha.comp e.injective,?_⟩
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_col_iff_isUnit.mp
  exact hcol.comp e e.injective

end FormalDerivative.Szpiro.FieldProfile.Line
