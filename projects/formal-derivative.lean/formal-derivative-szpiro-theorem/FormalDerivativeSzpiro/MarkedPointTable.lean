import FormalDerivativeSzpiro.MarkedPointLocal

/-! Exact coefficient tables with a strict total degree cutoff. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial Finset
open scoped Classical

variable {V K : Type*} [Finite V] [Field K] {D : ℕ}

noncomputable def pointIndices (V : Type*) [Finite V] (D : ℕ) : Finset (V →₀ ℕ) :=
  (Finsupp.finite_of_degree_lt (σ := V) D).toFinset

theorem point_index_mem (a : V →₀ ℕ) : a ∈ pointIndices V D ↔ a.degree < D := by
  simp [pointIndices]

noncomputable def pointExpand (D : ℕ) (A : ↥(pointIndices V D) → K) : MvPolynomial V K :=
  ∑ a, monomial a.val (A a)

theorem point_table_expand {P : MvPolynomial V K}
    (hP : ∀ a ∈ P.support, a.degree < D) :
    pointExpand D (fun a => P.coeff a.val) = P := by
  unfold pointExpand
  rw [← Finset.sum_subtype (pointIndices V D) (fun _ => Iff.rfl) (fun a => monomial a (P.coeff a))]
  exact (sum_subset (s₁ := P.support) (s₂ := pointIndices V D)
    (fun a ha => (point_index_mem a).mpr (hP a ha))
    (f := fun a => monomial a (P.coeff a))
    (fun a _ ha => by rw [notMem_support_iff.mp ha,map_zero])).symm.trans P.as_sum.symm

end FormalDerivative.Szpiro.FieldProfile.Line
