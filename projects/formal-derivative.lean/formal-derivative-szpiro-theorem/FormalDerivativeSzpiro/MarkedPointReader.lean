import FormalDerivativeSzpiro.MarkedPointTable
import FormalDerivativeSzpiro.MarkedRowTriangular

/-! A single Hasse coefficient of a row pairing is a linear functional
on the coefficient table before translation. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial Finset
open scoped Classical

variable {I V K : Type*} [Field K] [Fintype I] [Finite V] {D m : ℕ}

noncomputable def pointTable (D : ℕ) (P : I → MvPolynomial V K)
    (r : I × ↥(pointIndices V D)) : K := (P r.1).coeff r.2.val

noncomputable def pointReader (D : ℕ) (z : V → K) (v : I → K) (a : V →₀ ℕ) :
    (I × ↥(pointIndices V D) → K) →ₗ[K] K where
  toFun A := (pointTranslate z (∑ i, C (v i) *
    pointExpand D (fun b => A (i,b)))).coeff a
  map_add' A B := by
    simp only [Pi.add_apply,pointExpand,map_add,sum_add_distrib,mul_add]
    simp
  map_smul' c A := by
    have he (i : I) : pointExpand D (fun b => (c • A) (i,b)) =
        C c * pointExpand D (fun b => A (i,b)) := by
      simp only [pointExpand,Pi.smul_apply,smul_eq_mul,mul_sum,C_mul_monomial]
    simp only [he,RingHom.id_apply,smul_eq_mul]
    simp_rw [mul_left_comm (C (v _)) (C c)]
    rw [← mul_sum,map_mul,pointTranslate,eval₂Hom_C,coeff_C_mul]

theorem point_reader_eval {P : I → MvPolynomial V K}
    (hP : ∀ i, ∀ a ∈ (P i).support, a.degree < D) (z : V → K) (v : I → K) (a : V →₀ ℕ) :
    pointReader D z v a (pointTable D P) =
      (pointTranslate z (∑ i, C (v i) * P i)).coeff a := by
  simp only [pointReader,LinearMap.coe_mk,AddHom.coe_mk,pointTable,
    point_table_expand (hP _)]

theorem point_reader_zero {P : I → MvPolynomial V K}
    (hP : ∀ i, ∀ a ∈ (P i).support, a.degree < D)
    {z : V → K} {v : I → K} {a : V →₀ ℕ} (ha : a.degree < m)
    (h : (∑ i, C (v i) * P i) ∈ (RingHom.ker (eval z)) ^ m) :
    pointReader D z v a (pointTable D P) = 0 := by
  rw [point_reader_eval hP]
  exact notMem_support_iff.mp (fun hmem => ha.not_ge (point_ideal_order h a hmem))

end FormalDerivative.Szpiro.FieldProfile.Line
