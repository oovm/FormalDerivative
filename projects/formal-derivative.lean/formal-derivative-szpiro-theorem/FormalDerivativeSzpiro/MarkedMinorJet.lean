import FormalDerivativeSzpiro.MarkedMinorHeight
import FormalDerivativeSzpiro.MarkedPointTest
import FormalDerivativeSzpiro.MarkedPointReader

/-! Regard a mixed Hasse test as a vector in the dual coefficient
table. Its pairing with a bounded row is the original mixed reading. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial Finset
open scoped Classical

variable {K V I : Type*} [Field K] [Finite V] [Fintype I] {D m : ℕ}

abbrev MinorSlots (V I : Type*) [Finite V] (D : ℕ) := I × ↥(pointIndices V D)

noncomputable def minorJet (D : ℕ) (z : V → K) (u : I → K) (k : V →₀ ℕ)
    (r : MinorSlots V I D) : K := u r.1 * pointTest z k r.2.val

noncomputable def minorRead (D : ℕ) (P : I → MvPolynomial V K) :
    (MinorSlots V I D → K) →ₗ[K] K where
  toFun v := ∑ r, v r * pointTable D P r
  map_add' x y := by simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum,RingHom.id_apply]

theorem minor_jet_pair {P : I → MvPolynomial V K}
    (hP : ∀ i, ∀ b ∈ (P i).support, b.degree < D)
    (z : V → K) (u : I → K) (k : V →₀ ℕ) :
    minorRead D P (minorJet D z u k) = (pointTranslate z (∑ i, C (u i) * P i)).coeff k := by
  change (∑ r, minorJet D z u k r * pointTable D P r) = _
  rw [Fintype.sum_prod_type,map_sum,coeff_sum]
  refine sum_congr rfl fun i _ => ?_
  have he := point_expand_read (RingHom.id K) z k (fun b : ↥(pointIndices V D) =>
    (P i).coeff b.val)
  rw [point_table_expand (hP i)] at he
  rw [map_mul,show pointTranslate z (C (u i)) = C (u i) by
    rw [pointTranslate,eval₂Hom_C],coeff_C_mul]
  change _ = u i * (pointTranslate ((RingHom.id K) ∘ z) (P i)).coeff k
  rw [he,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [minorJet,pointTable,RingHom.id_apply]
  ring

theorem minor_jet_zero {P : I → MvPolynomial V K}
    (hP : ∀ i, ∀ b ∈ (P i).support, b.degree < D)
    {z : V → K} {u : I → K} {k : V →₀ ℕ} (hk : k.degree < m)
    (h : (∑ i, C (u i) * P i) ∈ (RingHom.ker (eval z)) ^ m) :
    minorRead D P (minorJet D z u k) = 0 := by
  rw [minor_jet_pair hP]
  exact notMem_support_iff.mp (fun hm => hk.not_ge (point_ideal_order h _ hm))

end FormalDerivative.Szpiro.FieldProfile.Line
