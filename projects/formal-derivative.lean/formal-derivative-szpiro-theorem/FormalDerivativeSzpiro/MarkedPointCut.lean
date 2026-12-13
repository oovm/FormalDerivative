import FormalDerivativeSzpiro.MarkedPointLocal

/-! Read the simultaneous multiples of q, with a common choice of
residue in every coordinate. This operation is linear over the field. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial
open scoped Classical

variable {V K : Type*} [Field K] {q D d : ℕ}

private theorem index_injective (hq : 0 < q) :
    Function.Injective (fun a : V →₀ ℕ => q • a) := by
  intro a b h
  ext i
  have he := DFunLike.congr_fun h i
  simp only [Finsupp.smul_apply,smul_eq_mul] at he
  exact Nat.eq_of_mul_eq_mul_left hq he

private noncomputable def pointExtract (hq : 0 < q) (P : MvPolynomial V K) :
    MvPolynomial V K :=
  .ofCoeff (Finsupp.comapDomain (fun a => q • a) P.coeff (index_injective hq).injOn)

noncomputable def pointCut (hq : 0 < q) : MvPolynomial V K →ₗ[K] MvPolynomial V K where
  toFun := pointExtract hq
  map_add' F G := by
    ext a
    change (F+G).coeff (q • a) = _
    simp [pointExtract,Finsupp.comapDomain_apply]
  map_smul' c F := by
    ext a
    change (c • F).coeff (q • a) = _
    simp [pointExtract,Finsupp.comapDomain_apply]

theorem point_cut_coeff (hq : 0 < q) (P : MvPolynomial V K) (a : V →₀ ℕ) :
    (pointCut hq P).coeff a = P.coeff (q • a) := rfl

theorem point_cut_degree (hq : 0 < q) {P : MvPolynomial V K}
    (hd : D < (d+1)*q) (hP : slotCap (fun _ => 1) D P) :
    slotCap (fun _ => 1) d (pointCut hq P) := by
  intro a ha
  have h := hP (q • a) (mem_support_iff.mpr (by
    rw [← point_cut_coeff hq]
    exact mem_support_iff.mp ha))
  simp only [slotCost,one_mul,← Finsupp.degree_apply,map_nsmul,smul_eq_mul] at h ⊢
  have hh := h.trans_lt hd
  rw [Nat.mul_comm (d+1)] at hh
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_left hh (Nat.zero_le _))

end FormalDerivative.Szpiro.FieldProfile.Line
