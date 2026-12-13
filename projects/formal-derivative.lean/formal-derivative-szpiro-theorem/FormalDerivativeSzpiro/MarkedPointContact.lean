import FormalDerivativeSzpiro.MarkedPointCenter

/-! The splitting is centred at z but preserves a prescribed order
at every test point t, with one remainder allowance per variable. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial Finset
open scoped Classical

variable {V : Type*} [Fintype V] {p s m M : ℕ} [Fact p.Prime]

theorem point_center_contact (z : V → ZMod p) (hq : 0 < p^s) {t : V → ZMod p}
    {P : MvPolynomial V (ZMod p)}
    (hM : p^s * m + Fintype.card V * (p^s-1) < M)
    (hP : P ∈ (RingHom.ker (eval t)) ^ M) :
    pointCenter z hq P ∈ (RingHom.ker (eval t)) ^ (m+1) := by
  let F := pointTranslate t P
  have he : P = pointTranslate (-t) F := by
    simpa only [neg_neg] using (point_translate_cancel (-t) P).symm
  rw [he,F.as_sum,map_sum,map_sum]
  apply Ideal.sum_mem
  intro a ha
  obtain ⟨b,c,hbc,hb,_⟩ := point_index_division hq a
    (hM.trans_le (point_ideal_order hP a ha))
  have hd : pointTranslate (-t) (monomial b 1) ∈ (RingHom.ker (eval t)) ^ (m+1) := by
    rw [point_order_iff,point_translate_cancel]
    intro i hi
    have hi' := mem_singleton.mp (support_monomial_subset hi)
    rw [hi']
    exact hb
  have hmul : monomial a (F.coeff a) =
      (monomial b (1 : ZMod p))^(p^s) * monomial c (F.coeff a) := by
    rw [monomial_pow,one_pow,monomial_mul_monomial,one_mul,← hbc]
  rw [hmul,map_mul,map_pow,point_center_frobenius]
  exact Ideal.mul_mem_right _ _ hd

end FormalDerivative.Szpiro.FieldProfile.Line
