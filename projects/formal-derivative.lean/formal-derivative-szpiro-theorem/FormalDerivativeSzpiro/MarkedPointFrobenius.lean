import FormalDerivativeSzpiro.MarkedPointCut

/-! The simultaneous residue-zero projection is a Frobenius splitting.
No condition is imposed on the remaining factor. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial Finset
open scoped Classical

variable {V K : Type*} [Field K] {q p s : ℕ}

theorem point_cut_monomial (hq : 0 < q) (a : V →₀ ℕ) (c : K) (P : MvPolynomial V K) :
    pointCut hq (monomial (q • a) c * P) = monomial a c * pointCut hq P := by
  ext b
  have hle : q • a ≤ q • b ↔ a ≤ b := by
    constructor
    · intro h i
      have he := h i
      simp only [Finsupp.smul_apply,smul_eq_mul] at he
      exact Nat.le_of_mul_le_mul_left he hq
    · intro h i
      simp only [Finsupp.smul_apply,smul_eq_mul]
      exact Nat.mul_le_mul_left q (h i)
  have hsub : q • b - q • a = q • (b-a) := by
    ext i
    simp only [Finsupp.tsub_apply,Finsupp.smul_apply,smul_eq_mul,Nat.mul_sub]
  simp only [point_cut_coeff,coeff_monomial_mul',hle,hsub]

theorem point_cut_frobenius [Fact p.Prime] (hq : 0 < p^s)
    (F P : MvPolynomial V (ZMod p)) :
    pointCut hq (F^(p^s) * P) = F * pointCut hq P := by
  have aux (a : V →₀ ℕ) (c : ZMod p) :
      pointCut hq ((monomial a c)^(p^s) * P) = monomial a c * pointCut hq P := by
    rw [monomial_pow,ZMod.pow_card_pow,point_cut_monomial]
  conv_lhs => rw [F.as_sum]
  rw [sum_pow_char_pow,sum_mul,map_sum]
  simp_rw [aux]
  rw [← sum_mul,← F.as_sum]

end FormalDerivative.Szpiro.FieldProfile.Line
