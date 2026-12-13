import FormalDerivativeSzpiro.MarkedPointTest

/-! Multiplying by one translated variable adds at most two terms
to any coefficient. The estimate uses total degree, not box degree. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial
open scoped Classical

variable {V K : Type*} [Field K]

theorem point_arch_bound (v : AbsoluteValue K ℝ) {z : V → K} {E : ℝ} (hE : 1 ≤ E)
    (hz : ∀ i, v (z i) ≤ E) (a b : V →₀ ℕ) :
    v (pointTest z a b) ≤ (2*E)^b.degree := by
  have hp : 0 < E := by linarith
  induction hd : b.degree generalizing a b with
  | zero =>
    have he := (Finsupp.degree_eq_zero_iff _).mp hd
    subst b
    rw [pointTest,← MvPolynomial.one_def,map_one,coeff_one,pow_zero]
    split <;> simp
  | succ n ih =>
    have hb : b ≠ 0 := by intro h; simp [h] at hd
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hb
    rw [Finsupp.mem_support_iff] at hi
    have hs : Finsupp.single i 1 ≤ b := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi)
    let c := b - Finsupp.single i 1
    have he : Finsupp.single i 1 + c = b := add_tsub_cancel_of_le hs
    have hc : c.degree = n := by
      rw [← he,map_add,Finsupp.degree_single] at hd
      omega
    have hmul : (monomial b 1 : MvPolynomial V K) = X i * monomial c 1 := by
      rw [X,monomial_mul_monomial,one_mul,he]
    let P := pointTranslate z (monomial c 1)
    have hP (r : V →₀ ℕ) : v (P.coeff r) ≤ (2*E)^n := ih r c hc
    have hX : v ((X i * P).coeff a) ≤ (2*E)^n := by
      rw [coeff_X_mul']
      split
      · exact hP _
      · rw [map_zero]; positivity
    change v ((pointTranslate z (monomial b 1)).coeff a) ≤ _
    rw [hmul,map_mul,show pointTranslate z (X i) = X i + C (z i) by
      rw [pointTranslate,eval₂Hom_X'],add_mul]
    change v (((X i * P) + C (z i) * P).coeff a) ≤ _
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_C_mul]
    apply (v.add_le _ _).trans
    rw [map_mul,pow_succ]
    have h₂ := mul_le_mul (hz i) (hP a) (v.nonneg _) hp.le
    have h₁ := hX.trans (le_mul_of_one_le_left (by positivity) hE)
    linarith only [h₁,h₂]

end FormalDerivative.Szpiro.FieldProfile.Line
