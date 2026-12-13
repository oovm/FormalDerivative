import FormalDerivativeSzpiro.MarkedPointReader

/-! Translating a local monomial back to its centre gives the diagonal
entry of the table. Different indices of the same degree do not mix. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial Finset
open scoped Classical

variable {V K I : Type*} [Field K] [Fintype I] {d m D : ℕ}

noncomputable def pointFactor (z : V → K) (b : V →₀ ℕ) : MvPolynomial V K :=
  pointTranslate (-z) (monomial b 1)

theorem point_factor_degree {P : MvPolynomial V K} (hP : slotCap (fun _ => 1) d P)
    (z : V → K) {b : V →₀ ℕ} (hb : b.degree < m) :
    ∀ a ∈ (pointFactor z b * P).support, a.degree < d+m := by
  have h : slotCap (fun _ => 1) b.degree (monomial b (1 : K)) := by
    intro c hc
    have he : b = c := by simpa using hc
    simp [he,slotCost,Finsupp.degree_apply]
  intro a ha
  have he := ((point_translate_cap (-z) h).mul hP) a ha
  simp only [slotCost,one_mul,← Finsupp.degree_apply] at he
  omega

theorem point_reader_factor [Finite V] (P : I → MvPolynomial V K) (z : V → K)
    (v : I → K) (a b : V →₀ ℕ) (hab : a.degree ≤ b.degree)
    (hP : ∀ i, ∀ r ∈ (pointFactor z b * P i).support, r.degree < D) :
    pointReader D z v a (pointTable D (fun i => pointFactor z b * P i)) =
      if a = b then ∑ i, v i * eval z (P i) else 0 := by
  rw [point_reader_eval hP]
  simp_rw [mul_left_comm (C (v _)) (pointFactor z b)]
  rw [← mul_sum,map_mul,pointFactor,point_translate_cancel,coeff_monomial_mul']
  by_cases h : a = b
  · subst b
    rw [ite_eq_left le_rfl,ite_eq_left rfl,tsub_self,one_mul,point_translate_value]
    simp only [map_sum,map_mul,eval_C]
  · have hne : ¬ b ≤ a := fun e => hab.not_gt
      (Finsupp.degree_strictMono (lt_of_le_of_ne e (Ne.symm h)))
    rw [ite_eq_right hne,ite_eq_right h]

end FormalDerivative.Szpiro.FieldProfile.Line
