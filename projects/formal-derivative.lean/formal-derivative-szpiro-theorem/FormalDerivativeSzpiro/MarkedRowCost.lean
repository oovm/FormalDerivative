import FormalDerivativeSzpiro.MarkedRowRead

/-! Charge the whole row, not a separately chosen local lift of the
output. Only the archimedean places pay for the number of coefficients. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField Height
open scoped Classical WithZero

variable {K I A : Type*} [Field K] [NumberField K] [Fintype I] [Nonempty I] {d : ℕ}

theorem row_output_price {P : I → K[X]} (hP : ∀ i, (P i).natDegree ≤ d)
    (z : K) (u : A → I → K) {w : K} (hw : w ≠ 0)
    (he : ∀ a, ∑ i, u a i * eval z (P i) = w)
    {f : AbsoluteValue K ℝ → ℝ} (hf : finiteTerms f)
    (hu : ∀ v, ∃ a, ∀ i, v (u a i) ≤ Real.exp (f v)) :
    -placeSum f ≤ logHeight (rowCoeffs d P) + d * logHeight₁ z +
      (totalWeight K : ℝ) * Real.log (Fintype.card I * ((d:ℝ)+1)) := by
  have hA : rowCoeffs d P ≠ 0 := by
    intro ha
    obtain ⟨a,_⟩ := hu (Classical.arbitrary (InfinitePlace K)).val
    have hz := (row_coeff_read hP z (u a)).trans (he a)
    simp only [ha,Pi.zero_apply,zero_mul,Finset.sum_const_zero] at hz
    exact hw hz.symm
  have hz : finiteTerms (fun v : AbsoluteValue K ℝ => Real.posLog (v (z^d))) := by
    by_cases h : z^d = 0
    · simp [finiteTerms,h,Real.posLog,Function.HasFiniteSupport,Function.support]
    · exact positive_terms h
  have hc := row_peak_terms (rowCoeffs d P)
  have hcz : finiteTerms (fun v => rowPeak (rowCoeffs d P) v + Real.posLog (v (z^d))) :=
    hc.add hz
  have hsum : finiteTerms (fun v =>
      rowPeak (rowCoeffs d P) v + Real.posLog (v (z^d)) + f v) := hcz.add hf
  have h := expansion_cost (ι := I × Fin (d+1)) hw hsum (by
    intro v
    obtain ⟨a,ha⟩ := hu v
    refine ⟨fun i => rowCoeffs d P i * z^i.2.val * u a i.1,
      (row_coeff_read hP z (u a)).trans (he a),?_⟩
    intro i
    rw [map_mul,map_mul,Real.exp_add,Real.exp_add]
    exact mul_le_mul (mul_le_mul (row_peak_bound hA v i) (row_power_bound v z i.2)
      (v.nonneg _) (Real.exp_pos _).le) (ha i.1) (v.nonneg _) (by positivity))
  rw [sum_add hcz hf,sum_add hc hz,sum_row_peak hA,sum_positive,logHeight₁_pow,
    Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  linarith only [h]

end FormalDerivative.Szpiro.FieldProfile.Line
