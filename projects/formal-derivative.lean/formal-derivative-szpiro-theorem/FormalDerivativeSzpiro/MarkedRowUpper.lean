import FormalDerivativeSzpiro.MarkedRowPeak

/-! A single projective vector can be bounded using different majorants
at finite and infinite places. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K I : Type*} [Field K] [NumberField K] [Fintype I] [Nonempty I]

theorem row_peak_upper {A : I → K} (hA : A ≠ 0) {f : AbsoluteValue K ℝ → ℝ}
    (hf : finiteTerms f) (L : ℝ)
    (ha : ∀ v : InfinitePlace K, ∀ i, v (A i) ≤ Real.exp (f v.val + L))
    (hp : ∀ P : Place K, ∀ i, FinitePlace.mk P (A i) ≤ Real.exp (f (FinitePlace.mk P).val)) :
    logHeight A ≤ placeSum f + (totalWeight K : ℝ) * L := by
  have bound (v : AbsoluteValue K ℝ) (r : ℝ) (h : ∀ i, v (A i) ≤ Real.exp r) :
      rowPeak A v ≤ r := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hA
    have hpos := (v.pos hi).trans_le (le_ciSup (Finite.bddAbove_range (fun j => v (A j))) i)
    exact (Real.log_le_iff_le_exp hpos).mpr (ciSup_le h)
  have hfin := finsum_le_finsum (row_peak_terms A) hf fun P =>
    bound (FinitePlace.mk P).val _ (hp P)
  have harch := Finset.sum_le_sum (s := Finset.univ) fun (v : InfinitePlace K) _ =>
    mul_le_mul_of_nonneg_left (bound v.val _ (ha v)) (Nat.cast_nonneg v.mult : (0:ℝ) ≤ v.mult)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at harch
  rw [← sum_row_peak hA,totalWeight_eq_sum_mult,Nat.cast_sum]
  unfold placeSum
  linarith only [harch,hfin]

end FormalDerivative.Szpiro.FieldProfile.Line
