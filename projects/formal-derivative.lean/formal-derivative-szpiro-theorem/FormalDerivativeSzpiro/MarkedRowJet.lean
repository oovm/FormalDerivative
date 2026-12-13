import FormalDerivativeSzpiro.MarkedRowCost

/-! A nonzero common Hasse coefficient uses the same original row
array, even when the ordinary value at the node vanishes. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField Height
open scoped Classical WithZero

variable {K I A : Type*} [Field K] [NumberField K] [Fintype I] [Nonempty I] {d : ℕ}

noncomputable def rowTest (d k : ℕ) (z : K) (j : Fin (d+1)) : K :=
  eval z (hasseDeriv k ((X : K[X]) ^ j.val))

theorem row_jet_price {P : I → K[X]} (hP : ∀ i, (P i).natDegree ≤ d)
    (z : K) (k : ℕ) (u : A → I → K) {w : K} (hw : w ≠ 0)
    (he : ∀ a, ∑ i, u a i * eval z (hasseDeriv k (P i)) = w)
    {f : AbsoluteValue K ℝ → ℝ} (hf : finiteTerms f)
    (hu : ∀ v, ∃ a, ∀ i, v (u a i) ≤ Real.exp (f v)) :
    -placeSum f ≤ logHeight (rowCoeffs d P) + logHeight (rowTest d k z) +
      (totalWeight K : ℝ) * Real.log (Fintype.card I * ((d:ℝ)+1)) := by
  have read (a : A) : ∑ j : I × Fin (d+1),
      rowCoeffs d P j * rowTest d k z j.2 * u a j.1 = w := by
    rw [← he a,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := jet_poly_read (fun j : Fin (d+1) => (P i).coeff j.val) z k
    rw [jet_poly_coeff (hP i)] at h
    rw [h,mul_comm,Finset.sum_mul]
    rfl
  obtain ⟨a,_⟩ := hu (Classical.arbitrary (InfinitePlace K)).val
  have hA : rowCoeffs d P ≠ 0 := by
    intro ha
    have h := read a
    simp only [ha,Pi.zero_apply,zero_mul,Finset.sum_const_zero] at h
    exact hw h.symm
  have hB : rowTest d k z ≠ 0 := by
    intro hb
    have h := read a
    simp only [hb,Pi.zero_apply,mul_zero,zero_mul,Finset.sum_const_zero] at h
    exact hw h.symm
  have hc := row_peak_terms (rowCoeffs d P)
  have hz := row_peak_terms (rowTest d k z)
  have hcz : finiteTerms (fun v => rowPeak (rowCoeffs d P) v + rowPeak (rowTest d k z) v) :=
    hc.add hz
  have hsum : finiteTerms (fun v =>
      rowPeak (rowCoeffs d P) v + rowPeak (rowTest d k z) v + f v) := hcz.add hf
  have h := expansion_cost (ι := I × Fin (d+1)) hw hsum (by
    intro v
    obtain ⟨b,hb⟩ := hu v
    refine ⟨fun i => rowCoeffs d P i * rowTest d k z i.2 * u b i.1,read b,?_⟩
    intro i
    rw [map_mul,map_mul,Real.exp_add,Real.exp_add]
    exact mul_le_mul (mul_le_mul (row_peak_bound hA v i) (row_peak_bound hB v i.2)
      (v.nonneg _) (Real.exp_pos _).le) (hb i.1) (v.nonneg _) (by positivity))
  rw [sum_add hcz hf,sum_add hc hz,sum_row_peak hA,sum_row_peak hB,
    Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  linarith only [h]

end FormalDerivative.Szpiro.FieldProfile.Line
