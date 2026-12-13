import FormalDerivativeSzpiro.MarkedOutput

/-! The placewise maximum uses a single coefficient array. Its sum
is the projective height, so common denominators cost nothing. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K I : Type*} [Field K] [Fintype I] [Nonempty I]

noncomputable def rowPeak (A : I → K) (v : AbsoluteValue K ℝ) : ℝ :=
  Real.log (⨆ i, v (A i))

omit [Nonempty I] in
private theorem row_sup_pos {A : I → K} (hA : A ≠ 0) (v : AbsoluteValue K ℝ) :
    0 < ⨆ i, v (A i) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hA
  exact (v.pos hi).trans_le (le_ciSup (Finite.bddAbove_range (fun j => v (A j))) i)

theorem row_peak_bound {A : I → K} (hA : A ≠ 0) (v : AbsoluteValue K ℝ) (i : I) :
    v (A i) ≤ Real.exp (rowPeak A v) := by
  rw [rowPeak,Real.exp_log (row_sup_pos hA v)]
  exact le_ciSup (Finite.bddAbove_range (fun j => v (A j))) i

variable [NumberField K]

theorem row_peak_terms (A : I → K) : finiteTerms (rowPeak A) := by
  let s := fun i => Function.support (fun P : Place K => Real.log (FinitePlace.mk P (A i)))
  have hs (i : I) : (s i).Finite := by
    by_cases hi : A i = 0
    · simp [s,hi]
    · exact principal_terms hi
  refine (Set.finite_iUnion hs).subset ?_
  intro P hP
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => FinitePlace.mk P (A j)) Finset.univ_nonempty
  have he : (⨆ j, FinitePlace.mk P (A j)) = FinitePlace.mk P (A i) :=
    ciSup_eq_of_forall_le_of_forall_lt_exists_gt
      (fun j => hi j (Finset.mem_univ _)) (fun _ h => ⟨i,h⟩)
  apply Set.mem_iUnion.mpr
  refine ⟨i,?_⟩
  change Real.log (FinitePlace.mk P (A i)) ≠ 0
  rw [← he]
  exact hP

theorem sum_row_peak {A : I → K} (hA : A ≠ 0) : placeSum (rowPeak A) = logHeight A := by
  have hpos := (mulHeight_pos A).ne'
  rw [NumberField.mulHeight_eq hA,mul_ne_zero_iff] at hpos
  rw [logHeight_eq_log_mulHeight,NumberField.mulHeight_eq hA,
    Real.log_mul hpos.1 hpos.2,Real.log_prod,Real.log_finprod,placeSum]
  · congr 1
    · simp only [rowPeak,Real.log_pow]
      rfl
    · let e := (FinitePlace.equivHeightOneSpectrum (K := K)).symm
      exact finsum_eq_of_bijective e e.bijective fun _ => rfl
  · exact fun v => row_sup_pos hA v.val
  · exact fun v _ => pow_ne_zero _ (row_sup_pos hA v.val).ne'

end FormalDerivative.Szpiro.FieldProfile.Line
