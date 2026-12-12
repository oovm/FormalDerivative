import FormalDerivativeSzpiro.MarkedBoxedList

/-! A common nonzero output pays for the local saving. Only the
archimedean places charge the number of summands. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

variable [NumberField K]

theorem output_cost {w : K} (hw : w ≠ 0) {f : AbsoluteValue K ℝ → ℝ}
    (hf : finiteTerms f) (L : ℝ)
    (ha : ∀ v : InfinitePlace K, v w ≤ Real.exp (f v.val + L))
    (hp : ∀ P : Place K, FinitePlace.mk P w ≤ Real.exp (f (FinitePlace.mk P).val)) :
    0 ≤ placeSum f + (totalWeight K : ℝ) * L := by
  have h := sum_principal hw
  have hfin := finsum_le_finsum (principal_terms hw) hf fun P =>
    (Real.log_le_iff_le_exp ((FinitePlace.mk P).val.pos hw)).mpr (hp P)
  have harch := Finset.sum_le_sum (s := Finset.univ) fun (v : InfinitePlace K) _ =>
    mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (v.val.pos hw)).mpr (ha v))
      (Nat.cast_nonneg v.mult : (0:ℝ) ≤ v.mult)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at harch
  rw [totalWeight_eq_sum_mult, Nat.cast_sum]
  unfold placeSum at h ⊢
  linarith only [h,harch,hfin]

variable {ι : Type*}

private theorem arch_sum_bound (v : InfinitePlace K) (a : ι → K)
    {B : ℝ} (ha : ∀ i, v (a i) ≤ B) (s : Finset ι) :
    v (∑ i ∈ s, a i) ≤ s.card * B := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm _ B]
    exact (v.val.add_le _ _).trans (add_le_add (ha i) ih)

private theorem finite_sum_bound (v : NumberField.FinitePlace K) (a : ι → K)
    {B : ℝ} (hB : 0 ≤ B) (ha : ∀ i, v (a i) ≤ B) (s : Finset ι) :
    v (∑ i ∈ s, a i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, map_zero] using hB
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (v.add_le _ _).trans (max_le (ha i) ih)

variable [Fintype ι] [Nonempty ι]

/-- At every place a different expansion is allowed, but all expansions
must sum to the same nonzero element of the original number field. -/
theorem expansion_cost {w : K} (hw : w ≠ 0) {f : AbsoluteValue K ℝ → ℝ}
    (hf : finiteTerms f)
    (hex : ∀ v : AbsoluteValue K ℝ, ∃ a : ι → K,
      (∑ i, a i) = w ∧ ∀ i, v (a i) ≤ Real.exp (f v)) :
    0 ≤ placeSum f + (totalWeight K : ℝ) * Real.log (Fintype.card ι) := by
  apply output_cost hw hf
  · intro v
    obtain ⟨a,he,ha⟩ := hex v.val
    rw [← he, Real.exp_add, Real.exp_log (by positivity : (0:ℝ) < Fintype.card ι), mul_comm]
    exact arch_sum_bound v a ha Finset.univ
  · intro P
    obtain ⟨a,he,ha⟩ := hex (FinitePlace.mk P).val
    rw [← he]
    exact finite_sum_bound (FinitePlace.mk P) a (Real.exp_pos _).le ha Finset.univ

end FormalDerivative.Szpiro.FieldProfile.Line
