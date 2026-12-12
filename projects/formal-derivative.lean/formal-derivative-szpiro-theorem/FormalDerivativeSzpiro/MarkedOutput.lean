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

omit [NumberField K] in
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

variable {L R C : Type*}

/-- A local choice may change the entire probe matrix. The decoder G
and one nonzero entry of every decoded matrix must stay fixed. -/
theorem matrix_output_cost (G : Matrix R ι K) (P : L → Matrix ι C K)
    (r : R) (c : C) {w : K} (hw : w ≠ 0) (he : ∀ l, (G * P l) r c = w)
    {f g : AbsoluteValue K ℝ → ℝ} (hf : finiteTerms f) (hg : finiteTerms g)
    (hp : ∀ v, ∃ l, ∀ i, v (P l i c) ≤ Real.exp (f v))
    (hG : ∀ v, ∀ i, v (G r i) ≤ Real.exp (g v)) :
    -placeSum f ≤ placeSum g + (totalWeight K : ℝ) * Real.log (Fintype.card ι) := by
  have hs : finiteTerms (fun v => f v + g v) := hf.add hg
  have h : 0 ≤ placeSum (fun v => f v + g v) +
      (totalWeight K : ℝ) * Real.log (Fintype.card ι) := by
    refine expansion_cost (ι := ι) hw hs fun v => ?_
    obtain ⟨l,hl⟩ := hp v
    refine ⟨fun i => G r i * P l i c, by simpa only [Matrix.mul_apply] using he l, ?_⟩
    intro i
    rw [map_mul,Real.exp_add,mul_comm (Real.exp (f v))]
    exact mul_le_mul (hG v i) (hl i) (v.nonneg _) (Real.exp_pos _).le
  rw [sum_add hf hg] at h
  linarith only [h]

/-- In a selected column supported on one row, no triangle inequality
is needed. No factor depending on the ambient matrix dimensions remains. -/
theorem single_output_cost {f g : AbsoluteValue K ℝ → ℝ}
    (hf : finiteTerms f) (hg : finiteTerms g) {w : K} (hw : w ≠ 0)
    (h : ∀ v, ∃ a b : K, a*b = w ∧ v a ≤ Real.exp (f v) ∧ v b ≤ Real.exp (g v)) :
    -placeSum f ≤ placeSum g := by
  have hs : finiteTerms (fun v => f v + g v) := hf.add hg
  have hh (v : AbsoluteValue K ℝ) : v w ≤ Real.exp (f v + g v) := by
    obtain ⟨a,b,he,ha,hb⟩ := h v
    rw [← he,map_mul,Real.exp_add]
    exact mul_le_mul ha hb (v.nonneg _) (Real.exp_pos _).le
  have hn := output_cost hw hs 0 (fun v => by rw [add_zero]; exact hh v.val)
    (fun P => hh (FinitePlace.mk P).val)
  rw [sum_add hf hg,mul_zero,add_zero] at hn
  linarith only [hn]

end FormalDerivative.Szpiro.FieldProfile.Line
