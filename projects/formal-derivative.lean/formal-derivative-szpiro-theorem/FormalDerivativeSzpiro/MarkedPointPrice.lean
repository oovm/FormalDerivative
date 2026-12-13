import FormalDerivativeSzpiro.MarkedPointHeight
import FormalDerivativeSzpiro.MarkedPointReader

/-! The same original coefficient table pays for a common nonzero
mixed reading, although the preferred column may vary with the place. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial NumberField Height
open scoped Classical WithZero

variable {K V I A : Type*} [Field K] [NumberField K] [Finite V] [Fintype I] [Nonempty I]
variable {d : ℕ} {E : ℝ}

theorem point_read_price {P : I → MvPolynomial V K} (hP : ∀ i, slotCap (fun _ => 1) d (P i))
    {z : V → 𝓞 K} (hE : 0 ≤ E) (hnode : ∀ (v : InfinitePlace K) i, v (z i : K) ≤ Real.exp E)
    (k : V →₀ ℕ) (u : A → I → K) {w : K} (hw : w ≠ 0)
    (he : ∀ a, (pointTranslate (fun i => (z i : K)) (∑ i, C (u a i) * P i)).coeff k = w)
    {f : AbsoluteValue K ℝ → ℝ} (hf : finiteTerms f)
    (hu : ∀ v, ∃ a, ∀ i, v (u a i) ≤ Real.exp (f v)) :
    -placeSum f ≤ logHeight (pointTable (d+1) P) +
      (totalWeight K : ℝ) * (d * (Real.log 2 + E)) +
      (totalWeight K : ℝ) * Real.log (Fintype.card I * ((pointIndices V (d+1)).card : ℝ)) := by
  haveI : Nonempty ↥(pointIndices V (d+1)) :=
    ⟨⟨0,(point_index_mem _).mpr (by simp)⟩⟩
  let Z := fun i => (z i : K)
  have read (a : A) : ∑ j : I × ↥(pointIndices V (d+1)),
      pointTable (d+1) P j * pointWeights d Z k j.2 * u a j.1 = w := by
    rw [← he a,Fintype.sum_prod_type,map_sum,coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : pointExpand (d+1) (fun b => (P i).coeff b.val) = P i := by
      refine point_table_expand (P := P i) (D := d+1) ?_
      intro b hb
      apply Nat.lt_succ_of_le
      simpa only [slotCost,one_mul,Finsupp.degree_apply] using hP i b hb
    have h := point_expand_read (RingHom.id K) Z k (fun b : ↥(pointIndices V (d+1)) =>
      (P i).coeff b.val)
    rw [hc] at h
    rw [map_mul,show pointTranslate (fun i => (z i : K)) (C (u a i)) = C (u a i) by
      rw [pointTranslate,eval₂Hom_C],coeff_C_mul,mul_comm]
    change (∑ b : ↥(pointIndices V (d+1)),
      (P i).coeff b.val * pointTest Z k b.val * u a i) = _
    rw [← Finset.sum_mul]
    exact congrArg (fun x => x * u a i) h.symm
  obtain ⟨a,_⟩ := hu (Classical.arbitrary (InfinitePlace K)).val
  have hA : pointTable (d+1) P ≠ 0 := by
    intro ha
    have h := read a
    simp only [ha,Pi.zero_apply,zero_mul,Finset.sum_const_zero] at h
    exact hw h.symm
  have hB : pointWeights d Z k ≠ 0 := by
    intro hb
    have h := read a
    simp only [hb,Pi.zero_apply,mul_zero,zero_mul,Finset.sum_const_zero] at h
    exact hw h.symm
  have hc := row_peak_terms (pointTable (d+1) P)
  have hz := row_peak_terms (pointWeights d Z k)
  have hcz : finiteTerms (fun v => rowPeak (pointTable (d+1) P) v + rowPeak (pointWeights d Z k) v) :=
    hc.add hz
  have hsum : finiteTerms (fun v =>
      rowPeak (pointTable (d+1) P) v + rowPeak (pointWeights d Z k) v + f v) := hcz.add hf
  have h := expansion_cost (ι := I × ↥(pointIndices V (d+1))) hw hsum (by
    intro v
    obtain ⟨b,hb⟩ := hu v
    refine ⟨fun i => pointTable (d+1) P i * pointWeights d Z k i.2 * u b i.1,read b,?_⟩
    intro i
    rw [map_mul,map_mul,Real.exp_add,Real.exp_add]
    exact mul_le_mul (mul_le_mul (row_peak_bound hA v i) (row_peak_bound hB v i.2)
      (v.nonneg _) (Real.exp_pos _).le) (hb i.1) (v.nonneg _) (by positivity))
  rw [sum_add hcz hf,sum_add hc hz,sum_row_peak hA,sum_row_peak hB,
    Fintype.card_prod,Fintype.card_coe,Nat.cast_mul] at h
  linarith only [h,point_test_height d k hE hnode hB]

end FormalDerivative.Szpiro.FieldProfile.Line
