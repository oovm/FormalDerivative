import FormalDerivativeSzpiro.MarkedMinorHeight

/-! One test weight per output, with no coefficient cost for the
separating functionals. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero

variable {K R B W X : Type*} [Field K] [NumberField K] [Fintype R] [Fintype B]
variable [Fintype W] [Nonempty W] [Fintype X] [Nonempty X]

theorem minor_weight_price {D : R → W → K} (hi : LinearIndependent K D)
    (P : B → W → K) (rank : B → ℕ) (read : B → (W → K) →ₗ[K] K)
    (hD : ∀ b r, read b (D r) = 0)
    (hone : ∀ b, read b (P b) = 1)
    (hzero : ∀ b c, b ≠ c → rank c ≤ rank b → read b (P c) = 0)
    {f : AbsoluteValue K ℝ → ℝ} (hf : finiteTerms f)
    (weights : B → X → K) (hne : ∀ b, weights b ≠ 0) {U : ℝ}
    (hU : ∀ b, logHeight (weights b) ≤ U)
    (hQ : ∀ (v : AbsoluteValue K ℝ) b, ∃ q : W → K,
      q - P b ∈ Submodule.span K (Set.range D) ∧
      ∀ i, v (q i) ≤ Real.exp (f v + rowPeak (weights b) v)) :
    Fintype.card B * (-placeSum f - U) ≤ (∑ r, logHeight (D r)) +
      (totalWeight K : ℝ) * Real.log (Fintype.card (Equiv.Perm (R ⊕ B))) := by
  let g (b : B) (v : AbsoluteValue K ℝ) := f v + rowPeak (weights b) v
  have hg (b : B) : finiteTerms (g b) := hf.add (row_peak_terms _)
  have h := minor_height_price hi P rank read hD hone hzero g hg hQ
  have hs (b : B) : placeSum (g b) ≤ placeSum f + U := by
    unfold g
    rw [sum_add hf (row_peak_terms _),sum_row_peak (hne b)]
    exact add_le_add le_rfl (hU b)
  have hsum := sum_le_sum (s := univ) (fun b _ => hs b)
  rw [sum_const,card_univ,nsmul_eq_mul] at hsum
  refine le_trans ?_ h
  rw [sub_eq_add_neg,← neg_add,mul_neg]
  exact neg_le_neg hsum

end FormalDerivative.Szpiro.FieldProfile.Line
