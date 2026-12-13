import FormalDerivativeSzpiro.MarkedMinorSeparate
import FormalDerivativeSzpiro.MarkedRowPeak

/-! No height of the separating functionals occurs in the bound. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Matrix
open scoped Classical WithZero

variable {K R B W : Type*} [Field K] [NumberField K] [Fintype R] [Fintype B]
variable [Fintype W] [Nonempty W]

theorem minor_height_price {D : R → W → K} (hi : LinearIndependent K D)
    (P : B → W → K) (rank : B → ℕ) (read : B → (W → K) →ₗ[K] K)
    (hD : ∀ b r, read b (D r) = 0)
    (hone : ∀ b, read b (P b) = 1)
    (hzero : ∀ b c, b ≠ c → rank c ≤ rank b → read b (P c) = 0)
    (f : B → AbsoluteValue K ℝ → ℝ) (hf : ∀ b, finiteTerms (f b))
    (hQ : ∀ (v : AbsoluteValue K ℝ) b, ∃ q : W → K,
      q - P b ∈ Submodule.span K (Set.range D) ∧ ∀ i, v (q i) ≤ Real.exp (f b v)) :
    -(∑ b, placeSum (f b)) ≤ (∑ r, logHeight (D r)) +
      (totalWeight K : ℝ) * Real.log (Fintype.card (Equiv.Perm (R ⊕ B))) := by
  obtain ⟨σ,_,hd⟩ := minor_select D P (minor_separate hi P rank read hD hone hzero)
  have h := minor_switch_price D P σ hd (fun r => rowPeak (D r))
    (fun r => row_peak_terms _) (fun r => row_peak_bound (hi.ne_zero r)) f hf (by
      intro v
      choose Q hspan hbound using hQ v
      refine ⟨Q,?_,hbound⟩
      intro b
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hspan b)
      refine ⟨c,fun i => ?_⟩
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] using
        (congrFun hc i).symm)
  simpa only [sum_row_peak (hi.ne_zero _)] using h

end FormalDerivative.Szpiro.FieldProfile.Line
