import FormalDerivativeSzpiro.MarkedMinorCost

/-! The cost of the auxiliary rows is paid once per independent row,
not once per output. Local replacements need only agree modulo those rows. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Matrix Finset
open scoped Classical WithZero

variable {K R B W I : Type*} [Field K] [NumberField K]

theorem minor_place_sum (g : I → AbsoluteValue K ℝ → ℝ) (hg : ∀ i, finiteTerms (g i))
    (s : Finset I) :
    finiteTerms (fun v => ∑ i ∈ s, g i v) ∧
      placeSum (fun v => ∑ i ∈ s, g i v) = ∑ i ∈ s, placeSum (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [finiteTerms,placeSum,Function.HasFiniteSupport,Function.support]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact ⟨(hg i).add ih.1,(sum_add (hg i) ih.1).trans (congrArg _ ih.2)⟩

variable [Fintype R] [Fintype B]

theorem minor_switch_price (D : R → W → K) (P : B → W → K) (σ : R ⊕ B → W)
    (hd : (jointMinor D P σ).det ≠ 0)
    (g : R → AbsoluteValue K ℝ → ℝ) (hg : ∀ r, finiteTerms (g r))
    (hD : ∀ r (v : AbsoluteValue K ℝ) i, v (D r i) ≤ Real.exp (g r v))
    (f : B → AbsoluteValue K ℝ → ℝ) (hf : ∀ b, finiteTerms (f b))
    (hQ : ∀ v : AbsoluteValue K ℝ, ∃ Q : B → W → K,
      (∀ b, ∃ c : R → K, ∀ i, Q b i - P b i = ∑ r, c r * D r i) ∧
      ∀ b i, v (Q b i) ≤ Real.exp (f b v)) :
    -(∑ b, placeSum (f b)) ≤ (∑ r, placeSum (g r)) +
      (totalWeight K : ℝ) * Real.log (Fintype.card (Equiv.Perm (R ⊕ B))) := by
  have hs := minor_place_sum (Sum.elim g f) (by
    rintro (r|b)
    · exact hg r
    · exact hf b) univ
  have h := minor_expansion_cost hd (Sum.elim g f) hs.1 (by
    intro v
    obtain ⟨Q,he,hq⟩ := hQ v
    refine ⟨jointMinor D Q σ,minor_switch D P Q σ he,?_⟩
    rintro (r|b) j
    · exact hD r v (σ j)
    · exact hq b (σ j))
  rw [hs.2,Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl,Sum.elim_inr] at h
  linarith only [h]

end FormalDerivative.Szpiro.FieldProfile.Line
