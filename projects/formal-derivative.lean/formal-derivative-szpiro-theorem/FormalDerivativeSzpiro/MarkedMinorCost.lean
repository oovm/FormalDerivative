import FormalDerivativeSzpiro.MarkedMinorSwitch
import FormalDerivativeSzpiro.MarkedOutput

/-! Use the same nonzero determinant at all places. Every term in the
expansion contains one entry from each row, including every output. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Matrix
open scoped Classical WithZero

variable {K I : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I]

theorem minor_expansion_cost {w : K} (hw : w ≠ 0)
    (g : I → AbsoluteValue K ℝ → ℝ)
    (hg : finiteTerms (fun v => ∑ i, g i v))
    (h : ∀ v : AbsoluteValue K ℝ, ∃ M : Matrix I I K, M.det = w ∧
      ∀ i j, v (M i j) ≤ Real.exp (g i v)) :
    0 ≤ placeSum (fun v => ∑ i, g i v) +
      (totalWeight K : ℝ) * Real.log (Fintype.card (Equiv.Perm I)) := by
  apply expansion_cost (ι := Equiv.Perm I) hw hg
  intro v
  obtain ⟨M,hM,hbound⟩ := h v
  refine ⟨fun σ => Equiv.Perm.sign σ • ∏ i, M (σ i) i,(det_apply M).symm.trans hM,?_⟩
  intro σ
  have he : v (Equiv.Perm.sign σ • ∏ i, M (σ i) i) = ∏ i, v (M (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hh|hh <;>
      simp [hh,Units.smul_def,map_prod]
  rw [he,Real.exp_sum]
  refine (Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hbound (σ i) i)).trans_eq ?_
  exact Equiv.prod_comp σ (fun i => Real.exp (g i v))

end FormalDerivative.Szpiro.FieldProfile.Line
