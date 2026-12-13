import FormalDerivativeSzpiro.MarkedAxisColumn

/-! More targets than coefficient slots force a zero rank jump.
Thus the current point need not pay for any new difference row. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K S V : Type*} [Field K] [NumberField K] [Fintype V] {n d m T : ℕ}

theorem axis_prefix_hit (ι : S → V) (hT : 0 < T)
    {δ B : ℝ} {W : Set K} {w : Fin n → K} {x y : Fin n → 𝓞 K}
    (hw : ∀ t, badPoint δ B W (w t)) (hb : ∀ t, boxedPair (w t) (x t) (y t))
    (z : Fin n → V → 𝓞 K) {E : ℝ} (he : 0 ≤ E)
    (hz : ∀ t (v : InfinitePlace K) i, v (z t i : K) ≤ Real.exp E)
    (hn : Fintype.card (MinorSlots V (Fin 2) (d+m+1)) < n)
    (L : Fin n → ℝ) (hl : ∀ t, 0 ≤ L t)
    (hL : ∀ t j, j < t → T * markedHeight (w j) + jetCharge K (d+m) E ≤ L t)
    (hnet :
      let D := Fintype.card (MinorSlots V (Fin 2) (d+m+1))
      let J := Fintype.card (MinorBlock V Unit (m+1))
      ∀ t, D * L t + minorOverhead K (D+J) <
        J * (T * B + δ * (T * markedHeight (w t)) - jetCharge K (d+m) E)) :
    pointPrefixHit ι d m z (fun t => axisColumn (x t) (y t) T) false := by
  let H := fun t => (T:ℝ) * markedHeight (w t)
  have hc (t : Fin n) : 0 ≤ H t + jetCharge K (d+m) E := by
    have h₁ : 0 ≤ markedHeight (w t) := logHeight_nonneg _
    have h₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    unfold H jetCharge
    positivity
  apply prefix_cumulative_hit (E := fun _ => E) (H := H) (L := L) ι hT hw hb z _
    false (fun _ => he) hz (fun t a _ => axis_cost (hw t) (hb t) T a) hL hl hc
    (fun t _ => axis_select (hb t) T)
  intro D J cost net
  have hpos (t : Fin n) : 0 < net t := by
    have h := hnet t
    dsimp only [net,D,J]
    linarith only [h]
  by_cases h : ∃ t, cost t = 0
  · obtain ⟨t,ht⟩ := h
    exact Or.inl ⟨t,ht,hpos t⟩
  right
  push Not at h
  apply lt_of_lt_of_le hn
  calc
    n = ∑ _ : Fin n, (1:ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun t _ =>
      Nat.ceil_pos.mpr (div_pos (hpos t) (lt_of_le_of_ne (hc t) (h t).symm))

end FormalDerivative.Szpiro.FieldProfile.Line
