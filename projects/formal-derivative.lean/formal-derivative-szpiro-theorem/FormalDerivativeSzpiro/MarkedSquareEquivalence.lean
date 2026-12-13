import FormalDerivativeSzpiro.MarkedSquareDescent

/-! The square restriction is sufficient for all margins, and necessary
at the original margin. It does not give the missing arithmetic upper bound. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 950000

variable {K : Type*} [Field K] [NumberField K]

theorem chart_height_upper (t : K) (i : Fin 3) :
    logHeight₁ (chart t i) ≤ logHeight (affine t) := by
  have pair (j k : Fin 3) : logHeight₁ (affine t j / affine t k) ≤ logHeight (affine t) := by
    rw [logHeight₁_div_eq_logHeight]
    have h : ![affine t j,affine t k] = affine t ∘ ![j,k] := by
      funext r
      fin_cases r <;> rfl
    rw [h]
    exact logHeight_comp_le _ _
  fin_cases i
  · have h := pair 1 2
    change logHeight₁ (-(t+1)/1) ≤ _ at h
    rw [div_one,logHeight₁_neg] at h
    exact h
  · simpa [affine,chart] using pair 2 0
  · have h := pair 0 1
    change logHeight₁ (t / -(t+1)) ≤ _ at h
    rw [div_neg,logHeight₁_neg] at h
    exact h

theorem squareBudget_of_switch {ε : ℝ} (h : SwitchBound K ε) :
    ∃ C, squareBudget K ε C := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun t ht hs _ => ?_⟩
  obtain ⟨r,s,he⟩ := (score_joint ht hs).1
  have hb := hC t ht hs r s
  rw [he,← logHeight_smul_eq_logHeight (jac t) (mul_ne_zero ht hs),← scale_jac ht hs] at hb
  have hr := chartRad_sum ht hs
  have hi (i : Fin 3) : repeatMass (chart t i) + chartRad (chart t i) ≤
      logHeight (affine t) := by
    rw [repeat_eq (regular ht hs i).1,sub_add_cancel]
    exact chart_height_upper t i
  rw [Fin.sum_univ_three] at hr ⊢
  linarith only [hr,hb,hi 0,hi 1,hi 2]

theorem squareBudget_iff_switch :
    (∀ ε : ℝ, 0 < ε → ε < 1/4 → ∃ C, squareBudget K ε C) ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 → SwitchBound K δ := by
  constructor
  · intro h δ hd hu
    obtain ⟨C,hC⟩ := h (δ/4) (by linarith) (by linarith)
    exact squareBudget_switch hd.le hu.le hC
  · intro h ε he hu
    exact squareBudget_of_switch (h ε he (by linarith))

end FormalDerivative.Szpiro.FieldProfile.Line
