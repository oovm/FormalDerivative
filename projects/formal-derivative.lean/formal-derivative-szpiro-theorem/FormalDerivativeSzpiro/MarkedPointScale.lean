import FormalDerivativeSzpiro.MarkedPointBudget

/-! Fix an explicit radius split. One half is available for the
translated loss, one quarter for contact, and the rest for remainders. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Filter

noncomputable def pointRatio (S : ℝ) : ℕ := ⌈4*S^5⌉₊ + 1

theorem point_power_budget (r : ℕ) {S : ℝ} (hS : 1 ≤ S) :
    ∀ᶠ T : ℕ in atTop, pointBudget r (pointRatio S) T ⌊S^2*T⌋₊ ⌊(1/S^3/4)*T⌋₊
      (S^2) (1/S^3) (1/S^3/2) := by
  have hs : 0 < S := lt_of_lt_of_le zero_lt_one hS
  apply point_scale_budget r ⌈4*S^5⌉₊ (by positivity) (by positivity)
  · calc
      S^2 = (4*S^5) * (1/S^3/4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  · linarith only [show 0 < 1/S^3 by positivity]

theorem point_power_ratio {S : ℝ} (hS : 1 ≤ S) :
    Real.log (pointRatio S) ≤ 5*S^5 := by
  have hs : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hr : 0 < (pointRatio S : ℝ) := by unfold pointRatio; positivity
  have hl := Real.log_le_sub_one_of_pos hr
  unfold pointRatio at hl ⊢
  rw [Nat.cast_add,Nat.cast_one] at hl ⊢
  have he := Nat.ceil_lt_add_one (show 0 ≤ 4*S^5 by positivity)
  linarith only [hl,he,one_le_pow₀ (n := 5) hS]

end FormalDerivative.Szpiro.FieldProfile.Line
