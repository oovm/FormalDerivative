import FormalDerivativeSzpiro.FermatSix
import FormalDerivativeSzpiro.FactorBudget

/-! Two discriminant classes modulo rational sixth powers. The bounds
are uniform in the model, its prime support and the twisting parameter. -/
namespace FormalDerivative.Szpiro.FermatSix
open WeierstrassCurve

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

theorem positive_j {t : ℚ} (h : E.Δ = 16*t^6) : E.j / 1728 = 4 := by
  have ht : t ≠ 0 := by
    intro he
    exact E.isUnit_Δ.ne_zero (by simp [h,he])
  have he := E.c_relation
  rw [h] at he
  have hm : (E.c₄/(2*t)^2)^3 - (E.c₆/(2*t)^3)^2 = 432 := by
    rw [div_pow,div_pow,← pow_mul,← pow_mul]
    norm_num
    rw [← sub_div,div_eq_iff (by positivity)]
    linear_combination -he
  have hp := positive hm
  rw [div_pow,div_eq_iff (by positivity)] at hp
  rw [j_eq,h]
  field_simp
  linarith

theorem negative_j {t : ℚ} (h : E.Δ = -432*t^6) : E.j = 0 := by
  have ht : t ≠ 0 := by
    intro he
    exact E.isUnit_Δ.ne_zero (by simp [h,he])
  have he := E.c_relation
  rw [h] at he
  have hm : (E.c₄/(6*t)^2)^3 - (E.c₆/(6*t)^3)^2 = -16 := by
    rw [div_pow,div_pow,← pow_mul,← pow_mul]
    norm_num
    rw [← sub_div,div_eq_iff (by positivity)]
    linear_combination -he
  exact E.j_eq_zero ((div_eq_zero_iff.mp (negative hm)).resolve_right (by positivity))

private def four : PrimitiveDifference :=
  ⟨4,3,1,by decide,by decide,by decide,⟨1,-1,by decide⟩,by decide⟩

/-- The only non-special profile left by cubic descent has unit difference. -/
theorem six_bound {t : ℚ} (h : E.Δ = 16*t^6 ∨ E.Δ = -432*t^6)
    {L : ℝ} (hL : 6 ≤ L) :
    totalExcess L E ≤ ∑ᶠ p, exceptionalCost L p := by
  rcases h with h|h
  · have hj : E.j / 1728 = four.z := by
      rw [positive_j E h]
      norm_num [four,PrimitiveDifference.z]
    obtain ⟨D⟩ := four.parts_exist
    have ht : four.excess 6 ≤ 0 := D.six_iff.mpr (show 1 ≤ D.budget from D.budget_pos)
    exact (four.curve_le L hL E hj).trans (add_le_of_nonpos_left
      ((four.excess_antitone hL).trans ht))
  · exact special_excess_bound E (.inl (by rw [negative_j E h,zero_div])) L hL

end FormalDerivative.Szpiro.FermatSix
