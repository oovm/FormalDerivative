import FormalDerivativeSzpiro.MarkedChartPrime

/-! Squaring doubles height but leaves every first layer unchanged. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K] [NumberField K]

theorem repeat_nonneg (x : K) : 0 ≤ repeatMass x := by
  unfold repeatMass
  exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
    (finsum_nonneg fun P => mul_nonneg (by positivity) (weight_nonneg P))

theorem chartRad_square (x : K) : chartRad (x^2) = chartRad x := by
  refine finsum_congr fun P => ?_
  have he : 1 < (P.valuation K x)^2 ↔ 1 < P.valuation K x := by
    constructor
    · intro h
      by_contra! hle
      exact h.not_ge (pow_le_one₀ zero_le hle)
    · exact fun h => one_lt_pow₀ h (by decide)
  simp only [firstLayer,map_pow,he]

theorem repeat_square {x : K} (hx : x ≠ 0) :
    logHeight₁ (x^2) ≤ 2 * repeatMass (x^2) := by
  have h := repeat_nonneg x
  rw [repeat_eq hx] at h
  rw [repeat_eq (pow_ne_zero _ hx),chartRad_square,logHeight₁_pow]
  push_cast
  linarith

theorem square_charts_lower {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0)
    (h : ∀ i, ∃ a : K, chart t i = a^2) (i : Fin 3) :
    logHeight (affine t) - archError K ≤ 2 * repeatMass (chart t i) := by
  obtain ⟨a,ha⟩ := h i
  have hn : a ≠ 0 := by
    intro he
    exact (regular ht hs i).1 (by simp [ha,he])
  apply (chart_height_lower ht hs i).trans
  rw [ha]
  exact repeat_square hn

end FormalDerivative.Szpiro.FieldProfile.Line
