import FormalDerivativeSzpiro.MarkedFreeCross

/-! Height distortion in one simultaneous division. The fixed cost E
bounds all node heights and the field's additive triangle error. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Height NumberField

variable {K : Type*} [Field K] [NumberField K]

private theorem ratio_height (x y : K) :
    logHeight₁ (x/y) ≤ logHeight₁ x + logHeight₁ y := by
  rw [div_eq_mul_inv]
  exact (logHeight₁_mul_le _ _).trans (by rw [logHeight₁_inv])

theorem cross_step_height {u v a b z r : K} {E : ℝ}
    (hE : totalWeight K * Real.log 2 ≤ E)
    (hu : logHeight₁ u ≤ E) (hv : logHeight₁ v ≤ E) (hz : logHeight₁ z ≤ E)
    (ha : 32 * (logHeight₁ a + E) < logHeight₁ r)
    (hb : 32 * (logHeight₁ b + E) < logHeight₁ r)
    (hzu : z ≠ u) (hzv : z ≠ v) (hab : a ≠ b) (hrb : r ≠ b) :
    logHeight₁ r ≤ 4 * logHeight₁ (crossStep u v a b z r) ∧
      logHeight₁ (crossStep u v a b z r) ≤ 3 * logHeight₁ r := by
  let t := (r-a)/(r-b)
  let c := (z-v)/(z-u)
  have hc : c ≠ 0 := div_ne_zero (sub_ne_zero.mpr hzv) (sub_ne_zero.mpr hzu)
  have hc' : logHeight₁ c ≤ 6 * E := by
    apply (ratio_height _ _).trans
    linarith only [logHeight₁_sub_le z v,logHeight₁_sub_le z u,hE,hu,hv,hz]
  have ht : t ≠ 1 := by
    intro he
    have hh := (div_eq_one_iff_eq (sub_ne_zero.mpr hrb)).mp he
    exact hab (sub_right_injective hh)
  have hr : r = (t*b-a)/(t-1) := by
    apply (eq_div_iff (sub_ne_zero.mpr ht)).mpr
    have he : t * (r-b) = r-a := div_mul_cancel₀ _ (sub_ne_zero.mpr hrb)
    linear_combination he
  change logHeight₁ r ≤ 4 * logHeight₁ (t*c) ∧ logHeight₁ (t*c) ≤ 3 * logHeight₁ r
  constructor
  · have h₁ := ratio_height (t*b-a) (t-1)
    rw [← hr] at h₁
    have h₂ := ratio_height (t*c) c
    rw [mul_div_cancel_right₀ _ hc] at h₂
    have h₃ := logHeight₁_sub_le t 1
    rw [logHeight₁_one] at h₃
    linarith only [h₁,h₂,h₃,logHeight₁_mul_le t b,logHeight₁_sub_le (t*b) a,
      hE,hc',ha,hb,zero_le_logHeight₁ a,zero_le_logHeight₁ b,zero_le_logHeight₁ u,hu]
  · apply (logHeight₁_mul_le _ _).trans
    have h₁ : logHeight₁ t ≤ _ := ratio_height (r-a) (r-b)
    linarith only [h₁,logHeight₁_sub_le r a,logHeight₁_sub_le r b,hE,hc',ha,hb,
      zero_le_logHeight₁ a,zero_le_logHeight₁ b,zero_le_logHeight₁ u,hu]

end FormalDerivative.Szpiro.FieldProfile.Line
