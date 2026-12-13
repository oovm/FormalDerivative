import FormalDerivativeSzpiro.MarkedTraceIteration

/-! Multiplication folds the two disjoint supports into one element, even at the dyadic places. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

theorem trace_transform_unit (P : Place K) (x : K) (h : P.valuation K x ≠ 1) :
    P.valuation K (traceTransform x) = 1 := by
  let v := P.valuation K
  change v ((x^2-1)/(x^2+1)) = 1
  rw [map_div₀,sub_eq_add_neg]
  rcases lt_or_gt_of_ne h with hl|hr
  · have hs : v (x^2) < 1 := by
      rw [map_pow,pow_two]
      exact (mul_le_of_le_one_right zero_le hl.le).trans_lt hl
    rw [v.map_add_eq_of_lt_right (show v (x^2) < v (-1) by
      rw [Valuation.map_neg,map_one]; exact hs),
      v.map_add_eq_of_lt_right (show v (x^2) < v 1 by rwa [map_one]),
      Valuation.map_neg,map_one,div_one]
  · have hs : 1 < v (x^2) := by rw [map_pow]; exact one_lt_pow₀ hr (by decide)
    rw [v.map_add_eq_of_lt_left (show v (-1) < v (x^2) by
      rw [Valuation.map_neg,map_one]; exact hs),
      v.map_add_eq_of_lt_left (show v 1 < v (x^2) by rwa [map_one]),
      div_self (zero_lt_one.trans hs).ne']

theorem trace_disjoint_rad {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : ∀ P : Place K, P.valuation K a = 1 ∨ P.valuation K b = 1) :
    chartRad (a*b) = chartRad a + chartRad b := by
  rw [chartRad,chartRad,chartRad,← finsum_add_distrib (firstLayer_terms ha) (firstLayer_terms hb)]
  refine finsum_congr fun P => ?_
  unfold firstLayer
  rw [map_mul]
  rcases hd P with h|h <;> simp [h]

theorem trace_product_support {x : K} (hx : x ≠ 0) (hn : x^2-1 ≠ 0) (hp : x^2+1 ≠ 0) :
    traceSupport (x * traceTransform x) = traceSupport x + traceSupport (traceTransform x) := by
  have hw : traceTransform x ≠ 0 := div_ne_zero hn hp
  have hd (P : Place K) : P.valuation K x = 1 ∨ P.valuation K (traceTransform x) = 1 :=
    or_iff_not_imp_left.mpr (trace_transform_unit P x)
  have hi (P : Place K) : P.valuation K x⁻¹ = 1 ∨ P.valuation K (traceTransform x)⁻¹ = 1 := by
    simpa only [map_inv₀,inv_eq_one] using hd P
  unfold traceSupport
  rw [mul_inv,trace_disjoint_rad hx hw hd,trace_disjoint_rad (inv_ne_zero hx) (inv_ne_zero hw) hi]
  ring

end FormalDerivative.Szpiro.FieldProfile.Line
