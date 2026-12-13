import FormalDerivativeSzpiro.MarkedTraceEquivalence

/-! Under squaring, one orientation is the previous signed trace. Only the other orientation can introduce the next factor 1+x². -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
theorem trace_transform_step {x : K} (hn : x^2-1 ≠ 0) (hp : x^2+1 ≠ 0) :
    traceTransform x + 1 * (traceTransform x)⁻¹ = 2 * (traceTransform (x^2))⁻¹ := by
  unfold traceTransform
  rw [inv_div,inv_div,show (x^2)^2-1 = (x^2-1)*(x^2+1) by ring]
  field_simp
  ring

theorem trace_first_shift (P : Place K) (u : K) :
    firstLayer P (1-u) = firstLayer P u := by
  let v := P.valuation K
  by_cases h : 1 < v u
  · have he : v (1-u) = v u := by
      rw [sub_eq_add_neg,v.map_add_eq_of_lt_right (by rw [map_one,Valuation.map_neg]; exact h),
        Valuation.map_neg]
    unfold firstLayer
    rw [he]
  · have ht : v (1-u) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact v.map_add_le (map_one _).le (by rw [Valuation.map_neg]; exact le_of_not_gt h)
    unfold firstLayer
    rw [ite_eq_right h,ite_eq_right ht.not_gt]

theorem trace_new_factor {x : K} (hn : x^2-1 ≠ 0) (hp : x^2+1 ≠ 0) :
    repeatMass (traceTransform x) ≤ repeatMass (x^2+1)⁻¹ + traceCost K + chartRad (2:K)⁻¹ := by
  let u := (x^2+1)⁻¹
  have hu : u ≠ 0 := inv_ne_zero hp
  have he : traceTransform x = 1-2*u := by
    unfold traceTransform u
    field_simp
    ring
  have hr : chartRad (traceTransform x) = chartRad (2*u) := by
    rw [he]
    exact finsum_congr fun P => trace_first_shift P (2*u)
  have h := logHeight₁_sub_le (1:K) (2*u)
  rw [← he,logHeight₁_one] at h
  rw [repeat_eq (show traceTransform x ≠ 0 from div_ne_zero hn hp),hr,repeat_eq hu,traceCost]
  linarith only [h,logHeight₁_mul_le 2 u,(trace_radical_window hu).2]

theorem trace_iteration {x : K} (hn : x^2-1 ≠ 0) (hp : x^2+1 ≠ 0) (hq : (x^2)^2+1 ≠ 0) :
    tracePairMass (traceTransform (x^2)) ≤ tracePairMass (traceTransform x) +
      repeatMass ((x^2)^2+1)⁻¹ + (2 * traceCost K + chartRad (2:K)⁻¹) := by
  have h : (x^2)^2-1 ≠ 0 := by rw [show (x^2)^2-1 = (x^2-1)*(x^2+1) by ring]; exact mul_ne_zero hn hp
  have h0 : traceTransform x ≠ 0 := div_ne_zero hn hp
  have h1 : traceTransform (x^2) ≠ 0 := div_ne_zero h hq
  have ht := trace_repeat_lower h0 (inv_ne_zero h1) (Or.inl rfl) (trace_transform_step hn hp)
  unfold tracePairMass
  linarith only [ht,trace_new_factor h hq]

end FormalDerivative.Szpiro.FieldProfile.Line
