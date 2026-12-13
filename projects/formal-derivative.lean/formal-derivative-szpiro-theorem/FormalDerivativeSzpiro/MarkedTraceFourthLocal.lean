import FormalDerivativeSzpiro.MarkedTraceProduct

/-! Compare the multiplicative trace with the fourth-power marked point, place by place. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

theorem trace_fourth_unit (P : Place K) {x : K} (hp : x^2+1 ≠ 0)
    (hx : P.valuation K x = 1) :
    (P.valuation K (1-x^4) = 1 → P.valuation K (traceTransform x) = 1) ∧
    (P.valuation K (traceTransform x) = 1 → P.valuation K (1-x^4) ≠ 1 →
      1 < P.valuation K (2:K)⁻¹) := by
  let v := P.valuation K
  have hv : v (x^2) = 1 := by rw [map_pow,hx,one_pow]
  have ha : v (x^2-1) ≤ 1 := by
    rw [sub_eq_add_neg]
    exact v.map_add_le hv.le (by simp)
  have hb : v (x^2+1) ≤ 1 := v.map_add_le hv.le (map_one _).le
  have hprod : v (1-x^4) = v (x^2-1) * v (x^2+1) := by
    rw [show 1-x^4 = -((x^2-1)*(x^2+1)) by ring,Valuation.map_neg,map_mul]
  have hw : v (traceTransform x) = 1 ↔ v (x^2-1) = v (x^2+1) := by
    rw [traceTransform,map_div₀,div_eq_one_iff_eq (v.ne_zero_iff.mpr hp)]
  constructor
  · intro ht
    have he := hprod.symm.trans ht
    have hu := mul_le_of_le_one_right (show 0 ≤ v (x^2-1) from zero_le) hb
    have hv' := mul_le_of_le_one_left (show 0 ≤ v (x^2+1) from zero_le) ha
    rw [he] at hu hv'
    exact hw.mpr ((le_antisymm ha hu).trans (le_antisymm hb hv').symm)
  · intro hu hbad
    have he := hw.mp hu
    have hl : v (x^2+1) < 1 := hb.lt_of_ne fun h => hbad (by rw [hprod,he,h,one_mul])
    have h2 : v 2 ≤ v (x^2+1) := by
      rw [show (2:K) = (x^2+1) + -(x^2-1) by ring]
      exact v.map_add_le le_rfl (by rw [Valuation.map_neg,he])
    rw [map_inv₀,one_lt_inv₀ (zero_lt_iff.mpr (v.ne_zero_iff.mpr (by norm_num : (2:K) ≠ 0)))]
    exact h2.trans_lt hl

end FormalDerivative.Szpiro.FieldProfile.Line
