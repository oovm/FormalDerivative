import FormalDerivativeSzpiro.MarkedFermatChart

/-! The residue period map preserves distances inside a unit residue class.
Thus common deep contacts force the original inputs to be close. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

theorem period_isometry (P : Place K) {x y : K} (hy : P.valuation K y = 1)
    (hc : P.valuation K (x-y) < 1) :
    P.valuation K (x^residuePeriod P - y^residuePeriod P) = P.valuation K (x-y) := by
  let v := P.valuation K
  let n := residuePeriod P
  have hy0 : y ≠ 0 := v.ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
  have hx : v x = 1 := (v.map_eq_of_sub_lt (hc.trans_eq hy.symm)).trans hy
  have hu : v (x/y) = 1 := by rw [map_div₀,hx,hy,div_one]
  have he : v (1-x/y) = v (x-y) := by
    rw [v.map_sub_swap,div_sub_one hy0,map_div₀,hy,div_one]
  have hg : v (powerSum (x/y) n) = 1 := by
    refine (v.map_eq_of_sub_lt ?_).trans (residuePeriod_unit P)
    rw [residuePeriod_unit]
    exact powerSum_reduces_to_degree P hu (he.trans_lt hc) n
  have ht : v (1-(x/y)^n) = v (x-y) := by
    rw [powerSum_factor,map_mul,hg,mul_one,he]
  rw [v.map_sub_swap,div_pow,div_sub_one (pow_ne_zero n hy0),map_div₀,
    map_pow v y,hy,one_pow,div_one] at ht
  exact ht

theorem shared_period_depth (P : Place K) {x y : K} (hne : x ≠ y)
    (hx : 0 < logHeight₁ x) (hy : 0 < logHeight₁ y)
    (hu : P.valuation K y = 1) (hc : P.valuation K (x-y) < 1) :
    min (fermatDepth P x) (fermatDepth P y) ≤ ord P (x-y) := by
  let v := P.valuation K
  let n := residuePeriod P
  have hx1 := sub_ne_zero.mpr (positive_height_power_ne_one hx (residuePeriod_pos P))
  have hy1 := sub_ne_zero.mpr (positive_height_power_ne_one hy (residuePeriod_pos P))
  have h : v (x-y) ≤ max (v (x^n-1)) (v (y^n-1)) := by
    rw [← period_isometry P hu hc]
    change v (x^n-y^n) ≤ _
    rw [show x^n-y^n = (x^n-1)-(y^n-1) by ring]
    exact v.map_sub_le (le_max_left _ _) (le_max_right _ _)
  change P.valuation K (x-y) ≤ max (P.valuation K (x^residuePeriod P-1))
    (P.valuation K (y^residuePeriod P-1)) at h
  rw [ord_spec P (sub_ne_zero.mpr hne),ord_spec P hx1,ord_spec P hy1,le_max_iff,
    WithZero.exp_le_exp,WithZero.exp_le_exp] at h
  unfold fermatDepth
  omega

end FormalDerivative.Szpiro.FieldProfile.Line
