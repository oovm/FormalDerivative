import FormalDerivativeSzpiro.MarkedFourthSeparation

/-! Keep the signed chord at infinity. When a pair of large inputs
has bounded separation, taking fourth powers still saves a full log. -/

namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Filter
open scoped Classical WithZero
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K]

theorem fourth_chord_upper (v : AbsoluteValue K ℝ) {x y : K} (he : v y = v x) :
    v (-(x^4) - -(y^4)) ≤ 4 * v (x-y) * (v x)^3 := by
  have hs := v.add_le x y
  have ht := v.add_le (x^2) (y^2)
  rw [he] at hs
  rw [map_pow,map_pow,he] at ht
  rw [show -(x^4) - -(y^4) = -((x-y)*(x+y)*(x^2+y^2)) by ring,
    map_neg_eq_map,map_mul,map_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hs (v.nonneg _)) ht (v.nonneg _)
    (mul_nonneg (v.nonneg _) (add_nonneg (v.nonneg _) (v.nonneg _)))).trans_eq ?_
  ring

theorem high_peak_bound (v : AbsoluteValue K ℝ) {t : K} (ht : 2 ≤ v t) :
    peak t v ≤ Real.log 2 + Real.log (v (t+1)) := by
  have hh := v.sub_le_add (t+1) 1
  rw [add_sub_cancel_right,map_one] at hh
  have hs : 0 < v (t+1) := by linarith
  have hm : 0 < ⨆ i, v (affine t i) :=
    (show 0 < v t by linarith).trans_le
      (le_ciSup (Finite.bddAbove_range (fun i : Fin 3 => v (affine t i))) 0)
  rw [← Real.log_mul (by norm_num) hs.ne']
  apply Real.log_le_log hm
  apply ciSup_le
  intro i
  fin_cases i
  · change v t ≤ _
    linarith
  · change v (-(t+1)) ≤ _
    rw [map_neg_eq_map]
    linarith
  · change v 1 ≤ _
    rw [map_one]
    linarith

theorem fourth_signed_upper (v : AbsoluteValue K ℝ) {x y : K}
    (he : v y = v x) (hx : 2 ≤ v x) (hne : x^4 ≠ y^4) :
    let t := -(x^4); let u := -(y^4)
    lostLog t u v + peak u v - peak t v + Real.log (v x) ≤
      Real.log 2 + Real.log (4 * v (x-y)) := by
  have h0 : 0 < v x := by linarith
  have h4 : 2 ≤ v (-(x^4)) := by
    rw [map_neg_eq_map,map_pow]
    exact hx.trans (le_self_pow₀ (by linarith) (by decide))
  have hd := v.pos (sub_ne_zero.mpr (show -(x^4) ≠ -(y^4) from fun h => hne (neg_injective h)))
  have hv : 0 < 4 * v (x-y) := mul_pos (by norm_num)
    (v.pos (sub_ne_zero.mpr (fun h => hne (congrArg (·^4) h))))
  have hh := Real.log_le_log hd (fourth_chord_upper v he)
  rw [Real.log_mul hv.ne' (pow_ne_zero _ h0.ne'),Real.log_pow] at hh
  have hl : Real.log (v (-(x^4))) = 4 * Real.log (v x) := by
    rw [map_neg_eq_map,map_pow,Real.log_pow,Nat.cast_ofNat]
  dsimp only
  unfold lostLog boundaryLog chordLog
  rw [Nat.cast_ofNat] at hh
  linarith only [high_peak_bound v h4,hl,hh]

end FormalDerivative.Szpiro.FieldProfile.Line
