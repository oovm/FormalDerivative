module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

public section

/-! Convert a logarithmic trim into a uniform additive clearance without differentiating the log. -/
namespace FormalDerivativeElementary
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem exp_cell_buffer {a b ε B δ x y : ℝ} (hB : 0 < B) (ha : -Real.log B ≤ a)
    (he : 0 < ε) (hd : δ*B < ε)
    (hx : x ∈ Set.Icc (Real.exp (a+ε)) (Real.exp (b-ε))) (hy : |y-x| ≤ δ) :
    y ∈ Set.Ioo (Real.exp a) (Real.exp b) := by
  have hlo : 1/B ≤ Real.exp a := by
    rw [one_div,← Real.exp_log hB,← Real.exp_neg]
    exact Real.exp_le_exp.mpr ha
  have hd' : δ < Real.exp a * ε := by
    calc
      δ < ε/B := (lt_div_iff₀ hB).mpr hd
      _ = 1/B * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlo he.le
  have hax : Real.exp a * (ε+1) ≤ x := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp ε) (Real.exp_pos a).le).trans ?_
    rw [← Real.exp_add]
    exact hx.1
  have hle : Real.exp a ≤ x := (Real.exp_le_exp.mpr (by linarith only [he] : a ≤ a+ε)).trans hx.1
  have hxb : x * (ε+1) ≤ Real.exp b := by
    have hxp := (Real.exp_pos a).le.trans hle
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp ε) hxp).trans ?_
    exact (mul_le_mul_of_nonneg_right hx.2 (Real.exp_pos ε).le).trans_eq
      (by rw [← Real.exp_add,sub_add_cancel])
  obtain ⟨h1,h2⟩ := abs_le.mp hy
  constructor
  · linarith only [hax,hd',h1]
  · linarith only [hxb,hd',h2,mul_le_mul_of_nonneg_right hle he.le]

theorem power_trim_budget {B m : ℝ} (hB : 2 ≤ B) (hm : B ≤ m) :
    1/m^100 * B < 1/m^20 ∧ m^4 * (2*(1/m^20)) ≤ 1/m^3 := by
  have h2 := hB.trans hm
  have hp : 0 < m := by linarith
  have h80 : B < m^80 :=
    hm.trans_lt (by simpa using pow_lt_pow_right₀ (by linarith : 1 < m) (by decide : 1 < 80))
  have h13 : 2 ≤ m^13 :=
    h2.trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ m) (by decide : 1 ≤ 13))
  constructor
  · rw [show 1/m^100 * B = B/m^80 * (1/m^20) by field_simp]
    exact mul_lt_of_lt_one_left (by positivity) ((div_lt_one (by positivity)).mpr h80)
  · rw [show m^4 * (2*(1/m^20)) = 2/m^13 * (1/m^3) by field_simp]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr h13)

end FormalDerivativeElementary
