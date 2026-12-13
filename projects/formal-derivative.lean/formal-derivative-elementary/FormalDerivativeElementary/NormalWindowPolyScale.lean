module

public import FormalDerivativeElementary.NormalWindowPoly
import Mathlib.Tactic

public section

/-! One order linear in the scale controls the whole log range to exponential accuracy. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Polynomial Filter
open scoped NNReal

@[expose] noncomputable def normalPolyOrder (c T : ℝ) : ℕ :=
  ⌈(9/c+6)*T/Real.log 2⌉₊

theorem normalPolyOrder_linear {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → 2*(normalPolyOrder c T : ℝ) ≤ C*T := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2*((9/c+6)/Real.log 2+1),by positivity,?_⟩
  intro T hT
  have ht := Nat.ceil_lt_add_one (show 0 ≤ (9/c+6)*T/Real.log 2 by
    have := zero_le_one.trans hT
    positivity)
  unfold normalPolyOrder
  rw [show 2*((9/c+6)/Real.log 2+1)*T = 2*((9/c+6)*T/Real.log 2+T) by ring]
  linarith only [ht,hT]

theorem normalWindowPoly_uniform {c T b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hT : b ≤ T)
    {v : ℝ≥0} (hv : 1 ≤ (v:ℝ)) (hv' : (v:ℝ) = c*T)
    {x : ℝ} (hx : |x| ≤ 2*T) :
    |normalWindow v b x - (normalWindowPoly v b (normalPolyOrder c T)).eval x| ≤
      Real.exp (-5*T) := by
  apply (normalWindowPoly_error hv hb _ (show |x|+b ≤ 3*T by linarith only [hx,hT])).trans
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 < T := pos_of_mul_pos_right (by linarith only [hv,hv'] : 0 < c*T) hc.le
  have hn := (div_le_iff₀ h₂).mp (Nat.le_ceil ((9/c+6)*T/Real.log 2))
  have hpow : (2:ℝ)^normalPolyOrder c T = Real.exp ((normalPolyOrder c T:ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  have hbb : b ≤ Real.exp T := by linarith only [hT,Real.add_one_le_exp T]
  rw [hpow,hv',← Real.exp_sub]
  apply (mul_le_mul_of_nonneg_left hbb (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  rw [show (3*T)^2/(c*T) = 9/c*T by field_simp; ring]
  unfold normalPolyOrder
  linarith only [hn]

end FormalDerivativeElementary
