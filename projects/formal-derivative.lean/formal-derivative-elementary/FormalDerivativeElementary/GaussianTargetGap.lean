module

public import FormalDerivativeElementary.ShiftedGaussianEdges
import Mathlib.Tactic

public section

/-! Choose the variance before the height so both contour errors are exponentially below one prescribed frequency. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped NNReal

theorem gaussian_target_gap {x a t : ℝ} (hx : -(1/2) < x) (hx' : x < 0) (ha : a < x) :
    ∃ δ c₁ : ℝ, 0 < δ ∧ 0 < c₁ ∧
    ∀ c : ℝ, 0 < c → c ≤ c₁ → ∀ l ∈ Set.Ioo (-(1/2)) a,
    ∀ T u : ℝ, |u| ≤ T → u ≤ T/2 →
      let E := c*T*(x^2-t^2)/2 + x*(T-u);
      -T ≤ E - δ*T ∧ c*T*l^2/2 + l*(T-u) ≤ E - δ*T := by
  let δ := min ((1+2*x)/2) ((x-a)/4)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have ht : 0 < 1+t^2 := by positivity
  refine ⟨δ,δ/(1+t^2),hδ,by positivity,?_⟩
  intro c hc hcc l hl T u hu hu'
  have hT := (abs_nonneg u).trans hu
  have hsmall := (le_div_iff₀ ht).mp hcc
  have hlx := hl.2.trans ha
  have hl2 : l^2 ≤ 1 := by nlinarith only [hl.1,hlx,hx']
  have h₁ : c*(t^2-x^2) ≤ δ := by
    linarith only [hsmall,hc,mul_nonneg hc.le (sq_nonneg x)]
  have h₂ : c*(l^2 + t^2-x^2) ≤ δ := by
    linarith only [hsmall,mul_le_mul_of_nonneg_left hl2 hc.le,mul_nonneg hc.le (sq_nonneg x)]
  have hδ₁ : δ ≤ (1+2*x)/2 := min_le_left _ _
  have hδ₂ : δ ≤ (x-a)/4 := min_le_right _ _
  dsimp only
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₁ hT,mul_le_mul_of_nonneg_right hδ₁ hT,
      mul_le_mul_of_nonpos_left (abs_le.mp hu).1 hx'.le,mul_nonneg hδ.le hT]
  · linarith only [mul_le_mul_of_nonneg_right h₂ hT,mul_le_mul_of_nonneg_right hδ₂ hT,
      mul_le_mul_of_nonneg_right hl.2.le hT,mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr hlx.le),
      mul_nonneg hδ.le hT]

end FormalDerivativeElementary
