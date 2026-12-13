module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

public section

/-! The signal from a prescribed frequency dominates the crossing threshold uniformly to the left of the main scale. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter

theorem uniform_window_margin {x t β : ℝ} (hx : x ≤ 0) (hβ : -x < β) (hβ' : β < 1/2) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∀ D k : ℝ, 0 < D → 0 < k →
    ∀ᶠ T : ℝ in atTop, ∀ Y : ℝ, Y ≤ T →
      D * (Real.exp (-β*T) + 4*Real.exp (-T)) <
        k * Real.exp (c*T*(x^2-t^2)/2 + x*Y) := by
  let δ := (β+x)/2
  have hδ : 0 < δ := by unfold δ; linarith
  have ht : 0 < 1+t^2 := by positivity
  refine ⟨(β+x)/(1+t^2),div_pos (by linarith) ht,?_⟩
  intro c hc hcc D k hD hk
  have h₁ : -β+δ ≤ c*(x^2-t^2)/2 + x := by
    unfold δ
    linarith only [(le_div_iff₀ ht).mp hcc,hc,mul_nonneg hc.le (sq_nonneg x)]
  filter_upwards [eventually_ge_atTop (5*D/k/δ),eventually_ge_atTop 0] with T hT hT0
  intro Y hY
  have h₂ : 5*D < k * Real.exp (δ*T) := by
    rw [mul_comm k,← div_lt_iff₀ hk]
    linarith only [(div_le_iff₀ hδ).mp hT,Real.add_one_le_exp (δ*T)]
  have h₃ : Real.exp (-T) ≤ Real.exp (-β*T) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hβ'.le hT0,hT0])
  calc
    _ ≤ 5*D * Real.exp (-β*T) := by linarith only [mul_le_mul_of_nonneg_left h₃ hD.le]
    _ < k * Real.exp (δ*T) * Real.exp (-β*T) :=
      mul_lt_mul_of_pos_right h₂ (Real.exp_pos _)
    _ ≤ _ := by
      rw [mul_assoc,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hk.le
      have he₁ := mul_le_mul_of_nonneg_right h₁ hT0
      have he₂ := mul_le_mul_of_nonpos_left hY hx
      exact Real.exp_le_exp.mpr (by linarith only [he₁,he₂])

end FormalDerivativeElementary
