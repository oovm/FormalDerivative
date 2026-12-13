import FormalDerivativeRiemann.DedekindFrobWindowSelection
import FormalDerivativeElementary.UniformWindowMargin

/-! Every block left of the center has a fixed-width interval beating the same automorphism-selection threshold. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

open scoped NNReal

theorem channel_positive_blocks {z : ℂ} {r b κ β D : ℝ}
    (hr' : r ≤ 1/4) (hκ : κ ≤ 1/2)
    (hx : z.re ≤ 0) (hβ : -z.re < β) (hβ' : β < 1/2) (hD : 0 < D)
    (h : positiveChannelRun K z r b) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∃ L η : ℝ, 0 < L ∧ 0 < η ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (v : ℝ≥0), (v:ℝ) = c*T → ∀ y : ℝ, T-κ*T ≤ y → y+L ≤ T →
        ∃ x : ℝ, y ≤ x ∧ x+η ≤ y+L ∧ ∀ Y ∈ Set.Icc x (x+η),
          ∃ m : Bool, D * (Real.exp (-β*T) + 4*Real.exp (-T)) <
            channelExcess K m v b Y (r*T) := by
  obtain ⟨c₁,hc₁,h₁⟩ := h
  obtain ⟨c₂,hc₂,h₂⟩ := uniform_window_margin (t := z.im) hx hβ hβ'
  refine ⟨min c₁ c₂,lt_min hc₁ hc₂,?_⟩
  intro c hc hc'
  obtain ⟨L,η,k,hL,hη,hk,hw⟩ := h₁ c hc (le_min_iff.mp hc').1
  have hm := h₂ c hc (le_min_iff.mp hc').2 D k hD hk
  refine ⟨L,η,zero_lt_one.trans_le hL,hη,?_⟩
  filter_upwards [hw,hm,eventually_ge_atTop 0] with T ht hmargin hT
  intro v hv y hy hy'
  have hu : T-y ≤ T/2 := by linarith only [hy,mul_le_mul_of_nonneg_right hκ hT]
  have hu' : -T+L ≤ T-y := by linarith only [hy',hT]
  obtain ⟨t,m,ht₀,htL,hpos⟩ := ht v (T-y) hv hu' hu
  rw [sub_sub_cancel] at hpos
  refine ⟨y+t,by linarith,by linarith,?_⟩
  intro Y hY
  have hshift : Y-(y+t) ∈ Set.Icc 0 η :=
    ⟨sub_nonneg.mpr hY.1,by linarith only [hY.2]⟩
  have hR : r*T ∈ Set.Icc (r*T) (T/4) :=
    ⟨le_rfl,by linarith only [mul_le_mul_of_nonneg_right hr' hT]⟩
  have he := hpos _ hshift _ hR
  rw [show y+(t+(Y-(y+t))) = Y by ring] at he
  exact ⟨m,(hmargin y (by linarith only [hy',hL])).trans_le he⟩

end FormalDerivativeRiemann.Dedekind
