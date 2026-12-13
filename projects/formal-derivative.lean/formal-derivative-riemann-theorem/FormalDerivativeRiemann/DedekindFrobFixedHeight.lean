import FormalDerivativeRiemann.DedekindFrobHeightError

/-! Choose the height before the scale; the full dilation range has one exponentially small error. -/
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

variable {L : Type*} [Field L] [NumberField L]

open scoped Real

theorem place_height_threshold {c : ℝ} (hc : 0 < c) (σ : ℝ) :
    ∀ᶠ H : ℝ in atTop, 0 ≤ H ∧ c*σ^2/2 + 2*σ + 2 ≤ c*H^2/4 := by
  let A := (c*σ^2/2 + 2*σ + 2) * 4 / c
  filter_upwards [eventually_ge_atTop (Real.sqrt A)] with H hH
  have hp := (Real.sqrt_nonneg A).trans hH
  have hd : A ≤ H^2 := (Real.sqrt_le_iff.mp hH).2
  unfold A at hd
  rw [div_le_iff₀ hc] at hd
  exact ⟨hp,by linarith only [hd]⟩

theorem movingPlace_fixed_height (g : L ≃ₐ[ℚ] L) {b σ c : ℝ} (hb : 0 ≤ b)
    (hs : 0 < σ) (hc : 0 < c) :
    ∀ᶠ H : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
      ∀ (v : ℝ≥0) (u : ℝ), (v:ℝ) = c*T → |u| ≤ T →
      ‖((∑' p : ℕ, movingPlaceTerm g v b (T-u) p : ℝ) : ℂ) -
        placeFiniteLine g v b σ (T-u) H‖ ≤ Real.exp (-T) := by
  filter_upwards [place_height_threshold hc σ] with H hH
  filter_upwards [eventually_ge_atTop (1/c), eventually_ge_atTop (placeTailConstant g b σ)] with T ht hT
  intro v u hv hu
  have ht0 := (abs_nonneg u).trans hu
  have hv' : 1 ≤ (v:ℝ) := by rw [hv,mul_comm]; exact (div_le_iff₀ hc).mp ht
  have hw : σ*(T-u) ≤ σ*(2*T) := mul_le_mul_of_nonneg_left
    (by linarith only [(abs_le.mp hu).1]) hs.le
  have he : (v:ℝ)*σ^2/2 + σ*(T-u) - (v:ℝ)*H^2/4 ≤ -T-T := by
    rw [hv]
    linarith only [hw, mul_le_mul_of_nonneg_right hH.2 ht0]
  have hC : placeTailConstant g b σ ≤ Real.exp T := by linarith only [hT,Real.add_one_le_exp T]
  apply (movingPlace_height_error g hv' hb hs hH.1 (T-u)).trans
  apply (mul_le_mul hC (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (Real.exp_pos _).le).trans
  rw [← Real.exp_add,show T + (-T-T) = -T by ring]

end FormalDerivativeRiemann.Dedekind
