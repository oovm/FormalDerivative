import FormalDerivativeRiemann.DedekindFrobMovingSum

/-! A linear cutoff gives exponentially small total error on a common range of log dilations. -/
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

/-- The threshold precedes even the choice of field, automorphism, variance and shift. -/
theorem movingPlace_uniform_cut {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (F : Type*) [Field F] [NumberField F] (g : F ≃ₐ[ℚ] F)
        (v : ℝ≥0) (u R : ℝ), 1 ≤ (v:ℝ) → (v:ℝ) ≤ c₀*T → |u| ≤ T → r*T ≤ R →
      (∑' p, movingPlaceTerm g v b (T-u) p) - (∑' p, cutPlaceTerm g v b (T-u) R p) ∈
        Set.Icc 0 (Real.exp (-T)) := by
  let a := 8/r
  let Z := ∑' n : ℕ, 1/(n:ℝ)^2
  have hz : 0 ≤ Z := tsum_nonneg fun n => by positivity
  have ha : 0 < a := by unfold a; positivity
  have har : a*r = 8 := div_mul_cancel₀ _ hr.ne'
  have hd : 0 < (2+a)^2 := by positivity
  refine ⟨2/(2+a)^2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (a*b),eventually_ge_atTop (b*Z)] with T hT hZ
  intro F inst nf g v u R hv hv' hu hR
  have hi := movingPlace_cut_error g hv ha.le hb (T-u) R
  refine ⟨hi.1,hi.2.trans ?_⟩
  have hvar : (2+a)^2 * (v:ℝ) / 2 ≤ T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd] at hv'
    linarith only [hv']
  have hcut : 8*T ≤ a*R := by
    simpa only [← mul_assoc,har] using mul_le_mul_of_nonneg_left hR ha.le
  have he : (2+a)^2 * (v:ℝ) / 2 - a*(R-b) + 2*(T-u) ≤ -T-T := by
    linarith only [hvar,hcut,hT,(abs_le.mp hu).1]
  have hc : b*Z ≤ Real.exp T := by linarith only [hZ,Real.add_one_le_exp T]
  change b * Real.exp _ * Z ≤ _
  rw [mul_right_comm]
  apply (mul_le_mul hc (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (Real.exp_pos _).le).trans
  rw [← Real.exp_add,show T + (-T-T) = -T by ring]

end FormalDerivativeRiemann.Dedekind
