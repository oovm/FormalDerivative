module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

public section

/-! Cumulative Gaussian mass and the sharp unit bound on its increments for variance at least one. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable def normalMass (v : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, gaussianPDFReal 0 v t

theorem normalMass_sub (v : ℝ≥0) (x y : ℝ) :
    normalMass v y - normalMass v x = ∫ t in x..y, gaussianPDFReal 0 v t :=
  intervalIntegral.integral_Iic_sub_Iic (integrable_gaussianPDFReal 0 v).integrableOn
    (integrable_gaussianPDFReal 0 v).integrableOn

theorem normalMass_mono (v : ℝ≥0) : Monotone (normalMass v) := by
  intro x y h
  rw [← sub_nonneg, normalMass_sub, intervalIntegral.integral_of_le h]
  exact setIntegral_nonneg measurableSet_Ioc fun t _ => gaussianPDFReal_nonneg _ _ t

theorem normalMass_nonneg (v : ℝ≥0) (x : ℝ) : 0 ≤ normalMass v x :=
  setIntegral_nonneg measurableSet_Iic fun t _ => gaussianPDFReal_nonneg _ _ t

theorem normalMass_le_one (v : ℝ≥0) (x : ℝ) : normalMass v x ≤ 1 := by
  by_cases h : v = 0
  · simp [normalMass,h]
  exact (setIntegral_le_integral (s := Set.Iic x) (integrable_gaussianPDFReal 0 v)
    (ae_of_all _ (gaussianPDFReal_nonneg 0 v))).trans_eq (integral_gaussianPDFReal_eq_one 0 h)

theorem normalDensity_le_one {v : ℝ≥0} (hv : 1 ≤ (v:ℝ)) (t : ℝ) :
    gaussianPDFReal 0 v t ≤ 1 := by
  have hπ : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  have h : 1 ≤ Real.sqrt (2 * Real.pi * v) := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hπ hv)
  rw [gaussianPDFReal]
  apply le_trans (mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ h))
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

theorem normalMass_increment {v : ℝ≥0} (hv : 1 ≤ (v:ℝ)) {x y : ℝ} (h : x ≤ y) :
    normalMass v y - normalMass v x ≤ y - x := by
  rw [normalMass_sub]
  have h' := intervalIntegral.integral_mono h
    ((integrable_gaussianPDFReal 0 v).intervalIntegrable (a := x) (b := y))
    (intervalIntegrable_const (c := (1:ℝ))) (normalDensity_le_one hv)
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_one] using h'

end FormalDerivativeElementary
