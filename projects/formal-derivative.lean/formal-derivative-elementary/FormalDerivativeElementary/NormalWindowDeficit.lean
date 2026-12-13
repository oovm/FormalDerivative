module

public import FormalDerivativeElementary.NormalWindowSharp
import Mathlib.Tactic

public section

/-! Cover the tails by translated probability densities. A shortfall
larger than their cost must already occur at a central sharp window. -/

namespace FormalDerivativeElementary
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem gaussian_shift_cover {v : ℝ≥0} {R t : ℝ} (hr : 0 ≤ R) (ht : R ≤ |t|) :
    gaussianPDFReal 0 v t ≤ Real.exp (-(R^2) / (2*(v:ℝ))) *
      (gaussianPDFReal R v t + gaussianPDFReal (-R) v t) := by
  have step (m : ℝ) (hm : (t-m)^2 + R^2 ≤ t^2) :
      gaussianPDFReal 0 v t ≤ Real.exp (-(R^2) / (2*(v:ℝ))) * gaussianPDFReal m v t := by
    rw [gaussianPDFReal, gaussianPDFReal, sub_zero, mul_left_comm, ← Real.exp_add,
      ← add_div]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by linarith only [hm]) (by positivity))) (by positivity)
  rw [mul_add]
  rcases le_abs.mp ht with h | h
  · exact (step R (by nlinarith only [mul_le_mul_of_nonneg_left h hr])).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _)))
  · exact (step (-R) (by nlinarith only [mul_le_mul_of_nonneg_left h hr])).trans
      (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _)))

theorem normalWindow_central_deficit {ι : Type*} (s : Finset ι) (x w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {v : ℝ≥0} (hv : v ≠ 0)
    {b R A : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ R) (ha : 0 ≤ A)
    (h : (∑ i ∈ s, w i * normalWindow v b (x i)) +
      2 * A * Real.exp (-(R^2)/(2*(v:ℝ))) < A) :
    ∃ t : ℝ, |t| ≤ R ∧ (∑ i ∈ s.filter (fun i => t ∈ Set.Ioc (x i) (x i + b)), w i) < A := by
  let f := gaussianPDFReal 0 v
  let I := fun i => Set.Ioc (x i) (x i + b)
  let g := fun i => (I i).indicator (fun t => w i * f t)
  let c := Real.exp (-(R^2)/(2*(v:ℝ)))
  have hf : Integrable f := integrable_gaussianPDFReal 0 v
  have hg (i : ι) (_ : i ∈ s) : Integrable (g i) :=
    (hf.const_mul (w i)).indicator measurableSet_Ioc
  have he (i : ι) : ∫ t, g i t = w i * normalWindow v b (x i) := by
    unfold g I normalWindow
    rw [integral_indicator measurableSet_Ioc, integral_const_mul, normalMass_sub,
      intervalIntegral.integral_of_le (le_add_of_nonneg_right hb)]
  have hR : Integrable (fun t => gaussianPDFReal R v t + gaussianPDFReal (-R) v t) :=
    (integrable_gaussianPDFReal R v).add (integrable_gaussianPDFReal (-R) v)
  by_contra! hn
  apply h.not_ge
  calc
    A = ∫ t, A * f t := by rw [integral_const_mul, integral_gaussianPDFReal_eq_one 0 hv, mul_one]
    _ ≤ ∫ t, (∑ i ∈ s, g i t) + A*c * (gaussianPDFReal R v t + gaussianPDFReal (-R) v t) := by
      refine integral_mono (hf.const_mul A)
        ((integrable_finsetSum s hg).add (hR.const_mul (A*c))) fun t => ?_
      have hsum : (∑ i ∈ s, g i t) =
          (∑ i ∈ s.filter (fun i => t ∈ I i), w i) * f t := by
        rw [sum_mul, sum_filter]
        exact sum_congr rfl fun i _ => by simp [g, Set.indicator]
      rw [hsum]
      by_cases ht : |t| ≤ R
      · exact (mul_le_mul_of_nonneg_right (hn t ht) (gaussianPDFReal_nonneg 0 v t)).trans
          (le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha (Real.exp_pos _).le)
            (add_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))))
      · rw [mul_assoc A]
        exact (mul_le_mul_of_nonneg_left (gaussian_shift_cover hr (le_of_not_ge ht)) ha).trans
          (le_add_of_nonneg_left (mul_nonneg
            (sum_nonneg fun i hi => hw i (mem_filter.mp hi).1) (gaussianPDFReal_nonneg 0 v t)))
    _ = _ := by
      rw [integral_add (integrable_finsetSum s hg) (hR.const_mul (A*c)), integral_finsetSum s hg,
        integral_const_mul, integral_add (integrable_gaussianPDFReal R v)
          (integrable_gaussianPDFReal (-R) v), integral_gaussianPDFReal_eq_one _ hv,
          integral_gaussianPDFReal_eq_one _ hv]
      simp only [he, c]
      ring

end FormalDerivativeElementary
