module

public import FormalDerivativeElementary.NormalWindowDeficit
import Mathlib.Tactic

public section

/-! A deficit of a Gaussian average only needs an envelope for the
shortfall on the central interval. Excesses are unrestricted. -/

namespace FormalDerivativeElementary
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Only outside the central interval must the majorant be nonnegative. -/
theorem normalWindow_weighted_majorant {ι : Type*} (s : Finset ι) (x w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {v : ℝ≥0} (hv : 1 ≤ (v:ℝ))
    {b R : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ R)
    (E : ℝ → ℝ) (hi : Integrable E) (hn : ∀ t, R < |t| → 0 ≤ E t)
    (hl : ∀ t : ℝ, |t| ≤ R →
      (b - ∑ i ∈ s.filter (fun i => t ∈ Set.Ioc (x i) (x i + b)), w i) *
        gaussianPDFReal 0 v t ≤ E t) :
    b - (∑ i ∈ s, w i * normalWindow v b (x i)) ≤
      (∫ t, E t) + 2*b*Real.exp (-(R^2)/(2*(v:ℝ))) := by
  have hv' : v ≠ 0 := by intro h; rw [h, NNReal.coe_zero] at hv; exact zero_lt_one.not_ge hv
  let f := gaussianPDFReal 0 v
  let I := fun i => Set.Ioc (x i) (x i + b)
  let g := fun i => (I i).indicator (fun t => w i * f t)
  let W := fun t => ∑ i ∈ s.filter (fun i => t ∈ I i), w i
  let c := Real.exp (-(R^2)/(2*(v:ℝ)))
  let H := fun t => gaussianPDFReal R v t + gaussianPDFReal (-R) v t
  have hf : Integrable f := integrable_gaussianPDFReal 0 v
  have hg (i : ι) (_ : i ∈ s) : Integrable (g i) :=
    (hf.const_mul (w i)).indicator measurableSet_Ioc
  have he (i : ι) : ∫ t, g i t = w i * normalWindow v b (x i) := by
    unfold g I normalWindow
    rw [integral_indicator measurableSet_Ioc, integral_const_mul, normalMass_sub,
      intervalIntegral.integral_of_le (le_add_of_nonneg_right hb)]
  have hH : Integrable H :=
    (integrable_gaussianPDFReal R v).add (integrable_gaussianPDFReal (-R) v)
  have hF := integrable_finsetSum s hg
  have hsum (t : ℝ) : (∑ i ∈ s, g i t) = W t * f t := by
    unfold W
    rw [sum_mul, sum_filter]
    exact sum_congr rfl fun i _ => by simp [g, Set.indicator]
  have hmajor (t : ℝ) : b*f t - (∑ i ∈ s, g i t) ≤ E t + b*c*H t := by
    rw [hsum, ← sub_mul]
    have hf0 : 0 ≤ f t := gaussianPDFReal_nonneg _ _ _
    have hx : 0 ≤ b*c*H t :=
      mul_nonneg (mul_nonneg hb (Real.exp_pos _).le)
        (add_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
    by_cases ht : |t| ≤ R
    · exact (hl t ht).trans (le_add_of_nonneg_right hx)
    have hw0 : 0 ≤ W t := sum_nonneg fun i hmem => hw i (mem_filter.mp hmem).1
    rw [mul_assoc b]
    exact ((mul_le_mul_of_nonneg_right (sub_le_self b hw0) hf0).trans
      (mul_le_mul_of_nonneg_left (gaussian_shift_cover hr (le_of_not_ge ht)) hb)).trans
        (le_add_of_nonneg_left (hn t (lt_of_not_ge ht)))
  have hnorm : (∫ t, b*f t - ∑ i ∈ s, g i t) ≤ ∫ t, E t + b*c*H t :=
    integral_mono ((hf.const_mul b).sub hF) (hi.add (hH.const_mul (b*c))) hmajor
  have hHi : (∫ t, H t) = 2 := by
    unfold H
    rw [integral_add (integrable_gaussianPDFReal R v) (integrable_gaussianPDFReal (-R) v),
      integral_gaussianPDFReal_eq_one _ hv',integral_gaussianPDFReal_eq_one _ hv']
    norm_num
  rw [integral_sub (hf.const_mul b) hF, integral_finsetSum s hg, integral_const_mul,
    integral_gaussianPDFReal_eq_one 0 hv', mul_one, integral_add hi (hH.const_mul (b*c)),
    integral_const_mul, hHi] at hnorm
  simp only [he] at hnorm
  exact hnorm.trans_eq (by unfold c; ring)

theorem normalWindow_l1_deficit {ι : Type*} (s : Finset ι) (x w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {v : ℝ≥0} (hv : 1 ≤ (v:ℝ))
    {b R : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ R)
    (E : ℝ → ℝ) (hi : Integrable E) (hn : ∀ t, 0 ≤ E t)
    (hl : ∀ t : ℝ, |t| ≤ R →
      b - (∑ i ∈ s.filter (fun i => t ∈ Set.Ioc (x i) (x i + b)), w i) ≤ E t) :
    b - (∑ i ∈ s, w i * normalWindow v b (x i)) ≤
      (∫ t, E t) + 2*b*Real.exp (-(R^2)/(2*(v:ℝ))) := by
  refine normalWindow_weighted_majorant s x w hw hv hb hr E hi (fun t _ => hn t) ?_
  intro t ht
  exact (mul_le_mul_of_nonneg_right (hl t ht) (gaussianPDFReal_nonneg _ _ _)).trans
    (mul_le_of_le_one_right (hn t) (normalDensity_le_one hv t))

end FormalDerivativeElementary
