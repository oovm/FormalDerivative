module

public import FormalDerivativeElementary.NormalWindowShortfall
public import FormalDerivativeElementary.SymmetricMean
import Mathlib.Tactic

public section

/-! Desmooth a finite sum without taking the positive part of the deficit. -/

namespace FormalDerivativeElementary
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem normalWindow_signed_interval {ι : Type*} (s : Finset ι) (x w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {v : ℝ≥0} (hv : 1 ≤ (v:ℝ))
    {b R A : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ R) (ha : 0 ≤ A)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume (-R) R)
    (hs : ∀ t : ℝ, |t| ≤ R →
      b - (∑ i ∈ s.filter (fun i => t ∈ Set.Ioc (x i) (x i + b)), w i) ≤ g t)
    (h : A + 2*b*Real.exp (-(R^2)/(2*(v:ℝ))) <
      b - ∑ i ∈ s, w i * normalWindow v b (x i)) :
    ∃ r ∈ Set.Ioc 0 R, A < ∫ t in -r..r, g t := by
  let f := gaussianPDFReal 0 v
  have hc : Continuous f := by
    unfold f gaussianPDFReal
    fun_prop
  have he (t : ℝ) : f (-t) = f t := by simp [f, gaussianPDFReal]
  have hm : AntitoneOn f (Set.Icc 0 R) := by
    intro x hx y _ hxy
    simp only [f, gaussianPDFReal, sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hx.1 hxy 2))
        (by positivity))) (by positivity)
  let E := (Set.Icc (-R) R).indicator (fun t => f t * g t)
  have hR := neg_le_self hr
  have hi : Integrable E := (integrable_indicator_iff measurableSet_Icc).mpr
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hR).mp
      (hg.continuousOn_mul hc.continuousOn))
  have hn (t : ℝ) (ht : R < |t|) : 0 ≤ E t := by
    rw [show E t = 0 from Set.indicator_of_notMem (fun hx => ht.not_ge (abs_le.mpr hx)) _]
  have hl := normalWindow_weighted_majorant s x w hw hv hb hr E hi hn (by
    intro t ht
    unfold E
    rw [Set.indicator_of_mem (abs_le.mp ht : t ∈ Set.Icc (-R) R), mul_comm (f t)]
    exact mul_le_mul_of_nonneg_right (hs t ht) (gaussianPDFReal_nonneg _ _ _))
  have hh : A < ∫ t, E t := lt_of_add_lt_add_right (h.trans_le hl)
  obtain ⟨r,hrr,heq⟩ := symmetric_second_mean hr hc he (gaussianPDFReal_nonneg _ _ _) hm hg
  unfold E at hh
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hR, heq] at hh
  have hh' : A < ∫ t in -r..r, g t := by
    by_contra! hle
    exact hh.not_ge ((mul_le_mul_of_nonneg_left hle (gaussianPDFReal_nonneg _ _ _)).trans
      (mul_le_of_le_one_left ha (normalDensity_le_one hv 0)))
  refine ⟨r, ⟨lt_of_le_of_ne hrr.1 ?_,hrr.2⟩,hh'⟩
  rintro rfl
  simp only [neg_zero, intervalIntegral.integral_same] at hh'
  exact hh'.not_ge ha

end FormalDerivativeElementary
