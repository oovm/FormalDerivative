module

public import FormalDerivativeElementary.NormalLogWindow
import Mathlib.Tactic

public section

/-! A positive weighted Gaussian window is an average of sharp windows.
In a finite sample the right endpoint can be moved to a sample point. -/
namespace FormalDerivativeElementary
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {ι : Type*}

/-- No error term is needed to remove the Gaussian smoothing of a single sum. -/
theorem normalWindow_sharp (s : Finset ι) (x w : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {b A : ℝ} (hb : 0 ≤ b) (h : A < ∑ i ∈ s, w i * normalWindow v b (x i)) :
    ∃ t : ℝ, A < ∑ i ∈ s.filter (fun i => t ∈ Set.Ioc (x i) (x i + b)), w i := by
  let f := gaussianPDFReal 0 v
  let I := fun i => Set.Ioc (x i) (x i + b)
  let g := fun i => (I i).indicator (fun t => w i * f t)
  have hf : Integrable f := integrable_gaussianPDFReal 0 v
  have hg (i : ι) (_ : i ∈ s) : Integrable (g i) :=
    (hf.const_mul (w i)).indicator measurableSet_Ioc
  have he (i : ι) : ∫ t, g i t = w i * normalWindow v b (x i) := by
    unfold g I normalWindow
    rw [integral_indicator measurableSet_Ioc, integral_const_mul, normalMass_sub,
      intervalIntegral.integral_of_le (le_add_of_nonneg_right hb)]
  by_contra! hno
  apply h.not_ge
  calc
    _ = ∫ t, ∑ i ∈ s, g i t := by rw [integral_finsetSum s hg]; simp only [he]
    _ ≤ ∫ t, A * f t := by
      refine integral_mono (integrable_finsetSum _ hg) (hf.const_mul A) fun t => ?_
      have ht := mul_le_mul_of_nonneg_right (hno t) (gaussianPDFReal_nonneg 0 v t)
      rw [sum_mul, sum_filter] at ht
      refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) ht
      by_cases hi : t ∈ Set.Ioc (x i) (x i + b)
      · rw [if_pos hi, show g i t = w i * f t from Set.indicator_of_mem hi _]
      · rw [if_neg hi, show g i t = 0 from Set.indicator_of_notMem hi _]
    _ = A := by rw [integral_const_mul, integral_gaussianPDFReal_eq_one 0 hv, mul_one]

/-- Move the half-open window to the largest selected coordinate.
The opposite endpoint stays strict because the selected span is strictly below b. -/
theorem normalWindow_sample_endpoint (s : Finset ι) (x w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {v : ℝ≥0} (hv : v ≠ 0)
    {b A : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ A)
    (h : A < ∑ i ∈ s, w i * normalWindow v b (x i)) :
    ∃ j ∈ s, A < ∑ i ∈ s.filter (fun i => x j - b < x i ∧ x i ≤ x j), w i := by
  obtain ⟨t,ht⟩ := normalWindow_sharp s x w hv hb h
  let u := s.filter (fun i => t ∈ Set.Ioc (x i) (x i + b))
  have hu : u.Nonempty := by
    by_contra! hempty
    change A < ∑ i ∈ u, w i at ht
    rw [hempty, sum_empty] at ht
    exact ha.not_gt ht
  obtain ⟨j,hj,hmax⟩ := exists_max_image u x hu
  obtain ⟨hjs,hjt⟩ := mem_filter.mp hj
  refine ⟨j,hjs,ht.trans_le (sum_le_sum_of_subset_of_nonneg ?_ ?_)⟩
  · intro i hi
    obtain ⟨his,hit⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨his,by linarith only [hjt.1,hit.2],hmax i hi⟩
  · exact fun i hi _ => hw i (mem_filter.mp hi).1

end FormalDerivativeElementary
