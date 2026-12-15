module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.Tactic

public section

/-! A centered version of the second mean value theorem. The signed
integrand may change sign arbitrarily on either side of the center. -/

namespace FormalDerivativeElementary
open MeasureTheory
set_option autoImplicit false

private theorem fold_symmetric {R : ℝ} (hr : 0 ≤ R) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-R) R) :
    IntervalIntegrable (fun t => g (-t) + g t) volume 0 R ∧
    (∫ t in (0:ℝ)..R, g (-t) + g t) = ∫ t in -R..R, g t := by
  have hn : -R ≤ 0 := neg_nonpos.mpr hr
  have hl : IntervalIntegrable g volume (-R) 0 := hg.mono_set (by
    rw [Set.uIcc_of_le hn, Set.uIcc_of_le (hn.trans hr)]
    exact Set.Icc_subset_Icc le_rfl hr)
  have hu : IntervalIntegrable g volume 0 R := hg.mono_set (by
    rw [Set.uIcc_of_le hr, Set.uIcc_of_le (hn.trans hr)]
    exact Set.Icc_subset_Icc hn le_rfl)
  have hm : IntervalIntegrable (fun t => g (-t)) volume 0 R := by
    simpa only [neg_zero, neg_neg] using (IntervalIntegrable.iff_comp_neg).mp hl.symm
  refine ⟨hm.add hu, ?_⟩
  rw [intervalIntegral.integral_add hm hu, intervalIntegral.integral_comp_neg g, neg_zero,
    intervalIntegral.integral_add_adjacent_intervals hl hu]

/-- A single symmetric subinterval retains both signs of the original integrand. -/
theorem symmetric_second_mean {f g : ℝ → ℝ} {R : ℝ} (hr : 0 ≤ R)
    (hc : Continuous f) (he : ∀ t, f (-t) = f t) (hf : 0 ≤ f R)
    (hm : AntitoneOn f (Set.Icc 0 R)) (hg : IntervalIntegrable g volume (-R) R) :
    ∃ r ∈ Set.Icc 0 R, (∫ t in -R..R, f t * g t) = f 0 * ∫ t in -r..r, g t := by
  obtain ⟨r,hr',h⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    hr hf hm (fold_symmetric hr hg).1
  have hsub : IntervalIntegrable g volume (-r) r := hg.mono_set (by
    rw [Set.uIcc_of_le (neg_le_self hr'.1), Set.uIcc_of_le (neg_le_self hr)]
    exact Set.Icc_subset_Icc (neg_le_neg hr'.2) hr'.2)
  refine ⟨r,hr',?_⟩
  rw [← (fold_symmetric hr (hg.continuousOn_mul hc.continuousOn)).2,
    ← (fold_symmetric hr'.1 hsub).2, ← h]
  simp only [he, mul_add]

end FormalDerivativeElementary
