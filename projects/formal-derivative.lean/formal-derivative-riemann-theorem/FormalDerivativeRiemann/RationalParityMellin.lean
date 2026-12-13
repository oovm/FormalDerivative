import FormalDerivativeRiemann.RationalParityBlend

/-! Positive mass on (1,2) rules out the simultaneous Mellin vanishing forced by a real zeta zero. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

open FormalDerivativeRiemann.ClassicalZeta MeasureTheory

theorem parity_mellin_pos {s : ℝ} (hs : 0 < s) :
    0 < (mellin (floorBlend parityCoeff parityDilation) (-(s:ℂ))).re := by
  let g (t : ℝ) := (t:ℂ) ^ (-(s:ℂ)-1) • floorBlend parityCoeff parityDilation t
  have hi : IntegrableOn g (Set.Ioi 0) volume :=
    floorBlend_convergent parity_dilation_range parity_balanced (s := (s:ℂ)) hs
  have he (t : ℝ) (ht : 0 < t) : (g t).re =
      t^(-s-1) * ((⌊t⌋₊ : ℝ) - 2 * (⌊t/2⌋₊ : ℝ)) := by
    unfold g
    rw [parity_value,smul_eq_mul,← ofReal_neg,← ofReal_one,← ofReal_sub,
      ← ofReal_cpow ht.le,← ofReal_mul,ofReal_re]
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun t => (g t).re := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    change 0 ≤ (g t).re
    rw [he t ht]
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (parity_floor_nonneg ht)
  change 0 < (∫ t in Set.Ioi (0:ℝ), g t).re
  have hreal : (∫ t in Set.Ioi (0:ℝ), (g t).re) = (∫ t in Set.Ioi (0:ℝ), g t).re :=
    integral_re hi
  have hri : IntegrableOn (fun t => (g t).re) (Set.Ioi 0) volume := hi.re
  rw [← hreal, setIntegral_pos_iff_support_of_nonneg_ae hn hri]
  refine lt_of_lt_of_le (show 0 < volume (Set.Ioo (1:ℝ) 2) from
    isOpen_Ioo.measure_pos _ (Set.nonempty_Ioo.mpr (by norm_num))) (measure_mono ?_)
  intro t ht
  have ht' := zero_lt_one.trans ht.1
  refine ⟨?_,ht'⟩
  change (g t).re ≠ 0
  rw [he t ht', parity_floor_one ht, mul_one]
  exact (Real.rpow_pos_of_pos ht' _).ne'

theorem rational_zeta_real_nonzero {s : ℝ} (hs : 0 < s) : riemannZeta (s:ℂ) ≠ 0 := by
  intro hz
  have h := floorBlend_vanishes_at_zero parity_dilation_range parity_balanced
    (ρ := (s:ℂ)) hs hz
  have hp := parity_mellin_pos hs
  rw [h,zero_re] at hp
  exact lt_irrefl _ hp

end FormalDerivativeRiemann.Dedekind
