module

public import FormalDerivativeElementary.ExponentialReadoutVariation
public import FormalDerivativeElementary.ExponentialReverse
import Mathlib.Tactic

public section

/-! A spectrum off the real axis with accurate real observations must achieve a positive peak on a bounded interval. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex
open scoped Classical

theorem expReadout_positive_peak {S : Finset ℂ} (hs : S.Nonempty)
    (hi : ∀ p ∈ S, p.im ≠ 0) :
    ∃ L k : ℝ, 0 < L ∧ 0 < k ∧ ∀ (A : ℂ → ℂ) (M : ℝ),
    (∃ z ∈ S, M = ‖A z‖) →
    (∀ t ∈ Set.Icc (0:ℝ) 1, ∃ X : ℝ, ‖(X:ℂ) - expReadout S A t‖ ≤ k*M) →
      ∃ t ∈ Set.Icc (0:ℝ) L, 3*(k*M) ≤ (expReadout S A t).re := by
  obtain ⟨D,C,hD,hC,hrev⟩ := expReadout_reverse hi
  obtain ⟨F,hF,q,hq,hmax⟩ := expReadout_max_peak hs zero_lt_one
  let k := q / (6*(1+C))
  have hk : 0 < k := by unfold k; positivity
  refine ⟨1+D,k,by positivity,hk,?_⟩
  intro A M hM hreal
  obtain ⟨z,hz,rfl⟩ := hM
  obtain ⟨t,ht,hp⟩ := hmax A
  obtain ⟨X,hX⟩ := hreal t (hF t ht)
  let P := expReadout S A t
  let B := k * ‖A z‖
  have hB : 0 ≤ B := mul_nonneg hk.le (norm_nonneg _)
  have hqB : 6*(1+C)*B = q*‖A z‖ := by
    unfold B k
    field_simp
  have hnorm : ‖P‖ ≤ B + |X| := by
    have h := norm_sub_le_norm_sub_add_norm_sub P (X:ℂ) 0
    rw [sub_zero,sub_zero,norm_sub_rev P (X:ℂ),Complex.norm_real,Real.norm_eq_abs] at h
    exact h.trans (add_le_add hX le_rfl)
  have hre : |X-P.re| ≤ B := by
    simpa only [sub_re,ofReal_re] using (Complex.abs_re_le_norm ((X:ℂ) - P)).trans hX
  have hbig : q * ‖A z‖ ≤ ‖P‖ := hp z hz
  by_cases hx : 0 ≤ X
  · refine ⟨t,⟨(hF t ht).1,(hF t ht).2.trans (le_add_of_nonneg_right hD)⟩,?_⟩
    rw [abs_of_nonneg hx] at hnorm
    change 3*B ≤ P.re
    linarith only [hnorm,hbig,hqB,(abs_le.mp hre).2,hB,mul_nonneg hC.le hB]
  obtain ⟨h,hh,hrev'⟩ := hrev A t
  refine ⟨t+h,⟨add_nonneg (hF t ht).1 hh.1,add_le_add (hF t ht).2 hh.2⟩,?_⟩
  rw [abs_of_neg (not_le.mp hx)] at hnorm
  apply le_of_mul_le_mul_left _ hC
  refine le_trans ?_ hrev'
  change C*(3*B) ≤ -P.re
  linarith only [hnorm,hbig,hqB,(abs_le.mp hre).1,hB,mul_nonneg hC.le hB]

end FormalDerivativeElementary
