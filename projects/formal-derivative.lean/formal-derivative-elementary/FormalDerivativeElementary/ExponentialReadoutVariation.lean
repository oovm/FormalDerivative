module

public import FormalDerivativeElementary.ExponentialShiftPeak
import Mathlib.Tactic

public section

/-! One peak controls the largest coefficient; a uniform modulus controls variation for every nonpositive real frequency. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex Filter Topology
open scoped Classical

theorem expReadout_max_peak {S : Finset ℂ} (hs : S.Nonempty) {L : ℝ} (hL : 0 < L) :
    ∃ F : Finset ℝ, (∀ t ∈ F, t ∈ Set.Icc 0 L) ∧ ∃ k : ℝ, 0 < k ∧
      ∀ A : ℂ → ℂ, ∃ t ∈ F, ∀ z ∈ S, k * ‖A z‖ ≤ ‖expReadout S A t‖ := by
  let _ : Nonempty ↥S := hs.to_subtype
  choose F hF k hk h using fun z : ↥S => expReadout_peak z.property hL
  obtain ⟨z₀,_,hmin⟩ := univ.exists_min_image k univ_nonempty
  refine ⟨univ.biUnion F,?_,k z₀,hk z₀,?_⟩
  · intro t ht
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp ht
    exact hF z t hz
  intro A
  obtain ⟨w,hw,hmax⟩ := S.exists_max_image (fun z => ‖A z‖) hs
  obtain ⟨t,ht,hpeak⟩ := h ⟨w,hw⟩ A
  refine ⟨t,mem_biUnion.mpr ⟨⟨w,hw⟩,mem_univ _,ht⟩,fun z hz => ?_⟩
  exact (mul_le_mul (hmin ⟨w,hw⟩ (mem_univ _)) (hmax z hz)
    (norm_nonneg _) (hk _).le).trans hpeak

theorem expReadout_variation {S : Finset ℂ} (hx : ∀ z ∈ S, z.re ≤ 0)
    {k : ℝ} (hk : 0 < k) :
    ∃ η : ℝ, 0 < η ∧ ∀ (A : ℂ → ℂ) (M : ℝ), 0 ≤ M → (∀ z ∈ S, ‖A z‖ ≤ M) →
      ∀ t : ℝ, 0 ≤ t → ∀ h ∈ Set.Icc (0:ℝ) η,
      ‖expReadout S A (t+h) - expReadout S A t‖ ≤ k * M := by
  let V := fun h : ℝ => ∑ z ∈ S, ‖Complex.exp (z*h) - 1‖
  have hc : Continuous V := by unfold V; fun_prop
  have hv : V 0 < k := by simpa [V] using hk
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hc.continuousAt (x := 0) |>.preimage_mem_nhds (gt_mem_nhds hv))
  refine ⟨b/2,half_pos hab.2,?_⟩
  intro A M hM hA t ht h hh
  have hh' : V h < k := hsub ⟨hab.1.trans_le hh.1,hh.2.trans_lt (half_lt_self hab.2)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh'.le hM)
  rw [expReadout,expReadout,← sum_sub_distrib]
  unfold V
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
  have he : ‖Complex.exp (z*t)‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff,Complex.mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (hx z hz) ht
  rw [ofReal_add,mul_add,Complex.exp_add,show A z * (Complex.exp (z*t) * Complex.exp (z*h)) -
      A z * Complex.exp (z*t) = (Complex.exp (z*h)-1) * (A z * Complex.exp (z*t)) by ring,
      norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _) he).trans
    (hA z hz)) (norm_nonneg _)

end FormalDerivativeElementary
