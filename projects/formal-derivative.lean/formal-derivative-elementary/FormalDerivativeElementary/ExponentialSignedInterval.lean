module

public import FormalDerivativeElementary.ExponentialReadoutVariation
import Mathlib.Tactic

public section

/-! A complex peak forces all nearby real approximations to have the same sign on an interval of fixed width. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex
open scoped Classical

theorem real_near_complex_sign (P : ℂ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ X r : ℝ, 6*r ≤ ‖P‖ →
      ‖(X:ℂ) - P‖ ≤ 2*r → r ≤ s*X := by
  have h (X r : ℝ) (hp : 6*r ≤ ‖P‖) (hd : ‖(X:ℂ) - P‖ ≤ 2*r) :
      4*r ≤ |X| ∧ |X-P.re| ≤ 2*r := by
    have ht := norm_sub_le_norm_sub_add_norm_sub P (X:ℂ) 0
    rw [sub_zero,sub_zero,norm_sub_rev P (X:ℂ),Complex.norm_real,Real.norm_eq_abs] at ht
    exact ⟨by linarith only [ht,hd,hp],by simpa only [sub_re,ofReal_re] using
      (Complex.abs_re_le_norm ((X:ℂ) - P)).trans hd⟩
  by_cases hp : 0 ≤ P.re
  · refine ⟨1,.inl rfl,?_⟩
    intro X r hP hd
    obtain ⟨h₁,h₂⟩ := h X r hP hd
    rcases le_abs.mp h₁ with h₃ | h₃ <;> linarith [abs_le.mp h₂ |>.1, norm_nonneg ((X:ℂ)-P)]
  refine ⟨-1,.inr rfl,?_⟩
  intro X r hP hd
  obtain ⟨h₁,h₂⟩ := h X r hP hd
  rcases le_abs.mp h₁ with h₃ | h₃ <;> linarith [abs_le.mp h₂ |>.2, norm_nonneg ((X:ℂ)-P)]

theorem expReadout_signed_interval {S : Finset ℂ} (hx : ∀ z ∈ S, z.re ≤ 0)
    {z : ℂ} (hz : z ∈ S) {L : ℝ} (hL : 0 < L) :
    ∃ η k : ℝ, 0 < η ∧ 0 < k ∧ ∀ A : ℂ → ℂ,
    ∃ t s : ℝ, 0 ≤ t ∧ t+η ≤ L ∧ (s = 1 ∨ s = -1) ∧
      ∀ h ∈ Set.Icc (0:ℝ) η, ∀ X : ℝ,
        ‖(X:ℂ) - expReadout S A (t+h)‖ ≤ k * ‖A z‖ → k * ‖A z‖ ≤ s*X := by
  have hs : S.Nonempty := ⟨z,hz⟩
  obtain ⟨F,hF,q,hq,hpeak⟩ := expReadout_max_peak hs (half_pos hL)
  have hk : 0 < q/6 := by positivity
  obtain ⟨η,hη,hvar⟩ := expReadout_variation hx hk
  refine ⟨min η (L/2),q/6,lt_min hη (half_pos hL),hk,?_⟩
  intro A
  obtain ⟨w,hw,hmax⟩ := S.exists_max_image (fun w => ‖A w‖) hs
  obtain ⟨t,ht,hp⟩ := hpeak A
  obtain ⟨s,hs',hsign⟩ := real_near_complex_sign (expReadout S A t)
  refine ⟨t,s,(hF t ht).1,by linarith only [(hF t ht).2,min_le_right η (L/2)],hs',?_⟩
  intro h hh X hX
  have hsmall := mul_le_mul_of_nonneg_left (hmax z hz) hk.le
  have hv := hvar A ‖A w‖ (norm_nonneg _) hmax t (hF t ht).1 h
    ⟨hh.1,hh.2.trans (min_le_left _ _)⟩
  refine hsmall.trans (hsign X _ (by linarith only [hp w hw]) ?_)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (expReadout S A (t+h)) _).trans ?_
  rw [two_mul]
  exact add_le_add (hX.trans hsmall) hv

end FormalDerivativeElementary
