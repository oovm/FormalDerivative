module

public import FormalDerivativeElementary.ExponentialPositivePeak
import Mathlib.Tactic

public section

/-! Uniformly accurate real readings near a nonreal exponential spectrum stay positive throughout a fixed subinterval. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex
open scoped Classical

theorem expReadout_positive_interval {S : Finset ℂ} (hx : ∀ p ∈ S, p.re ≤ 0)
    (hi : ∀ p ∈ S, p.im ≠ 0) {z : ℂ} (hz : z ∈ S) :
    ∃ L η k : ℝ, 1 ≤ L ∧ 0 < η ∧ 0 < k ∧ ∀ A : ℂ → ℂ,
    (∀ t ∈ Set.Icc (0:ℝ) 1, ∃ X : ℝ, ‖(X:ℂ) - expReadout S A t‖ ≤ k * ‖A z‖) →
    ∃ t : ℝ, 0 ≤ t ∧ t+η ≤ L ∧ ∀ h ∈ Set.Icc (0:ℝ) η, ∀ X : ℝ,
      ‖(X:ℂ) - expReadout S A (t+h)‖ ≤ k * ‖A z‖ → k * ‖A z‖ ≤ X := by
  have hs : S.Nonempty := ⟨z,hz⟩
  obtain ⟨D,k,hD,hk,hpeak⟩ := expReadout_positive_peak hs hi
  obtain ⟨η,hη,hvar⟩ := expReadout_variation hx hk
  refine ⟨max 1 (D+η),η,k,le_max_left _ _,hη,hk,?_⟩
  intro A hreal
  obtain ⟨w,hw,hmax⟩ := S.exists_max_image (fun w => ‖A w‖) hs
  have hsmall := mul_le_mul_of_nonneg_left (hmax z hz) hk.le
  obtain ⟨t,ht,hp⟩ := hpeak A ‖A w‖ ⟨w,hw,rfl⟩ (fun s h => by
    obtain ⟨X,hX⟩ := hreal s h
    exact ⟨X,hX.trans hsmall⟩)
  refine ⟨t,ht.1,(add_le_add_left ht.2 η).trans (le_max_right _ _),?_⟩
  intro h hh X hX
  have hv := hvar A ‖A w‖ (norm_nonneg _) hmax t ht.1 h hh
  have ha := (Complex.abs_re_le_norm _).trans (hX.trans hsmall)
  have hb := (Complex.abs_re_le_norm _).trans hv
  rw [sub_re,ofReal_re] at ha
  rw [sub_re] at hb
  exact hsmall.trans (by linarith only [hp,(abs_le.mp ha).1,(abs_le.mp hb).1])

end FormalDerivativeElementary
