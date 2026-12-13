module

public import FormalDerivativeElementary.ExponentialHalfTurn
import Mathlib.Tactic

public section

/-! Successive positive half-turns bound every negative reading by a positive reading at a bounded forward shift. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex
open scoped Classical

theorem expReadout_reverse {S : Finset ℂ} (hs : ∀ p ∈ S, p.im ≠ 0) :
    ∃ D C : ℝ, 0 ≤ D ∧ 0 < C ∧ ∀ (A : ℂ → ℂ) (t : ℝ),
      ∃ h ∈ Set.Icc (0:ℝ) D, -(expReadout S A t).re ≤ C * (expReadout S A (t+h)).re := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,1,le_rfl,one_pos,fun A t => ⟨0,⟨le_rfl,le_rfl⟩,by simp [expReadout]⟩⟩
  | @insert p S hp ih =>
    obtain ⟨d,a,hd,ha,he⟩ := exp_half_turn (hs p (mem_insert_self _ _))
    obtain ⟨D,C,hD,hC,hrev⟩ := ih (fun q hq => hs q (mem_insert_of_mem hq))
    refine ⟨D+d,(1+C+C*a)/a,by positivity,by positivity,?_⟩
    intro A t
    obtain ⟨h,hh,hh'⟩ := hrev
      (fun z => A z * (Complex.exp (z*d) - Complex.exp (p*d))) t
    rw [expReadout_positive_delete hp he,expReadout_positive_delete hp he] at hh'
    let f := fun x => (expReadout (insert p S) A (t+x)).re
    let F : Finset ℝ := {d,h,h+d}
    obtain ⟨u,hu,hm⟩ := F.exists_max_image f ⟨d,by simp [F]⟩
    have hm₁ := hm d (by simp [F])
    have hm₂ := hm h (by simp [F])
    have hm₃ := hm (h+d) (by simp [F])
    refine ⟨u,?_,?_⟩
    · have h₀ := hh.1
      have h₁ := hh.2
      simp only [F,mem_insert,mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> constructor <;> linarith
    rw [add_assoc t h d] at hh'
    change _ ≤ _ * f u
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    change -(f d + a * (expReadout (insert p S) A t).re) ≤ C * (f (h+d) + a * f h) at hh'
    linarith only [hh',hm₁,mul_le_mul_of_nonneg_left hm₂ (mul_pos hC ha).le,
      mul_le_mul_of_nonneg_left hm₃ hC.le]

end FormalDerivativeElementary
