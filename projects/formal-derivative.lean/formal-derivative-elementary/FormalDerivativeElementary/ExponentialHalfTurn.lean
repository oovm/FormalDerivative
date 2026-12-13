module

public import FormalDerivativeElementary.ExponentialShiftDifference
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

public section

/-! A positive forward shift turns a nonreal exponential into a negative real multiple of itself. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex
open scoped Real Classical

theorem exp_half_turn {p : ℂ} (hp : p.im ≠ 0) :
    ∃ d a : ℝ, 0 < d ∧ 0 < a ∧ Complex.exp (p*d) = -(a:ℂ) := by
  let d := π / |p.im|
  have hpos : 0 < d := div_pos Real.pi_pos (abs_pos.mpr hp)
  refine ⟨d,Real.exp (p.re*d),hpos,Real.exp_pos _,?_⟩
  have hsplit : p*d = ((p.re*d:ℝ):ℂ) + ((p.im*d:ℝ):ℂ)*I := by
    rw [ofReal_mul,ofReal_mul]
    linear_combination (d:ℂ) * (Complex.re_add_im p).symm
  have hπ : p.im*d = π ∨ p.im*d = -π := by
    unfold d
    rcases lt_or_gt_of_ne hp with h | h
    · right
      rw [abs_of_neg h]
      field_simp
    · left
      rw [abs_of_pos h]
      field_simp
  rw [hsplit,Complex.exp_add,Complex.ofReal_exp]
  rcases hπ with h | h
  · rw [h,Complex.exp_pi_mul_I,mul_neg_one]
  · rw [h,Complex.ofReal_neg,neg_mul,Complex.exp_neg_pi_mul_I,mul_neg_one]

theorem expReadout_positive_delete {S : Finset ℂ} {p : ℂ} (hp : p ∉ S)
    {a d : ℝ} (he : Complex.exp (p*d) = -(a:ℂ)) (A : ℂ → ℂ) (t : ℝ) :
    (expReadout S (fun z => A z * (Complex.exp (z*d) - Complex.exp (p*d))) t).re =
      (expReadout (insert p S) A (t+d)).re + a * (expReadout (insert p S) A t).re := by
  rw [expReadout_delete hp,he,neg_mul,sub_neg_eq_add,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

end FormalDerivativeElementary
