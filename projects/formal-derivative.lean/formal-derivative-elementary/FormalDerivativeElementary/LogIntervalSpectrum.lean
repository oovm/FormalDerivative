module

public import FormalDerivativeElementary.NormalWindowTransform
import Mathlib.Tactic

public section

/-! The interval factor keeps every point in the open left half-plane and respects conjugation and the real sign. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

theorem logIntervalFactor_conj (b : ℝ) (z : ℂ) :
    logIntervalFactor b (conj z) = conj (logIntervalFactor b z) := by
  by_cases h : z = 0
  · simp [h, logIntervalFactor_zero]
  rw [logIntervalFactor_eq b (by simpa using h : conj z ≠ 0),
    logIntervalFactor_eq b h]
  simp [← Complex.exp_conj]

theorem logIntervalFactor_ne_zero {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z.re < 0) :
    logIntervalFactor b z ≠ 0 := by
  have hn : z ≠ 0 := fun h => by simp [h] at hz
  rw [logIntervalFactor_eq b hn]
  refine div_ne_zero (sub_ne_zero.mpr ?_) hn
  have ht : 1 < ‖Complex.exp (-z * b)‖ := by
    rw [Complex.norm_exp,Real.one_lt_exp_iff,Complex.mul_re,Complex.neg_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_pos (neg_pos.mpr hz) hb
  intro h
  rw [← h,norm_one] at ht
  exact lt_irrefl _ ht

theorem logIntervalFactor_real_pos {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z.re < 0)
    (hi : z.im = 0) : 0 < (logIntervalFactor b z).re := by
  have hn : z ≠ 0 := fun h => by simp [h] at hz
  have he : (z.re : ℂ) = z := Complex.ext rfl (by simp [hi])
  have hp : 0 < (1 - Real.exp (-z.re*b)) / z.re :=
    div_pos_of_neg_of_neg (sub_neg.mpr (Real.one_lt_exp_iff.mpr (mul_pos (neg_pos.mpr hz) hb))) hz
  rw [logIntervalFactor_eq b hn]
  have heq : (( (1 - Real.exp (-z.re*b)) / z.re : ℝ) : ℂ) =
      (1 - Complex.exp (-z * b)) / z := by
    rw [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp,
      Complex.ofReal_mul,Complex.ofReal_neg,he]
  rw [← heq,Complex.ofReal_re]
  exact hp

end FormalDerivativeElementary
