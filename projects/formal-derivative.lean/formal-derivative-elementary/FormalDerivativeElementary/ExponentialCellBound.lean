module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

public section

/-! One-sided exponential comparison for bounded scores under a finite subprobability. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- A one-sided bound suffices because the contributions are nonnegative. -/
theorem exp_neg_cell_bound {x d : ℝ} (hx : 0 ≤ x) (hd : x ≤ d) :
    Real.exp (-x) ≤ 1 - (1-d)*x := by
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h : 1 ≤ (1+x)*(1-(1-d)*x) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd) hx,
      mul_nonneg (hx.trans hd) (sq_nonneg x)]
  have ha : 0 ≤ 1-(1-d)*x := by
    by_contra! hn
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1+x) hn.le]
  nlinarith only [h,mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) ha]

/-- Include missing probability at zero payoff. Every lift does at least
as well as that extra choice on every test. -/
theorem exp_neg_cell_mean {α : Type*} (A : Finset α) (p X : α → ℝ)
    {t D : ℝ} (hl : 0 ≤ t) (hp : ∀ a ∈ A, 0 ≤ p a)
    (hb : ∀ a ∈ A, X a ∈ Set.Icc (0:ℝ) D) :
    (1 - ∑ a ∈ A, p a) + ∑ a ∈ A, p a * Real.exp (-(t*X a)) ≤
      Real.exp (-(t*(1-t*D) * ∑ a ∈ A, p a * X a)) := by
  have he : (∑ a ∈ A, p a * Real.exp (-(t*X a))) ≤
      ∑ a ∈ A, (p a - t*(1-t*D)*(p a * X a)) := by
    refine sum_le_sum fun a ha => ?_
    have hx := hb a ha
    exact (mul_le_mul_of_nonneg_left
      (exp_neg_cell_bound (mul_nonneg hl hx.1) (mul_le_mul_of_nonneg_left hx.2 hl))
      (hp a ha)).trans_eq (by ring)
  rw [sum_sub_distrib,← mul_sum] at he
  exact le_trans (by linarith only [he] : _ ≤ -(t*(1-t*D) * ∑ a ∈ A, p a * X a) + 1)
    (Real.add_one_le_exp _)

end FormalDerivativeElementary
