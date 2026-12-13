module

public import FormalDerivativeElementary.ExpTruncationDouble
public import FormalDerivativeElementary.NormalLogWindow
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

public section

/-! An explicit primitive for the truncated Gaussian density; no choice of quadrature nodes is needed. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Polynomial ProbabilityTheory
open scoped NNReal

@[expose] noncomputable def normalPrimitivePoly (v : ℝ≥0) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ range n, C ((Real.sqrt (2 * Real.pi * v))⁻¹ *
    ((-1 / (2*(v:ℝ)))^j / (j.factorial:ℝ)) / ((2*j+1:ℕ):ℝ)) * X^(2*j+1)

theorem normalPrimitivePoly_degree (v : ℝ≥0) (n : ℕ) :
    (normalPrimitivePoly v n).natDegree ≤ 2*n := by
  unfold normalPrimitivePoly
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  apply natDegree_mul_le.trans
  rw [natDegree_C,natDegree_X_pow]
  have := mem_range.mp hj
  omega

theorem normalPrimitivePoly_derivative (v : ℝ≥0) (n : ℕ) (x : ℝ) :
    (normalPrimitivePoly v n).derivative.eval x =
      (Real.sqrt (2 * Real.pi * v))⁻¹ *
        ∑ j ∈ range n, (-(x^2)/(2*(v:ℝ)))^j / (j.factorial:ℝ) := by
  unfold normalPrimitivePoly
  rw [derivative_sum,eval_finsetSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derivative_C_mul,derivative_X_pow,eval_mul,eval_C,eval_mul,eval_C,eval_pow,eval_X]
  rw [Nat.add_sub_cancel, pow_mul,show -(x^2)/(2*(v:ℝ)) = (-1/(2*(v:ℝ))) * x^2 by ring,
    mul_pow]
  have hn : ((2*j+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp

end FormalDerivativeElementary
