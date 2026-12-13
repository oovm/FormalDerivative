module

public import FormalDerivativeElementary.NormalPrimitivePoly
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

public section

/-! Control the whole moving Gaussian interval by evaluating a single real polynomial. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Polynomial ProbabilityTheory MeasureTheory
open scoped NNReal

@[expose] noncomputable def normalWindowPoly (v : ℝ≥0) (b : ℝ) (n : ℕ) : ℝ[X] :=
  (normalPrimitivePoly v n).comp (X+C b) - normalPrimitivePoly v n

theorem normalWindowPoly_degree (v : ℝ≥0) (b : ℝ) (n : ℕ) :
    (normalWindowPoly v b n).natDegree ≤ 2*n := by
  unfold normalWindowPoly
  refine natDegree_sub_le _ _ |>.trans (max_le ?_ (normalPrimitivePoly_degree v n))
  exact natDegree_comp_le.trans (by simpa using normalPrimitivePoly_degree v n)

theorem normalPrimitivePoly_error {v : ℝ≥0} (hv : 1 ≤ (v:ℝ)) (n : ℕ)
    {x B : ℝ} (hx : |x| ≤ B) :
    |gaussianPDFReal 0 v x - (normalPrimitivePoly v n).derivative.eval x| ≤
      Real.exp (B^2/(v:ℝ)) / 2^n := by
  have hπ : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  have hs : 1 ≤ Real.sqrt (2 * Real.pi * v) :=
    Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hπ hv)
  rw [gaussianPDFReal,sub_zero,normalPrimitivePoly_derivative,← mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (2*Real.pi*v))⁻¹)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hs)).trans
  apply (exp_truncation_double _ n).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by positivity : 0 ≤ 2*(v:ℝ)),
    show 2*(x^2 / (2*(v:ℝ))) = x^2/(v:ℝ) by ring]
  exact div_le_div_of_nonneg_right (sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2) v.coe_nonneg

theorem normalWindowPoly_error {v : ℝ≥0} (hv : 1 ≤ (v:ℝ)) {b : ℝ} (hb : 0 ≤ b)
    (n : ℕ) {x B : ℝ} (hx : |x| + b ≤ B) :
    |normalWindow v b x - (normalWindowPoly v b n).eval x| ≤
      Real.exp (B^2/(v:ℝ)) / 2^n * b := by
  let P := normalPrimitivePoly v n
  have hi : IntervalIntegrable (fun t => P.derivative.eval t) volume x (x+b) :=
    P.derivative.continuous.intervalIntegrable _ _
  have hp : (normalWindowPoly v b n).eval x =
      ∫ t in x..x+b, P.derivative.eval t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => P.hasDerivAt t) hi]
    simp [P,normalWindowPoly,eval_comp]
  rw [hp,normalWindow,normalMass_sub,← intervalIntegral.integral_sub
    (integrable_gaussianPDFReal 0 v).intervalIntegrable hi,← Real.norm_eq_abs]
  have hh (t : ℝ) (ht : t ∈ Set.uIoc x (x+b)) :
      ‖gaussianPDFReal 0 v t - P.derivative.eval t‖ ≤ Real.exp (B^2/(v:ℝ)) / 2^n := by
    rw [Set.uIoc_of_le (le_add_of_nonneg_right hb)] at ht
    rw [Real.norm_eq_abs]
    exact normalPrimitivePoly_error hv n (abs_le.mpr
      ⟨by linarith only [hx,hb,ht.1,neg_le_abs x],by linarith only [hx,ht.2,le_abs_self x]⟩)
  simpa only [add_sub_cancel_left,abs_of_nonneg hb] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => gaussianPDFReal 0 v t - P.derivative.eval t) hh

end FormalDerivativeElementary
