import FormalDerivativeRiemann.DedekindKernelSmooth
import Mathlib.Analysis.Calculus.MeanValue

/-!
# 从局部高阶导数界得到余类差分界
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset Metric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 660000

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype R]

theorem residueDiff_derivative_bound (v : R → E) {f : E → ℂ} (x : E)
    {δ C : ℝ} (hδ : 0 ≤ δ) (hv : ∀ r, ‖v r‖ ≤ δ) (k : ℕ)
    (hf : ∀ y ∈ closedBall x δ, ContDiffAt ℝ ∞ f y)
    (hb : ∀ y ∈ closedBall x δ, ‖iteratedFDeriv ℝ (k+1) f y‖ ≤ C) :
    ContDiffAt ℝ ∞ (residueDiff v f) x ∧
    ‖iteratedFDeriv ℝ k (residueDiff v f) x‖ ≤ C * ∑ r, ‖v r‖ := by
  have hx := mem_closedBall_self (x := x) hδ
  have hm (r : R) : v r + x ∈ closedBall x δ := by
    simpa [mem_closedBall, dist_eq_norm] using hv r
  have hg (r : R) : ContDiffAt ℝ ∞ (fun y => f (v r + y)) x :=
    (hf _ (hm r)).comp x (contDiffAt_const.add contDiffAt_id)
  have hd (r : R) : ContDiffAt ℝ ∞ (fun y => f y - f (v r + y)) x :=
    (hf _ hx).sub (hg r)
  refine ⟨ContDiffAt.sum (fun r _ => hd r), ?_⟩
  unfold residueDiff
  rw [iteratedFDeriv_fun_sum_apply (f := fun r y => f y - f (v r + y))
    (fun r _ => (hd r).of_le (by simp)), Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro r _
  change ‖iteratedFDeriv ℝ k (f - (fun y => f (v r + y))) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply (i := k) ((hf _ hx).of_le (by simp))
    ((hg r).of_le (by simp)), iteratedFDeriv_comp_add_left, norm_sub_rev]
  have hmv := (convex_closedBall x δ).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := iteratedFDeriv ℝ k f) (C := C)
    (fun y hy => ((hf y hy).of_le (show (↑(k+1) : WithTop ℕ∞) ≤ ∞ by simp)).differentiableAt_iteratedFDeriv (Nat.cast_lt.2 k.lt_succ_self))
    (fun y hy => by rw [norm_fderiv_iteratedFDeriv]; exact hb y hy) hx (hm r)
  simpa only [add_sub_cancel_right] using hmv

/-- All intermediate shifts are in the ball of radius kδ. The gain per difference
is the sum of the lengths of the actual shifts, with no global smoothness hypothesis. -/
theorem residueDiff_iterate_bound (v : R → E) (x : E)
    {δ : ℝ} (hδ : 0 ≤ δ) (hv : ∀ r, ‖v r‖ ≤ δ) (k : ℕ) {f : E → ℂ} {C : ℝ}
    (hf : ∀ y ∈ closedBall x (k * δ), ContDiffAt ℝ ∞ f y)
    (hb : ∀ y ∈ closedBall x (k * δ), ‖iteratedFDeriv ℝ k f y‖ ≤ C) :
    ‖(residueDiff v)^[k] f x‖ ≤ C * (∑ r, ‖v r‖)^k := by
  induction k generalizing f C with
  | zero =>
    simpa only [Function.iterate_zero_apply, pow_zero, mul_one, norm_iteratedFDeriv_zero]
      using hb x (mem_closedBall_self (by simp))
  | succ k ih =>
    have hstep (y : E) (hy : y ∈ closedBall x (k * δ)) :
        ContDiffAt ℝ ∞ (residueDiff v f) y ∧
        ‖iteratedFDeriv ℝ k (residueDiff v f) y‖ ≤ C * ∑ r, ‖v r‖ := by
      have hsub : closedBall y δ ⊆ closedBall x ((↑(k+1) : ℝ) * δ) := by
        intro z hz
        rw [mem_closedBall] at hy hz ⊢
        push_cast
        nlinarith [dist_triangle z y x]
      exact residueDiff_derivative_bound v y hδ hv k (fun z hz => hf z (hsub hz))
        (fun z hz => hb z (hsub hz))
    rw [Function.iterate_succ_apply, pow_succ', ← mul_assoc]
    exact ih (fun y hy => (hstep y hy).1) (fun y hy => (hstep y hy).2)

end FormalDerivativeRiemann.Dedekind
