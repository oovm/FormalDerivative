import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! A single Gaussian majorant on every bounded set of shifts. -/
namespace FormalDerivativeElementary
open Filter Topology Module
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

theorem summable_lattice_gaussian {c : ℝ} (hc : 0 < c) :
    Summable fun n : L => Real.exp (-c * ‖n‖^2) := by
  let r : ℝ := -(finrank ℤ L : ℝ) - 1
  have ht : Tendsto (fun n : L => ‖n‖) cofinite atTop := by
    rw [← cocompact_eq_cofinite]
    have hL : IsClosed (L : Set E) := L.toAddSubgroup.isClosed_of_discreteTopology
    exact (tendsto_norm_cocompact_atTop (E := E)).comp hL.isClosedEmbedding_subtypeVal.tendsto_cocompact
  refine (ZLattice.summable_norm_rpow L r (by unfold r; linarith)).of_norm_bounded_eventually ?_
  have h := (rexp_neg_quadratic_isLittleO_rpow_atTop (neg_lt_zero.mpr hc) 0 r).bound
    (zero_lt_one : (0 : ℝ) < 1)
  filter_upwards [ht.eventually h] with n hn
  simpa only [zero_mul, add_zero, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg n) r)]
    using hn

variable {f : E → ℂ} {c : ℝ}

theorem summable_lattice_of_gaussian (hc : 0 < c)
    (hf : ∀ x, ‖f x‖ ≤ Real.exp (-c * ‖x‖^2)) :
    Summable fun n : L => f n := by
  exact (summable_lattice_gaussian L hc).of_norm_bounded fun n => hf n

theorem continuous_lattice_periodization (h : Continuous f) (hc : 0 < c)
    (hf : ∀ x, ‖f x‖ ≤ Real.exp (-c * ‖x‖^2)) :
    Continuous fun x => ∑' n : L, f (n.val + x) := by
  rw [continuous_iff_continuousAt]
  intro x
  let R := ‖x‖ + 1
  have hs := (summable_lattice_gaussian L (half_pos hc)).mul_right (Real.exp (c * R^2))
  refine ContinuousOn.continuousAt (continuousOn_tsum
    (f := fun (n : L) y => f (n.val + y))
    (fun n => (h.comp (continuous_const.add continuous_id)).continuousOn) hs ?_)
      (Metric.ball_mem_nhds x zero_lt_one)
  intro n y hy
  have hy' : ‖y‖ ≤ R := by
    have ht := norm_sub_norm_le y x
    rw [Metric.mem_ball, dist_eq_norm] at hy
    unfold R
    linarith
  have hn : ‖n‖ ≤ ‖n.val + y‖ + R := by
    calc
      ‖n‖ = ‖n.val + y - y‖ := by rw [add_sub_cancel_right]; rfl
      _ ≤ _ := (norm_sub_le _ _).trans (by gcongr)
  have hb : ‖n‖^2 ≤ 2 * (‖n.val + y‖^2 + R^2) := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖n.val + y‖ - R)]
  refine (hf _).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hb hc.le]

end FormalDerivativeElementary
