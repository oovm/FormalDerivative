module

public import FormalDerivativeElementary.NormalWindowTransform
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

public section

/-! The integral value removes the apparent pole in the interval transform at zero. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter Topology

theorem logIntervalFactor_analytic (b : ℝ) (z : ℂ) :
    AnalyticAt ℂ (logIntervalFactor b) z := by
  have ha : ∀ w : ℂ, w ≠ 0 → AnalyticAt ℂ (logIntervalFactor b) w := by
    intro w hw
    have h : AnalyticAt ℂ (fun s : ℂ => (1 - Complex.exp (-s * b)) / s) w :=
      (analyticAt_const.sub (analyticAt_id.neg.mul analyticAt_const).cexp).div
        analyticAt_id hw
    apply h.congr
    filter_upwards [isOpen_ne.mem_nhds hw] with s hs
    exact (logIntervalFactor_eq b hs).symm
  by_cases hz : z = 0
  · subst z
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (ha w hw).differentiableAt
    · have hc : Continuous (logIntervalFactor b) := by
        unfold logIntervalFactor
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (s : ℂ) (t : ℝ) => Complex.exp (-s*t)) (by unfold Function.uncurry; fun_prop) _ _
      exact hc.continuousAt
  exact ha z hz

end FormalDerivativeElementary
