module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic

public section

/-! Extend the remainder of a simple pole and keep the punctured limits at every other point. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex MeasureTheory Filter Topology
open scoped Real

theorem removeSimplePart {f : ℂ → ℂ} {p a : ℂ}
    (hd : ∀ᶠ z in 𝓝[≠] p, AnalyticAt ℂ f z)
    (hl : Tendsto (fun z => (z-p)*f z) (𝓝[≠] p) (𝓝 a)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ ∀ z ≠ p, g z = f z - a/(z-p) := by
  let F := Function.update (fun z => (z-p)*f z) p a
  have hF : AnalyticAt ℂ F p := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [hd,self_mem_nhdsWithin] with z hz hzp
      have he : F =ᶠ[𝓝 z] (fun w => (w-p)*f w) := by
        filter_upwards [isOpen_ne.mem_nhds (show z ≠ p from hzp)] with w hw
        exact Function.update_of_ne hw _ _
      exact (((analyticAt_id.sub analyticAt_const).mul hz).congr he.symm).differentiableAt
    · exact continuousAt_update_same.mpr hl
  refine ⟨dslope F p,hF.dslope p,?_⟩
  intro z hz
  rw [dslope_of_ne _ hz,slope_def_field]
  simp only [F,Function.update_self,Function.update_of_ne hz]
  field_simp [sub_ne_zero.mpr hz]

theorem otherSimplePart_limit {f g : ℂ → ℂ} {p a z b : ℂ} (hz : z ≠ p)
    (he : ∀ w ≠ p, g w = f w - a/(w-p))
    (hl : Tendsto (fun w => (w-z)*f w) (𝓝[≠] z) (𝓝 b)) :
    Tendsto (fun w => (w-z)*g w) (𝓝[≠] z) (𝓝 b) := by
  have hc : ContinuousAt (fun w => (w-z)*(a/(w-p))) z :=
    (continuousAt_id.sub continuousAt_const).mul
      (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hz))
  have h := hl.sub (hc.continuousWithinAt (s := {z}ᶜ)).tendsto
  simp only [sub_self,zero_mul,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hz)] with w hw
  rw [he w hw,mul_sub]

end FormalDerivativeElementary
