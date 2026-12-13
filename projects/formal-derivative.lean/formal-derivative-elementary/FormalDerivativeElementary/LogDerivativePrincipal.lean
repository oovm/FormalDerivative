module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic

public section

/-! The negative logarithmic derivative sees the signed order even after analytic subtraction. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter Topology

theorem corrected_logDeriv_principal {f A : ℂ → ℂ} {x : ℂ} {m : ℤ}
    (hf : MeromorphicAt f x) (hm : meromorphicOrderAt f x = m) (hA : AnalyticAt ℂ A x) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R x ∧
      ∀ᶠ z in 𝓝[≠] x, -logDeriv f z - A z = -(m:ℂ) / (z-x) + R z := by
  obtain ⟨g,hg,hgx,he⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hm
  have he' : f =ᶠ[𝓝[≠] x] (fun z => (z - x)^m) * g := by
    simpa only [Filter.EventuallyEq, Pi.mul_apply, smul_eq_mul] using he
  refine ⟨fun z => -logDeriv g z - A z, (hg.deriv.div hg hgx).neg.sub hA, ?_⟩
  filter_upwards [logDeriv_congr_nhdsNE he', self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (hg.continuousAt.eventually_ne hgx),
    eventually_nhdsWithin_of_eventually_nhds hg.eventually_analyticAt] with z hz hzx hgz haz
  have hn : z-x ≠ 0 := sub_ne_zero.mpr hzx
  have hd := (hasDerivAt_id' z).sub_const x
  have hd' : DifferentiableAt ℂ (fun y => (y-x)^m) z :=
    hd.differentiableAt.zpow (Or.inl hn)
  rw [hz, logDeriv_mul (f := fun y : ℂ => (y-x)^m) (g := g) z (zpow_ne_zero m hn) hgz hd' haz.differentiableAt,
    logDeriv_fun_zpow hd.differentiableAt m]
  have hu : logDeriv (fun y : ℂ => y-x) z = 1/(z-x) := by rw [logDeriv_apply,hd.deriv]
  rw [hu]
  ring

theorem principal_part_limit {F R : ℂ → ℂ} {x a : ℂ} (hR : AnalyticAt ℂ R x)
    (h : ∀ᶠ z in 𝓝[≠] x, F z = a / (z-x) + R z) :
    Tendsto (fun z => (z-x)*F z) (𝓝[≠] x) (𝓝 a) := by
  have ht : Tendsto (fun z => a + (z-x)*R z) (𝓝[≠] x) (𝓝 a) := by
    have hc : ContinuousAt (fun z => a + (z-x)*R z) x :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hR.continuousAt)
    simpa using hc.continuousWithinAt (s := {x}ᶜ) |>.tendsto
  refine ht.congr' ?_
  filter_upwards [h,self_mem_nhdsWithin] with z hz hzx
  have hn : z-x ≠ 0 := sub_ne_zero.mpr hzx
  rw [hz,mul_add,mul_div_cancel₀ _ hn]

end FormalDerivativeElementary
