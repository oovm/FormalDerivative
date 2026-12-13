import FormalDerivativeRiemann.RationalContinuation

/-! Remove the simple pole of the classical zeta function by a divided difference of its normalized product. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable def rationalPoleProduct : ℂ → ℂ :=
  Function.update (fun s : ℂ => (s-1)*riemannZeta s) 1 1

theorem rationalPoleProduct_analytic (z : ℂ) : AnalyticAt ℂ rationalPoleProduct z := by
  have hd (w : ℂ) (hw : w ≠ 1) : AnalyticAt ℂ rationalPoleProduct w := by
    have hg : AnalyticAt ℂ (fun z : ℂ => z-1) w := analyticAt_id.sub analyticAt_const
    refine (hg.mul (analyticOn_riemannZeta w hw)).congr ?_
    filter_upwards [eventually_ne_nhds hw] with u hu
    change (u-1) * riemannZeta u = rationalPoleProduct u
    rw [rationalPoleProduct, Function.update_of_ne hu]
  rcases eq_or_ne z 1 with rfl|hz
  · refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw using (hd w hw).differentiableAt
    · simpa only [rationalPoleProduct,continuousAt_update_same] using riemannZeta_residue_one
  · exact hd z hz

noncomputable def rationalFinitePart : ℂ → ℂ := dslope rationalPoleProduct 1

theorem rationalFinitePart_analytic (z : ℂ) : AnalyticAt ℂ rationalFinitePart z :=
  (rationalPoleProduct_analytic z).dslope 1

theorem rationalFinitePart_eq {s : ℂ} (hs : s ≠ 1) :
    rationalFinitePart s = riemannZeta s - 1/(s-1) := by
  rw [rationalFinitePart,dslope_of_ne _ hs,slope_def_field,rationalPoleProduct,
    Function.update_of_ne hs,Function.update_self]
  have hn := sub_ne_zero.mpr hs
  field_simp

end FormalDerivativeRiemann.Dedekind
