module

public import FormalDerivativeElementary.RectangleLogEdges
import Mathlib.Tactic

public section

/-! The logarithm jumps by opposite half-turns at the two left corners, fixing the sign of the residue. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex MeasureTheory Filter Topology
open scoped Real

theorem rectLoop_inv {l r d u : ℝ} {p : ℂ}
    (hp : p ∈ Set.Ioo l r ×ℂ Set.Ioo d u) :
    rectLoop l r d u (fun z => (z-p)⁻¹) = 2 * π * I := by
  have hu : 0 < (verticalPoint l u - p).im := by
    rw [sub_im,verticalPoint_im]; exact sub_pos.mpr hp.2.2
  have hd : (verticalPoint l d - p).im < 0 := by
    rw [sub_im,verticalPoint_im]; exact sub_neg.mpr hp.2.1
  rw [rectLoop,horizontal_edge_inv p hp.2.1.ne,horizontal_edge_inv p hp.2.2.ne',
    vertical_edge_inv p hp.1.2,left_edge_inv p hp.1.1]
  simp only [Complex.log,norm_neg,arg_neg_eq_arg_sub_pi_of_im_pos hu,
    arg_neg_eq_arg_add_pi_of_im_neg hd,ofReal_add,ofReal_sub]
  ring

theorem rectLoop_principal {l r d u : ℝ} {p : ℂ}
    (hp : p ∈ Set.Ioo l r ×ℂ Set.Ioo d u) (a : ℂ) :
    rectLoop l r d u (fun z => a/(z-p)) = 2 * π * I * a := by
  rw [← rectLoop_inv hp]
  simp only [rectLoop,div_eq_mul_inv,intervalIntegral.integral_const_mul]
  ring

end FormalDerivativeElementary
