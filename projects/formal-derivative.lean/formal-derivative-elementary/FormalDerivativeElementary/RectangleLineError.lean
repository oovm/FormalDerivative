module

public import FormalDerivativeElementary.RectangleResidues
import Mathlib.Tactic

public section

/-! Recover the normalized right vertical line with explicit lengths of all three remaining sides. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex MeasureTheory Filter Topology
open scoped Real

theorem rectLoop_line_error {l r H L U : ℝ} (hx : l ≤ r) (hH : 0 ≤ H)
    {f : ℂ → ℂ} {A : ℂ} (he : rectLoop l r (-H) H f = 2 * π * I * A)
    (hl : ∀ t ∈ Set.Icc (-H) H, ‖f (verticalPoint l t)‖ ≤ L)
    (hu : ∀ y : ℝ, |y| = H → ∀ x ∈ Set.Icc l r, ‖f (verticalPoint x y)‖ ≤ U) :
    ‖((2*π : ℝ)⁻¹ : ℝ) • (∫ t in Set.Icc (-H) H, f (verticalPoint r t)) - A‖ ≤
      (2*π)⁻¹ * (2*H*L + 2*(r-l)*U) := by
  have hv := neg_le_self hH
  have h₁ : ‖∫ t in -H..H, f (verticalPoint l t)‖ ≤ L * (H - -H) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hv)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le hv] at ht
    exact hl t ⟨ht.1.le,ht.2⟩
  have h₂ (y : ℝ) (hy : |y| = H) :
      ‖∫ x in l..r, f (verticalPoint x y)‖ ≤ U * (r-l) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hx)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le hx] at ht
    exact hu y hy t ⟨ht.1.le,ht.2⟩
  let R := ∫ t in -H..H, f (verticalPoint r t)
  let W := ∫ t in -H..H, f (verticalPoint l t)
  let D := ∫ x in l..r, f (verticalPoint x (-H))
  let V := ∫ x in l..r, f (verticalPoint x H)
  change D - V + I * R - I * W = 2 * π * I * A at he
  have hmain : I * (R - (2 * π : ℝ) • A) = I * W + (V - D) := by
    rw [Complex.real_smul,ofReal_mul,ofReal_ofNat]
    linear_combination he
  have hraw : ‖R - (2 * π : ℝ) • A‖ ≤ 2*H*L + 2*(r-l)*U := by
    have h := norm_add_le (I * W) (V - D)
    rw [← hmain,norm_mul,norm_mul,norm_I,one_mul,one_mul] at h
    have h' := h.trans (add_le_add h₁ ((norm_sub_le V D).trans
      (add_le_add (h₂ H (abs_of_nonneg hH)) (h₂ (-H) (by rw [abs_neg,abs_of_nonneg hH])))))
    exact h'.trans_eq (by ring)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hv]
  have hs : (2*π:ℝ)⁻¹ • R - A = (2*π:ℝ)⁻¹ • (R - (2*π:ℝ) • A) := by
    rw [smul_sub,inv_smul_smul₀ (by positivity : (2*π:ℝ) ≠ 0)]
  rw [show (∫ t in -H..H, f (verticalPoint r t)) = R from rfl,hs,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (2*π:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left hraw (by positivity)

end FormalDerivativeElementary
