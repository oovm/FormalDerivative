import FormalDerivativeRiemann.DedekindFrobPermutationResidue
import FormalDerivativeElementary.RectangleLineError

/-! Retain the full Gaussian exponent on the left line for comparison with any chosen zero. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

open scoped NNReal Real

theorem permutation_left_exact (θ : 𝓞 K) (b l H : ℝ)
    (ha : ∀ z : ℂ, z.re = l → AnalyticAt ℂ (permutationKernel θ 0 b 0) z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : ℝ≥0) (Y t : ℝ), t ∈ Set.Icc (-H) H →
      ‖permutationKernel θ v b Y (verticalPoint l t)‖ ≤
        C * Real.exp ((v:ℝ)*l^2/2 + l*Y) := by
  have hc : Continuous (fun t => permutationKernel θ 0 b 0 (verticalPoint l t)) := by
    have hv : Continuous (verticalPoint l) := by unfold verticalPoint; fun_prop
    exact continuous_iff_continuousAt.mpr fun t =>
      (ha _ (verticalPoint_re l t)).continuousAt.comp hv.continuousAt
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -H) (b := H)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro v Y t ht
  rw [permutationKernel_norm,verticalPoint_re,verticalPoint_im]
  refine mul_le_mul ((hC t ht).trans (le_max_left _ _)) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (le_max_right _ _)
  linarith only [mul_nonneg v.coe_nonneg (sq_nonneg t)]

theorem permutationLine_residue_error (θ : 𝓞 K) (v : ℝ≥0) {b : ℝ} (hb : 0 < b)
    (Y : ℝ) {l σ H L U : ℝ} (hl : -(1/2) < l) (hσ : l ≤ σ) (hH : 0 ≤ H)
    (hf : ((Set.Icc l σ ×ℂ Set.Icc (-H) H) ∩ shiftedZetaPoles K).Finite)
    (ha : ∀ z : ℂ, l ≤ z.re → z.re = l ∨ z.re = σ ∨ |z.im| = H →
      AnalyticAt ℂ (permutationKernel θ v b Y) z)
    (hL : ∀ t ∈ Set.Icc (-H) H, ‖permutationKernel θ v b Y (verticalPoint l t)‖ ≤ L)
    (hU : ∀ y : ℝ, |y| = H → ∀ x ∈ Set.Icc l σ,
      ‖permutationKernel θ v b Y (verticalPoint x y)‖ ≤ U) :
    ‖permutationLine θ v b σ Y H - ∑ z ∈ hf.toFinset, permutationResidue K v b Y z‖ ≤
      (2*π)⁻¹ * (2*H*L + 2*(σ-l)*U) :=
  rectLoop_line_error hσ hH (permutationKernel_residues θ v hb Y hl hσ hH hf ha) hL hU

end FormalDerivativeRiemann.Dedekind
