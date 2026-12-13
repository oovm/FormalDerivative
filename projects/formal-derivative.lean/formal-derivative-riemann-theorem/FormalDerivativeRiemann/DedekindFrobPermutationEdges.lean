import FormalDerivativeRiemann.DedekindFrobPermutationComparison
import FormalDerivativeElementary.ShiftedGaussianEdges

/-! A single compact arithmetic factor controls all three new contour sides at every permitted scale. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

open scoped NNReal

theorem permutationKernel_norm (θ : 𝓞 K) (v : ℝ≥0) (b Y : ℝ) (z : ℂ) :
    ‖permutationKernel θ v b Y z‖ = ‖permutationKernel θ 0 b 0 z‖ *
      Real.exp ((v:ℝ)*(z.re^2-z.im^2)/2 + z.re*Y) := by
  rw [← shiftedGaussian_norm,← norm_mul]
  congr 1
  simp [permutationKernel,mul_assoc]

theorem permutationKernel_edges (θ : 𝓞 K) (b : ℝ) {l σ H c : ℝ} (hl : -(1/2) < l)
    (hl' : l < 0) (hs : 0 < σ) (hc : 0 < c) (hc' : c ≤ 1)
    (hH : c*(σ^2+1)/2 + 2*σ + 1 ≤ c*H^2/2)
    (ha : ∀ z : ℂ, l ≤ z.re → z.re = l ∨ z.re = σ ∨ |z.im| = H →
      AnalyticAt ℂ (permutationKernel θ 0 b 0) z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (T u : ℝ) (v : ℝ≥0), (v:ℝ) = c*T → |u| ≤ T →
      ∀ z : ℂ, z.re ∈ Set.Icc l σ → |z.im| ≤ H →
        (z.re = l → u ≤ T/2 → ‖permutationKernel θ v b (T-u) z‖ ≤ B * Real.exp (l*T/4)) ∧
        (|z.im| = H → ‖permutationKernel θ v b (T-u) z‖ ≤ B * Real.exp (-T)) := by
  let S := (Set.Icc l σ ×ℂ Set.Icc (-H) H) ∩ {z : ℂ | z.re = l ∨ |z.im| = H}
  have hS : IsCompact S := by
    apply (isCompact_Icc.reProdIm isCompact_Icc).inter_right
    exact (isClosed_eq Complex.continuous_re continuous_const).union
      (isClosed_eq Complex.continuous_im.abs continuous_const)
  have hcont : ContinuousOn (permutationKernel θ 0 b 0) S := by
    intro z hz
    exact (ha z hz.1.1.1 (hz.2.imp_right Or.inr)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn hcont
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro T u v hv hu z hx hy
  have hbase (h : z.re = l ∨ |z.im| = H) : ‖permutationKernel θ 0 b 0 z‖ ≤ max B 0 :=
    (hB z ⟨⟨hx,abs_le.mp hy⟩,h⟩).trans (le_max_left _ _)
  rw [permutationKernel_norm,hv]
  constructor
  · intro h htu
    refine mul_le_mul (hbase (Or.inl h)) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      (le_max_right _ _)
    rw [h]
    exact shiftedGaussian_left hc hc' ((abs_nonneg u).trans hu) htu hl hl' _
  · intro h
    exact mul_le_mul (hbase (Or.inr h)) (Real.exp_le_exp.mpr
      (shiftedGaussian_horizontal hc hu hs (hl.le.trans hx.1) hx.2 h hH))
      (Real.exp_pos _).le (le_max_right _ _)

end FormalDerivativeRiemann.Dedekind
