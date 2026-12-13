import FormalDerivativeRiemann.DedekindFrobPermutationEdges

/-! One fixed rectangle for the actual finite window, the poles and the three error estimates. -/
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

theorem permutation_fixed_box (θ : 𝓞 K) (he : 0 < θ.exponent) {r b σ a : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hs : 0 < σ) (ha : -(1/2) < a) (ha' : a < 0) (H₀ : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ l ∈ Set.Ioo (-(1/2)) a, ∃ H > max H₀ 0, ∃ B : ℝ, 0 ≤ B ∧
      ((Set.Icc l σ ×ℂ Set.Icc (-H) H) ∩ shiftedZetaPoles K).Finite ∧
      (∀ (v : ℝ≥0) (Y : ℝ) (z : ℂ), l ≤ z.re →
        z.re = l ∨ z.re = σ ∨ |z.im| = H → AnalyticAt ℂ (permutationKernel θ v b Y) z) ∧
      ∀ᶠ T : ℝ in atTop, ∀ (v : ℝ≥0) (u R : ℝ), (v:ℝ) = c*T → |u| ≤ T → r*T ≤ R →
        ‖(permutationWindow (minpoly ℚ (θ:K)) v b (T-u) R : ℂ) -
          permutationLine θ v b σ (T-u) H‖ ≤
            permutationMass (minpoly ℚ (θ:K)) * (2 * Real.exp (-T)) ∧
        ∀ z : ℂ, z.re ∈ Set.Icc l σ → |z.im| ≤ H →
          (z.re = l → u ≤ T/2 → ‖permutationKernel θ v b (T-u) z‖ ≤ B * Real.exp (l*T/4)) ∧
          (|z.im| = H → ‖permutationKernel θ v b (T-u) z‖ ≤ B * Real.exp (-T)) := by
  obtain ⟨d,hd,hcmp⟩ := permutation_finite_comparison θ he hr hb.le hs
  refine ⟨min d 1,lt_min hd zero_lt_one,?_⟩
  intro c hc hc'
  obtain ⟨A,hA⟩ := eventually_atTop.1
    ((hcmp c hc (le_min_iff.mp hc').1).and (shiftedGaussian_height (σ := σ) hc))
  obtain ⟨l,hl,H,hH,hreg⟩ := permutationKernel_rectangle θ ha hs (max A (max H₀ 0))
  have hbound := hA H ((le_max_left _ _).trans hH.le)
  obtain ⟨B,hB,hedge⟩ := permutationKernel_edges θ b hl.1 (hl.2.trans ha') hs hc
    (le_min_iff.mp hc').2 hbound.2 (hreg 0 b 0)
  refine ⟨l,hl,H,(le_max_right _ _).trans_lt hH,B,hB,?_,fun v => hreg v b,?_⟩
  · exact shiftedZetaPoles_finite K (isCompact_Icc.reProdIm isCompact_Icc)
      (fun _ hz => hl.1.trans_le hz.1.1)
  filter_upwards [hbound.1] with T hT
  exact fun v u R hv hu hR => ⟨hT v u R hv hu hR,hedge T u v hv hu⟩

end FormalDerivativeRiemann.Dedekind
