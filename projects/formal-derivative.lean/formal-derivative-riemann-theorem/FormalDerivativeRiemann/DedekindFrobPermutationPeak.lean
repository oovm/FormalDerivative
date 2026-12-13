import FormalDerivativeRiemann.DedekindFrobPermutationTranslate

/-! The same finite shifts detect a centered residue sum at every variance and center. -/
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

theorem permutationResidue_peak (θ : 𝓞 K) {b L : ℝ} (hb : 0 < b) (hL : 0 < L)
    {S : Finset ℂ} (h0 : 0 ∈ S) {z : ℂ} (hz : z ∈ S) (hn : z ≠ 0)
    (hp : z ∈ shiftedZetaPoles K) :
    ∃ F : Finset ℝ, (∀ t ∈ F, t ∈ Set.Icc 0 L) ∧ ∃ k : ℝ, 0 < k ∧
      ∀ (v : ℝ≥0) (Y : ℝ), ∃ t ∈ F,
      k * Real.exp ((v:ℝ)*(z.re^2-z.im^2)/2 + z.re*Y) ≤
        ‖(∑ w ∈ S, permutationResidue K v b (Y+t) w) - (b:ℂ)‖ := by
  obtain ⟨F,hF,q,hq,h⟩ := expReadout_peak (mem_erase.mpr ⟨hn,hz⟩) hL
  have hc := norm_pos_iff.mpr (permutationResidue_spec θ 0 hb 0 hp).1
  refine ⟨F,hF,q * ‖permutationResidue K 0 b 0 z‖,mul_pos hq hc,?_⟩
  intro v Y
  obtain ⟨t,ht,hpeak⟩ := h (permutationResidue K v b Y)
  refine ⟨t,ht,?_⟩
  rw [permutationResidue_center K v b Y t h0,mul_assoc,← permutationResidue_norm]
  exact hpeak

end FormalDerivativeRiemann.Dedekind
