import FormalDerivativeRiemann.DedekindFrobPermutationExplicit
import FormalDerivativeElementary.GaussianTargetGap

/-! A prescribed nonzero shifted pole survives in one fixed spectrum with a strict error gap over the dilation interval. -/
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

theorem permutation_target_formula (θ : 𝓞 K) (he : 0 < θ.exponent) {r b σ : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hs : 0 < σ) {z : ℂ}
    (hz : z ∈ shiftedZetaPoles K) (hn : z ≠ 0) :
    ∃ δ c₀ : ℝ, 0 < δ ∧ 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∃ S : Finset ℂ, 0 ∈ S ∧ z ∈ S ∧ (∀ w ∈ S, w ∈ shiftedZetaPoles K) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (v : ℝ≥0) (u R : ℝ), (v:ℝ) = c*T → |u| ≤ T → u ≤ T/2 → r*T ≤ R →
        ‖(permutationWindow (minpoly ℚ (θ:K)) v b (T-u) R : ℂ) -
          ∑ w ∈ S, permutationResidue K v b (T-u) w‖ ≤
            D * Real.exp (c*T*(z.re^2-z.im^2)/2 + z.re*(T-u) - δ*T) := by
  have hx : z.re < 0 := by
    by_contra! h
    exact continuedZeta_ne_zero_of_one_le K (s := z+1)
      (by rw [add_re,one_re]; linarith) (by simpa using hn) (hz.2.resolve_left hn)
  obtain ⟨a,ha,ha'⟩ := exists_between hz.1
  obtain ⟨δ,c₁,hδ,hc₁,hgap⟩ := gaussian_target_gap (t := z.im) hz.1 hx ha'
  obtain ⟨c₂,hc₂,hformula⟩ := permutation_explicit_formula θ he hr hb hs ha
    (ha'.trans hx) |z.im|
  refine ⟨δ,min c₁ c₂,hδ,lt_min hc₁ hc₂,?_⟩
  intro c hc hcc
  obtain ⟨l,hl,H,hH,B,C,hB,hC,S,hS,hT⟩ := hformula c hc (le_min_iff.mp hcc).2
  have hi : |z.im| ≤ H := (le_max_left _ _).trans hH.le
  have h0 := (abs_nonneg z.im).trans hi
  have hxl := hl.2.trans ha'
  refine ⟨S,(hS 0).mpr ?_,(hS z).mpr ?_,fun w hw => ((hS w).mp hw).2,
    B+C,add_nonneg hB hC,?_⟩
  · exact ⟨⟨⟨(hxl.trans hx).le,hs.le⟩,⟨neg_nonpos.mpr h0,h0⟩⟩,
      by norm_num,Or.inl rfl⟩
  · exact ⟨⟨⟨hxl.le,(hx.trans hs).le⟩,abs_le.mp hi⟩,hz⟩
  filter_upwards [hT] with T ht
  intro v u R hv hu hu' hR
  have h := hgap c hc (le_min_iff.mp hcc).1 l hl T u hu hu'
  rw [add_mul]
  exact (ht v u R hv hu hR).trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h.1) hB)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h.2) hC))

end FormalDerivativeRiemann.Dedekind
