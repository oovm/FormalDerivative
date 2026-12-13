import FormalDerivativeRiemann.DedekindFrobPermutationPeak
import FormalDerivativeElementary.ExponentialPeakTransfer

/-! Fixed short displacements detect a deviation of the real prime window, uniformly in every allowed truncation radius. -/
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

theorem permutation_window_deviation (θ : 𝓞 K) (he : 0 < θ.exponent) {r b L : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hL : 0 < L) {z : ℂ}
    (hz : z ∈ shiftedZetaPoles K) (hn : z ≠ 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∃ F : Finset ℝ, (∀ t ∈ F, t ∈ Set.Icc 0 L) ∧ ∃ k : ℝ, 0 < k ∧
      ∀ᶠ T : ℝ in atTop, ∀ (v : ℝ≥0) (u : ℝ), (v:ℝ) = c*T → -T+L ≤ u → u ≤ T/2 →
        ∃ t ∈ F, ∀ R : ℝ, r*T ≤ R →
          k * Real.exp (c*T*(z.re^2-z.im^2)/2 + z.re*(T-u)) ≤
            |permutationWindow (minpoly ℚ (θ:K)) v b (T-u+t) R - b| := by
  have hx : z.re < 0 := by
    by_contra! h
    exact continuedZeta_ne_zero_of_one_le K (s := z+1)
      (by rw [add_re,one_re]; linarith) (by simpa using hn) (hz.2.resolve_left hn)
  obtain ⟨δ,c₀,hδ,hc₀,hformula⟩ :=
    permutation_target_formula θ he hr hb zero_lt_one hz hn
  refine ⟨c₀,hc₀,?_⟩
  intro c hc hc'
  obtain ⟨S,h0,hzS,_,D,_,hT⟩ := hformula c hc hc'
  obtain ⟨F,hF,k,hk,hpeak⟩ := permutationResidue_peak θ hb hL h0 hzS hn hz
  refine ⟨F,hF,k/2,half_pos hk,?_⟩
  filter_upwards [hT,exponential_peak_transfer (D := D) hk hδ,eventually_ge_atTop 0]
    with T ht htransfer hT0
  intro v u hv hu hu'
  obtain ⟨t,htF,hbig⟩ := hpeak v (T-u)
  obtain ⟨ht0,htL⟩ := hF t htF
  rw [hv] at hbig
  refine ⟨t,htF,?_⟩
  intro R hR
  have herr := ht v (u-t) R hv (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith) hR
  rw [show T-(u-t) = T-u+t by ring] at herr
  exact htransfer _ _ _ _ _ (by linarith only [mul_nonpos_of_nonpos_of_nonneg hx.le ht0])
    hbig herr

end FormalDerivativeRiemann.Dedekind
