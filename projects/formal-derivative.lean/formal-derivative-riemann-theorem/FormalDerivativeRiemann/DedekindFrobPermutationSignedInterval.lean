import FormalDerivativeRiemann.DedekindFrobPermutationDeviation
import FormalDerivativeElementary.ExponentialSignedInterval

/-! Every sufficiently late short interval contains a fixed-width interval of real prime deviations with one common sign for all radii. -/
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

theorem permutation_signed_interval (θ : 𝓞 K) (he : 0 < θ.exponent) {r b L : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hL : 0 < L) {z : ℂ}
    (hz : z ∈ shiftedZetaPoles K) (hn : z ≠ 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∃ η k : ℝ, 0 < η ∧ 0 < k ∧
      ∀ᶠ T : ℝ in atTop, ∀ (v : ℝ≥0) (u : ℝ), (v:ℝ) = c*T → -T+L ≤ u → u ≤ T/2 →
      ∃ t s : ℝ, 0 ≤ t ∧ t+η ≤ L ∧ (s = 1 ∨ s = -1) ∧
        ∀ h ∈ Set.Icc (0:ℝ) η, ∀ R : ℝ, r*T ≤ R →
          k * Real.exp (c*T*(z.re^2-z.im^2)/2 + z.re*(T-u)) ≤
            s * (permutationWindow (minpoly ℚ (θ:K)) v b (T-u+(t+h)) R - b) := by
  obtain ⟨δ,c₀,hδ,hc₀,hformula⟩ := permutation_target_formula θ he hr hb zero_lt_one hz hn
  refine ⟨c₀,hc₀,?_⟩
  intro c hc hc'
  obtain ⟨S,h0,hzS,hS,D,_,hT⟩ := hformula c hc hc'
  have hx : ∀ w ∈ S.erase 0, w.re ≤ 0 := by
    intro w hw
    obtain ⟨hw0,hwS⟩ := mem_erase.mp hw
    by_contra! h
    exact continuedZeta_ne_zero_of_one_le K (s := w+1)
      (by rw [add_re,one_re]; linarith) (by simpa using hw0) ((hS w hwS).2.resolve_left hw0)
  have hz' := mem_erase.mpr ⟨hn,hzS⟩
  obtain ⟨η,q,hη,hq,hpeak⟩ := expReadout_signed_interval hx hz' hL
  let k := q * ‖permutationResidue K 0 b 0 z‖
  have hk : 0 < k := mul_pos hq (norm_pos_iff.mpr (permutationResidue_spec θ 0 hb 0 hz).1)
  refine ⟨η,k,hη,hk,?_⟩
  filter_upwards [hT,eventually_ge_atTop (D/k/δ),eventually_ge_atTop 0] with T ht hd hT0
  intro v u hv hu hu'
  have hD : D ≤ Real.exp (δ*T) * k := by
    apply (div_le_iff₀ hk).mp
    linarith only [(div_le_iff₀ hδ).mp hd,Real.add_one_le_exp (δ*T)]
  obtain ⟨t,s,ht0,htL,hs,hp⟩ := hpeak (permutationResidue K v b (T-u))
  refine ⟨t,s,ht0,htL,hs,?_⟩
  intro h hh R hR
  have hth := add_nonneg ht0 hh.1
  have hth' := (add_le_add_right hh.2 t).trans htL
  have herr := ht v (u-(t+h)) R hv (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith) hR
  rw [show T-(u-(t+h)) = T-u+(t+h) by ring] at herr
  have he : q * ‖permutationResidue K v b (T-u) z‖ =
      k * Real.exp (c*T*(z.re^2-z.im^2)/2 + z.re*(T-u)) := by
    rw [permutationResidue_norm,hv,← mul_assoc]
  rw [← he]
  apply hp h hh
  rw [← permutationResidue_center K v b (T-u) (t+h) h0,Complex.ofReal_sub,
    sub_sub_sub_cancel_right,he]
  refine herr.trans ((mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le).trans ?_)
  rw [mul_comm (Real.exp (δ*T)),mul_assoc,← Real.exp_add,add_sub_cancel]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [mul_nonpos_of_nonpos_of_nonneg (hx z hz') hth])) hk.le

end FormalDerivativeRiemann.Dedekind
