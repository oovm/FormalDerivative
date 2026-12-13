import FormalDerivativeRiemann.DedekindFrobChannelCount
import FormalDerivativeRiemann.DedekindPrimitivePolynomial
import FormalDerivativeElementary.UniformWindowMargin
import FormalDerivativeRiemann.DedekindFrobPermutationDeficit

/-! At every sufficiently late scale a right zero forces a deficit
in the degree-one part of the logarithmic derivative. The shift bound
is fixed before choosing the scale and the Gaussian variance. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Filter Finset FormalDerivativeElementary
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

variable {ρ : ℂ} {b β δ : ℝ}

theorem linearGaussian_deficit_near_right_zero (hz : continuedZeta K ρ = 0)
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hb : 0 < b)
    (hβ : 1-ρ.re < β) (hβ' : β < 1/2) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∃ (Y R : ℝ) (v : ℝ≥0), b ≤ R ∧ |Y-T| + 3*R ≤ δ*T ∧
      1 ≤ (v:ℝ) ∧ Real.exp (-β*T) + 2*b*Real.exp (-(R^2)/(2*(v:ℝ))) <
        b - (∑ p ∈ logBandPrimes Y (2*R), linearLogWeight K p *
          normalWindow v b (Real.log p - Y)) := by
  let z := ρ - 1
  have hez : z.re = ρ.re - 1 := by simp [z]
  have hn : z ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hu)
  have hp : z ∈ shiftedZetaPoles K :=
    ⟨by linarith only [hez,hl], Or.inr (by simpa [z] using hz)⟩
  let r := min (δ/6) (1/8 : ℝ)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hrδ : r ≤ δ/6 := min_le_left _ _
  have hr8 : r ≤ 1/8 := min_le_right _ _
  obtain ⟨θ,_,_,_,he⟩ := exists_primitive_polynomial K
  obtain ⟨c₁,hc₁,h₁⟩ := permutation_deficit_interval θ he hr hb hp hn
  obtain ⟨c₂,hc₂,h₂⟩ := uniform_window_margin (x := z.re) (t := z.im)
    (by linarith only [hez,hu]) (by linarith only [hez,hβ]) hβ'
  let c := min (min c₁ c₂) (r^2/2)
  have hc : 0 < c := lt_min (lt_min hc₁ hc₂) (by positivity)
  have ha : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hd : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hc' : c ≤ r^2/2 := min_le_right _ _
  obtain ⟨L,η,k,hL,hη,hk,hdev⟩ := h₁ c hc ha
  have hmargin := h₂ c hc hd (b+1) k (by positivity) hk
  filter_upwards [hdev,hmargin,logBand_large (frobThreshold θ),
    eventually_ge_atTop (b/r),eventually_ge_atTop (2*L/δ),eventually_ge_atTop L,
    eventually_ge_atTop (1/c)]
    with T hT hm hlarge hbT hδT hT1 hcT
  have ht : 0 < T := zero_lt_one.trans_le (hL.trans hT1)
  let v := (c*T).toNNReal
  have hv : (v:ℝ) = c*T := Real.coe_toNNReal _ (mul_pos hc ht).le
  obtain ⟨t,ht0,htL,hs⟩ := hT v 0 hv (by linarith) (by linarith)
  have ht1 : t ≤ L := by linarith
  have hR := mul_pos hr ht
  have hR' : 2*(r*T) ≤ T/4 := by
    linarith only [mul_le_mul_of_nonneg_right hr8 ht.le]
  have hsignal := hs 0 ⟨le_rfl,hη.le⟩ (2*(r*T)) (by linarith)
  rw [sub_zero,add_zero] at hsignal
  have hweights (p : ℕ) (hm' : p ∈ logBandPrimes (T+t) (2*(r*T))) :
      permutationWeight (minpoly ℚ (θ:K)) p = linearLogWeight K p :=
    permutationWeight_eq θ he (hlarge _ _ (by linarith) hR' p hm')
  unfold permutationWindow at hsignal
  have hsum : (∑ p ∈ logBandPrimes (T+t) (2*(r*T)),
      permutationWeight (minpoly ℚ (θ:K)) p * normalWindow v b (Real.log p - (T+t))) =
      ∑ p ∈ logBandPrimes (T+t) (2*(r*T)),
        linearLogWeight K p * normalWindow v b (Real.log p - (T+t)) := by
    refine sum_congr rfl fun p hmem => ?_
    rw [hweights p hmem]
  rw [hsum] at hsignal
  have htail : Real.exp (-((r*T)^2)/(2*(v:ℝ))) ≤ Real.exp (-T) := by
    rw [hv,Real.exp_le_exp,div_le_iff₀ (by positivity : 0 < 2*(c*T))]
    nlinarith only [mul_le_mul_of_nonneg_right hc' (sq_nonneg T)]
  have hcost : Real.exp (-β*T) + 2*b*Real.exp (-((r*T)^2)/(2*(v:ℝ))) ≤
      (b+1) * (Real.exp (-β*T) + 4*Real.exp (-T)) := by
    nlinarith only [mul_le_mul_of_nonneg_left htail hb.le,
      mul_nonneg hb.le (Real.exp_pos (-β*T)).le,
      mul_nonneg hb.le (Real.exp_pos (-T)).le,Real.exp_pos (-T)]
  refine ⟨T+t,r*T,v,?_,?_,?_,hcost.trans_lt ((hm T le_rfl).trans_le hsignal)⟩
  · linarith only [(div_le_iff₀ hr).mp hbT]
  · rw [add_sub_cancel_left, abs_of_nonneg ht0]
    linarith only [ht1,(div_le_iff₀ hδ).mp hδT,mul_le_mul_of_nonneg_right hrδ ht.le]
  · rw [hv]
    linarith only [(div_le_iff₀ hc).mp hcT]

end FormalDerivativeRiemann.Dedekind
