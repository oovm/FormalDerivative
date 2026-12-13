import FormalDerivativeRiemann.DedekindLinearSharp
import FormalDerivativeRiemann.DedekindFixedEndpoint

/-! The degree-one contribution to the logarithmic derivative already
detects the original zero. The sign is free, but neither the field nor
the distance to the critical line changes in the sharp interval. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Filter Finset FormalDerivativeElementary
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

variable {ρ : ℂ} {b β δ : ℝ}

theorem linearGaussian_near_right_zero (hz : continuedZeta K ρ = 0)
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hb : 0 < b)
    (hβ : 1-ρ.re < β) (hβ' : β < 1/2) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∃ (Y R : ℝ) (v : ℝ≥0), b ≤ R ∧ |Y-T| + 3*R ≤ δ*T ∧
      1 ≤ (v:ℝ) ∧ Real.exp (-β*T) + 2*b*Real.exp (-(R^2)/(2*(v:ℝ))) <
        |(∑ p ∈ logBandPrimes Y (2*R), linearLogWeight K p *
          normalWindow v b (Real.log p - Y)) - b| := by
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
  obtain ⟨c₁,hc₁,h₁⟩ := permutation_window_deviation θ he hr hb zero_lt_one hp hn
  obtain ⟨c₂,hc₂,h₂⟩ := uniform_window_margin (x := z.re) (t := z.im)
    (by linarith only [hez,hu]) (by linarith only [hez,hβ]) hβ'
  let c := min (min c₁ c₂) (r^2/2)
  have hc : 0 < c := lt_min (lt_min hc₁ hc₂) (by positivity)
  have ha : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hd : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hc' : c ≤ r^2/2 := min_le_right _ _
  obtain ⟨F,hF,k,hk,hdev⟩ := h₁ c hc ha
  have hmargin := h₂ c hc hd (b+1) k (by positivity) hk
  filter_upwards [hdev,hmargin,logBand_large (frobThreshold θ),
    eventually_ge_atTop (b/r),eventually_ge_atTop (2/δ),eventually_ge_atTop 1,
    eventually_ge_atTop (1/c)]
    with T hT hm hlarge hbT hδT hT1 hcT
  have ht : 0 < T := zero_lt_one.trans_le hT1
  let v := (c*T).toNNReal
  have hv : (v:ℝ) = c*T := Real.coe_toNNReal _ (mul_pos hc ht).le
  obtain ⟨t,htF,hs⟩ := hT v 0 hv (by linarith) (by linarith)
  obtain ⟨ht0,ht1⟩ := hF t htF
  have hR := mul_pos hr ht
  have hR' : 2*(r*T) ≤ T/4 := by
    linarith only [mul_le_mul_of_nonneg_right hr8 ht.le]
  have hsignal := hs (2*(r*T)) (by linarith)
  rw [sub_zero] at hsignal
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

theorem linearSharp_near_right_zero (hz : continuedZeta K ρ = 0)
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hb : 0 < b)
    (hβ : 1-ρ.re < β) (hβ' : β < 1/2) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∃ X : ℝ, |X-T| ≤ δ*T ∧
      Real.exp (-β*T) < |linearSharp K b X - b| := by
  filter_upwards [linearGaussian_near_right_zero hz hl hu hb hβ hβ' hδ] with T hT
  obtain ⟨Y,R,v,hbR,hD,hv,hs⟩ := hT
  have hv' : v ≠ 0 := by
    intro h
    rw [h,NNReal.coe_zero] at hv
    exact zero_lt_one.not_ge hv
  obtain ⟨X,hX,hX'⟩ := linearSharp_of_deviation K hv' hb.le hbR (Real.exp_pos _).le hs
  refine ⟨X,?_,hX'⟩
  rw [← sub_add_sub_cancel X Y T, add_comm (X-Y)]
  exact (abs_add_le _ _).trans ((add_le_add le_rfl hX).trans hD)

theorem linearSharp_near_strip_zero (hz : continuedZeta K ρ = 0)
    (hp : 0 < ρ.re) (ht : ρ.re < 1) (hoff : ρ.re ≠ 1/2) (hb : 0 < b)
    (hβ : 1-max ρ.re (1-ρ.re) < β) (hβ' : β < 1/2) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∃ X : ℝ, |X-T| ≤ δ*T ∧
      Real.exp (-β*T) < |linearSharp K b X - b| := by
  obtain ⟨σ,_,hm,hs,hl,hu⟩ := right_of_strip_zero
    (continuedZeta_strip_zero_iff K hp ht) hz hp ht hoff
  exact linearSharp_near_right_zero hs hl hu hb (by rwa [hm]) hβ' hδ

end FormalDerivativeRiemann.Dedekind
