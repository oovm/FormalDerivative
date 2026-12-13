import FormalDerivativeRiemann.DedekindFrobRationalQuiet

/-! On the quiet rational branch a deficit of the original window gives a positive excess in its complement. -/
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

noncomputable def pairWindowDeviation (P Q : ℚ[X]) (d : ℝ) (moved : Bool)
    (v : ℝ≥0) (b Y R : ℝ) : ℝ :=
  if moved then d * (permutationWindow Q v b Y R - b) - (permutationWindow P v b Y R - b)
  else permutationWindow P v b Y R - b

theorem permutation_pair_positive (θ : 𝓞 K) (he : 0 < θ.exponent)
    (α : 𝓞 ℚ) (hα : 0 < α.exponent) (hquiet : ∀ w ∈ shiftedZetaPoles ℚ, w = 0)
    {d r b L : ℝ} (hd : 0 < d) (hr : 0 < r) (hb : 0 < b) (hL : 0 < L)
    {z : ℂ} (hz : z ∈ shiftedZetaPoles K) (hn : z ≠ 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∃ η k : ℝ, 0 < η ∧ 0 < k ∧
      ∀ᶠ T : ℝ in atTop, ∀ (v : ℝ≥0) (u : ℝ), (v:ℝ) = c*T → -T+L ≤ u → u ≤ T/2 →
      ∃ t : ℝ, ∃ moved : Bool, 0 ≤ t ∧ t+η ≤ L ∧
        ∀ h ∈ Set.Icc (0:ℝ) η, ∀ R : ℝ, r*T ≤ R →
          k * Real.exp (c*T*(z.re^2-z.im^2)/2 + z.re*(T-u)) ≤
            pairWindowDeviation (minpoly ℚ (θ:K)) (minpoly ℚ (α:ℚ)) d moved v b (T-u+(t+h)) R := by
  have hx : z.re < 0 := by
    by_contra! h
    exact continuedZeta_ne_zero_of_one_le K (s := z+1)
      (by rw [add_re,one_re]; linarith) (by simpa using hn) (hz.2.resolve_left hn)
  obtain ⟨c₁,hc₁,hK⟩ := permutation_signed_interval θ he hr hb hL hz hn
  obtain ⟨δ,c₂,hδ,hc₂,hQ⟩ := rational_quiet_window α hα hquiet hr hb hz.1 hx
  refine ⟨min c₁ c₂,lt_min hc₁ hc₂,?_⟩
  intro c hc hcc
  obtain ⟨η,k,hη,hk,hkT⟩ := hK c hc (le_min_iff.mp hcc).1
  obtain ⟨D,hD,hdT⟩ := hQ c hc (le_min_iff.mp hcc).2
  refine ⟨η,k/2,hη,half_pos hk,?_⟩
  filter_upwards [hkT,hdT,eventually_ge_atTop (d*D/(k/2)/δ),eventually_ge_atTop 0]
    with T h₁ h₂ h₃ hT
  intro v u hv hu hu'
  obtain ⟨t,s,ht,ht',hs,hp⟩ := h₁ v u hv hu hu'
  rcases hs with rfl | rfl
  · refine ⟨t,false,ht,ht',?_⟩
    intro h hh R hR
    simpa only [pairWindowDeviation,Bool.false_eq_true,ite_false,one_mul] using
      (mul_le_mul_of_nonneg_right (half_le_self hk.le) (Real.exp_pos _).le).trans (hp h hh R hR)
  refine ⟨t,true,ht,ht',?_⟩
  intro h hh R hR
  have hshift := add_nonneg ht hh.1
  have hbound := (add_le_add_right hh.2 t).trans ht'
  have hq := h₂ v (u-(t+h)) R hv (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith) hR
  rw [show T-(u-(t+h)) = T-u+(t+h) by ring] at hq
  have hcost : d*D ≤ Real.exp (δ*T) * (k/2) := by
    apply (div_le_iff₀ (half_pos hk)).mp
    linarith only [(div_le_iff₀ hδ).mp h₃,Real.add_one_le_exp (δ*T)]
  have hsmall : d * |permutationWindow (minpoly ℚ (α:ℚ)) v b (T-u+(t+h)) R - b| ≤
      k/2 * Real.exp (c*T*(z.re^2-z.im^2)/2 + z.re*(T-u)) := by
    apply (mul_le_mul_of_nonneg_left hq hd.le).trans
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right hcost (Real.exp_pos _).le).trans
    rw [mul_comm (Real.exp (δ*T)),mul_assoc,← Real.exp_add,add_sub_cancel]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [mul_nonpos_of_nonpos_of_nonneg hx.le hshift])) (half_pos hk).le
  rw [← abs_of_pos hd,← abs_mul] at hsmall
  simp only [pairWindowDeviation,ite_true]
  linarith only [(abs_le.mp hsmall).1,hp h hh R hR]

end FormalDerivativeRiemann.Dedekind
