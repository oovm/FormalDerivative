import FormalDerivativeRiemann.DedekindFrobPermutationSignedInterval
import FormalDerivativeElementary.ExponentialPositiveInterval

/-! A right zero forces an interval of prime shortfalls, including when the field has real zeros. -/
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

/-- The logarithmic derivative counts the actual zero order. At a real
shifted zero the interval multiplier and the Gaussian are positive,
so the negative of the residue contributes to a shortfall. -/
theorem permutationResidue_real_neg (θ : 𝓞 K) (v : ℝ≥0) {b : ℝ} (hb : 0 < b)
    (Y : ℝ) {z : ℂ} (hz : z ∈ shiftedZetaPoles K) (hn : z ≠ 0) (hi : z.im = 0) :
    0 < (-permutationResidue K v b Y z).re := by
  have h₀ := hz.2.resolve_left hn
  have hw : 1/2 < (z+1).re := by rw [add_re,one_re]; linarith only [hz.1]
  have ht : (z+1).re < 1 := by
    by_contra! hge
    exact continuedZeta_ne_zero_of_one_le K hge (by simpa using hn) h₀
  obtain ⟨m,hm,ho,_⟩ := permutationKernel_zero θ v hb Y hw ht h₀
  have hx : z.re < 0 := by rw [add_re,one_re] at ht; linarith
  have hz' := Complex.re_add_im z
  rw [hi,ofReal_zero,zero_mul,add_zero] at hz'
  have hp : 0 < (1 - Real.exp (-z.re*b)) / z.re :=
    div_pos_of_neg_of_neg (sub_neg.mpr (Real.one_lt_exp_iff.mpr
      (mul_pos (neg_pos.mpr hx) hb))) hx
  have hf : logIntervalFactor b z = (((1 - Real.exp (-z.re*b)) / z.re : ℝ) : ℂ) := by
    rw [logIntervalFactor_eq _ hn,ofReal_div,ofReal_sub,ofReal_one,ofReal_exp,
      ofReal_mul,ofReal_neg,hz']
  have hg : Complex.exp (z*Y + (v:ℂ)*z^2/2) =
      (Real.exp (z.re*Y + (v:ℝ)*z.re^2/2) : ℂ) := by
    push_cast
    rw [hz']
  rw [permutationResidue,ite_eq_right hn,ho,WithTop.untop₀_coe,hf,hg,neg_mul,neg_mul,neg_neg]
  rw [mul_re,mul_re,ofReal_im,ofReal_im,mul_zero,mul_zero,sub_zero,sub_zero,
    ofReal_re,ofReal_re,intCast_re]
  exact mul_pos (mul_pos (by exact_mod_cast hm) hp) (Real.exp_pos _)

theorem permutation_deficit_interval (θ : 𝓞 K) (he : 0 < θ.exponent) {r b : ℝ}
    (hr : 0 < r) (hb : 0 < b)
    {z : ℂ}
    (hz : z ∈ shiftedZetaPoles K) (hn : z ≠ 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∃ L η k : ℝ, 1 ≤ L ∧ 0 < η ∧ 0 < k ∧
      ∀ᶠ T : ℝ in atTop, ∀ (v : ℝ≥0) (u : ℝ), (v:ℝ) = c*T → -T+L ≤ u → u ≤ T/2 →
      ∃ t : ℝ, 0 ≤ t ∧ t+η ≤ L ∧
        ∀ h ∈ Set.Icc (0:ℝ) η, ∀ R : ℝ, r*T ≤ R →
          k * Real.exp (c*T*(z.re^2-z.im^2)/2 + z.re*(T-u)) ≤
            (b - permutationWindow (minpoly ℚ (θ:K)) v b (T-u+(t+h)) R) := by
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
  obtain ⟨L,η,q,hL,hη,hq,hpeak⟩ := expReadout_positive_interval_nonneg hx hz'
  let k := q * ‖permutationResidue K 0 b 0 z‖
  have hk : 0 < k := mul_pos hq (norm_pos_iff.mpr (permutationResidue_spec θ 0 hb 0 hz).1)
  refine ⟨L,η,k,hL,hη,hk,?_⟩
  filter_upwards [hT,eventually_ge_atTop (D/k/δ),eventually_ge_atTop 0] with T ht hd hT0
  intro v u hv hu hu'
  have hD : D ≤ Real.exp (δ*T) * k := by
    apply (div_le_iff₀ hk).mp
    linarith only [(div_le_iff₀ hδ).mp hd,Real.add_one_le_exp (δ*T)]
  have he : q * ‖permutationResidue K v b (T-u) z‖ =
      k * Real.exp (c*T*(z.re^2-z.im^2)/2 + z.re*(T-u)) := by
    rw [permutationResidue_norm,hv,← mul_assoc]
  have happ (x : ℝ) (hx' : x ∈ Set.Icc 0 L) (R : ℝ) (hR : r*T ≤ R) :
      ‖((permutationWindow (minpoly ℚ (θ:K)) v b (T-u+x) R - b : ℝ) : ℂ) -
        expReadout (S.erase 0) (permutationResidue K v b (T-u)) x‖ ≤
        q * ‖permutationResidue K v b (T-u) z‖ := by
    obtain ⟨hx0,hxL⟩ := hx'
    have herr := ht v (u-x) R hv (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith) hR
    rw [show T-(u-x) = T-u+x by ring] at herr
    rw [← permutationResidue_center K v b (T-u) x h0,Complex.ofReal_sub,
      sub_sub_sub_cancel_right,he]
    refine herr.trans ((mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le).trans ?_)
    rw [mul_comm (Real.exp (δ*T)),mul_assoc,← Real.exp_add,add_sub_cancel]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [mul_nonpos_of_nonpos_of_nonneg (hx z hz') hx0])) hk.le
  let A := fun w => -permutationResidue K v b (T-u) w
  have hA : ∀ w ∈ S.erase 0, w.im = 0 → 0 ≤ (A w).re := fun w hw hi =>
    (permutationResidue_real_neg θ v hb (T-u) (hS w (mem_erase.mp hw).2)
      (mem_erase.mp hw).1 hi).le
  have hneg (x : ℝ) (hx' : x ∈ Set.Icc 0 L) (R : ℝ) (hR : r*T ≤ R) :
      ‖((b - permutationWindow (minpoly ℚ (θ:K)) v b (T-u+x) R : ℝ) : ℂ) -
        expReadout (S.erase 0) A x‖ ≤ q * ‖A z‖ := by
    rw [← neg_sub (permutationWindow (minpoly ℚ (θ:K)) v b (T-u+x) R) b,Complex.ofReal_neg]
    simp only [A,expReadout,neg_mul,sum_neg_distrib,neg_sub_neg,norm_neg]
    rw [norm_sub_rev]
    exact happ x hx' R hR
  obtain ⟨t,ht0,htL,hp⟩ := hpeak A hA
    (fun x h => ⟨_,hneg x ⟨h.1,h.2.trans hL⟩ (r*T) le_rfl⟩)
  refine ⟨t,ht0,htL,?_⟩
  intro h hh R hR
  rw [← he,← norm_neg (permutationResidue K v b (T-u) z)]
  exact hp h hh _ (hneg (t+h) ⟨add_nonneg ht0 hh.1,(add_le_add_right hh.2 t).trans htL⟩ R hR)

end FormalDerivativeRiemann.Dedekind
