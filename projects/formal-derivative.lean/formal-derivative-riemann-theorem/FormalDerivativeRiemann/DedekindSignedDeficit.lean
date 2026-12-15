import FormalDerivativeRiemann.DedekindLinearDeficitCriterion
import FormalDerivativeElementary.NormalWindowSigned

/-! An off-line zero forces a net shortage over one interval.
Every surplus within the witnessing interval counts against the shortage. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Filter Finset MeasureTheory FormalDerivativeElementary
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K : Type*} [Field K] [NumberField K]
variable {ρ : ℂ} {b β δ a : ℝ}

noncomputable def signedDeficit (K : Type*) [Field K] [NumberField K] (b L U : ℝ) : ℝ :=
  ∫ X in L..U, b - linearSharp K b X

theorem signedDeficit_near_right_zero (hz : continuedZeta K ρ = 0)
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hb : 0 < b)
    (hβ : 1-ρ.re < β) (hβ' : β < 1/2) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∃ Y r : ℝ, 0 < r ∧ |Y-T| + 3*r ≤ δ*T ∧
      Real.exp (-β*T) < signedDeficit K b (Y-r) (Y+r) := by
  filter_upwards [linearGaussian_deficit_near_right_zero hz hl hu hb hβ hβ' hδ] with T hT
  obtain ⟨Y,R,v,hbR,hD,hv,hs⟩ := hT
  have hr := hb.le.trans hbR
  have hI : IntervalIntegrable (linearSharp K b) volume (Y-R) (Y+R) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith only [hr])).mpr
      (linearSharp_integrableOn K b Y R)
  have hg : IntervalIntegrable (fun t => b - linearSharp K b (Y+t)) volume (-R) R := by
    refine intervalIntegrable_const.sub ?_
    simpa only [show Y-R-Y = -R by ring, add_sub_cancel_left] using hI.comp_add_left Y
  have hw (p : ℕ) (hp : p ∈ logBandPrimes Y (2*R)) : 0 ≤ linearLogWeight K p := by
    have hprime := (mem_logBandPrimes.mp hp).1
    have ho : 1 ≤ (p:ℝ) := by exact_mod_cast hprime.one_le
    have hlog := Real.log_nonneg ho
    have hsub := sub_nonneg.mpr ho
    rw [linearLogWeight, ite_eq_left hprime]
    positivity
  obtain ⟨r,hr',hd⟩ := normalWindow_signed_interval (logBandPrimes Y (2*R))
    (fun p : ℕ => Real.log p - Y) (linearLogWeight K) hw hv hb.le hr (Real.exp_pos _).le hg
    (by intro t ht; rw [linearSharp_sample hbR ht, linearSharp]) hs
  refine ⟨Y,r,hr'.1,by linarith only [hD,hr'.2],?_⟩
  have he := intervalIntegral.integral_comp_add_left (a := -r) (b := r)
    (fun X => b - linearSharp K b X) Y
  rw [← sub_eq_add_neg] at he
  exact hd.trans_eq he

theorem signedDeficit_near_strip_zero (hz : continuedZeta K ρ = 0)
    (hp : 0 < ρ.re) (ht : ρ.re < 1) (hoff : ρ.re ≠ 1/2) (hb : 0 < b)
    (hβ : 1-max ρ.re (1-ρ.re) < β) (hβ' : β < 1/2) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∃ L U : ℝ, T-δ*T ≤ L ∧ L < U ∧ U ≤ T+δ*T ∧
      Real.exp (-β*T) < signedDeficit K b L U := by
  obtain ⟨σ,_,hm,hs,hl,hu⟩ := right_of_strip_zero
    (continuedZeta_strip_zero_iff K hp ht) hz hp ht hoff
  filter_upwards [signedDeficit_near_right_zero hs hl hu hb (by rwa [hm]) hβ' hδ]
    with T hT
  obtain ⟨Y,r,hr,hD,hd⟩ := hT
  exact ⟨Y-r,Y+r,by linarith only [neg_le_abs (Y-T),hr,hD],by linarith only [hr],
    by linarith only [le_abs_self (Y-T),hr,hD],hd⟩

end FormalDerivativeRiemann.Dedekind
