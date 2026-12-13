import FormalDerivativeRiemann.DedekindLinearDeficitIntegral
import FormalDerivativeRiemann.DedekindLinearDeficitScale
import FormalDerivativeRiemann.DedekindStripReflection

/-! The negative part alone detects every zero off the line.
No restriction on real zeros and no estimate on the positive part is used.
Reflection keeps the original field and the distance from its critical line. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Filter Finset FormalDerivativeElementary
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

variable {ρ : ℂ} {b β δ a : ℝ}

theorem linearSharpDeficit_near_right_zero (hz : continuedZeta K ρ = 0)
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hb : 0 < b)
    (hβ : 1-ρ.re < β) (hβ' : β < 1/2) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, Real.exp (-β*T) < linearSharpDeficit K b T (δ*T) := by
  filter_upwards [linearGaussian_deficit_near_right_zero hz hl hu hb hβ hβ' hδ] with T hT
  obtain ⟨Y,R,v,hbR,hD,hv,hs⟩ := hT
  have hd : |Y-T| + R ≤ δ*T := by linarith only [hb,hbR,hD]
  have h := hs.trans_le (linearSharp_deficit_bound K hv hb.le hbR hd)
  exact lt_of_add_lt_add_right h

theorem linearSharpDeficit_near_strip_zero (hz : continuedZeta K ρ = 0)
    (hp : 0 < ρ.re) (ht : ρ.re < 1) (hoff : ρ.re ≠ 1/2) (hb : 0 < b)
    (hβ : 1-max ρ.re (1-ρ.re) < β) (hβ' : β < 1/2) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, Real.exp (-β*T) < linearSharpDeficit K b T (δ*T) := by
  obtain ⟨σ,_,hm,hs,hl,hu⟩ := right_of_strip_zero
    (continuedZeta_strip_zero_iff K hp ht) hz hp ht hoff
  exact linearSharpDeficit_near_right_zero hs hl hu hb (by rwa [hm]) hβ' hδ

theorem strip_bounds_of_linearSharpDeficit (hb : 0 < b) (hδ : 0 < δ) (ha : a ≤ 1/2)
    (h : ∃ᶠ T : ℝ in atTop, linearSharpDeficit K b T (δ*T) ≤ Real.exp (-a*T))
    (hz : continuedZeta K ρ = 0) (hp : 0 < ρ.re) (ht : ρ.re < 1) :
    a ≤ ρ.re ∧ ρ.re ≤ 1-a := by
  have hg : a ≤ 1-max ρ.re (1-ρ.re) := by
    by_contra! hbad
    have hoff : ρ.re ≠ 1/2 := by
      intro he
      rw [he,show (1:ℝ)-1/2 = 1/2 by norm_num,max_self] at hbad
      linarith only [ha,hbad]
    obtain ⟨β,hβ,hβa⟩ := exists_between hbad
    have hs := linearSharpDeficit_near_strip_zero hz hp ht hoff hb hβ (hβa.trans_le ha) hδ
    obtain ⟨T,hup,hlo,hT⟩ := (h.and_eventually (hs.and (eventually_ge_atTop 0))).exists
    exact hlo.not_ge (hup.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hβa.le) hT)))
  exact ⟨by linarith only [hg,le_max_right ρ.re (1-ρ.re)],
    by linarith only [hg,le_max_left ρ.re (1-ρ.re)]⟩

theorem critical_line_of_linearSharpDeficit
    (h : ∀ a ∈ Set.Ioo (0:ℝ) (1/2), ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧
      ∃ᶠ T : ℝ in atTop, linearSharpDeficit K b T (δ*T) ≤ Real.exp (-a*T))
    (hz : continuedZeta K ρ = 0) (hp : 0 < ρ.re) (ht : ρ.re < 1) : ρ.re = 1/2 := by
  have he (a : ℝ) (ha : a ∈ Set.Ioo (0:ℝ) (1/2)) : a ≤ ρ.re ∧ ρ.re ≤ 1-a := by
    obtain ⟨b,δ,hb,hδ,hf⟩ := h a ha
    exact strip_bounds_of_linearSharpDeficit hb hδ ha.2.le hf hz hp ht
  rcases lt_trichotomy ρ.re (1/2) with hl | hmid | hu
  · obtain ⟨a,hl',ha⟩ := exists_between hl
    exact (hl'.not_ge (he a ⟨hp.trans hl',ha⟩).1).elim
  · exact hmid
  · obtain ⟨a,ha,ha'⟩ := exists_between (show 1-ρ.re < 1/2 by linarith)
    linarith only [ha,(he a ⟨(sub_pos.mpr ht).trans ha,ha'⟩).2]

end FormalDerivativeRiemann.Dedekind
