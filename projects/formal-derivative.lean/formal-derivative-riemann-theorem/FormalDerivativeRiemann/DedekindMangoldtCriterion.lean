import FormalDerivativeRiemann.DedekindDegreeOneCriterion
import FormalDerivativeRiemann.DedekindMangoldtDeficit

/-! Even after restoring every higher prime power in the ideal-count
logarithmic derivative, each off-line zero forces missing mass at every
late scale. Shrink the central interval as the exponent approaches 1/2. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Filter Finset MeasureTheory FormalDerivativeElementary
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]
variable {ρ : ℂ} {b β δ a : ℝ}

theorem mangoldtDeficit_mono (K : Type*) [Field K] [NumberField K]
    (b T : ℝ) {D D' : ℝ} (hd : D ≤ D') :
    mangoldtDeficit K b T D ≤ mangoldtDeficit K b T D' := by
  unfold mangoldtDeficit
  refine setIntegral_mono_set (mangoldt_deficit_integrable K b T D')
    (Filter.Eventually.of_forall fun _ => le_max_right _ _) ?_
  exact Filter.Eventually.of_forall fun X hx =>
    ⟨(sub_le_sub_left hd T).trans hx.1,hx.2.trans (add_le_add_right hd T)⟩

theorem mangoldtDeficit_near_strip_zero (hz : continuedZeta K ρ = 0)
    (hp : 0 < ρ.re) (ht : ρ.re < 1) (hoff : ρ.re ≠ 1/2) (hb : 0 < b)
    (hβ : 1-max ρ.re (1-ρ.re) < β) (hβ' : β < 1/2) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, Real.exp (-β*T) < mangoldtDeficit K b T (δ*T) := by
  obtain ⟨γ,hγ,hγβ⟩ := exists_between hβ
  let d := min δ (1-2*β)
  have hd : 0 < d := lt_min hδ (by linarith)
  have hd' : d ≤ 1-2*β := min_le_right _ _
  obtain ⟨A,hA,hcomp⟩ := mangoldt_deficit_compare K
  let C := A * Real.exp b
  have hc : 0 ≤ C := mul_nonneg hA.le (Real.exp_pos _).le
  have hgap : 0 < β-γ := sub_pos.mpr hγβ
  filter_upwards [degreeOneDeficit_near_strip_zero hz hp ht hoff hb hγ
    (hγβ.trans hβ') hd,eventually_ge_atTop (C/(β-γ)),eventually_ge_atTop 0] with T hT hC h0
  have hcost : Real.exp (-β*T) + C * Real.exp (-((T-d*T)/2)) ≤ Real.exp (-γ*T) := by
    have he : C+1 ≤ Real.exp ((β-γ)*T) := by
      linarith only [(div_le_iff₀ hgap).mp hC,Real.add_one_le_exp ((β-γ)*T)]
    have he' : Real.exp (-((T-d*T)/2)) ≤ Real.exp (-β*T) := by
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right hd' h0]
    have hh := mul_le_mul_of_nonneg_right he (Real.exp_pos (-β*T)).le
    rw [← Real.exp_add,show (β-γ)*T + -β*T = -γ*T by ring] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left he' hc]
  have hbound := (hcomp b T (d*T)).2
  rw [sub_eq_add_neg b,Real.exp_add,← mul_assoc] at hbound
  have hsmall := (hcost.trans_lt hT).trans_le hbound
  exact (lt_of_add_lt_add_right hsmall).trans_le (mangoldtDeficit_mono K b T
    (mul_le_mul_of_nonneg_right (min_le_left δ (1-2*β)) h0))

theorem strip_bounds_of_mangoldtDeficit (hb : 0 < b) (hδ : 0 < δ) (ha : a ≤ 1/2)
    (h : ∃ᶠ T : ℝ in atTop, mangoldtDeficit K b T (δ*T) ≤ Real.exp (-a*T))
    (hz : continuedZeta K ρ = 0) (hp : 0 < ρ.re) (ht : ρ.re < 1) :
    a ≤ ρ.re ∧ ρ.re ≤ 1-a := by
  have hg : a ≤ 1-max ρ.re (1-ρ.re) := by
    by_contra! hbad
    have hoff : ρ.re ≠ 1/2 := by
      intro he
      rw [he,show (1:ℝ)-1/2 = 1/2 by norm_num,max_self] at hbad
      linarith only [ha,hbad]
    obtain ⟨β,hβ,hβa⟩ := exists_between hbad
    have hs := mangoldtDeficit_near_strip_zero hz hp ht hoff hb hβ (hβa.trans_le ha) hδ
    obtain ⟨T,hup,hlo,hT⟩ := (h.and_eventually (hs.and (eventually_ge_atTop 0))).exists
    exact hlo.not_ge (hup.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hβa.le) hT)))
  exact ⟨by linarith only [hg,le_max_right ρ.re (1-ρ.re)],
    by linarith only [hg,le_max_left ρ.re (1-ρ.re)]⟩

theorem critical_line_of_mangoldtDeficit
    (h : ∀ a ∈ Set.Ioo (0:ℝ) (1/2), ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧
      ∃ᶠ T : ℝ in atTop, mangoldtDeficit K b T (δ*T) ≤ Real.exp (-a*T))
    (hz : continuedZeta K ρ = 0) (hp : 0 < ρ.re) (ht : ρ.re < 1) : ρ.re = 1/2 := by
  have he (a : ℝ) (ha : a ∈ Set.Ioo (0:ℝ) (1/2)) : a ≤ ρ.re ∧ ρ.re ≤ 1-a := by
    obtain ⟨b,δ,hb,hδ,hf⟩ := h a ha
    exact strip_bounds_of_mangoldtDeficit hb hδ ha.2.le hf hz hp ht
  rcases lt_trichotomy ρ.re (1/2) with hl | hmid | hu
  · obtain ⟨a,hl',ha⟩ := exists_between hl
    exact (hl'.not_ge (he a ⟨hp.trans hl',ha⟩).1).elim
  · exact hmid
  · obtain ⟨a,ha,ha'⟩ := exists_between (show 1-ρ.re < 1/2 by linarith)
    linarith only [ha,(he a ⟨(sub_pos.mpr ht).trans ha,ha'⟩).2]

end FormalDerivativeRiemann.Dedekind
