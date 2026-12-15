import FormalDerivativeRiemann.DedekindDeficitCut

/-! At each selected scale only a finite collection of one-sided
inequalities is required. The collection depends on the scale. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Filter Finset MeasureTheory FormalDerivativeElementary
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K : Type*} [Field K] [NumberField K]
variable {ρ : ℂ} {b β δ a : ℝ}

def CutBound (K : Type*) [Field K] [NumberField K] (b T D A : ℝ) : Prop :=
  ∀ l ∈ deficitStarts b T D, ∀ u ∈ deficitEnds b T D,
    T-D ≤ l → l < u → u ≤ T+D → deficitCut K b T D l u ≤ A

theorem cutBound_iff_intervals (K : Type*) [Field K] [NumberField K]
    {T D A : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ A) :
    CutBound K b T D A ↔
      ∀ L U : ℝ, T-D ≤ L → L < U → U ≤ T+D → signedDeficit K b L U ≤ A := by
  constructor
  · intro h L U hl hlu hu
    by_contra! hn
    obtain ⟨l,h₁,u,h₂,hL,hlt,hU,hd⟩ := signedDeficit_events hb hl hlu.le hu (ha.trans_lt hn)
    rw [signedDeficit_eq_cut K hb hL hlt.le hU] at hd
    exact hn.not_ge (hd.trans (h l h₁ u h₂ hL hlt hU))
  · intro h l _ u _ hl hlu hu
    rw [← signedDeficit_eq_cut K hb hl hlu.le hu]
    exact h l u hl hlu hu

theorem strip_bounds_of_cutBound (hb : 0 < b) (hδ : 0 < δ) (ha : a ≤ 1/2)
    (h : ∃ᶠ T : ℝ in atTop, CutBound K b T (δ*T) (Real.exp (-a*T)))
    (hz : continuedZeta K ρ = 0) (hp : 0 < ρ.re) (ht : ρ.re < 1) :
    a ≤ ρ.re ∧ ρ.re ≤ 1-a := by
  have hg : a ≤ 1-max ρ.re (1-ρ.re) := by
    by_contra! hbad
    have hoff : ρ.re ≠ 1/2 := by
      intro he
      rw [he,show (1:ℝ)-1/2 = 1/2 by norm_num,max_self] at hbad
      linarith only [ha,hbad]
    obtain ⟨β,hβ,hβa⟩ := exists_between hbad
    have hs := deficitCut_near_strip_zero hz hp ht hoff hb hβ (hβa.trans_le ha) hδ
    obtain ⟨T,hup,hlo,hT⟩ := (h.and_eventually (hs.and (eventually_ge_atTop 0))).exists
    obtain ⟨l,hl,u,hu,h₁,h₂,h₃,hd⟩ := hlo
    exact hd.not_ge ((hup l hl u hu h₁ h₂ h₃).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hβa.le) hT)))
  exact ⟨by linarith only [hg,le_max_right ρ.re (1-ρ.re)],
    by linarith only [hg,le_max_left ρ.re (1-ρ.re)]⟩

theorem critical_line_of_cutBound
    (h : ∀ a ∈ Set.Ioo (0:ℝ) (1/2), ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧
      ∃ᶠ T : ℝ in atTop, CutBound K b T (δ*T) (Real.exp (-a*T)))
    (hz : continuedZeta K ρ = 0) (hp : 0 < ρ.re) (ht : ρ.re < 1) : ρ.re = 1/2 := by
  have he (a : ℝ) (ha : a ∈ Set.Ioo (0:ℝ) (1/2)) : a ≤ ρ.re ∧ ρ.re ≤ 1-a := by
    obtain ⟨b,δ,hb,hδ,hf⟩ := h a ha
    exact strip_bounds_of_cutBound hb hδ ha.2.le hf hz hp ht
  rcases lt_trichotomy ρ.re (1/2) with hl | hmid | hu
  · obtain ⟨a,hl',ha⟩ := exists_between hl
    exact (hl'.not_ge (he a ⟨hp.trans hl',ha⟩).1).elim
  · exact hmid
  · obtain ⟨a,ha,ha'⟩ := exists_between (show 1-ρ.re < 1/2 by linarith)
    linarith only [ha,(he a ⟨(sub_pos.mpr ht).trans ha,ha'⟩).2]

end FormalDerivativeRiemann.Dedekind
