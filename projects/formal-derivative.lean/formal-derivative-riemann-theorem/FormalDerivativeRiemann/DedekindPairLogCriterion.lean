import FormalDerivativeRiemann.DedekindMangoldtCriterion
import FormalDerivativeRiemann.DedekindPairLogSum

/-! The two inputs are the ideal count and its ordered two-factor count.
No prime predicate or convolution inverse occurs in the test. The
required upper bound on the missing mass remains an arithmetic hypothesis. -/

namespace FormalDerivativeRiemann.Dedekind
open NumberField Finset MeasureTheory Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def pairLogDeficit (K : Type*) [Field K] [NumberField K] (b T D : ℝ) : ℝ :=
  ∫ X in Set.Icc (T-D) (T+D), max (b - pairLogSum K b X) 0

theorem pairLogDeficit_sandwich (K : Type*) [Field K] [NumberField K] (b T D : ℝ) :
    mangoldtDeficit K b T D ≤ pairLogDeficit K b T D ∧
      pairLogDeficit K b T D ≤ degreeOneDeficit K b T D := by
  have hc : IntegrableOn (fun _ : ℝ => b) (Set.Icc (T-D) (T+D)) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hsub : IntegrableOn (fun X => b - pairLogSum K b X) (Set.Icc (T-D) (T+D)) :=
    hc.sub (normInterval_integrableOn (fun n => pairLogWeight K n / n) b _ _)
  have hi := Integrable.pos_part hsub
  exact ⟨setIntegral_mono_on (mangoldt_deficit_integrable K b T D) hi measurableSet_Icc
    (fun X _ => max_le_max (sub_le_sub_left (pairLogSum_sandwich K b X).2 b) le_rfl),
    setIntegral_mono_on hi (degreeOne_deficit_integrable K b T D) measurableSet_Icc
    (fun X _ => max_le_max (sub_le_sub_left (pairLogSum_sandwich K b X).1 b) le_rfl)⟩

variable {ρ : ℂ} {b β δ a : ℝ}

theorem pairLogDeficit_near_strip_zero (hz : continuedZeta K ρ = 0)
    (hp : 0 < ρ.re) (ht : ρ.re < 1) (hoff : ρ.re ≠ 1/2) (hb : 0 < b)
    (hβ : 1-max ρ.re (1-ρ.re) < β) (hβ' : β < 1/2) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, Real.exp (-β*T) < pairLogDeficit K b T (δ*T) := by
  filter_upwards [mangoldtDeficit_near_strip_zero hz hp ht hoff hb hβ hβ' hδ] with T hT
  exact hT.trans_le (pairLogDeficit_sandwich K b T (δ*T)).1

theorem strip_bounds_of_pairLogDeficit (hb : 0 < b) (hδ : 0 < δ) (ha : a ≤ 1/2)
    (h : ∃ᶠ T : ℝ in atTop, pairLogDeficit K b T (δ*T) ≤ Real.exp (-a*T))
    (hz : continuedZeta K ρ = 0) (hp : 0 < ρ.re) (ht : ρ.re < 1) :
    a ≤ ρ.re ∧ ρ.re ≤ 1-a :=
  strip_bounds_of_mangoldtDeficit hb hδ ha
    (h.mono fun T hT => (pairLogDeficit_sandwich K b T (δ*T)).1.trans hT) hz hp ht

theorem critical_line_of_pairLogDeficit
    (h : ∀ a ∈ Set.Ioo (0:ℝ) (1/2), ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧
      ∃ᶠ T : ℝ in atTop, pairLogDeficit K b T (δ*T) ≤ Real.exp (-a*T))
    (hz : continuedZeta K ρ = 0) (hp : 0 < ρ.re) (ht : ρ.re < 1) : ρ.re = 1/2 := by
  refine critical_line_of_mangoldtDeficit ?_ hz hp ht
  intro a ha
  obtain ⟨b,δ,hb,hδ,hf⟩ := h a ha
  exact ⟨b,δ,hb,hδ,hf.mono fun T hT => (pairLogDeficit_sandwich K b T (δ*T)).1.trans hT⟩

end FormalDerivativeRiemann.Dedekind
