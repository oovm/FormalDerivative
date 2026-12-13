import FormalDerivativeRiemann.DedekindFrobRecurringIntervals

/-! Keep the zero and the field of the recurring intervals together in both branches. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

/-- A single generator works for all choices of analytic parameters. -/
def fieldRecurringIntervals (K : Type*) [Field K] [NumberField K] (z : ℂ) : Prop :=
  ∃ θ : 𝓞 K, 0 < θ.exponent ∧ (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K ∧
    recurringPlaceIntervals (minpoly ℚ (θ:K)) z

theorem fieldRecurringIntervals_of_run {z : ℂ} (hx : z.re ≤ 0)
    (h : ∀ r ∈ Set.Ioc (0:ℝ) (1/4), ∀ b : ℝ, 0 < b → positiveChannelRun K z r b) :
    fieldRecurringIntervals K z := by
  obtain ⟨θ,hm,_,hd,he⟩ := exists_primitive_polynomial K
  have hd' : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K := by
    rw [← integer_minpoly_map θ,hm.natDegree_map,hd]
  exact ⟨θ,he,hd',recurringPlaceIntervals_of_run θ he hd' hx h⟩

theorem recurring_intervals_of_right_zero {ρ : ℂ} (hz : continuedZeta K ρ = 0)
    (hlo : 1/2 < ρ.re) (hhi : ρ.re < 1) :
    fieldRecurringIntervals K (ρ-1) ∨
    ∃ σ : ℂ, continuedZeta ℚ σ = 0 ∧ 1/2 < σ.re ∧ σ.re < 1 ∧
      fieldRecurringIntervals ℚ (σ-1) := by
  rcases positive_channel_dichotomy hz hlo hhi with h | ⟨w,hw,hn,h⟩
  · exact Or.inl (fieldRecurringIntervals_of_run (by rw [sub_re,one_re]; linarith) h)
  have hz' := hw.2.resolve_left hn
  have hu : (w+1).re < 1 := by
    by_contra! hle
    exact continuedZeta_ne_zero_of_one_le ℚ hle (by simpa using hn) hz'
  refine Or.inr ⟨w+1,hz',?_,hu,?_⟩
  · rw [add_re,one_re]
    linarith only [hw.1]
  · rw [add_sub_cancel_right]
    rw [add_re,one_re] at hu
    exact fieldRecurringIntervals_of_run (by linarith only [hu]) h

end FormalDerivativeRiemann.Dedekind
