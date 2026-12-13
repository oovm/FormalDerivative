import FormalDerivativeRiemann.DedekindLinearIntegral
import FormalDerivativeElementary.NormalWindowShortfall

/-! Only count the missing degree-one weight. The half-open convention
ensures exact sampling on the center, including at prime endpoints. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Filter Finset FormalDerivativeElementary
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {K : Type*} [Field K] [NumberField K]

open MeasureTheory

variable {T D Y R b : ℝ}

noncomputable def linearSharpDeficit (K : Type*) [Field K] [NumberField K] (b T D : ℝ) : ℝ :=
  ∫ X in Set.Icc (T-D) (T+D), max (b - linearSharp K b X) 0

theorem linearSharp_deficit_integrable (K : Type*) [Field K] [NumberField K] (b T D : ℝ) :
    IntegrableOn (fun X => max (b - linearSharp K b X) 0) (Set.Icc (T-D) (T+D)) := by
  have hc : IntegrableOn (fun _ : ℝ => b) (Set.Icc (T-D) (T+D)) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hsub : IntegrableOn (fun X => b - linearSharp K b X) (Set.Icc (T-D) (T+D)) :=
    hc.sub (linearSharp_integrableOn K b T D)
  exact Integrable.pos_part hsub

theorem linearSharp_deficit_bound (K : Type*) [Field K] [NumberField K]
    {v : ℝ≥0} (hv : 1 ≤ (v:ℝ)) (hb : 0 ≤ b) (hbR : b ≤ R)
    (hD : |Y-T| + R ≤ D) :
    b - (∑ p ∈ logBandPrimes Y (2*R), linearLogWeight K p *
      normalWindow v b (Real.log p - Y)) ≤
      linearSharpDeficit K b T D + 2*b*Real.exp (-(R^2)/(2*(v:ℝ))) := by
  let J := Set.Icc (T-D) (T+D)
  let g := fun X => max (b - linearSharp K b X) 0
  let F := J.indicator g
  let E := fun t => F (Y+t)
  have hi : Integrable F := (integrable_indicator_iff measurableSet_Icc).mpr
    (linearSharp_deficit_integrable K b T D)
  have hi' : Integrable E :=
    (measurePreserving_add_left (volume : Measure ℝ) Y).integrable_comp_of_integrable
      (g := F) hi
  have he : (∫ t, E t) = linearSharpDeficit K b T D :=
    (integral_add_left_eq_self F Y).trans (integral_indicator (f := g) measurableSet_Icc)
  have hn (t : ℝ) : 0 ≤ E t := Set.indicator_nonneg (fun _ _ => le_max_right _ _) _
  have hw (p : ℕ) (hp : p.Prime) : 0 ≤ linearLogWeight K p := by
    have ho : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
    have hl := Real.log_nonneg ho
    have hs := sub_nonneg.mpr ho
    rw [linearLogWeight, ite_eq_left hp]
    positivity
  rw [← he]
  refine normalWindow_l1_deficit (logBandPrimes Y (2*R)) (fun p : ℕ => Real.log p - Y)
    (linearLogWeight K) (fun p hp => hw p (mem_logBandPrimes.mp hp).1)
    hv hb (hb.trans hbR) E hi' hn ?_
  intro t ht
  have hj : Y+t ∈ J := by
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    exact ⟨by linarith only [hD,hl,neg_le_abs (Y-T)],by linarith only [hD,hu,le_abs_self (Y-T)]⟩
  unfold E F
  rw [linearSharp_sample hbR ht,Set.indicator_of_mem hj]
  exact le_max_left _ _

end FormalDerivativeRiemann.Dedekind
