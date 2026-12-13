import FormalDerivativeRiemann.DedekindLinearScales
import FormalDerivativeElementary.NormalWindowL1

/-! On bounded sets the sharp sum is a finite sum of step functions.
The complete interval controls a positive excursion everywhere, and a
negative excursion on the central part where truncation loses no primes. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Filter Finset FormalDerivativeElementary
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {K : Type*} [Field K] [NumberField K]

open MeasureTheory

variable {T D Y R b : ℝ}

theorem linearSharp_integrableOn (K : Type*) [Field K] [NumberField K]
    (b T D : ℝ) :
    IntegrableOn (linearSharp K b) (Set.Icc (T-D) (T+D)) := by
  let B := max b D
  let S := logBandPrimes T (2*B)
  let I := fun p : ℕ => Set.Ioc (Real.log p) (Real.log p + b)
  let f := fun (p : ℕ) => (I p).indicator (fun _ => linearLogWeight K p)
  have hf (p : ℕ) (_ : p ∈ S) : Integrable (f p) := by
    exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  refine (integrable_finsetSum S hf).integrableOn.congr_fun ?_ measurableSet_Icc
  intro X hX
  have hx : |X-T| ≤ B := by
    apply le_trans _ (le_max_right b D)
    exact abs_le.mpr ⟨by linarith only [hX.1],by linarith only [hX.2]⟩
  have hS : S.filter (fun p => X ∈ I p) = linearIntervalPrimes b X := by
    have h := linearSharp_sample (Y := T) (le_max_left b D) hx
    rw [add_sub_cancel] at h
    refine Eq.trans ?_ h
    refine filter_congr fun p _ => ?_
    simp only [I,Set.mem_Ioc]
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  change (∑ p ∈ S, f p X) = linearSharp K b X
  rw [linearSharp, ← hS, sum_filter]
  exact sum_congr rfl fun p _ => by simp [f, Set.indicator]

noncomputable def linearSharpError (K : Type*) [Field K] [NumberField K] (b T D : ℝ) : ℝ :=
  ∫ X in Set.Icc (T-D) (T+D), |linearSharp K b X - b|

private theorem sharp_sample_upper (K : Type*) [Field K] [NumberField K]
    (hb : 0 ≤ b) (hbR : b ≤ R) (E : ℝ → ℝ) (hn : ∀ t, 0 ≤ E t)
    (hw : ∀ p : ℕ, p.Prime → 0 ≤ linearLogWeight K p)
    (hin : ∀ t : ℝ, |t| ≤ 3*R → E t = |linearSharp K b (Y+t) - b|) (t : ℝ) :
    (∑ p ∈ (logBandPrimes Y (2*R)).filter
      (fun p : ℕ => t ∈ Set.Ioc (Real.log p - Y) (Real.log p - Y + b)),
      linearLogWeight K p) - b ≤ E t := by
  let S := (logBandPrimes Y (2*R)).filter
    (fun p : ℕ => t ∈ Set.Ioc (Real.log p - Y) (Real.log p - Y + b))
  change (∑ p ∈ S, linearLogWeight K p) - b ≤ E t
  by_cases hs : S.Nonempty
  · obtain ⟨p,hp⟩ := hs
    obtain ⟨hm,hl,hu⟩ := mem_filter.mp hp
    obtain ⟨hl',hu'⟩ := abs_le.mp (mem_logBandPrimes.mp hm).2
    rw [hin t (abs_le.mpr ⟨by linarith,by linarith⟩)]
    apply le_trans _ (le_abs_self (linearSharp K b (Y+t) - b))
    refine sub_le_sub ?_ le_rfl
    unfold linearSharp
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun k hk _ => hw k (mem_linearIntervalPrimes.mp hk).1)
    intro k hk
    obtain ⟨hkm,hkl,hku⟩ := mem_filter.mp hk
    exact mem_linearIntervalPrimes.mpr ⟨(mem_logBandPrimes.mp hkm).1,by linarith,by linarith⟩
  · rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
    exact (sub_nonpos.mpr hb).trans (hn t)

private theorem sharp_sample_lower (K : Type*) [Field K] [NumberField K]
    (hb : 0 ≤ b) (hbR : b ≤ R) (E : ℝ → ℝ)
    (hin : ∀ t : ℝ, |t| ≤ 3*R → E t = |linearSharp K b (Y+t) - b|) (t : ℝ) (ht : |t| ≤ R) :
    b - (∑ p ∈ (logBandPrimes Y (2*R)).filter
      (fun p : ℕ => t ∈ Set.Ioc (Real.log p - Y) (Real.log p - Y + b)),
      linearLogWeight K p) ≤ E t := by
  rw [linearSharp_sample hbR ht, hin t (by linarith)]
  change b - linearSharp K b (Y+t) ≤ |linearSharp K b (Y+t) - b|
  rw [abs_sub_comm]
  exact le_abs_self _

private theorem sharp_error_translate (K : Type*) [Field K] [NumberField K] (b T D Y : ℝ) :
    (∫ t : ℝ, (Set.Icc (T-D) (T+D)).indicator
      (fun X => |linearSharp K b X - b|) (Y+t)) = linearSharpError K b T D := by
  let F := (Set.Icc (T-D) (T+D)).indicator (fun X => |linearSharp K b X - b|)
  exact (integral_add_left_eq_self F Y).trans
    (integral_indicator (f := fun X => |linearSharp K b X - b|) measurableSet_Icc)

private theorem sharp_error_integrable (K : Type*) [Field K] [NumberField K] (b T D : ℝ) :
    Integrable ((Set.Icc (T-D) (T+D)).indicator (fun X => |linearSharp K b X - b|)) := by
  have hc : IntegrableOn (fun _ : ℝ => b) (Set.Icc (T-D) (T+D)) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hsub : IntegrableOn (fun X => linearSharp K b X - b) (Set.Icc (T-D) (T+D)) :=
    (linearSharp_integrableOn K b T D).sub hc
  exact (integrable_indicator_iff measurableSet_Icc).mpr (Integrable.abs hsub)

private theorem sharp_error_inside {f : ℝ → ℝ} (hD : |Y-T| + 3*R ≤ D)
    (t : ℝ) (ht : |t| ≤ 3*R) :
    (Set.Icc (T-D) (T+D)).indicator f (Y+t) = f (Y+t) := by
  have hj : Y+t ∈ Set.Icc (T-D) (T+D) := by
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    exact ⟨by linarith only [hD,hl,neg_le_abs (Y-T)],by linarith only [hD,hu,le_abs_self (Y-T)]⟩
  exact Set.indicator_of_mem hj f

theorem linearSharp_integral_bound (K : Type*) [Field K] [NumberField K]
    {v : ℝ≥0} (hv : 1 ≤ (v:ℝ)) (hb : 0 ≤ b) (hbR : b ≤ R)
    (hD : |Y-T| + 3*R ≤ D) :
    |(∑ p ∈ logBandPrimes Y (2*R), linearLogWeight K p *
      normalWindow v b (Real.log p - Y)) - b| ≤
      linearSharpError K b T D + 2*b*Real.exp (-(R^2)/(2*(v:ℝ))) := by
  let J := Set.Icc (T-D) (T+D)
  let F := J.indicator (fun X => |linearSharp K b X - b|)
  let E := fun t => F (Y+t)
  have hi : Integrable F := sharp_error_integrable K b T D
  have hi' : Integrable E :=
    (measurePreserving_add_left (volume : Measure ℝ) Y).integrable_comp_of_integrable
      (g := F) hi
  have he : (∫ t, E t) = linearSharpError K b T D := sharp_error_translate K b T D Y
  have hn (t : ℝ) : 0 ≤ E t := by
    by_cases ht : Y+t ∈ J
    · exact (abs_nonneg (linearSharp K b (Y+t) - b)).trans_eq
        (Set.indicator_of_mem ht (fun X => |linearSharp K b X - b|)).symm
    · exact le_of_eq (Set.indicator_of_notMem ht (fun X => |linearSharp K b X - b|)).symm
  have hw (p : ℕ) (hp : p.Prime) : 0 ≤ linearLogWeight K p := by
    have ho : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
    have hl := Real.log_nonneg ho
    have hs := sub_nonneg.mpr ho
    rw [linearLogWeight, ite_eq_left hp]
    positivity
  have hin (t : ℝ) (ht : |t| ≤ 3*R) : E t = |linearSharp K b (Y+t) - b| :=
    sharp_error_inside (f := fun X => |linearSharp K b X - b|) hD t ht
  have hupper := sharp_sample_upper (Y := Y) (R := R) K hb hbR E hn hw hin
  have hlower := sharp_sample_lower (Y := Y) (R := R) K hb hbR E hin
  have bound := normalWindow_l1_bound (v := v) (b := b) (R := R)
    (logBandPrimes Y (2*R)) (fun p : ℕ => Real.log p - Y)
    (linearLogWeight K) (fun p hp => hw p (mem_logBandPrimes.mp hp).1)
    hv hb (hb.trans hbR) E hi' hn hupper hlower
  rw [he] at bound
  exact bound

end FormalDerivativeRiemann.Dedekind
