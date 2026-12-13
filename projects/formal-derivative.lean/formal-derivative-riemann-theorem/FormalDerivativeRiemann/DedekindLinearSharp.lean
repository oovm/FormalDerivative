import FormalDerivativeRiemann.DedekindLinearContinuation
import FormalDerivativeRiemann.DedekindFrobFiniteCut
import FormalDerivativeElementary.NormalWindowDeficit

/-! Keep all degree-one prime ideals of K on the half-open interval.
A centered deficit requires equality of the truncated and full samples;
a positive excess needs only inclusion. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Filter Finset FormalDerivativeElementary
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def linearIntervalPrimes (b X : ℝ) : Finset ℕ :=
  (logBandPrimes X b).filter fun p => X-b ≤ Real.log p ∧ Real.log p < X

theorem mem_linearIntervalPrimes {b X : ℝ} {p : ℕ} :
    p ∈ linearIntervalPrimes b X ↔ p.Prime ∧ X-b ≤ Real.log p ∧ Real.log p < X := by
  rw [linearIntervalPrimes, mem_filter, mem_logBandPrimes]
  refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,abs_le.mpr ?_⟩,h.2⟩⟩
  constructor <;> linarith only [h.2.1,h.2.2]

noncomputable def linearSharp (K : Type*) [Field K] [NumberField K] (b X : ℝ) : ℝ :=
  ∑ p ∈ linearIntervalPrimes b X, linearLogWeight K p

private theorem linear_weight_pos (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) : 0 ≤ linearLogWeight K p := by
  have ho : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have hl := Real.log_nonneg ho
  have hs := sub_nonneg.mpr ho
  rw [linearLogWeight, ite_eq_left hp]
  positivity

theorem linearSharp_sample {b Y R t : ℝ} (hb : b ≤ R) (ht : |t| ≤ R) :
    (logBandPrimes Y (2*R)).filter
      (fun p : ℕ => t ∈ Set.Ioc (Real.log p - Y) (Real.log p - Y + b)) =
      linearIntervalPrimes b (Y+t) := by
  ext p
  rw [mem_filter, mem_logBandPrimes, Set.mem_Ioc, mem_linearIntervalPrimes]
  constructor
  · rintro ⟨⟨hp,_⟩,hl,hu⟩
    exact ⟨hp,by linarith,by linarith⟩
  · rintro ⟨hp,hl,hu⟩
    obtain ⟨htl,htu⟩ := abs_le.mp ht
    refine ⟨⟨hp,abs_le.mpr ⟨?_,?_⟩⟩,?_,?_⟩ <;> linarith

theorem linearSharp_of_deviation (K : Type*) [Field K] [NumberField K]
    {b Y R A : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hb : 0 ≤ b) (hbR : b ≤ R) (ha : 0 ≤ A)
    (h : A + 2*b*Real.exp (-(R^2)/(2*(v:ℝ))) <
      |(∑ p ∈ logBandPrimes Y (2*R), linearLogWeight K p *
        normalWindow v b (Real.log p - Y)) - b|) :
    ∃ X : ℝ, |X-Y| ≤ 3*R ∧ A < |linearSharp K b X - b| := by
  let s := logBandPrimes Y (2*R)
  let x := fun p : ℕ => Real.log p - Y
  let w := linearLogWeight K
  have hw (p : ℕ) (hp : p ∈ s) : 0 ≤ w p :=
    linear_weight_pos K p (mem_logBandPrimes.mp hp).1
  have hr := hb.trans hbR
  have hex := Real.exp_pos (-(R^2)/(2*(v:ℝ)))
  rcases lt_abs.mp h with hpos | hneg
  · have hs : b+A < ∑ p ∈ s, w p * normalWindow v b (x p) := by
      change b+A < ∑ p ∈ logBandPrimes Y (2*R), linearLogWeight K p *
        normalWindow v b (Real.log p - Y)
      linarith only [hpos,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb) hex.le]
    obtain ⟨t,ht⟩ := normalWindow_sharp s x w hv hb hs
    let S := s.filter (fun p => t ∈ Set.Ioc (x p) (x p+b))
    have hne : S.Nonempty := by
      by_contra! hempty
      change b+A < ∑ p ∈ S, w p at ht
      rw [hempty,sum_empty] at ht
      exact (add_nonneg hb ha).not_gt ht
    obtain ⟨p,hp⟩ := hne
    obtain ⟨hm,hl,hu⟩ := mem_filter.mp hp
    obtain ⟨hl',hu'⟩ := abs_le.mp (mem_logBandPrimes.mp hm).2
    change Real.log p - Y < t at hl
    change t ≤ Real.log p - Y + b at hu
    refine ⟨Y+t, by rw [add_sub_cancel_left]; exact abs_le.mpr ⟨by linarith,by linarith⟩, ?_⟩
    apply lt_abs.mpr
    left
    rw [lt_sub_iff_add_lt, add_comm A]
    refine ht.trans_le (sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · intro k hk
      obtain ⟨hkm,hkl,hku⟩ := mem_filter.mp hk
      exact mem_linearIntervalPrimes.mpr ⟨(mem_logBandPrimes.mp hkm).1,
        by unfold x at hku; linarith,by unfold x at hkl; linarith⟩
    · exact fun k hk _ => linear_weight_pos K k (mem_linearIntervalPrimes.mp hk).1
  · have hn : 0 ≤ ∑ p ∈ s, w p * normalWindow v b (x p) :=
      sum_nonneg fun p hp => mul_nonneg (hw p hp) (normalWindow_nonneg v hb _)
    change A + 2*b*Real.exp (-(R^2)/(2*(v:ℝ))) <
      -((∑ p ∈ s, w p * normalWindow v b (x p)) - b) at hneg
    have hba : 0 ≤ b-A := by
      linarith only [hn,hneg,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb) hex.le]
    obtain ⟨t,ht,hs⟩ := normalWindow_central_deficit s x w hw hv hb hr hba
      (by linarith only [hneg,mul_nonneg ha hex.le])
    unfold s x at hs
    rw [linearSharp_sample hbR ht] at hs
    refine ⟨Y+t,by rw [add_sub_cancel_left]; linarith,lt_abs.mpr (Or.inr ?_)⟩
    change linearSharp K b (Y+t) < b-A at hs
    linarith only [hs]

end FormalDerivativeRiemann.Dedekind
