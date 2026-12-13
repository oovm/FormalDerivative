import FormalDerivativeRiemann.DedekindFrobTrimmedChoice

/-! One common positive prime sample for all dilations and the corresponding uniform weight bound. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

/-- One fixed support for every dilation between 1 and B. -/
def commonPrimeSample (B m : ℕ) : Finset ℕ :=
  (Finset.Icc (m^2*B^98) (m^2*B^101)).filter Nat.Prime

theorem commonPrimeSample_card {B m : ℕ} (hB : 0 < B) (hm : 0 < m) :
    (commonPrimeSample B m).card ≤ m^2*B^101 := by
  unfold commonPrimeSample
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Icc]
  have hp : 0 < m^2*B^98 := by positivity
  omega

theorem commonPrimeSample_covers {B m : ℕ} {s : ℝ} (hB : 0 < B) (hm : 0 < m)
    (hs : s ∈ Set.Icc 1 (B:ℝ)) :
    logBandPrimes (logPrimeScale B m - Real.log s) (Real.log B / 2) ⊆ commonPrimeSample B m := by
  intro p hp
  obtain ⟨hpr,ha⟩ := mem_logBandPrimes.mp hp
  have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr hpr.pos
  have h₁ := Real.log_nonneg hs.1
  have h₂ := Real.log_le_log (zero_lt_one.trans_le hs.1) hs.2
  have hlog (a : ℕ) : Real.log ((m:ℝ)^2 * (B:ℝ)^a) =
      2 * Real.log m + a * Real.log B := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    norm_num
  rw [logPrimeScale,hlog,abs_le] at ha
  norm_num at ha
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,hpr⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,← Real.log_le_log_iff (by positivity) hpos,hlog]
    push_cast
    linarith only [ha.1,h₁,h₂]
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,← Real.log_le_log_iff hpos (by positivity),hlog]
    push_cast
    linarith only [ha.2,h₁,h₂]

private theorem log_weight_between {a b p : ℝ} (ha : 0 < a) (h : 1 ≤ p)
    (hl : a ≤ p) (hu : p ≤ b) : Real.log p / p ≤ Real.log b / a := by
  have hpos := ha.trans_le hl
  calc
    _ ≤ Real.log p / a := div_le_div_of_nonneg_left (Real.log_nonneg h) ha hl
    _ ≤ _ := div_le_div_of_nonneg_right (Real.log_le_log hpos hu) ha.le

set_option maxRecDepth 4096 in
theorem commonPrimeSample_bounds {B m : ℕ} (hB : 0 < B) (hm : 0 < m)
    {ω : ℕ → ℝ} (hw : ∀ p : ℕ, p.Prime → ω p ∈ Set.Icc 0 (Real.log p / p))
    {p : ℕ} (hp : p ∈ commonPrimeSample B m) :
    (0 < p ∧ (p:ℝ) ≤ (m:ℝ)^2 * (B:ℝ)^101) ∧
      ω p ∈ Set.Icc 0 (Real.log ((m:ℝ)^2 * (B:ℝ)^101) / ((m:ℝ)^2 * (B:ℝ)^98)) := by
  obtain ⟨hi,hpr⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have h₁ : (m:ℝ)^2 * (B:ℝ)^98 ≤ (p:ℝ) := by exact_mod_cast hl
  have h₂ : (p:ℝ) ≤ (m:ℝ)^2 * (B:ℝ)^101 := by exact_mod_cast hu
  have hden : 0 < (m:ℝ)^2 * (B:ℝ)^98 := by positivity
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hpr.one_le
  have hlog := log_weight_between (a := (m:ℝ)^2 * (B:ℝ)^98)
    (b := (m:ℝ)^2 * (B:ℝ)^101) (p := (p:ℝ)) hden hp' h₁ h₂
  exact ⟨⟨hpr.pos,h₂⟩,(hw p hpr).1,(hw p hpr).2.trans hlog⟩

end FormalDerivativeRiemann.Dedekind
