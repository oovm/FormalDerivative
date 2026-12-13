import FormalDerivativeRiemann.DedekindLinearDeficitIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Remove the reciprocal correction from the logarithmic derivative.
Each prime has reciprocal at most exp (b-X). Only missing mass matters,
so the cost uses the baseline b, not an upper bound for the prime sum. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Filter Finset FormalDerivativeElementary
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {K : Type*} [Field K] [NumberField K]

open MeasureTheory

variable {T D Y R b : ℝ}

noncomputable def degreeOneSum (K : Type*) [Field K] [NumberField K] (b X : ℝ) : ℝ :=
  ∑ p ∈ linearIntervalPrimes b X, (linearMultiplicity K p : ℝ) * Real.log p / p

noncomputable def degreeOneDeficit (K : Type*) [Field K] [NumberField K] (b T D : ℝ) : ℝ :=
  ∫ X in Set.Icc (T-D) (T+D), max (b - degreeOneSum K b X) 0

theorem degreeOne_shortfall_compare (K : Type*) [Field K] [NumberField K]
    (hb : 0 ≤ b) (X : ℝ) :
    max (b - linearSharp K b X) 0 ≤
      max (b - degreeOneSum K b X) 0 + b * Real.exp b * Real.exp (-X) := by
  let c := Real.exp (b-X)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hsum : (1-c) * degreeOneSum K b X ≤ linearSharp K b X := by
    rw [degreeOneSum,linearSharp,mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hprime,hl,_⟩ := mem_linearIntervalPrimes.mp hp
    have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hprime.one_le
    have hpos : 0 < (p:ℝ) := zero_lt_one.trans_le h1
    have hr : (p:ℝ)⁻¹ ≤ c := by
      rw [← Real.exp_log hpos,← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    have hw : 0 ≤ (linearMultiplicity K p : ℝ) * Real.log p / p :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)) hpos.le
    refine (mul_le_mul_of_nonneg_right (sub_le_sub_left hr 1) hw).trans_eq ?_
    rw [linearLogWeight,ite_eq_left hprime]
    field_simp
  have hzero : 0 ≤ linearSharp K b X := by
    unfold linearSharp
    refine sum_nonneg fun p hp => ?_
    have hprime := (mem_linearIntervalPrimes.mp hp).1
    have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hprime.one_le
    have hlog := Real.log_nonneg h1
    have hsub := sub_nonneg.mpr h1
    rw [linearLogWeight,ite_eq_left hprime]
    positivity
  rw [mul_assoc b,← Real.exp_add,← sub_eq_add_neg]
  change _ ≤ _ + b*c
  apply max_le _ (add_nonneg (le_max_right _ _) (mul_nonneg hb hc))
  rcases le_total c 1 with h | h
  · rcases le_total b (degreeOneSum K b X) with he | he
    · linarith only [hsum,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h),
        le_max_right (b-degreeOneSum K b X) 0]
    · linarith only [hsum,mul_le_mul_of_nonneg_left he hc,le_max_left (b-degreeOneSum K b X) 0]
  · linarith only [hzero,mul_le_mul_of_nonneg_left h hb,le_max_right (b-degreeOneSum K b X) 0]

theorem degreeOneSum_integrableOn (K : Type*) [Field K] [NumberField K]
    (b T D : ℝ) :
    IntegrableOn (degreeOneSum K b) (Set.Icc (T-D) (T+D)) := by
  let B := max b D
  let S := logBandPrimes T (2*B)
  let I := fun p : ℕ => Set.Ioc (Real.log p) (Real.log p + b)
  let f := fun (p : ℕ) => (I p).indicator (fun _ => (linearMultiplicity K p : ℝ) * Real.log p / p)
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
  change (∑ p ∈ S, f p X) = degreeOneSum K b X
  rw [degreeOneSum, ← hS, sum_filter]
  exact sum_congr rfl fun p _ => by simp [f, Set.indicator]

theorem degreeOne_deficit_integrable (K : Type*) [Field K] [NumberField K] (b T D : ℝ) :
    IntegrableOn (fun X => max (b - degreeOneSum K b X) 0) (Set.Icc (T-D) (T+D)) := by
  have hc : IntegrableOn (fun _ : ℝ => b) (Set.Icc (T-D) (T+D)) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hsub : IntegrableOn (fun X => b - degreeOneSum K b X) (Set.Icc (T-D) (T+D)) :=
    hc.sub (degreeOneSum_integrableOn K b T D)
  exact Integrable.pos_part hsub

theorem degreeOne_deficit_compare (K : Type*) [Field K] [NumberField K]
    (hb : 0 ≤ b) (T D : ℝ) :
    linearSharpDeficit K b T D ≤ degreeOneDeficit K b T D + b * Real.exp b * Real.exp (-(T-D)) := by
  let J := Set.Icc (T-D) (T+D)
  let f := fun X => max (b - degreeOneSum K b X) 0
  let g := fun X : ℝ => b * Real.exp b * Real.exp (-X)
  have hf : IntegrableOn f J := degreeOne_deficit_integrable K b T D
  have hg : IntegrableOn g (Set.Ioi (T-D)) :=
    (integrableOn_exp_neg_Ioi _).const_mul _
  have hg' : IntegrableOn g J := by
    have hcont : Continuous g := by unfold g; fun_prop
    exact hcont.integrableOn_Icc
  have htail : (∫ X in J, g X) ≤ b * Real.exp b * Real.exp (-(T-D)) := by
    unfold J
    rw [integral_Icc_eq_integral_Ioc]
    refine (setIntegral_mono_set (s := Set.Ioc (T-D) (T+D)) hg (Filter.Eventually.of_forall fun X => ?_)
      (Filter.Eventually.of_forall fun X hx => hx.1)).trans_eq ?_
    · exact mul_nonneg (mul_nonneg hb (Real.exp_pos _).le) (Real.exp_pos _).le
    · unfold g
      rw [integral_const_mul,integral_exp_neg_Ioi]
  calc
    _ ≤ ∫ X in J, f X + g X := by
      refine setIntegral_mono_on (linearSharp_deficit_integrable K b T D)
        (hf.add hg') measurableSet_Icc fun X _ => degreeOne_shortfall_compare K hb X
    _ ≤ _ := by
      rw [integral_add hf hg']
      exact add_le_add le_rfl htail

end FormalDerivativeRiemann.Dedekind
