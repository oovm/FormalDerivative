import FormalDerivativeRiemann.DedekindFrobPermutationPair
import FormalDerivativeRiemann.DedekindBandComplement

/-! Identify the complement with a natural multiplicity at each prime, with both finite exceptional sets removed by the moving band. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

open scoped NNReal

noncomputable def primeChannel (K : Type*) [Field K] [NumberField K]
    (moved : Bool) (p : ℕ) : ℕ :=
  if moved then Module.finrank ℚ K - linearMultiplicity K p else linearMultiplicity K p

noncomputable def channelExcess (K : Type*) [Field K] [NumberField K]
    (moved : Bool) (v : ℝ≥0) (b Y R : ℝ) : ℝ :=
  (∑ p ∈ logBandPrimes Y R,
    (primeChannel K moved p : ℝ) * Real.log p * ((p:ℝ)-1)/(p:ℝ)^2 *
      normalWindow v b (Real.log p - Y)) -
    (if moved then (Module.finrank ℚ K : ℝ)-1 else 1) * b

theorem logBand_large (N : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ Y R : ℝ, T/2 ≤ Y → R ≤ T/4 →
      ∀ p ∈ logBandPrimes Y R, N < p := by
  filter_upwards [eventually_ge_atTop (4*(N:ℝ))] with T ht
  intro Y R hy hr p hp
  obtain ⟨hprime,hm⟩ := mem_logBandPrimes.mp hp
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (p:ℝ) by exact_mod_cast hprime.pos)
  exact Nat.cast_lt.mp (show (N:ℝ) < p by linarith only [ht,hy,hr,(abs_le.mp hm).1,hlog])

theorem channelExcess_fixed (θ : 𝓞 K) (he : 0 < θ.exponent)
    (v : ℝ≥0) (b Y R : ℝ) (hl : ∀ p ∈ logBandPrimes Y R, frobThreshold θ < p) :
    channelExcess K false v b Y R = permutationWindow (minpoly ℚ (θ:K)) v b Y R - b := by
  simp only [channelExcess,primeChannel,Bool.false_eq_true,ite_false,one_mul,permutationWindow]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [permutationWeight_eq θ he (hl p hp),linearLogWeight,
    ite_eq_left (mem_logBandPrimes.mp hp).1]

theorem channelExcess_pair (θ : 𝓞 K) (he : 0 < θ.exponent)
    (α : 𝓞 ℚ) (hα : 0 < α.exponent) (moved : Bool)
    (v : ℝ≥0) (b Y R : ℝ)
    (hl : ∀ p ∈ logBandPrimes Y R, max (frobThreshold θ) (frobThreshold α) < p) :
    channelExcess K moved v b Y R =
      pairWindowDeviation (minpoly ℚ (θ:K)) (minpoly ℚ (α:ℚ)) (Module.finrank ℚ K)
        moved v b Y R := by
  cases moved
  · exact channelExcess_fixed θ he v b Y R fun p hp => (max_lt_iff.mp (hl p hp)).1
  simp only [channelExcess,primeChannel,ite_true,pairWindowDeviation,permutationWindow]
  rw [mul_sub,sub_sub_sub_comm,Finset.mul_sum,← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hprime := (mem_logBandPrimes.mp hp).1
    obtain ⟨hK,hQ⟩ := max_lt_iff.mp (hl p hp)
    rw [permutationWeight_eq θ he hK,permutationWeight_eq α hα hQ,linearLogWeight,
      linearLogWeight,ite_eq_left hprime,ite_eq_left hprime,rational_linear_one hprime,
      Nat.cast_one,Nat.cast_sub (linearMultiplicity_le K hprime)]
    ring
  · ring

end FormalDerivativeRiemann.Dedekind
