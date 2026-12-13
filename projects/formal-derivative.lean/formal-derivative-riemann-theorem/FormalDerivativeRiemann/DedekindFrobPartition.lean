import FormalDerivativeRiemann.DedekindFrobBand

/-! For each sufficiently large prime, only the class of its actual lift can contribute to the given fixed-count fiber. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

theorem frobClass_partition (θ : 𝓞 K) (he : 0 < θ.exponent) {p : ℕ} (hp : p.Prime)
    (ht : frobThreshold θ < p) (k : ℕ) (w : ℝ) :
    (∑ C : ConjClasses (minpoly ℚ (θ:K)).Gal with
        classFixedCount ((minpoly ℚ (θ:K)).rootSet ℂ) C = k,
      ((if inFrobClass (minpoly ℚ (θ:K)) C p then 1 else 0 : ℕ):ℝ) * w) =
    ((if linearMultiplicity K p = k then 1 else 0 : ℕ):ℝ) * w := by
  obtain ⟨g,_,hfix,hc⟩ := frobClass_at_prime θ he hp ht
  rw [sum_filter, sum_eq_single_of_mem (ConjClasses.mk g) (mem_univ _)]
  · simp [hc,hfix,ite_mul]
  · intro C _ hne
    simp [hc,Ne.symm hne]

end FormalDerivativeRiemann.Dedekind
