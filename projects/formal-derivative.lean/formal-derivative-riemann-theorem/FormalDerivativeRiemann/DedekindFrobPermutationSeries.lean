import FormalDerivativeRiemann.DedekindFrobPermutationWeight

/-! The finite exceptional primes contribute an entire exponential polynomial to the fixed-root weighted sum. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

noncomputable def permutationLaplace (P : ℚ[X]) (s : ℂ) : ℂ :=
  ∑ g : P.Gal, (permutationMultiplicity P g : ℂ) * placeLaplace g s

theorem permutationLaplace_hasSum (P : ℚ[X]) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun n : ℕ => (permutationWeight P n : ℂ) * Complex.exp (-s * Real.log n))
      (permutationLaplace P s) := by
  have hi (g : P.Gal) (_ : g ∈ (univ : Finset P.Gal)) :
      HasSum (fun n : ℕ => (permutationMultiplicity P g : ℂ) *
        ((placeLogWeight g n : ℂ) * Complex.exp (-s * Real.log n)))
        ((permutationMultiplicity P g : ℂ) * placeLaplace g s) :=
    (placeLaplace_summable g hs).hasSum.mul_left _
  refine (hasSum_sum hi).congr_fun fun n => ?_
  simp only [permutationWeight,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Finset.sum_mul,mul_assoc]

noncomputable def permutationException (θ : 𝓞 K) (w : ℂ) : ℂ :=
  ∑ n ∈ range (frobThreshold θ + 1),
    ((permutationWeight (minpoly ℚ (θ:K)) n : ℂ) - (linearLogWeight K n : ℂ)) *
      Complex.exp (-(w-1) * Real.log n)

theorem permutationException_analytic (θ : 𝓞 K) (w : ℂ) :
    AnalyticAt ℂ (permutationException θ) w := by
  unfold permutationException
  fun_prop

theorem permutationException_hasSum (θ : 𝓞 K) (he : 0 < θ.exponent) (s : ℂ) :
    HasSum (fun n : ℕ =>
      ((permutationWeight (minpoly ℚ (θ:K)) n : ℂ) - (linearLogWeight K n : ℂ)) *
        Complex.exp (-s * Real.log n)) (permutationException θ (s+1)) := by
  unfold permutationException
  rw [add_sub_cancel_right]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  have ht : frobThreshold θ < n := by rw [mem_range] at hn; omega
  rw [permutationWeight_eq θ he ht,sub_self,zero_mul]

noncomputable def permutationContinuation (θ : 𝓞 K) (w : ℂ) : ℂ :=
  linearContinuation K w + permutationException θ w

theorem permutationLaplace_eq (θ : 𝓞 K) (he : 0 < θ.exponent) {s : ℂ} (hs : 0 < s.re) :
    permutationLaplace (minpoly ℚ (θ:K)) s = permutationContinuation θ (s+1) := by
  refine (permutationLaplace_hasSum (minpoly ℚ (θ:K)) hs).unique ?_
  refine ((linearLogWeight_hasSum K hs).add (permutationException_hasSum θ he s)).congr_fun ?_
  intro n
  simp only [sub_mul,add_sub_cancel]

theorem permutationContinuation_meromorphic (θ : 𝓞 K) {w : ℂ} (hw : 1/2 < w.re) :
    MeromorphicAt (permutationContinuation θ) w :=
  (linearContinuation_meromorphic K hw).add (permutationException_analytic θ w).meromorphicAt

end FormalDerivativeRiemann.Dedekind
