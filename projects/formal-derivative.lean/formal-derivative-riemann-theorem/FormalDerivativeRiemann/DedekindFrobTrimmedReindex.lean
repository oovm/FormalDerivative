import FormalDerivativeRiemann.DedekindFrobDispersedScores
import FormalDerivativeElementary.TrimmedSampleSum

/-! Convert pointwise sampled weights to the exact prime scores used in the choice theorem. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

/-- Change the order of the three finite sums without changing the sample
or any of the closed-endpoint tests. -/
theorem trimmed_prime_reindex (P : Finset ℕ) (ω : ℕ → ℝ) (T x : ℝ) (q N n : ℕ)
    (ε : ℝ) (c : ℕ → ℝ) (W : ℝ → ℝ) :
    (∑ p ∈ P, ω p * trimmedSample N n (Real.log q) ε c W (Real.log p + (x-T))) =
    ∑ i ∈ range N, ∑ k ∈ liftPeriods n, W (c i + k*Real.log q) *
      liftPrimeScore P ω T q (fun j => c j + ε) (fun j => c (j+1)-ε) i x k := by
  unfold trimmedSample liftPrimeScore
  simp only [mul_sum]
  rw [sum_comm (s := P) (t := range N)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := P) (t := liftPeriods n)]
  refine sum_congr rfl fun k _ => sum_congr rfl fun p _ => ?_
  rw [show Real.log p + (x-T) = Real.log p - T + x by ring]
  split <;> ring

end FormalDerivativeRiemann.Dedekind
