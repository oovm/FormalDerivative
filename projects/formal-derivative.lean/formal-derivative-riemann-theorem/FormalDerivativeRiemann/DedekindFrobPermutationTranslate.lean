import FormalDerivativeRiemann.DedekindFrobPermutationTarget
import FormalDerivativeElementary.ExponentialShiftPeak

/-! Recover the exponential readout of the nonzero poles after subtracting the fixed interval mass. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

open scoped NNReal Real

theorem permutationResidue_translate (K : Type*) [Field K] [NumberField K]
    (v : ℝ≥0) (b Y t : ℝ) (z : ℂ) :
    permutationResidue K v b (Y+t) z =
      permutationResidue K v b Y z * Complex.exp (z*t) := by
  by_cases hz : z = 0
  · simp [hz,permutationResidue]
  simp only [permutationResidue,ite_eq_right hz,Complex.ofReal_add,mul_assoc,← Complex.exp_add]
  congr 2
  ring_nf

theorem permutationResidue_norm (K : Type*) [Field K] [NumberField K]
    (v : ℝ≥0) (b Y : ℝ) (z : ℂ) :
    ‖permutationResidue K v b Y z‖ =
      ‖permutationResidue K 0 b 0 z‖ *
      Real.exp ((v:ℝ)*(z.re^2-z.im^2)/2 + z.re*Y) := by
  by_cases hz : z = 0
  · simp [hz,permutationResidue]
  rw [← shiftedGaussian_norm,← norm_mul]
  congr 1
  simp [permutationResidue,hz,Complex.exp_add,mul_assoc,mul_comm,mul_left_comm]

theorem permutationResidue_center (K : Type*) [Field K] [NumberField K]
    (v : ℝ≥0) (b Y t : ℝ) {S : Finset ℂ} (hs : 0 ∈ S) :
    (∑ w ∈ S, permutationResidue K v b (Y+t) w) - (b:ℂ) =
      expReadout (S.erase 0) (permutationResidue K v b Y) t := by
  rw [← Finset.add_sum_erase S _ hs]
  have h0 : permutationResidue K v b (Y+t) 0 = (b:ℂ) := by simp [permutationResidue]
  rw [h0,add_sub_cancel_left,expReadout]
  exact Finset.sum_congr rfl fun w _ => permutationResidue_translate K v b Y t w

end FormalDerivativeRiemann.Dedekind
