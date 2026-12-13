import FormalDerivativeRiemann.DedekindRootBand

/-! Recover both original centered sums exactly, including the complementary main term of degree minus one. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

variable (K : Type*) [Field K] [NumberField K]
variable {P : ℚ[X]} (hi : Irreducible P) (hd : P.natDegree = Module.finrank ℚ K)
include hi hd

theorem rootBand_total (n : ℕ) :
    (∑ k ∈ range (Module.finrank ℚ K+1), rootBand K P k n) = primeBandError ℚ n := by
  have h := rootBand_weighted K P (fun _ => 1) n
  simp only [one_mul,(field_root_moments K hi hd).1] at h
  rw [h,primeBandError]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [splitWeight,rational_linear_one (Nat.mem_primesLE.mp hp).2,Nat.cast_one,one_mul]

theorem rootBand_field :
    primeBandError K = ∑ k ∈ range (Module.finrank ℚ K+1),
      (fun n => (k:ℝ) * rootBand K P k n) := by
  funext n
  rw [Finset.sum_apply,rootBand_weighted K P (fun k => (k:ℝ)),(field_root_moments K hi hd).2,one_mul]
  rfl

theorem rootBand_complement :
    complementBand K = ∑ k ∈ range (Module.finrank ℚ K+1),
      (fun n => ((Module.finrank ℚ K:ℝ)-k) * rootBand K P k n) := by
  funext n
  rw [complementBand,← rootBand_total K hi hd n,rootBand_field K hi hd,
    Finset.sum_apply,Finset.sum_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact sum_congr rfl fun k _ => (sub_mul _ _ _).symm

end FormalDerivativeRiemann.Dedekind
