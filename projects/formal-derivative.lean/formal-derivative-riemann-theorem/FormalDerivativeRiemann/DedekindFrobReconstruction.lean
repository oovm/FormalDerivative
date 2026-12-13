import FormalDerivativeRiemann.DedekindFrobPartition

/-! On every sufficiently late interval the class sums reconstruct the old root count error with no endpoint losses. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

theorem frobBand_reconstruct (θ : 𝓞 K) (he : 0 < θ.exponent)
    {k : ℕ} (hk : k ≤ (minpoly ℚ (θ:K)).natDegree)
    {u v : ℕ} (hu : frobThreshold θ ≤ u) (huv : u ≤ v) :
    (∑ C : ConjClasses (minpoly ℚ (θ:K)).Gal with
        classFixedCount ((minpoly ℚ (θ:K)).rootSet ℂ) C = k,
       (frobBand (minpoly ℚ (θ:K)) C v - frobBand (minpoly ℚ (θ:K)) C u)) =
      rootBand K (minpoly ℚ (θ:K)) k v - rootBand K (minpoly ℚ (θ:K)) k u := by
  have hsub : Nat.primesLE u ⊆ Nat.primesLE v := by
    intro p h
    obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨hl.trans huv,hp⟩
  have hi := minpoly.irreducible (IsIntegral.of_finite ℚ (θ:K))
  unfold frobBand rootBand
  conv_rhs => rw [sub_sub_sub_comm, ← sum_sdiff_eq_sub hsub, ← mul_sub]
  conv_lhs =>
    arg 2
    ext C
    rw [sub_sub_sub_comm, ← sum_sdiff_eq_sub hsub, ← mul_sub]
  rw [sum_sub_distrib, ← Finset.sum_mul, galoisRootShare_classes hi hk]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun p h => ?_
  have hp := (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
  have ht : frobThreshold θ < p := lt_of_not_ge fun hle =>
    (mem_sdiff.mp h).2 (Nat.mem_primesLE.mpr ⟨hle.trans hu,hp⟩)
  simpa only [mul_div_assoc, mul_assoc] using
    frobClass_partition θ he hp ht k (Real.log p * (((p:ℝ)-1)/(p:ℝ)^2))

end FormalDerivativeRiemann.Dedekind
