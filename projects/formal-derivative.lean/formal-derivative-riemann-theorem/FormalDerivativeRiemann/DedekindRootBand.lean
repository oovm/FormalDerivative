import FormalDerivativeRiemann.DedekindRootShares

/-! Each rational prime enters exactly one root-count class. Centering is independent of the selected interval. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

variable (K : Type*) [Field K] [NumberField K]

noncomputable def rootBand (P : ℚ[X]) (k n : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE n,
    ((if linearMultiplicity K p = k then 1 else 0 : ℕ):ℝ) *
      Real.log p * ((p:ℝ)-1)/(p:ℝ)^2) - galoisRootShare P k * Real.log n

theorem rootBand_weighted (P : ℚ[X]) (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range (Module.finrank ℚ K+1), f k * rootBand K P k n) =
      (∑ p ∈ Nat.primesLE n, f (linearMultiplicity K p) *
        Real.log p * ((p:ℝ)-1)/(p:ℝ)^2) -
      (∑ k ∈ range (Module.finrank ℚ K+1), f k * galoisRootShare P k) * Real.log n := by
  simp only [rootBand,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    have hm : linearMultiplicity K p ∈ range (Module.finrank ℚ K+1) :=
      mem_range.mpr (Nat.lt_succ_of_le (linearMultiplicity_le K (Nat.mem_primesLE.mp hp).2))
    rw [sum_eq_single_of_mem _ hm]
    · simp
      ring
    · intro k _ hk
      simp [Ne.symm hk]
  · rw [Finset.sum_mul]
    exact sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

theorem rootBand_growth (P : ℚ[X]) (k : ℕ) : bandGrowth (rootBand K P k) 1 := by
  intro n i j hn hi hij hj
  have hp : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hm := mul_le_mul_of_nonneg_left (Real.log_le_log hp (Nat.cast_le.mpr hij))
    (galoisRootShare_nonneg P k)
  have hsub : Nat.primesLE i ⊆ Nat.primesLE j := by
    intro p h
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨h₁.trans hij,h₂⟩
  rw [rootBand,rootBand,sub_sub_sub_comm,← sum_sdiff_eq_sub hsub]
  refine (sub_le_self _ (sub_nonneg.mpr hm)).trans ?_
  exact bandPrime_sum hn hi hj (fun p => if linearMultiplicity K p = k then 1 else 0)
    (fun _ _ => by split <;> decide)

end FormalDerivativeRiemann.Dedekind
