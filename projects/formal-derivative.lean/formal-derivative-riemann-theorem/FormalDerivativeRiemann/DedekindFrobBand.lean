import FormalDerivativeRiemann.DedekindFrobClass

/-! The centered contribution of a single actual Frobenius class has the same one-prime growth cap. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

noncomputable def frobBand (P : ℚ[X]) (C : ConjClasses P.Gal) (n : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE n, ((if inFrobClass P C p then 1 else 0 : ℕ):ℝ) *
    Real.log p * ((p:ℝ)-1)/(p:ℝ)^2) - conjugacyMass C * Real.log n

theorem frobBand_growth (P : ℚ[X]) (C : ConjClasses P.Gal) : bandGrowth (frobBand P C) 1 := by
  intro n i j hn hi hij hj
  have hp : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hm := mul_le_mul_of_nonneg_left (Real.log_le_log hp (Nat.cast_le.mpr hij))
    (conjugacyMass_pos C).le
  have hsub : Nat.primesLE i ⊆ Nat.primesLE j := by
    intro p h
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨h₁.trans hij,h₂⟩
  rw [frobBand,frobBand,sub_sub_sub_comm,← sum_sdiff_eq_sub hsub]
  refine (sub_le_self _ (sub_nonneg.mpr hm)).trans ?_
  exact bandPrime_sum hn hi hj (fun p => if inFrobClass P C p then 1 else 0)
    (fun _ _ => by split <;> decide)

end FormalDerivativeRiemann.Dedekind
