import FormalDerivativeRiemann.DedekindFrobPlaceBand
import FormalDerivativeElementary.RationalPlaceMassBound

/-! Bound each place contribution by the full prime contribution at all scales. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

theorem placeBand_growth (L : Type*) [Field L] [NumberField L] (g : L ≃ₐ[ℚ] L) :
    bandGrowth (placeBand L g) 1 := by
  intro n i j hn hi hij hj
  have hp : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hm := div_le_div_of_nonneg_right (Real.log_le_log hp (Nat.cast_le.mpr hij))
    (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ L))
  have hsub : Nat.primesLE i ⊆ Nat.primesLE j := by
    intro p h
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨h₁.trans hij,h₂⟩
  rw [placeBand,placeBand,sub_sub_sub_comm,← sum_sdiff_eq_sub hsub]
  refine (sub_le_self _ (sub_nonneg.mpr hm)).trans ?_
  refine le_trans ?_ (bandPrime_sum hn hi hj (fun _ => 1) (fun _ _ => le_rfl))
  refine sum_le_sum fun p h => ?_
  have hpr := (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
  let _ : Fact p.Prime := ⟨hpr⟩
  have hlo : 1 ≤ (p:ℝ) := by exact_mod_cast hpr.one_le
  have hw : placePrimeMass L g p ≤ (↑(1:ℕ):ℝ) := by
    unfold placePrimeMass
    rw [dite_eq_left hpr,Nat.cast_one]
    exact (rationalPlaceMass_mem p g).2
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw (Real.log_nonneg hlo)) (sub_nonneg.mpr hlo)) (sq_nonneg _)

end FormalDerivativeRiemann.Dedekind
