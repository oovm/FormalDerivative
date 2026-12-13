import FormalDerivativeRiemann.DedekindFrobUniformCut

/-! The truncated series is exactly the finite place sum in a closed logarithmic band. -/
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

variable {L : Type*} [Field L] [NumberField L]

noncomputable def logBandPrimes (Y R : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌈Real.exp (Y+R)⌉₊).filter fun p => |Real.log p - Y| ≤ R

theorem mem_logBandPrimes {Y R : ℝ} {p : ℕ} :
    p ∈ logBandPrimes Y R ↔ p.Prime ∧ |Real.log p - Y| ≤ R := by
  rw [logBandPrimes,mem_filter,Nat.mem_primesLE]
  refine ⟨fun h => ⟨h.1.2,h.2⟩,fun ⟨hp,h⟩ => ⟨⟨?_,hp⟩,h⟩⟩
  have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hu : Real.log p ≤ Y+R := by linarith only [(abs_le.mp h).2]
  have he := Real.exp_le_exp.mpr hu
  rw [Real.exp_log hpos] at he
  exact Nat.cast_le.mp (he.trans (Nat.le_ceil _))

theorem cutPlaceTerm_finite (g : L ≃ₐ[ℚ] L) (v : ℝ≥0) (b Y R : ℝ) :
    (∑' p, cutPlaceTerm g v b Y R p) =
      ∑ p ∈ logBandPrimes Y R, movingPlaceTerm g v b Y p := by
  rw [tsum_eq_sum (s := logBandPrimes Y R) ?_]
  · exact sum_congr rfl fun p hp => ite_eq_left (mem_logBandPrimes.mp hp).2
  intro p hp
  unfold cutPlaceTerm
  split
  · rename_i hx
    have hn : ¬p.Prime := fun h => hp (mem_logBandPrimes.mpr ⟨h,hx⟩)
    simp [movingPlaceTerm,placeLogWeight,placePrimeMass,hn]
  · rfl

end FormalDerivativeRiemann.Dedekind
