import FormalDerivativeRiemann.DedekindFrobElement
import FormalDerivativeElementary.RootPlaceMassIndicator

/-! On each late interval the centered place sum rescales to the exact rational prime sum, including its main term. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

noncomputable def placePrimeMass (L : Type*) [Field L] [NumberField L] (g : L ≃ₐ[ℚ] L)
    (p : ℕ) : ℝ :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    rationalPlaceMass L p g
  else 0

noncomputable def placeBand (L : Type*) [Field L] [NumberField L] (g : L ≃ₐ[ℚ] L)
    (n : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE n, placePrimeMass L g p * Real.log p * ((p:ℝ)-1)/(p:ℝ)^2) -
    Real.log n / Module.finrank ℚ L

noncomputable def frobFactor (P : ℚ[X]) (g : P.Gal) : ℝ :=
  (Module.finrank ℚ P.SplittingField : ℝ) * conjugacyMass (ConjClasses.mk g)

theorem frobFactor_pos (P : ℚ[X]) (g : P.Gal) : 0 < frobFactor P g :=
  mul_pos (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := P.SplittingField))
    (conjugacyMass_pos _)

theorem placeBand_diff {A : ℤ[X]} {P : ℚ[X]} (hm : A.Monic) (hP : A.map (algebraMap ℤ ℚ) = P)
    (hi : Irreducible P) (g : P.Gal) {u v : ℕ}
    (hu : separationNorm (integralConjugate hm hP) ≤ u) (huv : u ≤ v) :
    frobFactor P g * (placeBand P.SplittingField g v - placeBand P.SplittingField g u) =
      elementBand P g v - elementBand P g u := by
  have hsub : Nat.primesLE u ⊆ Nat.primesLE v := by
    intro p h
    obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨hl.trans huv,hp⟩
  unfold placeBand elementBand
  rw [sub_sub_sub_comm,← sum_sdiff_eq_sub hsub,mul_sub,Finset.mul_sum]
  conv_rhs => rw [sub_sub_sub_comm,← sum_sdiff_eq_sub hsub]
  congr 1
  · refine sum_congr rfl fun p h => ?_
    have hp := (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
    let _ : Fact p.Prime := ⟨hp⟩
    have ht : separationNorm (integralConjugate hm hP) < p := lt_of_not_ge fun hle =>
      (mem_sdiff.mp h).2 (Nat.mem_primesLE.mpr ⟨hle.trans hu,hp⟩)
    have hm' : frobFactor P g * placePrimeMass P.SplittingField g p =
        ((if IsRootFrobenius P p g then 1 else 0 : ℕ) : ℝ) := by
      unfold placePrimeMass
      rw [dite_eq_left hp]
      exact rootPlaceMass_indicator hm hP hi ht g
    rw [← hm']
    ring
  · have hd : (Module.finrank ℚ P.SplittingField : ℝ) ≠ 0 := by
      exact_mod_cast (Module.finrank_pos (R := ℚ) (M := P.SplittingField)).ne'
    unfold frobFactor
    field_simp

end FormalDerivativeRiemann.Dedekind
