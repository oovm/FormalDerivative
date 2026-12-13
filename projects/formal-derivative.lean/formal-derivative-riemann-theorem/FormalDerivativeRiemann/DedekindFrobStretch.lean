import FormalDerivativeRiemann.DedekindFrobPlaceExcess
import FormalDerivativeElementary.DilationLogBound

/-! Half-open dilated intervals count boundary primes exactly once and recover the logarithmic main term. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

noncomputable def stretchedPrimes (t : ℝ) (x y : ℕ) : Finset ℕ :=
  Nat.primesLE ⌊t*y⌋₊ \ Nat.primesLE ⌊t*x⌋₊

theorem mem_stretchedPrimes {p x y : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    p ∈ stretchedPrimes t x y ↔ p.Prime ∧ t*x < p ∧ (p:ℝ) ≤ t*y := by
  simp only [stretchedPrimes,Finset.mem_sdiff,Nat.mem_primesLE,
    Nat.le_floor_iff (show 0 ≤ t*x by positivity),Nat.le_floor_iff (show 0 ≤ t*y by positivity)]
  constructor
  · rintro ⟨⟨hy,hp⟩,hn⟩
    exact ⟨hp,lt_of_not_ge (fun hx => hn ⟨hx,hp⟩),hy⟩
  · rintro ⟨hp,hx,hy⟩
    exact ⟨⟨hy,hp⟩,fun h => hx.not_ge h.1⟩

noncomputable def stretchedMass (L : Type*) [Field L] [NumberField L] (g : L ≃ₐ[ℚ] L)
    (t : ℝ) (x y : ℕ) : ℝ :=
  ∑ p ∈ stretchedPrimes t x y, placePrimeMass L g p * Real.log p * ((p:ℝ)-1)/(p:ℝ)^2

theorem stretchedMass_diff (g : K ≃ₐ[ℚ] K) {t : ℝ} {x y : ℕ} (ht : 0 ≤ t) (hxy : x ≤ y) :
    stretchedMass K g t x y =
      placeBand K g ⌊t*y⌋₊ - placeBand K g ⌊t*x⌋₊ +
        (Real.log ⌊t*y⌋₊ - Real.log ⌊t*x⌋₊) / Module.finrank ℚ K := by
  have hsub : Nat.primesLE ⌊t*x⌋₊ ⊆ Nat.primesLE ⌊t*y⌋₊ := by
    intro p h
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hxy) ht)),hp⟩
  unfold stretchedMass stretchedPrimes placeBand
  rw [sum_sdiff_eq_sub hsub,sub_div]
  ring

end FormalDerivativeRiemann.Dedekind
