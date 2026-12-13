import FormalDerivativeRiemann.DedekindFrobIntervalLower
import FormalDerivativeElementary.CosetLimits

/-! Conditional transfer from all coset means to an individual automorphism.
Only the generators of its own cyclic subgroup must be conjugate. -/
namespace FormalDerivativeRiemann.Dedekind
open Finset Filter Topology FormalDerivativeElementary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (L : Type*) [Field L] [NumberField L]
local notation "G" => (L ≃ₐ[ℚ] L)

noncomputable def placeThetaClass (n : ℕ) : ClassWeight G := by
  refine ⟨fun g => (∑ p ∈ Nat.primesLE n, placePrimeMass L g p * Real.log p) / (n:ℝ), ?_⟩
  intro g h hgh
  apply congrArg (fun x : ℝ => x / (n:ℝ))
  refine sum_congr rfl fun p hp => ?_
  have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
  let _ : Fact p.Prime := ⟨hpr⟩
  unfold placePrimeMass
  rw [dite_eq_left hpr, dite_eq_left hpr]
  exact congrArg (· * Real.log p) (rationalPlaceMass_conj p hgh)

noncomputable def placeReference : ClassWeight G :=
  ⟨fun _ => 1 / (Module.finrank ℚ L : ℝ), fun _ _ _ => rfl⟩

/-- The actual simultaneous mean hypothesis. This does not follow by
subtracting one-sided interval inequalities. -/
def CosetMeans : Prop :=
  ∀ H : Subgroup G, Tendsto (fun n => cosetMoment (placeThetaClass L n).val H) atTop
    (𝓝 (cosetMoment (placeReference L).val H))

theorem generator_mean_of_cosets (hm : CosetMeans L) (H : Subgroup G) :
    Tendsto (fun n => generatorMass (placeThetaClass L n).val H) atTop
      (𝓝 (generatorMass (placeReference L).val H)) :=
  tendsto_generatorMass_of_cosets (w := placeThetaClass L) (v := placeReference L) hm H

theorem place_interval_lower_of_cosets (hm : CosetMeans L) (g : G)
    (hg : ∀ h : G, Subgroup.zpowers h = Subgroup.zpowers g → IsConj g h)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : c < (Real.log b - Real.log a) / Module.finrank ℚ L) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, c < ∑ p ∈ scaledInterval a b s, placeLogWeight g p :=
  place_interval_lower_of_mean g ha hab
    (tendsto_element_of_cosets (w := placeThetaClass L) (v := placeReference L) hm g hg) hc

end FormalDerivativeRiemann.Dedekind
