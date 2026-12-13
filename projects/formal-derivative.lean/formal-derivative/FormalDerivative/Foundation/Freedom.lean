import FormalDerivative.Foundation.LogMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Allowed conversions constrain a logarithmic weight. A linear observation
only distinguishes directions still compatible with previous observations. -/

namespace FormalDerivative

namespace LogMap
variable {M A : Type*} [Monoid M] [AddCommMonoid A] [Preorder A]

/-- The comparison relation is chosen for the problem, independently of the weight. -/
def MonotoneFor (ℓ : LogMap M A) (R : M → M → Prop) : Prop :=
  ∀ ⦃x y⦄, R x y → (ℓ x).toAdd ≤ (ℓ y).toAdd

/-- Keep the full auxiliary cost; smallness at the desired scale is a separate estimate. -/
theorem MonotoneFor.power_bound {ℓ : LogMap M A} {R : M → M → Prop}
    (h : ℓ.MonotoneFor R) {x y e : M} {n m : ℕ} (step : R (x ^ n) (y ^ m * e)) :
    n • (ℓ x).toAdd ≤ m • (ℓ y).toAdd + (ℓ e).toAdd := by
  have hh := h step
  rw [map_mul ℓ, map_pow ℓ, map_pow ℓ] at hh
  exact hh

end LogMap

namespace Freedom
open Module LinearMap

/-- The target is constant on each attained fiber of the observation.
The domain is the set of admissible candidates, not a larger ambient set. -/
def Determines {X Y Z : Type*} (observe : X → Y) (target : X → Z) : Prop :=
  ∀ ⦃x y⦄, observe x = observe y → target x = target y

/-- Losing information at any intermediate representation cannot be repaired
by further processing that representation alone. -/
theorem Determines.trans {X Y Z : Type*} {f : X → Y} {g : X → Z}
    {T : Type*} {h : X → T} (hfg : Determines f g) (hgh : Determines g h) :
    Determines f h :=
  fun _ _ he => hgh (hfg he)

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Directions invisible to the next readout, within the current space. -/
def remaining (U : Submodule K V) (J : V →ₗ[K] W) : Submodule K V :=
  U ⊓ ker J

@[simp] theorem mem_remaining {U : Submodule K V} {J : V →ₗ[K] W} {v : V} :
    v ∈ remaining U J ↔ v ∈ U ∧ J v = 0 := Iff.rfl

/-- Rank of the restricted readout, never the rank on the original ambient space. -/
noncomputable def gain (U : Submodule K V) [FiniteDimensional K U] (J : V →ₗ[K] W) : ℕ :=
  finrank K (range (J.domRestrict U))

theorem gain_add_remaining (U : Submodule K V) [FiniteDimensional K U] (J : V →ₗ[K] W) :
    gain U J + finrank K (remaining U J) = finrank K U := by
  have h := (J.domRestrict U).finrank_range_add_finrank_ker
  rw [← Submodule.finrank_map_subtype_eq U (ker (J.domRestrict U))] at h
  change finrank K (range (J.domRestrict U)) +
    finrank K (Submodule.map U.subtype (ker (J.comp U.subtype))) = _ at h
  rw [ker_comp, Submodule.map_comap_subtype] at h
  exact h

end Freedom
end FormalDerivative
