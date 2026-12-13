import FormalDerivative.Foundation.Freedom
import FormalDerivative.Relations.AdditiveDefect

/-! A selected sum is a triple, so no global addition on the source is needed. -/
namespace FormalDerivative
namespace LogMap

variable {M R : Type*} [Monoid M] [CommRing R] (Φ : M →* R) (ℓ : LogMap M R)

/-- First-order part at the multiplicative measurement Φ. -/
def variation (x : M) : R := Φ x * (ℓ x).toAdd

/-- Test the specified relation a + b = c without assuming that Φ preserves it. -/
def measuredDefect (a b c : M) : R :=
  variation Φ ℓ c - variation Φ ℓ a - variation Φ ℓ b

theorem variation_mul (x y : M) :
    variation Φ ℓ (x*y) = variation Φ ℓ x * Φ y + Φ x * variation Φ ℓ y := by
  unfold variation
  rw [map_mul Φ, map_mul_add]
  ring

theorem measuredDefect_scale_full (t a b c : M) :
    measuredDefect Φ ℓ (t*a) (t*b) (t*c) =
      Φ t * measuredDefect Φ ℓ a b c + variation Φ ℓ t * (Φ c - Φ a - Φ b) := by
  unfold measuredDefect
  rw [variation_mul, variation_mul, variation_mul]
  ring

theorem measuredDefect_scale (t a b c : M) (h : Φ c = Φ a + Φ b) :
    measuredDefect Φ ℓ (t*a) (t*b) (t*c) = Φ t * measuredDefect Φ ℓ a b c := by
  rw [measuredDefect_scale_full, h]
  ring

/-- A common rescaling gives no further distinctions among admissible weights. -/
theorem measuredDefect_determines_scale (t a b c : M) (h : Φ c = Φ a + Φ b) :
    Freedom.Determines (fun l : LogMap M R => measuredDefect Φ l a b c)
      (fun l => measuredDefect Φ l (t*a) (t*b) (t*c)) := by
  intro l k he
  exact (measuredDefect_scale Φ l t a b c h).trans
    ((congrArg (Φ t * ·) he).trans (measuredDefect_scale Φ k t a b c h).symm)

/-- Compatibility with the old numeric defect needs values only at three
points. In particular the log map need not be extended to zero. -/
theorem measuredDefect_eq_additiveDefect (a b c : M) (h : Φ c = Φ a + Φ b)
    (D : R → R) (ha : D (Φ a) = variation Φ ℓ a) (hb : D (Φ b) = variation Φ ℓ b)
    (hc : D (Φ c) = variation Φ ℓ c) :
    measuredDefect Φ ℓ a b c = additiveDefect D (Φ a) (Φ b) := by
  rw [additiveDefect, ← h, ha, hb, hc]
  rfl

end LogMap
end FormalDerivative
