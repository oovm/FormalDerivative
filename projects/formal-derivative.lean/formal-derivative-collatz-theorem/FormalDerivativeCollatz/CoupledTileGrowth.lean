import FormalDerivativeCollatz.CoupledTileMass
import FormalDerivativeCollatz.CoupledLagOffset

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- The suffix multiplier cannot exceed the actual growth between its
    endpoints. Clearing the starting state keeps the estimate integral. -/
theorem tile_suffix_growth (x a b : ℕ) :
    2^a * 3^oddSteps b (shortcut^[a] x) * shortcut^[a] x ≤
      2^(a+b) * shortcut^[a+b] x := by
  rw [pow_add, mul_assoc, mul_assoc, add_comm a b, iterate_add_apply, fine_affine]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/-- The input in the denominator can be taken at a minimum of the whole
    interval. In particular this is a bound for the *actual* offset. -/
theorem tile_offset_valley {x g m : ℕ} (hm : ∀ a ≤ g, m ≤ shortcut^[a] x) :
    fineOffset g x * m ≤ g * (2^g * shortcut^[g] x) := by
  obtain ⟨a,b,rfl,hb⟩ := fineOffset_dominant_suffix x g
  refine (Nat.mul_le_mul hb (hm a (by omega))).trans ?_
  rw [mul_assoc (a+b)]
  exact Nat.mul_le_mul_left _ (tile_suffix_growth x a b)

/-- An upper slope on suffixes bounds the bit cost of a dictionary
    entry. The slope p/q and its additive error are applied only once. -/
theorem tile_offset_slope {x g p q E : ℕ} (hx : 0 < x)
    (hs : ∀ a ≤ g, (shortcut^[g] x)^q ≤ 2^(p*(g-a)+E) * (shortcut^[a] x)^q) :
    fineOffset g x ^ q ≤ g^q * 2^((q+p)*g+E) := by
  obtain ⟨a,b,rfl,hb⟩ := fineOffset_dominant_suffix x g
  refine (Nat.pow_le_pow_left hb q).trans ?_
  rw [mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (shortcut_pos_iterate hx a) q)
  rw [← mul_pow]
  refine (Nat.pow_le_pow_left (tile_suffix_growth x a b) q).trans ?_
  rw [mul_pow, ← pow_mul]
  refine (Nat.mul_le_mul_left _ (hs a (by omega))).trans ?_
  rw [← mul_assoc, ← pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  rw [add_mul q p, mul_comm (a+b) q]
  have := Nat.mul_le_mul_left p (show a+b-a ≤ a+b by omega)
  omega

/-- A later copy can use this same budget, even when its actual starting
    state is much larger than the original one. -/
theorem tile_copy_slope {x y g p q E : ℕ} (hx : 0 < x)
    (hw : ∀ j < g, shortcut^[j] x % 2 = shortcut^[j] y % 2)
    (hs : ∀ a ≤ g, (shortcut^[g] x)^q ≤ 2^(p*(g-a)+E) * (shortcut^[a] x)^q) :
    fineOffset g y ^ q ≤ g^q * 2^((q+p)*g+E) := by
  rw [← (fine_same_word hw).2]
  exact tile_offset_slope hx hs

end FormalDerivativeCollatz.Coupling
