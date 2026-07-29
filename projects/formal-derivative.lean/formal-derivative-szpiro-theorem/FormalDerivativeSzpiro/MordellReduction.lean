import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace FormalDerivative.Szpiro

/-- The model y² = x³ - 3Ax + 2B associated to the Mordell difference. -/
def mordellModel {R : Type*} [CommRing R] (A B : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, -3 * A, 2 * B⟩

theorem mordellModel_discriminant {R : Type*} [CommRing R] (A B : R) :
    (mordellModel A B).Δ = 12 ^ 3 * (A ^ 3 - B ^ 2) := by
  simp [mordellModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem mordellModel_c₄ {R : Type*} [CommRing R] (A B : R) :
    (mordellModel A B).c₄ = 12 ^ 2 * A := by
  simp [mordellModel, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄]
  ring

private theorem twelve_ne_zero_mod_prime (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (12 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 12 := (ZMod.natCast_eq_zero_iff 12 p).mp h
  have hle := Nat.le_of_dvd (by decide : 0 < 12) hd
  have hprime : p.Prime := Fact.out
  interval_cases p <;> norm_num at *

/-- Smoothness of this integral equation's fibre, not an assertion of global minimality. -/
theorem mordellModel_fibre_isElliptic_iff (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (A B : ℤ) :
    (mordellModel (A : ZMod p) (B : ZMod p)).IsElliptic ↔ ¬ (p : ℤ) ∣ A ^ 3 - B ^ 2 := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, mordellModel_discriminant,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_pow]
  simp [twelve_ne_zero_mod_prime p hp]

/-- At a bad prime away from 6, primitive inputs exclude simultaneous vanishing of Δ and c₄. -/
theorem mordellModel_c₄_ne_zero_at_bad_prime (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (A B : ℤ) (hAB : IsCoprime A B) (hd : (p : ℤ) ∣ A ^ 3 - B ^ 2) :
    (mordellModel (A : ZMod p) (B : ZMod p)).c₄ ≠ 0 := by
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  rw [Int.cast_sub, Int.cast_pow, Int.cast_pow, sub_eq_zero] at he
  have hA : (A : ZMod p) ≠ 0 := by
    intro ha
    have hb : (B : ZMod p) = 0 := by
      simpa [ha] using he.symm
    obtain ⟨u, v, huv⟩ := hAB
    have h := congrArg (Int.castRingHom (ZMod p)) huv
    simp [map_add, map_mul, ha, hb] at h
  rw [mordellModel_c₄]
  exact mul_ne_zero (pow_ne_zero _ (twelve_ne_zero_mod_prime p hp)) hA

end FormalDerivative.Szpiro
