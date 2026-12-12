import FormalDerivativeSzpiro.MarkedJetScale

/-! Recover the invariant differential of the second Witt coordinate
before reduction. Cancelling p after reduction would lose the identity. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial

variable {p : ℕ} [Fact p.Prime]

noncomputable def wittSlope {R : Type*} [CommRing R] (a : WittVector p R[X]) : R[X] :=
  derivative (a.coeff 1) + a.coeff 0 ^ (p-1) * derivative (a.coeff 0)

theorem ghost_slope (a : WittVector p ℤ[X]) :
    derivative (WittVector.ghostComponent 1 a) = (p : ℤ[X]) * wittSlope a := by
  have h : WittVector.ghostComponent 1 a = (p : ℤ[X]) * a.coeff 1 + a.coeff 0 ^ p := by
    rw [WittVector.ghostComponent_apply, wittPolynomial_one]
    simp
  rw [h, map_add, derivative_natCast_mul, derivative_pow, C_eq_natCast, wittSlope]
  ring

private theorem integral_witt_slope_add (a b : WittVector p ℤ[X]) :
    wittSlope (a+b) = wittSlope a + wittSlope b := by
  have hp : (p : ℤ[X]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  apply mul_left_cancel₀ hp
  rw [mul_add, ← ghost_slope, ← ghost_slope, ← ghost_slope, map_add, map_add]

theorem witt_slope_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : WittVector p R[X]) :
    wittSlope (WittVector.map (Polynomial.mapRingHom f) a) = (wittSlope a).map f := by
  change derivative ((a.coeff 1).map f) + (a.coeff 0).map f ^ (p-1) *
    derivative ((a.coeff 0).map f) = (wittSlope a).map f
  simp only [wittSlope, derivative_map,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

theorem witt_slope_add (a b : WittVector p (ZMod p)[X]) :
    wittSlope (a+b) = wittSlope a + wittSlope b := by
  let f := Int.castRingHom (ZMod p)
  have hf : Function.Surjective f := by
    intro x
    exact ⟨x.val, (map_natCast f x.val).trans (ZMod.natCast_zmod_val x)⟩
  have hs : Function.Surjective (WittVector.map (p := p) (Polynomial.mapRingHom f)) :=
    WittVector.map_surjective _ (Polynomial.map_surjective f hf)
  obtain ⟨a,rfl⟩ := hs a
  obtain ⟨b,rfl⟩ := hs b
  rw [← map_add, witt_slope_map, witt_slope_map, witt_slope_map,
    integral_witt_slope_add, Polynomial.map_add]

end FormalDerivative.Szpiro.FieldProfile.Line
