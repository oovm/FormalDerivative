import FormalDerivativeSzpiro.MarkedWittLine

/-! The p-spaced coefficients of the invariant differential recover
the derivative of the first coordinate, even when the second is arbitrary. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial

variable {p : ℕ} [Fact p.Prime]

private theorem ghost_read (a : WittVector p ℤ[X]) (n : ℕ) :
    (wittSlope a).coeff ((n+1)*p-1) =
      (WittVector.ghostComponent 1 a).coeff ((n+1)*p) * (n+1 : ℤ) := by
  have hp := (Fact.out : Nat.Prime p).pos
  have hn : 1 ≤ (n+1)*p := Nat.mul_pos (Nat.succ_pos n) hp
  have he := congrArg (fun P : ℤ[X] => P.coeff ((n+1)*p-1)) (ghost_slope a)
  rw [coeff_derivative, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← C_eq_natCast, coeff_C_mul] at he
  apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne')
  rw [← he]
  ring

theorem witt_cartier_coeff (a : WittVector p (ZMod p)[X]) (n : ℕ) :
    (wittSlope a).coeff ((n+1)*p-1) = (derivative (a.coeff 0)).coeff n := by
  let f := Int.castRingHom (ZMod p)
  have hf : Function.Surjective f := fun x =>
    ⟨x.val, (map_natCast f x.val).trans (ZMod.natCast_zmod_val x)⟩
  have hs : Function.Surjective (WittVector.map (p := p) (Polynomial.mapRingHom f)) :=
    WittVector.map_surjective _ (Polynomial.map_surjective f hf)
  obtain ⟨b,rfl⟩ := hs a
  have hg : (WittVector.ghostComponent 1 b).map f = expand (ZMod p) p ((b.coeff 0).map f) := by
    have he : WittVector.ghostComponent 1 b = (p : ℤ[X]) * b.coeff 1 + b.coeff 0 ^ p := by
      rw [WittVector.ghostComponent_apply, wittPolynomial_one]
      simp
    rw [he, ← C_eq_natCast, Polynomial.map_add, Polynomial.map_mul, map_C, map_natCast,
      ZMod.natCast_self, map_zero, zero_mul, zero_add, Polynomial.map_pow, ZMod.expand_card]
  rw [witt_slope_map, coeff_map, ghost_read, map_mul, ← coeff_map, hg,
    coeff_expand_mul (Fact.out : Nat.Prime p).pos, map_add f, map_natCast f, map_one f,
    coeff_derivative, WittVector.map_coeff]
  rfl

theorem witt_slope_zero_iff (a : WittVector p (ZMod p)[X]) :
    wittSlope a = 0 ↔ derivative (a.coeff 0) = 0 ∧ derivative (a.coeff 1) = 0 := by
  constructor
  · intro h
    have ha : derivative (a.coeff 0) = 0 := by
      ext n
      rw [← witt_cartier_coeff, h, coeff_zero, coeff_zero]
    rw [wittSlope, ha, mul_zero, add_zero] at h
    exact ⟨ha,h⟩
  · rintro ⟨ha,hb⟩
    rw [wittSlope, ha, hb, mul_zero, add_zero]

end FormalDerivative.Szpiro.FieldProfile.Line
