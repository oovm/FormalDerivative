import FormalDerivativeSchanuel.CurveObservation

/-!
# The two variable weights arising from t and t²

An observation is a function on the curve, not its specialization at
a nearby algebraic argument.
-/

noncomputable section

namespace FormalDerivativeSchanuel.CurveObservation

open FormalDerivative

variable {K : Type*} [Field K] [CharZero K] {D : K → K} (hD : IsDerivation D)
    {t : K} (ht : D t = 1)

include hD ht in
theorem quadratic_weight (v : ℕ × ℕ) :
    D (v.1 * t + v.2 * t ^ 2) = v.1 + 2 * v.2 * t := by
  rw [sq, hD.map_add, hD.map_mul, hD.map_mul, hD.map_mul,
    derivation_natCast hD, derivation_natCast hD, ht]
  ring

include hD ht in
theorem weight_injective :
    Function.Injective (fun v : ℕ × ℕ => (v.1 : K) + 2 * v.2 * t) := by
  intro v u he
  change (v.1 : K) + 2 * v.2 * t = u.1 + 2 * u.2 * t at he
  have hd := congrArg D he
  have hlin (a b : ℕ) : D ((a : K) + 2 * b * t) = 2 * b := by
    rw [hD.map_add, hD.map_mul, hD.map_mul, derivation_natCast hD, derivation_natCast hD,
      show D (2 : K) = 0 by simpa using derivation_natCast hD 2, ht]
    ring
  rw [hlin, hlin] at hd
  have hb : v.2 = u.2 := Nat.cast_injective (mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) hd)
  rw [hb] at he
  exact Prod.ext (Nat.cast_injective (add_right_cancel he)) hb

include hD ht in
/-- The full square 0 ≤ i,j < s needs at most s² observations.
The multipliers A, B need not solve any differential equation. -/
theorem quadratic_nonzero
    (hdim : Algebra.trdeg ↥(constantSubfield D hD) K < 2)
    (s : ℕ) {A B : K} (ha : A ≠ 0) (hb : B ≠ 0) (p : ℕ × ℕ → K)
    (hp : ∃ v ∈ Finset.range s ×ˢ Finset.range s, p v ≠ 0) :
    ∃ k < s ^ 2, ∑ v ∈ Finset.range s ×ˢ Finset.range s,
      (A ^ v.1 * B ^ v.2) * jet D (v.1 + 2 * v.2 * t) (p v) k ≠ 0 := by
  have result := exists_nonzero D hD hdim (Finset.range s ×ˢ Finset.range s)
    (fun v => v.1 * t + v.2 * t ^ 2) p (fun v => A ^ v.1 * B ^ v.2)
    (by simp only [quadratic_weight hD ht]; exact (weight_injective hD ht).injOn)
    (fun v _ => mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)) hp
  simpa only [Finset.card_product, Finset.card_range, quadratic_weight hD ht, ← sq] using result

end FormalDerivativeSchanuel.CurveObservation
