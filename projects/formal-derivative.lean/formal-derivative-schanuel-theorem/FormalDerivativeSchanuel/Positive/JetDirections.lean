import FormalDerivativeSchanuel.FieldTrdeg
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Separating logarithm directions by higher derivatives

The Lucas step is arithmetic. The independence of the derivative
family is a separate input to the field-theoretic statements.
-/

namespace FormalDerivativeSchanuel.Positive.JetDirections

/-- The low digits of j are unchanged by a multiple of p^a. -/
theorem stride_choose {p : ℕ} [Fact p.Prime] (a m j : ℕ) (hj : j < p ^ a) :
    (j + p ^ a * m).choose j ≡ 1 [MOD p] := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction a generalizing j with
  | zero =>
    have hz : j = 0 := by simpa using hj
    simp [hz, Nat.ModEq.refl]
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p) (n := j + p * (p ^ a * m)) (k := j)
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp, Nat.choose_self, one_mul] at h
    apply h.trans
    apply ih
    rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ]
    exact hj

end FormalDerivativeSchanuel.Positive.JetDirections
