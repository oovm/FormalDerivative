import FormalDerivative.Relations.MeasuredDefect
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

/-! The correction on an integer lift is not an arbitrary logarithmic
weight. Cancel p over the integers before reducing the second coordinate. -/
namespace FormalDerivativeElementary.WittCarry
open FormalDerivative WittVector
set_option autoImplicit false
variable (p : ℕ) [Fact p.Prime]

def delta (x : ℤ) : ℤ := (x - x ^ p) / (p:ℤ)

theorem mul_delta (x : ℤ) : (p:ℤ) * delta p x = x - x ^ p := by
  have hd : (p:ℤ) ∣ x - x^p := by
    simpa only [neg_sub] using dvd_neg.mpr (Int.prime_dvd_pow_self_sub
      (Fact.out : p.Prime) x)
  exact Int.mul_ediv_cancel' hd

theorem mul_defect (a b : ℤ) :
    (p:ℤ) * additiveDefect (delta p) a b = a^p + b^p - (a+b)^p := by
  rw [additiveDefect, mul_sub, mul_sub, mul_delta, mul_delta, mul_delta]
  ring

theorem delta_mul (a b : ℤ) :
    delta p (a*b) = a * delta p b + b * delta p a - (p:ℤ) * delta p a * delta p b := by
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp
  rw [mul_delta, mul_pow]
  have ha := mul_delta p a
  have hb := mul_delta p b
  rw [show a^p = a - (p:ℤ) * delta p a by rw [ha]; ring,
    show b^p = b - (p:ℤ) * delta p b by rw [hb]; ring]
  ring

theorem teichmuller_add_int (a b : ℤ) :
    (teichmuller p a + teichmuller p b).coeff 1 = additiveDefect (delta p) a b := by
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hg (x : WittVector p ℤ) :
      ghostComponent 1 x = (p:ℤ) * x.coeff 1 + x.coeff 0 ^ p := by
    rw [ghostComponent_apply, wittPolynomial_one]
    simp
  have h := hg (teichmuller p a + teichmuller p b)
  rw [map_add, ghostComponent_teichmuller, ghostComponent_teichmuller,
    add_coeff_zero, teichmuller_coeff_zero, teichmuller_coeff_zero, pow_one] at h
  apply mul_left_cancel₀ hp
  rw [mul_defect]
  exact eq_sub_of_add_eq h.symm

theorem teichmuller_add_mod (a b : ℤ) :
    (teichmuller p (a : ZMod p) + teichmuller p (b : ZMod p)).coeff 1 =
      ((additiveDefect (delta p) a b : ℤ) : ZMod p) := by
  have h := congrArg (Int.castRingHom (ZMod p)) (teichmuller_add_int p a b)
  rw [← WittVector.map_coeff, map_add, map_teichmuller, map_teichmuller] at h
  exact h

/-- The obstruction to vanishing is exactly one extra factor of p. -/
theorem carry_zero_iff (a b : ℤ) :
    (teichmuller p (a : ZMod p) + teichmuller p (b : ZMod p)).coeff 1 = 0 ↔
      (p:ℤ)^2 ∣ a^p + b^p - (a+b)^p := by
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [teichmuller_add_mod, ZMod.intCast_zmod_eq_zero_iff_dvd, ← mul_defect, sq,
    mul_dvd_mul_iff_left hp]

theorem carry_one_one :
    (teichmuller 2 (1 : ZMod 2) + teichmuller 2 (1 : ZMod 2)).coeff 1 = 1 := by
  have h := teichmuller_add_mod 2 1 1
  rw [Int.cast_one] at h
  rw [h]
  decide

/-- The product ansatz vanishes at the output in residue characteristic
two. This is independent of the choice of weight at the output. -/
theorem no_weight_at_two {M : Type*} [Monoid M] (Φ : M →* ZMod 2)
    (l : LogMap M (ZMod 2)) (c : M) (hc : Φ c = 0) :
    LogMap.measuredDefect Φ l 1 1 c ≠
      (teichmuller 2 (1 : ZMod 2) + teichmuller 2 (1 : ZMod 2)).coeff 1 := by
  rw [carry_one_one]
  simp [LogMap.measuredDefect, LogMap.variation, hc]

end FormalDerivativeElementary.WittCarry
