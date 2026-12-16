import FormalDerivativeCollatz.CoupledSwapDepth

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {u v p q x y a b c d : ℕ}

/-- The additive term depends on the order inside a two-step block.
    Only the total exponent appears on the left. -/
theorem gap_pair_affine (h : 2^a*p = 3*u+1) (g : 2^b*x = 3*p+1) :
    2^(a+b)*x = 9*u+3+2^a := by
  rw [pow_add,mul_assoc,g]
  linear_combination 3 * h

/-- Uniform half-open bound for a restored additive term.
    A positive second exponent is essential. -/
theorem gap_pair_half {s : ℕ} (ha : a < s) : 2*2^a ≤ 2^s := by
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) ha

/-- The distance at the next pair boundary is determined by the
    initial distance and total exponent, even when the two orders
    are unknown. The strict inequalities give nearest-integer rounding. -/
theorem gap_pair_round {s z : ℕ} (hs : a+b = s) (ht : c+d = s)
    (hb : 0 < b) (hd : 0 < d) (hv : v = u+z)
    (h₁ : 2^a*p = 3*u+1) (h₂ : 2^b*x = 3*p+1)
    (g₁ : 2^c*q = 3*v+1) (g₂ : 2^d*y = 3*q+1) :
    x ≤ y ∧ 2*(2^s*(y-x)) < 18*z+2^s ∧ 18*z < 2*(2^s*(y-x))+2^s := by
  have hx := gap_pair_affine h₁ h₂
  have hy := gap_pair_affine g₁ g₂
  rw [hs] at hx
  rw [ht] at hy
  have hA := gap_pair_half (a := a) (s := s) (by omega)
  have hC := gap_pair_half (a := c) (s := s) (by omega)
  have ha := Nat.two_pow_pos a
  have hc := Nat.two_pow_pos c
  have hl : x ≤ y := by
    by_contra! hn
    have hh := Nat.mul_le_mul_left (2^s) (show y+1 ≤ x from hn)
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega
  refine ⟨hl,?_⟩
  rw [Nat.mul_sub_left_distrib]
  have := Nat.mul_le_mul_left (2^s) hl
  omega

theorem gap_round_unique {s z e f : ℕ}
    (he : 2*(2^s*e) < 18*z+2^s ∧ 18*z < 2*(2^s*e)+2^s)
    (hf : 2*(2^s*f) < 18*z+2^s ∧ 18*z < 2*(2^s*f)+2^s) : e = f := by
  rcases lt_trichotomy e f with h|h|h
  · have hh := Nat.mul_le_mul_left (2^s) (show e+1 ≤ f from h)
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega
  · exact h
  have hh := Nat.mul_le_mul_left (2^s) (show f+1 ≤ e from h)
  rw [Nat.mul_add,Nat.mul_one] at hh
  omega

end FormalDerivativeCollatz.Coupling
