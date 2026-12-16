import FormalDerivativeCollatz.CoupledGainDelay

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ}

/-- Restoring two odd steps leaves only the first valuation in the
    additive part. The second quotient is nevertheless the actual one. -/
theorem pair_gain_test (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (i j : ℕ) :
    lagLevel x i 2 < lagLevel x j 2 ↔
      (3+2^a i)*x j < (3+2^a j)*x i := by
  have hp (t : ℕ) : 0 < x t := by have := Nat.odd_iff.mp (ho t); omega
  have he (k : ℕ) : 2^(∑ t ∈ range 2, a (k+t))*x (k+2) = 9*x k+(3+2^a k) := by
    rw [sum_range_succ,sum_range_one,add_zero,pow_add,mul_assoc,h (k+1)]
    linear_combination 3 * h k
  rw [exact_gain_test h hp,he,he,add_mul (9*x i),add_mul (9*x j),
    show 9*x i*x j = 9*x j*x i by ring]
  omega

/-- With neither input below the reference, a strict two-step gain
    is exactly a return through valuation two into a short interval. -/
theorem pair_gain_return (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) {i j : ℕ} (ha : a i = 1)
    (hu : x i ≤ x j) (hv : x i ≤ x (j+1)) :
    lagLevel x i 2 < lagLevel x j 2 ↔
      a j = 2 ∧ 20*x (j+1) < 21*x i+5 := by
  rw [pair_gain_test h ho,ha]
  have hj := h j
  have hp := Nat.odd_iff.mp (ho i)
  constructor
  · intro hg
    have he : a j = 2 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hl|hl
      · have hb : 2^a j ≤ 2 := Nat.pow_le_pow_right (by decide : 0 < 2)
          (show a j ≤ 1 by omega)
        have := Nat.mul_le_mul_right (x i) hb
        rw [add_mul (3:ℕ) (2^a j)] at hg
        omega
      have hb : 8 ≤ 2^a j := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 3 ≤ a j by omega)
      have hc := Nat.mul_le_mul_left (2^a j) hv
      have hd := Nat.mul_le_mul_right (x i) hb
      rw [add_mul,add_mul] at hg
      omega
    rw [he] at hj hg
    exact ⟨he,by omega⟩
  rintro ⟨he,hb⟩
  rw [he] at hj ⊢
  omega

/-- A first strict rise fixes the entrance valuation, without any
    assumption about the rest of the trajectory. -/
theorem pair_rise_one (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) {i : ℕ} (hu : x i < x (i+1)) : a i = 1 := by
  have hv := h i
  have hp := (shortcut_odd_run (ho i) hv (ho (i+1))).1
  by_contra hn
  have hb : 4 ≤ 2^a i := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ a i by omega)
  have := Nat.mul_le_mul_right (x (i+1)) hb
  omega

end FormalDerivativeCollatz.Coupling
