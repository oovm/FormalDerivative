import FormalDerivativeCollatz.CoupledGainFixed

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ}

/-- Identify both the actual odd quotient and the exact valuation. -/
theorem exact_odd_step (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (i b y : ℕ) (he : 2^b*y = 3*x i+1) (hy : Odd y) :
    x (i+1) = y ∧ a i = b := by
  have hu := odd_successor_unique (ho (i+1)) hy ((h i).trans he.symm)
  have hp := Nat.odd_iff.mp hy
  have hm := (h i).trans he.symm
  rw [hu] at hm
  exact ⟨hu,Nat.pow_right_injective (by decide : 1 < 2)
    (Nat.eq_of_mul_eq_mul_right (by omega : 0 < y) hm)⟩

set_option maxHeartbeats 1600000 in
/-- A full arithmetic progression, with no descent through the end of
    the second window. Both logarithmic floors are identical. -/
theorem exact_gain_before_descent (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (t : ℕ) (hx0 : x 0 = 63+262144*t) :
    (∀ k : ℕ, 0 < k → k ≤ 12 → x 0 < x k) ∧
    lagLevel x 0 6 < lagLevel x 6 6 ∧
    gainDigit x 0 6 = 9 ∧ gainDigit x 6 6 = 9 := by
  obtain ⟨hx1,ha0⟩ := exact_odd_step h ho 0 1 (95+393216*t)
    (by rw [hx0]; ring) (by rw [Nat.odd_iff]; omega)
  obtain ⟨hx2,ha1⟩ := exact_odd_step h ho 1 1 (143+589824*t)
    (by rw [hx1]; ring) (by rw [Nat.odd_iff]; omega)
  obtain ⟨hx3,ha2⟩ := exact_odd_step h ho 2 1 (215+884736*t)
    (by rw [hx2]; ring) (by rw [Nat.odd_iff]; omega)
  obtain ⟨hx4,ha3⟩ := exact_odd_step h ho 3 1 (323+1327104*t)
    (by rw [hx3]; ring) (by rw [Nat.odd_iff]; omega)
  obtain ⟨hx5,ha4⟩ := exact_odd_step h ho 4 1 (485+1990656*t)
    (by rw [hx4]; ring) (by rw [Nat.odd_iff]; omega)
  obtain ⟨hx6,ha5⟩ := exact_odd_step h ho 5 4 (91+373248*t)
    (by rw [hx5]; ring) (by rw [Nat.odd_iff]; omega)
  obtain ⟨hx7,ha6⟩ := exact_odd_step h ho 6 1 (137+559872*t)
    (by rw [hx6]; ring) (by rw [Nat.odd_iff]; omega)
  obtain ⟨hx8,ha7⟩ := exact_odd_step h ho 7 2 (103+419904*t)
    (by rw [hx7]; ring) (by rw [Nat.odd_iff]; omega)
  obtain ⟨hx9,ha8⟩ := exact_odd_step h ho 8 1 (155+629856*t)
    (by rw [hx8]; ring) (by rw [Nat.odd_iff]; omega)
  obtain ⟨hx10,ha9⟩ := exact_odd_step h ho 9 1 (233+944784*t)
    (by rw [hx9]; ring) (by rw [Nat.odd_iff]; omega)
  obtain ⟨hx11,ha10⟩ := exact_odd_step h ho 10 2 (175+708588*t)
    (by rw [hx10]; ring) (by rw [Nat.odd_iff]; omega)
  obtain ⟨hx12,ha11⟩ := exact_odd_step h ho 11 1 (263+1062882*t)
    (by rw [hx11]; ring) (by rw [Nat.odd_iff]; omega)
  norm_num at hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12
  have hp (i : ℕ) : 0 < x i := by have := Nat.odd_iff.mp (ho i); omega
  have hu : (∑ i ∈ range 6, a (0+i)) = 9 := by
    norm_num [sum_range_succ,ha0,ha1,ha2,ha3,ha4,ha5]
  have hv : (∑ i ∈ range 6, a (6+i)) = 8 := by
    norm_num [sum_range_succ,ha6,ha7,ha8,ha9,ha10,ha11]
  have hr (i : ℕ) (hl : 2^9*x i ≤ 2^(∑ u ∈ range 6, a (i+u))*x (i+6))
      (hh : 2^(∑ u ∈ range 6, a (i+u))*x (i+6) < 2^10*x i) : gainDigit x i 6 = 9 := by
    have hlo := (gain_digit_test h hp i 6 9).mpr hl
    have hhi := mt (gain_digit_test h hp i 6 10).mp hh.not_ge
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro k hk hmax
    interval_cases k <;> omega
  · apply (exact_gain_test h hp 0 6 6).mpr
    rw [hu,hv]
    change 2^9*x 6*x 6 < 2^8*x 12*x 0
    rw [hx6,hx12,hx0]
    nlinarith
  · apply hr <;> rw [hu] <;> norm_num <;> omega
  · apply hr <;> rw [hv] <;> norm_num <;> omega

end FormalDerivativeCollatz.Coupling
