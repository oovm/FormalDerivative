import FormalDerivativeCollatz.CoupledWindowMoving

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i d : ℕ} {ε : ℝ}

/-- The real lower bound for the rotation gap is an explicit hypothesis.
    The small visit excludes the earlier endpoint. -/
theorem window_valley (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (hp : ∀ j, 0 < x j) (hd : 0 < d)
    (hg : ∀ z : ℤ, 0 < z-d*binaryAngle → ε ≤ z-d*binaryAngle)
    (hr : dyadLoss (x i) (x (i+d)) = 1) :
    ∃ j, i < j ∧ j ≤ i+d ∧ ε * x j ≤ d := by
  obtain ⟨z,hl,hu⟩ := (lag_up_iff h hp i d).mp hr
  have he : 0 < (z:ℝ) - d*binaryAngle := by
    rw [lag_tail_level] at hl
    linarith only [hl,lag_tail_decreases hp (show i < i+d by omega)]
  have hw := hg z he
  unfold lagLevel at hu
  by_contra! hn
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have H : (∑ j ∈ range d, lagError (x (i+1+j))) < ∑ _j ∈ range d, ε/d := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hd.ne')
    intro j hj
    have ht := mem_range.mp hj
    have hx := hp (i+1+j)
    have hy : 0 < (x (i+1+j):ℝ) := by exact_mod_cast hx
    rw [lag_error_step (hp _) (h (i+1+j))]
    apply lt_of_le_of_lt (odd_phase_step hx (hp _) (h (i+1+j))).2
    rw [div_lt_div_iff₀ hy hd',one_mul]
    exact hn (i+1+j) (by omega) (by omega)
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ hd'.ne'] at H
  linarith only [hu,hw,H]

/-- The input cannot exceed twice its predecessor, including at one.
    This constrains the time of the same small visit from below. -/
theorem window_input_height (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (i : ℕ) : x i ≤ 2^i*x 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hx := Nat.odd_iff.mp (ho i)
    have hy := Nat.odd_iff.mp (ho (i+1))
    have he := h i
    have ht : 1 ≤ a i := by
      by_contra! hn
      rw [show a i = 0 by omega,pow_zero,one_mul] at he
      omega
    have hu := Nat.mul_le_mul_right (x (i+1)) (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
    rw [pow_one,he] at hu
    rw [pow_succ' 2,mul_assoc]
    omega

end FormalDerivativeCollatz.Coupling
