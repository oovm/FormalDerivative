import FormalDerivativeCollatz.CoupledDyadBoundary

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- The strict analogue of the output count in bandPairs. -/
def dyadStrictPairs (z : ℕ → ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ (range n)).filter fun ij =>
    z ij.1 % 2 = 0 ∧ z ij.2 % 2 = 1 ∧ shortcut (z ij.2) < shortcut (z ij.1)

theorem dyad_score_count (z : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ dyadOddTimes z n, ∑ j ∈ range n, dyadPairScore (z i) (z j)) =
      ((bandPairs z n false).card : ℤ) - (dyadStrictPairs z n).card := by
  unfold dyadOddTimes bandPairs dyadStrictPairs
  rw [sum_filter,card_filter,card_filter,sum_product,sum_product]
  push_cast
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  by_cases hi : z i % 2 = 1
  · rw [ite_eq_left hi]
    refine sum_congr rfl ?_
    intro j _
    by_cases hj : z j % 2 = 0 <;> simp [dyadPairScore,hi,hj]
  · simp [hi]

/-- For any closed walk, with no least-period condition, the excess
    of input inversions is a nonnegative integer with explicit witnesses. -/
theorem dyad_closed_count {z : ℕ → ℕ} (hp : ∀ i, 0 < z i)
    (ht : ∀ i, z (i+1) = shortcut (z i)) {n : ℕ} (he : z n = z 0) :
    (bandPairs z n false).card = (dyadStrictPairs z n).card +
      ∑ i ∈ dyadOddTimes z n, ∑ j ∈ dyadOddTimes z n, dyadLoss (z i) (z j) := by
  have hh := dyad_boundary hp ht n
  rw [dyad_score_count,he] at hh
  simp only [sub_self, sum_const_zero, zero_add] at hh
  exact_mod_cast sub_eq_iff_eq_add'.mp hh

/-- At most one threshold can be lost by a given ordered pair, and
    its index specifies a proper binary prefix of the larger state. -/
theorem dyad_loss_prefix {v w i : ℕ} (hw : 0 < w)
    (hl : 2^(i+1)*w < v) (hu : 3*v+1 ≤ 2^(i+1)*(3*w+1)) :
    v / 2^(i+1) = w ∧ v < 2^(i+2)*w := by
  rw [mul_add,mul_one,mul_left_comm (2^(i+1)) 3] at hu
  have he := Nat.le_mul_of_pos_right (2^(i+1)) hw
  have hp : 0 < (2:ℕ)^(i+1) := by positivity
  constructor
  · apply le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hp,mul_comm,Nat.mul_succ]
      omega
    rw [Nat.le_div_iff_mul_le hp,mul_comm]
    exact hl.le
  rw [pow_succ 2 (i+1),mul_right_comm]
  omega

theorem dyad_loss_one {v w : ℕ} (hw : 0 < w) : dyadLoss v w ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨_,hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨_,hj,hj'⟩ := mem_filter.mp hj
  have h₁ := (dyad_loss_prefix hw hi hi').2
  have h₂ := (dyad_loss_prefix hw hj hj').2
  rcases lt_trichotomy i j with h|h|h
  · have := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0 < 2) (show i+2 ≤ j+1 by omega))
    omega
  · exact h
  have := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0 < 2) (show j+2 ≤ i+1 by omega))
  omega

end FormalDerivativeCollatz.Coupling
