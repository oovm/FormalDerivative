import FormalDerivativeCollatz.ClockDifference

/-! 先把两个加一偏移合成同一个整数，再估计绝对值。
指数中的源区间长度只出现一次，剩余二幂由区间端点决定。 -/
namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false

theorem clock_offset_lt {a : ℕ → ℕ} (ha : ∀ j, 0 < a j) (r : ℕ) :
    markedOffset a r < 2^(∑ j ∈ range r, a j) * 3^r := by
  induction r with
  | zero => simp [markedOffset]
  | succ r ih =>
    have he : 2 ≤ 2^a r := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (ha r)
    have hh : 2^(∑ j ∈ range r, a j) ≤ 2^(∑ j ∈ range r, a j) * 3^r :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [markedOffset, sum_range_succ, pow_add, pow_succ]
    calc
      _ < 2^(∑ j ∈ range r, a j) * 2 * (3^r * 3) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)

private theorem scaled_clock_offset_lt {a : ℕ → ℕ} (ha : ∀ j, 0 < a j)
    {r u q : ℕ} (he : (∑ j ∈ range r, a j) + u ≤ q) :
    (2:ℤ)^u * markedOffset a r < 2^q * 3^r := by
  have h : 2^u * markedOffset a r < 2^q * 3^r := by
    refine (Nat.mul_lt_mul_of_pos_left (clock_offset_lt ha r) (by positivity : 0 < 2^u)).trans_le ?_
    rw [← mul_assoc, ← pow_add, Nat.add_comm u]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he)
  exact_mod_cast h

theorem clock_correction_lt {a b : ℕ → ℕ} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (h u v r : ℕ)
    (hk : (∑ j ∈ range r, a j) + v = (∑ j ∈ range r, b j) + u) :
    |clockDifference h u (markedOffset a r) (markedOffset b r)| <
      (2:ℤ)^((∑ j ∈ range r, a j) + max h v) * 3^r := by
  let q := (∑ j ∈ range r, a j) + max h v
  have hx := scaled_clock_offset_lt ha (r := r) (u := h) (q := q) (by unfold q; omega)
  have hy := scaled_clock_offset_lt hb (r := r) (u := u) (q := q) (by unfold q; omega)
  have px : 0 ≤ (2:ℤ)^h * markedOffset a r := by positivity
  have py : 0 ≤ (2:ℤ)^u * markedOffset b r := by positivity
  unfold clockDifference
  rw [abs_lt]
  unfold q at hx hy
  constructor <;> linarith

end FormalDerivativeCollatz
