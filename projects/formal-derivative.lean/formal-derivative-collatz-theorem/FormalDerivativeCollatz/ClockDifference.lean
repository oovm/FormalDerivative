import FormalDerivativeCollatz.MarkedPrefix

/-! 两个奇数时钟的相对位移用 u - h 表示。固定 h 后，u 可以小于 h。
清分母只用区间端点，不要求区间内部的时钟差有界。 -/
namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false

def clockDifference (h u x y : ℕ) : ℤ :=
  (2:ℤ)^u * y - 2^h * x

theorem clock_difference_step {a b x y x' y' u v : ℕ} (h : ℕ)
    (hx : 2^a * x' = 3*x+1) (hy : 2^b * y' = 3*y+1)
    (hk : a+v = b+u) :
    (2:ℤ)^a * clockDifference h v x' y' =
      3 * clockDifference h u x y + ((2:ℤ)^u - 2^h) := by
  have hx' : (2:ℤ)^a * x' = 3*x+1 := by exact_mod_cast hx
  have hy' : (2:ℤ)^b * y' = 3*y+1 := by exact_mod_cast hy
  unfold clockDifference
  rw [mul_sub, ← mul_assoc, ← pow_add, hk, pow_add,
    mul_right_comm ((2:ℤ)^b) _ (↑y'), mul_left_comm ((2:ℤ)^a) _ (↑x'), hx', hy']
  ring

private theorem clock_affine {x a : ℕ → ℕ}
    (hx : ∀ j, 2^(a j) * x (j+1) = 3*x j+1) (r : ℕ) :
    (2:ℤ)^(∑ j ∈ range r, a j) * x r =
      (3:ℤ)^r * x 0 + markedOffset a r := by
  induction r with
  | zero => simp [markedOffset]
  | succ r ih =>
    have h : (2:ℤ)^(a r) * x (r+1) = 3*x r+1 := by exact_mod_cast hx r
    rw [sum_range_succ, pow_add, mul_assoc, h, mul_add, mul_left_comm _ (3:ℤ), ih,
      markedOffset, pow_succ]
    push_cast
    ring

/-- 任意长的同奇步数区间只留下两个真实偏移之差，内部可以有大幅漂移。 -/
theorem clock_difference_block {a b x y : ℕ → ℕ} (h u v r : ℕ)
    (hx : ∀ j, 2^(a j) * x (j+1) = 3*x j+1)
    (hy : ∀ j, 2^(b j) * y (j+1) = 3*y j+1)
    (hk : (∑ j ∈ range r, a j) + v = (∑ j ∈ range r, b j) + u) :
    (2:ℤ)^(∑ j ∈ range r, a j) * clockDifference h v (x r) (y r) =
      3^r * clockDifference h u (x 0) (y 0) +
      clockDifference h u (markedOffset a r) (markedOffset b r) := by
  unfold clockDifference
  rw [mul_sub, ← mul_assoc, ← pow_add, hk, pow_add,
    mul_right_comm _ _ (↑(y r) : ℤ), mul_left_comm _ _ (↑(x r) : ℤ),
    clock_affine hx r, clock_affine hy r]
  ring

end FormalDerivativeCollatz
