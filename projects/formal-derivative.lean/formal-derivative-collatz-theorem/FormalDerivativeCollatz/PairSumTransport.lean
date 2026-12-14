import FormalDerivativeCollatz.PairComplement

/-! 偶数时刻的奇数先加五再平分。两种次序给出同一输入偏导，
而加法余项恰为零或一。少于八项的和可以直接比较余项，无需假定排列规律。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {x a y : ℕ → ℕ}

def pairHeight (x : ℕ → ℕ) (j : ℕ) : ℕ := (x (2*j) + 5) / 2

/-- 只保留真实分支的两个整数界；余项由相邻两个高度唯一决定。 -/
def PairSteps (y : ℕ → ℕ) : Prop :=
  ∀ i, 9 * y i ≤ 8 * y (i+1) ∧ 8 * y (i+1) ≤ 9 * y i + 1

theorem pairHeight_step (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hp : ∀ j, a (2*j) + a (2*j+1) = 3) (j : ℕ) :
    8 * pairHeight x (j+1) = 9 * pairHeight x j + (a (2*j) - 1) := by
  have ha (i : ℕ) := (shortcut_odd_run (ho i) (h i) (ho _)).1
  have he := block_transport h (2*j) 2
  have hs : (branchBlock a (2*j) 2).sum = 3 := by simpa [branchBlock] using hp j
  rw [hs, (pair_weight ha _ (hp j)).1] at he
  have hj : a (2*j) = 1 ∨ a (2*j) = 2 := by
    have := ha (2*j)
    have := ha (2*j+1)
    have := hp j
    omega
  have := Nat.odd_iff.mp (ho (2*j))
  have := Nat.odd_iff.mp (ho (2*j+2))
  unfold pairHeight
  rw [Nat.mul_succ]
  rcases hj with hj|hj <;> rw [hj] at he ⊢ <;> norm_num at he ⊢ <;> omega

theorem pairHeight_steps (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hp : ∀ j, a (2*j) + a (2*j+1) = 3) :
    PairSteps (pairHeight x) := by
  intro i
  rw [pairHeight_step h ho hp]
  have := (shortcut_odd_run (ho (2*i+1)) (h (2*i+1)) (ho _)).1
  have := hp i
  omega

/-- 系数是各时刻的重复次数。同一时刻可在两侧出现。 -/
def shiftedTotal (y c : ℕ → ℕ) (n k : ℕ) : ℕ :=
  ∑ i ∈ range n, c i * y (k+i)

theorem PairSteps.total_step (hy : PairSteps y) (c : ℕ → ℕ) (n k : ℕ) :
    9 * shiftedTotal y c n k ≤ 8 * shiftedTotal y c n (k+1) ∧
    8 * shiftedTotal y c n (k+1) ≤ 9 * shiftedTotal y c n k + ∑ i ∈ range n, c i := by
  unfold shiftedTotal
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro i _
    rw [show k+1+i = k+i+1 by omega, mul_left_comm 9, mul_left_comm 8]
    exact Nat.mul_le_mul_left (c i) (hy (k+i)).1
  · apply sum_le_sum
    intro i _
    rw [show k+1+i = k+i+1 by omega, mul_left_comm 9, mul_left_comm 8]
    simpa only [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left (c i) (hy (k+i)).2

theorem PairSteps.propagate (hy : PairSteps y) {c d : ℕ → ℕ} {n : ℕ}
    (hc : (∑ i ∈ range n, c i) < 8) (hd : (∑ i ∈ range n, d i) < 8)
    (he : shiftedTotal y c n 0 = shiftedTotal y d n 0) (k : ℕ) :
    shiftedTotal y c n k = shiftedTotal y d n k := by
  induction k with
  | zero => exact he
  | succ k ih =>
    have := hy.total_step c n k
    have := hy.total_step d n k
    omega

end FormalDerivativeCollatz
