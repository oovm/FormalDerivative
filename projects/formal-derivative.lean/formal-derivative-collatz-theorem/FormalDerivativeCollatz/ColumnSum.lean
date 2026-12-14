import FormalDerivativeCollatz.MarkedPrefix

/-! 同一条轨道上取有限多个时间平移，每行允许不同的分支词。
同一列中各行的输入偏导相同；加一标记合计后若有共同的仿射不动点，
平移该点就得到一条纯乘法关系。列与列之间不必有相同的指数和。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {x a : ℕ → ℕ}

theorem block_transport (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1) (i l : ℕ) :
    2 ^ (branchBlock a i l).sum * x (i+l) =
      3 ^ l * x i + weight (branchBlock a i l) := by
  induction l generalizing i with
  | zero => simp [branchBlock]
  | succ l ih =>
    rw [branchBlock, List.sum_cons, pow_add, mul_assoc,
      show i+l.succ = i+1+l by omega, ih, weight_cons, branchBlock_length,
      mul_add, mul_left_comm (2 ^ a i) (3 ^ l), h i, pow_succ]
    ring

/-- r 列的输入偏导分母必须整除平移后的同一份初值。 -/
theorem column_sum_dvd (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (I : Finset ℕ) (l r u v : ℕ) (s : ℕ → ℕ)
    (hs : ∀ j < r, ∀ i ∈ I, (branchBlock a (i+l*j) l).sum = s j)
    (hw : ∀ j < r, u * (∑ i ∈ I, weight (branchBlock a (i+l*j) l)) +
      2 ^ s j * v = 3 ^ l * v) :
    2 ^ (∑ j ∈ range r, s j) ∣ u * (∑ i ∈ I, x i) + v := by
  let y (j : ℕ) := u * (∑ i ∈ I, x (i+l*j)) + v
  have step (j : ℕ) (hj : j < r) : 2 ^ s j * y (j+1) = 3 ^ l * y j := by
    have ht : 2 ^ s j * (∑ i ∈ I, x (i+l*(j+1))) =
        3 ^ l * (∑ i ∈ I, x (i+l*j)) + ∑ i ∈ I, weight (branchBlock a (i+l*j) l) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [← hs j hj i hi, mul_add l j 1, mul_one, ← Nat.add_assoc]
      exact block_transport h _ _
    dsimp [y]
    rw [mul_add, mul_left_comm (2 ^ s j) u, ht]
    linear_combination hw j hj
  have ht (k : ℕ) (hk : k ≤ r) :
      2 ^ (∑ j ∈ range k, s j) * y k = 3 ^ (l*k) * y 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, pow_add, mul_assoc, step k hk,
        mul_left_comm, ih (by omega), Nat.mul_succ, pow_add, mul_assoc]
      ac_rfl
  have hd : 2 ^ (∑ j ∈ range r, s j) ∣ 3 ^ (l*r) * y 0 := ⟨y r, (ht r le_rfl).symm⟩
  simpa [y] using ((coprime_two_pow_three _).pow_right (l*r)).dvd_of_dvd_mul_left hd

/-- 正平移使合计量非零，故即使各行从不重复，也有长度障碍。 -/
theorem column_sum_height (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (I : Finset ℕ) (l r u v : ℕ) (hv : 0 < v) (s : ℕ → ℕ)
    (hs : ∀ j < r, ∀ i ∈ I, (branchBlock a (i+l*j) l).sum = s j)
    (hw : ∀ j < r, u * (∑ i ∈ I, weight (branchBlock a (i+l*j) l)) +
      2 ^ s j * v = 3 ^ l * v) :
    2 ^ (∑ j ∈ range r, s j) ≤ u * (∑ i ∈ I, x i) + v :=
  Nat.le_of_dvd (by omega) (column_sum_dvd h I l r u v s hs hw)

end FormalDerivativeCollatz
