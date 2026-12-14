import FormalDerivativeCollatz.ColumnSum
import FormalDerivativeCollatz.PairContrast

/-! 两段在每个位置上互补时，分支的相等检验看不到任何共同位。
同一输入偏导下，标记权重 5 和 7 之和却固定，给出合计高度的整除限制。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {x a : ℕ → ℕ}

/-- 两个真实分支块同时考虑：加一贡献只能为 5 或 7。 -/
theorem pair_weight (ha : ∀ i, 0 < a i) (i : ℕ)
    (hp : a (2*i) + a (2*i+1) = 3) :
    weight (branchBlock a (2*i) 2) = 3 + 2 ^ a (2*i) ∧
    weight (branchBlock a (2*i) 2) ≤ 7 := by
  have ht : a (2*i) = 1 ∨ a (2*i) = 2 := by
    have := ha (2*i)
    have := ha (2*i+1)
    omega
  rcases ht with ht|ht <;> norm_num [branchBlock,ht]

/-- 只需两段各自的配对条件。其他时刻的指数任意，允许窗口重叠。 -/
theorem complementary_pair_dvd (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ha : ∀ i, 0 < a i) {p q r : ℕ} (hne : p ≠ q)
    (hp : ∀ j < r, a (2*(p+j)) + a (2*(p+j)+1) = 3)
    (hq : ∀ j < r, a (2*(q+j)) + a (2*(q+j)+1) = 3)
    (hc : ∀ j < r, a (2*(p+j)) ≠ a (2*(q+j))) :
    8 ^ r ∣ x (2*p) + x (2*q) + 12 := by
  have hne' : 2*p ≠ 2*q := by omega
  have hd := column_sum_dvd h {2*p,2*q} 2 r 1 12 (fun _ => 3)
  have hs : ∀ j < r, ∀ i ∈ ({2*p,2*q} : Finset ℕ),
      (branchBlock a (i+2*j) 2).sum = 3 := by
    intro j hj i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · simpa [branchBlock,← mul_add] using hp j hj
    · simpa [branchBlock,← mul_add] using hq j hj
  have hw (j : ℕ) (hj : j < r) :
      1 * (∑ i ∈ ({2*p,2*q} : Finset ℕ), weight (branchBlock a (i+2*j) 2)) +
        2 ^ 3 * 12 = 3 ^ 2 * 12 := by
    rw [sum_pair hne',← mul_add,← mul_add,
      (pair_weight ha _ (hp j hj)).1,(pair_weight ha _ (hq j hj)).1]
    have he : (a (2*(p+j)) = 1 ∧ a (2*(q+j)) = 2) ∨
        (a (2*(p+j)) = 2 ∧ a (2*(q+j)) = 1) := by
      have := hp j hj
      have := hq j hj
      have := hc j hj
      have := ha (2*(p+j))
      have := ha (2*(q+j))
      have := ha (2*(p+j)+1)
      have := ha (2*(q+j)+1)
      omega
    rcases he with ⟨hl,hr⟩|⟨hl,hr⟩ <;> norm_num [hl,hr]
  simpa only [sum_pair hne', one_mul, sum_const, card_range, smul_eq_mul,
    Nat.mul_comm r 3, pow_mul, show 2^3 = (8:ℕ) by decide] using hd hs hw

/-- 以真实两步乘子 9/8 控制到达第二个起点的代价。 -/
theorem pair_envelope (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ha : ∀ i, 0 < a i) (d : ℕ) (hp : ∀ j < d, a (2*j) + a (2*j+1) = 3) :
    8 ^ d * (x (2*d) + 7) ≤ 9 ^ d * (x 0 + 7) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he := block_transport h (2*d) 2
    have hb := (pair_weight ha _ (hp d (by omega))).2
    have hs : (branchBlock a (2*d) 2).sum = 3 := by
      simpa [branchBlock] using hp d (by omega)
    rw [hs] at he
    have hh : 8 * (x (2*d+2) + 7) ≤ 9 * (x (2*d) + 7) := by
      norm_num at he
      omega
    have hprev := ih (fun j hj => hp j (by omega))
    calc
      _ = 8^d * (8 * (x (2*d+2) + 7)) := by
        rw [Nat.mul_succ 2 d, pow_succ 8 d, Nat.mul_assoc]
      _ ≤ 8^d * (9 * (x (2*d) + 7)) := Nat.mul_le_mul_left (8^d) hh
      _ = 9 * (8^d * (x (2*d) + 7)) := Nat.mul_left_comm _ _ _
      _ ≤ 9 * (9^d * (x 0 + 7)) := Nat.mul_le_mul_left 9 hprev
      _ = _ := by rw [pow_succ' 9 d, Nat.mul_assoc]

/-- 原起点与相隔 d 对的窗口完全互补时，窗口长度不能任意大。 -/
theorem complementary_prefix_height (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ha : ∀ i, 0 < a i) (hp : ∀ j, a (2*j) + a (2*j+1) = 3)
    {d r : ℕ} (hd : 0 < d) (hc : ∀ j < r, a (2*j) ≠ a (2*(d+j))) :
    8 ^ d * 8 ^ r ≤ 9 ^ d * (2 * (x 0 + 7)) := by
  have hv := complementary_pair_dvd h ha (p := 0) (q := d) (r := r) hd.ne
    (fun j _ => hp _) (fun j _ => hp _) (by simpa using hc)
  simp only [Nat.mul_zero] at hv
  have hh := Nat.le_of_dvd (by omega : 0 < x 0 + x (2*d) + 12) hv
  have he := pair_envelope h ha d (fun j _ => hp j)
  have hn := Nat.mul_le_mul_right (x 0 + 7)
    (Nat.pow_le_pow_left (by decide : 8 ≤ 9) d)
  calc
    _ ≤ 8^d * ((x 0 + 7) + (x (2*d) + 7)) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 9^d * (x 0 + 7) + 9^d * (x 0 + 7) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add hn he
    _ = _ := by rw [two_mul, Nat.mul_add (9^d) (x 0 + 7) (x 0 + 7)]

end FormalDerivativeCollatz
