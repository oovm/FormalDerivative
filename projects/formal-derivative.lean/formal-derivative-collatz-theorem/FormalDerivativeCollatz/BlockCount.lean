import FormalDerivativeCollatz.BranchBlock

/-!
# 固定奇数起点的有限前缀复杂度

沿实际轨道有 2(xᵢ₊₁+1) ≤ 3(xᵢ+1)。只要前 t 步的大小上界尚未达到
长度 r 的分支词所需的二进间距，这 t+1 个起点就必须给出 t+1 个不同的词。
-/

namespace FormalDerivativeCollatz

open Finset

/-- 对整个时间前缀使用同一个增长上界；不要求最后一点是最大值。 -/
theorem shifted_orbit_envelope (x a : ℕ → ℕ)
    (h : ∀ i, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (ho : ∀ i, Odd (x i)) (t : ℕ) :
    ∀ j ≤ t, 2 ^ t * (x j + 1) ≤ 3 ^ t * (x 0 + 1) := by
  have step (i : ℕ) : 2 * (x (i + 1) + 1) ≤ 3 * (x i + 1) := by
    have ha : 0 < a i := by
      by_contra! hn
      have he := h i
      rw [show a i = 0 by omega, pow_zero, one_mul] at he
      obtain ⟨u, hu⟩ := ho i
      obtain ⟨v, hv⟩ := ho (i + 1)
      omega
    have hp : 2 ≤ 2 ^ a i := Nat.le_self_pow ha.ne' _
    have hm := Nat.mul_le_mul_right (x (i + 1)) hp
    rw [h i] at hm
    omega
  induction t with
  | zero =>
    intro j hj
    simp [show j = 0 by omega]
  | succ t ih =>
    intro j hj
    have hs : 2 * (x j + 1) ≤ 3 * (x (min j t) + 1) := by
      by_cases hle : j ≤ t
      · rw [min_eq_left hle]
        omega
      · rw [min_eq_right (by omega : t ≤ j), show j = t + 1 by omega]
        exact step t
    calc
      _ = 2 ^ t * (2 * (x j + 1)) := by rw [pow_succ, mul_assoc]
      _ ≤ 2 ^ t * (3 * (x (min j t) + 1)) := Nat.mul_le_mul_left _ hs
      _ = 3 * (2 ^ t * (x (min j t) + 1)) := by ac_rfl
      _ ≤ 3 * (3 ^ t * (x 0 + 1)) := Nat.mul_le_mul_left 3 (ih _ (min_le_right _ _))
      _ = _ := by rw [pow_succ]; ac_rfl

/-- 只检查起点、时间长度与窗口宽度即可保证这一批滑动窗口两两不同。 -/
theorem full_block_count (x a : ℕ → ℕ)
    (h : ∀ i, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (ho : ∀ i, Odd (x i)) {t r : ℕ} (hr : 0 < r)
    (hi : Set.InjOn x ↑(range (t + 1)))
    (hsize : 3 ^ t * (x 0 + 1) ≤ 2 ^ t * 2 ^ (r + 1)) :
    ((range (t + 1)).image (fun i => branchBlock a i r)).card = t + 1 := by
  have hs : Set.InjOn (fun i => branchBlock a i r) ↑(range (t + 1)) := by
    apply branchBlock_injOn x a h ho hr hi
    intro i _ j hj
    have hjt : j ≤ t := Nat.le_of_lt_succ (mem_range.mp hj)
    have hu := (shifted_orbit_envelope x a h ho t j hjt).trans hsize
    have hx := Nat.le_of_mul_le_mul_left hu (Nat.two_pow_pos t)
    omega
  rw [card_image_of_injOn hs, card_range]

/-- 3^5 < 2^8 给出一族整系数窗口：若 x₀+1 ≤ 2^(d+1)，
则前 5k+1 个长度 3k+d 的词全部不同（k ≥ 1）。 -/
theorem five_three_block_count (x a : ℕ → ℕ)
    (h : ∀ i, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (ho : ∀ i, Odd (x i)) (hi : Function.Injective x)
    {d : ℕ} (hd : x 0 + 1 ≤ 2 ^ (d + 1)) (k : ℕ) (hk : 0 < k) :
    ((range (5 * k + 1)).image (fun i => branchBlock a i (3 * k + d))).card =
      5 * k + 1 := by
  apply full_block_count x a h ho (by omega) hi.injOn
  calc
    _ ≤ (2 ^ 8) ^ k * 2 ^ (d + 1) := by
      rw [pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) k) hd
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega

end FormalDerivativeCollatz
