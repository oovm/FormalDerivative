import FormalDerivativeCollatz.Realization

/-!
# 同一路径上的分支词与二进间距

输入偏导的分母是 2^S，其中 S 为这一段的指数和。同一词的两个起点之差
还要多含一个因子 2，因为末端同为奇数。这里允许两个时间窗口重叠。
-/

namespace FormalDerivativeCollatz

/-- 从时刻 i 开始，按时间顺序读取接下来的 r 个除二指数。 -/
def branchBlock (a : ℕ → ℕ) (i : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 => a i :: branchBlock a (i + 1) r

@[simp] theorem branchBlock_length (a : ℕ → ℕ) (i r : ℕ) :
    (branchBlock a i r).length = r := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => simp [branchBlock, ih]

/-- 原轨道实现每个滑动窗口，不需要重新选取同余类代表。 -/
theorem realizes_branchBlock (x a : ℕ → ℕ)
    (h : ∀ k, 2 ^ a k * x (k + 1) = 3 * x k + 1)
    (ho : ∀ k, Odd (x k)) (i r : ℕ) :
    Realizes (branchBlock a i r) (x i) := by
  induction r generalizing i with
  | zero => trivial
  | succ r ih =>
    rw [branchBlock, realizes_cons, ← h i, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    exact ⟨dvd_mul_right _ _, ho _, ih _⟩

/-- 重复的非空词迫使小起点加整个模数仍不超过大起点。 -/
theorem branchBlock_separation (x a : ℕ → ℕ)
    (h : ∀ k, 2 ^ a k * x (k + 1) = 3 * x k + 1)
    (ho : ∀ k, Odd (x k)) {i j r : ℕ} (hr : 0 < r)
    (he : branchBlock a i r = branchBlock a j r) (hlt : x i < x j) :
    x i + 2 ^ ((branchBlock a i r).sum + 1) ≤ x j ∧
      r ≤ (branchBlock a i r).sum := by
  have hi := realizes_branchBlock x a h ho i r
  have hj := realizes_branchBlock x a h ho j r
  rw [← he] at hj
  have hp := realizes_pos_of_odd _ _ (ho i) hi
  have hne : branchBlock a i r ≠ [] := by
    intro e
    have := branchBlock_length a i r
    rw [e, List.length_nil] at this
    omega
  obtain ⟨_, _, _, hc⟩ := realizes_class hne hp
  have hm := ((hc _).mp hi).trans ((hc _).mp hj).symm
  refine ⟨hm.add_le_of_lt hlt, ?_⟩
  simpa using List.length_le_sum_of_one_le (branchBlock a i r) hp

/-- 只要所取起点都落在同一个宽度不超过 2^(r+1) 的区间内，
不同的起点就不能给出同一个长度 r 的词。 -/
theorem branchBlock_injOn (x a : ℕ → ℕ)
    (h : ∀ k, 2 ^ a k * x (k + 1) = 3 * x k + 1)
    (ho : ∀ k, Odd (x k)) {r : ℕ} (hr : 0 < r)
    {s : Set ℕ} (hi : Set.InjOn x s)
    (hspan : ∀ i ∈ s, ∀ j ∈ s, x j < x i + 2 ^ (r + 1)) :
    Set.InjOn (fun i => branchBlock a i r) s := by
  have hn : ∀ i ∈ s, ∀ j ∈ s, branchBlock a i r = branchBlock a j r → ¬ x i < x j := by
    intro i his j hjs he hlt
    obtain ⟨hg, hs⟩ := branchBlock_separation x a h ho hr he hlt
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hs)
    exact (not_lt_of_ge ((Nat.add_le_add_left hpow (x i)).trans hg)) (hspan i his j hjs)
  intro i his j hjs he
  exact hi his hjs (le_antisymm (le_of_not_gt (hn j hjs i his he.symm))
    (le_of_not_gt (hn i his j hjs he)))

end FormalDerivativeCollatz
