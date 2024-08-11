import FormalDerivativeCollatz.Word

/-!
# 整类下降判据

`Word` 已经给出实现词时的清零分母恒等式
`2^{S_r} · iterate = 3^r n + B`。本文件把它变成下降判据。

两种读数必须分清：

* 形式导数读数 `3^r / 2^{S_r}` 只看总收缩率，它回答「平均而言缩不缩」；
* 下降判据还要看常数项 `B = Σ_j 3^{r-1-j} 2^{S_j}`，即每次加一在终点占多少。

由 `iterate = (3^r n + B) / 2^{S_r}` 立刻得到精确等价

    n_r < n  ⟺  (2^{S_r} - 3^r) · n > B。

因此只要 `2^{S_r} > 3^r`，整条实现类从某个起点往上都下降；阈值 `B + 1`
不能只由总收缩率 `3^r / 2^{S_r}` 读出，它需要加一位置的组合数据与独立的整除信息。
-/

namespace FormalDerivativeCollatz

/-- 下降的仿射形式：`n_r < n` 等价于 `3^r n + B < 2^{S_r} n`。

这一步只用 `Realizes` 提供的清零分母恒等式，不涉及任何同余信息。 -/
theorem iterate_lt_iff_affine {w : List ℕ} {n : ℕ} (h : Realizes w n) :
    iterate w n < n ↔ 3 ^ w.length * n + weight w < 2 ^ w.sum * n := by
  rw [iterate_eq_affineNum_div h, affineNum,
    Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w.sum), mul_comm n (2 ^ w.sum)]

/-- 用户给出的精确等价式（整数形式）：

    n_r < n  ⟺  (2^{S_r} - 3^r) · n > B。

放在 `ℤ` 上写是为了让 `2^{S_r} - 3^r` 在收缩率不足时也有意义；
`Realizes` 保证 `n_r` 与 `n` 都是自然数，两边可直接比较。 -/
theorem iterate_lt_iff_weight {w : List ℕ} {n : ℕ} (h : Realizes w n) :
    iterate w n < n ↔
      ((2 : ℤ) ^ w.sum - (3 : ℤ) ^ w.length) * (n : ℤ) > (weight w : ℤ) := by
  rw [iterate_lt_iff_affine h]
  constructor
  · intro hlt
    have hcast : ((3 : ℤ) ^ w.length * (n : ℤ) + (weight w : ℤ)) <
        (2 : ℤ) ^ w.sum * (n : ℤ) := by
      exact_mod_cast hlt
    linarith
  · intro hlt
    have hcast : ((3 : ℤ) ^ w.length * (n : ℤ) + (weight w : ℤ)) <
        (2 : ℤ) ^ w.sum * (n : ℤ) := by
      linarith
    exact_mod_cast hcast

/-- 收缩率充分（`2^{S_r} > 3^r`）且起点高于阈值 `B / (2^{S_r} - 3^r)` 时下降。 -/
theorem iterate_lt_of_pow_gt {w : List ℕ} {n : ℕ} (h : Realizes w n)
    (hpow : 3 ^ w.length < 2 ^ w.sum)
    (hB : weight w < (2 ^ w.sum - 3 ^ w.length) * n) : iterate w n < n := by
  rw [iterate_lt_iff_affine h]
  have hB' : weight w + 3 ^ w.length * n < 2 ^ w.sum * n := by
    rw [Nat.sub_mul] at hB
    exact Nat.lt_sub_iff_add_lt.mp hB
  omega

/-- 整类下降阈值：收缩率充分时，实现类中所有 `n ≥ B + 1` 都一步段下降。

`B + 1` 是显式阈值；由于 `2^{S_r} - 3^r ≥ 1`，条件
`(2^{S_r} - 3^r) n > B` 由 `n ≥ B + 1` 保证。 -/
theorem class_descent_threshold {w : List ℕ}
    (hpow : 3 ^ w.length < 2 ^ w.sum) :
    ∀ n : ℕ, Realizes w n → weight w + 1 ≤ n → iterate w n < n := by
  intro n hreal hn
  apply iterate_lt_of_pow_gt hreal hpow
  have hfac : 1 ≤ 2 ^ w.sum - 3 ^ w.length := by
    have hpos : 0 < 2 ^ w.sum - 3 ^ w.length := Nat.sub_pos_of_lt hpow
    omega
  calc weight w < weight w + 1 := Nat.lt_succ_self _
    _ ≤ n := hn
    _ = 1 * n := (one_mul n).symm
    _ ≤ (2 ^ w.sum - 3 ^ w.length) * n := Nat.mul_le_mul_right n hfac

end FormalDerivativeCollatz
