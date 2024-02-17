import Mathlib.Data.Nat.Choose.Factorization

import FormalDerivative

/-!
# 阶乘重数

Legendre 公式给出阶乘的素数赋值，进而给出十进制尾零数：
尾零数等于 `min (v₂, v₅)`。本文件给出 Legendre 公式的桥接、`100!` 的两个赋值，
以及 `10^24 ∣ 100!` 而 `10^25 ∤ 100!` 的形式化结论。
-/

namespace FormalDerivativeElementary

/-- Legendre 公式：`v_p(n!) = Σ_{i=1}^{b-1} n / p^i`，只要 `log_p n < b`。 -/
theorem legendre (p n b : ℕ) (hp : p.Prime) (hb : Nat.log p n < b) :
    (Nat.factorial n).factorization p = ∑ i ∈ Finset.Ico 1 b, n / p ^ i :=
  Nat.factorization_factorial hp hb

/-- `100!` 中 `5` 的赋值是 `24`。 -/
theorem v5_factorial_100 : (Nat.factorial 100).factorization 5 = 24 := by
  rw [legendre 5 100 3 (by decide) (by decide)]
  decide

/-- `100!` 中 `2` 的赋值是 `97`。 -/
theorem v2_factorial_100 : (Nat.factorial 100).factorization 2 = 97 := by
  rw [legendre 2 100 7 (by decide) (by decide)]
  decide

/-- 十进制尾零数等于 `v₂` 与 `v₅` 的较小值；`100!` 处为 `24`。 -/
theorem min_v2_v5_factorial_100 :
    min ((Nat.factorial 100).factorization 2) ((Nat.factorial 100).factorization 5) = 24 := by
  rw [v2_factorial_100, v5_factorial_100]
  norm_num

/-- `10^k ∣ n` 等价于 `2^k ∣ n` 且 `5^k ∣ n`。 -/
theorem ten_pow_dvd_iff {n k : ℕ} : 10 ^ k ∣ n ↔ 2 ^ k ∣ n ∧ 5 ^ k ∣ n := by
  constructor
  · intro h
    constructor
    · refine dvd_trans ?_ h
      rw [show (10 : ℕ) ^ k = 2 ^ k * 5 ^ k by rw [show (10 : ℕ) = 2 * 5 from rfl, mul_pow]]
      exact dvd_mul_right _ _
    · refine dvd_trans ?_ h
      rw [show (10 : ℕ) ^ k = 2 ^ k * 5 ^ k by rw [show (10 : ℕ) = 2 * 5 from rfl, mul_pow]]
      exact dvd_mul_left _ _
  · rintro ⟨h2, h5⟩
    have hcop : Nat.Coprime (2 ^ k) (5 ^ k) :=
      Nat.Coprime.pow (m := k) (n := k) (by decide : Nat.Coprime 2 5)
    have h := hcop.mul_dvd_of_dvd_of_dvd h2 h5
    rwa [← mul_pow, show (2 * 5 : ℕ) = 10 from rfl] at h

/-- 辅助：素数幂整除阶乘可由赋值不等式得到。 -/
private theorem prime_pow_dvd_factorial {p k n : ℕ} (hp : p.Prime)
    (h : k ≤ (Nat.factorial n).factorization p) : p ^ k ∣ Nat.factorial n := by
  exact (Nat.factorization_le_iff_dvd (pow_ne_zero k hp.ne_zero)
    (Nat.factorial_ne_zero n)).mp (by
    intro q
    rw [hp.factorization_pow]
    by_cases hq : q = p
    · subst hq
      rw [Finsupp.single_eq_same]
      exact h
    · rw [Finsupp.single_eq_of_ne' (Ne.symm hq)]
      exact Nat.zero_le _)

/-- `10^24` 整除 `100!`：`v₂ = 97` 与 `v₅ = 24` 都足够。 -/
theorem ten_pow_24_dvd_factorial_100 : 10 ^ 24 ∣ Nat.factorial 100 := by
  rw [ten_pow_dvd_iff]
  constructor
  · exact prime_pow_dvd_factorial Nat.prime_two (by rw [v2_factorial_100]; norm_num)
  · exact prime_pow_dvd_factorial Nat.prime_five (by rw [v5_factorial_100])

/-- `10^25` 不整除 `100!`：`v₅ = 24 < 25`。 -/
theorem ten_pow_25_not_dvd_factorial_100 : ¬ 10 ^ 25 ∣ Nat.factorial 100 := by
  rw [ten_pow_dvd_iff]
  rintro ⟨_, h5⟩
  have hle : (5 ^ 25).factorization ≤ (Nat.factorial 100).factorization :=
    (Nat.factorization_le_iff_dvd (pow_ne_zero 25 (by norm_num : (5 : ℕ) ≠ 0))
      (Nat.factorial_ne_zero 100)).mpr h5
  have h := hle 5
  rw [Nat.prime_five.factorization_pow, Finsupp.single_eq_same, v5_factorial_100] at h
  norm_num at h

end FormalDerivativeElementary
