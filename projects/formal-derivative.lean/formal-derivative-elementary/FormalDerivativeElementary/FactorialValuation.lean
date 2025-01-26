import FormalDerivativeElementary.EulerMultiplicity

/-!
# 阶乘重数

在正整数乘法上展开任意对数权重对阶乘的读数。取 Euler 导子的单素数坐标，
按所含素数幂重排有限和，得到 Legendre 公式和 `100!` 的尾零数。
-/

namespace FormalDerivativeElementary

open FormalDerivative

/-- 加法只在权重值域使用：任意乘法对数在阶乘上的值是逐因子的权重和。 -/
theorem log_factorial {A : Type*} [AddCommMonoid A] (ℓ : LogMap NatPos A) (n : ℕ) :
    Multiplicative.toAdd (ℓ ⟨n.factorial, n.factorial_ne_zero⟩) =
      ∑ j ∈ Finset.range n, Multiplicative.toAdd (ℓ ⟨j + 1, Nat.succ_ne_zero j⟩) := by
  induction n with
  | zero => change Multiplicative.toAdd (ℓ 1) = _; simp
  | succ n ih =>
    have h : (⟨(n+1).factorial, (n+1).factorial_ne_zero⟩ : NatPos) =
        ⟨n+1, Nat.succ_ne_zero n⟩ * ⟨n.factorial, n.factorial_ne_zero⟩ :=
      Subtype.ext (Nat.factorial_succ n)
    rw [h, LogMap.map_mul_add, ih, Finset.sum_range_succ, add_comm]

/-- 先读出阶乘基向量的导数系数，再按素数幂计数。计数输入只是单个因子的赋值
与 `1,…,n` 中一个整数的倍数个数。 -/
theorem eulerMultiplicity_factorial (p n b : ℕ) (hp : p.Prime) (hb : Nat.log p n < b) :
    eulerMultiplicity p ⟨n.factorial, n.factorial_ne_zero⟩ =
      ∑ i ∈ Finset.Ico 1 b, n / p ^ i := by
  rw [eulerMultiplicity_eq_log, log_factorial]
  calc
    _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.Ico 1 b,
          (if p ^ i ∣ j+1 then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro j hj
      change (j+1).factorization p = _
      rw [Finset.sum_boole]
      exact Nat.factorization_eq_card_pow_dvd_of_lt hp (Nat.succ_pos j)
        (lt_of_le_of_lt (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
          (Nat.lt_pow_of_log_lt hp.one_lt hb))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_boole, Nat.card_multiples, Nat.cast_id]

/-- Legendre 公式：`v_p(n!) = Σ_{i=1}^{b-1} n / p^i`，只要 `log_p n < b`。 -/
theorem legendre (p n b : ℕ) (hp : p.Prime) (hb : Nat.log p n < b) :
    (Nat.factorial n).factorization p = ∑ i ∈ Finset.Ico 1 b, n / p ^ i := by
  change Multiplicative.toAdd (valuationLog p ⟨n.factorial, n.factorial_ne_zero⟩) = _
  rw [← eulerMultiplicity_eq_log]
  exact eulerMultiplicity_factorial p n b hp hb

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
