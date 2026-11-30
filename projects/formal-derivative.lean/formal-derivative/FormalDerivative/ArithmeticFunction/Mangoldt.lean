import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring

import FormalDerivative.ArithmeticFunction.ConvolutionDerivation

/-!
# 广义 Mangoldt 函数

在素数幂 `p ^ k`（`k ≥ 1`）取 `ℓ p`，其余正整数取 `0`，得到权 `ℓ` 下的广义
Mangoldt 函数 `Λ_ℓ`。本层处理形式卷积恒等式与有限求和；素数定理与均值估计
属于解析层。

这里采用对所有素因子求和的实现，避免为 `n = p^k` 的唯一素因子单独取代表元。
-/

namespace FormalDerivative

open ArithmeticFunction

/-- 单个素因子上的广义 Mangoldt 项：仅当 `n = p ^ k`（`k > 0`）时取 `ℓ p`。 -/
noncomputable def mangoldtTerm {R : Type*} [AddCommMonoid R] (ℓ : ℕ → R)
    (n p : ℕ) : R := by
  classical
  exact if ∃ k, 0 < k ∧ n = p ^ k then ℓ p else 0

/-- 权 `ℓ` 下的广义 Mangoldt 函数：仅在素数幂处非零。 -/
noncomputable def generalizedMangoldt {R : Type*} [AddCommMonoid R] (ℓ : ℕ → R) :
    ArithmeticFunction R where
  toFun n := ∑ p ∈ n.primeFactors, mangoldtTerm ℓ n p
  map_zero' := by
    classical
    simp

/-- 广义 Mangoldt 函数在每点的展开。 -/
theorem generalizedMangoldt_apply {R : Type*} [AddCommMonoid R] (ℓ : ℕ → R) (n : ℕ) :
    generalizedMangoldt ℓ n = ∑ p ∈ n.primeFactors, mangoldtTerm ℓ n p :=
  rfl

/-- `Λ_ℓ 1 = 0`。 -/
@[simp]
theorem generalizedMangoldt_one {R : Type*} [AddCommMonoid R] (ℓ : ℕ → R) :
    generalizedMangoldt ℓ 1 = 0 := by
  classical
  simp [generalizedMangoldt]

/-- 在素数幂 `p ^ k`（`k > 0`）处，`Λ_ℓ` 取 `ℓ p`。 -/
theorem generalizedMangoldt_prime_pow {R : Type*} [AddCommMonoid R] (ℓ : ℕ → R)
    {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    generalizedMangoldt ℓ (p ^ k) = ℓ p := by
  classical
  rw [generalizedMangoldt_apply, Nat.primeFactors_prime_pow hk hp, Finset.sum_singleton]
  have hex : ∃ j, 0 < j ∧ p ^ k = p ^ j := ⟨k, Nat.pos_of_ne_zero hk, rfl⟩
  simp [mangoldtTerm, hex]

/-- 在素数处，`Λ_ℓ p = ℓ p`。 -/
theorem generalizedMangoldt_prime {R : Type*} [AddCommMonoid R] (ℓ : ℕ → R)
    {p : ℕ} (hp : p.Prime) :
    generalizedMangoldt ℓ p = ℓ p := by
  simpa using generalizedMangoldt_prime_pow ℓ hp (p := p) (k := 1) (by norm_num)

/-- 不是素数幂时，`Λ_ℓ n = 0`。 -/
theorem generalizedMangoldt_eq_zero_of_not_prime_pow {R : Type*} [AddCommMonoid R]
    (ℓ : ℕ → R) {n : ℕ}
    (hn : ¬ ∃ p k, p.Prime ∧ 0 < k ∧ n = p ^ k) :
    generalizedMangoldt ℓ n = 0 := by
  classical
  rw [generalizedMangoldt_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hno : ¬ ∃ k, 0 < k ∧ n = p ^ k := by
    rintro ⟨k, hk, hpk⟩
    exact hn ⟨p, k, hpp, hk, hpk⟩
  simp [mangoldtTerm, hno]

/-- 用 mathlib 的 `IsPrimePow` 表述的非素数幂消失。 -/
theorem generalizedMangoldt_eq_zero_of_not_isPrimePow {R : Type*} [AddCommMonoid R]
    (ℓ : ℕ → R) {n : ℕ} (hn : ¬ IsPrimePow n) :
    generalizedMangoldt ℓ n = 0 := by
  apply generalizedMangoldt_eq_zero_of_not_prime_pow ℓ
  rintro ⟨p, k, hp, hk, hpk⟩
  exact hn ⟨p, k, Nat.prime_iff.mp hp, hk, hpk.symm⟩

/-- 广义 Mangoldt 函数的支撑只含素数幂。 -/
theorem isPrimePow_of_generalizedMangoldt_ne_zero {R : Type*} [AddCommMonoid R]
    (ℓ : ℕ → R) {n : ℕ} (h : generalizedMangoldt ℓ n ≠ 0) :
    IsPrimePow n := by
  by_contra hn
  exact h (generalizedMangoldt_eq_zero_of_not_isPrimePow ℓ hn)

/-- 广义 Mangoldt 与 `ζ` 的卷积展开为除数和。 -/
theorem mangoldt_convolution_zeta_apply {R : Type*} [CommSemiring R]
    (ℓ : ℕ → R) (n : ℕ) :
    (generalizedMangoldt ℓ * ArithmeticFunction.zeta) n =
      ∑ d ∈ n.divisors, generalizedMangoldt ℓ d :=
  ArithmeticFunction.coe_mul_zeta_apply

/-- 完全加性权在素数幂上的取值：`ℓ (p ^ k) = k • ℓ p`。 -/
theorem prime_pow_log {R : Type*} [AddMonoid R] (ℓ : ℕ → R)
    (hℓ1 : ℓ 1 = 0)
    (hℓmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → ℓ (a * b) = ℓ a + ℓ b)
    {p : ℕ} (hp0 : p ≠ 0) (k : ℕ) : ℓ (p ^ k) = k • ℓ p := by
  induction k with
  | zero =>
      simpa using hℓ1
  | succ k ih =>
      rw [pow_succ, hℓmul (p ^ k) p (pow_ne_zero k hp0) hp0, ih, succ_nsmul]

/-- 广义 Mangoldt 与 `ζ` 的卷积在素数幂处还原 `ℓ`。 -/
theorem mangoldt_convolution_zeta_prime_pow {R : Type*} [CommSemiring R]
    (ℓ : ℕ → R) (hℓ1 : ℓ 1 = 0)
    (hℓmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → ℓ (a * b) = ℓ a + ℓ b)
    {p k : ℕ} (hp : p.Prime) :
    (generalizedMangoldt ℓ * ArithmeticFunction.zeta) (p ^ k) = ℓ (p ^ k) := by
  classical
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp,
    Finset.sum_range_succ', pow_zero, generalizedMangoldt_one, add_zero]
  have hterm : ∀ j ∈ Finset.range k, generalizedMangoldt ℓ (p ^ (j + 1)) = ℓ p := by
    intro j _
    exact generalizedMangoldt_prime_pow ℓ hp (Nat.succ_ne_zero j)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]
  rw [prime_pow_log ℓ hℓ1 hℓmul hp.ne_zero k]

/-- 广义 Mangoldt 与 `ζ` 的卷积在 `1` 处还原 `ℓ`。 -/
theorem mangoldt_convolution_zeta_one {R : Type*} [CommSemiring R]
    (ℓ : ℕ → R) (hℓ1 : ℓ 1 = 0)
    (_hℓmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → ℓ (a * b) = ℓ a + ℓ b) :
    (generalizedMangoldt ℓ * ArithmeticFunction.zeta) 1 = ℓ 1 := by
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.divisors_one, Finset.sum_singleton,
    generalizedMangoldt_one, hℓ1]

end FormalDerivative
