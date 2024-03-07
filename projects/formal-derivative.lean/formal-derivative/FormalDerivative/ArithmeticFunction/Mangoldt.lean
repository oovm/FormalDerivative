import Mathlib.Data.Nat.Factorization.PrimePow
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

/-- 除数和可以限制到素数幂除数。 -/
theorem sum_divisors_mangoldt_eq_sum_filter {R : Type*} [CommSemiring R]
    (ℓ : ℕ → R) (n : ℕ) :
    ∑ d ∈ n.divisors, generalizedMangoldt ℓ d =
      ∑ d ∈ n.divisors.filter IsPrimePow, generalizedMangoldt ℓ d := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : IsPrimePow d
  · simp [h]
  · simp [h, generalizedMangoldt_eq_zero_of_not_isPrimePow ℓ h]

/-- 互素乘积上广义 Mangoldt 与 `ζ` 的卷积可加。 -/
theorem generalizedMangoldt_convolution_zeta_mul_coprime {R : Type*} [CommSemiring R]
    (ℓ : ℕ → R) (hℓ1 : ℓ 1 = 0)
    (hℓmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → ℓ (a * b) = ℓ a + ℓ b)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    (generalizedMangoldt ℓ * ArithmeticFunction.zeta) (a * b) =
      (generalizedMangoldt ℓ * ArithmeticFunction.zeta) a +
        (generalizedMangoldt ℓ * ArithmeticFunction.zeta) b := by
  classical
  simp only [mangoldt_convolution_zeta_apply]
  simp only [sum_divisors_mangoldt_eq_sum_filter ℓ]
  rw [Nat.mul_divisors_filter_prime_pow hab, Finset.filter_union,
    Finset.sum_union (Nat.disjoint_divisors_filter_isPrimePow hab)]

/-- 在互素乘积上可加的函数，沿有限素数幂乘积展开为逐素因子求和。 -/
theorem finset_prod_additive_on_coprime {A : Type*} [AddCommMonoid A]
    (F : ℕ → A) (h1 : F 1 = 0)
    (hadd : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → F (a * b) = F a + F b)
    (s : Finset ℕ) (e : ℕ → ℕ)
    (hprime : ∀ p ∈ s, p.Prime) (hpos : ∀ p ∈ s, e p ≠ 0) :
    F (∏ p ∈ s, p ^ e p) = ∑ p ∈ s, F (p ^ e p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hpa : a.Prime := hprime a (Finset.mem_insert_self a s)
      have hps : ∀ p ∈ s, p.Prime := fun p hp => hprime p (Finset.mem_insert_of_mem hp)
      have hpe : ∀ p ∈ s, e p ≠ 0 := fun p hp => hpos p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime (a ^ e a) (∏ p ∈ s, p ^ e p) := by
        rw [Nat.coprime_prod_right_iff]
        intro p hp
        have hpp : p.Prime := hps p hp
        have hpne : p ≠ a := fun h => ha (h ▸ hp)
        exact ((Nat.coprime_primes hpa hpp).mpr (Ne.symm hpne)).pow_left (e a) |>.pow_right (e p)
      have ha_ne : a ^ e a ≠ 0 := pow_ne_zero _ hpa.ne_zero
      have hs_ne : (∏ p ∈ s, p ^ e p) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro p hp
        exact pow_ne_zero _ (hps p hp).ne_zero
      rw [hadd _ _ ha_ne hs_ne hcop, ih hps hpe]

/-- 在互素乘积上可加的函数由其在素数幂上的取值决定。 -/
theorem add_on_coprime_eq_sum_prime_pow {A : Type*} [AddCommMonoid A]
    (F : ℕ → A) (h1 : F 1 = 0)
    (hadd : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → F (a * b) = F a + F b)
    (n : ℕ) (hn : n ≠ 0) :
    F n = ∑ p ∈ n.primeFactors, F (p ^ n.factorization p) := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  exact finset_prod_additive_on_coprime F h1 hadd n.primeFactors
    (fun p => n.factorization p)
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors hp) |>.ne')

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

/-- 广义 Mangoldt 与 `ζ` 的卷积还原 `ℓ`：对全部自然数成立。 -/
theorem mangoldt_convolution_zeta {R : Type*} [CommSemiring R]
    (ℓ : ℕ → R) (hℓ0 : ℓ 0 = 0) (hℓ1 : ℓ 1 = 0)
    (hℓmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → ℓ (a * b) = ℓ a + ℓ b)
    (n : ℕ) :
    (generalizedMangoldt ℓ * ArithmeticFunction.zeta) n = ℓ n := by
  by_cases hn : n = 0
  · subst hn
    simp [hℓ0]
  · have hF1 : (generalizedMangoldt ℓ * ArithmeticFunction.zeta) 1 = 0 := by
      rw [mangoldt_convolution_zeta_one ℓ hℓ1 hℓmul, hℓ1]
    have hF : (generalizedMangoldt ℓ * ArithmeticFunction.zeta) n =
        ∑ p ∈ n.primeFactors,
          (generalizedMangoldt ℓ * ArithmeticFunction.zeta) (p ^ n.factorization p) :=
      add_on_coprime_eq_sum_prime_pow _ hF1
        (fun a b ha hb hab =>
          generalizedMangoldt_convolution_zeta_mul_coprime ℓ hℓ1 hℓmul ha hb hab) n hn
    have hG : ℓ n = ∑ p ∈ n.primeFactors, ℓ (p ^ n.factorization p) :=
      add_on_coprime_eq_sum_prime_pow ℓ hℓ1 (fun a b ha hb _ => hℓmul a b ha hb) n hn
    rw [hF, hG]
    apply Finset.sum_congr rfl
    intro p hp
    exact mangoldt_convolution_zeta_prime_pow ℓ hℓ1 hℓmul
      (Nat.prime_of_mem_primeFactors hp)

/-- 广义 Mangoldt 函数的除数和还原 `ℓ`。 -/
theorem sum_divisors_generalizedMangoldt {R : Type*} [CommSemiring R]
    (ℓ : ℕ → R) (hℓ0 : ℓ 0 = 0) (hℓ1 : ℓ 1 = 0)
    (hℓmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → ℓ (a * b) = ℓ a + ℓ b)
    (n : ℕ) :
    ∑ d ∈ n.divisors, generalizedMangoldt ℓ d = ℓ n := by
  rw [← mangoldt_convolution_zeta_apply ℓ n, mangoldt_convolution_zeta ℓ hℓ0 hℓ1 hℓmul n]

end FormalDerivative
