import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

import FormalDerivative.ArithmeticFunction.Mangoldt
import FormalDerivative.Foundation.LogMap
import FormalDerivative.Foundation.PrimeMonoid

/-!
# 乘法导数

给定权重函数 `w`，乘法导数取 `D n = n * w n`。它是广义 `ℓ` 的特化：
权重为 `w_p / p` 时先构造有理值 `ℓ`，再讨论 `D` 取整数值的条件。

`D` 与 `ℓ` 的关系是 `D n = n * ℓ n`，`ℓ` 决定 `D`，反向不成立。

定义域取正整数，吸收元 `0` 不在其中。若把乘法加性假设量化到包含 `0` 的
全部自然数，则在可消去加法群中权重被迫全为零；这一边界在本文件中单独陈述。
-/

namespace FormalDerivative

/-- 由权重函数给出的乘法导数候选 `D n = n * w n`。 -/
def multiplicativeDerivative {R : Type*} [Semiring R] (w : ℕ → R) (n : ℕ) : R :=
  (n : R) * w n

/-- 权重在乘法上加性时，乘法导数满足 Leibniz 律。 -/
theorem multiplicativeDerivative_mul {R : Type*} [CommSemiring R] (w : ℕ → R)
    (hw : ∀ a b : ℕ, w (a * b) = w a + w b) (a b : ℕ) :
    multiplicativeDerivative w (a * b) =
      multiplicativeDerivative w a * (b : R) + (a : R) * multiplicativeDerivative w b := by
  unfold multiplicativeDerivative
  rw [hw a b, Nat.cast_mul]
  ring

/-- 若乘法加性假设包含 `0`，则在可消去加法群中全部权重为零。

因此非平凡算术导数不能把对数律量化到整个 `ℕ`，必须把 `0` 排除或单独约定。 -/
theorem weight_additive_zero_forces_trivial {A : Type*} [AddCommGroup A]
    (w : ℕ → A) (hw : ∀ a b : ℕ, w (a * b) = w a + w b) (n : ℕ) : w n = 0 := by
  have h := hw 0 n
  rw [zero_mul] at h
  have h' : w 0 + w n = w 0 + 0 := by simpa using h.symm
  exact add_left_cancel h'

/-- 正整数上的乘法导数 `D n = n * w n`，定义域排除吸收元 `0`。 -/
def multiplicativeDerivativePos {R : Type*} [Semiring R] (w : ℕ → R) (n : NatPos) : R :=
  (n.1 : R) * w n.1

/-- 权重只在正整数乘法上加性时，正整数上的乘法导数满足 Leibniz 律。 -/
theorem multiplicativeDerivativePos_mul {R : Type*} [CommSemiring R] (w : ℕ → R)
    (hw : ∀ a b : NatPos, w (a * b).1 = w a.1 + w b.1) (a b : NatPos) :
    multiplicativeDerivativePos w (a * b) =
      multiplicativeDerivativePos w a * (b.1 : R) +
        (a.1 : R) * multiplicativeDerivativePos w b := by
  unfold multiplicativeDerivativePos
  rw [hw a b]
  have hval : ((a * b).1 : R) = (a.1 : R) * (b.1 : R) := by
    rw [show (a * b).1 = a.1 * b.1 from rfl, Nat.cast_mul]
  rw [hval]
  ring

/-! ### 素数权重 `w_p = 1 / p` 的实例 -/

/-- 素权重对数形式映射：`ℓ n = Σ_p v_p(n) / p`，取值于 `ℚ`。

这是传统算术导数所对应的特化；`ℓ` 在正整数乘法上加性，`0` 不在定义域。 -/
noncomputable def reciprocalLog (n : NatPos) : ℚ :=
  n.1.factorization.sum fun p e => (e : ℚ) / p

/-- 素权重对数形式映射在乘法上加性。 -/
theorem reciprocalLog_mul (a b : NatPos) :
    reciprocalLog (a * b) = reciprocalLog a + reciprocalLog b := by
  unfold reciprocalLog
  rw [show (a * b).1 = a.1 * b.1 from rfl, Nat.factorization_mul a.2 b.2,
    Finsupp.sum_add_index']
  · intro p
    simp
  · intro p e₁ e₂
    push_cast
    ring

/-- 由素权重构造的对数形式映射。 -/
noncomputable def reciprocalLogMap : LogMap NatPos ℚ where
  toFun n := Multiplicative.ofAdd (reciprocalLog n)
  map_one' := by
    change Multiplicative.ofAdd (reciprocalLog 1) = Multiplicative.ofAdd 0
    unfold reciprocalLog
    rw [show (1 : NatPos).1 = 1 from rfl, Nat.factorization_one]
    simp
  map_mul' a b := by
    change Multiplicative.ofAdd (reciprocalLog (a * b)) =
      Multiplicative.ofAdd (reciprocalLog a) * Multiplicative.ofAdd (reciprocalLog b)
    rw [reciprocalLog_mul]
    rfl

/-- 素数权重 `1/p` 下的乘法导数 `D n = n * ℓ n`，取值于 `ℚ`。 -/
noncomputable def arithmeticDerivative (n : NatPos) : ℚ :=
  (n.1 : ℚ) * reciprocalLog n

/-- 素权重乘法导数满足 Leibniz 律。 -/
theorem arithmeticDerivative_mul (a b : NatPos) :
    arithmeticDerivative (a * b) =
      arithmeticDerivative a * (b.1 : ℚ) + (a.1 : ℚ) * arithmeticDerivative b := by
  unfold arithmeticDerivative
  rw [reciprocalLog_mul, show (a * b).1 = a.1 * b.1 from rfl]
  push_cast
  ring

/-- 素数处的取值：`D p = 1`。 -/
theorem arithmeticDerivative_prime (p : ℕ) (hp : p.Prime) :
    arithmeticDerivative ⟨p, hp.ne_zero⟩ = 1 := by
  unfold arithmeticDerivative reciprocalLog
  rw [Nat.Prime.factorization hp]
  rw [Finsupp.sum_single_index (by simp)]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp
  norm_num

/-- 单位处取零：`D 1 = 0`。 -/
@[simp]
theorem arithmeticDerivative_one : arithmeticDerivative (1 : NatPos) = 0 := by
  unfold arithmeticDerivative reciprocalLog
  rw [show ((1 : NatPos) : ℕ) = 1 from rfl, Nat.factorization_one]
  simp

/-- 素数幂处的取值：`D (p ^ (k + 1)) = (k + 1) * p ^ k`。 -/
theorem arithmeticDerivative_prime_pow_succ (p k : ℕ) (hp : p.Prime) :
    arithmeticDerivative ⟨p ^ (k + 1), pow_ne_zero _ hp.ne_zero⟩ =
      (k + 1 : ℚ) * (p : ℚ) ^ k := by
  induction k with
  | zero =>
      simpa using arithmeticDerivative_prime p hp
  | succ k ih =>
      have hmul :
          (⟨p ^ (k + 1), pow_ne_zero _ hp.ne_zero⟩ : NatPos) * ⟨p, hp.ne_zero⟩ =
            ⟨p ^ (k + 1 + 1), pow_ne_zero _ hp.ne_zero⟩ := by
        apply Subtype.ext
        change p ^ (k + 1) * p = p ^ (k + 1 + 1)
        conv_rhs => rw [pow_succ]
      have h := arithmeticDerivative_mul
        (a := (⟨p ^ (k + 1), pow_ne_zero _ hp.ne_zero⟩ : NatPos))
        (b := (⟨p, hp.ne_zero⟩ : NatPos))
      rw [hmul, ih, arithmeticDerivative_prime p hp] at h
      rw [h]
      push_cast
      rw [pow_succ]
      ring

/-- 素数幂处的取值：对 `k > 0`，`D (p ^ k) = k * p ^ (k - 1)`。 -/
theorem arithmeticDerivative_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    arithmeticDerivative ⟨p ^ k, pow_ne_zero _ hp.ne_zero⟩ =
      (k : ℚ) * (p : ℚ) ^ (k - 1) := by
  cases k with
  | zero => omega
  | succ k =>
      simpa [Nat.succ_eq_add_one] using arithmeticDerivative_prime_pow_succ p k hp

/-- 传统算术导数的整数值形式：按素因子逐项写成 `(n / p) * v_p(n)`。 -/
noncomputable def arithmeticDerivativeNat (n : NatPos) : ℕ :=
  n.1.factorization.sum fun p e => (n.1 / p) * e

/-- `arithmeticDerivative` 与整数值逐项表达一致。 -/
theorem arithmeticDerivative_eq_nat (n : NatPos) :
    arithmeticDerivative n = (arithmeticDerivativeNat n : ℚ) := by
  unfold arithmeticDerivative reciprocalLog arithmeticDerivativeNat
  simp only [Finsupp.sum]
  rw [Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  have hp_mem : p ∈ n.1.primeFactors := by
    simpa [Nat.support_factorization] using hp
  obtain ⟨hpp, hdvd, _⟩ := Nat.mem_primeFactors.mp hp_mem
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
  have hdiv : ((n.1 / p : ℕ) : ℚ) = (n.1 : ℚ) / p := Nat.cast_div hdvd hp0
  rw [hdiv]
  field_simp

/-- 素数权重乘法导数取整数值。 -/
theorem arithmeticDerivative_int (n : NatPos) :
    ∃ z : ℤ, arithmeticDerivative n = (z : ℚ) :=
  ⟨(arithmeticDerivativeNat n : ℤ), by
    rw [arithmeticDerivative_eq_nat]
    push_cast
    rfl⟩

/-- 把 `reciprocalLog` 扩充到全部自然数，`0` 处取零。 -/
noncomputable def reciprocalLogNat (n : ℕ) : ℚ :=
  if h : n = 0 then 0 else reciprocalLog ⟨n, h⟩

@[simp]
theorem reciprocalLogNat_zero : reciprocalLogNat 0 = 0 := by
  simp [reciprocalLogNat]

@[simp]
theorem reciprocalLogNat_one : reciprocalLogNat 1 = 0 := by
  unfold reciprocalLogNat
  rw [dif_neg (by norm_num : (1 : ℕ) ≠ 0)]
  unfold reciprocalLog
  rw [show ((⟨1, by norm_num⟩ : NatPos) : ℕ) = 1 from rfl, Nat.factorization_one]
  simp

@[simp]
theorem reciprocalLogNat_apply (n : NatPos) : reciprocalLogNat n.1 = reciprocalLog n := by
  unfold reciprocalLogNat
  rw [dif_neg n.2]

/-- 扩充后的素权重对数在正输入上仍然可加。 -/
theorem reciprocalLogNat_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    reciprocalLogNat (a * b) = reciprocalLogNat a + reciprocalLogNat b := by
  unfold reciprocalLogNat
  rw [dif_neg (Nat.mul_ne_zero ha hb), dif_neg ha, dif_neg hb]
  exact reciprocalLog_mul ⟨a, ha⟩ ⟨b, hb⟩

/-- 算术导数等于 `n` 乘以广义 Mangoldt 的除数和。 -/
theorem arithmeticDerivative_eq_mul_sum_mangoldt (n : NatPos) :
    arithmeticDerivative n =
      (n.1 : ℚ) * ∑ d ∈ n.1.divisors, generalizedMangoldt reciprocalLogNat d := by
  unfold arithmeticDerivative
  congr 1
  rw [← reciprocalLogNat_apply n]
  exact (sum_divisors_generalizedMangoldt reciprocalLogNat reciprocalLogNat_zero
    reciprocalLogNat_one (fun a b ha hb => reciprocalLogNat_mul ha hb) n.1).symm

/-! ## 任意整数素数权重的乘法导数

把素权重 `1/p` 替换为任意整数权重 `w p`，得到整数值乘法导数
`D(n) = Σ_p (n / p) · v_p(n) · w p`。这是条件性 Wronskian 链所需的整数侧输入。
-/

/-- 任意整数素数权重的乘法导数。 -/
noncomputable def weightedArithmeticDerivative (w : ℕ → ℤ) (n : NatPos) : ℤ :=
  ∑ p ∈ n.1.factorization.support, (n.1 / p : ℤ) * (n.1.factorization p : ℤ) * w p

@[simp]
theorem weightedArithmeticDerivative_one (w : ℕ → ℤ) :
    weightedArithmeticDerivative w 1 = 0 := by
  unfold weightedArithmeticDerivative
  rw [show (1 : NatPos).1 = 1 from rfl, Nat.factorization_one]
  simp

/-- 素数处取权重本身。 -/
theorem weightedArithmeticDerivative_prime (w : ℕ → ℤ) {p : ℕ} (hp : p.Prime) :
    weightedArithmeticDerivative w ⟨p, hp.ne_zero⟩ = w p := by
  unfold weightedArithmeticDerivative
  rw [Nat.Prime.factorization hp, Finsupp.support_single_ne_zero p (by norm_num)]
  simp only [Finset.sum_singleton, Finsupp.single_eq_same]
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [show (↑p / ↑p : ℤ) = 1 from Int.ediv_self hp0]
  ring

/-- 素数幂处：`D(p^k) = k · p^(k-1) · w p`。 -/
theorem weightedArithmeticDerivative_prime_pow (w : ℕ → ℤ) {p k : ℕ}
    (hp : p.Prime) (hk : 0 < k) :
    weightedArithmeticDerivative w ⟨p ^ k, pow_ne_zero k hp.ne_zero⟩ =
      (k : ℤ) * (p : ℤ) ^ (k - 1) * w p := by
  unfold weightedArithmeticDerivative
  rw [Nat.Prime.factorization_pow hp, Finsupp.support_single_ne_zero p (by omega)]
  simp only [Finset.sum_singleton, Finsupp.single_eq_same]
  have hpow : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_succ']
  have hpowZ : (↑(p ^ k) : ℤ) = ↑p * ↑(p ^ (k - 1)) := by
    rw [hpow, Nat.cast_mul]
  rw [hpowZ, Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  push_cast
  ring

/-- 权重恒为 `1` 时，整数权重导数就是既有的整数值算术导数。 -/
theorem weightedArithmeticDerivative_one_eq_arithmeticDerivativeNat (n : NatPos) :
    weightedArithmeticDerivative (fun _ => 1) n = (arithmeticDerivativeNat n : ℤ) := by
  unfold weightedArithmeticDerivative arithmeticDerivativeNat
  push_cast
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- 素因子加权重数：`M(n) = Σ_{p | n} v_p(n) · |w p|`。

它只依赖 `n` 的素因子分解与权重绝对值，是把 `|D(n)|` 压到权重规模的规模量。 -/
noncomputable def weightedLogSize (w : ℕ → ℤ) (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (w p).natAbs

/-- `M(1) = 0`。 -/
@[simp]
theorem weightedLogSize_one (w : ℕ → ℤ) : weightedLogSize w 1 = 0 := by
  simp [weightedLogSize]

/-- 素数处 `M(p) = |w p|`。 -/
theorem weightedLogSize_prime (w : ℕ → ℤ) {p : ℕ} (hp : p.Prime) :
    weightedLogSize w p = (w p).natAbs := by
  rw [weightedLogSize, hp.primeFactors]
  simp [hp.factorization_self]

/-- 权重恒为 `1` 时，`M(n)` 就是各素因子重数之和（`Ω(n)` 的可计算形式）。 -/
theorem weightedLogSize_const_one (n : ℕ) :
    weightedLogSize (fun _ => 1) n = ∑ p ∈ n.primeFactors, n.factorization p := by
  simp [weightedLogSize]

/-- 互素时权重规模量可加：`M(ab) = M(a) + M(b)`。 -/
theorem weightedLogSize_mul (w : ℕ → ℤ) {a b : ℕ} (hab : a.Coprime b) :
    weightedLogSize w (a * b) = weightedLogSize w a + weightedLogSize w b := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b = 1 := by simpa using hab
    simp [hb]
  rcases eq_or_ne b 0 with rfl | hb
  · have ha1 : a = 1 := by simpa using hab
    simp [ha1]
  unfold weightedLogSize
  rw [hab.primeFactors_mul, Finset.sum_union hab.disjoint_primeFactors]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.factorization_mul_apply_of_coprime hab]
    have hb0 : b.factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hpb
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact hpp.ne_one (Nat.eq_one_of_dvd_coprimes hab (Nat.dvd_of_mem_primeFactors hp) hpb)
    rw [hb0, add_zero]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.factorization_mul_apply_of_coprime hab]
    have ha0 : a.factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hpa
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact hpp.ne_one (Nat.eq_one_of_dvd_coprimes hab hpa (Nat.dvd_of_mem_primeFactors hp))
    rw [ha0, zero_add]

/-- 乘法导数的绝对值被 `n · M(n)` 控制。 -/
theorem natAbs_weightedArithmeticDerivative_le (w : ℕ → ℤ) (n : NatPos) :
    (weightedArithmeticDerivative w n).natAbs ≤ n.1 * weightedLogSize w n.1 := by
  unfold weightedArithmeticDerivative weightedLogSize
  rw [Nat.support_factorization]
  calc (∑ p ∈ n.1.primeFactors,
        (n.1 / p : ℤ) * (n.1.factorization p : ℤ) * w p).natAbs
      ≤ ∑ p ∈ n.1.primeFactors,
          ((n.1 / p : ℤ) * (n.1.factorization p : ℤ) * w p).natAbs :=
        Int.natAbs_sum_le _ _
    _ = ∑ p ∈ n.1.primeFactors,
          (n.1 / p) * n.1.factorization p * (w p).natAbs := by
        exact Finset.sum_congr rfl (fun p _ => by
          rw [Int.natAbs_mul, Int.natAbs_mul, ← Int.natCast_div,
            Int.natAbs_natCast, Int.natAbs_natCast])
    _ ≤ ∑ p ∈ n.1.primeFactors,
          n.1 * (n.1.factorization p * (w p).natAbs) := by
        exact Finset.sum_le_sum (fun p _ => by
          calc (n.1 / p) * n.1.factorization p * (w p).natAbs
              = (n.1 / p) * (n.1.factorization p * (w p).natAbs) := by ring
            _ ≤ n.1 * (n.1.factorization p * (w p).natAbs) :=
                Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
    _ = n.1 * ∑ p ∈ n.1.primeFactors,
          n.1.factorization p * (w p).natAbs := by
        rw [Finset.mul_sum]

/-- 标准算术导数的规模上界：`d(n) ≤ n · Σ v_p(n)`。 -/
theorem arithmeticDerivativeNat_le_mul_sum_factorization (n : NatPos) :
    arithmeticDerivativeNat n ≤ n.1 * ∑ p ∈ n.1.primeFactors, n.1.factorization p := by
  have h := natAbs_weightedArithmeticDerivative_le (fun _ => 1) n
  rw [weightedArithmeticDerivative_one_eq_arithmeticDerivativeNat, Int.natAbs_natCast,
    weightedLogSize_const_one] at h
  exact h

/-- 局部整除：若 `p ^ e ∣ n`，则 `p ^ (e - 1) ∣ D(n)`。 -/
theorem prime_pow_pred_dvd_weightedArithmeticDerivative (w : ℕ → ℤ) {p : ℕ} (hp : p.Prime)
    {n e : ℕ} (hn : n ≠ 0) (he : 1 ≤ e) (h : p ^ e ∣ n) :
    (p : ℤ) ^ (e - 1) ∣ weightedArithmeticDerivative w ⟨n, hn⟩ := by
  unfold weightedArithmeticDerivative
  apply Finset.dvd_sum
  intro q hq
  have hqprime : q.Prime :=
    Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
  have hq_dvd : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
  have hmain : ((p : ℤ) ^ (e - 1)) ∣ (n / q : ℤ) := by
    by_cases hqp : q = p
    · subst q
      obtain ⟨m, rfl⟩ := h
      have hpow : p ^ e = p * p ^ (e - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel he]
        rw [pow_succ']
      rw [hpow, mul_assoc, Nat.cast_mul,
        Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
      push_cast
      exact dvd_mul_right _ _
    · have hpq_cop : p.Coprime q :=
        (Nat.coprime_primes hp hqprime).mpr (Ne.symm hqp)
      have hcop : (p ^ e).Coprime q := hpq_cop.pow_left e
      have hdiv : p ^ e ∣ n / q := by
        apply hcop.dvd_of_dvd_mul_left
        rwa [Nat.mul_div_cancel' hq_dvd]
      have hdiv' : p ^ (e - 1) ∣ n / q :=
        dvd_trans (pow_dvd_pow p (Nat.pred_le e)) hdiv
      rw [← Nat.cast_pow]
      exact_mod_cast hdiv'
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hmain _) _

/-- `p ^ (e - 1)` 整除 `p ^ e ∣ n` 中的 `n`（整数值形式）。 -/
theorem prime_pow_pred_dvd_natCast {p e n : ℕ} (h : p ^ e ∣ n) (he : 1 ≤ e) :
    (p : ℤ) ^ (e - 1) ∣ (n : ℤ) := by
  have h1 : p ^ (e - 1) ∣ p ^ e := pow_dvd_pow p (Nat.pred_le e)
  have h2 : p ^ (e - 1) ∣ n := dvd_trans h1 h
  rw [← Nat.cast_pow]
  exact_mod_cast h2

/-- 局部整除：若 `p ^ e` 整除 `a`，则 `p ^ (e - 1)` 整除 Wronskian `a·D(b) − b·D(a)`。 -/
theorem prime_pow_pred_dvd_wronskian_left (w : ℕ → ℤ) {a b : NatPos} {p e : ℕ}
    (hp : p.Prime) (he : 1 ≤ e) (hpa : p ^ e ∣ a.1) :
    (p : ℤ) ^ (e - 1) ∣
      (a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a := by
  have hDa := prime_pow_pred_dvd_weightedArithmeticDerivative w hp a.2 he hpa
  have hpa' : (p : ℤ) ^ (e - 1) ∣ (a.1 : ℤ) := prime_pow_pred_dvd_natCast hpa he
  exact dvd_sub (dvd_mul_of_dvd_left hpa' _) (dvd_mul_of_dvd_right hDa _)

/-- 局部整除：若 `p ^ e` 整除 `b`，则它同样整除 Wronskian。 -/
theorem prime_pow_pred_dvd_wronskian_right (w : ℕ → ℤ) {a b : NatPos} {p e : ℕ}
    (hp : p.Prime) (he : 1 ≤ e) (hpb : p ^ e ∣ b.1) :
    (p : ℤ) ^ (e - 1) ∣
      (a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a := by
  have hDb := prime_pow_pred_dvd_weightedArithmeticDerivative w hp b.2 he hpb
  have hpb' : (p : ℤ) ^ (e - 1) ∣ (b.1 : ℤ) := prime_pow_pred_dvd_natCast hpb he
  exact dvd_sub (dvd_mul_of_dvd_right hDb _) (dvd_mul_of_dvd_left hpb' _)

/-- 局部整除：若 `p ^ e` 整除 `c = a + b` 且一阶配平成立，则它整除 Wronskian。 -/
theorem prime_pow_pred_dvd_wronskian_add (w : ℕ → ℤ) {a b c : NatPos}
    (hc : c.1 = a.1 + b.1)
    (hbal : weightedArithmeticDerivative w c =
      weightedArithmeticDerivative w a + weightedArithmeticDerivative w b)
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hpc : p ^ e ∣ c.1) :
    (p : ℤ) ^ (e - 1) ∣
      (a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a := by
  have hDc := prime_pow_pred_dvd_weightedArithmeticDerivative w hp c.2 he hpc
  have hpc' : (p : ℤ) ^ (e - 1) ∣ (c.1 : ℤ) := prime_pow_pred_dvd_natCast hpc he
  have hW : (a.1 : ℤ) * weightedArithmeticDerivative w b -
      (b.1 : ℤ) * weightedArithmeticDerivative w a =
      (c.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w c := by
    rw [hc, hbal]
    push_cast
    ring
  rw [hW]
  exact dvd_sub (dvd_mul_of_dvd_left hpc' _) (dvd_mul_of_dvd_right hDc _)

/-- 对 `c = a + b` 的每个素因子合并后的局部整除：指数取三者重数之和减一。 -/
theorem prime_pow_pred_dvd_wronskian_abc (w : ℕ → ℤ) {a b c : NatPos}
    (hab : a.1.Coprime b.1) (hbc : b.1.Coprime c.1) (hc : c.1 = a.1 + b.1)
    (hbal : weightedArithmeticDerivative w c =
      weightedArithmeticDerivative w a + weightedArithmeticDerivative w b) (p : ℕ) :
    (p : ℤ) ^ (a.1.factorization p + b.1.factorization p + c.1.factorization p - 1) ∣
      (a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a := by
  by_cases hpp : p.Prime
  · have hac : a.1.Coprime c.1 := by
      rw [hc, Nat.add_comm a.1 b.1]
      exact (Nat.coprime_add_self_right (m := a.1) (n := b.1)).mpr hab
    have hpa : p ^ a.1.factorization p ∣ a.1 :=
      (hpp.pow_dvd_iff_le_factorization a.2).mpr le_rfl
    have hpb : p ^ b.1.factorization p ∣ b.1 :=
      (hpp.pow_dvd_iff_le_factorization b.2).mpr le_rfl
    have hpc : p ^ c.1.factorization p ∣ c.1 :=
      (hpp.pow_dvd_iff_le_factorization c.2).mpr le_rfl
    rcases Nat.eq_zero_or_pos (a.1.factorization p) with hea | hea
    · rcases Nat.eq_zero_or_pos (b.1.factorization p) with heb | heb
      · rcases Nat.eq_zero_or_pos (c.1.factorization p) with hec | hec
        · simp [hea, heb, hec]
        · rw [hea, heb]
          have h := prime_pow_pred_dvd_wronskian_add w hc hbal hpp hec hpc
          simpa using h
      · rw [hea]
        have hec0 : c.1.factorization p = 0 := by
          apply Nat.factorization_eq_zero_of_not_dvd
          intro hpc_dvd
          have hpb_dvd : p ∣ b.1 := Nat.dvd_of_factorization_pos (by omega)
          exact hpp.ne_one (Nat.eq_one_of_dvd_coprimes hbc hpb_dvd hpc_dvd)
        rw [hec0]
        have h := prime_pow_pred_dvd_wronskian_right (a := a) (b := b) w hpp heb hpb
        simpa using h
    · have heb0 : b.1.factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hpb_dvd
        have hpa_dvd : p ∣ a.1 := Nat.dvd_of_factorization_pos (by omega)
        exact hpp.ne_one (Nat.eq_one_of_dvd_coprimes hab hpa_dvd hpb_dvd)
      have hec0 : c.1.factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hpc_dvd
        have hpa_dvd : p ∣ a.1 := Nat.dvd_of_factorization_pos (by omega)
        exact hpp.ne_one (Nat.eq_one_of_dvd_coprimes hac hpa_dvd hpc_dvd)
      rw [heb0, hec0]
      have h := prime_pow_pred_dvd_wronskian_left (a := a) (b := b) w hpp hea hpa
      simpa using h
  · have ha0 : a.1.factorization p = 0 := Nat.factorization_eq_zero_of_not_prime a.1 hpp
    have hb0 : b.1.factorization p = 0 := Nat.factorization_eq_zero_of_not_prime b.1 hpp
    have hc0 : c.1.factorization p = 0 := Nat.factorization_eq_zero_of_not_prime c.1 hpp
    simp [ha0, hb0, hc0]

/-! ### Wronskian 的非零下界与权重上界

局部整除给出的是“整除”，要转成定量不等式，还需要两件独立事实：
非零整数被正整数整除时，商至少为一；以及 Wronskian 的绝对值不超过
两项权重项的绝对值之和。
-/

/-- 若正整数 `m` 整除非零整数 `z`，则 `m ≤ |z|`。 -/
theorem natCast_dvd_le_natAbs {m : ℕ} {z : ℤ} (h : (m : ℤ) ∣ z) (hz : z ≠ 0) :
    m ≤ z.natAbs := by
  rcases h with ⟨k, hk⟩
  have hk0 : k ≠ 0 := by
    intro hkz
    exact hz (by rw [hk, hkz, mul_zero])
  calc m = m * 1 := (mul_one m).symm
    _ ≤ m * k.natAbs := Nat.mul_le_mul_left m (Int.natAbs_pos.mpr hk0)
    _ = z.natAbs := by rw [hk, Int.natAbs_mul, Int.natAbs_natCast]

/-- Wronskian 的绝对值被两项“数 × 权重导数绝对值”之和控制。 -/
theorem wronskian_natAbs_le (w : ℕ → ℤ) (a b : NatPos) :
    ((a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a).natAbs ≤
      a.1 * (weightedArithmeticDerivative w b).natAbs +
        b.1 * (weightedArithmeticDerivative w a).natAbs := by
  calc ((a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a).natAbs
      ≤ ((a.1 : ℤ) * weightedArithmeticDerivative w b).natAbs +
          ((b.1 : ℤ) * weightedArithmeticDerivative w a).natAbs := Int.natAbs_sub_le _ _
    _ = a.1 * (weightedArithmeticDerivative w b).natAbs +
          b.1 * (weightedArithmeticDerivative w a).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]

open UniqueFactorizationMonoid in
/-- 根基乘以各素因子的“重数减一”次幂，还原原数。 -/
theorem nat_radical_mul_prod_factorization (n : ℕ) (hn : n ≠ 0) :
    radical n * (∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)) = n := by
  rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_mul_distrib]
  trans ∏ p ∈ n.primeFactors, p ^ n.factorization p
  · exact Finset.prod_congr rfl (fun p hp => by
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpos : 0 < n.factorization p :=
        hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
      rw [← pow_succ']
      congr 1
      omega)
  · have h := Nat.prod_factorization_pow_eq_self hn
    rwa [Finsupp.prod, Nat.support_factorization] at h

open UniqueFactorizationMonoid in
/-- 自然数除以其根基等于各素因子的“重数减一”次幂之积。 -/
theorem nat_div_radical_eq_prod_factorization (n : ℕ) (hn : n ≠ 0) :
    n / radical n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) := by
  calc n / radical n
      = (radical n * ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)) /
          radical n := by rw [nat_radical_mul_prod_factorization n hn]
    _ = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) :=
        Nat.mul_div_cancel_left _ (Nat.radical_pos n)

open UniqueFactorizationMonoid in
/-- 乘积形式的局部整除合并：`abc / rad(abc)` 整除整数 Wronskian。

前提与逐素数版本一致：`a, b, c` 两两互素、`c = a + b` 且一阶配平。
证明把 `abc / rad(abc)` 展开为各素因子“重数减一”次幂之积，
再用两两互素的素幂乘积整除引理合并 `prime_pow_pred_dvd_wronskian_abc`。 -/
theorem abc_div_radical_dvd_wronskian (w : ℕ → ℤ) {a b c : NatPos}
    (hab : a.1.Coprime b.1) (hbc : b.1.Coprime c.1) (hc : c.1 = a.1 + b.1)
    (hbal : weightedArithmeticDerivative w c =
      weightedArithmeticDerivative w a + weightedArithmeticDerivative w b) :
    (((a.1 * b.1 * c.1) / radical (a.1 * b.1 * c.1) : ℕ) : ℤ) ∣
      (a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a := by
  set n : ℕ := a.1 * b.1 * c.1
  have hn : n ≠ 0 := by
    rw [show n = a.1 * b.1 * c.1 from rfl]
    exact mul_ne_zero (mul_ne_zero a.2 b.2) c.2
  rw [nat_div_radical_eq_prod_factorization n hn]
  have hfac : ∀ p, n.factorization p =
      a.1.factorization p + b.1.factorization p + c.1.factorization p := by
    intro p
    have h1 : n.factorization p = (a.1 * b.1).factorization p + c.1.factorization p := by
      rw [show n = (a.1 * b.1) * c.1 from rfl,
        Nat.factorization_mul (mul_ne_zero a.2 b.2) c.2]
      simp
    rw [h1, Nat.factorization_mul a.2 b.2]
    simp
  push_cast
  have hprod : (∏ p ∈ n.primeFactors, ((p : ℕ) : ℤ) ^ (n.factorization p - 1)) =
      ∏ p ∈ n.primeFactors,
        ((p : ℕ) : ℤ) ^ (a.1.factorization p + b.1.factorization p +
          c.1.factorization p - 1) :=
    Finset.prod_congr rfl (fun p _ => by rw [hfac p])
  rw [hprod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hpq
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hpp hqp).mpr hpq
    exact hcop.isCoprime.pow
  · intro p hp
    exact prime_pow_pred_dvd_wronskian_abc w hab hbc hc hbal p

open UniqueFactorizationMonoid in
/-- `W ≠ 0` 时，`abc / rad(abc)` 被 Wronskian 的绝对值控制。

这是把乘积形式整除与非零下界 `natCast_dvd_le_natAbs` 直接相接。 -/
theorem abc_div_radical_le_wronskian_natAbs (w : ℕ → ℤ) {a b c : NatPos}
    (hab : a.1.Coprime b.1) (hbc : b.1.Coprime c.1) (hc : c.1 = a.1 + b.1)
    (hbal : weightedArithmeticDerivative w c =
      weightedArithmeticDerivative w a + weightedArithmeticDerivative w b)
    (hW : (a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a ≠ 0) :
    (a.1 * b.1 * c.1) / radical (a.1 * b.1 * c.1) ≤
      ((a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a).natAbs :=
  natCast_dvd_le_natAbs (abc_div_radical_dvd_wronskian w hab hbc hc hbal) hW

open UniqueFactorizationMonoid in
/-- `W ≠ 0` 时的条件性定量链：`abc / rad(abc) ≤ a·|D(b)| + b·|D(a)|`。

上界侧完全由权重项给出，不含未说明的常数；下一步只需把 `|D(n)|` 压到权重规模。 -/
theorem abc_div_radical_le_weighted_bound (w : ℕ → ℤ) {a b c : NatPos}
    (hab : a.1.Coprime b.1) (hbc : b.1.Coprime c.1) (hc : c.1 = a.1 + b.1)
    (hbal : weightedArithmeticDerivative w c =
      weightedArithmeticDerivative w a + weightedArithmeticDerivative w b)
    (hW : (a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a ≠ 0) :
    (a.1 * b.1 * c.1) / radical (a.1 * b.1 * c.1) ≤
      a.1 * (weightedArithmeticDerivative w b).natAbs +
        b.1 * (weightedArithmeticDerivative w a).natAbs :=
  le_trans (abc_div_radical_le_wronskian_natAbs w hab hbc hc hbal hW)
    (wronskian_natAbs_le w a b)

open UniqueFactorizationMonoid in
/-- 条件性 Mason–Stothers 型不等式：`c ≤ rad(abc) · (M(a) + M(b))`。

前提是两两互素、`c = a + b`、一阶配平以及 `W ≠ 0`。结论不含未说明常数，
不等式右端只由根基与两个权重规模量构成；`M` 为 `weightedLogSize`。 -/
theorem abc_le_radical_mul_weightedLogSize (w : ℕ → ℤ) {a b c : NatPos}
    (hab : a.1.Coprime b.1) (hbc : b.1.Coprime c.1) (hc : c.1 = a.1 + b.1)
    (hbal : weightedArithmeticDerivative w c =
      weightedArithmeticDerivative w a + weightedArithmeticDerivative w b)
    (hW : (a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a ≠ 0) :
    c.1 ≤ radical (a.1 * b.1 * c.1) *
      (weightedLogSize w a.1 + weightedLogSize w b.1) := by
  have hchain := abc_div_radical_le_weighted_bound w hab hbc hc hbal hW
  have hb := natAbs_weightedArithmeticDerivative_le w b
  have ha := natAbs_weightedArithmeticDerivative_le w a
  have h2 : (a.1 * b.1 * c.1) / radical (a.1 * b.1 * c.1) ≤
      a.1 * (b.1 * weightedLogSize w b.1) +
        b.1 * (a.1 * weightedLogSize w a.1) :=
    calc (a.1 * b.1 * c.1) / radical (a.1 * b.1 * c.1)
        ≤ a.1 * (weightedArithmeticDerivative w b).natAbs +
            b.1 * (weightedArithmeticDerivative w a).natAbs := hchain
      _ ≤ a.1 * (b.1 * weightedLogSize w b.1) +
            b.1 * (a.1 * weightedLogSize w a.1) :=
          add_le_add (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul_left _ ha)
  have h3 : (a.1 * b.1 * c.1) / radical (a.1 * b.1 * c.1) ≤
      a.1 * b.1 * (weightedLogSize w a.1 + weightedLogSize w b.1) := by
    calc (a.1 * b.1 * c.1) / radical (a.1 * b.1 * c.1)
        ≤ a.1 * (b.1 * weightedLogSize w b.1) +
            b.1 * (a.1 * weightedLogSize w a.1) := h2
      _ = a.1 * b.1 * (weightedLogSize w a.1 + weightedLogSize w b.1) := by
          ring
  have hrad_dvd : radical (a.1 * b.1 * c.1) ∣ a.1 * b.1 * c.1 := radical_dvd_self
  have hmul : a.1 * b.1 * c.1 =
      radical (a.1 * b.1 * c.1) *
        ((a.1 * b.1 * c.1) / radical (a.1 * b.1 * c.1)) :=
    (Nat.mul_div_cancel' hrad_dvd).symm
  have h4 : a.1 * b.1 * c.1 ≤
      radical (a.1 * b.1 * c.1) *
        (a.1 * b.1 * (weightedLogSize w a.1 + weightedLogSize w b.1)) := by
    nth_rw 1 [hmul]
    exact Nat.mul_le_mul_left _ h3
  have h5 : a.1 * b.1 * c.1 ≤
      a.1 * b.1 *
        (radical (a.1 * b.1 * c.1) *
          (weightedLogSize w a.1 + weightedLogSize w b.1)) := by
    calc a.1 * b.1 * c.1
        ≤ radical (a.1 * b.1 * c.1) *
            (a.1 * b.1 * (weightedLogSize w a.1 + weightedLogSize w b.1)) := h4
      _ = a.1 * b.1 *
            (radical (a.1 * b.1 * c.1) *
              (weightedLogSize w a.1 + weightedLogSize w b.1)) := by
          ring
  exact Nat.le_of_mul_le_mul_left h5 (Nat.mul_pos a.2.bot_lt b.2.bot_lt)

open UniqueFactorizationMonoid in
/-- 最终不等式的乘积形式：`c ≤ rad(abc) · M(ab)`。

由互素时 `M(ab) = M(a) + M(b)` 把 §11.15 的结论重写成只看 `a` 与 `b`
的乘积规模，形状更接近 Mason–Stothers 的“`rad` 与 `c` 比较”。 -/
theorem abc_le_radical_mul_weightedLogSize_mul (w : ℕ → ℤ) {a b c : NatPos}
    (hab : a.1.Coprime b.1) (hbc : b.1.Coprime c.1) (hc : c.1 = a.1 + b.1)
    (hbal : weightedArithmeticDerivative w c =
      weightedArithmeticDerivative w a + weightedArithmeticDerivative w b)
    (hW : (a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a ≠ 0) :
    c.1 ≤ radical (a.1 * b.1 * c.1) * weightedLogSize w (a.1 * b.1) := by
  rw [weightedLogSize_mul w hab]
  exact abc_le_radical_mul_weightedLogSize w hab hbc hc hbal hW

open UniqueFactorizationMonoid in
/-- 标准权重下的条件性 abc 型不等式：`c ≤ rad(abc) · (Σ v_p(a) + Σ v_p(b))`。

权重恒为 `1` 时，加权乘法导数就是标准整数值算术导数
（`weightedArithmeticDerivative_one_eq_arithmeticDerivativeNat`），
因此这是 §11.15 结论在经典算术导数上的显式形式。 -/
theorem abc_le_radical_mul_sum_factorization {a b c : NatPos}
    (hab : a.1.Coprime b.1) (hbc : b.1.Coprime c.1) (hc : c.1 = a.1 + b.1)
    (hbal : weightedArithmeticDerivative (fun _ => 1) c =
      weightedArithmeticDerivative (fun _ => 1) a +
        weightedArithmeticDerivative (fun _ => 1) b)
    (hW : (a.1 : ℤ) * weightedArithmeticDerivative (fun _ => 1) b -
        (b.1 : ℤ) * weightedArithmeticDerivative (fun _ => 1) a ≠ 0) :
    c.1 ≤ radical (a.1 * b.1 * c.1) *
      (∑ p ∈ a.1.primeFactors, a.1.factorization p +
        ∑ p ∈ b.1.primeFactors, b.1.factorization p) := by
  have h := abc_le_radical_mul_weightedLogSize (w := fun _ => 1)
    hab hbc hc hbal hW
  simpa [weightedLogSize_const_one] using h

end FormalDerivative
