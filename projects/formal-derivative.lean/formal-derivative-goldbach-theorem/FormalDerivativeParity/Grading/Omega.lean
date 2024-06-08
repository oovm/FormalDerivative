import Mathlib.Data.Nat.Factorization.Basic

import FormalDerivative.Algebra.MonoidAlgebra
import FormalDerivative.Instances.PrimeCount
import FormalDerivativeParity.Grading.Graded

/-!
# 因子次数分级

`Ω` 按重数统计素因子个数，是每个素数权重都为 `1` 的广义对数。
它满足 `Ω (a * b) = Ω a + Ω b`，因此可以在乘法符号上给出 Euler 导子
`E [n] = Ω n • [n]`。

`Ω` 只读取乘法分解，对表面加法没有加性：`Ω` 看见因子怎样组合，
但看不见两个数相差多少、和是多少。本包用它给配对分级，
再由 `(1, 1)` 次读出素数对。
-/

namespace FormalDerivativeParity

open FormalDerivative

/-- 按重数计的素因子个数 `Ω`。 -/
def omega (n : ℕ) : ℕ := FormalDerivative.primeCount n

/-- `Ω` 的定义展开：全体素因子指数之和。 -/
theorem omega_def (n : ℕ) : omega n = n.factorization.sum fun _ e => e := rfl

@[simp]
theorem omega_zero : omega 0 = 0 := by
  simp [omega, FormalDerivative.primeCount, Nat.factorization_zero]

@[simp]
theorem omega_one : omega 1 = 0 := by
  simp [omega, FormalDerivative.primeCount, Nat.factorization_one]

/-- `Ω` 在正整数乘法上是加性的。 -/
theorem omega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    omega (a * b) = omega a + omega b := by
  exact FormalDerivative.primeCount_mul ⟨a, ha⟩ ⟨b, hb⟩

/-- 幂的 `Ω` 等于指数乘以底数的 `Ω`。 -/
theorem omega_pow {a : ℕ} (ha : a ≠ 0) (k : ℕ) : omega (a ^ k) = k * omega a := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, omega_mul (pow_ne_zero k ha) ha, ih]
      ring

/-- 素数恰好是次数 `1` 的数。 -/
theorem omega_prime {p : ℕ} (hp : p.Prime) : omega p = 1 := by
  unfold omega FormalDerivative.primeCount
  rw [hp.factorization]
  simp

/-- 素数幂的次数就是指数。 -/
theorem omega_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    omega (p ^ k) = k := by
  rw [omega_pow hp.ne_zero, omega_prime hp, mul_one]

theorem omega_four : omega 4 = 2 := by
  have h : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h]
  exact omega_prime_pow (by decide : Nat.Prime 2) (by norm_num)

theorem omega_nine : omega 9 = 2 := by
  have h : (9 : ℕ) = 3 ^ 2 := by norm_num
  rw [h]
  exact omega_prime_pow (by decide : Nat.Prime 3) (by norm_num)

/-- `Ω n = 0` 当且仅当 `n` 是乘法单位，前提是 `n` 非零。 -/
theorem omega_eq_zero_iff {n : ℕ} (hn : n ≠ 0) : omega n = 0 ↔ n = 1 := by
  constructor
  · intro h
    by_contra hn1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
    set q := n / p with hq
    have hq0 : q ≠ 0 := by
      intro hq0
      apply hn
      rw [← Nat.mul_div_cancel' hpdvd, ← hq, hq0, mul_zero]
    have hn_eq : n = p * q := by
      rw [hq]
      exact (Nat.mul_div_cancel' hpdvd).symm
    have hmul : omega n = 1 + omega q := by
      rw [hn_eq, omega_mul hp.ne_zero hq0, omega_prime hp]
    omega
  · intro h
    subst h
    exact omega_one

/-- `Ω n = 1` 当且仅当 `n` 是素数。 -/
@[simp]
theorem omega_eq_one_iff {n : ℕ} : omega n = 1 ↔ n.Prime := by
  constructor
  · intro h
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at h
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at h
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
    set q := n / p with hq
    have hq0 : q ≠ 0 := by
      intro hq0
      apply hn0
      rw [← Nat.mul_div_cancel' hpdvd, ← hq, hq0, mul_zero]
    have hn_eq : n = p * q := by
      rw [hq]
      exact (Nat.mul_div_cancel' hpdvd).symm
    have hmul : omega n = 1 + omega q := by
      rw [hn_eq, omega_mul hp.ne_zero hq0, omega_prime hp]
    have hqzero : omega q = 0 := by omega
    have hq1 : q = 1 := (omega_eq_zero_iff hq0).mp hqzero
    have hn_p : n = p := by
      rw [hn_eq, hq1, mul_one]
    rw [hn_p]
    exact hp
  · intro hp
    exact omega_prime hp

/-- `Ω` 对表面加法没有加性：`Ω (3 + 5) = 3`，而 `Ω 3 + Ω 5 = 2`。 -/
theorem omega_not_additive : ¬ ∀ a b : ℕ, omega (a + b) = omega a + omega b := by
  intro h
  have h35 : omega 8 = omega 3 + omega 5 := h 3 5
  have h8 : omega 8 = 3 := by
    have hpow : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [hpow, omega_pow (by decide : (2 : ℕ) ≠ 0),
      omega_prime (by decide : Nat.Prime 2)]
  rw [h8, omega_prime (by decide : Nat.Prime 3),
    omega_prime (by decide : Nat.Prime 5)] at h35
  norm_num at h35

/-- 正整数非零乘法幺半群上的因子分级。 -/
def natGrading : FactorGrading NatPos where
  grade n := omega n.1
  grade_one := by
    change omega 1 = 0
    simp
  grade_mul a b := by
    change omega (a.1 * b.1) = omega a.1 + omega b.1
    exact omega_mul a.2 b.2

section Euler

variable (R : Type*) [CommSemiring R]

/-- 按因子次数分级的 Euler 导子：`E [n] = Ω n • [n]`。 -/
noncomputable def eulerOmega : WeightedEnd R NatPos :=
  weightedDerivation fun n : NatPos => (omega n.1 : R)

/-- `Ω` 作为权取值于系数环时在乘法上仍然加性。 -/
theorem eulerOmegaWeight_add (a b : NatPos) :
    (omega (a * b).1 : R) = (omega a.1 : R) + (omega b.1 : R) := by
  rw [show (a * b).1 = a.1 * b.1 from rfl, omega_mul a.2 b.2]
  push_cast
  rfl

/-- Euler 导子满足 Leibniz 律。 -/
theorem eulerOmega_leibniz (f g : MonoidAlgebra R NatPos) :
    eulerOmega R (f * g) =
      eulerOmega R f * g + f * eulerOmega R g :=
  weightedDerivation_leibniz (fun n : NatPos => (omega n.1 : R))
    (fun a b => eulerOmegaWeight_add R a b) f g

/-- Euler 导子在单个乘法符号上的取值。 -/
@[simp]
theorem eulerOmega_single (n : NatPos) (r : R) :
    eulerOmega R (MonoidAlgebra.single n r) =
      MonoidAlgebra.single n (r * (omega n.1 : R)) :=
  weightedDerivation_single (fun n : NatPos => (omega n.1 : R)) n r

end Euler

/-- 自然数系数忠实保留次数。正坐标读出 `E[n]` 的系数；零没有乘法基向量，
在样本中作为非目标记为零。 -/
noncomputable def eulerGrade (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else
    let a : NatPos := ⟨n, h⟩
    (eulerOmega ℕ (MonoidAlgebra.single a 1)).coeff a

theorem eulerGrade_eq_omega (n : ℕ) : eulerGrade n = omega n := by
  classical
  by_cases h : n = 0
  · simp [h, eulerGrade]
  · simp [eulerGrade, h, eulerOmega_single, MonoidAlgebra.coeff_single]

theorem eulerGrade_one_iff_prime (n : ℕ) : eulerGrade n = 1 ↔ n.Prime := by
  rw [eulerGrade_eq_omega, omega_eq_one_iff]

end FormalDerivativeParity
