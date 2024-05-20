import Mathlib.Analysis.SpecialFunctions.Log.Basic

import FormalDerivative.Instances.PrimeCount
import FormalDerivativeRiemann.FiniteDirichlet

/-!
# `Ω` 权重不能缩放成 `log`

奇偶屏障实验使用的权重 `Ω(n)`（按重数计的素因子个数）同样满足乘法加性，
因此形式导子 `D_Ω [n] = Ω(n) • [n]` 存在。但 `Ω(2) = Ω(3) = 1`，
而目标权重要求 `log 2` 与 `log 3` 不同。

不存在统一常数 `λ` 使 `λ * Ω(n) = log n` 对所有正整数成立，
所以 `D_Ω` 不能在任何整体缩放下实现有限 Dirichlet 和上的 `-∂/∂s`。
-/

namespace FormalDerivativeRiemann

open FormalDerivative

/-- 逐素数权重都是 `1` 的乘法权重：`Ω(n)`。 -/
noncomputable def omegaWeight (n : NatPos) : ℝ :=
  (primeCount n.1 : ℝ)

/-- `Ω` 权重在正整数乘法上是加性的。 -/
theorem omegaWeight_mul (a b : NatPos) :
    omegaWeight (a * b) = omegaWeight a + omegaWeight b := by
  unfold omegaWeight
  rw [primeCount_mul a b]
  push_cast
  rfl

/-- 权重 `Ω` 的形式导子。 -/
noncomputable def omegaDerivation : WeightedEnd ℝ NatPos :=
  weightedDerivation omegaWeight

/-- `omegaDerivation` 满足 Leibniz 律。 -/
theorem omegaDerivation_leibniz (f g : MonoidAlgebra ℝ NatPos) :
    omegaDerivation (f * g) =
      omegaDerivation f * g + f * omegaDerivation g :=
  weightedDerivation_leibniz omegaWeight omegaWeight_mul f g

/-- 导子在单个乘法符号上的取值。 -/
@[simp] theorem omegaDerivation_single (n : NatPos) (c : ℝ) :
    omegaDerivation (MonoidAlgebra.single n c) =
      MonoidAlgebra.single n (c * (primeCount n.1 : ℝ)) :=
  weightedDerivation_single omegaWeight n c

/-- `Ω(2) = 1`。 -/
@[simp] theorem primeCount_two : primeCount 2 = 1 := by
  have h2 : Nat.Prime 2 := by decide
  rw [primeCount, h2.factorization]
  simp

/-- `Ω(3) = 1`。 -/
@[simp] theorem primeCount_three : primeCount 3 = 1 := by
  have h3 : Nat.Prime 3 := by decide
  rw [primeCount, h3.factorization]
  simp

/-- `Ω(4) = 2`，说明 `Ω` 读取的是重数而非素因子个数。 -/
theorem primeCount_four : primeCount 4 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, primeCount,
    Nat.Prime.factorization_pow (by decide : Nat.Prime 2)]
  simp

/-- 不存在统一常数把 `Ω` 缩放成 `log`。 -/
theorem no_constant_scale_omega_log :
    ¬ ∃ c : ℝ, ∀ n : NatPos, c * (primeCount n.1 : ℝ) = Real.log (n.1 : ℝ) := by
  rintro ⟨c, h⟩
  have h2 : c = Real.log 2 := by
    have := h ⟨2, by norm_num⟩
    simpa using this
  have h3 : c = Real.log 3 := by
    have := h ⟨3, by norm_num⟩
    simpa using this
  have hlog : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end FormalDerivativeRiemann
