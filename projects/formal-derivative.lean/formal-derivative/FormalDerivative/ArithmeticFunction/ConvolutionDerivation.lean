import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Tactic.Ring

import FormalDerivative.Foundation.PrimeMonoid

/-!
# 卷积导子

在算术函数环上定义 `∂_ℓ f n = ℓ n * f n`，Dirichlet 卷积形式的 Leibniz 律为
`∂_ℓ (f * g) = ∂_ℓ f * g + f * ∂_ℓ g`。

此处 `*` 是卷积，`ℓ n * f n` 是逐点乘法。`n = 0` 的约定、卷积单位与逆元存在条件
随定义给出；形式系数恒等式与解析收敛是两件事。
-/

namespace FormalDerivative

open ArithmeticFunction

/-- 逐点乘子：`(pointwiseMul ℓ f) n = ℓ n * f n`。

算术函数在 `0` 处取值为零，因此该构造不依赖 `ℓ 0` 的取值。 -/
def pointwiseMul {R : Type*} [MulZeroClass R] (ℓ : ℕ → R)
    (f : ArithmeticFunction R) : ArithmeticFunction R where
  toFun n := ℓ n * f n
  map_zero' := by simp

/-- 逐点乘子在每点的取值。 -/
@[simp]
theorem pointwiseMul_apply {R : Type*} [MulZeroClass R] (ℓ : ℕ → R)
    (f : ArithmeticFunction R) (n : ℕ) :
    pointwiseMul ℓ f n = ℓ n * f n :=
  rfl

/-- 卷积导子：`∂_ℓ f = ℓ · f`（逐点乘法）。 -/
abbrev convolutionDerivation {R : Type*} [MulZeroClass R] (ℓ : ℕ → R)
    (f : ArithmeticFunction R) : ArithmeticFunction R :=
  pointwiseMul ℓ f

/-- 卷积导子满足 Dirichlet 卷积的 Leibniz 律。 -/
theorem convolutionDerivation_mul {R : Type*} [CommSemiring R] (ℓ : ℕ → R)
    (hℓ : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → ℓ (a * b) = ℓ a + ℓ b)
    (f g : ArithmeticFunction R) :
    convolutionDerivation ℓ (f * g) =
      convolutionDerivation ℓ f * g + f * convolutionDerivation ℓ g := by
  ext n
  by_cases hn : n = 0
  · subst hn
    simp [convolutionDerivation]
  · rw [convolutionDerivation, pointwiseMul_apply, ArithmeticFunction.mul_apply,
      Finset.mul_sum, add_apply, ArithmeticFunction.mul_apply,
      ArithmeticFunction.mul_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨a, b⟩ := x
    have hx' : a * b = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have ha : a ≠ 0 := by
      intro ha
      exact hn (by rw [← hx', ha, zero_mul])
    have hb : b ≠ 0 := by
      intro hb
      exact hn (by rw [← hx', hb, mul_zero])
    rw [← hx', hℓ a b ha hb]
    simp only [convolutionDerivation, pointwiseMul_apply]
    ring

end FormalDerivative
