import Mathlib.NumberTheory.ArithmeticFunction.Zeta

import FormalDerivative.ArithmeticFunction.ConvolutionDerivation

/-!
# 算术函数的对数导数

对算术函数 `f` 与其卷积逆 `g`，形式对数导数取 `∂_ℓ f * g`。
本文件给出形式定义与在 `1` 处的基本性质；“乘性函数的对数导数只支撑于素数幂”
需要额外的卷积逆存在性与乘性假设，作为后续定理单列，而不再隐含在定义中。

该结论是形式系数恒等式，与对应 Dirichlet 级数的收敛性无关。
-/

namespace FormalDerivative

open ArithmeticFunction

/-- `f` 与 `g` 互为 Dirichlet 卷积逆。 -/
def IsConvolutionInverse {R : Type*} [Semiring R] (f g : ArithmeticFunction R) : Prop :=
  f * g = 1 ∧ g * f = 1

/-- 形式对数导数：`∂_ℓ f` 与卷积逆 `g` 的卷积。 -/
noncomputable def logDerivative {R : Type*} [Semiring R] (ℓ : ℕ → R)
    (f g : ArithmeticFunction R) : ArithmeticFunction R :=
  convolutionDerivation ℓ f * g

/-- 若 `ℓ 1 = 0`，形式对数导数在 `1` 处为零。 -/
theorem logDerivative_apply_one {R : Type*} [Semiring R] (ℓ : ℕ → R)
    (hℓ1 : ℓ 1 = 0) (f g : ArithmeticFunction R) :
    logDerivative ℓ f g 1 = 0 := by
  rw [logDerivative, ArithmeticFunction.mul_apply]
  simp [convolutionDerivation, pointwiseMul, hℓ1]

/-- 卷积逆在 `1` 处的值乘积为 `1`。 -/
theorem IsConvolutionInverse.one_mul {R : Type*} [Semiring R]
    {f g : ArithmeticFunction R} (h : IsConvolutionInverse f g) :
    f 1 * g 1 = 1 := by
  have h1 := congrFun (congrArg (fun x : ArithmeticFunction R => (x : ℕ → R)) h.1) 1
  simpa [ArithmeticFunction.mul_apply] using h1

end FormalDerivative
