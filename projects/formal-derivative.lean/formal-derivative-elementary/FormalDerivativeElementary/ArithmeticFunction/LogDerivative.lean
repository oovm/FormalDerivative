import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta

import FormalDerivative.ArithmeticFunction.ConvolutionDerivation
import FormalDerivative.ArithmeticFunction.Mangoldt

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

/-- 把函数及其在 `0` 处的零值包装成算术函数。 -/
def ofLog {R : Type*} [Zero R] (ℓ : ℕ → R) (h0 : ℓ 0 = 0) : ArithmeticFunction R :=
  ⟨ℓ, h0⟩

/-- `ofLog` 在每点的取值。 -/
@[simp]
theorem ofLog_apply {R : Type*} [Zero R] (ℓ : ℕ → R) (h0 : ℓ 0 = 0) (n : ℕ) :
    ofLog ℓ h0 n = ℓ n :=
  rfl

/-- 逐点乘子 `ℓ · ζ` 就是 `ℓ` 本身（在 `0` 处补零）。 -/
theorem convolutionDerivation_zeta_eq_ofLog {R : Type*} [CommRing R]
    (ℓ : ℕ → R) (h0 : ℓ 0 = 0) :
    convolutionDerivation ℓ (ArithmeticFunction.zeta : ArithmeticFunction R) =
      ofLog ℓ h0 := by
  ext n
  by_cases hn : n = 0
  · subst hn
    simp [convolutionDerivation, ofLog, h0]
  · simp [convolutionDerivation, ofLog, ArithmeticFunction.zeta_apply_ne hn]

/-- `ζ` 的卷积逆是 `μ`；`ζ` 的形式对数导数就是广义 Mangoldt 函数。

这是“乘性函数的对数导数只支撑于素数幂”在 `f = ζ` 上的完整实例。 -/
theorem logDerivative_zeta_moebius {R : Type*} [CommRing R]
    (ℓ : ℕ → R) (hℓ0 : ℓ 0 = 0) (hℓ1 : ℓ 1 = 0)
    (hℓmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → ℓ (a * b) = ℓ a + ℓ b) :
    logDerivative ℓ (ArithmeticFunction.zeta : ArithmeticFunction R)
      (ArithmeticFunction.moebius : ArithmeticFunction R) = generalizedMangoldt ℓ := by
  rw [logDerivative, convolutionDerivation_zeta_eq_ofLog ℓ hℓ0]
  have hℓ : ofLog ℓ hℓ0 = generalizedMangoldt ℓ *
      (ArithmeticFunction.zeta : ArithmeticFunction R) := by
    ext n
    exact (mangoldt_convolution_zeta ℓ hℓ0 hℓ1 hℓmul n).symm
  rw [hℓ, mul_assoc, ArithmeticFunction.coe_zeta_mul_coe_moebius, mul_one]

/-- `ζ` 的形式对数导数在非素数幂处为零。 -/
theorem logDerivative_zeta_moebius_apply_eq_zero {R : Type*} [CommRing R]
    (ℓ : ℕ → R) (hℓ0 : ℓ 0 = 0) (hℓ1 : ℓ 1 = 0)
    (hℓmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → ℓ (a * b) = ℓ a + ℓ b)
    {n : ℕ} (hn : ¬ IsPrimePow n) :
    logDerivative ℓ (ArithmeticFunction.zeta : ArithmeticFunction R)
      (ArithmeticFunction.moebius : ArithmeticFunction R) n = 0 := by
  rw [logDerivative_zeta_moebius ℓ hℓ0 hℓ1 hℓmul]
  exact generalizedMangoldt_eq_zero_of_not_isPrimePow ℓ hn

end FormalDerivative
