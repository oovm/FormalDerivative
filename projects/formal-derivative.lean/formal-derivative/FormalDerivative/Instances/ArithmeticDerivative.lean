import Mathlib.Algebra.Ring.Basic

/-!
# 乘法导数

给定权重函数 `w`，乘法导数取 `D n = n * w n`。它是广义 `ℓ` 的特化：
权重为 `w_p / p` 时先构造有理值 `ℓ`，再讨论 `D` 取整数值的条件。

`D` 与 `ℓ` 的关系是 `D n = n * ℓ n`，`ℓ` 决定 `D`，反向不成立。
-/

namespace FormalDerivative

/-- 由权重函数给出的乘法导数候选 `D n = n * w n`。 -/
def multiplicativeDerivative {R : Type*} [Semiring R] (w : ℕ → R) (n : ℕ) : R :=
  (n : R) * w n

end FormalDerivative
