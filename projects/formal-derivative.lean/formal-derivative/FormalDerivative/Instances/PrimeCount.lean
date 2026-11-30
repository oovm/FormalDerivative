import Mathlib.Data.Nat.Factorization.Basic

/-!
# 素因子计数

`Ω` 按重数统计素因子个数，等于全体 `v_p` 之和。它是与单素数赋值不同的
对数形式映射实例。
-/

namespace FormalDerivative

/-- 素因子计数 `Ω`：按重数计的素因子个数。 -/
def primeCount (n : ℕ) : ℕ := n.factorization.sum fun _ e => e

end FormalDerivative
