import Mathlib.Data.Nat.Factorization.Basic

/-!
# 素数赋值

`v_p` 从正整数乘法模型取值到非负整数，是基本的非平凡对数形式映射：
`v_p (a * b) = v_p a + v_p b`。

`v_p 0` 取 mathlib 的约定值 `0`，此时乘法加性在含 `0` 的定义域上不成立；
因此对数形式映射的定义域取正整数。
-/

namespace FormalDerivative

/-- 素数 `p` 上的赋值：素数分解中 `p` 的指数。 -/
def valuation (p n : ℕ) : ℕ := n.factorization p

end FormalDerivative
