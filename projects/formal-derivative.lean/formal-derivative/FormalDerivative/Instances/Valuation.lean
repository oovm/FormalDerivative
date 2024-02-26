import Mathlib.Data.Nat.Factorization.Basic

import FormalDerivative.Foundation.LogMap
import FormalDerivative.Foundation.PrimeMonoid
import FormalDerivative.Foundation.UniversalLog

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

/-- 赋值在正整数乘法上是加性的。 -/
theorem valuation_mul (p : ℕ) (a b : NatPos) :
    valuation p (a * b).1 = valuation p a.1 + valuation p b.1 := by
  rw [valuation, valuation, valuation,
    show (a * b).1 = a.1 * b.1 from rfl,
    Nat.factorization_mul a.2 b.2]
  rfl

/-- 指定素数上的赋值作为对数形式映射。 -/
def valuationLog (p : ℕ) : LogMap NatPos ℕ where
  toFun n := Multiplicative.ofAdd (valuation p n.1)
  map_one' := by
    change Multiplicative.ofAdd ((1 : ℕ).factorization p) = 1
    rw [Nat.factorization_one]
    rfl
  map_mul' := by
    intro a b
    simp [valuation_mul p a b]

/-- 指定素数上的赋值就是单点素数权重的唯一延拓。 -/
theorem valuationLog_eq_primeExtension (p : ℕ) :
    valuationLog p =
      primeExtension (fun q : PrimeIndex => if q.1 = p then (1 : ℕ) else 0) := by
  apply primeExtension_unique
    (fun q : PrimeIndex => if q.1 = p then (1 : ℕ) else 0) (valuationLog p)
  intro q
  change valuation p q.1 = if q.1 = p then 1 else 0
  rw [valuation, Nat.Prime.factorization q.2, Finsupp.single_apply]

end FormalDerivative
