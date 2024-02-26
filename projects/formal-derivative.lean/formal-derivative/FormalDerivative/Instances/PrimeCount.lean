import Mathlib.Data.Nat.Factorization.Basic

import FormalDerivative.Foundation.LogMap
import FormalDerivative.Foundation.PrimeMonoid
import FormalDerivative.Foundation.UniversalLog

/-!
# 素因子计数

`Ω` 按重数统计素因子个数，等于全体 `v_p` 之和。它是与单素数赋值不同的
对数形式映射实例。
-/

namespace FormalDerivative

/-- 素因子计数 `Ω`：按重数计的素因子个数。 -/
def primeCount (n : ℕ) : ℕ := n.factorization.sum fun _ e => e

/-- 素因子计数在正整数乘法上是加性的。 -/
theorem primeCount_mul (a b : NatPos) :
    primeCount (a * b).1 = primeCount a.1 + primeCount b.1 := by
  rw [primeCount, primeCount, primeCount,
    show (a * b).1 = a.1 * b.1 from rfl,
    Nat.factorization_mul a.2 b.2,
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]

/-- 素因子计数作为对数形式映射。 -/
def primeCountLog : LogMap NatPos ℕ where
  toFun n := Multiplicative.ofAdd (primeCount n.1)
  map_one' := by
    change Multiplicative.ofAdd (((1 : ℕ).factorization).sum fun _ e => e) = 1
    rw [Nat.factorization_one]
    simp
  map_mul' := by
    intro a b
    simp [primeCount_mul a b]

/-- 素因子计数就是“每个素数权重都为 1”的唯一延拓。 -/
theorem primeCountLog_eq_primeExtension :
    primeCountLog = primeExtension (fun _ : PrimeIndex => (1 : ℕ)) := by
  apply primeExtension_unique (fun _ : PrimeIndex => (1 : ℕ)) primeCountLog
  intro q
  change primeCount q.1 = 1
  rw [primeCount, Nat.Prime.factorization q.2]
  simp

end FormalDerivative
