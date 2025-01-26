import FormalDerivative

/-!
# Euler 导子与重数

Euler 导子在单项式上的迭代是乘以 `v_p(n) ^ k`，单项式本身不变：
它读取已有的 `p` 重数，但不改变幂次，也不构造新的零点。
-/

namespace FormalDerivativeElementary

open FormalDerivative

/-- 在自然数系数上读出 `E_p[n]` 的同一基向量系数，不丢失重数。 -/
noncomputable def eulerMultiplicity (p : ℕ) (n : NatPos) : ℕ :=
  (eulerDerivation ℕ p (MonoidAlgebra.single n 1)).coeff n

theorem eulerMultiplicity_eq_log (p : ℕ) (n : NatPos) :
    eulerMultiplicity p n = Multiplicative.toAdd (valuationLog p n) := by
  classical
  simp [eulerMultiplicity, valuationLog, MonoidAlgebra.coeff_single]

/-- Euler 导子迭代在单项式上的闭式：幂次不变，只乘上 `v_p(n) ^ k`。

这是“读取已有重数”与“构造高重零点”不同的形式化陈述：迭代后的对象仍是
同一个基向量 `[n]`，没有被额外乘以 `p`。 -/
theorem euler_iter_single {R : Type*} [CommSemiring R] (p k : ℕ) (n : NatPos) (r : R) :
    weightedDerivationIter (eulerWeight R p) k (MonoidAlgebra.single n r) =
      MonoidAlgebra.single n (r * (valuation p n.1 : R) ^ k) :=
  eulerDerivation_iter_single p k n r

end FormalDerivativeElementary
