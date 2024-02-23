import FormalDerivative.Algebra.MonoidAlgebra
import FormalDerivative.Foundation.PrimeMonoid
import FormalDerivative.Instances.Valuation

/-!
# Euler 导子

素数 `p` 上的 Euler 导子由 `E_p [n] = v_p(n) • [n]` 线性延拓得到，
对应权重 `v_p`。

它在单项式上的迭代是乘以 `v_p(n) ^ k`，幂次不变：Euler 导子读取已有的 `p` 重数，
但不是降幂偏导，也不产生新的零点重数。
-/

namespace FormalDerivative

/-- 素数 `p` 对应的 Euler 权：把 `v_p` 提升到系数环。 -/
def eulerWeight (R : Type*) [Semiring R] (p : ℕ) (n : NatPos) : R :=
  (valuation p n.1 : R)

/-- Euler 权在正整数乘法上是加性的。 -/
theorem eulerWeight_mul {R : Type*} [CommSemiring R] (p : ℕ) (a b : NatPos) :
    eulerWeight R p (a * b) = eulerWeight R p a + eulerWeight R p b := by
  unfold eulerWeight
  rw [valuation_mul p a b]
  push_cast
  rfl

/-- 素数 `p` 上的 Euler 导子：`E_p [n] = v_p(n) • [n]`。 -/
noncomputable def eulerDerivation (R : Type*) [CommSemiring R] (p : ℕ) :
    WeightedEnd R NatPos :=
  weightedDerivation (eulerWeight R p)

/-- Euler 导子满足 Leibniz 律。 -/
theorem eulerDerivation_leibniz {R : Type*} [CommSemiring R] (p : ℕ)
    (f g : MonoidAlgebra R NatPos) :
    eulerDerivation R p (f * g) =
      eulerDerivation R p f * g + f * eulerDerivation R p g :=
  weightedDerivation_leibniz (eulerWeight R p) (eulerWeight_mul p) f g

/-- Euler 导子在单个基向量上的取值。 -/
@[simp]
theorem eulerDerivation_single {R : Type*} [CommSemiring R] (p : ℕ)
    (n : NatPos) (r : R) :
    eulerDerivation R p (MonoidAlgebra.single n r) =
      MonoidAlgebra.single n (r * (valuation p n.1 : R)) := by
  simp [eulerDerivation, weightedDerivation_single, eulerWeight]

/-- 不同素数上的 Euler 导子可交换。 -/
theorem eulerDerivation_commute {R : Type*} [CommSemiring R] (p q : ℕ) :
    (eulerDerivation R p).comp (eulerDerivation R q) =
      (eulerDerivation R q).comp (eulerDerivation R p) :=
  weightedDerivation_comp_commute (eulerWeight R p) (eulerWeight R q)

end FormalDerivative
