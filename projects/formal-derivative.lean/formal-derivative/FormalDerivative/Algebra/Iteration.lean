import Mathlib.Tactic.Ring

import FormalDerivative.Algebra.EulerDerivation

/-!
# 迭代结构

不同权重的导子在幺半群代数上可交换，且在基向量上的迭代有闭式表达。

「读取或降低已有重数」与「构造高重零点」是两类不同的命题，二者不互相推出。
-/

namespace FormalDerivative

/-- 权导子的 `k` 次迭代。 -/
noncomputable def weightedDerivationIter {R M : Type*} [CommSemiring R] [Monoid M]
    (w : M → R) (k : ℕ) : WeightedEnd R M :=
  (weightedDerivation w) ^ k

/-- 权导子迭代在基向量上的闭式：系数乘以 `w n ^ k`，基向量不变。 -/
theorem weightedDerivationIter_single {R M : Type*} [CommSemiring R] [Monoid M]
    (w : M → R) (k : ℕ) (m : M) (r : R) :
    weightedDerivationIter w k (MonoidAlgebra.single m r) =
      MonoidAlgebra.single m (r * (w m) ^ k) := by
  induction k generalizing r with
  | zero =>
      simp [weightedDerivationIter]
  | succ k ih =>
      rw [weightedDerivationIter, pow_succ, Module.End.mul_apply, weightedDerivation_single]
      rw [show (weightedDerivation w ^ k) (MonoidAlgebra.single m (r * w m)) =
        MonoidAlgebra.single m ((r * w m) * (w m) ^ k) from ih (r * w m)]
      congr 1
      rw [pow_succ]
      ring

/-- Euler 导子迭代在基向量上读取已有重数，但不改变幂次。 -/
theorem eulerDerivation_iter_single {R : Type*} [CommSemiring R] (p : ℕ)
    (k : ℕ) (n : NatPos) (r : R) :
    weightedDerivationIter (eulerWeight R p) k (MonoidAlgebra.single n r) =
      MonoidAlgebra.single n (r * ((valuation p n.1 : R) ^ k)) :=
  weightedDerivationIter_single (eulerWeight R p) k n r

/-- 线性映射幂与函数迭代一致。 -/
theorem weightedDerivationIter_apply_eq_iterate {R M : Type*} [CommSemiring R] [Monoid M]
    (w : M → R) (k : ℕ) (a : MonoidAlgebra R M) :
    weightedDerivationIter w k a = Nat.iterate (weightedDerivation w) k a := by
  rw [weightedDerivationIter, pow_apply_eq_iterate]

end FormalDerivative
