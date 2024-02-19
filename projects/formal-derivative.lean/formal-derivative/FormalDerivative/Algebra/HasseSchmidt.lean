import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import FormalDerivative.Relations.AdditiveDefect

/-!
# Hasse–Schmidt 层

以幺半群代数上的乘法幂级数映射为入口：零阶为恒等映射，各阶满足乘积公式。
本文件只固定通用合同并证明一阶部分是加法导子；完整迭代 Hasse–Schmidt 结构
与除以阶乘的表达需要额外假设，另列定理。
-/

namespace FormalDerivative

/-- 交换环上的 Hasse–Schmidt 结构：各阶映射满足乘积公式。 -/
structure HasseSchmidt (A : Type*) [CommRing A] where
  toFun : ℕ → A → A
  zero_apply : ∀ a : A, toFun 0 a = a
  add_apply : ∀ n : ℕ, ∀ a b : A, toFun n (a + b) = toFun n a + toFun n b
  mul_apply : ∀ n : ℕ, ∀ a b : A,
    toFun n (a * b) = ∑ i ∈ Finset.range (n + 1), toFun i a * toFun (n - i) b

namespace HasseSchmidt

variable {A : Type*} [CommRing A] (H : HasseSchmidt A)

/-- 一阶部分是加法导子。 -/
theorem isDerivation_one : IsDerivation (H.toFun 1) where
  map_add a b := H.add_apply 1 a b
  map_mul a b := by
    rw [H.mul_apply 1 a b]
    simp [Finset.sum_range_succ, H.zero_apply, mul_comm, mul_assoc, add_comm]

/-- 零阶映射把单位送到单位。 -/
@[simp]
theorem zero_apply_one : H.toFun 0 (1 : A) = 1 :=
  H.zero_apply 1

end HasseSchmidt

end FormalDerivative
