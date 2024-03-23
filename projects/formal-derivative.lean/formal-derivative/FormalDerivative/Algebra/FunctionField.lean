import Mathlib.NumberTheory.FLT.MasonStothers
import Mathlib.RingTheory.Polynomial.Wronskian

import FormalDerivative.Algebra.Differentiation

/-!
# 函数域对照接口：Wronskian 与 Mason–Stothers

mathlib 已提供多项式 ABC 定理 `Polynomial.abc`（Mason–Stothers）。本文件不重证该定理，
只把它的 Wronskian 记号和本项目“导子 + 加法关系”的记号对齐，便于跨对象比较。

对应关系：

* `Polynomial.wronskian a b = a · b' − a' · b` 就是本项目
  `a · D b − b · D a` 在 `D = derivative` 时的取值；
* 本项目的 `wronskian_add_identity_of_derivation` 是 mathlib 中
  `wronskian_eq_of_sum_zero` 的同型陈述；
* Mason–Stothers 的结论与例外分支（所有导数同时为零）保持原样，不在此削弱或加强。
-/

namespace FormalDerivative

open Polynomial UniqueFactorizationMonoid

/-- mathlib 的 Wronskian 与本项目的 `a · D b − b · D a` 形式一致。 -/
theorem polynomial_wronskian_eq {K : Type*} [CommRing K] (a b : Polynomial K) :
    Polynomial.wronskian a b = a * b.derivative - b * a.derivative := by
  rw [Polynomial.wronskian, mul_comm (derivative a)]

/-- 函数域侧 Mason–Stothers：直接复用 mathlib 的 `Polynomial.abc`。 -/
theorem polynomial_abc {K : Type*} [Field K] [DecidableEq K] {a b c : Polynomial K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b)
    (hsum : a + b + c = 0) :
    (a.natDegree + 1 ≤ (radical (a * b * c)).natDegree ∧
        b.natDegree + 1 ≤ (radical (a * b * c)).natDegree ∧
        c.natDegree + 1 ≤ (radical (a * b * c)).natDegree) ∨
      a.derivative = 0 ∧ b.derivative = 0 ∧ c.derivative = 0 :=
  Polynomial.abc ha hb hc hab hsum

end FormalDerivative
