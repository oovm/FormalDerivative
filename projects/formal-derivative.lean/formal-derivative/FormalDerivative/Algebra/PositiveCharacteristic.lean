import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.CharP.Basic
import FormalDerivative.Algebra.FunctionField

/-!
# 正特征下的导数退化

正特征 `p` 下，非恒定多项式可以有零导数：`X ^ p` 就是例子。
这直接说明“差异必须成为理论的一部分”：非退化条件与 Wronskian 非零假设
不能从特征零照搬到正特征。

本文件记录最小反例、导数为零与 `p` 次展开的等价，以及 Wronskian 失效；
不展开 Frobenius、不可分扩张或 Hasse–Schmidt 的正特征理论。
-/

namespace FormalDerivative

open Polynomial

/-- 正特征 `p` 下 `X ^ p` 的导数为零。 -/
theorem polynomial_derivative_X_pow_char {K : Type*} [Field K] (p : ℕ) [CharP K p] :
    (X ^ p : Polynomial K).derivative = 0 := by
  rw [Polynomial.derivative_X_pow, CharP.cast_eq_zero, Polynomial.C_0, zero_mul]

/-- 正特征下存在非零、正次数且导数为零的多项式：`X ^ p`。 -/
theorem polynomial_exists_nonconstant_derivative_zero {K : Type*} [Field K] (p : ℕ)
    [CharP K p] (hp : 0 < p) :
    ∃ f : Polynomial K, f ≠ 0 ∧ f.derivative = 0 ∧ 0 < f.natDegree ∧ f.natDegree = p := by
  refine ⟨X ^ p, pow_ne_zero p X_ne_zero,
    polynomial_derivative_X_pow_char p, ?_, Polynomial.natDegree_X_pow p⟩
  simpa [Polynomial.natDegree_X_pow] using hp

/-- 正特征 `p` 下，导数为零当且仅当多项式是 `p` 次展开。

这是 mathlib `Polynomial.expand_contract'` 与 `Polynomial.derivative_expand`
的接口组合：它把“非恒定零导数”刻画为不可分的 `p` 次幂结构。 -/
theorem polynomial_derivative_eq_zero_iff_expand {K : Type*} [Field K] (p : ℕ)
    [CharP K p] [Fact p.Prime] (f : Polynomial K) :
    f.derivative = 0 ↔ ∃ g : Polynomial K, f = Polynomial.expand K p g := by
  constructor
  · intro hf
    exact ⟨Polynomial.contract p f, (Polynomial.expand_contract' (p := p) hf).symm⟩
  · rintro ⟨g, rfl⟩
    have hp0 : ((p : ℕ) : Polynomial K) = 0 := by
      rw [show ((p : ℕ) : Polynomial K) = Polynomial.C ((p : ℕ) : K) by simp,
        CharP.cast_eq_zero, Polynomial.C_0]
    rw [Polynomial.derivative_expand, hp0, zero_mul, mul_zero]

/-- 上述退化使 Wronskian 非零条件失效：`W(X^p, 1) = 0`。 -/
theorem polynomial_wronskian_X_pow_one_char {K : Type*} [Field K] (p : ℕ) [CharP K p] :
    Polynomial.wronskian (X ^ p) (1 : Polynomial K) = 0 := by
  rw [Polynomial.wronskian, polynomial_derivative_X_pow_char,
    Polynomial.derivative_one]
  simp

end FormalDerivative
