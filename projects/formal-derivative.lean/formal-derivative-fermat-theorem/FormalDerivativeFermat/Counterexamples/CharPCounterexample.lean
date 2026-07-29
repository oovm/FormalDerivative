import FormalDerivativeFermat.FunctionField.PolynomialFermat
import Mathlib.Algebra.CharP.Lemmas

/-!
# 特征 `p` 反例：`CharZero` 前提不可去掉

在特征 `p` 的域上，Frobenius 给出 `(X + 1)^p = X^p + 1`。
因此 `A = X`、`B = 1`、`C = X + 1` 是非零、互素的多项式解，
但 `A`、`C` 非常数。

这说明 `polynomial_fermat_no_nonconstant` 的 `CharZero` 前提是必要的：
在特征 `p` 下，加法关系确实允许非平凡解。相容性不排除解在这里不是
形式上的可能性，而是有具体解。
-/

namespace FormalDerivative

/-- 特征 `p`（`p ≥ 3`）域上的非平凡费马解：`X^p + 1^p = (X + 1)^p`。 -/
theorem polynomial_fermat_char_p_counterexample {K : Type*} [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (_ : 3 ≤ p) :
    ∃ A B C : Polynomial K,
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ IsCoprime A B ∧
        A ^ p + B ^ p = C ^ p ∧ A.natDegree ≠ 0 := by
  refine ⟨Polynomial.X, 1, Polynomial.X + 1, Polynomial.X_ne_zero, one_ne_zero, ?_,
    isCoprime_one_right, ?_, ?_⟩
  · simpa using (Polynomial.monic_X_add_C (1 : K)).ne_zero
  · rw [add_pow_char]
  · rw [Polynomial.natDegree_X]
    exact one_ne_zero

end FormalDerivative
