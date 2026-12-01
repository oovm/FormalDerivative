import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# 正特征不可分对照：一阶导数看不见 `p` 次幂

在特征 `p` 的域 `K` 上取 `f = X^p`。普通导数满足

`derivative (X^p) = 0`，

因此任何只用一阶导数的机制都无法把 `X^p` 与常数区分开。但第 `p` 阶
Hasse 导数给出

`hasseDeriv p (X^p) = 1`，

不可分信息并没有消失，只是退出了最低阶微分。

同时 `X^p + (1 - X)^p = 1` 是 `K(t)` 中真正的非平凡费马解：
Frobenius 把加法关系整体吸收进 `p` 次幂。这正是特征 `p` 反例与
特征零曲线解机制不同的地方。
-/

namespace FormalDerivative

open Polynomial
open scoped RatFunc

variable (K : Type*) [Field K]

/-- 特征 `p` 下 `X^p` 的普通导数为零。 -/
theorem derivative_X_pow_char (p : ℕ) [Fact p.Prime] [CharP K p] :
    derivative ((X : K[X]) ^ p) = 0 := by
  rw [derivative_X_pow]
  simp [CharP.cast_eq_zero]

/-- 第 `p` 阶 Hasse 导数仍然看见 `X^p`：它等于 `1`。 -/
theorem hasseDeriv_X_pow_self (p : ℕ) [Fact p.Prime] [CharP K p] :
    hasseDeriv p ((X : K[X]) ^ p) = 1 := by
  have hX : (X : K[X]) ^ p = monomial p 1 := by
    rw [← C_mul_X_pow_eq_monomial (a := (1 : K)), C_1, one_mul]
  rw [hX, hasseDeriv_monomial]
  simp

/-- 特征 `p` 的多项式费马解：`X^p + (1 - X)^p = 1`。 -/
theorem fermat_char_p_polynomial_solution (p : ℕ) [Fact p.Prime] [CharP K p] :
    (X : K[X]) ^ p + (1 - X) ^ p = 1 := by
  rw [sub_pow_char, one_pow]
  ring

/-- 同一恒等式在函数域 `K(t)` 中成立。 -/
theorem fermat_char_p_ratFunc_solution (p : ℕ) [Fact p.Prime] [CharP K p] :
    (RatFunc.X : K⟮X⟯) ^ p + (1 - RatFunc.X) ^ p = 1 := by
  have h := fermat_char_p_polynomial_solution K p
  have h' := congrArg (algebraMap (K[X]) (K⟮X⟯)) h
  simpa [map_add, map_pow, map_sub, map_one] using h'

/-- 不可分对照总结：解存在，一阶导数为零，而第 `p` 阶 Hasse 导数非零。 -/
theorem char_p_inseparable_summary (p : ℕ) [Fact p.Prime] [CharP K p] :
    derivative ((X : K[X]) ^ p) = 0 ∧
      hasseDeriv p ((X : K[X]) ^ p) = 1 ∧
      (X : K[X]) ^ p + (1 - X) ^ p = 1 :=
  ⟨derivative_X_pow_char K p, hasseDeriv_X_pow_self K p,
    fermat_char_p_polynomial_solution K p⟩

end FormalDerivative
