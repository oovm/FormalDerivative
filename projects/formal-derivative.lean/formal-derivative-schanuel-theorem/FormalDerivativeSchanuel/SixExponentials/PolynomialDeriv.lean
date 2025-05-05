import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Logic.Function.Iterate
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# 六指数定理：多项式求值的迭代导数

第十三个逻辑块：实系数多项式 `p` 的求值函数在解析意义下的 `k` 阶导数，
等于形式迭代导数 `derivative^[k] p` 的求值。

由此得到插值多项式的关键性质：若 `p` 的次数不超过 `k`，则
`iteratedDeriv k (fun x => p.eval x) x = k! * p.coeff k`，
即第 `k` 阶导数恰为常数 `k!` 乘以 `X^k` 的系数。
-/

open Polynomial

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 多项式求值的迭代导数等于形式迭代导数的求值。 -/
theorem iteratedDeriv_polynomial_eval (p : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => p.eval x) =
      fun x => (Polynomial.derivative^[k] p).eval x := by
  induction k generalizing p with
  | zero => funext x; simp
  | succ k ih =>
      rw [iteratedDeriv_succ']
      have hderiv : deriv (fun x : ℝ => p.eval x) = fun x => p.derivative.eval x := by
        funext x
        exact (p.hasDerivAt x).deriv
      rw [hderiv, ih p.derivative]
      funext x
      rw [← Function.iterate_succ_apply (f := Polynomial.derivative) (n := k) (x := p)]

/-- 次数不超过 `k` 的多项式的 `k` 阶迭代导数等于常数 `k! * p.coeff k`。 -/
theorem iterate_derivative_eq_C_of_natDegree_le {p : ℝ[X]} {k : ℕ}
    (hp : p.natDegree ≤ k) :
    (Polynomial.derivative^[k] p) = Polynomial.C ((Nat.factorial k : ℝ) * p.coeff k) := by
  ext m
  rw [Polynomial.coeff_iterate_derivative]
  cases m with
  | zero =>
      rw [Polynomial.coeff_C_zero]
      simp [Nat.descFactorial_self, nsmul_eq_mul]
  | succ m =>
      have hzero : p.coeff (m + 1 + k) = 0 := by
        have hlt : p.natDegree < m + 1 + k := by omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      rw [hzero, smul_zero]
      simp

/-- 次数不超过 `k` 的多项式，其求值函数的 `k` 阶导数恒等于 `k! * p.coeff k`。 -/
theorem iteratedDeriv_polynomial_eval_of_natDegree_le {p : ℝ[X]} {k : ℕ}
    (hp : p.natDegree ≤ k) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ => p.eval y) x =
      (Nat.factorial k : ℝ) * p.coeff k := by
  rw [iteratedDeriv_polynomial_eval, iterate_derivative_eq_C_of_natDegree_le hp]
  simp

end SixExponentials
end FormalDerivativeSchanuel
