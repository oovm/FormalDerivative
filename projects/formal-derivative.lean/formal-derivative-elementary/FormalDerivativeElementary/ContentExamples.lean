import FormalDerivativeElementary.PolynomialContent
import Mathlib.NumberTheory.NumberField.Basic

/-!
# E1 的具体环特化

任意 Dedekind 环上的内容理想乘法律已经覆盖整数、域上多项式环和任意数域整数环。
这里为三类目标环保留直接可调用的声明。
-/

namespace FormalDerivativeElementary

open Polynomial
open scoped NumberField

/-- 整数多项式的内容理想乘法律。 -/
theorem int_contentIdeal_mul_eq_mul (p q : ℤ[X]) :
    (p * q).contentIdeal = p.contentIdeal * q.contentIdeal :=
  contentIdeal_mul_eq_mul p q

/-- 任意域上一元多项式环的内容理想乘法律。 -/
theorem polynomial_contentIdeal_mul_eq_mul {F : Type*} [Field F] (p q : F[X]) :
    (p * q).contentIdeal = p.contentIdeal * q.contentIdeal :=
  contentIdeal_mul_eq_mul p q

/-- 任意数域整数环上的内容理想乘法律。 -/
theorem numberField_contentIdeal_mul_eq_mul (K : Type*) [Field K] [NumberField K]
    (p q : (𝓞 K)[X]) :
    (p * q).contentIdeal = p.contentIdeal * q.contentIdeal :=
  contentIdeal_mul_eq_mul p q

end FormalDerivativeElementary
