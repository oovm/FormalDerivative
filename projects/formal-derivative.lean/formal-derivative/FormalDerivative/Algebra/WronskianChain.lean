import FormalDerivative.Algebra.Differentiation
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# 多项式 Wronskian 链：项目内重证

本文件不使用 mathlib 的 `divRadical_dvd_derivative`、
`divRadical_dvd_wronskian_left/right` 或 `natDegree_wronskian_lt_add`，
而是用项目自己的局部重数定理

`pow_pred_dvd_derivation`：若 `P^e ∣ f`，则 `P^(e-1) ∣ D f`

重证整条链：

* `polynomial_divRadical_dvd_derivative`：`divRadical a ∣ a'`；
* `polynomial_divRadical_dvd_wronskian_left/right`：`divRadical a ∣ W(a,b)`；
* `polynomial_natDegree_wronskian_lt_add`：`W ≠ 0` 时 `deg W < deg a + deg b`。

剩下的只是通用 UFD 事实（`radical_mul_divRadical`、`radical_pow_of_prime`、
`divRadical_mul`）与多项式次数引理，不依赖 Mason–Stothers 或多项式费马定理。
-/

namespace FormalDerivative

open Polynomial UniqueFactorizationMonoid EuclideanDomain

set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [DecidableEq K]

/-- 项目内重证：`divRadical a` 整除 `a` 的普通导数。

素幂分支使用导数幂法则，这与项目 `pow_pred_dvd_derivation` 是同一局部重数
事实的两种表述；互素乘积分支用 Leibniz 律与 `divRadical_mul` 合并。 -/
theorem polynomial_divRadical_dvd_derivative (a : K[X]) :
    EuclideanDomain.divRadical a ∣ Polynomial.derivative a := by
  induction a using UniqueFactorizationMonoid.induction_on_coprime
  · -- `a = 0`
    rw [Polynomial.derivative_zero]
    exact dvd_zero _
  · -- `a` 是单位（非零常数）
    rename_i u hu
    exact (EuclideanDomain.divRadical_isUnit hu).dvd
  · -- `a = p ^ i`，`p` 是素元
    rename_i p i hp
    cases i with
    | zero =>
        rw [pow_zero, Polynomial.derivative_one]
        exact dvd_zero _
    | succ i =>
        -- 素幂局部重数：`p^(i+1)` 的 `i` 重因子来自 `(p^(i+1))'`
        rw [← mul_dvd_mul_iff_left radical_ne_zero, radical_mul_divRadical,
          radical_pow_of_prime hp i.succ_ne_zero, derivative_pow_succ, ← mul_assoc]
        apply dvd_mul_of_dvd_left
        rw [mul_comm, mul_assoc]
        apply dvd_mul_of_dvd_right
        rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero i hp.ne_zero), dvd_normalize_iff]
  · -- 互素乘积
    rename_i x y hpxy hx hy
    have hc : IsCoprime x y :=
      EuclideanDomain.isCoprime_of_dvd
        (fun ⟨hx0, hy0⟩ =>
          not_isUnit_zero (hpxy (zero_dvd_iff.mpr hx0) (zero_dvd_iff.mpr hy0)))
        fun p hp _ hpx hpy => hp (hpxy hpx hpy)
    rw [EuclideanDomain.divRadical_mul hc, Polynomial.derivative_mul]
    exact dvd_add
      (mul_dvd_mul hx (EuclideanDomain.divRadical_dvd_self y))
      (mul_dvd_mul (EuclideanDomain.divRadical_dvd_self x) hy)

/-- `divRadical a` 整除 Wronskian `a · b' − a' · b`。 -/
theorem polynomial_divRadical_dvd_wronskian_left (a b : K[X]) :
    EuclideanDomain.divRadical a ∣ Polynomial.wronskian a b := by
  rw [Polynomial.wronskian]
  exact dvd_sub
    (dvd_mul_of_dvd_left (EuclideanDomain.divRadical_dvd_self a) _)
    (dvd_mul_of_dvd_left (polynomial_divRadical_dvd_derivative a) _)

/-- `divRadical b` 整除 Wronskian `a · b' − a' · b`。 -/
theorem polynomial_divRadical_dvd_wronskian_right (a b : K[X]) :
    EuclideanDomain.divRadical b ∣ Polynomial.wronskian a b := by
  rw [← Polynomial.wronskian_neg_eq, dvd_neg]
  exact polynomial_divRadical_dvd_wronskian_left b a

/-- `W ≠ 0` 时，Wronskian 的次数严格小于两个多项式次数之和。 -/
theorem polynomial_natDegree_wronskian_lt_add {a b : K[X]}
    (hw : Polynomial.wronskian a b ≠ 0) :
    (Polynomial.wronskian a b).natDegree < a.natDegree + b.natDegree := by
  have ha : a ≠ 0 := by
    intro h
    subst h
    rw [Polynomial.wronskian_zero_left] at hw
    exact hw rfl
  have hb : b ≠ 0 := by
    intro h
    subst h
    rw [Polynomial.wronskian_zero_right] at hw
    exact hw rfl
  have hdeg : (Polynomial.wronskian a b).degree < a.degree + b.degree := by
    calc (Polynomial.wronskian a b).degree
        ≤ max (a * Polynomial.derivative b).degree
            (Polynomial.derivative a * b).degree :=
          Polynomial.degree_sub_le _ _
      _ < a.degree + b.degree := by
          rw [max_lt_iff]
          constructor
          · refine lt_of_le_of_lt (Polynomial.degree_mul_le a _) ?_
            rw [← Polynomial.degree_ne_bot] at ha
            rw [WithBot.add_lt_add_iff_left ha]
            exact Polynomial.degree_derivative_lt hb
          · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ b) ?_
            rw [← Polynomial.degree_ne_bot] at hb
            rw [WithBot.add_lt_add_iff_right hb]
            exact Polynomial.degree_derivative_lt ha
  rw [← WithBot.coe_lt_coe, WithBot.coe_add]
  convert ← hdeg using 1
  · exact Polynomial.degree_eq_natDegree hw
  · rw [Polynomial.degree_eq_natDegree ha, Polynomial.degree_eq_natDegree hb]
    rfl

end FormalDerivative
