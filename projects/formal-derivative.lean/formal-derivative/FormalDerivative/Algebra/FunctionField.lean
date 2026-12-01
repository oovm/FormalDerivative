import Mathlib.NumberTheory.FLT.MasonStothers
import Mathlib.RingTheory.Polynomial.Wronskian

import FormalDerivative.Algebra.Differentiation
import FormalDerivative.Algebra.WronskianChain

/-!
# 函数域对照接口：Wronskian 与 Mason–Stothers

mathlib 已提供多项式 ABC 定理 `Polynomial.abc`（Mason–Stothers）。本文件不重证该定理，
只把它的 Wronskian 记号和本项目“导子 + 加法关系”的记号对齐，便于跨对象比较。

对应关系：

* `Polynomial.wronskian a b = a · b' − a' · b` 就是本项目
  `a · D b − b · D a` 在 `D = derivative` 时的取值；
* 本项目的 `wronskian_add_identity_of_derivation` 是 mathlib 中
  `wronskian_eq_of_sum_zero` 的同型陈述；
* Mason–Stothers 的结论与例外分支（所有导数同时为零）保持原样，不在此削弱或加强；
* `polynomial_divRadical_dvd_wronskian` 把证明链前半段 `abc / rad(abc) ∣ W`
  单独暴露，与整数侧 `abc_div_radical_dvd_wronskian` 同型，便于跨对象比较；
* `polynomial_abc_degree_of_wronskian_ne_zero` 把 `Polynomial.abc` 的 `W ≠ 0`
  度数分支单独暴露，与整数侧条件性定量链（§11.14–§11.15）同型。
-/

namespace FormalDerivative

open Polynomial UniqueFactorizationMonoid

/-- mathlib 的 Wronskian 与本项目的 `a · D b − b · D a` 形式一致。 -/
theorem polynomial_wronskian_eq {K : Type*} [CommRing K] (a b : Polynomial K) :
    Polynomial.wronskian a b = a * b.derivative - b * a.derivative := by
  rw [Polynomial.wronskian, mul_comm (derivative a)]

/-- 函数域侧的乘积整除接口：`abc / rad(abc) ∣ W`。

与整数侧 `abc_div_radical_dvd_wronskian` 同型：前提为 `b, c ≠ 0`、`IsCoprime a b`
与 `a + b + c = 0`，结论是 `divRadical (a * b * c)` 整除 Wronskian。
证明复用 mathlib 的 `divRadical_dvd_wronskian_left/right` 与 `divRadical_mul`，
不重证 Mason–Stothers 的度数结论。 -/
theorem polynomial_divRadical_dvd_wronskian {K : Type*} [Field K] [DecidableEq K]
    {a b c : Polynomial K} (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hsum : a + b + c = 0) :
    EuclideanDomain.divRadical (a * b * c) ∣ Polynomial.wronskian a b := by
  have hbc : IsCoprime b c := by
    apply EuclideanDomain.isCoprime_of_dvd
    · rintro ⟨hb0, -⟩
      exact hb hb0
    · intro z hz _ hzb hzc
      apply hz
      apply hab.isUnit_of_dvd'
      · have haeq : a = -(b + c) := by
          rw [eq_neg_iff_add_eq_zero]
          simpa [add_assoc] using hsum
        rw [haeq]
        exact dvd_neg.mpr (dvd_add hzb hzc)
      · exact hzb
  have hca : IsCoprime c a := by
    apply EuclideanDomain.isCoprime_of_dvd
    · rintro ⟨hc0, -⟩
      exact hc hc0
    · intro z hz _ hzc hza
      apply hz
      apply hbc.isUnit_of_dvd'
      · have hbeq : b = -(a + c) := by
          rw [eq_neg_iff_add_eq_zero]
          simpa [add_assoc, add_comm, add_left_comm] using hsum
        rw [hbeq]
        exact dvd_neg.mpr (dvd_add hza hzc)
      · exact hzc
  have wbc : Polynomial.wronskian a b = Polynomial.wronskian b c :=
    Polynomial.wronskian_eq_of_sum_zero hsum
  have adr : EuclideanDomain.divRadical a ∣ Polynomial.wronskian a b :=
    polynomial_divRadical_dvd_wronskian_left a b
  have bdr : EuclideanDomain.divRadical b ∣ Polynomial.wronskian a b :=
    polynomial_divRadical_dvd_wronskian_right a b
  have cdr : EuclideanDomain.divRadical c ∣ Polynomial.wronskian a b := by
    rw [wbc]
    exact polynomial_divRadical_dvd_wronskian_right b c
  rw [EuclideanDomain.divRadical_mul (hca.symm.mul_left hbc),
    EuclideanDomain.divRadical_mul hab]
  exact (hca.divRadical.symm.mul_left hbc.divRadical).mul_dvd
    (hab.divRadical.mul_dvd adr bdr) cdr

/-- `divRadical` 的次数等于原多项式次数减去根基次数。

这是整数侧 `nat_div_radical_eq_prod_factorization` 在度数上的对应物：
`abc / rad(abc)` 的“大小”由总次数与根基次数之差给出。 -/
theorem polynomial_natDegree_divRadical {K : Type*} [Field K] [DecidableEq K]
    {a : Polynomial K} (ha : a ≠ 0) :
    (EuclideanDomain.divRadical a).natDegree =
      a.natDegree - (radical a).natDegree := by
  have h := EuclideanDomain.radical_mul_divRadical (a := a)
  have hrad : radical a ≠ 0 := radical_ne_zero
  have hdr : EuclideanDomain.divRadical a ≠ 0 := EuclideanDomain.divRadical_ne_zero ha
  have hdeg : a.natDegree =
      (radical a).natDegree + (EuclideanDomain.divRadical a).natDegree := by
    nth_rw 1 [← h]
    exact Polynomial.natDegree_mul hrad hdr
  omega

/-- 度数版的整除定量步：`deg(abc / rad(abc)) ≤ deg W`。

与整数侧 `abc_div_radical_le_wronskian_natAbs` 同型：把乘积整除转成大小比较，
只是整数侧用绝对值，函数域侧用次数。 -/
theorem polynomial_divRadical_natDegree_le_wronskian {K : Type*} [Field K] [DecidableEq K]
    {a b c : Polynomial K} (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hsum : a + b + c = 0)
    (hw : Polynomial.wronskian a b ≠ 0) :
    (EuclideanDomain.divRadical (a * b * c)).natDegree ≤
      (Polynomial.wronskian a b).natDegree :=
  Polynomial.natDegree_le_of_dvd
    (polynomial_divRadical_dvd_wronskian hb hc hab hsum) hw

/-- 函数域侧 Wronskian 非零分支的 Mason–Stothers 度数不等式。

这正是 mathlib `Polynomial.abc` 中 `W ≠ 0` 的分支；这里用
`abc / rad(abc) ∣ W` 加次数上界重新组织，使它与整数侧的条件性定量链同型。
不构成 Mason–Stothers 的新证明。 -/
theorem polynomial_abc_degree_of_wronskian_ne_zero {K : Type*} [Field K] [DecidableEq K]
    {a b c : Polynomial K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hsum : a + b + c = 0)
    (hw : Polynomial.wronskian a b ≠ 0) :
    c.natDegree + 1 ≤ (radical (a * b * c)).natDegree := by
  have hdiv := polynomial_divRadical_dvd_wronskian hb hc hab hsum
  have habc : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hdr : EuclideanDomain.divRadical (a * b * c) ≠ 0 :=
    EuclideanDomain.divRadical_ne_zero habc
  have hdiv_lt : (EuclideanDomain.divRadical (a * b * c)).natDegree <
      a.natDegree + b.natDegree :=
    lt_of_le_of_lt
      (Polynomial.natDegree_le_of_dvd hdiv hw)
      (polynomial_natDegree_wronskian_lt_add hw)
  have hdeg : (a * b * c).natDegree =
      (radical (a * b * c)).natDegree +
        (EuclideanDomain.divRadical (a * b * c)).natDegree := by
    have h := EuclideanDomain.radical_mul_divRadical (a := a * b * c)
    nth_rw 1 [← h]
    exact Polynomial.natDegree_mul radical_ne_zero hdr
  have habc_deg : (a * b * c).natDegree =
      a.natDegree + b.natDegree + c.natDegree := by
    rw [Polynomial.natDegree_mul (mul_ne_zero ha hb) hc, Polynomial.natDegree_mul ha hb]
  omega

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
