import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.ComputeDegree
import FormalDerivativeParity.Problems.F3IrredCriteria

/-!
# §7.1 窗口模板的五次式不可约性（机器证书）

18 号蓝图 §7.1：$\mathbb F_3[T]$ 上 $(5,6)$ 窗口的两个模板
$A=x^5+x^4-x^3+1$、$B=x^5-x^4+x^3+x-1$（以特征三约化系数书写）不可约。

路线（绕开 `ZMod 3` 多项式系数对 `ring` 不透明这一限制）：
* 模板按 $A=\mathrm{map}\,\pi\,A_{\mathbb Z}$ 定义；
* 每条见证在 $\mathbb Z[X]$ 上给出 $p=dq+r+3e$（$r$ 为 $\mathbb F_3$ 约化余项，$e$ 为显式误差），
  `ring` 闭合后经 `map` 传送；
* `map π 3 = 0`（`h3map`）消去 $3e$ 项，余项与除子直接用字面形式证明非零与次数。
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 2000000

/-- $\mathbb Z\to\mathbb F_3$。 -/
noncomputable def I3 : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)

/-- $\mathrm{map}\,\pi\,3 = 0$。 -/
theorem h3map : Polynomial.map I3 (3 : ℤ[X]) = 0 := by
  rw [show (3 : ℤ[X]) = C (3 : ℤ) from by simp, Polynomial.map_C]
  have h : I3 (3 : ℤ) = 0 := by
    show (3 : ZMod 3) = 0
    decide
  rw [h, Polynomial.C_0]

/-- $\mathbb F_3[X]$ 中 $2 = -1$。 -/
theorem h2poly : (2 : (ZMod 3)[X]) = -1 := by
  rw [show (2 : (ZMod 3)[X]) = C (2 : ZMod 3) from (Polynomial.C_eq_natCast 2).symm,
    show (2 : ZMod 3) = -1 from by decide, Polynomial.C_neg, Polynomial.C_1]

/-- $\mathbb F_3[X]$ 中 $-2 = 1$。 -/
theorem hneg2 : (-2 : (ZMod 3)[X]) = 1 := by
  rw [show (2 : (ZMod 3)[X]) = -1 from h2poly, neg_neg]

/-- 模板 `A5`。 -/
noncomputable def A5 : (ZMod 3)[X] :=
  Polynomial.map I3 (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X])

theorem A5_monic : A5.Monic := by
  unfold A5
  have h : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]) = X ^ 5 + (X ^ 4 + 2 * X ^ 3 + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  exact h.map I3

theorem A5_deg : A5.natDegree = 5 := by
  unfold A5
  have hm : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]) = X ^ 5 + (X ^ 4 + 2 * X ^ 3 + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  have hz : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]).natDegree = 5 := by compute_degree!
  have hne : I3 (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
    rw [show (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]).leadingCoeff = 1 from hm]
    exact one_ne_zero
  refine natDegree_eq_of_degree_eq_some ?_
  rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
    degree_eq_natDegree hm.ne_zero, hz]

/-- `A5` 不被 `X - C 0` 整除。 -/
theorem A5_lin_0 : ¬ (Polynomial.map I3 (X : ℤ[X])) ∣ A5 := by
  have hZ : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]) =
      (X) * (X ^ 4 + X ^ 3 + 2 * X ^ 2) + (1) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X : ℤ[X]).Monic := by
    rw [show (X : ℤ[X]) = X ^ 1 + (0) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := A5) (f := Polynomial.map I3 (X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + X ^ 3 + 2 * X ^ 2 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [A5] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (1 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X : ℤ[X])).natDegree =
        (X : ℤ[X]).natDegree := by
      have hne : I3 (X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X : ℤ[X]).natDegree = 1 := by compute_degree!
    rw [hd, hdD]
    have hrM : (1 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `A5` 不被 `X - C 1` 整除。 -/
theorem A5_lin_1 : ¬ (Polynomial.map I3 (X + 2 : ℤ[X])) ∣ A5 := by
  have hZ : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]) =
      (X + 2) * (X ^ 4 + 2 * X ^ 3 + X ^ 2 + X + 1) + (2) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X + 2 : ℤ[X]).Monic := by
    rw [show (X + 2 : ℤ[X]) = X ^ 1 + (2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := A5) (f := Polynomial.map I3 (X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + 2 * X ^ 3 + X ^ 2 + X + 1 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [A5] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (2 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X + 2 : ℤ[X])).natDegree =
        (X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X + 2 : ℤ[X]).natDegree = 1 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `A5` 不被 `X - C 2` 整除。 -/
theorem A5_lin_2 : ¬ (Polynomial.map I3 (X + 1 : ℤ[X])) ∣ A5 := by
  have hZ : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]) =
      (X + 1) * (X ^ 4 + 2 * X ^ 2 + X + 2) + (2) + 3 * ((-1) * X ^ 2 + (-1) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X + 1 : ℤ[X]).Monic := by
    rw [show (X + 1 : ℤ[X]) = X ^ 1 + (1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := A5) (f := Polynomial.map I3 (X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + 2 * X ^ 2 + X + 2 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [A5] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (2 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X + 1 : ℤ[X])).natDegree =
        (X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X + 1 : ℤ[X]).natDegree = 1 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `A5` 不被 `X^2 + C 0 * X + C 0` 整除。 -/
theorem A5_quad_00 : ¬ (Polynomial.map I3 (X ^ 2 : ℤ[X])) ∣ A5 := by
  have hZ : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]) =
      (X ^ 2) * (X ^ 3 + X ^ 2 + 2 * X) + (1) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 : ℤ[X]) = X ^ 2 + (0) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := A5) (f := Polynomial.map I3 (X ^ 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [A5] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (1 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 2 : ℤ[X])).natDegree =
        (X ^ 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 2 : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [hd, hdD]
    have hrM : (1 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `A5` 不被 `X^2 + C 0 * X + C 1` 整除。 -/
theorem A5_quad_01 : ¬ (Polynomial.map I3 (X ^ 2 + 1 : ℤ[X])) ∣ A5 := by
  have hZ : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]) =
      (X ^ 2 + 1) * (X ^ 3 + X ^ 2 + X + 2) + (2 * X + 2) + 3 * ((-1) * X ^ 2 + (-1) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 1 : ℤ[X]) = X ^ 2 + (1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := A5) (f := Polynomial.map I3 (X ^ 2 + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]))
    (r := (2 * X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [A5] using hm
  · intro h
    have hd1 : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 2 + 1 : ℤ[X])).natDegree =
        (X ^ 2 + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 2 + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 2 + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `A5` 不被 `X^2 + C 0 * X + C 2` 整除。 -/
theorem A5_quad_02 : ¬ (Polynomial.map I3 (X ^ 2 + 2 : ℤ[X])) ∣ A5 := by
  have hZ : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]) =
      (X ^ 2 + 2) * (X ^ 3 + X ^ 2 + 1) + (2) + 3 * ((-1) * X ^ 2 + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 : ℤ[X]) = X ^ 2 + (2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := A5) (f := Polynomial.map I3 (X ^ 2 + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + 1 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [A5] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (2 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 2 + 2 : ℤ[X])).natDegree =
        (X ^ 2 + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 2 + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 2 + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 2 + 2 : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `A5` 不被 `X^2 + C 1 * X + C 0` 整除。 -/
theorem A5_quad_10 : ¬ (Polynomial.map I3 (X ^ 2 + X : ℤ[X])) ∣ A5 := by
  have hZ : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]) =
      (X ^ 2 + X) * (X ^ 3 + 2 * X + 1) + (2 * X + 1) + 3 * ((-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + X : ℤ[X]).Monic := by
    rw [show (X ^ 2 + X : ℤ[X]) = X ^ 2 + (X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := A5) (f := Polynomial.map I3 (X ^ 2 + X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X + 1 : ℤ[X]))
    (r := (2 * X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [A5] using hm
  · intro h
    have hd1 : (2 * X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 2 + X : ℤ[X])).natDegree =
        (X ^ 2 + X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 2 + X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 2 + X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 2 + X : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `A5` 不被 `X^2 + C 1 * X + C 1` 整除。 -/
theorem A5_quad_11 : ¬ (Polynomial.map I3 (X ^ 2 + X + 1 : ℤ[X])) ∣ A5 := by
  have hZ : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]) =
      (X ^ 2 + X + 1) * (X ^ 3 + X + 2) + (2) + 3 * ((-1) * X ^ 2 + (-1) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + X + 1 : ℤ[X]) = X ^ 2 + (X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := A5) (f := Polynomial.map I3 (X ^ 2 + X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X + 2 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [A5] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (2 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 2 + X + 1 : ℤ[X])).natDegree =
        (X ^ 2 + X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 2 + X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 2 + X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 2 + X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `A5` 不被 `X^2 + C 1 * X + C 2` 整除。 -/
theorem A5_quad_12 : ¬ (Polynomial.map I3 (X ^ 2 + X + 2 : ℤ[X])) ∣ A5 := by
  have hZ : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]) =
      (X ^ 2 + X + 2) * (X ^ 3) + (1) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + X + 2 : ℤ[X]) = X ^ 2 + (X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := A5) (f := Polynomial.map I3 (X ^ 2 + X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [A5] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (1 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 2 + X + 2 : ℤ[X])).natDegree =
        (X ^ 2 + X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 2 + X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 2 + X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 2 + X + 2 : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [hd, hdD]
    have hrM : (1 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `A5` 不被 `X^2 + C 2 * X + C 0` 整除。 -/
theorem A5_quad_20 : ¬ (Polynomial.map I3 (X ^ 2 + 2 * X : ℤ[X])) ∣ A5 := by
  have hZ : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]) =
      (X ^ 2 + 2 * X) * (X ^ 3 + 2 * X ^ 2 + X + 1) + (X + 1) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 * X : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 * X : ℤ[X]) = X ^ 2 + (2 * X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := A5) (f := Polynomial.map I3 (X ^ 2 + 2 * X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]))
    (r := (X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [A5] using hm
  · intro h
    have hd1 : (X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 2 + 2 * X : ℤ[X])).natDegree =
        (X ^ 2 + 2 * X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 2 + 2 * X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 2 + 2 * X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 2 + 2 * X : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `A5` 不被 `X^2 + C 2 * X + C 1` 整除。 -/
theorem A5_quad_21 : ¬ (Polynomial.map I3 (X ^ 2 + 2 * X + 1 : ℤ[X])) ∣ A5 := by
  have hZ : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]) =
      (X ^ 2 + 2 * X + 1) * (X ^ 3 + 2 * X ^ 2 + 1) + (X) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 * X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 * X + 1 : ℤ[X]) = X ^ 2 + (2 * X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := A5) (f := Polynomial.map I3 (X ^ 2 + 2 * X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]))
    (r := (X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [A5] using hm
  · intro h
    have hd1 : (X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 2 + 2 * X + 1 : ℤ[X])).natDegree =
        (X ^ 2 + 2 * X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 2 + 2 * X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 2 + 2 * X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 2 + 2 * X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `A5` 不被 `X^2 + C 2 * X + C 2` 整除。 -/
theorem A5_quad_22 : ¬ (Polynomial.map I3 (X ^ 2 + 2 * X + 2 : ℤ[X])) ∣ A5 := by
  have hZ : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 1 : ℤ[X]) =
      (X ^ 2 + 2 * X + 2) * (X ^ 3 + 2 * X ^ 2 + 2 * X + 1) + (2) + 3 * ((-1) * X ^ 4 + (-2) * X ^ 3 + (-3) * X ^ 2 + (-2) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 * X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 * X + 2 : ℤ[X]) = X ^ 2 + (2 * X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := A5) (f := Polynomial.map I3 (X ^ 2 + 2 * X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [A5] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (2 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 2 + 2 * X + 2 : ℤ[X])).natDegree =
        (X ^ 2 + 2 * X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 2 + 2 * X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 2 + 2 * X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 2 + 2 * X + 2 : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- **`A5` 不可约**（§7.1 模板）。 -/
theorem A5_irreducible : Irreducible A5 := by
  refine irreducible_of_deg5 A5_monic A5_deg ?_ ?_
  · intro a
    have h : a = ((a.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val a).symm
    have hlt : a.val < 3 := ZMod.val_lt a
    rw [h]
    have hv : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
    rcases hv with h0 | h1 | h2
    · rw [h0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using A5_lin_0
    · rw [h1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using A5_lin_1
    · rw [h2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using A5_lin_2
  · intro b c
    have hb : b = ((b.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val b).symm
    have hbv : b.val < 3 := ZMod.val_lt b
    have hc : c = ((c.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val c).symm
    have hcv : c.val < 3 := ZMod.val_lt c
    rw [hb, hc]
    have hvb : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
    have hvc : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
    rcases hvb with b0 | b1 | b2 <;> rcases hvc with c0 | c1 | c2
    · rw [b0, Nat.cast_zero, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using A5_quad_00
    · rw [b0, Nat.cast_zero, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using A5_quad_01
    · rw [b0, Nat.cast_zero, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using A5_quad_02
    · rw [b1, Nat.cast_one, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using A5_quad_10
    · rw [b1, Nat.cast_one, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using A5_quad_11
    · rw [b1, Nat.cast_one, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using A5_quad_12
    · rw [b2, Nat.cast_ofNat, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using A5_quad_20
    · rw [b2, Nat.cast_ofNat, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using A5_quad_21
    · rw [b2, Nat.cast_ofNat, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using A5_quad_22

/-- 模板 `B5`。 -/
noncomputable def B5 : (ZMod 3)[X] :=
  Polynomial.map I3 (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X])

theorem B5_monic : B5.Monic := by
  unfold B5
  have h : (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]) = X ^ 5 + (2 * X ^ 4 + X ^ 3 + X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  exact h.map I3

theorem B5_deg : B5.natDegree = 5 := by
  unfold B5
  have hm : (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]) = X ^ 5 + (2 * X ^ 4 + X ^ 3 + X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  have hz : (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]).natDegree = 5 := by compute_degree!
  have hne : I3 (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
    rw [show (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]).leadingCoeff = 1 from hm]
    exact one_ne_zero
  refine natDegree_eq_of_degree_eq_some ?_
  rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
    degree_eq_natDegree hm.ne_zero, hz]

/-- `B5` 不被 `X - C 0` 整除。 -/
theorem B5_lin_0 : ¬ (Polynomial.map I3 (X : ℤ[X])) ∣ B5 := by
  have hZ : (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]) =
      (X) * (X ^ 4 + 2 * X ^ 3 + X ^ 2 + 1) + (2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X : ℤ[X]).Monic := by
    rw [show (X : ℤ[X]) = X ^ 1 + (0) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := B5) (f := Polynomial.map I3 (X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + 2 * X ^ 3 + X ^ 2 + 1 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [B5] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (2 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X : ℤ[X])).natDegree =
        (X : ℤ[X]).natDegree := by
      have hne : I3 (X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X : ℤ[X]).natDegree = 1 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `B5` 不被 `X - C 1` 整除。 -/
theorem B5_lin_1 : ¬ (Polynomial.map I3 (X + 2 : ℤ[X])) ∣ B5 := by
  have hZ : (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]) =
      (X + 2) * (X ^ 4 + X ^ 2 + X + 2) + (1) + 3 * ((-1) * X ^ 2 + (-1) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X + 2 : ℤ[X]).Monic := by
    rw [show (X + 2 : ℤ[X]) = X ^ 1 + (2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := B5) (f := Polynomial.map I3 (X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + X ^ 2 + X + 2 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [B5] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (1 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X + 2 : ℤ[X])).natDegree =
        (X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X + 2 : ℤ[X]).natDegree = 1 := by compute_degree!
    rw [hd, hdD]
    have hrM : (1 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `B5` 不被 `X - C 2` 整除。 -/
theorem B5_lin_2 : ¬ (Polynomial.map I3 (X + 1 : ℤ[X])) ∣ B5 := by
  have hZ : (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]) =
      (X + 1) * (X ^ 4 + X ^ 3 + 1) + (1) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X + 1 : ℤ[X]).Monic := by
    rw [show (X + 1 : ℤ[X]) = X ^ 1 + (1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := B5) (f := Polynomial.map I3 (X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + X ^ 3 + 1 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [B5] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (1 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X + 1 : ℤ[X])).natDegree =
        (X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X + 1 : ℤ[X]).natDegree = 1 := by compute_degree!
    rw [hd, hdD]
    have hrM : (1 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `B5` 不被 `X^2 + C 0 * X + C 0` 整除。 -/
theorem B5_quad_00 : ¬ (Polynomial.map I3 (X ^ 2 : ℤ[X])) ∣ B5 := by
  have hZ : (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]) =
      (X ^ 2) * (X ^ 3 + 2 * X ^ 2 + X) + (X + 2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 : ℤ[X]) = X ^ 2 + (0) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := B5) (f := Polynomial.map I3 (X ^ 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]))
    (r := (X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [B5] using hm
  · intro h
    have hd1 : (X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 2 : ℤ[X])).natDegree =
        (X ^ 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 2 : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `B5` 不被 `X^2 + C 0 * X + C 1` 整除。 -/
theorem B5_quad_01 : ¬ (Polynomial.map I3 (X ^ 2 + 1 : ℤ[X])) ∣ B5 := by
  have hZ : (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]) =
      (X ^ 2 + 1) * (X ^ 3 + 2 * X ^ 2 + 1) + (X + 1) + 3 * ((-1) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 1 : ℤ[X]) = X ^ 2 + (1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := B5) (f := Polynomial.map I3 (X ^ 2 + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]))
    (r := (X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [B5] using hm
  · intro h
    have hd1 : (X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 2 + 1 : ℤ[X])).natDegree =
        (X ^ 2 + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 2 + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 2 + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `B5` 不被 `X^2 + C 0 * X + C 2` 整除。 -/
theorem B5_quad_02 : ¬ (Polynomial.map I3 (X ^ 2 + 2 : ℤ[X])) ∣ B5 := by
  have hZ : (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]) =
      (X ^ 2 + 2) * (X ^ 3 + 2 * X ^ 2 + 2 * X + 2) + (1) + 3 * ((-1) * X ^ 3 + (-2) * X ^ 2 + (-1) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 : ℤ[X]) = X ^ 2 + (2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := B5) (f := Polynomial.map I3 (X ^ 2 + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [B5] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (1 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 2 + 2 : ℤ[X])).natDegree =
        (X ^ 2 + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 2 + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 2 + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 2 + 2 : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [hd, hdD]
    have hrM : (1 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `B5` 不被 `X^2 + C 1 * X + C 0` 整除。 -/
theorem B5_quad_10 : ¬ (Polynomial.map I3 (X ^ 2 + X : ℤ[X])) ∣ B5 := by
  have hZ : (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]) =
      (X ^ 2 + X) * (X ^ 3 + X ^ 2) + (X + 2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + X : ℤ[X]).Monic := by
    rw [show (X ^ 2 + X : ℤ[X]) = X ^ 2 + (X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := B5) (f := Polynomial.map I3 (X ^ 2 + X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 : ℤ[X]))
    (r := (X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [B5] using hm
  · intro h
    have hd1 : (X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 2 + X : ℤ[X])).natDegree =
        (X ^ 2 + X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 2 + X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 2 + X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 2 + X : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `B5` 不被 `X^2 + C 1 * X + C 1` 整除。 -/
theorem B5_quad_11 : ¬ (Polynomial.map I3 (X ^ 2 + X + 1 : ℤ[X])) ∣ B5 := by
  have hZ : (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]) =
      (X ^ 2 + X + 1) * (X ^ 3 + X ^ 2 + 2 * X) + (2 * X + 2) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + X + 1 : ℤ[X]) = X ^ 2 + (X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := B5) (f := Polynomial.map I3 (X ^ 2 + X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]))
    (r := (2 * X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [B5] using hm
  · intro h
    have hd1 : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 2 + X + 1 : ℤ[X])).natDegree =
        (X ^ 2 + X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 2 + X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 2 + X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 2 + X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `B5` 不被 `X^2 + C 1 * X + C 2` 整除。 -/
theorem B5_quad_12 : ¬ (Polynomial.map I3 (X ^ 2 + X + 2 : ℤ[X])) ∣ B5 := by
  have hZ : (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]) =
      (X ^ 2 + X + 2) * (X ^ 3 + X ^ 2 + X) + (2 * X + 2) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + X + 2 : ℤ[X]) = X ^ 2 + (X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := B5) (f := Polynomial.map I3 (X ^ 2 + X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + X : ℤ[X]))
    (r := (2 * X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [B5] using hm
  · intro h
    have hd1 : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 2 + X + 2 : ℤ[X])).natDegree =
        (X ^ 2 + X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 2 + X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 2 + X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 2 + X + 2 : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `B5` 不被 `X^2 + C 2 * X + C 0` 整除。 -/
theorem B5_quad_20 : ¬ (Polynomial.map I3 (X ^ 2 + 2 * X : ℤ[X])) ∣ B5 := by
  have hZ : (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]) =
      (X ^ 2 + 2 * X) * (X ^ 3 + X + 1) + (2 * X + 2) + 3 * ((-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 * X : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 * X : ℤ[X]) = X ^ 2 + (2 * X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := B5) (f := Polynomial.map I3 (X ^ 2 + 2 * X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X + 1 : ℤ[X]))
    (r := (2 * X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [B5] using hm
  · intro h
    have hd1 : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 2 + 2 * X : ℤ[X])).natDegree =
        (X ^ 2 + 2 * X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 2 + 2 * X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 2 + 2 * X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 2 + 2 * X : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `B5` 不被 `X^2 + C 2 * X + C 1` 整除。 -/
theorem B5_quad_21 : ¬ (Polynomial.map I3 (X ^ 2 + 2 * X + 1 : ℤ[X])) ∣ B5 := by
  have hZ : (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]) =
      (X ^ 2 + 2 * X + 1) * (X ^ 3) + (X + 2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 * X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 * X + 1 : ℤ[X]) = X ^ 2 + (2 * X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := B5) (f := Polynomial.map I3 (X ^ 2 + 2 * X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 : ℤ[X]))
    (r := (X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [B5] using hm
  · intro h
    have hd1 : (X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 2 + 2 * X + 1 : ℤ[X])).natDegree =
        (X ^ 2 + 2 * X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 2 + 2 * X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 2 + 2 * X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 2 + 2 * X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `B5` 不被 `X^2 + C 2 * X + C 2` 整除。 -/
theorem B5_quad_22 : ¬ (Polynomial.map I3 (X ^ 2 + 2 * X + 2 : ℤ[X])) ∣ B5 := by
  have hZ : (X ^ 5 + 2 * X ^ 4 + X ^ 3 + X + 2 : ℤ[X]) =
      (X ^ 2 + 2 * X + 2) * (X ^ 3 + 2 * X + 2) + (2 * X + 1) + 3 * ((-1) * X ^ 3 + (-2) * X ^ 2 + (-3) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 * X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 * X + 2 : ℤ[X]) = X ^ 2 + (2 * X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := B5) (f := Polynomial.map I3 (X ^ 2 + 2 * X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X + 2 : ℤ[X]))
    (r := (2 * X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [B5] using hm
  · intro h
    have hd1 : (2 * X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 2 + 2 * X + 2 : ℤ[X])).natDegree =
        (X ^ 2 + 2 * X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 2 + 2 * X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 2 + 2 * X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 2 + 2 * X + 2 : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- **`B5` 不可约**（§7.1 模板）。 -/
theorem B5_irreducible : Irreducible B5 := by
  refine irreducible_of_deg5 B5_monic B5_deg ?_ ?_
  · intro a
    have h : a = ((a.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val a).symm
    have hlt : a.val < 3 := ZMod.val_lt a
    rw [h]
    have hv : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
    rcases hv with h0 | h1 | h2
    · rw [h0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using B5_lin_0
    · rw [h1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using B5_lin_1
    · rw [h2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using B5_lin_2
  · intro b c
    have hb : b = ((b.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val b).symm
    have hbv : b.val < 3 := ZMod.val_lt b
    have hc : c = ((c.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val c).symm
    have hcv : c.val < 3 := ZMod.val_lt c
    rw [hb, hc]
    have hvb : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
    have hvc : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
    rcases hvb with b0 | b1 | b2 <;> rcases hvc with c0 | c1 | c2
    · rw [b0, Nat.cast_zero, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using B5_quad_00
    · rw [b0, Nat.cast_zero, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using B5_quad_01
    · rw [b0, Nat.cast_zero, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using B5_quad_02
    · rw [b1, Nat.cast_one, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using B5_quad_10
    · rw [b1, Nat.cast_one, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using B5_quad_11
    · rw [b1, Nat.cast_one, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using B5_quad_12
    · rw [b2, Nat.cast_ofNat, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using B5_quad_20
    · rw [b2, Nat.cast_ofNat, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using B5_quad_21
    · rw [b2, Nat.cast_ofNat, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using B5_quad_22

end FormalDerivativeParity
