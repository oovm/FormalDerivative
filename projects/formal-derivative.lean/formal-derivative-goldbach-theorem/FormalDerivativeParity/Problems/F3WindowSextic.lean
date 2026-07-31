import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.ComputeDegree
import FormalDerivativeParity.Problems.F3IrredCriteria
import FormalDerivativeParity.Problems.F3TemplateIrreducible

/-!
# §7.1 窗口目标的三个六次式（正侧不可约性）

18 号蓝图 §7.1：$\mathbb F_3[T]$ 上对 $H^3=x^6+b$（$b\in\{0,1,2\}$），
模板 $P_b$（$b=0,2$ 取 $A_5$，$b=1$ 取 $B_5$）满足 $P_b$ 与 $Q_b=x^6+b-P_b$ 同时不可约。
本模块给出 $Q_0,Q_1,Q_2$ 的不可约性（$P_b$ 侧已在 `F3TemplateIrreducible`）。

路线同模板块：$Q_b=\mathrm{map}\,\pi\,(\mathbb Z\text{ 字面量})$；
每条见证在 $\mathbb Z[X]$ 上给 $p=dq+r+3e$，`ring` 闭合后经 `map` 传送，
`h3map` 消去误差项；除子按线性（3）/二次（9）/三次（27）枚举，
不可约性由 `irreducible_of_deg6` 判定。
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 2000000

/-- `Q0`（$\mathbb Z$ 系数 [2, 0, 0, 1, 2, 2, 1] 之 `map`）。 -/
noncomputable def Q0 : (ZMod 3)[X] :=
  Polynomial.map I3 (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X])

theorem Q0_monic : Q0.Monic := by
  unfold Q0
  have h : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) = X ^ 6 + (2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  exact h.map I3

theorem Q0_deg : Q0.natDegree = 6 := by
  unfold Q0
  have hm : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) = X ^ 6 + (2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  have hz : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]).natDegree = 6 := by compute_degree!
  have hne : I3 (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
    rw [show (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]).leadingCoeff = 1 from hm]
    exact one_ne_zero
  refine natDegree_eq_of_degree_eq_some ?_
  rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
    degree_eq_natDegree hm.ne_zero, hz]

/-- `Q0` 不被 `X - C 0` 整除。 -/
theorem Q0_lin_0 : ¬ (Polynomial.map I3 (X : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X) * (X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + X ^ 2) + (2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X : ℤ[X]).Monic := by
    rw [show (X : ℤ[X]) = X ^ 1 + (0) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + X ^ 2 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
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

/-- `Q0` 不被 `X - C 1` 整除。 -/
theorem Q0_lin_1 : ¬ (Polynomial.map I3 (X + 2 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X + 2) * (X ^ 5 + 2 * X ^ 3) + (2) + 3 * ((-1) * X ^ 3) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X + 2 : ℤ[X]).Monic := by
    rw [show (X + 2 : ℤ[X]) = X ^ 1 + (2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 5 + 2 * X ^ 3 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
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

/-- `Q0` 不被 `X - C 2` 整除。 -/
theorem Q0_lin_2 : ¬ (Polynomial.map I3 (X + 1 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X + 1) * (X ^ 5 + X ^ 4 + X ^ 3) + (2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X + 1 : ℤ[X]).Monic := by
    rw [show (X + 1 : ℤ[X]) = X ^ 1 + (1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 5 + X ^ 4 + X ^ 3 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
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

/-- `Q0` 不被 `X^2 + C 0 * X + C 0` 整除。 -/
theorem Q0_quad_00 : ¬ (Polynomial.map I3 (X ^ 2 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 2) * (X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X) + (2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 : ℤ[X]) = X ^ 2 + (0) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (2 : ZMod 3) ≠ 0) hc)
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
    have hrM : (2 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q0` 不被 `X^2 + C 0 * X + C 1` 整除。 -/
theorem Q0_quad_01 : ¬ (Polynomial.map I3 (X ^ 2 + 1 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 2 + 1) * (X ^ 4 + 2 * X ^ 3 + X ^ 2 + 2 * X + 2) + (X) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 1 : ℤ[X]) = X ^ 2 + (1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 2 + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + 2 * X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]))
    (r := (X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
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
    have hrM : (X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q0` 不被 `X^2 + C 0 * X + C 2` 整除。 -/
theorem Q0_quad_02 : ¬ (Polynomial.map I3 (X ^ 2 + 2 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 2 + 2) * (X ^ 4 + 2 * X ^ 3) + (2) + 3 * ((-1) * X ^ 3) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 : ℤ[X]) = X ^ 2 + (2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 2 + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + 2 * X ^ 3 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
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

/-- `Q0` 不被 `X^2 + C 1 * X + C 0` 整除。 -/
theorem Q0_quad_10 : ¬ (Polynomial.map I3 (X ^ 2 + X : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 2 + X) * (X ^ 4 + X ^ 3 + X ^ 2) + (2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + X : ℤ[X]).Monic := by
    rw [show (X ^ 2 + X : ℤ[X]) = X ^ 2 + (X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 2 + X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + X ^ 3 + X ^ 2 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (2 : ZMod 3) ≠ 0) hc)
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
    have hrM : (2 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q0` 不被 `X^2 + C 1 * X + C 1` 整除。 -/
theorem Q0_quad_11 : ¬ (Polynomial.map I3 (X ^ 2 + X + 1 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3) + (2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + X + 1 : ℤ[X]) = X ^ 2 + (X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 2 + X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + X ^ 3 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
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

/-- `Q0` 不被 `X^2 + C 1 * X + C 2` 整除。 -/
theorem Q0_quad_12 : ¬ (Polynomial.map I3 (X ^ 2 + X + 2 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 2 + X + 2) * (X ^ 4 + X ^ 3 + 2 * X ^ 2 + 2) + (X + 1) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-2) * X ^ 2 + (-1) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + X + 2 : ℤ[X]) = X ^ 2 + (X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 2 + X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]))
    (r := (X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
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
    have hrM : (X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q0` 不被 `X^2 + C 2 * X + C 0` 整除。 -/
theorem Q0_quad_20 : ¬ (Polynomial.map I3 (X ^ 2 + 2 * X : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 2 + 2 * X) * (X ^ 4 + 2 * X ^ 2) + (2) + 3 * ((-1) * X ^ 3) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 * X : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 * X : ℤ[X]) = X ^ 2 + (2 * X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 2 + 2 * X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + 2 * X ^ 2 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (2 : ZMod 3) ≠ 0) hc)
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
    have hrM : (2 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q0` 不被 `X^2 + C 2 * X + C 1` 整除。 -/
theorem Q0_quad_21 : ¬ (Polynomial.map I3 (X ^ 2 + 2 * X + 1 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 2 + 2 * X + 1) * (X ^ 4 + X ^ 2 + 2 * X + 1) + (2 * X + 1) + 3 * ((-1) * X ^ 3 + (-2) * X ^ 2 + (-2) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 * X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 * X + 1 : ℤ[X]) = X ^ 2 + (2 * X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 2 + 2 * X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + X ^ 2 + 2 * X + 1 : ℤ[X]))
    (r := (2 * X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (2 * X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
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
    have hrM : (2 * X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q0` 不被 `X^2 + C 2 * X + C 2` 整除。 -/
theorem Q0_quad_22 : ¬ (Polynomial.map I3 (X ^ 2 + 2 * X + 2 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 2 + 2 * X + 2) * (X ^ 4 + X + 1) + (2 * X) + 3 * ((-1) * X ^ 2 + (-2) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 * X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 * X + 2 : ℤ[X]) = X ^ 2 + (2 * X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 2 + 2 * X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + X + 1 : ℤ[X]))
    (r := (2 * X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (2 * X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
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
    have hrM : (2 * X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 0 * X^2 + C 0 * X + C 0` 整除。 -/
theorem Q0_cub_000 : ¬ (Polynomial.map I3 (X ^ 3 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3) * (X ^ 3 + 2 * X ^ 2 + 2 * X + 1) + (2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 : ℤ[X]).Monic := by
    rw [show (X ^ 3 : ℤ[X]) = X ^ 3 + (0) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (2 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 3 : ℤ[X])).natDegree =
        (X ^ 3 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q0` 不被 `X^3 + C 0 * X^2 + C 0 * X + C 1` 整除。 -/
theorem Q0_cub_001 : ¬ (Polynomial.map I3 (X ^ 3 + 1 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + 1) * (X ^ 3 + 2 * X ^ 2 + 2 * X) + (X ^ 2 + X + 2) + 3 * ((-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 1 : ℤ[X]) = X ^ 3 + (1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]))
    (r := (X ^ 2 + X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 1 : ℤ[X])).natDegree =
        (X ^ 3 + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 0 * X^2 + C 0 * X + C 2` 整除。 -/
theorem Q0_cub_002 : ¬ (Polynomial.map I3 (X ^ 3 + 2 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + 2) * (X ^ 3 + 2 * X ^ 2 + 2 * X + 2) + (2 * X ^ 2 + 2 * X + 1) + 3 * ((-1) * X ^ 3 + (-2) * X ^ 2 + (-2) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 : ℤ[X]) = X ^ 3 + (2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]))
    (r := (2 * X ^ 2 + 2 * X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + 2 * X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 : ℤ[X])).natDegree =
        (X ^ 3 + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + 2 * X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 0 * X^2 + C 1 * X + C 0` 整除。 -/
theorem Q0_cub_010 : ¬ (Polynomial.map I3 (X ^ 3 + X : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + X) * (X ^ 3 + 2 * X ^ 2 + X + 2) + (2 * X ^ 2 + X + 2) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X : ℤ[X]) = X ^ 3 + (X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]))
    (r := (2 * X ^ 2 + X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X : ℤ[X])).natDegree =
        (X ^ 3 + X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 0 * X^2 + C 1 * X + C 1` 整除。 -/
theorem Q0_cub_011 : ¬ (Polynomial.map I3 (X ^ 3 + X + 1 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + X + 1) * (X ^ 3 + 2 * X ^ 2 + X + 1) + (X + 1) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X + 1 : ℤ[X]) = X ^ 3 + (X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]))
    (r := (X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X + 1 : ℤ[X])).natDegree =
        (X ^ 3 + X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 0 * X^2 + C 1 * X + C 2` 整除。 -/
theorem Q0_cub_012 : ¬ (Polynomial.map I3 (X ^ 3 + X + 2 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + X + 2) * (X ^ 3 + 2 * X ^ 2 + X) + (X ^ 2 + X + 2) + 3 * ((-1) * X ^ 3 + (-2) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X + 2 : ℤ[X]) = X ^ 3 + (X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]))
    (r := (X ^ 2 + X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X + 2 : ℤ[X])).natDegree =
        (X ^ 3 + X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 0 * X^2 + C 2 * X + C 0` 整除。 -/
theorem Q0_cub_020 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X) * (X ^ 3 + 2 * X ^ 2) + (2) + 3 * ((-1) * X ^ 3) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X : ℤ[X]) = X ^ 3 + (2 * X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + 2 * X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (2 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q0` 不被 `X^3 + C 0 * X^2 + C 2 * X + C 1` 整除。 -/
theorem Q0_cub_021 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X + 1 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X + 1) * (X ^ 3 + 2 * X ^ 2 + 2) + (X ^ 2 + 2 * X) + 3 * ((-2) * X ^ 3 + (-1) * X ^ 2 + (-2) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X + 1 : ℤ[X]) = X ^ 3 + (2 * X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + 2 * X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]))
    (r := (X ^ 2 + 2 * X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (X ^ 2 + 2 * X : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X + 1 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 + 2 * X : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 0 * X^2 + C 2 * X + C 2` 整除。 -/
theorem Q0_cub_022 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X + 2 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X + 2) * (X ^ 3 + 2 * X ^ 2 + 1) + (2 * X ^ 2 + X) + 3 * ((-2) * X ^ 3 + (-2) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X + 2 : ℤ[X]) = X ^ 3 + (2 * X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + 2 * X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]))
    (r := (2 * X ^ 2 + X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + X : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X + 2 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + X : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 1 * X^2 + C 0 * X + C 0` 整除。 -/
theorem Q0_cub_100 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + X ^ 2) * (X ^ 3 + X ^ 2 + X) + (2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 : ℤ[X]) = X ^ 3 + (X ^ 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + X : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (2 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q0` 不被 `X^3 + C 1 * X^2 + C 0 * X + C 1` 整除。 -/
theorem Q0_cub_101 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + 1 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + 1) * (X ^ 3 + X ^ 2 + X + 2) + (2 * X) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + 1 : ℤ[X]) = X ^ 3 + (X ^ 2 + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]))
    (r := (2 * X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (2 * X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + 1 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 1 * X^2 + C 0 * X + C 2` 整除。 -/
theorem Q0_cub_102 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + 2) * (X ^ 3 + X ^ 2 + X + 1) + (X) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + 2 : ℤ[X]) = X ^ 3 + (X ^ 2 + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]))
    (r := (X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 1 * X^2 + C 1 * X + C 0` 整除。 -/
theorem Q0_cub_110 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + X : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + X) * (X ^ 3 + X ^ 2) + (2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + X : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + X : ℤ[X]) = X ^ 3 + (X ^ 2 + X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (2 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + X : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + X : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q0` 不被 `X^3 + C 1 * X^2 + C 1 * X + C 1` 整除。 -/
theorem Q0_cub_111 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 1 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + X + 1) * (X ^ 3 + X ^ 2 + 2) + (X) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]) = X ^ 3 + (X ^ 2 + X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 : ℤ[X]))
    (r := (X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 1 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 1 * X^2 + C 1 * X + C 2` 整除。 -/
theorem Q0_cub_112 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 2 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + X + 2) * (X ^ 3 + X ^ 2 + 1) + (2 * X) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]) = X ^ 3 + (X ^ 2 + X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + 1 : ℤ[X]))
    (r := (2 * X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (2 * X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 2 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 1 * X^2 + C 2 * X + C 0` 整除。 -/
theorem Q0_cub_120 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + 2 * X) * (X ^ 3 + X ^ 2 + 2 * X) + (2 * X ^ 2 + 2) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-2) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]) = X ^ 3 + (X ^ 2 + 2 * X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]))
    (r := (2 * X ^ 2 + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 1 * X^2 + C 2 * X + C 1` 整除。 -/
theorem Q0_cub_121 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + 2 * X + 1) * (X ^ 3 + X ^ 2 + 2 * X + 2) + (2 * X ^ 2) + 3 * ((-1) * X ^ 4 + (-2) * X ^ 3 + (-3) * X ^ 2 + (-2) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]) = X ^ 3 + (X ^ 2 + 2 * X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]))
    (r := (2 * X ^ 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (2 * X ^ 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 1 * X^2 + C 2 * X + C 2` 整除。 -/
theorem Q0_cub_122 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + 2 * X + 2) * (X ^ 3 + X ^ 2 + 2 * X + 1) + (2 * X ^ 2) + 3 * ((-1) * X ^ 4 + (-2) * X ^ 3 + (-3) * X ^ 2 + (-2) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]) = X ^ 3 + (X ^ 2 + 2 * X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]))
    (r := (2 * X ^ 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (2 * X ^ 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 2 * X^2 + C 0 * X + C 0` 整除。 -/
theorem Q0_cub_200 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2) * (X ^ 3 + 2 * X) + (2) + 3 * ((-1) * X ^ 3) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 : ℤ[X]) = X ^ 3 + (2 * X ^ 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (2 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q0` 不被 `X^3 + C 2 * X^2 + C 0 * X + C 1` 整除。 -/
theorem Q0_cub_201 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + 1) * (X ^ 3 + 2 * X + 2) + (2 * X ^ 2 + X) + 3 * ((-2) * X ^ 3 + (-2) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X + 2 : ℤ[X]))
    (r := (2 * X ^ 2 + X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + X : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + X : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 2 * X^2 + C 0 * X + C 2` 整除。 -/
theorem Q0_cub_202 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + 2) * (X ^ 3 + 2 * X + 1) + (X ^ 2 + 2 * X) + 3 * ((-2) * X ^ 3 + (-1) * X ^ 2 + (-2) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X + 1 : ℤ[X]))
    (r := (X ^ 2 + 2 * X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (X ^ 2 + 2 * X : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 + 2 * X : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 2 * X^2 + C 1 * X + C 0` 整除。 -/
theorem Q0_cub_210 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + X) * (X ^ 3 + X + 2) + (X ^ 2 + X + 2) + 3 * ((-1) * X ^ 3 + (-2) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X + 2 : ℤ[X]))
    (r := (X ^ 2 + X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 2 * X^2 + C 1 * X + C 1` 整除。 -/
theorem Q0_cub_211 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + X + 1) * (X ^ 3 + X + 1) + (X + 1) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X + 1 : ℤ[X]))
    (r := (X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 2 * X^2 + C 1 * X + C 2` 整除。 -/
theorem Q0_cub_212 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + X + 2) * (X ^ 3 + X) + (2 * X ^ 2 + X + 2) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X : ℤ[X]))
    (r := (2 * X ^ 2 + X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 2 * X^2 + C 2 * X + C 0` 整除。 -/
theorem Q0_cub_220 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + 2 * X) * (X ^ 3 + 1) + (X ^ 2 + X + 2) + 3 * ((-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + 2 * X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 1 : ℤ[X]))
    (r := (X ^ 2 + X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q0` 不被 `X^3 + C 2 * X^2 + C 2 * X + C 1` 整除。 -/
theorem Q0_cub_221 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + 2 * X + 1) * (X ^ 3) + (2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + 2 * X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (2 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q0` 不被 `X^3 + C 2 * X^2 + C 2 * X + C 2` 整除。 -/
theorem Q0_cub_222 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X])) ∣ Q0 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + 2 * X + 2) * (X ^ 3 + 2) + (2 * X ^ 2 + 2 * X + 1) + 3 * ((-1) * X ^ 3 + (-2) * X ^ 2 + (-2) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + 2 * X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q0) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 : ℤ[X]))
    (r := (2 * X ^ 2 + 2 * X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q0] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + 2 * X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + 2 * X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- **`Q0` 不可约**（§7.1 窗口目标）。 -/
theorem Q0_irreducible : Irreducible Q0 := by
  refine irreducible_of_deg6 Q0_monic Q0_deg ?_ ?_ ?_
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
        using Q0_lin_0
    · rw [h1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_lin_1
    · rw [h2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_lin_2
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
        using Q0_quad_00
    · rw [b0, Nat.cast_zero, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_quad_01
    · rw [b0, Nat.cast_zero, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_quad_02
    · rw [b1, Nat.cast_one, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_quad_10
    · rw [b1, Nat.cast_one, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_quad_11
    · rw [b1, Nat.cast_one, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_quad_12
    · rw [b2, Nat.cast_ofNat, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_quad_20
    · rw [b2, Nat.cast_ofNat, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_quad_21
    · rw [b2, Nat.cast_ofNat, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_quad_22
  · intro a b c
    have ha : a = ((a.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val a).symm
    have hav : a.val < 3 := ZMod.val_lt a
    have hb : b = ((b.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val b).symm
    have hbv : b.val < 3 := ZMod.val_lt b
    have hc : c = ((c.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val c).symm
    have hcv : c.val < 3 := ZMod.val_lt c
    rw [ha, hb, hc]
    have hva : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
    have hvb : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
    have hvc : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
    rcases hva with a0 | a1 | a2 <;> rcases hvb with b0 | b1 | b2 <;>
      rcases hvc with c0 | c1 | c2
    · rw [a0, Nat.cast_zero, b0, Nat.cast_zero, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_000
    · rw [a0, Nat.cast_zero, b0, Nat.cast_zero, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_001
    · rw [a0, Nat.cast_zero, b0, Nat.cast_zero, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_002
    · rw [a0, Nat.cast_zero, b1, Nat.cast_one, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_010
    · rw [a0, Nat.cast_zero, b1, Nat.cast_one, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_011
    · rw [a0, Nat.cast_zero, b1, Nat.cast_one, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_012
    · rw [a0, Nat.cast_zero, b2, Nat.cast_ofNat, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_020
    · rw [a0, Nat.cast_zero, b2, Nat.cast_ofNat, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_021
    · rw [a0, Nat.cast_zero, b2, Nat.cast_ofNat, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_022
    · rw [a1, Nat.cast_one, b0, Nat.cast_zero, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_100
    · rw [a1, Nat.cast_one, b0, Nat.cast_zero, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_101
    · rw [a1, Nat.cast_one, b0, Nat.cast_zero, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_102
    · rw [a1, Nat.cast_one, b1, Nat.cast_one, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_110
    · rw [a1, Nat.cast_one, b1, Nat.cast_one, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_111
    · rw [a1, Nat.cast_one, b1, Nat.cast_one, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_112
    · rw [a1, Nat.cast_one, b2, Nat.cast_ofNat, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_120
    · rw [a1, Nat.cast_one, b2, Nat.cast_ofNat, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_121
    · rw [a1, Nat.cast_one, b2, Nat.cast_ofNat, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_122
    · rw [a2, Nat.cast_ofNat, b0, Nat.cast_zero, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_200
    · rw [a2, Nat.cast_ofNat, b0, Nat.cast_zero, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_201
    · rw [a2, Nat.cast_ofNat, b0, Nat.cast_zero, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_202
    · rw [a2, Nat.cast_ofNat, b1, Nat.cast_one, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_210
    · rw [a2, Nat.cast_ofNat, b1, Nat.cast_one, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_211
    · rw [a2, Nat.cast_ofNat, b1, Nat.cast_one, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_212
    · rw [a2, Nat.cast_ofNat, b2, Nat.cast_ofNat, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_220
    · rw [a2, Nat.cast_ofNat, b2, Nat.cast_ofNat, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_221
    · rw [a2, Nat.cast_ofNat, b2, Nat.cast_ofNat, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q0_cub_222

/-- `Q1`（$\mathbb Z$ 系数 [2, 2, 0, 2, 1, 2, 1] 之 `map`）。 -/
noncomputable def Q1 : (ZMod 3)[X] :=
  Polynomial.map I3 (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X])

theorem Q1_monic : Q1.Monic := by
  unfold Q1
  have h : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) = X ^ 6 + (2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  exact h.map I3

theorem Q1_deg : Q1.natDegree = 6 := by
  unfold Q1
  have hm : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) = X ^ 6 + (2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  have hz : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]).natDegree = 6 := by compute_degree!
  have hne : I3 (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
    rw [show (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]).leadingCoeff = 1 from hm]
    exact one_ne_zero
  refine natDegree_eq_of_degree_eq_some ?_
  rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
    degree_eq_natDegree hm.ne_zero, hz]

/-- `Q1` 不被 `X - C 0` 整除。 -/
theorem Q1_lin_0 : ¬ (Polynomial.map I3 (X : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X) * (X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X ^ 2 + 2) + (2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X : ℤ[X]).Monic := by
    rw [show (X : ℤ[X]) = X ^ 1 + (0) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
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

/-- `Q1` 不被 `X - C 1` 整除。 -/
theorem Q1_lin_1 : ¬ (Polynomial.map I3 (X + 2 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X + 2) * (X ^ 5 + X ^ 3 + 2) + (1) + 3 * ((-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X + 2 : ℤ[X]).Monic := by
    rw [show (X + 2 : ℤ[X]) = X ^ 1 + (2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 5 + X ^ 3 + 2 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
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

/-- `Q1` 不被 `X - C 2` 整除。 -/
theorem Q1_lin_2 : ¬ (Polynomial.map I3 (X + 1 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X + 1) * (X ^ 5 + X ^ 4 + 2 * X ^ 2 + X + 1) + (1) + 3 * ((-1) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X + 1 : ℤ[X]).Monic := by
    rw [show (X + 1 : ℤ[X]) = X ^ 1 + (1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 5 + X ^ 4 + 2 * X ^ 2 + X + 1 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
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

/-- `Q1` 不被 `X^2 + C 0 * X + C 0` 整除。 -/
theorem Q1_quad_00 : ¬ (Polynomial.map I3 (X ^ 2 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 2) * (X ^ 4 + 2 * X ^ 3 + X ^ 2 + 2 * X) + (2 * X + 2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 : ℤ[X]) = X ^ 2 + (0) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + 2 * X ^ 3 + X ^ 2 + 2 * X : ℤ[X]))
    (r := (2 * X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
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
    have hrM : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q1` 不被 `X^2 + C 0 * X + C 1` 整除。 -/
theorem Q1_quad_01 : ¬ (Polynomial.map I3 (X ^ 2 + 1 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 2 + 1) * (X ^ 4 + 2 * X ^ 3) + (2 * X + 2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 1 : ℤ[X]) = X ^ 2 + (1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 2 + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + 2 * X ^ 3 : ℤ[X]))
    (r := (2 * X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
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

/-- `Q1` 不被 `X^2 + C 0 * X + C 2` 整除。 -/
theorem Q1_quad_02 : ¬ (Polynomial.map I3 (X ^ 2 + 2 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 2 + 2) * (X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X + 2) + (1) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-2) * X ^ 2 + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 : ℤ[X]) = X ^ 2 + (2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 2 + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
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

/-- `Q1` 不被 `X^2 + C 1 * X + C 0` 整除。 -/
theorem Q1_quad_10 : ¬ (Polynomial.map I3 (X ^ 2 + X : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 2 + X) * (X ^ 4 + X ^ 3 + 2 * X + 1) + (X + 2) + 3 * ((-1) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + X : ℤ[X]).Monic := by
    rw [show (X ^ 2 + X : ℤ[X]) = X ^ 2 + (X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 2 + X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + X ^ 3 + 2 * X + 1 : ℤ[X]))
    (r := (X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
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

/-- `Q1` 不被 `X^2 + C 1 * X + C 1` 整除。 -/
theorem Q1_quad_11 : ¬ (Polynomial.map I3 (X ^ 2 + X + 1 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + 2 * X ^ 2 + 2 * X + 2) + (X) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-2) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + X + 1 : ℤ[X]) = X ^ 2 + (X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 2 + X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]))
    (r := (X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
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
    have hrM : (X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q1` 不被 `X^2 + C 1 * X + C 2` 整除。 -/
theorem Q1_quad_12 : ¬ (Polynomial.map I3 (X ^ 2 + X + 2 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 2 + X + 2) * (X ^ 4 + X ^ 3 + X ^ 2 + 2 * X + 2) + (2 * X + 1) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-2) * X ^ 2 + (-2) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + X + 2 : ℤ[X]) = X ^ 2 + (X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 2 + X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]))
    (r := (2 * X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (2 * X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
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
    have hrM : (2 * X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q1` 不被 `X^2 + C 2 * X + C 0` 整除。 -/
theorem Q1_quad_20 : ¬ (Polynomial.map I3 (X ^ 2 + 2 * X : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 2 + 2 * X) * (X ^ 4 + X ^ 2) + (2 * X + 2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 * X : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 * X : ℤ[X]) = X ^ 2 + (2 * X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 2 + 2 * X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + X ^ 2 : ℤ[X]))
    (r := (2 * X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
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

/-- `Q1` 不被 `X^2 + C 2 * X + C 1` 整除。 -/
theorem Q1_quad_21 : ¬ (Polynomial.map I3 (X ^ 2 + 2 * X + 1 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 2 + 2 * X + 1) * (X ^ 4 + 2 * X + 2) + (2 * X) + 3 * ((-2) * X ^ 2 + (-2) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 * X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 * X + 1 : ℤ[X]) = X ^ 2 + (2 * X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 2 + 2 * X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + 2 * X + 2 : ℤ[X]))
    (r := (2 * X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (2 * X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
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
    have hrM : (2 * X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q1` 不被 `X^2 + C 2 * X + C 2` 整除。 -/
theorem Q1_quad_22 : ¬ (Polynomial.map I3 (X ^ 2 + 2 * X + 2 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 2 + 2 * X + 2) * (X ^ 4 + 2 * X ^ 2 + X) + (2) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-2) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 * X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 * X + 2 : ℤ[X]) = X ^ 2 + (2 * X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 2 + 2 * X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + 2 * X ^ 2 + X : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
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

/-- `Q1` 不被 `X^3 + C 0 * X^2 + C 0 * X + C 0` 整除。 -/
theorem Q1_cub_000 : ¬ (Polynomial.map I3 (X ^ 3 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3) * (X ^ 3 + 2 * X ^ 2 + X + 2) + (2 * X + 2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 : ℤ[X]).Monic := by
    rw [show (X ^ 3 : ℤ[X]) = X ^ 3 + (0) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]))
    (r := (2 * X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 : ℤ[X])).natDegree =
        (X ^ 3 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 0 * X^2 + C 0 * X + C 1` 整除。 -/
theorem Q1_cub_001 : ¬ (Polynomial.map I3 (X ^ 3 + 1 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + 1) * (X ^ 3 + 2 * X ^ 2 + X + 1) + (X ^ 2 + X + 1) + 3 * ((-1) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 1 : ℤ[X]) = X ^ 3 + (1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]))
    (r := (X ^ 2 + X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 1 : ℤ[X])).natDegree =
        (X ^ 3 + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 0 * X^2 + C 0 * X + C 2` 整除。 -/
theorem Q1_cub_002 : ¬ (Polynomial.map I3 (X ^ 3 + 2 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + 2) * (X ^ 3 + 2 * X ^ 2 + X) + (2 * X ^ 2 + 2) + 3 * ((-2) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 : ℤ[X]) = X ^ 3 + (2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]))
    (r := (2 * X ^ 2 + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 : ℤ[X])).natDegree =
        (X ^ 3 + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 0 * X^2 + C 1 * X + C 0` 整除。 -/
theorem Q1_cub_010 : ¬ (Polynomial.map I3 (X ^ 3 + X : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + X) * (X ^ 3 + 2 * X ^ 2) + (2 * X + 2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X : ℤ[X]) = X ^ 3 + (X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 : ℤ[X]))
    (r := (2 * X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X : ℤ[X])).natDegree =
        (X ^ 3 + X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 0 * X^2 + C 1 * X + C 1` 整除。 -/
theorem Q1_cub_011 : ¬ (Polynomial.map I3 (X ^ 3 + X + 1 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + X + 1) * (X ^ 3 + 2 * X ^ 2 + 2) + (X ^ 2) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X + 1 : ℤ[X]) = X ^ 3 + (X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]))
    (r := (X ^ 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (X ^ 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X + 1 : ℤ[X])).natDegree =
        (X ^ 3 + X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 0 * X^2 + C 1 * X + C 2` 整除。 -/
theorem Q1_cub_012 : ¬ (Polynomial.map I3 (X ^ 3 + X + 2 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + X + 2) * (X ^ 3 + 2 * X ^ 2 + 1) + (2 * X ^ 2 + X) + 3 * ((-1) * X ^ 3 + (-2) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X + 2 : ℤ[X]) = X ^ 3 + (X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]))
    (r := (2 * X ^ 2 + X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + X : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X + 2 : ℤ[X])).natDegree =
        (X ^ 3 + X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + X : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 0 * X^2 + C 2 * X + C 0` 整除。 -/
theorem Q1_cub_020 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X) * (X ^ 3 + 2 * X ^ 2 + 2 * X + 1) + (2 * X ^ 2 + 2) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-2) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X : ℤ[X]) = X ^ 3 + (2 * X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + 2 * X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]))
    (r := (2 * X ^ 2 + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 0 * X^2 + C 2 * X + C 1` 整除。 -/
theorem Q1_cub_021 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X + 1 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X + 1) * (X ^ 3 + 2 * X ^ 2 + 2 * X) + (2) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-2) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X + 1 : ℤ[X]) = X ^ 3 + (2 * X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + 2 * X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (2 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X + 1 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q1` 不被 `X^3 + C 0 * X^2 + C 2 * X + C 2` 整除。 -/
theorem Q1_cub_022 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X + 2 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X + 2) * (X ^ 3 + 2 * X ^ 2 + 2 * X + 2) + (X ^ 2 + 1) + 3 * ((-1) * X ^ 4 + (-2) * X ^ 3 + (-3) * X ^ 2 + (-2) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X + 2 : ℤ[X]) = X ^ 3 + (2 * X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + 2 * X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]))
    (r := (X ^ 2 + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X + 2 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 1 * X^2 + C 0 * X + C 0` 整除。 -/
theorem Q1_cub_100 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + X ^ 2) * (X ^ 3 + X ^ 2 + 2) + (X ^ 2 + 2 * X + 2) + 3 * ((-1) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 : ℤ[X]) = X ^ 3 + (X ^ 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 : ℤ[X]))
    (r := (X ^ 2 + 2 * X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (X ^ 2 + 2 * X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 + 2 * X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 1 * X^2 + C 0 * X + C 1` 整除。 -/
theorem Q1_cub_101 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + 1 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + 1) * (X ^ 3 + X ^ 2 + 1) + (X ^ 2 + 2 * X + 1) + 3 * ((-1) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + 1 : ℤ[X]) = X ^ 3 + (X ^ 2 + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + 1 : ℤ[X]))
    (r := (X ^ 2 + 2 * X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (X ^ 2 + 2 * X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + 1 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 + 2 * X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 1 * X^2 + C 0 * X + C 2` 整除。 -/
theorem Q1_cub_102 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + 2) * (X ^ 3 + X ^ 2) + (X ^ 2 + 2 * X + 2) + 3 * ((-1) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + 2 : ℤ[X]) = X ^ 3 + (X ^ 2 + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 : ℤ[X]))
    (r := (X ^ 2 + 2 * X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (X ^ 2 + 2 * X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 + 2 * X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 1 * X^2 + C 1 * X + C 0` 整除。 -/
theorem Q1_cub_110 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + X : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + X) * (X ^ 3 + X ^ 2 + 2 * X + 2) + (2 * X ^ 2 + 2) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-2) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + X : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + X : ℤ[X]) = X ^ 3 + (X ^ 2 + X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]))
    (r := (2 * X ^ 2 + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + X : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + X : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 1 * X^2 + C 1 * X + C 1` 整除。 -/
theorem Q1_cub_111 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 1 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + X + 1) * (X ^ 3 + X ^ 2 + 2 * X + 1) + (2 * X ^ 2 + 2 * X + 1) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-2) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]) = X ^ 3 + (X ^ 2 + X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]))
    (r := (2 * X ^ 2 + 2 * X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + 2 * X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 1 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + 2 * X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 1 * X^2 + C 1 * X + C 2` 整除。 -/
theorem Q1_cub_112 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 2 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + X + 2) * (X ^ 3 + X ^ 2 + 2 * X) + (2 * X ^ 2 + X + 2) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-2) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]) = X ^ 3 + (X ^ 2 + X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]))
    (r := (2 * X ^ 2 + X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 2 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 1 * X^2 + C 2 * X + C 0` 整除。 -/
theorem Q1_cub_120 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + 2 * X) * (X ^ 3 + X ^ 2 + X + 2) + (2 * X ^ 2 + X + 2) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-2) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]) = X ^ 3 + (X ^ 2 + 2 * X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]))
    (r := (2 * X ^ 2 + X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 1 * X^2 + C 2 * X + C 1` 整除。 -/
theorem Q1_cub_121 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + 2 * X + 1) * (X ^ 3 + X ^ 2 + X + 1) + (2 * X ^ 2 + 2 * X + 1) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-2) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]) = X ^ 3 + (X ^ 2 + 2 * X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]))
    (r := (2 * X ^ 2 + 2 * X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + 2 * X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + 2 * X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 1 * X^2 + C 2 * X + C 2` 整除。 -/
theorem Q1_cub_122 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + 2 * X + 2) * (X ^ 3 + X ^ 2 + X) + (2 * X ^ 2 + 2) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-2) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]) = X ^ 3 + (X ^ 2 + 2 * X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + X : ℤ[X]))
    (r := (2 * X ^ 2 + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 2 * X^2 + C 0 * X + C 0` 整除。 -/
theorem Q1_cub_200 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2) * (X ^ 3 + X) + (2 * X + 2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 : ℤ[X]) = X ^ 3 + (2 * X ^ 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X : ℤ[X]))
    (r := (2 * X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 2 * X^2 + C 0 * X + C 1` 整除。 -/
theorem Q1_cub_201 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + 1) * (X ^ 3 + X + 2) + (2 * X ^ 2 + X) + 3 * ((-1) * X ^ 3 + (-2) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X + 2 : ℤ[X]))
    (r := (2 * X ^ 2 + X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + X : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + X : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 2 * X^2 + C 0 * X + C 2` 整除。 -/
theorem Q1_cub_202 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + 2) * (X ^ 3 + X + 1) + (X ^ 2) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X + 1 : ℤ[X]))
    (r := (X ^ 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (X ^ 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 2 * X^2 + C 1 * X + C 0` 整除。 -/
theorem Q1_cub_210 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + X) * (X ^ 3 + 2) + (2 * X ^ 2 + 2) + 3 * ((-2) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 : ℤ[X]))
    (r := (2 * X ^ 2 + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 2 * X^2 + C 1 * X + C 1` 整除。 -/
theorem Q1_cub_211 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + X + 1) * (X ^ 3 + 1) + (X ^ 2 + X + 1) + 3 * ((-1) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 1 : ℤ[X]))
    (r := (X ^ 2 + X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 2 * X^2 + C 1 * X + C 2` 整除。 -/
theorem Q1_cub_212 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + X + 2) * (X ^ 3) + (2 * X + 2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 : ℤ[X]))
    (r := (2 * X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 2 * X^2 + C 2 * X + C 0` 整除。 -/
theorem Q1_cub_220 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + 2 * X) * (X ^ 3 + 2 * X + 1) + (2) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-2) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + 2 * X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X + 1 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (2 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q1` 不被 `X^3 + C 2 * X^2 + C 2 * X + C 1` 整除。 -/
theorem Q1_cub_221 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + 2 * X + 1) * (X ^ 3 + 2 * X) + (2 * X ^ 2 + 2) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-2) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + 2 * X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X : ℤ[X]))
    (r := (2 * X ^ 2 + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q1` 不被 `X^3 + C 2 * X^2 + C 2 * X + C 2` 整除。 -/
theorem Q1_cub_222 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X])) ∣ Q1 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X + 2 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + 2 * X + 2) * (X ^ 3 + 2 * X + 2) + (X ^ 2 + 1) + 3 * ((-1) * X ^ 4 + (-2) * X ^ 3 + (-3) * X ^ 2 + (-2) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + 2 * X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q1) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X + 2 : ℤ[X]))
    (r := (X ^ 2 + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q1] using hm
  · intro h
    have hd1 : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- **`Q1` 不可约**（§7.1 窗口目标）。 -/
theorem Q1_irreducible : Irreducible Q1 := by
  refine irreducible_of_deg6 Q1_monic Q1_deg ?_ ?_ ?_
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
        using Q1_lin_0
    · rw [h1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_lin_1
    · rw [h2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_lin_2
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
        using Q1_quad_00
    · rw [b0, Nat.cast_zero, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_quad_01
    · rw [b0, Nat.cast_zero, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_quad_02
    · rw [b1, Nat.cast_one, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_quad_10
    · rw [b1, Nat.cast_one, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_quad_11
    · rw [b1, Nat.cast_one, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_quad_12
    · rw [b2, Nat.cast_ofNat, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_quad_20
    · rw [b2, Nat.cast_ofNat, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_quad_21
    · rw [b2, Nat.cast_ofNat, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_quad_22
  · intro a b c
    have ha : a = ((a.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val a).symm
    have hav : a.val < 3 := ZMod.val_lt a
    have hb : b = ((b.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val b).symm
    have hbv : b.val < 3 := ZMod.val_lt b
    have hc : c = ((c.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val c).symm
    have hcv : c.val < 3 := ZMod.val_lt c
    rw [ha, hb, hc]
    have hva : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
    have hvb : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
    have hvc : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
    rcases hva with a0 | a1 | a2 <;> rcases hvb with b0 | b1 | b2 <;>
      rcases hvc with c0 | c1 | c2
    · rw [a0, Nat.cast_zero, b0, Nat.cast_zero, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_000
    · rw [a0, Nat.cast_zero, b0, Nat.cast_zero, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_001
    · rw [a0, Nat.cast_zero, b0, Nat.cast_zero, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_002
    · rw [a0, Nat.cast_zero, b1, Nat.cast_one, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_010
    · rw [a0, Nat.cast_zero, b1, Nat.cast_one, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_011
    · rw [a0, Nat.cast_zero, b1, Nat.cast_one, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_012
    · rw [a0, Nat.cast_zero, b2, Nat.cast_ofNat, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_020
    · rw [a0, Nat.cast_zero, b2, Nat.cast_ofNat, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_021
    · rw [a0, Nat.cast_zero, b2, Nat.cast_ofNat, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_022
    · rw [a1, Nat.cast_one, b0, Nat.cast_zero, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_100
    · rw [a1, Nat.cast_one, b0, Nat.cast_zero, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_101
    · rw [a1, Nat.cast_one, b0, Nat.cast_zero, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_102
    · rw [a1, Nat.cast_one, b1, Nat.cast_one, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_110
    · rw [a1, Nat.cast_one, b1, Nat.cast_one, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_111
    · rw [a1, Nat.cast_one, b1, Nat.cast_one, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_112
    · rw [a1, Nat.cast_one, b2, Nat.cast_ofNat, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_120
    · rw [a1, Nat.cast_one, b2, Nat.cast_ofNat, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_121
    · rw [a1, Nat.cast_one, b2, Nat.cast_ofNat, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_122
    · rw [a2, Nat.cast_ofNat, b0, Nat.cast_zero, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_200
    · rw [a2, Nat.cast_ofNat, b0, Nat.cast_zero, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_201
    · rw [a2, Nat.cast_ofNat, b0, Nat.cast_zero, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_202
    · rw [a2, Nat.cast_ofNat, b1, Nat.cast_one, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_210
    · rw [a2, Nat.cast_ofNat, b1, Nat.cast_one, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_211
    · rw [a2, Nat.cast_ofNat, b1, Nat.cast_one, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_212
    · rw [a2, Nat.cast_ofNat, b2, Nat.cast_ofNat, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_220
    · rw [a2, Nat.cast_ofNat, b2, Nat.cast_ofNat, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_221
    · rw [a2, Nat.cast_ofNat, b2, Nat.cast_ofNat, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q1_cub_222

/-- `Q2`（$\mathbb Z$ 系数 [1, 0, 0, 1, 2, 2, 1] 之 `map`）。 -/
noncomputable def Q2 : (ZMod 3)[X] :=
  Polynomial.map I3 (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X])

theorem Q2_monic : Q2.Monic := by
  unfold Q2
  have h : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) = X ^ 6 + (2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  exact h.map I3

theorem Q2_deg : Q2.natDegree = 6 := by
  unfold Q2
  have hm : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) = X ^ 6 + (2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  have hz : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]).natDegree = 6 := by compute_degree!
  have hne : I3 (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
    rw [show (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]).leadingCoeff = 1 from hm]
    exact one_ne_zero
  refine natDegree_eq_of_degree_eq_some ?_
  rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
    degree_eq_natDegree hm.ne_zero, hz]

/-- `Q2` 不被 `X - C 0` 整除。 -/
theorem Q2_lin_0 : ¬ (Polynomial.map I3 (X : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X) * (X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + X ^ 2) + (1) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X : ℤ[X]).Monic := by
    rw [show (X : ℤ[X]) = X ^ 1 + (0) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + X ^ 2 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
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

/-- `Q2` 不被 `X - C 1` 整除。 -/
theorem Q2_lin_1 : ¬ (Polynomial.map I3 (X + 2 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X + 2) * (X ^ 5 + 2 * X ^ 3) + (1) + 3 * ((-1) * X ^ 3) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X + 2 : ℤ[X]).Monic := by
    rw [show (X + 2 : ℤ[X]) = X ^ 1 + (2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 5 + 2 * X ^ 3 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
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

/-- `Q2` 不被 `X - C 2` 整除。 -/
theorem Q2_lin_2 : ¬ (Polynomial.map I3 (X + 1 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X + 1) * (X ^ 5 + X ^ 4 + X ^ 3) + (1) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X + 1 : ℤ[X]).Monic := by
    rw [show (X + 1 : ℤ[X]) = X ^ 1 + (1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 5 + X ^ 4 + X ^ 3 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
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

/-- `Q2` 不被 `X^2 + C 0 * X + C 0` 整除。 -/
theorem Q2_quad_00 : ¬ (Polynomial.map I3 (X ^ 2 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 2) * (X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X) + (1) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 : ℤ[X]) = X ^ 2 + (0) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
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

/-- `Q2` 不被 `X^2 + C 0 * X + C 1` 整除。 -/
theorem Q2_quad_01 : ¬ (Polynomial.map I3 (X ^ 2 + 1 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 2 + 1) * (X ^ 4 + 2 * X ^ 3 + X ^ 2 + 2 * X + 2) + (X + 2) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 1 : ℤ[X]) = X ^ 2 + (1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 2 + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + 2 * X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]))
    (r := (X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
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
    have hrM : (X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q2` 不被 `X^2 + C 0 * X + C 2` 整除。 -/
theorem Q2_quad_02 : ¬ (Polynomial.map I3 (X ^ 2 + 2 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 2 + 2) * (X ^ 4 + 2 * X ^ 3) + (1) + 3 * ((-1) * X ^ 3) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 : ℤ[X]) = X ^ 2 + (2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 2 + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + 2 * X ^ 3 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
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

/-- `Q2` 不被 `X^2 + C 1 * X + C 0` 整除。 -/
theorem Q2_quad_10 : ¬ (Polynomial.map I3 (X ^ 2 + X : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 2 + X) * (X ^ 4 + X ^ 3 + X ^ 2) + (1) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + X : ℤ[X]).Monic := by
    rw [show (X ^ 2 + X : ℤ[X]) = X ^ 2 + (X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 2 + X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + X ^ 3 + X ^ 2 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (1 : ZMod 3) ≠ 0) hc)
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
    have hrM : (1 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q2` 不被 `X^2 + C 1 * X + C 1` 整除。 -/
theorem Q2_quad_11 : ¬ (Polynomial.map I3 (X ^ 2 + X + 1 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3) + (1) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + X + 1 : ℤ[X]) = X ^ 2 + (X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 2 + X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + X ^ 3 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (1 : ZMod 3) ≠ 0) hc)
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
    have hrM : (1 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q2` 不被 `X^2 + C 1 * X + C 2` 整除。 -/
theorem Q2_quad_12 : ¬ (Polynomial.map I3 (X ^ 2 + X + 2 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 2 + X + 2) * (X ^ 4 + X ^ 3 + 2 * X ^ 2 + 2) + (X) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-2) * X ^ 2 + (-1) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + X + 2 : ℤ[X]) = X ^ 2 + (X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 2 + X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]))
    (r := (X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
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
    have hrM : (X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q2` 不被 `X^2 + C 2 * X + C 0` 整除。 -/
theorem Q2_quad_20 : ¬ (Polynomial.map I3 (X ^ 2 + 2 * X : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 2 + 2 * X) * (X ^ 4 + 2 * X ^ 2) + (1) + 3 * ((-1) * X ^ 3) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 * X : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 * X : ℤ[X]) = X ^ 2 + (2 * X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 2 + 2 * X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + 2 * X ^ 2 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (1 : ZMod 3) ≠ 0) hc)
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
    have hrM : (1 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q2` 不被 `X^2 + C 2 * X + C 1` 整除。 -/
theorem Q2_quad_21 : ¬ (Polynomial.map I3 (X ^ 2 + 2 * X + 1 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 2 + 2 * X + 1) * (X ^ 4 + X ^ 2 + 2 * X + 1) + (2 * X) + 3 * ((-1) * X ^ 3 + (-2) * X ^ 2 + (-2) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 * X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 * X + 1 : ℤ[X]) = X ^ 2 + (2 * X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 2 + 2 * X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + X ^ 2 + 2 * X + 1 : ℤ[X]))
    (r := (2 * X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (2 * X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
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
    have hrM : (2 * X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q2` 不被 `X^2 + C 2 * X + C 2` 整除。 -/
theorem Q2_quad_22 : ¬ (Polynomial.map I3 (X ^ 2 + 2 * X + 2 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 2 + 2 * X + 2) * (X ^ 4 + X + 1) + (2 * X + 2) + 3 * ((-1) * X ^ 2 + (-2) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 * X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 * X + 2 : ℤ[X]) = X ^ 2 + (2 * X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 2 + 2 * X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 4 + X + 1 : ℤ[X]))
    (r := (2 * X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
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
    have hrM : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 0 * X^2 + C 0 * X + C 0` 整除。 -/
theorem Q2_cub_000 : ¬ (Polynomial.map I3 (X ^ 3 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3) * (X ^ 3 + 2 * X ^ 2 + 2 * X + 1) + (1) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 : ℤ[X]).Monic := by
    rw [show (X ^ 3 : ℤ[X]) = X ^ 3 + (0) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (1 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 3 : ℤ[X])).natDegree =
        (X ^ 3 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (1 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q2` 不被 `X^3 + C 0 * X^2 + C 0 * X + C 1` 整除。 -/
theorem Q2_cub_001 : ¬ (Polynomial.map I3 (X ^ 3 + 1 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + 1) * (X ^ 3 + 2 * X ^ 2 + 2 * X) + (X ^ 2 + X + 1) + 3 * ((-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 1 : ℤ[X]) = X ^ 3 + (1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]))
    (r := (X ^ 2 + X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 1 : ℤ[X])).natDegree =
        (X ^ 3 + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 0 * X^2 + C 0 * X + C 2` 整除。 -/
theorem Q2_cub_002 : ¬ (Polynomial.map I3 (X ^ 3 + 2 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + 2) * (X ^ 3 + 2 * X ^ 2 + 2 * X + 2) + (2 * X ^ 2 + 2 * X) + 3 * ((-1) * X ^ 3 + (-2) * X ^ 2 + (-2) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 : ℤ[X]) = X ^ 3 + (2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]))
    (r := (2 * X ^ 2 + 2 * X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + 2 * X : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 : ℤ[X])).natDegree =
        (X ^ 3 + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + 2 * X : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 0 * X^2 + C 1 * X + C 0` 整除。 -/
theorem Q2_cub_010 : ¬ (Polynomial.map I3 (X ^ 3 + X : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + X) * (X ^ 3 + 2 * X ^ 2 + X + 2) + (2 * X ^ 2 + X + 1) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X : ℤ[X]) = X ^ 3 + (X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]))
    (r := (2 * X ^ 2 + X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X : ℤ[X])).natDegree =
        (X ^ 3 + X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 0 * X^2 + C 1 * X + C 1` 整除。 -/
theorem Q2_cub_011 : ¬ (Polynomial.map I3 (X ^ 3 + X + 1 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + X + 1) * (X ^ 3 + 2 * X ^ 2 + X + 1) + (X) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X + 1 : ℤ[X]) = X ^ 3 + (X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]))
    (r := (X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X + 1 : ℤ[X])).natDegree =
        (X ^ 3 + X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 0 * X^2 + C 1 * X + C 2` 整除。 -/
theorem Q2_cub_012 : ¬ (Polynomial.map I3 (X ^ 3 + X + 2 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + X + 2) * (X ^ 3 + 2 * X ^ 2 + X) + (X ^ 2 + X + 1) + 3 * ((-1) * X ^ 3 + (-2) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X + 2 : ℤ[X]) = X ^ 3 + (X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]))
    (r := (X ^ 2 + X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X + 2 : ℤ[X])).natDegree =
        (X ^ 3 + X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 0 * X^2 + C 2 * X + C 0` 整除。 -/
theorem Q2_cub_020 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + 2 * X) * (X ^ 3 + 2 * X ^ 2) + (1) + 3 * ((-1) * X ^ 3) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X : ℤ[X]) = X ^ 3 + (2 * X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + 2 * X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (1 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (1 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q2` 不被 `X^3 + C 0 * X^2 + C 2 * X + C 1` 整除。 -/
theorem Q2_cub_021 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X + 1 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + 2 * X + 1) * (X ^ 3 + 2 * X ^ 2 + 2) + (X ^ 2 + 2 * X + 2) + 3 * ((-2) * X ^ 3 + (-1) * X ^ 2 + (-2) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X + 1 : ℤ[X]) = X ^ 3 + (2 * X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + 2 * X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]))
    (r := (X ^ 2 + 2 * X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (X ^ 2 + 2 * X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X + 1 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 + 2 * X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 0 * X^2 + C 2 * X + C 2` 整除。 -/
theorem Q2_cub_022 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X + 2 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + 2 * X + 2) * (X ^ 3 + 2 * X ^ 2 + 1) + (2 * X ^ 2 + X + 2) + 3 * ((-2) * X ^ 3 + (-2) * X ^ 2 + (-1) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X + 2 : ℤ[X]) = X ^ 3 + (2 * X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + 2 * X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]))
    (r := (2 * X ^ 2 + X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X + 2 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 1 * X^2 + C 0 * X + C 0` 整除。 -/
theorem Q2_cub_100 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + X ^ 2) * (X ^ 3 + X ^ 2 + X) + (1) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 : ℤ[X]) = X ^ 3 + (X ^ 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + X : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (1 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (1 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q2` 不被 `X^3 + C 1 * X^2 + C 0 * X + C 1` 整除。 -/
theorem Q2_cub_101 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + 1 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + 1) * (X ^ 3 + X ^ 2 + X + 2) + (2 * X + 2) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + 1 : ℤ[X]) = X ^ 3 + (X ^ 2 + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]))
    (r := (2 * X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + 1 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 1 * X^2 + C 0 * X + C 2` 整除。 -/
theorem Q2_cub_102 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + 2) * (X ^ 3 + X ^ 2 + X + 1) + (X + 2) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + 2 : ℤ[X]) = X ^ 3 + (X ^ 2 + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]))
    (r := (X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 1 * X^2 + C 1 * X + C 0` 整除。 -/
theorem Q2_cub_110 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + X : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + X) * (X ^ 3 + X ^ 2) + (1) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + X : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + X : ℤ[X]) = X ^ 3 + (X ^ 2 + X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (1 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + X : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + X : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (1 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q2` 不被 `X^3 + C 1 * X^2 + C 1 * X + C 1` 整除。 -/
theorem Q2_cub_111 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 1 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + X + 1) * (X ^ 3 + X ^ 2 + 2) + (X + 2) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]) = X ^ 3 + (X ^ 2 + X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 : ℤ[X]))
    (r := (X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 1 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 1 * X^2 + C 1 * X + C 2` 整除。 -/
theorem Q2_cub_112 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 2 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + X + 2) * (X ^ 3 + X ^ 2 + 1) + (2 * X + 2) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]) = X ^ 3 + (X ^ 2 + X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + 1 : ℤ[X]))
    (r := (2 * X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + X + 2 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + X + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 1 * X^2 + C 2 * X + C 0` 整除。 -/
theorem Q2_cub_120 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + 2 * X) * (X ^ 3 + X ^ 2 + 2 * X) + (2 * X ^ 2 + 1) + 3 * ((-1) * X ^ 4 + (-1) * X ^ 3 + (-2) * X ^ 2) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]) = X ^ 3 + (X ^ 2 + 2 * X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]))
    (r := (2 * X ^ 2 + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + 2 * X : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 1 * X^2 + C 2 * X + C 1` 整除。 -/
theorem Q2_cub_121 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + 2 * X + 1) * (X ^ 3 + X ^ 2 + 2 * X + 2) + (2 * X ^ 2 + 2) + 3 * ((-1) * X ^ 4 + (-2) * X ^ 3 + (-3) * X ^ 2 + (-2) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]) = X ^ 3 + (X ^ 2 + 2 * X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]))
    (r := (2 * X ^ 2 + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 1 * X^2 + C 2 * X + C 2` 整除。 -/
theorem Q2_cub_122 : ¬ (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + X ^ 2 + 2 * X + 2) * (X ^ 3 + X ^ 2 + 2 * X + 1) + (2 * X ^ 2 + 2) + 3 * ((-1) * X ^ 4 + (-2) * X ^ 3 + (-3) * X ^ 2 + (-2) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]) = X ^ 3 + (X ^ 2 + 2 * X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 1 : ℤ[X]))
    (r := (2 * X ^ 2 + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X])).natDegree =
        (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + X ^ 2 + 2 * X + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 2 * X^2 + C 0 * X + C 0` 整除。 -/
theorem Q2_cub_200 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2) * (X ^ 3 + 2 * X) + (1) + 3 * ((-1) * X ^ 3) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 : ℤ[X]) = X ^ 3 + (2 * X ^ 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (1 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (1 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q2` 不被 `X^3 + C 2 * X^2 + C 0 * X + C 1` 整除。 -/
theorem Q2_cub_201 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + 1) * (X ^ 3 + 2 * X + 2) + (2 * X ^ 2 + X + 2) + 3 * ((-2) * X ^ 3 + (-2) * X ^ 2 + (-1) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X + 2 : ℤ[X]))
    (r := (2 * X ^ 2 + X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 2 * X^2 + C 0 * X + C 2` 整除。 -/
theorem Q2_cub_202 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + 2) * (X ^ 3 + 2 * X + 1) + (X ^ 2 + 2 * X + 2) + 3 * ((-2) * X ^ 3 + (-1) * X ^ 2 + (-2) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 * X + 1 : ℤ[X]))
    (r := (X ^ 2 + 2 * X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (X ^ 2 + 2 * X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 + 2 * X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 2 * X^2 + C 1 * X + C 0` 整除。 -/
theorem Q2_cub_210 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + X) * (X ^ 3 + X + 2) + (X ^ 2 + X + 1) + 3 * ((-1) * X ^ 3 + (-2) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X + 2 : ℤ[X]))
    (r := (X ^ 2 + X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + X : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 2 * X^2 + C 1 * X + C 1` 整除。 -/
theorem Q2_cub_211 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + X + 1) * (X ^ 3 + X + 1) + (X) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X + 1 : ℤ[X]))
    (r := (X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 2 * X^2 + C 1 * X + C 2` 整除。 -/
theorem Q2_cub_212 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + X + 2) * (X ^ 3 + X) + (2 * X ^ 2 + X + 1) + 3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + X : ℤ[X]))
    (r := (2 * X ^ 2 + X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + X + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 2 * X^2 + C 2 * X + C 0` 整除。 -/
theorem Q2_cub_220 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + 2 * X) * (X ^ 3 + 1) + (X ^ 2 + X + 1) + 3 * ((-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + 2 * X) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 1 : ℤ[X]))
    (r := (X ^ 2 + X + 1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + 2 * X : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- `Q2` 不被 `X^3 + C 2 * X^2 + C 2 * X + C 1` 整除。 -/
theorem Q2_cub_221 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + 2 * X + 1) * (X ^ 3) + (1) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + 2 * X + 1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (1 : ZMod 3) ≠ 0) hc)
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (1 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q2` 不被 `X^3 + C 2 * X^2 + C 2 * X + C 2` 整除。 -/
theorem Q2_cub_222 : ¬ (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X])) ∣ Q2 := by
  have hZ : (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 1 : ℤ[X]) =
      (X ^ 3 + 2 * X ^ 2 + 2 * X + 2) * (X ^ 3 + 2) + (2 * X ^ 2 + 2 * X) + 3 * ((-1) * X ^ 3 + (-2) * X ^ 2 + (-2) * X + (-1)) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]) = X ^ 3 + (2 * X ^ 2 + 2 * X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q2) (f := Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 3 + 2 : ℤ[X]))
    (r := (2 * X ^ 2 + 2 * X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q2] using hm
  · intro h
    have hd1 : (2 * X ^ 2 + 2 * X : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [h] at hd1
    simp at hd1
  · have hd : (Polynomial.map I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X])).natDegree =
        (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]).natDegree := by
      have hne : I3 (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]).leadingCoeff ≠ 0 := by
        rw [show (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]).leadingCoeff = 1 from hq]
        exact one_ne_zero
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
        degree_eq_natDegree hq.ne_zero]
    have hdD : (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hd, hdD]
    have hrM : (2 * X ^ 2 + 2 * X : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega

/-- **`Q2` 不可约**（§7.1 窗口目标）。 -/
theorem Q2_irreducible : Irreducible Q2 := by
  refine irreducible_of_deg6 Q2_monic Q2_deg ?_ ?_ ?_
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
        using Q2_lin_0
    · rw [h1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_lin_1
    · rw [h2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_lin_2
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
        using Q2_quad_00
    · rw [b0, Nat.cast_zero, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_quad_01
    · rw [b0, Nat.cast_zero, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_quad_02
    · rw [b1, Nat.cast_one, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_quad_10
    · rw [b1, Nat.cast_one, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_quad_11
    · rw [b1, Nat.cast_one, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_quad_12
    · rw [b2, Nat.cast_ofNat, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_quad_20
    · rw [b2, Nat.cast_ofNat, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_quad_21
    · rw [b2, Nat.cast_ofNat, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_quad_22
  · intro a b c
    have ha : a = ((a.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val a).symm
    have hav : a.val < 3 := ZMod.val_lt a
    have hb : b = ((b.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val b).symm
    have hbv : b.val < 3 := ZMod.val_lt b
    have hc : c = ((c.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val c).symm
    have hcv : c.val < 3 := ZMod.val_lt c
    rw [ha, hb, hc]
    have hva : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
    have hvb : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
    have hvc : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
    rcases hva with a0 | a1 | a2 <;> rcases hvb with b0 | b1 | b2 <;>
      rcases hvc with c0 | c1 | c2
    · rw [a0, Nat.cast_zero, b0, Nat.cast_zero, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_000
    · rw [a0, Nat.cast_zero, b0, Nat.cast_zero, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_001
    · rw [a0, Nat.cast_zero, b0, Nat.cast_zero, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_002
    · rw [a0, Nat.cast_zero, b1, Nat.cast_one, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_010
    · rw [a0, Nat.cast_zero, b1, Nat.cast_one, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_011
    · rw [a0, Nat.cast_zero, b1, Nat.cast_one, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_012
    · rw [a0, Nat.cast_zero, b2, Nat.cast_ofNat, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_020
    · rw [a0, Nat.cast_zero, b2, Nat.cast_ofNat, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_021
    · rw [a0, Nat.cast_zero, b2, Nat.cast_ofNat, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_022
    · rw [a1, Nat.cast_one, b0, Nat.cast_zero, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_100
    · rw [a1, Nat.cast_one, b0, Nat.cast_zero, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_101
    · rw [a1, Nat.cast_one, b0, Nat.cast_zero, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_102
    · rw [a1, Nat.cast_one, b1, Nat.cast_one, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_110
    · rw [a1, Nat.cast_one, b1, Nat.cast_one, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_111
    · rw [a1, Nat.cast_one, b1, Nat.cast_one, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_112
    · rw [a1, Nat.cast_one, b2, Nat.cast_ofNat, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_120
    · rw [a1, Nat.cast_one, b2, Nat.cast_ofNat, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_121
    · rw [a1, Nat.cast_one, b2, Nat.cast_ofNat, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_122
    · rw [a2, Nat.cast_ofNat, b0, Nat.cast_zero, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_200
    · rw [a2, Nat.cast_ofNat, b0, Nat.cast_zero, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_201
    · rw [a2, Nat.cast_ofNat, b0, Nat.cast_zero, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_202
    · rw [a2, Nat.cast_ofNat, b1, Nat.cast_one, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_210
    · rw [a2, Nat.cast_ofNat, b1, Nat.cast_one, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_211
    · rw [a2, Nat.cast_ofNat, b1, Nat.cast_one, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_212
    · rw [a2, Nat.cast_ofNat, b2, Nat.cast_ofNat, c0, Nat.cast_zero]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_220
    · rw [a2, Nat.cast_ofNat, b2, Nat.cast_ofNat, c1, Nat.cast_one]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_221
    · rw [a2, Nat.cast_ofNat, b2, Nat.cast_ofNat, c2, Nat.cast_ofNat]
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
        Polynomial.C_ofNat, h2poly, sub_eq_add_neg, zero_mul, zero_add, add_zero]
        using Q2_cub_222

end FormalDerivativeParity
