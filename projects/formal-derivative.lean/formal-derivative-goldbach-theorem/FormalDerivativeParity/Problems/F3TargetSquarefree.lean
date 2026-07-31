import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.Nilpotent
import FormalDerivativeParity.Problems.F3TargetLayer

/-!
# 目标生成层的双平方自由判据

对 $H=TJ+a$（$a=H(0)\ne0$）与 $A_H=T^2J^3$，令

$$P=T^2J^3+U^3,\qquad Q=H^3-P.$$

`F3TargetLayer.target_layer_derivative` 给出 $P'=-TJ^3$、$Q'=TJ^3$。本模块把它推进为
精确的平方自由判据：

* `target_layer_squarefree_P_iff`：
  $P$ 平方自由 $\iff P(0)\ne0\ \land\ \operatorname{gcd}(U,J)=1$；
* `target_layer_squarefree_Q_iff`：
  $Q$ 平方自由 $\iff Q(0)\ne0\ \land\ \operatorname{gcd}(H-U,J)=1$；
* `target_layer_squarefree_pair_iff`：两端同时平方自由
  $\iff U(0)\notin\{0,a\}$ 且 $U$ 与 $a-U$ 都与 $J$ 互素；
* `exists_simultaneous_squarefree`：常数 $U=-a$ 总使两端同时平方自由
  （“每个 $H$ 有一个同时平方自由的参数”）。

这为在 $A_H$ 层寻找双不可约 $U$ 给出机器验证的准入条件：
任何候选必须先满足 $U(0)\notin\{0,a\}$ 与 $\gcd(U(a-U),J)=1$。
-/

namespace FormalDerivativeParity

open Polynomial

section CoprimeHelpers

variable {R : Type*} [CommRing R]

/-- 模去 $y$ 的倍数不改变与 $y$ 的互素性（正向包装）。 -/
theorem isCoprime_add_mul_right_of {x y z : R} (h : IsCoprime x y) :
    IsCoprime (x + y * z) y := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u, v - u * z, by linear_combination huv⟩

end CoprimeHelpers

/-- **$P$ 端的平方自由判据**：$P=T^2J^3+U^3$ 平方自由当且仅当
$P(0)\ne0$ 且 $U$ 与 $J$ 互素。 -/
theorem target_layer_squarefree_P_iff {J U : (ZMod 3)[X]} :
    Squarefree (X ^ 2 * J ^ 3 + U ^ 3) ↔
      (X ^ 2 * J ^ 3 + U ^ 3).eval 0 ≠ 0 ∧ IsCoprime U J := by
  rw [← PerfectField.separable_iff_squarefree]
  have hder : (X ^ 2 * J ^ 3 + U ^ 3).derivative = - (X * J ^ 3) :=
    (target_layer_derivative (J := J) (a := 0) (U := U)).1
  rw [separable_def, hder, IsCoprime.neg_right_iff, IsCoprime.mul_right_iff,
    IsCoprime.pow_right_iff (by norm_num : 0 < 3)]
  have hX : IsCoprime (X ^ 2 * J ^ 3 + U ^ 3) X ↔
      (X ^ 2 * J ^ 3 + U ^ 3).eval 0 ≠ 0 := by
    rw [isCoprime_comm, irreducible_X.coprime_iff_not_dvd, X_dvd_iff, coeff_zero_eq_eval_zero]
  have hJ : IsCoprime (X ^ 2 * J ^ 3 + U ^ 3) J ↔ IsCoprime U J := by
    have hform : X ^ 2 * J ^ 3 + U ^ 3 = U ^ 3 + (X ^ 2 * J ^ 2) * J := by ring
    rw [hform, IsCoprime.add_mul_right_left_iff, IsCoprime.pow_left_iff (by norm_num : 0 < 3)]
  rw [hX, hJ]

/-- **$Q$ 端的平方自由判据**：$Q=H^3-P$（$H=TJ+a$）平方自由当且仅当
$Q(0)\ne0$ 且 $H-U$ 与 $J$ 互素。 -/
theorem target_layer_squarefree_Q_iff {J U : (ZMod 3)[X]} {a : ZMod 3} :
    Squarefree ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)) ↔
      ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).eval 0 ≠ 0 ∧
        IsCoprime (X * J + C a - U) J := by
  rw [← PerfectField.separable_iff_squarefree]
  have hder : ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).derivative = X * J ^ 3 :=
    (target_layer_derivative (J := J) (a := a) (U := U)).2
  rw [separable_def, hder, IsCoprime.mul_right_iff,
    IsCoprime.pow_right_iff (by norm_num : 0 < 3)]
  have hX : IsCoprime ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)) X ↔
      ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).eval 0 ≠ 0 := by
    rw [isCoprime_comm, irreducible_X.coprime_iff_not_dvd, X_dvd_iff, coeff_zero_eq_eval_zero]
  have hJ : IsCoprime ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)) J ↔
      IsCoprime (X * J + C a - U) J := by
    have hform : (X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3) =
        (X * J + C a - U) ^ 3 + (-(X ^ 2 * J ^ 2)) * J := by
      rw [sub_pow_char]
      ring
    rw [hform, IsCoprime.add_mul_right_left_iff, IsCoprime.pow_left_iff (by norm_num : 0 < 3)]
  rw [hX, hJ]

/-- **两端同时平方自由**：$U(0)\notin\{0,a\}$ 且 $U$、$a-U$ 分别与 $J$ 互素。 -/
theorem target_layer_squarefree_pair_iff {J U : (ZMod 3)[X]} {a : ZMod 3} :
    (Squarefree (X ^ 2 * J ^ 3 + U ^ 3) ∧
        Squarefree ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3))) ↔
      (U.eval 0 ≠ 0 ∧ a - U.eval 0 ≠ 0 ∧ IsCoprime U J ∧
        IsCoprime (X * J + C a - U) J) := by
  have hP0 : (X ^ 2 * J ^ 3 + U ^ 3).eval 0 = U.eval 0 := by
    rw [eval_add, eval_mul, eval_pow, eval_X, zero_pow (by norm_num : 2 ≠ 0), zero_mul,
      zero_add]
    exact eval_pow_three U 0
  have hQ0 : ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).eval 0 = a - U.eval 0 := by
    rw [eval_sub, eval_pow]
    have hH : (X * J + C a).eval 0 = a := by simp
    rw [hH, hP0, zmod3_cube_self]
  rw [target_layer_squarefree_P_iff, target_layer_squarefree_Q_iff, hP0, hQ0]
  tauto

/-- 非零常数多项式与任意多项式互素。 -/
theorem isCoprime_C_of_ne_zero {c : ZMod 3} (hc : c ≠ 0) (p : (ZMod 3)[X]) :
    IsCoprime (C c) p := by
  refine ⟨C c⁻¹, 0, ?_⟩
  rw [zero_mul, add_zero, ← C_mul, inv_mul_cancel₀ hc, C_1]

/-- **同时平方自由参数存在**：对任意 $a\ne0$ 与任意 $J$，常数 $U=-a$
使 $P=T^2J^3+U^3$ 与 $Q=(TJ+a)^3-P$ 都平方自由。 -/
theorem exists_simultaneous_squarefree {h : ℕ} (hh : 0 < h) {a : ZMod 3} (ha : a ≠ 0)
    (J : (ZMod 3)[X]) :
    ∃ U : (ZMod 3)[X], U.natDegree < h ∧
      Squarefree (X ^ 2 * J ^ 3 + U ^ 3) ∧
      Squarefree ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)) := by
  have hneg : (-a : ZMod 3) ≠ 0 := neg_ne_zero.mpr ha
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have h2a : (2 : ZMod 3) * a ≠ 0 := mul_ne_zero h2 ha
  have hP0 : (X ^ 2 * J ^ 3 + (C (-a) : (ZMod 3)[X]) ^ 3).eval 0 = -a := by
    rw [eval_add, eval_mul, eval_pow, eval_X, zero_pow (by norm_num : 2 ≠ 0), zero_mul,
      zero_add, eval_pow_three]
    simp
  have hQ0 : (((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + (C (-a) : (ZMod 3)[X]) ^ 3))).eval 0
      = a - (-a) := by
    rw [eval_sub, eval_pow]
    have hH : (X * J + C a).eval 0 = a := by simp
    rw [hH, hP0, zmod3_cube_self]
  refine ⟨C (-a), ?_, ?_, ?_⟩
  · rw [natDegree_C]
    omega
  · rw [target_layer_squarefree_P_iff]
    exact ⟨by rw [hP0]; exact hneg, isCoprime_C_of_ne_zero hneg J⟩
  · rw [target_layer_squarefree_Q_iff]
    constructor
    · rw [hQ0]
      have hd : a - (-a) = 2 * a := by ring
      rw [hd]
      exact h2a
    · have hU : (X * J + C a - C (-a) : (ZMod 3)[X]) = C (2 * a) + X * J := by
        rw [C_neg, sub_neg_eq_add, add_assoc, ← C_add, ← two_mul]
        exact add_comm _ _
      rw [hU, IsCoprime.add_mul_right_left_iff]
      exact isCoprime_C_of_ne_zero h2a J

end FormalDerivativeParity
