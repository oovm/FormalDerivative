import Mathlib.Algebra.Order.Ring.Star
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Nilpotent
import FormalDerivativeParity.Problems.AdditiveObstruction
import FormalDerivativeParity.Problems.F3WindowRuleParts

/-!
# §7.3 由目标生成的导数层：共享参数同余

固定 $\mathbb F_3[T]$，给定首一 $H$（次数 $h$），考察导数层
$$P=A+U^3,\qquad Q=H^3-P.$$
本模块机器化「目标强迫扰动」的第一层内容：

* `eq_of_ne_zero_add_ne_zero`：$\mathbb F_3$ 中两个非零元之和若非零，则二者相等；
* `dvd_X_pow_three_sub_X_of_roots`：$0,1,-1$ 三处取零推出 $T^3-T$ 整除；
* `shared_param_congruence`：两端不可约且 $H$ 在三点非零时，$P(x)=Q(x)=-H(x)$，
  从而 $T^3-T\mid U+A+H$；
* `unique_perturbation_of_deg_le_two`：$h=3$ 时该同余唯一决定 $U$；
* `congruence_root_free`：反向，同余在三点保证两端无底域根；
* `example_congruence` / `example_perturbation_unique` / `example_P` / `example_Q`：
  $H=T^3-T+1$、$A=T^8$ 强迫 $U=-T^2-1$ 的实例；
* `derivative_cube_eq_zero`、`target_layer_derivative`、`monomial_layer_derivative`：
  $A_H=T^2J^3$ 层的共享导数与单项式层的导数不变性。
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 2000000

/-! ## 三点上的加法唯一性 -/

/-- 特征三求值：$(p^3)(x)=p(x)$。 -/
theorem eval_pow_three (p : (ZMod 3)[X]) (x : ZMod 3) : (p ^ 3).eval x = p.eval x := by
  rw [eval_pow]
  exact zmod3_cube_self (p.eval x)

/-- $\mathbb F_3$ 中两个非零元之和若非零，则二者相等。 -/
theorem eq_of_ne_zero_add_ne_zero {u v : ZMod 3} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : u + v ≠ 0) : u = v := by
  have hu2 : u ^ 2 = 1 := by
    have h : u * (u ^ 2 - 1) = 0 := by
      linear_combination zmod3_cube_self u
    rcases mul_eq_zero.mp h with h0 | h0
    · exact absurd h0 hu
    · exact sub_eq_zero.mp h0
  have hv2 : v ^ 2 = 1 := by
    have h : v * (v ^ 2 - 1) = 0 := by
      linear_combination zmod3_cube_self v
    rcases mul_eq_zero.mp h with h0 | h0
    · exact absurd h0 hv
    · exact sub_eq_zero.mp h0
  have h : (u - v) * (u + v) = 0 := by
    have hsq : (u - v) * (u + v) = u ^ 2 - v ^ 2 := by ring
    rw [hsq, hu2, hv2, sub_self]
  rcases mul_eq_zero.mp h with h0 | h0
  · exact sub_eq_zero.mp h0
  · exact absurd h0 huv

/-- 若三次多项式在 $0,1,-1$ 三处取零，则它被 $T^3-T$ 整除。 -/
theorem dvd_X_pow_three_sub_X_of_roots {S : (ZMod 3)[X]}
    (h0 : S.eval 0 = 0) (h1 : S.eval 1 = 0) (hm : S.eval (-1) = 0) :
    (X ^ 3 - X) ∣ S := by
  obtain ⟨R, hR⟩ := (dvd_iff_isRoot (R := ZMod 3) (p := S) (a := 0)).mpr h0
  have hR1 : R.eval 1 = 0 := by
    have h := h1
    rw [hR] at h
    simpa using h
  obtain ⟨R1, hR1'⟩ := (dvd_iff_isRoot (R := ZMod 3) (p := R) (a := 1)).mpr hR1
  have hR2 : R1.eval (-1) = 0 := by
    have h := hm
    rw [hR, hR1'] at h
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_zero] at h
    have h2 : ((-1 : ZMod 3) - 1) = 1 := by decide
    rw [h2] at h
    linear_combination -h
  obtain ⟨R2, hR2'⟩ := (dvd_iff_isRoot (R := ZMod 3) (p := R1) (a := -1)).mpr hR2
  refine ⟨R2, ?_⟩
  rw [hR, hR1', hR2', Polynomial.C_0, Polynomial.C_1]
  have hn : (C (-1) : (ZMod 3)[X]) = -1 := by simp
  rw [hn]
  ring

/-! ## 共享参数同余 -/

/-- **共享参数同余**：若 $P=A+U^3$ 与 $Q=H^3-P$ 都不可约、次数大于一，
且 $H$ 在 $0,1,-1$ 非零，则三点上 $P(x)=Q(x)=-H(x)$，从而 $T^3-T\mid U+A+H$。 -/
theorem shared_param_congruence {H A U : (ZMod 3)[X]}
    (hP : Irreducible (A + U ^ 3)) (hPd : 1 < (A + U ^ 3).natDegree)
    (hQ : Irreducible (H ^ 3 - (A + U ^ 3)))
    (hQd : 1 < (H ^ 3 - (A + U ^ 3)).natDegree)
    (hH0 : H.eval 0 ≠ 0) (hH1 : H.eval 1 ≠ 0) (hHm : H.eval (-1) ≠ 0) :
    (X ^ 3 - X) ∣ (U + A + H) := by
  have hroot : ∀ x : ZMod 3, H.eval x ≠ 0 → (U + A + H).eval x = 0 := by
    intro x hx
    have hPx : (A + U ^ 3).eval x ≠ 0 := no_root_of_irreducible hP hPd x
    have hQx : (H ^ 3 - (A + U ^ 3)).eval x ≠ 0 := no_root_of_irreducible hQ hQd x
    have hsum : (A + U ^ 3).eval x + (H ^ 3 - (A + U ^ 3)).eval x = H.eval x := by
      simp only [eval_add, eval_sub, eval_pow_three]
      ring
    have hne : (A + U ^ 3).eval x + (H ^ 3 - (A + U ^ 3)).eval x ≠ 0 := by
      rw [hsum]
      exact hx
    have heq : (A + U ^ 3).eval x = (H ^ 3 - (A + U ^ 3)).eval x :=
      eq_of_ne_zero_add_ne_zero hPx hQx hne
    have hAU : A.eval x + U.eval x = - H.eval x := by
      have hPH : (A + U ^ 3).eval x = - H.eval x := by
        have h2 : (2 : ZMod 3) * (A + U ^ 3).eval x = H.eval x := by
          rw [two_mul]
          rw [← heq] at hsum
          exact hsum
        have h2' : (2 : ZMod 3) = -1 := by decide
        rw [h2'] at h2
        have hneg := congrArg Neg.neg h2
        simpa using hneg
      rw [← hPH]
      simp only [eval_add, eval_pow_three]
    rw [eval_add, eval_add]
    linear_combination hAU
  exact dvd_X_pow_three_sub_X_of_roots (hroot 0 hH0) (hroot 1 hH1) (hroot (-1) hHm)

/-- $h=3$ 时同余唯一决定扰动：次数 $\le2$ 的两个解相等。 -/
theorem unique_perturbation_of_deg_le_two {p q : (ZMod 3)[X]}
    (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2) (h : (X ^ 3 - X) ∣ (p - q)) :
    p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨r, hr⟩ := h
  rcases eq_or_ne r 0 with hr0 | hr0
  · rw [hr0, mul_zero] at hr
    exact hsub hr
  have hX : (X ^ 3 - X : (ZMod 3)[X]).natDegree = 3 :=
    natDegree_X_pow_sub_X (R := ZMod 3) (by norm_num)
  have hX0 : (X ^ 3 - X : (ZMod 3)[X]) ≠ 0 :=
    X_pow_sub_X_ne_zero (R := ZMod 3) (by norm_num)
  have hdeg : (p - q).natDegree = 3 + r.natDegree := by
    rw [hr, natDegree_mul hX0 hr0, hX]
  have hle : (p - q).natDegree ≤ 2 := le_trans (natDegree_sub_le p q) (max_le hp hq)
  omega

/-- 反向：共享参数同余在三点保证两端无底域根。 -/
theorem congruence_root_free {H A U : (ZMod 3)[X]}
    (hcong : (X ^ 3 - X) ∣ (U + A + H))
    (hH0 : H.eval 0 ≠ 0) (hH1 : H.eval 1 ≠ 0) (hHm : H.eval (-1) ≠ 0) :
    (A + U ^ 3).eval 0 ≠ 0 ∧ (A + U ^ 3).eval 1 ≠ 0 ∧ (A + U ^ 3).eval (-1) ≠ 0 ∧
      (H ^ 3 - (A + U ^ 3)).eval 0 ≠ 0 ∧ (H ^ 3 - (A + U ^ 3)).eval 1 ≠ 0 ∧
      (H ^ 3 - (A + U ^ 3)).eval (-1) ≠ 0 := by
  have hS : ∀ x : ZMod 3, (U + A + H).eval x = 0 := by
    intro x
    obtain ⟨r, hr⟩ := hcong
    rw [hr]
    simp only [eval_mul, eval_sub, eval_X, eval_pow, zmod3_cube_self, sub_self, zero_mul]
  have hP : ∀ x : ZMod 3, (A + U ^ 3).eval x = - H.eval x := by
    intro x
    have h := hS x
    rw [eval_add, eval_add] at h
    simp only [eval_add, eval_pow_three]
    linear_combination h
  have hQ : ∀ x : ZMod 3, (H ^ 3 - (A + U ^ 3)).eval x = - H.eval x := by
    intro x
    rw [eval_sub, eval_pow, zmod3_cube_self (H.eval x), hP x]
    have h2 : ((2 : ZMod 3)) = -1 := by decide
    have : H.eval x - -H.eval x = (2 : ZMod 3) * H.eval x := by ring
    rw [this, h2]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP 0]; simpa using hH0
  · rw [hP 1]; simpa using hH1
  · rw [hP (-1)]; simpa using hHm
  · rw [hQ 0]; simpa using hH0
  · rw [hQ 1]; simpa using hH1
  · rw [hQ (-1)]; simpa using hHm

/-! ## 实例：$H=T^3-T+1$、$A=T^8$ 强迫 $U=-T^2-1$ -/

/-- $U=-T^2-1$、$A=T^8$、$H=T^3-T+1$ 满足共享参数同余。 -/
theorem example_congruence :
    (X ^ 3 - X : (ZMod 3)[X]) ∣ (-(X ^ 2) - 1 + X ^ 8 + (X ^ 3 - X + 1)) := by
  refine ⟨X ^ 5 + X ^ 3 + X + 1, ?_⟩
  ring

/-- $h=3$ 实例的唯一性：满足同余的 $\deg\le2$ 扰动只能是 $U=-T^2-1$。 -/
theorem example_perturbation_unique {U : (ZMod 3)[X]} (hU : U.natDegree ≤ 2)
    (h : (X ^ 3 - X) ∣ (U + X ^ 8 + (X ^ 3 - X + 1))) :
    U = -(X ^ 2) - 1 := by
  have hq : (-(X ^ 2) - 1 : (ZMod 3)[X]).natDegree ≤ 2 := by
    have h1 : (-(X ^ 2) : (ZMod 3)[X]).natDegree ≤ 2 := by
      rw [natDegree_neg]
      simp
    have h2 : (1 : (ZMod 3)[X]).natDegree ≤ 2 := by simp
    exact le_trans (natDegree_sub_le _ _) (max_le h1 h2)
  refine unique_perturbation_of_deg_le_two hU hq ?_
  have heq : U - (-(X ^ 2) - 1) =
      (U + X ^ 8 + (X ^ 3 - X + 1)) -
        (-(X ^ 2) - 1 + X ^ 8 + (X ^ 3 - X + 1)) := by
    ring
  rw [heq]
  exact dvd_sub h example_congruence

/-- 实例的第一端：$P=T^8+T^2(-T^2-1)^3$（特征三下）$=T^8-T^6-1$。 -/
theorem example_P :
    (X ^ 8 + (-(X ^ 2) - 1) ^ 3 : (ZMod 3)[X]) = X ^ 8 - X ^ 6 - 1 := by
  have h : (-(X ^ 2) - 1 : (ZMod 3)[X]) = -(X ^ 2) + (-1) := by ring
  rw [h, add_pow_three]
  ring

/-- 实例的第二端（系数 $2$ 形式）：$(T^3-T+1)^3-P=T^9-T^8+T^6-T^3+2$。 -/
theorem example_Q_two :
    ((X ^ 3 - X + 1) ^ 3 - (X ^ 8 + (-(X ^ 2) - 1) ^ 3) : (ZMod 3)[X]) =
      X ^ 9 - X ^ 8 + X ^ 6 - X ^ 3 + 2 := by
  have h1 : (X ^ 3 - X + 1 : (ZMod 3)[X]) = (X ^ 3 + (-(X)) + 1) := by ring
  rw [h1, add_pow_three, add_pow_three, example_P]
  ring

/-- 实例的第二端：$(T^3-T+1)^3-P=T^9-T^8+T^6-T^3-1$（用 $2=-1$）。 -/
theorem example_Q :
    ((X ^ 3 - X + 1) ^ 3 - (X ^ 8 + (-(X ^ 2) - 1) ^ 3) : (ZMod 3)[X]) =
      X ^ 9 - X ^ 8 + X ^ 6 - X ^ 3 - 1 := by
  rw [example_Q_two]
  linear_combination h2poly

/-! ## 由目标生成的导数层 -/

/-- $\mathbb F_3[X]$ 中常系数 $3$ 为零。 -/
theorem C_three_eq_zero : (C ((3 : ℕ) : ZMod 3) : (ZMod 3)[X]) = 0 := by
  rw [Polynomial.C_eq_natCast]
  exact h3poly

/-- 特征三里任何三次幂的导数为零。 -/
theorem derivative_cube_eq_zero (p : (ZMod 3)[X]) : (p ^ 3).derivative = 0 := by
  rw [derivative_pow, C_three_eq_zero, zero_mul, zero_mul]

/-- **目标生成的导数层**：$H=TJ+a$、$A_H=T^2J^3$ 时，$P=A_H+U^3$ 与 $Q=H^3-P$
满足 $P'=-TJ^3=-Q'$；两端所有可能的重根位置由目标预先决定。 -/
theorem target_layer_derivative {J : (ZMod 3)[X]} {a : ZMod 3} {U : (ZMod 3)[X]} :
    (X ^ 2 * J ^ 3 + U ^ 3).derivative = - (X * J ^ 3) ∧
      ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).derivative = X * J ^ 3 := by
  have hC2 : (C ((2 : ℕ) : ZMod 3) : (ZMod 3)[X]) = -1 := by
    rw [Polynomial.C_eq_natCast]
    exact h2poly
  have hP : (X ^ 2 * J ^ 3 + U ^ 3).derivative = - (X * J ^ 3) := by
    rw [derivative_add, derivative_mul, derivative_X_pow, derivative_cube_eq_zero, mul_zero,
      add_zero, derivative_cube_eq_zero, add_zero, hC2]
    ring
  constructor
  · exact hP
  · have hH : ((X * J + C a) ^ 3 : (ZMod 3)[X]).derivative = 0 :=
      derivative_cube_eq_zero _
    rw [derivative_sub, hH, hP, zero_sub]
    ring

/-- **单项式层导数不变性**：$A=T^{3h-1}$ 时 $P=T^{3h-1}+U^3$ 的导数恒为
$-T^{3h-2}$，不随 $U$ 改变。 -/
theorem monomial_layer_derivative {h : ℕ} (hh : 0 < h) (U : (ZMod 3)[X]) :
    (X ^ (3 * h - 1) + U ^ 3).derivative = - X ^ (3 * h - 2) := by
  have hcast : ((3 * h - 1 : ℕ) : ZMod 3) = -1 := by
    have h1 : 3 * h - 1 = 3 * (h - 1) + 2 := by omega
    rw [h1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have h3 : ((3 : ZMod 3)) = 0 := by decide
    rw [h3, zero_mul, zero_add]
    decide
  have hCneg : (C (-1 : ZMod 3) : (ZMod 3)[X]) = -1 := by
    rw [Polynomial.C_neg, Polynomial.C_1]
  rw [derivative_add, derivative_cube_eq_zero, add_zero, derivative_X_pow, hcast,
    show 3 * h - 1 - 1 = 3 * h - 2 from by omega, hCneg]
  ring

end FormalDerivativeParity
