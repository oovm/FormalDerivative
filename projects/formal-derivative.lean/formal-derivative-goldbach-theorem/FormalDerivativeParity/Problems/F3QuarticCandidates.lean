import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.ComputeDegree
import FormalDerivativeParity.Problems.F3TemplateIrreducible

/-!
# 四次切片：两个不可约候选

§7.3 的偶四次分类 $T^4+aT^2+b$ 中，唯一可能不可约的两个候选是
$T^4+T^2+2$ 与 $T^4+2T^2+2$（$b=2,a\ne0$）。本模块机器化：

* **无根性**：在 $\mathbb F_3$ 的全部三个点上取值非零，故无一次因子；
* **无二次因子**：六个可约二次除子用「除子有根 $\Rightarrow$ 被整除者同根」的根技巧排除，
  三个不可约二次除子（$X^2+1$、$X^2+X+2$、$X^2+2X+2$）用 $\mathbb Z[X]$ 余项见证排除
  （沿用 `F3TemplateIrreducible` 的 $p=dq+r+3e$ 传送模板）；
* **不可约性**：由 `irreducible_of_deg4` 组装。

这两个式子是"偶次首一不可约 $\Rightarrow$ 判别式非平方"接口的四次切片的正性候选。
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 2000000

/-- 候选一：$T^4+T^2+2$。 -/
noncomputable def Q41 : (ZMod 3)[X] := X ^ 4 + X ^ 2 + 2

/-- 候选二：$T^4+2T^2+2$。 -/
noncomputable def Q42 : (ZMod 3)[X] := X ^ 4 + 2 * X ^ 2 + 2

/-- $T^4+T^2+2$ 在 $\mathbb F_3$ 上无根。 -/
theorem Q41_no_root : ∀ a : ZMod 3, Q41.eval a ≠ 0 := by
  intro a
  have ha : a = ((a.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val a).symm
  have hv : a.val < 3 := ZMod.val_lt a
  have h0 : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
  rcases h0 with h0 | h1 | h2
  · rw [ha, h0, Nat.cast_zero]
    simp [Q41, Polynomial.eval_add, Polynomial.eval_pow]
    decide
  · rw [ha, h1, Nat.cast_one]
    simp [Q41, Polynomial.eval_add, Polynomial.eval_pow]
    decide
  · rw [ha, h2, Nat.cast_ofNat]
    simp [Q41, Polynomial.eval_add, Polynomial.eval_pow]
    decide

/-- $T^4+2T^2+2$ 在 $\mathbb F_3$ 上无根。 -/
theorem Q42_no_root : ∀ a : ZMod 3, Q42.eval a ≠ 0 := by
  intro a
  have ha : a = ((a.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val a).symm
  have hv : a.val < 3 := ZMod.val_lt a
  have h0 : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
  rcases h0 with h0 | h1 | h2
  · rw [ha, h0, Nat.cast_zero]
    simp [Q42, Polynomial.eval_add, Polynomial.eval_pow]
    decide
  · rw [ha, h1, Nat.cast_one]
    simp [Q42, Polynomial.eval_add, Polynomial.eval_pow]
    decide
  · rw [ha, h2, Nat.cast_ofNat]
    simp [Q42, Polynomial.eval_add, Polynomial.eval_pow]
    decide

/-- 无根 $\Rightarrow$ 无一次因子（候选一）。 -/
theorem Q41_no_linear : ∀ a : ZMod 3, ¬ (X - C a) ∣ Q41 := by
  intro a hdvd
  exact Q41_no_root a ((dvd_iff_isRoot).mp hdvd)

/-- 无根 $\Rightarrow$ 无一次因子（候选二）。 -/
theorem Q42_no_linear : ∀ a : ZMod 3, ¬ (X - C a) ∣ Q42 := by
  intro a hdvd
  exact Q42_no_root a ((dvd_iff_isRoot).mp hdvd)

/-- 若除子在某点取零且它整除 `q`，则 `q` 在该点也取零。 -/
theorem eval_eq_zero_of_dvd_eval_eq_zero {K : Type*} [Field K] {d q : K[X]} {a : K}
    (hd : d ∣ q) (ha : d.eval a = 0) : q.eval a = 0 := by
  obtain ⟨t, rfl⟩ := hd
  rw [Polynomial.eval_mul, ha, zero_mul]

/-- `Q41` 不被 `X^2 + C 0 * X + C 1` 整除。 -/
theorem Q41_quad_01 : ¬ (Polynomial.map I3 (X ^ 2 + 1 : ℤ[X])) ∣ Q41 := by
  have hZ : (X ^ 4 + X ^ 2 + 2 : ℤ[X]) =
      (X ^ 2 + 1) * (X ^ 2) + (2) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 1 : ℤ[X]) = X ^ 2 + (1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q41) (f := Polynomial.map I3 (X ^ 2 + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 2 : ℤ[X]))
    (r := (2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q41] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (2 : ZMod 3) ≠ 0) hc)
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
    have hrM : (2 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q41` 不被 `X^2 + C 1 * X + C 2` 整除。 -/
theorem Q41_quad_12 : ¬ (Polynomial.map I3 (X ^ 2 + X + 2 : ℤ[X])) ∣ Q41 := by
  have hZ : (X ^ 4 + X ^ 2 + 2 : ℤ[X]) =
      (X ^ 2 + X + 2) * (X ^ 2 + 2 * X) + (2 * X + 2) +
        3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-2) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + X + 2 : ℤ[X]) = X ^ 2 + (X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q41) (f := Polynomial.map I3 (X ^ 2 + X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 2 + 2 * X : ℤ[X]))
    (r := (2 * X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q41] using hm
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

/-- `Q41` 不被 `X^2 + C 2 * X + C 2` 整除。 -/
theorem Q41_quad_22 : ¬ (Polynomial.map I3 (X ^ 2 + 2 * X + 2 : ℤ[X])) ∣ Q41 := by
  have hZ : (X ^ 4 + X ^ 2 + 2 : ℤ[X]) =
      (X ^ 2 + 2 * X + 2) * (X ^ 2 + X) + (X + 2) +
        3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-1) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 * X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 * X + 2 : ℤ[X]) = X ^ 2 + (2 * X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q41) (f := Polynomial.map I3 (X ^ 2 + 2 * X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 2 + X : ℤ[X]))
    (r := (X + 2 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q41] using hm
  · intro h
    have hd1 : (X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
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
    have hrM : (X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
    omega

/-- `Q42` 不被 `X^2 + C 0 * X + C 1` 整除。 -/
theorem Q42_quad_01 : ¬ (Polynomial.map I3 (X ^ 2 + 1 : ℤ[X])) ∣ Q42 := by
  have hZ : (X ^ 4 + 2 * X ^ 2 + 2 : ℤ[X]) =
      (X ^ 2 + 1) * (X ^ 2 + 1) + (1) + 3 * (0) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 1 : ℤ[X]) = X ^ 2 + (1) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q42) (f := Polynomial.map I3 (X ^ 2 + 1 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 2 + 1 : ℤ[X]))
    (r := (1 : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q42] using hm
  · intro h
    first
      | (simp at h)
      | (have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
         simp at hc
         exact (by decide : (1 : ZMod 3) ≠ 0) hc)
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
    have hrM : (1 : (ZMod 3)[X]).natDegree = 0 := by simp
    omega

/-- `Q42` 不被 `X^2 + C 1 * X + C 2` 整除。 -/
theorem Q42_quad_12 : ¬ (Polynomial.map I3 (X ^ 2 + X + 2 : ℤ[X])) ∣ Q42 := by
  have hZ : (X ^ 4 + 2 * X ^ 2 + 2 : ℤ[X]) =
      (X ^ 2 + X + 2) * (X ^ 2 + 2 * X + 1) + (X) +
        3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-2) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + X + 2 : ℤ[X]) = X ^ 2 + (X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q42) (f := Polynomial.map I3 (X ^ 2 + X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 2 + 2 * X + 1 : ℤ[X]))
    (r := (X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q42] using hm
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

/-- `Q42` 不被 `X^2 + C 2 * X + C 2` 整除。 -/
theorem Q42_quad_22 : ¬ (Polynomial.map I3 (X ^ 2 + 2 * X + 2 : ℤ[X])) ∣ Q42 := by
  have hZ : (X ^ 4 + 2 * X ^ 2 + 2 : ℤ[X]) =
      (X ^ 2 + 2 * X + 2) * (X ^ 2 + X + 1) + (2 * X) +
        3 * ((-1) * X ^ 3 + (-1) * X ^ 2 + (-2) * X) := by ring
  have hm := congrArg (Polynomial.map I3) hZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_sub, h3map, mul_zero, zero_mul, add_zero] at hm
  have hq : (X ^ 2 + 2 * X + 2 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 2 * X + 2 : ℤ[X]) = X ^ 2 + (2 * X + 2) by ring]
    refine monic_X_pow_add (R := ℤ) ?_
    compute_degree!
  refine not_dvd_of_remainder (p := Q42) (f := Polynomial.map I3 (X ^ 2 + 2 * X + 2 : ℤ[X]))
    (s := Polynomial.map I3 (X ^ 2 + X + 1 : ℤ[X]))
    (r := (2 * X : (ZMod 3)[X])) ?_ ?_ ?_
  · simpa [Q42] using hm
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

/-- `Q41` 首一。 -/
theorem Q41_monic : Q41.Monic := by
  unfold Q41
  rw [show X ^ 4 + X ^ 2 + 2 = X ^ 4 + (X ^ 2 + 2) by ring]
  refine monic_X_pow_add ?_
  compute_degree!

/-- `Q41` 次数 4。 -/
theorem Q41_deg : Q41.natDegree = 4 := by
  unfold Q41
  compute_degree!

/-- `Q42` 首一。 -/
theorem Q42_monic : Q42.Monic := by
  unfold Q42
  rw [show X ^ 4 + 2 * X ^ 2 + 2 = X ^ 4 + (2 * X ^ 2 + 2) by ring]
  refine monic_X_pow_add ?_
  compute_degree!

/-- `Q42` 次数 4。 -/
theorem Q42_deg : Q42.natDegree = 4 := by
  unfold Q42
  compute_degree!

/-- `Q41` 无二次因子：六个可约二次除子由根技巧排除，三个不可约二次除子由余项见证排除。 -/
theorem Q41_no_quad : ∀ b c : ZMod 3, ¬ (X ^ 2 + C b * X + C c) ∣ Q41 := by
  intro b c
  have hb : b = ((b.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val b).symm
  have hbv : b.val < 3 := ZMod.val_lt b
  have hc : c = ((c.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val c).symm
  have hcv : c.val < 3 := ZMod.val_lt c
  rw [hb, hc]
  have hvb : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
  have hvc : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
  rcases hvb with b0 | b1 | b2 <;> rcases hvc with c0 | c1 | c2
  · rw [b0, Nat.cast_zero, c0, Nat.cast_zero]
    intro hdvd
    exact Q41_no_root 0 (eval_eq_zero_of_dvd_eval_eq_zero hdvd (by simp <;> decide))
  · rw [b0, Nat.cast_zero, c1, Nat.cast_one]
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
      Polynomial.C_ofNat, zero_mul, zero_add, add_zero]
      using Q41_quad_01
  · rw [b0, Nat.cast_zero, c2, Nat.cast_ofNat]
    intro hdvd
    exact Q41_no_root 1 (eval_eq_zero_of_dvd_eval_eq_zero hdvd (by simp <;> decide))
  · rw [b1, Nat.cast_one, c0, Nat.cast_zero]
    intro hdvd
    exact Q41_no_root 0 (eval_eq_zero_of_dvd_eval_eq_zero hdvd (by simp <;> decide))
  · rw [b1, Nat.cast_one, c1, Nat.cast_one]
    intro hdvd
    exact Q41_no_root 1 (eval_eq_zero_of_dvd_eval_eq_zero hdvd (by simp <;> decide))
  · rw [b1, Nat.cast_one, c2, Nat.cast_ofNat]
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
      Polynomial.C_ofNat, zero_mul, zero_add, add_zero]
      using Q41_quad_12
  · rw [b2, Nat.cast_ofNat, c0, Nat.cast_zero]
    intro hdvd
    exact Q41_no_root 0 (eval_eq_zero_of_dvd_eval_eq_zero hdvd (by simp <;> decide))
  · rw [b2, Nat.cast_ofNat, c1, Nat.cast_one]
    intro hdvd
    exact Q41_no_root 2 (eval_eq_zero_of_dvd_eval_eq_zero hdvd (by simp <;> decide))
  · rw [b2, Nat.cast_ofNat, c2, Nat.cast_ofNat]
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
      Polynomial.C_ofNat, zero_mul, zero_add, add_zero]
      using Q41_quad_22

/-- `Q42` 无二次因子：六个可约二次除子由根技巧排除，三个不可约二次除子由余项见证排除。 -/
theorem Q42_no_quad : ∀ b c : ZMod 3, ¬ (X ^ 2 + C b * X + C c) ∣ Q42 := by
  intro b c
  have hb : b = ((b.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val b).symm
  have hbv : b.val < 3 := ZMod.val_lt b
  have hc : c = ((c.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val c).symm
  have hcv : c.val < 3 := ZMod.val_lt c
  rw [hb, hc]
  have hvb : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
  have hvc : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
  rcases hvb with b0 | b1 | b2 <;> rcases hvc with c0 | c1 | c2
  · rw [b0, Nat.cast_zero, c0, Nat.cast_zero]
    intro hdvd
    exact Q42_no_root 0 (eval_eq_zero_of_dvd_eval_eq_zero hdvd (by simp <;> decide))
  · rw [b0, Nat.cast_zero, c1, Nat.cast_one]
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
      Polynomial.C_ofNat, zero_mul, zero_add, add_zero]
      using Q42_quad_01
  · rw [b0, Nat.cast_zero, c2, Nat.cast_ofNat]
    intro hdvd
    exact Q42_no_root 1 (eval_eq_zero_of_dvd_eval_eq_zero hdvd (by simp <;> decide))
  · rw [b1, Nat.cast_one, c0, Nat.cast_zero]
    intro hdvd
    exact Q42_no_root 0 (eval_eq_zero_of_dvd_eval_eq_zero hdvd (by simp <;> decide))
  · rw [b1, Nat.cast_one, c1, Nat.cast_one]
    intro hdvd
    exact Q42_no_root 1 (eval_eq_zero_of_dvd_eval_eq_zero hdvd (by simp <;> decide))
  · rw [b1, Nat.cast_one, c2, Nat.cast_ofNat]
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
      Polynomial.C_ofNat, zero_mul, zero_add, add_zero]
      using Q42_quad_12
  · rw [b2, Nat.cast_ofNat, c0, Nat.cast_zero]
    intro hdvd
    exact Q42_no_root 0 (eval_eq_zero_of_dvd_eval_eq_zero hdvd (by simp <;> decide))
  · rw [b2, Nat.cast_ofNat, c1, Nat.cast_one]
    intro hdvd
    exact Q42_no_root 2 (eval_eq_zero_of_dvd_eval_eq_zero hdvd (by simp <;> decide))
  · rw [b2, Nat.cast_ofNat, c2, Nat.cast_ofNat]
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_0, Polynomial.C_1,
      Polynomial.C_ofNat, zero_mul, zero_add, add_zero]
      using Q42_quad_22

/-- **`Q41` 不可约**（偶四次分类的正性候选一）。 -/
theorem Q41_irreducible : Irreducible Q41 :=
  irreducible_of_deg4 Q41_monic Q41_deg Q41_no_linear Q41_no_quad

/-- **`Q42` 不可约**（偶四次分类的正性候选二）。 -/
theorem Q42_irreducible : Irreducible Q42 :=
  irreducible_of_deg4 Q42_monic Q42_deg Q42_no_linear Q42_no_quad

end FormalDerivativeParity
