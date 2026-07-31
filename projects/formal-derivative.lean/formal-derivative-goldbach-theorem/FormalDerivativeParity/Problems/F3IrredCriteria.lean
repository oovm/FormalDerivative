import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# 五次/六次不可约判据与带余除法见证工具（§7.1 机器化前置块）

18 号蓝图 §7.1 要把 $(5,6)$ 窗口模板的不可约性机器化。`ZMod 3` 上的多项式算术
在本版 mathlib 整体不可计算（`AddMonoidAlgebra.semiring` 为 `noncomputable`），
`decide`/`native_decide` 均失败；因此不可约性只能走「小因子排除」路线。本模块
固化该路线的**通用判据**，与具体见证（下批交付）解耦：

* `not_dvd_of_remainder`：$p=fs+r$、$r\ne0$、$\deg r<\deg f$ $\Rightarrow$ $f\nmid p$；
* `monic_deg_one_eq` / `monic_deg_two_eq` / `monic_deg_three_eq`：首一 $d$ 次式
  （$d\le3$）的系数形式；
* `irreducible_of_deg5` / `irreducible_of_deg6`：首一、次数 5（或 6）、无一次因子、
  无二次因子（六次再加无三次因子）$\Rightarrow$ 不可约，
  经 `Polynomial.irreducible_iff_lt_natDegree_lt` 判定。

余项次数/非零的数值判定工具同时给出（一次式、二次式、三次式形式）。
-/

namespace FormalDerivativeParity

open Polynomial

/-- $\mathbb F_3[X]$ 中 $3=0$（数值层 `ring`/`norm_num` 不归约 ZMod 系数，需显式改写）。 -/
theorem h3poly : (3 : (ZMod 3)[X]) = 0 := by
  have h : (3 : ZMod 3) = 0 := by decide
  rw [show (3 : (ZMod 3)[X]) = C (3 : ZMod 3) from (Polynomial.C_eq_natCast 3).symm, h,
    Polynomial.C_0]

/-- 带余除法剩余项判据：$p=fs+r$、$r\ne0$、$\deg r<\deg f$ 推出 $f\nmid p$。 -/
theorem not_dvd_of_remainder {K : Type*} [Field K] {p f s r : K[X]}
    (hp : p = f * s + r) (hr : r ≠ 0) (hrdeg : r.natDegree < f.natDegree) :
    ¬ f ∣ p := by
  intro hdvd
  have hfr : f ∣ r := by
    have : r = p - f * s := by rw [hp]; ring
    rw [this]
    exact dvd_sub hdvd (dvd_mul_right f s)
  obtain ⟨t, ht⟩ := hfr
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [zero_mul] at ht
    exact hr ht
  rcases eq_or_ne t 0 with h0 | h0
  · rw [h0, mul_zero] at ht
    exact hr ht
  · rw [ht, natDegree_mul hf0 h0] at hrdeg
    omega

/-- 一次式余项次数上界。 -/
theorem natDegree_linear_lt_two {a b : ZMod 3} :
    (C a * X + C b : (ZMod 3)[X]).natDegree < 2 := by
  have h1 : (C a * X : (ZMod 3)[X]).natDegree ≤ 1 := by
    calc (C a * X : (ZMod 3)[X]).natDegree ≤ (C a).natDegree + X.natDegree := natDegree_mul_le
      _ ≤ 0 + 1 := by simp
      _ = 1 := by norm_num
  have h2 : (C b : (ZMod 3)[X]).natDegree ≤ 0 := by simp
  have := natDegree_add_le (C a * X : (ZMod 3)[X]) (C b)
  omega

/-- 二次式余项次数上界。 -/
theorem natDegree_quad_lt_three {a b c : ZMod 3} :
    (C a * X ^ 2 + C b * X + C c : (ZMod 3)[X]).natDegree < 3 := by
  have h1 : (C a * X ^ 2 : (ZMod 3)[X]).natDegree ≤ 2 := by
    calc (C a * X ^ 2 : (ZMod 3)[X]).natDegree ≤ (C a).natDegree + (X ^ 2).natDegree :=
          natDegree_mul_le
      _ ≤ 0 + 2 := by simp
      _ = 2 := by norm_num
  have h2 : (C b * X + C c : (ZMod 3)[X]).natDegree ≤ 1 := by
    have hb : (C b * X : (ZMod 3)[X]).natDegree ≤ 1 := by
      calc (C b * X : (ZMod 3)[X]).natDegree ≤ (C b).natDegree + X.natDegree := natDegree_mul_le
        _ ≤ 0 + 1 := by simp
        _ = 1 := by norm_num
    have hc : (C c : (ZMod 3)[X]).natDegree ≤ 0 := by simp
    have := natDegree_add_le (C b * X : (ZMod 3)[X]) (C c)
    omega
  rw [add_assoc]
  have hsum := natDegree_add_le (C a * X ^ 2 : (ZMod 3)[X]) (C b * X + C c : (ZMod 3)[X])
  have hle : max (C a * X ^ 2 : (ZMod 3)[X]).natDegree
      (C b * X + C c : (ZMod 3)[X]).natDegree ≤ 2 := max_le h1 (by omega)
  omega

/-- 一次式余项非零（由首系数）。 -/
theorem linear_ne_zero_of_coeff_one {a b : ZMod 3} (ha : a ≠ 0) :
    (C a * X + C b : (ZMod 3)[X]) ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : (ZMod 3)[X] => p.coeff 1) h
  simp at h1
  exact ha h1

/-- 二次式余项非零（由二次系数）。 -/
theorem quad_ne_zero_of_coeff_two {a b c : ZMod 3} (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c : (ZMod 3)[X]) ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : (ZMod 3)[X] => p.coeff 2) h
  simp at h1
  exact ha h1

/-- 首一一次式的系数形式。 -/
theorem monic_deg_one_eq {K : Type*} [Field K] {q : K[X]} (hq : q.Monic)
    (hd : q.natDegree = 1) : q = X + C (q.coeff 0) := by
  ext n
  rcases n with _ | _ | k
  · simp
  · have h1 : q.coeff 1 = 1 := by
      rw [← hd]; exact hq.coeff_natDegree
    rw [h1]; simp
  · have h0 : q.coeff (k + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]; simp [Polynomial.coeff_X]

/-- 首一二次式的系数形式。 -/
theorem monic_deg_two_eq {K : Type*} [Field K] {q : K[X]} (hq : q.Monic)
    (hd : q.natDegree = 2) : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | k
  · simp
  · simp
  · have h2 : q.coeff 2 = 1 := by
      rw [← hd]; exact hq.coeff_natDegree
    rw [h2]; simp
  · have h0 : q.coeff (k + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]; simp [Polynomial.coeff_X_pow]

/-- 首一三次式的系数形式。 -/
theorem monic_deg_three_eq {K : Type*} [Field K] {q : K[X]} (hq : q.Monic)
    (hd : q.natDegree = 3) : q = X ^ 3 + C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | _ | k
  · simp
  · simp
  · simp
  · have h3 : q.coeff 3 = 1 := by
      rw [← hd]; exact hq.coeff_natDegree
    rw [h3]; simp
  · have h0 : q.coeff (k + 4) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]; simp [Polynomial.coeff_X_pow]

/-- **四次式不可约判据**：首一、次数 4、无一次因子、无二次因子。 -/
theorem irreducible_of_deg4 {K : Type*} [Field K] {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = 4)
    (hlin : ∀ a : K, ¬ (X - C a) ∣ p)
    (hquad : ∀ b c : K, ¬ (X ^ 2 + C b * X + C c) ∣ p) :
    Irreducible p := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpu : ¬ IsUnit p := by
    intro hu
    have h0 : p.degree = 0 := (isUnit_iff_degree_eq_zero (R := K)).mp hu
    have h1 : p.natDegree = 0 := natDegree_eq_of_degree_eq_some h0
    omega
  rw [Polynomial.irreducible_iff_lt_natDegree_lt hp0 hpu]
  intro q hqmon hqdeg hdvd
  rw [Finset.mem_Ioc, hdeg] at hqdeg
  norm_num at hqdeg
  have h2 : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases h2 with h1 | h2
  · have hq : q = X - C (-(q.coeff 0)) := by
      rw [monic_deg_one_eq hqmon h1]; simp
    rw [hq] at hdvd
    exact hlin (-(q.coeff 0)) hdvd
  · have hq : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) :=
      monic_deg_two_eq hqmon h2
    rw [hq] at hdvd
    exact hquad (q.coeff 1) (q.coeff 0) hdvd

/-- **五次式不可约判据**：首一、次数 5、无一次因子、无二次因子。 -/
theorem irreducible_of_deg5 {K : Type*} [Field K] {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = 5)
    (hlin : ∀ a : K, ¬ (X - C a) ∣ p)
    (hquad : ∀ b c : K, ¬ (X ^ 2 + C b * X + C c) ∣ p) :
    Irreducible p := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpu : ¬ IsUnit p := by
    intro hu
    have h0 : p.degree = 0 := (isUnit_iff_degree_eq_zero (R := K)).mp hu
    have h1 : p.natDegree = 0 := natDegree_eq_of_degree_eq_some h0
    omega
  rw [Polynomial.irreducible_iff_lt_natDegree_lt hp0 hpu]
  intro q hqmon hqdeg hdvd
  rw [Finset.mem_Ioc, hdeg] at hqdeg
  norm_num at hqdeg
  have h2 : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases h2 with h1 | h2
  · have hq : q = X - C (-(q.coeff 0)) := by
      rw [monic_deg_one_eq hqmon h1]; simp
    rw [hq] at hdvd
    exact hlin (-(q.coeff 0)) hdvd
  · have hq : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) :=
      monic_deg_two_eq hqmon h2
    rw [hq] at hdvd
    exact hquad (q.coeff 1) (q.coeff 0) hdvd

/-- **六次式不可约判据**：首一、次数 6、无一次/二次/三次因子。 -/
theorem irreducible_of_deg6 {K : Type*} [Field K] {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = 6)
    (hlin : ∀ a : K, ¬ (X - C a) ∣ p)
    (hquad : ∀ b c : K, ¬ (X ^ 2 + C b * X + C c) ∣ p)
    (hcubic : ∀ a b c : K, ¬ (X ^ 3 + C a * X ^ 2 + C b * X + C c) ∣ p) :
    Irreducible p := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpu : ¬ IsUnit p := by
    intro hu
    have h0 : p.degree = 0 := (isUnit_iff_degree_eq_zero (R := K)).mp hu
    have h1 : p.natDegree = 0 := natDegree_eq_of_degree_eq_some h0
    omega
  rw [Polynomial.irreducible_iff_lt_natDegree_lt hp0 hpu]
  intro q hqmon hqdeg hdvd
  rw [Finset.mem_Ioc, hdeg] at hqdeg
  norm_num at hqdeg
  have h3 : q.natDegree = 1 ∨ q.natDegree = 2 ∨ q.natDegree = 3 := by omega
  rcases h3 with h1 | h2 | h3
  · have hq : q = X - C (-(q.coeff 0)) := by
      rw [monic_deg_one_eq hqmon h1]; simp
    rw [hq] at hdvd
    exact hlin (-(q.coeff 0)) hdvd
  · have hq : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) :=
      monic_deg_two_eq hqmon h2
    rw [hq] at hdvd
    exact hquad (q.coeff 1) (q.coeff 0) hdvd
  · have hq : q = X ^ 3 + C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) :=
      monic_deg_three_eq hqmon h3
    rw [hq] at hdvd
    exact hcubic (q.coeff 2) (q.coeff 1) (q.coeff 0) hdvd

end FormalDerivativeParity
