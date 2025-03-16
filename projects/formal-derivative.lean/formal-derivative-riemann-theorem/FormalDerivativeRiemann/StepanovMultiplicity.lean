import FormalDerivativeRiemann.StepanovGeneral
import Mathlib.Algebra.Polynomial.Taylor

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# Hasse 消失条件 → 根重数与次数预算

Stepanov 辅助函数 `r` 的构造给出：在 `g` 的每个根 `x` 处，
`hasseDeriv j r` 对 `j < m` 全为零。本文件把这一消失条件转成实际计数：

* `pow_dvd_of_hasseDeriv_eval_eq_zero`：若 `r` 在 `x` 的前 `m` 个 Hasse 系数全为零，
  则 `(X - x)^m ∣ r`（Taylor 公式）；
* `mul_rootCount_le_natDegree_of_hasse`：
  `m * #roots(g) ≤ r.natDegree`。

这把 Stepanov 的线性系统消失条件与最终次数预算接起来。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 前 `m` 个 Hasse 系数在 `x` 处为零，则 `(X - x)^m` 整除该多项式。 -/
theorem pow_dvd_of_hasseDeriv_eval_eq_zero {p : F[X]} {x : F} {m : ℕ}
    (h : ∀ j < m, (hasseDeriv j p).eval x = 0) :
    (X - C x) ^ m ∣ p := by
  classical
  have hdvd_sum : (X - C x) ^ m ∣
      (taylor x p).sum (fun i a => C a * (X - C x) ^ i) := by
    apply Finset.dvd_sum
    intro i _
    by_cases him : i < m
    · have hcoeff : (taylor x p).coeff i = 0 := by
        rw [Polynomial.taylor_coeff]
        exact h i him
      simp [hcoeff]
    · have hmle : m ≤ i := le_of_not_gt him
      exact dvd_mul_of_dvd_right (pow_dvd_pow (X - C x) hmle) _
  rwa [Polynomial.sum_taylor_eq p x] at hdvd_sum

/-- **Stepanov 计数步**：若 `r` 在 `g` 的每个根处消失到 `m` 阶，则
`m * #roots(g) ≤ r.natDegree`。 -/
theorem mul_rootCount_le_natDegree_of_hasse {p g : F[X]} {m : ℕ}
    (hp : p ≠ 0)
    (h : ∀ x : F, g.eval x = 0 → ∀ j < m, (hasseDeriv j p).eval x = 0) :
    m * rootCount F g ≤ p.natDegree := by
  classical
  set S : Finset F := Finset.univ.filter (fun x : F => g.eval x = 0) with hS
  have hdvd : ∀ x ∈ S, (X - C x) ^ m ∣ p := by
    intro x hx
    rw [hS, Finset.mem_filter] at hx
    exact pow_dvd_of_hasseDeriv_eval_eq_zero (fun j hj => h x hx.2 j hj)
  have hcop : (↑S : Set F).Pairwise
      (fun x y => IsCoprime ((X - C x) ^ m) ((X - C y) ^ m)) := by
    intro x _ y _ hxy
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hxy).isUnit).pow
  have hprod : (∏ x ∈ S, (X - C x) ^ m) ∣ p :=
    Finset.prod_dvd_of_coprime hcop hdvd
  have hdegprod : (∏ x ∈ S, (X - C x) ^ m).natDegree = S.card * m := by
    rw [natDegree_prod_of_monic S (fun x : F => (X - C x) ^ m)
      (fun x _ => (monic_X_sub_C x).pow m)]
    have hterm : ∀ x : F, ((X - C x) ^ m : F[X]).natDegree = m := by
      intro x
      rw [Monic.natDegree_pow (monic_X_sub_C x) m, natDegree_X_sub_C, mul_one]
    simp [hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hdeg : (∏ x ∈ S, (X - C x) ^ m).natDegree ≤ p.natDegree :=
    natDegree_le_of_dvd hprod hp
  rw [hdegprod] at hdeg
  simpa [rootCount, hS, Nat.mul_comm] using hdeg

end FormalDerivativeRiemann
