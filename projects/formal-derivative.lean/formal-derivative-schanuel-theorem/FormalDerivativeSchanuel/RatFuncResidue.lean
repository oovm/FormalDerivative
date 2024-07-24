import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Coprime.Basic

import FormalDerivativeSchanuel.RatFuncDerivation

/-!
# 一元有理障碍：`c / y` 没有有理原函数

这是 Ax `n = 1` 证明中"留数才给出矛盾"的形式化骨架。在 `K(X)`（`char K = 0`）中，
不存在有理函数 `R` 使 `R′ = c / X`（`c ≠ 0`）。

证明用"0 处阶"（`natTrailingDegree`，即零点重数 / 极点阶）替代留数：
把 `R = p/q` 写成约化元（`p = num R`，`q = denom R`，`IsCoprime p q`），
商法则给 `R′ = (p′q − pq′)/q²`。设 `a = q` 在 `0` 的零点阶。
由 `R′ = c/X` 交叉相乘得 `X·(p′q − pq′) = c·q²`：

* 两端取 `0` 处阶：左 `1 + ord(p′q − pq′)`，右 `2a`；
* 由 `IsCoprime` 与 `X ∣ q` 得 `p(0) ≠ 0`，进而 `ord(p′q − pq′) = a − 1`；
* 于是 `a = 2a`，与 `a ≥ 1` 矛盾。

这正是"导数把简单极点阶升高"的留数事实，落到多项式层面。
-/

set_option maxHeartbeats 1600000

namespace FormalDerivativeSchanuel

namespace RatFuncResidue

open Polynomial

variable {K : Type*} [Field K]

/-- 若 `p` 在 `0` 处的阶严格小于 `q`，则和的阶等于 `p` 的阶。 -/
theorem natTrailingDegree_add_eq_of_lt {p q : K[X]} (hp : p ≠ 0)
    (h : p.natTrailingDegree < q.natTrailingDegree) :
    (p + q).natTrailingDegree = p.natTrailingDegree := by
  have hpq : p + q ≠ 0 := by
    intro h0
    have hqp : q = -p := by linear_combination h0
    rw [hqp, Polynomial.natTrailingDegree_neg] at h
    exact lt_irrefl _ h
  refine le_antisymm ?_ ?_
  · apply Polynomial.natTrailingDegree_le_of_ne_zero
    have h1 : p.coeff p.natTrailingDegree ≠ 0 :=
      Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp
    have h2 : q.coeff p.natTrailingDegree = 0 :=
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree h
    rw [Polynomial.coeff_add, h2, add_zero]
    exact h1
  · by_contra hle
    rw [not_le] at hle
    have hc : (p + q).coeff (p + q).natTrailingDegree ≠ 0 :=
      Polynomial.coeff_natTrailingDegree_ne_zero.mpr hpq
    rw [Polynomial.coeff_add,
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hle,
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_trans hle h),
        add_zero] at hc
    exact hc rfl

variable [CharZero K]

/-- 多项式层面的障碍：`X·(p′q − pq′) = c·q²` 在 `p/q` 为约化元、`c ≠ 0` 时无解。 -/
theorem polynomial_obstruction {c : K} (hc : c ≠ 0) {p q : K[X]}
    (hq : q ≠ 0) (hcop : IsCoprime p q)
    (heq : X * (derivative p * q - p * derivative q) = C c * q ^ 2) : False := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp only [Polynomial.derivative_zero, zero_mul, sub_self, mul_zero] at heq
    have h : C c * q ^ 2 = 0 := heq.symm
    rcases mul_eq_zero.mp h with h1 | h1
    · exact hc (by simpa using h1)
    · exact hq (sq_eq_zero_iff.mp h1)
  have hXnotunit : ¬ IsUnit (X : K[X]) := by
    intro h
    rw [isUnit_iff_dvd_one] at h
    rw [Polynomial.X_dvd_iff] at h
    norm_num at h
  have hq0 : q.coeff 0 = 0 := by
    have h := congrArg (Polynomial.eval (0 : K)) heq
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_C, zero_mul] at h
    have h' : c * q.eval 0 ^ 2 = 0 := h.symm
    have hq0e : q.eval 0 = 0 := by
      rcases mul_eq_zero.mp h' with h1 | h1
      · exact absurd h1 hc
      · exact sq_eq_zero_iff.mp h1
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hq0e
  have hq_ord_ne : q.natTrailingDegree ≠ 0 :=
    Polynomial.natTrailingDegree_ne_zero.mpr ⟨hq, hq0⟩
  have ha1 : 0 < q.natTrailingDegree := Nat.pos_of_ne_zero hq_ord_ne
  have hXq : X ∣ q := Polynomial.X_dvd_iff.mpr hq0
  have hXp : ¬ X ∣ p := fun hxp => hXnotunit (hcop.isUnit_of_dvd' hxp hXq)
  have hp0 : p.coeff 0 ≠ 0 := fun h => hXp (Polynomial.X_dvd_iff.mpr h)
  have hp_ord : p.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hp0)
  have hq' : derivative q ≠ 0 := by
    intro h
    have hc' := Polynomial.eq_C_of_derivative_eq_zero h
    rw [hc', hq0, map_zero] at hq
    exact hq rfl
  have hdq : (derivative q).natTrailingDegree = q.natTrailingDegree - 1 :=
    Polynomial.natTrailingDegree_derivative hq_ord_ne
  have hordT : (derivative p * q - p * derivative q).natTrailingDegree
      = q.natTrailingDegree - 1 := by
    by_cases hp' : derivative p = 0
    · rw [hp', zero_mul, zero_sub, Polynomial.natTrailingDegree_neg,
        Polynomial.natTrailingDegree_mul hp hq', hp_ord, hdq]
      omega
    · have hA : (derivative p * q).natTrailingDegree
          = (derivative p).natTrailingDegree + q.natTrailingDegree :=
        Polynomial.natTrailingDegree_mul hp' hq
      have hB0 : (-(p * derivative q)).natTrailingDegree = q.natTrailingDegree - 1 := by
        rw [Polynomial.natTrailingDegree_neg,
          Polynomial.natTrailingDegree_mul hp hq', hp_ord, hdq]
        omega
      have hBne : (-(p * derivative q)) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero hp hq')
      have hlt : (-(p * derivative q)).natTrailingDegree
          < (derivative p * q).natTrailingDegree := by
        rw [hB0, hA]
        omega
      have heqT : derivative p * q - p * derivative q
          = -(p * derivative q) + (derivative p * q) := by ring
      rw [heqT, natTrailingDegree_add_eq_of_lt hBne hlt, hB0]
  have hTne : derivative p * q - p * derivative q ≠ 0 := by
    intro h
    rw [h, mul_zero] at heq
    have h' : C c * q ^ 2 = 0 := heq.symm
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact hc (by simpa using h1)
    · exact hq (sq_eq_zero_iff.mp h1)
  have hfinal := congrArg Polynomial.natTrailingDegree heq
  rw [Polynomial.natTrailingDegree_mul Polynomial.X_ne_zero hTne,
    Polynomial.natTrailingDegree_X, hordT] at hfinal
  rw [Polynomial.natTrailingDegree_mul
      (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero 2 hq)] at hfinal
  rw [show (q ^ 2 : K[X]) = q * q by ring,
    Polynomial.natTrailingDegree_mul hq hq,
    Polynomial.natTrailingDegree_C] at hfinal
  omega

/-- `c / X` 在 `K(X)` 中没有原函数（`c ≠ 0`，`char K = 0`）。 -/
theorem no_ratFunc_antiderivative_recip (c : K) (hc : c ≠ 0) :
    ¬ ∃ R : RatFunc K,
      RatFuncDeriv.ratFuncDerivation R = RatFunc.C c * (RatFunc.X (K := K))⁻¹ := by
  rintro ⟨R, hR⟩
  have hRm : RatFunc.mk R.num R.denom = R :=
    (RatFunc.mk_eq_div _ _).trans (RatFunc.num_div_denom R)
  have hq : R.denom ≠ 0 := RatFunc.denom_ne_zero R
  have hcross : RatFuncDeriv.ratFuncNq R.num R.denom * Polynomial.X
      = Polynomial.C c * R.denom ^ 2 := by
    change RatFuncDeriv.ratFuncDerivFun R
      = RatFunc.C c * (RatFunc.X (K := K))⁻¹ at hR
    rw [← hRm, RatFuncDeriv.ratFuncDerivFun_mk R.num R.denom hq] at hR
    have hmul := congrArg (fun z => z * RatFunc.X (K := K)) hR
    rw [show (RatFunc.C c * (RatFunc.X (K := K))⁻¹) * RatFunc.X (K := K) = RatFunc.C c by
          rw [mul_assoc, inv_mul_cancel₀ (RatFunc.X_ne_zero (K := K)), mul_one]] at hmul
    have hL : RatFunc.mk (RatFuncDeriv.ratFuncNq R.num R.denom) (R.denom ^ 2)
          * RatFunc.X (K := K)
        = RatFunc.mk (RatFuncDeriv.ratFuncNq R.num R.denom * Polynomial.X) (R.denom ^ 2) := by
      rw [show RatFunc.X (K := K) = RatFunc.mk Polynomial.X 1 from (RatFunc.mk_one _).symm,
        RatFuncDeriv.ratFuncMk_mul _ _ _ _ (pow_ne_zero 2 hq) one_ne_zero, mul_one]
    have hC : RatFunc.C c = RatFunc.mk (Polynomial.C c) 1 := by
      rw [RatFunc.mk_one]
      exact (RingHom.congr_fun RatFunc.algebraMap_comp_C c).symm
    rw [hL, hC, RatFunc.mk_eq_mk (pow_ne_zero 2 hq) one_ne_zero] at hmul
    rwa [mul_one] at hmul
  have heq : Polynomial.X * (derivative R.num * R.denom - R.num * derivative R.denom)
      = Polynomial.C c * R.denom ^ 2 := by
    rw [RatFuncDeriv.ratFuncNq, mul_comm] at hcross
    exact hcross
  exact polynomial_obstruction hc hq (RatFunc.isCoprime_num_denom R) heq

end RatFuncResidue

end FormalDerivativeSchanuel
