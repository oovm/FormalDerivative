import FormalDerivativeRiemann.F5Closed

/-!
# Euler 桥第一层：`chi5M` 的取值恒等式与完全乘法性

`F5Closed` 把 `chi5M` 定义为“模 `M=X(X-1)(X-2)` 的余类系数上的三点特征”。
本文件证明它对任意多项式等于显式乘积

`chi5M P = η(P(0)) η(P(1)) η(P(2))`，

从而 `chi5M (P*Q) = chi5M P * chi5M Q`。

这是 `Lchi5` 的 Euler 乘积与对数导数恒等式的第一块；极小多项式/范数分组
仍未在本文件形式化。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial
open scoped BigOperators

/-- `eta5Z` 完全乘法。 -/
theorem eta5Z_mul (a b : ZMod 5) : eta5Z (a * b) = eta5Z a * eta5Z b := by
  fin_cases a <;> fin_cases b <;> decide

/-- 次数不超过 `2` 的多项式由三个系数决定。 -/
theorem eq_C_add_C_mul_X_add_C_mul_X_sq (r : (ZMod 5)[X])
    (hr : r.natDegree ≤ 2) :
    r = C (r.coeff 0) + C (r.coeff 1) * X + C (r.coeff 2) * X ^ 2 := by
  ext n
  by_cases hn : n < 3
  · interval_cases n <;>
      simp [coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow]
  · have h1 : r.coeff n = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : (C (r.coeff 0) + C (r.coeff 1) * X +
        C (r.coeff 2) * X ^ 2 : (ZMod 5)[X]).coeff n = 0 := by
      simp [coeff_C_mul_X, coeff_C_mul_X_pow, coeff_X, coeff_C,
        if_neg (by omega : n ≠ 0), if_neg (by omega : n ≠ 1),
        if_neg (by omega : ¬ (1 = n)), if_neg (by omega : n ≠ 2)]
    rw [h1, h2]

/-- 次数不超过 `2` 的多项式，其三点特征等于三个取值的特征乘积。 -/
theorem chi5Res_coeffs_eq_eval (r : (ZMod 5)[X]) (hr : r.natDegree ≤ 2) :
    chi5Res (fun i => r.coeff i) =
      eta5Z (r.eval 0) * eta5Z (r.eval 1) * eta5Z (r.eval 2) := by
  have hr_eq := eq_C_add_C_mul_X_add_C_mul_X_sq r hr
  have h0 : r.eval 0 = r.coeff 0 := by rw [hr_eq]; simp
  have h1 : r.eval 1 = r.coeff 0 + r.coeff 1 + r.coeff 2 := by
    rw [hr_eq]; simp
  have h2 : r.eval 2 = r.coeff 0 + 2 * r.coeff 1 + 4 * r.coeff 2 := by
    rw [hr_eq]; simp; ring
  simp [chi5Res, h0, h1, h2]

/-- `P mod M` 在 `0,1,2` 处与 `P` 取值相同。 -/
theorem modByMonic_eval_eq (P : (ZMod 5)[X]) {t : ZMod 5}
    (ht : modulus5.eval t = 0) :
    (P %ₘ modulus5).eval t = P.eval t := by
  have hsub : P %ₘ modulus5 = P - modulus5 * (P /ₘ modulus5) := by
    have h := modByMonic_add_div P modulus5
    linear_combination h
  rw [hsub, eval_sub, eval_mul, ht, zero_mul, sub_zero]

/-- `chi5M` 的显式取值公式。 -/
theorem chi5M_eq_eval (P : (ZMod 5)[X]) :
    chi5M P = (eta5Z (P.eval 0) * eta5Z (P.eval 1) * eta5Z (P.eval 2) : ℂ) := by
  unfold chi5M chiOfMG
  set r := P %ₘ modulus5 with hr_def
  have hrdeg : r.natDegree ≤ 2 := by
    have hne : modulus5 ≠ 1 := by
      intro h
      have hd := congrArg natDegree h
      rw [natDegree_modulus5] at hd
      simp at hd
    have h := natDegree_modByMonic_lt P monic_modulus5 hne
    rw [natDegree_modulus5] at h
    rw [hr_def]
    omega
  have h0 : modulus5.eval 0 = 0 := by simp [modulus5]
  have h1 : modulus5.eval 1 = 0 := by simp [modulus5]
  have h2 : modulus5.eval 2 = 0 := by simp [modulus5]
  have e0 : r.eval 0 = P.eval 0 := modByMonic_eval_eq P h0
  have e1 : r.eval 1 = P.eval 1 := modByMonic_eval_eq P h1
  have e2 : r.eval 2 = P.eval 2 := modByMonic_eval_eq P h2
  have hres := chi5Res_coeffs_eq_eval r hrdeg
  have hfun : (fun i : Fin 3 => (P %ₘ modulus5).coeff i) =
      (fun i : Fin 3 => r.coeff i) := by rw [hr_def]
  rw [hfun]
  change (chi5Res (fun i : Fin 3 => r.coeff i) : ℂ) = _
  rw [hres]
  push_cast
  rw [e0, e1, e2]

/-- `chi5M` 完全乘法。 -/
theorem chi5M_mul (P Q : (ZMod 5)[X]) :
    chi5M (P * Q) = chi5M P * chi5M Q := by
  rw [chi5M_eq_eval, chi5M_eq_eval, chi5M_eq_eval]
  simp only [eval_mul, eta5Z_mul]
  push_cast
  ring

end FormalDerivativeRiemann
