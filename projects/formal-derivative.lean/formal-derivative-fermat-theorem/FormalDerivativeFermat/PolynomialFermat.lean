import FormalDerivative.Algebra.FunctionField

/-!
# 多项式费马方程：Mason–Stothers 排除非常数解

特征零域上，若非零、互素的多项式 `A, B, C` 满足 `A^n + B^n = C^n` 且 `n ≥ 3`，
则 `A, B, C` 全是常数。证明使用 Mason–Stothers（`Polynomial.abc`）：

* 对 `A^n + B^n + (-C^n) = 0` 应用度数不等式；
* 若某项次数 `d > 0` 最大，则 `n d + 1 ≤ deg rad(A^n B^n C^n) ≤ 3 d`，与 `n ≥ 3` 矛盾；
* 否则三项导数全为零，特征零下即为常数。

常数解本身不被排除（取决于系数域），本文件只排除非常数解。
-/

namespace FormalDerivative

open Polynomial UniqueFactorizationMonoid

/-- 特征零域上，非零互素多项式满足 `A^n + B^n = C^n` 且 `n ≥ 3` 时全为常数。 -/
theorem polynomial_fermat_no_nonconstant {K : Type*} [Field K] [DecidableEq K]
    [CharZero K] {A B C : Polynomial K} {n : ℕ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hcop : IsCoprime A B)
    (hF : A ^ n + B ^ n = C ^ n)
    (hn3 : 3 ≤ n) :
    A.natDegree = 0 ∧ B.natDegree = 0 ∧ C.natDegree = 0 := by
  have hn : n ≠ 0 := by omega
  have hAn : A ^ n ≠ 0 := pow_ne_zero n hA
  have hBn : B ^ n ≠ 0 := pow_ne_zero n hB
  have hCn : C ^ n ≠ 0 := pow_ne_zero n hC
  have hCn' : -(C ^ n) ≠ 0 := neg_ne_zero.mpr hCn
  have hsum : A ^ n + B ^ n + -(C ^ n) = 0 := by
    rw [hF]
    abel
  have habc := polynomial_abc hAn hBn hCn' hcop.pow hsum
  have hrad_eq : radical (A ^ n * B ^ n * -(C ^ n)) = radical (A * B * C) := by
    rw [show A ^ n * B ^ n * -(C ^ n) = -(A ^ n * B ^ n * C ^ n) by ring]
    rw [UniqueFactorizationDomain.radical_neg]
    rw [radical_eq_iff_primeFactors_eq]
    rw [primeFactors_mul_eq_union (mul_ne_zero (pow_ne_zero n hA) (pow_ne_zero n hB))
      (pow_ne_zero n hC)]
    rw [primeFactors_mul_eq_union (pow_ne_zero n hA) (pow_ne_zero n hB)]
    rw [primeFactors_pow _ hn, primeFactors_pow _ hn, primeFactors_pow _ hn]
    rw [primeFactors_mul_eq_union (mul_ne_zero hA hB) hC]
    rw [primeFactors_mul_eq_union hA hB]
  have hdeg_le : (radical (A ^ n * B ^ n * -(C ^ n))).natDegree ≤
      A.natDegree + B.natDegree + C.natDegree := by
    rw [hrad_eq]
    calc (radical (A * B * C)).natDegree ≤ (A * B * C).natDegree :=
          natDegree_radical_le
      _ = A.natDegree + B.natDegree + C.natDegree := by
          rw [Polynomial.natDegree_mul (mul_ne_zero hA hB) hC, Polynomial.natDegree_mul hA hB]
  rcases habc with ⟨h1, h2, h3⟩ | ⟨hdA, hdB, hdC⟩
  · set d : ℕ := max A.natDegree (max B.natDegree C.natDegree) with hd
    have hsum_deg : A.natDegree + B.natDegree + C.natDegree ≤ 3 * d := by
      have hAle : A.natDegree ≤ d := by rw [hd]; exact le_max_left _ _
      have hBle : B.natDegree ≤ d := by
        rw [hd]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      have hCle : C.natDegree ≤ d := by
        rw [hd]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    have hradle : (radical (A ^ n * B ^ n * -(C ^ n))).natDegree ≤ 3 * d :=
      le_trans hdeg_le hsum_deg
    have hmax : A.natDegree = d ∨ B.natDegree = d ∨ C.natDegree = d := by
      rw [hd]
      omega
    rcases hmax with hAeq | hBeq | hCeq
    · have hineq : n * d + 1 ≤ (radical (A ^ n * B ^ n * -(C ^ n))).natDegree := by
        have h1' := h1
        rw [Polynomial.natDegree_pow, hAeq] at h1'
        exact h1'
      have : n * d + 1 ≤ 3 * d := le_trans hineq hradle
      have h3d : 3 * d ≤ n * d := Nat.mul_le_mul_right d hn3
      omega
    · have hineq : n * d + 1 ≤ (radical (A ^ n * B ^ n * -(C ^ n))).natDegree := by
        have h2' := h2
        rw [Polynomial.natDegree_pow, hBeq] at h2'
        exact h2'
      have : n * d + 1 ≤ 3 * d := le_trans hineq hradle
      have h3d : 3 * d ≤ n * d := Nat.mul_le_mul_right d hn3
      omega
    · have hineq : n * d + 1 ≤ (radical (A ^ n * B ^ n * -(C ^ n))).natDegree := by
        have h3' : (C ^ n).natDegree + 1 ≤
            (radical (A ^ n * B ^ n * -(C ^ n))).natDegree := by
          simpa using h3
        rw [Polynomial.natDegree_pow, hCeq] at h3'
        exact h3'
      have : n * d + 1 ≤ 3 * d := le_trans hineq hradle
      have h3d : 3 * d ≤ n * d := Nat.mul_le_mul_right d hn3
      omega
  · have hAder : A.derivative = 0 := by
      have h := hdA
      rw [Polynomial.derivative_pow] at h
      exact (mul_eq_zero.mp h).resolve_left
        (mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hn))
          (pow_ne_zero (n - 1) hA))
    have hBder : B.derivative = 0 := by
      have h := hdB
      rw [Polynomial.derivative_pow] at h
      exact (mul_eq_zero.mp h).resolve_left
        (mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hn))
          (pow_ne_zero (n - 1) hB))
    have hCder : C.derivative = 0 := by
      have h := hdC
      rw [Polynomial.derivative_neg, neg_eq_zero] at h
      rw [Polynomial.derivative_pow] at h
      exact (mul_eq_zero.mp h).resolve_left
        (mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hn))
          (pow_ne_zero (n - 1) hC))
    exact ⟨Polynomial.derivative_eq_zero.mp hAder,
      Polynomial.derivative_eq_zero.mp hBder,
      Polynomial.derivative_eq_zero.mp hCder⟩

end FormalDerivative
