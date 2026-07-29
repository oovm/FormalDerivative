import FormalDerivative.Algebra.FunctionField

/-!
# 多项式费马排除：本项目 Wronskian 链

不使用 mathlib 的 `Polynomial.abc`，而使用本项目的

* `polynomial_divRadical_dvd_wronskian`：`abc/rad(abc) ∣ W`；
* `polynomial_abc_degree_of_wronskian_ne_zero`：`W ≠ 0` 时 `deg c + 1 ≤ deg rad(abc)`。

对费马方程 `A^n + B^n = C^n` 的三个循环排列分别应用该链；
`W = 0` 分支用互素 Wronskian 判据化为零导数，再由特征零得到常数。
仍使用 mathlib 的 Wronskian 次数上界与互素 Wronskian 判据，但不调用 Mason–Stothers 总定理。
-/

namespace FormalDerivative

open Polynomial UniqueFactorizationMonoid

/-- 用本项目 `abc/rad ∣ W` 链证明的多项式费马排除。 -/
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
  have hsum0 : A ^ n + B ^ n + -(C ^ n) = 0 := by
    rw [hF]
    abel
  have hsum1 : B ^ n + -(C ^ n) + A ^ n = 0 := by
    rw [show B ^ n + -(C ^ n) + A ^ n = A ^ n + B ^ n + -(C ^ n) by abel]
    exact hsum0
  have hsum2 : -(C ^ n) + A ^ n + B ^ n = 0 := by
    rw [show -(C ^ n) + A ^ n + B ^ n = A ^ n + B ^ n + -(C ^ n) by abel]
    exact hsum0
  have hcop_ab : IsCoprime (A ^ n) (B ^ n) := hcop.pow
  have hcop_bc : IsCoprime (B ^ n) (-(C ^ n)) := by
    have hBC : IsCoprime (B ^ n) (C ^ n) := by
      have h : IsCoprime (B ^ n) (A ^ n + B ^ n * 1) :=
        hcop_ab.symm.add_mul_left_right 1
      have h' : IsCoprime (B ^ n) (A ^ n + B ^ n) := by
        simpa [mul_one] using h
      rwa [hF] at h'
    exact hBC.neg_right
  have hcop_ca : IsCoprime (-(C ^ n)) (A ^ n) := by
    have hAC : IsCoprime (A ^ n) (C ^ n) := by
      have h : IsCoprime (A ^ n) (B ^ n + A ^ n * 1) :=
        hcop_ab.add_mul_left_right 1
      have h' : IsCoprime (A ^ n) (A ^ n + B ^ n) := by
        simpa [mul_one, add_comm] using h
      rwa [hF] at h'
    exact hAC.symm.neg_left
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
  by_cases hw : Polynomial.wronskian (A ^ n) (B ^ n) = 0
  · have hderAB : (A ^ n).derivative = 0 ∧ (B ^ n).derivative = 0 :=
      (IsCoprime.wronskian_eq_zero_iff hcop_ab).mp hw
    have hAder : A.derivative = 0 := by
      have h := hderAB.1
      rw [Polynomial.derivative_pow] at h
      exact (mul_eq_zero.mp h).resolve_left
        (mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hn))
          (pow_ne_zero (n - 1) hA))
    have hBder : B.derivative = 0 := by
      have h := hderAB.2
      rw [Polynomial.derivative_pow] at h
      exact (mul_eq_zero.mp h).resolve_left
        (mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hn))
          (pow_ne_zero (n - 1) hB))
    have hCder : C.derivative = 0 := by
      have h : (C ^ n).derivative = 0 := by
        rw [← hF, Polynomial.derivative_add, hderAB.1, hderAB.2, add_zero]
      rw [Polynomial.derivative_pow] at h
      exact (mul_eq_zero.mp h).resolve_left
        (mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hn))
          (pow_ne_zero (n - 1) hC))
    exact ⟨Polynomial.derivative_eq_zero.mp hAder,
      Polynomial.derivative_eq_zero.mp hBder,
      Polynomial.derivative_eq_zero.mp hCder⟩
  · have hw_bc : Polynomial.wronskian (B ^ n) (-(C ^ n)) ≠ 0 := by
      rwa [← Polynomial.wronskian_eq_of_sum_zero hsum0]
    have hw_ca : Polynomial.wronskian (-(C ^ n)) (A ^ n) ≠ 0 := by
      rwa [Polynomial.wronskian_eq_of_sum_zero hsum2]
    have hdeg_a : (A ^ n).natDegree + 1 ≤
        (radical (A ^ n * B ^ n * -(C ^ n))).natDegree := by
      have h := polynomial_abc_degree_of_wronskian_ne_zero hBn hCn' hAn hcop_bc hsum1 hw_bc
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    have hdeg_b : (B ^ n).natDegree + 1 ≤
        (radical (A ^ n * B ^ n * -(C ^ n))).natDegree := by
      have h := polynomial_abc_degree_of_wronskian_ne_zero hCn' hAn hBn hcop_ca hsum2 hw_ca
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    have hdeg_c : (-(C ^ n)).natDegree + 1 ≤
        (radical (A ^ n * B ^ n * -(C ^ n))).natDegree :=
      polynomial_abc_degree_of_wronskian_ne_zero hAn hBn hCn' hcop_ab hsum0 hw
    by_contra hnon
    push Not at hnon
    set d : ℕ := max A.natDegree (max B.natDegree C.natDegree) with hd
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
        have h := hdeg_a
        rw [Polynomial.natDegree_pow, hAeq] at h
        exact h
      have : n * d + 1 ≤ 3 * d := le_trans hineq hradle
      have h3d : 3 * d ≤ n * d := Nat.mul_le_mul_right d hn3
      omega
    · have hineq : n * d + 1 ≤ (radical (A ^ n * B ^ n * -(C ^ n))).natDegree := by
        have h := hdeg_b
        rw [Polynomial.natDegree_pow, hBeq] at h
        exact h
      have : n * d + 1 ≤ 3 * d := le_trans hineq hradle
      have h3d : 3 * d ≤ n * d := Nat.mul_le_mul_right d hn3
      omega
    · have hineq : n * d + 1 ≤ (radical (A ^ n * B ^ n * -(C ^ n))).natDegree := by
        have h : (C ^ n).natDegree + 1 ≤
            (radical (A ^ n * B ^ n * -(C ^ n))).natDegree := by
          simpa using hdeg_c
        rw [Polynomial.natDegree_pow, hCeq] at h
        exact h
      have : n * d + 1 ≤ 3 * d := le_trans hineq hradle
      have h3d : 3 * d ≤ n * d := Nat.mul_le_mul_right d hn3
      omega

end FormalDerivative
