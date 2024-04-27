import FormalDerivativeFermat.PolynomialFermat
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# 多项式解的射影常数化

多项式费马排除要求 `A, B` 互素。去掉互素条件后，解可能带有公共因子；
本文件先约去 `gcd A B`，再把问题化到互素情形，证明：

> 特征零域上，若非零多项式 `A, B, C` 满足 `A^n + B^n = C^n` 且 `n ≥ 3`，
> 则 `A / C` 与 `B / C` 都是常数。

这是 `k(t)` 常数下降的多项式侧核心：清分母后约去公因子，即可把
有理函数解的射影点化为常数。
-/

namespace FormalDerivative

/-- 约去 `gcd A B` 后，费马方程仍成立，且前两项互素。 -/
theorem polynomial_fermat_primitive {K : Type*} [Field K] [DecidableEq K]
    {A B C : Polynomial K} {n : ℕ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hn : n ≠ 0)
    (hF : A ^ n + B ^ n = C ^ n) :
    ∃ A' B' C' : Polynomial K,
      A' ≠ 0 ∧ B' ≠ 0 ∧ C' ≠ 0 ∧ IsCoprime A' B' ∧
        A' ^ n + B' ^ n = C' ^ n ∧
        ∃ G : Polynomial K, G ≠ 0 ∧ G * A' = A ∧ G * B' = B ∧ G * C' = C := by
  let G : Polynomial K := gcd A B
  have hG0 : G ≠ 0 := by
    intro hG
    have hG' : gcd A B = 0 := hG
    have h0A : (0 : Polynomial K) ∣ A := hG' ▸ gcd_dvd_left A B
    exact hA (zero_dvd_iff.mp h0A)
  have hGA : G ∣ A := gcd_dvd_left A B
  have hGB : G ∣ B := gcd_dvd_right A B
  have hCeq_goal : G ∣ C := by
    obtain ⟨A₀, hA₀⟩ := hGA
    obtain ⟨B₀, hB₀⟩ := hGB
    have hfac : G ^ n * (A₀ ^ n + B₀ ^ n) = C ^ n := by
      rw [mul_add]
      rw [hA₀, hB₀] at hF
      simpa [mul_pow] using hF
    exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
      (a := G) (b := C) (n := n) hn).mp
      ⟨A₀ ^ n + B₀ ^ n, hfac.symm⟩
  let A' : Polynomial K := A / G
  let B' : Polynomial K := B / G
  let C' : Polynomial K := C / G
  have hAeq : G * A' = A := EuclideanDomain.mul_div_cancel' hG0 hGA
  have hBeq : G * B' = B := EuclideanDomain.mul_div_cancel' hG0 hGB
  have hCeq : G * C' = C := EuclideanDomain.mul_div_cancel' hG0 hCeq_goal
  have hA'0 : A' ≠ 0 := (mul_ne_zero_iff.mp (by rw [hAeq]; exact hA)).2
  have hB'0 : B' ≠ 0 := (mul_ne_zero_iff.mp (by rw [hBeq]; exact hB)).2
  have hC'0 : C' ≠ 0 := (mul_ne_zero_iff.mp (by rw [hCeq]; exact hC)).2
  have hcop : IsCoprime A' B' := isCoprime_div_gcd_div_gcd hB
  have hFeq : A' ^ n + B' ^ n = C' ^ n := by
    have h' : (G * A') ^ n + (G * B') ^ n = (G * C') ^ n := by
      rw [hAeq, hBeq, hCeq]
      exact hF
    rw [mul_pow, mul_pow, mul_pow] at h'
    have h'' : G ^ n * (A' ^ n + B' ^ n) = G ^ n * C' ^ n := by
      simpa [mul_add] using h'
    exact mul_left_cancel₀ (pow_ne_zero n hG0) h''
  exact ⟨A', B', C', hA'0, hB'0, hC'0, hcop, hFeq, G, hG0, hAeq, hBeq, hCeq⟩

/-- 特征零域上，多项式解的射影坐标 `A / C`、`B / C` 都是常数。 -/
theorem polynomial_projective_constant {K : Type*} [Field K] [DecidableEq K]
    [CharZero K] {A B C : Polynomial K} {n : ℕ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hF : A ^ n + B ^ n = C ^ n) (hn3 : 3 ≤ n) :
    (∃ q : K, A = Polynomial.C q * C) ∧
      ∃ q : K, B = Polynomial.C q * C := by
  obtain ⟨A', B', C', hA'0, hB'0, hC'0, hcop, hFeq, G, hG0, hAeq, hBeq, hCeq⟩ :=
    polynomial_fermat_primitive hA hB hC (by omega) hF
  have hdeg := polynomial_fermat_no_nonconstant hA'0 hB'0 hC'0 hcop hFeq hn3
  have hA'C : A' = Polynomial.C (A'.coeff 0) :=
    Polynomial.eq_C_of_natDegree_le_zero (by omega)
  have hB'C : B' = Polynomial.C (B'.coeff 0) :=
    Polynomial.eq_C_of_natDegree_le_zero (by omega)
  have hC'C : C' = Polynomial.C (C'.coeff 0) :=
    Polynomial.eq_C_of_natDegree_le_zero (by omega)
  have hc0 : C'.coeff 0 ≠ 0 := by
    intro h
    apply hC'0
    rw [hC'C, h, Polynomial.C_0]
  have hC_mul_div (a : K) :
      Polynomial.C (a / C'.coeff 0) * Polynomial.C (C'.coeff 0) = Polynomial.C a := by
    rw [← Polynomial.C_mul, div_mul_cancel₀ _ hc0]
  constructor
  · refine ⟨A'.coeff 0 / C'.coeff 0, ?_⟩
    calc A = G * A' := hAeq.symm
      _ = G * Polynomial.C (A'.coeff 0) := by
          conv_lhs => rw [hA'C]
      _ = G * (Polynomial.C (A'.coeff 0 / C'.coeff 0) *
            Polynomial.C (C'.coeff 0)) := by
          rw [hC_mul_div]
      _ = Polynomial.C (A'.coeff 0 / C'.coeff 0) *
            (G * Polynomial.C (C'.coeff 0)) := by ring
      _ = Polynomial.C (A'.coeff 0 / C'.coeff 0) * (G * C') := by
          conv_lhs => rw [← hC'C]
      _ = Polynomial.C (A'.coeff 0 / C'.coeff 0) * C := by
          conv_lhs => rw [hCeq]
  · refine ⟨B'.coeff 0 / C'.coeff 0, ?_⟩
    calc B = G * B' := hBeq.symm
      _ = G * Polynomial.C (B'.coeff 0) := by
          conv_lhs => rw [hB'C]
      _ = G * (Polynomial.C (B'.coeff 0 / C'.coeff 0) *
            Polynomial.C (C'.coeff 0)) := by
          rw [hC_mul_div]
      _ = Polynomial.C (B'.coeff 0 / C'.coeff 0) *
            (G * Polynomial.C (C'.coeff 0)) := by ring
      _ = Polynomial.C (B'.coeff 0 / C'.coeff 0) * (G * C') := by
          conv_lhs => rw [← hC'C]
      _ = Polynomial.C (B'.coeff 0 / C'.coeff 0) * C := by
          conv_lhs => rw [hCeq]

end FormalDerivative
