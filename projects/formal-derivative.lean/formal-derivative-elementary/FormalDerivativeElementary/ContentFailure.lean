import FormalDerivativeElementary.ContentExamples
import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# E1 删除 Dedekind 条件后的失败例

在 `R=ℤ[√-3]` 中取
`F=2+αX`、`G=2+βX`，其中 `α=1+√-3`、`β=1-√-3`。
因为 `α+β=2`、`αβ=4`，所以 `FG=4+4X+4X²`，从而 `c(FG)=(4)`。
另一方面，`2∈c(F)`、`β∈c(G)`，故 `2β∈c(F)c(G)`；但比较实部可知
`2β∉(4)`。因此内容理想乘法律在这个非 Dedekind 序环中失败。
-/

namespace FormalDerivativeElementary

open Polynomial Ideal

/-- `√-3`。 -/
def sqrtMinusThree : ℤ√(-3) := Zsqrtd.sqrtd

private def alpha3 : ℤ√(-3) := 1 + sqrtMinusThree
private def beta3 : ℤ√(-3) := 1 - sqrtMinusThree

/-- `F=2+(1+√-3)X`。 -/
noncomputable def contentFailureF : Polynomial (ℤ√(-3)) :=
  C 2 + C alpha3 * X

/-- `G=2+(1-√-3)X`。 -/
noncomputable def contentFailureG : Polynomial (ℤ√(-3)) :=
  C 2 + C beta3 * X

private theorem alpha3_add_beta3 : alpha3 + beta3 = 2 := by
  ext <;> simp [alpha3, beta3]

private theorem alpha3_mul_beta3 : alpha3 * beta3 = 4 := by
  apply Zsqrtd.ext <;> norm_num [alpha3, beta3, sqrtMinusThree, pow_two] <;> ring

private theorem contentFailure_mul :
    contentFailureF * contentFailureG = C 4 + C 4 * X + C 4 * X ^ 2 := by
  rw [contentFailureF, contentFailureG]
  calc
    (C 2 + C alpha3 * X) * (C 2 + C beta3 * X) =
        C 2 * C 2 + C 2 * C beta3 * X + C alpha3 * X * C 2 +
          C alpha3 * C beta3 * X ^ 2 := by ring
    _ = C 4 + C 4 * X + C 4 * X ^ 2 := by
      have h22 : C (2 : ℤ√(-3)) * C 2 = C 4 := by
        rw [← map_mul]
        norm_num
      have h2b : C (2 : ℤ√(-3)) * C beta3 + C alpha3 * C 2 = C 4 := by
        have h : 2 * beta3 + alpha3 * 2 = (4 : ℤ√(-3)) := by
          rw [mul_comm alpha3 2]
          rw [← mul_add, beta3, alpha3]
          norm_num
        rw [← map_mul, ← map_mul, ← map_add, h]
      have hab : C alpha3 * C beta3 = C 4 := by
        rw [← map_mul, alpha3_mul_beta3]
      rw [h22, hab]
      have hcross : C 2 * C beta3 * X + C alpha3 * X * C 2 = C 4 * X := by
        rw [show C 2 * C beta3 * X + C alpha3 * X * C 2 =
            (C 2 * C beta3 + C alpha3 * C 2) * X by ring, h2b]
      rw [show C 4 + C 2 * C beta3 * X + C alpha3 * X * C 2 + C 4 * X ^ 2 =
          C 4 + (C 2 * C beta3 * X + C alpha3 * X * C 2) + C 4 * X ^ 2 by ring,
        hcross]

private theorem contentFailure_mul_coeff_zero :
    (contentFailureF * contentFailureG).coeff 0 = 4 := by
  rw [contentFailure_mul, coeff_add, coeff_add, coeff_C,
    coeff_C_mul_X, coeff_C_mul_X_pow]
  norm_num

private theorem contentFailure_mul_coeff_one :
    (contentFailureF * contentFailureG).coeff 1 = 4 := by
  rw [contentFailure_mul, coeff_add, coeff_add, coeff_C,
    coeff_C_mul_X, coeff_C_mul_X_pow]
  norm_num

private theorem contentFailure_mul_coeff_two :
    (contentFailureF * contentFailureG).coeff 2 = 4 := by
  rw [contentFailure_mul, coeff_add, coeff_add, coeff_C,
    coeff_C_mul_X, coeff_C_mul_X_pow]
  norm_num

private theorem contentFailure_mul_coeff_ge_three {n : ℕ} (hn : 3 ≤ n) :
    (contentFailureF * contentFailureG).coeff n = 0 := by
  rw [contentFailure_mul, coeff_add, coeff_add, coeff_C,
    coeff_C_mul_X, coeff_C_mul_X_pow]
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hn2 : n ≠ 2 := by omega
  simp [hn0, hn1, hn2]

/-- `c(FG)=(4)`。 -/
theorem contentFailure_mul_contentIdeal :
    (contentFailureF * contentFailureG).contentIdeal = Ideal.span {4} := by
  have h4 : (4 : ℤ√(-3)) ∈ (contentFailureF * contentFailureG).contentIdeal := by
    rw [← contentFailure_mul_coeff_zero]
    exact Polynomial.coeff_mem_contentIdeal _ 0
  apply le_antisymm
  · rw [contentIdeal_def, Ideal.span_le]
    intro x hx
    rw [Finset.mem_coe, Polynomial.mem_coeffs_iff] at hx
    obtain ⟨n, _, rfl⟩ := hx
    by_cases hn0 : n = 0
    · subst n
      rw [contentFailure_mul_coeff_zero]
      exact Ideal.subset_span (by simp)
    · by_cases hn1 : n = 1
      · subst n
        rw [contentFailure_mul_coeff_one]
        exact Ideal.subset_span (by simp)
      · by_cases hn2 : n = 2
        · subst n
          rw [contentFailure_mul_coeff_two]
          exact Ideal.subset_span (by simp)
        · rw [contentFailure_mul_coeff_ge_three (by omega)]
          exact Ideal.zero_mem _
  · rw [Ideal.span_singleton_le_iff_mem]
    exact h4

/-- `2∈c(F)`。 -/
theorem two_mem_contentFailureF :
    (2 : ℤ√(-3)) ∈ contentFailureF.contentIdeal := by
  have hcoeff : contentFailureF.coeff 0 = 2 := by
    rw [contentFailureF, coeff_add, coeff_C, coeff_C_mul_X]
    simp
  rw [← hcoeff]
  exact Polynomial.coeff_mem_contentIdeal _ 0

/-- `β∈c(G)`。 -/
theorem beta_mem_contentFailureG : beta3 ∈ contentFailureG.contentIdeal := by
  have hcoeff : contentFailureG.coeff 1 = beta3 := by
    rw [contentFailureG, coeff_add, coeff_C, coeff_C_mul_X]
    simp
  rw [← hcoeff]
  exact Polynomial.coeff_mem_contentIdeal _ 1

/-- `2β∈c(F)c(G)`。 -/
theorem two_beta_mem_contentFailure_product :
    2 * beta3 ∈ contentFailureF.contentIdeal * contentFailureG.contentIdeal :=
  Ideal.mul_mem_mul two_mem_contentFailureF beta_mem_contentFailureG

/-- `2β∉(4)`，因为实部会要求 `2=4a`。 -/
theorem two_beta_not_mem_span_four :
    2 * beta3 ∉ Ideal.span {(4 : ℤ√(-3))} := by
  intro h
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp h
  have hre := congrArg Zsqrtd.re hz
  simp [beta3, sqrtMinusThree] at hre
  omega

/-- **一般内容理想乘法律在 `ℤ[√-3]` 上失败。** -/
theorem contentFailure_not_mul_eq_mul :
    (contentFailureF * contentFailureG).contentIdeal ≠
      contentFailureF.contentIdeal * contentFailureG.contentIdeal := by
  rw [contentFailure_mul_contentIdeal]
  intro heq
  have hmem : 2 * beta3 ∈ Ideal.span {(4 : ℤ√(-3))} := by
    rw [heq]
    exact two_beta_mem_contentFailure_product
  exact two_beta_not_mem_span_four hmem

/-- 由上述失败例反证：`ℤ[√-3]` 不满足本证明使用的 Dedekind 条件。 -/
theorem not_isDedekindDomain_zsqrtd_neg_three :
    ¬IsDedekindDomain (ℤ√(-3)) := by
  intro h
  letI : IsDedekindDomain (ℤ√(-3)) := h
  exact contentFailure_not_mul_eq_mul (contentIdeal_mul_eq_mul _ _)

end FormalDerivativeElementary
