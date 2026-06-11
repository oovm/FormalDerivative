import Mathlib.RingTheory.Polynomial.ContentIdeal
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Data.ZMod.Basic

/-!
# `ℤ[√-5]` 中的非主内容理想

令 `c = (2, 1 + √-5)`。这里直接验证 `c` 非主、`c² = (2)`，以及
多项式 `2 + (1 + √-5)X` 的内容理想恰好是 `c`。
-/

namespace FormalDerivativeElementary

open Polynomial Ideal

section SqrtMinusFive

/-- `√-5` 在 `ℤ[√-5]` 中的坐标。 -/
def sqrtMinusFive : ℤ√(-5) := Zsqrtd.sqrtd

/-- 内容理想 `c = (2, 1 + √-5)`。 -/
def sqrtFiveContent : Ideal (ℤ√(-5)) :=
  Ideal.span ({2, 1 + sqrtMinusFive} : Set (ℤ√(-5)))

private def alpha : ℤ√(-5) := 1 + sqrtMinusFive

private theorem alpha_sq : alpha * alpha = 2 * (alpha - 1) - 4 := by
  ext <;> simp [alpha, sqrtMinusFive]

private theorem mem_content_two : (2 : ℤ√(-5)) ∈ sqrtFiveContent := by
  exact Ideal.subset_span (by simp)

private theorem mem_content_alpha : alpha ∈ sqrtFiveContent := by
  exact Ideal.subset_span (by simp [alpha])

/-- `(2, 1 + √-5)² = (2)`。 -/
theorem sqrtFiveContent_sq : sqrtFiveContent ^ 2 = Ideal.span {2} := by
  rw [pow_two]
  apply le_antisymm
  · rw [sqrtFiveContent, Ideal.span_pair_mul_span_pair, Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩
    · exact Ideal.mem_span_singleton.mpr ⟨alpha, by unfold alpha; ring⟩
    · exact Ideal.mem_span_singleton.mpr ⟨alpha, by unfold alpha; ring⟩
    · exact Ideal.mem_span_singleton.mpr ⟨alpha - 3, by
        change alpha * alpha = 2 * (alpha - 3)
        rw [alpha_sq]
        ring⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have htwo : 2 * alpha ∈ sqrtFiveContent * sqrtFiveContent :=
      Ideal.mul_mem_mul mem_content_two mem_content_alpha
    have hsq : alpha * alpha ∈ sqrtFiveContent * sqrtFiveContent :=
      Ideal.mul_mem_mul mem_content_alpha mem_content_alpha
    have hfour : (4 : ℤ√(-5)) ∈ sqrtFiveContent * sqrtFiveContent := by
      have h := Ideal.mul_mem_mul mem_content_two mem_content_two
      norm_num at h
      exact h
    have h := Ideal.sub_mem _ (Ideal.sub_mem _ htwo hsq) hfour
    have heq : 2 * alpha - alpha * alpha - 4 = (2 : ℤ√(-5)) := by
      rw [alpha_sq]
      ring
    rwa [heq] at h

/-- 奇偶环同态：`a + b√-5 ↦ a + b (mod 2)`。 -/
private def sqrtFiveParity : ℤ√(-5) →+* ZMod 2 :=
  Zsqrtd.lift ⟨1, by decide⟩

private theorem sqrtFiveParity_two : sqrtFiveParity 2 = 0 := by
  decide

private theorem sqrtFiveParity_alpha : sqrtFiveParity alpha = 0 := by
  decide

private theorem sqrtFiveParity_one : sqrtFiveParity 1 = 1 := by
  decide

/-- `(2, 1 + √-5)` 不是主理想。范数同时整除 `4` 和 `6` 排除非单位生成元；
单位生成元则会被奇偶同态排除。 -/
theorem sqrtFiveContent_not_isPrincipal : ¬ sqrtFiveContent.IsPrincipal := by
  intro hp
  let g := hp.generator
  have hg : Ideal.span {g} = sqrtFiveContent := hp.span_singleton_generator
  have h2mem : (2 : ℤ√(-5)) ∈ Ideal.span {g} := by rw [hg]; exact mem_content_two
  have hαmem : alpha ∈ Ideal.span {g} := by rw [hg]; exact mem_content_alpha
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp h2mem
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hαmem
  have hnorm2 : g.norm * a.norm = 4 := by
    rw [← Zsqrtd.norm_mul, ← ha]
    norm_num [Zsqrtd.norm]
  have hnormα : g.norm * b.norm = 6 := by
    rw [← Zsqrtd.norm_mul, ← hb]
    norm_num [alpha, sqrtMinusFive, Zsqrtd.norm, Zsqrtd.sqrtd]
  have hg_dvd_two_nat : g.norm.natAbs ∣ 2 := by
    have h4 : g.norm.natAbs ∣ 4 := ⟨a.norm.natAbs, by
      rw [← Int.natAbs_mul, hnorm2]
      rfl⟩
    have h6 : g.norm.natAbs ∣ 6 := ⟨b.norm.natAbs, by
      rw [← Int.natAbs_mul, hnormα]
      rfl⟩
    exact Nat.dvd_gcd h4 h6 |>.trans (by norm_num)
  rcases Nat.prime_two.eq_one_or_self_of_dvd g.norm.natAbs hg_dvd_two_nat with hg1 | hg2
  · have hgunit : IsUnit g := (Zsqrtd.norm_eq_one_iff (x := g)).mp hg1
    have htop : sqrtFiveContent = ⊤ := by
      rw [← hg]
      exact Ideal.span_singleton_eq_top.mpr hgunit
    have h1 : (1 : ℤ√(-5)) ∈ sqrtFiveContent := by
      rw [htop]
      exact Submodule.mem_top
    have hker : sqrtFiveContent ≤ RingHom.ker sqrtFiveParity := by
      rw [sqrtFiveContent, Ideal.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact sqrtFiveParity_two
      · exact sqrtFiveParity_alpha
    have hpar := hker h1
    rw [RingHom.mem_ker, sqrtFiveParity_one] at hpar
    exact one_ne_zero hpar
  · obtain ⟨x, y⟩ := g
    have hg_norm : (⟨x, y⟩ : ℤ√(-5)).norm = x * x + 5 * y * y := by
      simp [Zsqrtd.norm]
    have hnonneg : 0 ≤ (⟨x, y⟩ : ℤ√(-5)).norm :=
      Zsqrtd.norm_nonneg (by norm_num) ⟨x, y⟩
    have hnorm_abs : (⟨x, y⟩ : ℤ√(-5)).norm = 2 := by omega
    have hnorm : x * x + 5 * y * y = 2 := by
      rw [← hg_norm]
      exact hnorm_abs
    have hy : y = 0 := by
      by_contra hy0
      have hy_pos : 0 < y * y := mul_self_pos.mpr hy0
      have hy_one : 1 ≤ y * y := by omega
      nlinarith [sq_nonneg x]
    subst y
    have hx2 : x * x = 2 := by simpa using hnorm
    have hx_cases : -2 < x ∧ x < 2 := by
      by_cases hlo : -2 < x
      · by_cases hhi : x < 2
        · exact ⟨hlo, hhi⟩
        · have hx : 2 ≤ x := by omega
          have hnonneg : 0 ≤ x := by omega
          have hmul : 0 ≤ x * (x - 2) := mul_nonneg hnonneg (by omega)
          nlinarith
      · have hx : x ≤ -2 := by omega
        have hnonneg : 0 ≤ -x := by omega
        have hmul : 0 ≤ (-x) * (-x - 2) := mul_nonneg hnonneg (by omega)
        nlinarith
    have hx_values : x = -1 ∨ x = 0 ∨ x = 1 := by omega
    rcases hx_values with rfl | rfl | rfl <;> norm_num at hx2

/-- 指定线性多项式的内容理想正是 `(2, 1 + √-5)`。 -/
theorem sqrtFiveExample_contentIdeal :
    (C (2 : ℤ√(-5)) + C (1 + sqrtMinusFive) * X).contentIdeal = sqrtFiveContent := by
  let p : Polynomial (ℤ√(-5)) := C 2 + C alpha * X
  change p.contentIdeal = sqrtFiveContent
  have hcoeff0 : p.coeff 0 = 2 := by
    change (C 2 + C alpha * X).coeff 0 = 2
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    simp
  have hcoeff1 : p.coeff 1 = 1 + sqrtMinusFive := by
    change (C 2 + C alpha * X).coeff 1 = 1 + sqrtMinusFive
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    simp [alpha]
  have hcoeff_ge_two : ∀ n, 2 ≤ n → p.coeff n = 0 := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    change (C 2 + C alpha * X).coeff n = 0
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    simp [hn0, hn1]
  have htwo_content : (2 : ℤ√(-5)) ∈ p.contentIdeal := by
    rw [← hcoeff0]
    exact p.coeff_mem_contentIdeal 0
  have halpha_content : (1 + sqrtMinusFive) ∈ p.contentIdeal := by
    rw [← hcoeff1]
    exact p.coeff_mem_contentIdeal 1
  rw [contentIdeal_def] at htwo_content halpha_content
  rw [contentIdeal_def]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    rw [Finset.mem_coe, Polynomial.mem_coeffs_iff] at hx
    obtain ⟨n, _, rfl⟩ := hx
    by_cases hn0 : n = 0
    · subst n
      rw [hcoeff0]
      exact mem_content_two
    · by_cases hn1 : n = 1
      · subst n
        rw [hcoeff1]
        exact mem_content_alpha
      · rw [hcoeff_ge_two n (by omega)]
        exact Ideal.zero_mem _
  · rw [sqrtFiveContent, Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact htwo_content
    · exact halpha_content

/-- 蓝图指定的多项式 `F=2+(1+√-5)X`。 -/
noncomputable def sqrtFivePolynomial : Polynomial (ℤ√(-5)) :=
  C 2 + C (1 + sqrtMinusFive) * X

/-- `F²=4+4αX+α²X²`。 -/
theorem sqrtFivePolynomial_sq :
    sqrtFivePolynomial ^ 2 =
      C 4 + C (4 * (1 + sqrtMinusFive)) * X +
        C ((1 + sqrtMinusFive) ^ 2) * X ^ 2 := by
  rw [sqrtFivePolynomial]
  calc
    (C 2 + C (1 + sqrtMinusFive) * X) ^ 2 =
        C 2 ^ 2 + 2 * (C 2 * C (1 + sqrtMinusFive)) * X +
          (C (1 + sqrtMinusFive) * X) ^ 2 := by ring
    _ = C 4 + C (4 * (1 + sqrtMinusFive)) * X +
        C ((1 + sqrtMinusFive) ^ 2) * X ^ 2 := by
      have h22 : C (2 : ℤ√(-5)) ^ 2 = C 4 := by
        rw [← map_pow]
        norm_num
      have hcross : 2 * (C 2 * C (1 + sqrtMinusFive)) =
          C (4 * (1 + sqrtMinusFive)) := by
        change C (2 : ℤ√(-5)) * (C 2 * C (1 + sqrtMinusFive)) = _
        rw [← map_mul, ← map_mul]
        congr 1
      have hC : C ((1 + sqrtMinusFive) ^ 2) =
          (C (1 + sqrtMinusFive) : Polynomial (ℤ√(-5))) ^ 2 :=
        map_pow C (1 + sqrtMinusFive) 2
      rw [h22, hcross, mul_pow, hC]

@[simp] theorem sqrtFivePolynomial_sq_coeff_zero :
    (sqrtFivePolynomial ^ 2).coeff 0 = 4 := by
  rw [sqrtFivePolynomial_sq, coeff_add, coeff_add, coeff_C,
    coeff_C_mul_X, coeff_C_mul_X_pow]
  norm_num

@[simp] theorem sqrtFivePolynomial_sq_coeff_one :
    (sqrtFivePolynomial ^ 2).coeff 1 = 4 * (1 + sqrtMinusFive) := by
  rw [sqrtFivePolynomial_sq, coeff_add, coeff_add, coeff_C,
    coeff_C_mul_X, coeff_C_mul_X_pow]
  norm_num

@[simp] theorem sqrtFivePolynomial_sq_coeff_two :
    (sqrtFivePolynomial ^ 2).coeff 2 = (1 + sqrtMinusFive) ^ 2 := by
  rw [sqrtFivePolynomial_sq, coeff_add, coeff_add, coeff_C,
    coeff_C_mul_X, coeff_C_mul_X_pow]
  norm_num

theorem sqrtFivePolynomial_sq_coeff_ge_three {n : ℕ} (hn : 3 ≤ n) :
    (sqrtFivePolynomial ^ 2).coeff n = 0 := by
  rw [sqrtFivePolynomial_sq, coeff_add, coeff_add, coeff_C,
    coeff_C_mul_X, coeff_C_mul_X_pow]
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hn2 : n ≠ 2 := by omega
  simp [hn0, hn1, hn2]

/-- `α²=2(α-3)`，所以平方的三个系数都属于 `(2)`。 -/
private theorem sqrtFive_alpha_sq_eq_two_mul :
    (1 + sqrtMinusFive) ^ 2 = 2 * ((1 + sqrtMinusFive) - 3) := by
  apply Zsqrtd.ext <;> norm_num [sqrtMinusFive, pow_two] <;> ring

/-- 明确的环系数组合：`4(3+√-5)+α²√-5=2`。 -/
private theorem sqrtFive_two_combination :
    4 * (3 + sqrtMinusFive) + (1 + sqrtMinusFive) ^ 2 * sqrtMinusFive = 2 := by
  apply Zsqrtd.ext <;> norm_num [sqrtMinusFive, pow_two] <;> ring

/-- **直接核对 `F²` 的系数生成 `(2)`。** 此证明不调用内容理想乘法律。 -/
theorem sqrtFiveExample_sq_contentIdeal :
    (sqrtFivePolynomial ^ 2).contentIdeal = Ideal.span {2} := by
  have h4 : (4 : ℤ√(-5)) ∈ (sqrtFivePolynomial ^ 2).contentIdeal := by
    rw [← sqrtFivePolynomial_sq_coeff_zero]
    exact Polynomial.coeff_mem_contentIdeal _ 0
  have h4α : (4 * (1 + sqrtMinusFive)) ∈
      (sqrtFivePolynomial ^ 2).contentIdeal := by
    rw [← sqrtFivePolynomial_sq_coeff_one]
    exact Polynomial.coeff_mem_contentIdeal _ 1
  have halphaSq : (1 + sqrtMinusFive) ^ 2 ∈
      (sqrtFivePolynomial ^ 2).contentIdeal := by
    rw [← sqrtFivePolynomial_sq_coeff_two]
    exact Polynomial.coeff_mem_contentIdeal _ 2
  apply le_antisymm
  · rw [contentIdeal_def, Ideal.span_le]
    intro x hx
    rw [Finset.mem_coe, Polynomial.mem_coeffs_iff] at hx
    obtain ⟨n, _, rfl⟩ := hx
    by_cases hn0 : n = 0
    · subst n
      rw [sqrtFivePolynomial_sq_coeff_zero]
      exact Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩
    · by_cases hn1 : n = 1
      · subst n
        rw [sqrtFivePolynomial_sq_coeff_one]
        exact Ideal.mem_span_singleton.mpr ⟨2 * (1 + sqrtMinusFive), by ring⟩
      · by_cases hn2 : n = 2
        · subst n
          rw [sqrtFivePolynomial_sq_coeff_two, sqrtFive_alpha_sq_eq_two_mul]
          exact Ideal.mem_span_singleton.mpr ⟨(1 + sqrtMinusFive) - 3, rfl⟩
        · rw [sqrtFivePolynomial_sq_coeff_ge_three (by omega)]
          exact Ideal.zero_mem _
  · rw [Ideal.span_singleton_le_iff_mem]
    have hleft : 4 * (3 + sqrtMinusFive) ∈
        (sqrtFivePolynomial ^ 2).contentIdeal :=
      Ideal.mul_mem_right _ _ h4
    have hright : (1 + sqrtMinusFive) ^ 2 * sqrtMinusFive ∈
        (sqrtFivePolynomial ^ 2).contentIdeal :=
      Ideal.mul_mem_right _ _ halphaSq
    have hsum := (sqrtFivePolynomial ^ 2).contentIdeal.add_mem hleft hright
    rwa [sqrtFive_two_combination] at hsum

/-- 直接系数核对与 `c(F)²=(2)` 的目标完全一致。 -/
theorem sqrtFiveExample_sq_contentIdeal_eq_sq :
    (sqrtFivePolynomial ^ 2).contentIdeal = sqrtFiveContent ^ 2 := by
  rw [sqrtFiveExample_sq_contentIdeal, sqrtFiveContent_sq]

end SqrtMinusFive

end FormalDerivativeElementary
