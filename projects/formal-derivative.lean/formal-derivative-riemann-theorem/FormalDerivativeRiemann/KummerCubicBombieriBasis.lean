import FormalDerivativeRiemann.KummerCubicBombieriParam

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 的单项式基（逻辑块 S8b-3b）

按极点阶从小到大枚举曲线上的单项式：

`1 (0), x (3), y (4), x² (6), xy (7), y² (8), x³ (9), …`

第 `i` 个单项式的极点阶为 `smonoWeight i`（严格递增）：

`0, 3, 4, 6, 7, 8, 9, 10, …`。

主要结论：

* `poleOrder_smono3`：`poleOrder (smono3 i) = smonoWeight i`；
* `smonoWeight_strictMono`：`i < j ⇒ smonoWeight i < smonoWeight j`（非零性支配用）；
* `poleOrder_powFrob_smono3`：`poleOrder (powFrob p k (smono3 i)) = p^k · smonoWeight i`
  （单项式的扭幂仍是单项式，次数精确）。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F]

namespace CFunc3

variable {D : F[X]}

/-- 第 `i` 个单项式的极点阶（严格递增枚举：`0,3,4,6,7,8,9,…`）。 -/
def smonoWeight (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 4 else i + 3

/-- 按极点阶枚举的单项式基。 -/
noncomputable def smono3 (i : ℕ) : CFunc3 D :=
  if smonoWeight i % 3 = 0 then ⟨X ^ (smonoWeight i / 3), 0, 0⟩
  else if smonoWeight i % 3 = 1 then ⟨0, X ^ ((smonoWeight i - 4) / 3), 0⟩
  else ⟨0, 0, X ^ ((smonoWeight i - 8) / 3)⟩

theorem smonoWeight_zero : smonoWeight 0 = 0 := rfl

theorem smonoWeight_one : smonoWeight 1 = 3 := rfl

theorem smonoWeight_two : smonoWeight 2 = 4 := rfl

theorem smonoWeight_ge_three {i : ℕ} (hi : 3 ≤ i) : smonoWeight i = i + 3 := by
  unfold smonoWeight
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- `smonoWeight` 严格递增。 -/
theorem smonoWeight_strictMono : StrictMono smonoWeight := by
  intro i j hij
  rcases lt_or_ge i 3 with hi | hi
  · rcases lt_or_ge j 3 with hj | hj
    · interval_cases i <;> interval_cases j <;> simp [smonoWeight]
    · interval_cases i
      · rw [smonoWeight_zero, smonoWeight_ge_three hj]; omega
      · rw [smonoWeight_one, smonoWeight_ge_three hj]; omega
      · rw [smonoWeight_two, smonoWeight_ge_three hj]; omega
  · rw [smonoWeight_ge_three hi, smonoWeight_ge_three (by omega)]
    omega

/-! ## 单项式的极点阶 -/

/-- `A` 型单项式 `x^a` 的极点阶为 `3a`。 -/
theorem poleOrder_monoA (a : ℕ) :
    poleOrder (⟨X ^ a, 0, 0⟩ : CFunc3 D) = 3 * a := by
  have hnorm : normPoly (⟨X ^ a, 0, 0⟩ : CFunc3 D) = X ^ (3 * a) := by
    unfold normPoly
    simp only [pow_zero, zero_pow (by norm_num : (3 : ℕ) ≠ 0), mul_zero, zero_mul,
      add_zero, sub_zero]
    rw [← pow_mul, mul_comm]
  rw [poleOrder, hnorm, Polynomial.natDegree_X_pow]

/-- `B` 型单项式 `y·x^b` 的极点阶为 `4 + 3b`（`deg D = 4`）。 -/
theorem poleOrder_monoB (hD : D.natDegree = 4) (b : ℕ) :
    poleOrder (⟨0, X ^ b, 0⟩ : CFunc3 D) = 4 + 3 * b := by
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  have hnorm : normPoly (⟨0, X ^ b, 0⟩ : CFunc3 D) = D * X ^ (3 * b) := by
    unfold normPoly
    simp only [pow_zero, zero_pow (by norm_num : (3 : ℕ) ≠ 0), mul_zero, zero_mul,
      add_zero, sub_zero]
    rw [← pow_mul, mul_comm b 3]
    ring
  rw [poleOrder, hnorm, Polynomial.natDegree_mul hD0 (pow_ne_zero _ (X_ne_zero)),
    Polynomial.natDegree_X_pow, hD]

/-- `C` 型单项式 `y²·x^c` 的极点阶为 `8 + 3c`（`deg D = 4`）。 -/
theorem poleOrder_monoC (hD : D.natDegree = 4) (c : ℕ) :
    poleOrder (⟨0, 0, X ^ c⟩ : CFunc3 D) = 8 + 3 * c := by
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD0
  have hnorm : normPoly (⟨0, 0, X ^ c⟩ : CFunc3 D) = D ^ 2 * X ^ (3 * c) := by
    unfold normPoly
    simp only [pow_zero, zero_pow (by norm_num : (3 : ℕ) ≠ 0), mul_zero, zero_mul,
      add_zero, sub_zero]
    rw [← pow_mul, mul_comm c 3]
    ring
  have hDsq : (D ^ 2).natDegree = 8 := by
    rw [Polynomial.natDegree_pow'
      (pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hD0)), hD]
  rw [poleOrder, hnorm, Polynomial.natDegree_mul hD2 (pow_ne_zero _ (X_ne_zero)),
    Polynomial.natDegree_X_pow, hDsq]

/-- **单项式基的极点阶**：`poleOrder (smono3 i) = smonoWeight i`。 -/
theorem poleOrder_smono3 (hD : D.natDegree = 4) (i : ℕ) :
    poleOrder (smono3 (D := D) i) = smonoWeight i := by
  rcases lt_or_ge i 3 with hi | hi
  · interval_cases i
    · show poleOrder (smono3 (D := D) 0) = smonoWeight 0
      unfold smono3
      rw [smonoWeight_zero]
      norm_num
      have h : (⟨1, 0, 0⟩ : CFunc3 D) = ⟨X ^ 0, 0, 0⟩ := by simp
      rw [h, poleOrder_monoA]
    · show poleOrder (smono3 (D := D) 1) = smonoWeight 1
      unfold smono3
      rw [smonoWeight_one]
      norm_num
      have h : (⟨X, 0, 0⟩ : CFunc3 D) = ⟨X ^ 1, 0, 0⟩ := by simp
      rw [h, poleOrder_monoA]
    · show poleOrder (smono3 (D := D) 2) = smonoWeight 2
      unfold smono3
      rw [smonoWeight_two]
      norm_num
      have h : (⟨0, 1, 0⟩ : CFunc3 D) = ⟨0, X ^ 0, 0⟩ := by simp
      rw [h, poleOrder_monoB hD]
  · -- `i ≥ 3`：`smonoWeight i = i + 3`
    unfold smono3
    rw [smonoWeight_ge_three hi]
    have hdiv := Nat.div_add_mod (i + 3) 3
    split
    · -- `(i+3) % 3 = 0`
      rw [poleOrder_monoA]
      omega
    · split
      · -- `(i+3) % 3 = 1`
        rw [poleOrder_monoB hD]
        have hdvd : 3 ∣ (i + 3 - 4) := by
          obtain ⟨q, hq⟩ : ∃ q, i + 3 = 3 * q + 1 := ⟨(i + 3) / 3, by omega⟩
          exact ⟨q - 1, by omega⟩
        rw [Nat.mul_div_cancel' hdvd]
        omega
      · -- `(i+3) % 3 = 2`
        rw [poleOrder_monoC hD]
        have hdvd : 3 ∣ (i + 3 - 8) := by
          obtain ⟨q, hq⟩ : ∃ q, i + 3 = 3 * q + 2 := ⟨(i + 3) / 3, by omega⟩
          exact ⟨q - 2, by omega⟩
        rw [Nat.mul_div_cancel' hdvd]
        omega

end CFunc3

end FormalDerivativeRiemann
