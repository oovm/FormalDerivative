import FormalDerivativeRiemann.KummerCubicBombieriBasisGen
import FormalDerivativeRiemann.KummerCubicBombieriToolkit

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 单项式扭幂的精确极点阶：任意次数（逻辑块 S24）

把 S8b-3c1 的 `poleOrder_powFrob_monoB/C`、`poleOrder_powFrob_smono3`
从 `deg D = 4` 推广到任意 `deg D = d`（`3 ∤ d`）：

* `arith_B_gen`、`arith_C_gen`：`d + 3(dq + be) = e(d+3b)`、`2d + 3(2dq + ce) = e(2d+3c)`
  （`e = 3q+1`）；
* `poleOrder_powFrob_monoB_gen` / `monoC_gen`：单项式无抵消，
  极点阶精确等于 `p^k·(d+3b)`、`p^k·(2d+3c)`；
* `poleOrder_powFrob_smono3Gen`：`poleOrder (powFrob p k (smono3Gen d i))
  = p^k · smonoWeightGen d i`。

这是 S25 辅助函数 `W ≠ 0` 支配论证的最后一块拼图。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F]

namespace CFunc3

variable {D : F[X]}

/-! ## 标量指数运算 -/

/-- `d + 3·(d·q + b·e) = e·(d + 3b)`（`e = 3q+1`）。 -/
theorem arith_B_gen (d e q b : ℕ) (he : e = 3 * q + 1) :
    d + 3 * (d * q + b * e) = e * (d + 3 * b) := by
  rw [he]; ring

/-- `2d + 3·(2d·q + c·e) = e·(2d + 3c)`（`e = 3q+1`）。 -/
theorem arith_C_gen (d e q c : ℕ) (he : e = 3 * q + 1) :
    2 * d + 3 * (2 * d * q + c * e) = e * (2 * d + 3 * c) := by
  rw [he]; ring

section Monomial

variable {p k : ℕ} [Fact p.Prime]

/-- `B` 型单项式扭幂（任意 `d`）：`y·x^b ↦ D^q·x^{b·p^k}`，
极点阶精确为 `p^k·(d+3b)`。 -/
theorem poleOrder_powFrob_monoB_gen {d : ℕ} (hD : D.natDegree = d) (hD0 : D ≠ 0)
    (he1 : 0 < p ^ k) (h3 : 3 ∣ p ^ k - 1) (b : ℕ) :
    poleOrder (powFrob p k (⟨0, X ^ b, 0⟩ : CFunc3 D)) = p ^ k * (d + 3 * b) := by
  have he1' : p ^ k ≠ 0 := he1.ne'
  have hpk : p ^ k = 3 * ((p ^ k - 1) / 3) + 1 := by
    have h := Nat.div_mul_cancel h3
    omega
  have hpow : powFrob p k (⟨0, X ^ b, 0⟩ : CFunc3 D)
      = ⟨0, D ^ ((p ^ k - 1) / 3) * X ^ (b * p ^ k), 0⟩ := by
    unfold powFrob
    simp only [zero_pow he1', mul_zero]
    rw [← pow_mul]
  rw [hpow]
  have hTne : (D ^ ((p ^ k - 1) / 3) * X ^ (b * p ^ k)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hD0) (pow_ne_zero _ X_ne_zero)
  have hnorm : normPoly (⟨0, D ^ ((p ^ k - 1) / 3) * X ^ (b * p ^ k), 0⟩ : CFunc3 D)
      = D * (D ^ ((p ^ k - 1) / 3) * X ^ (b * p ^ k)) ^ 3 := by
    unfold normPoly
    simp only [pow_zero, zero_pow (by norm_num : (3 : ℕ) ≠ 0), mul_zero, zero_mul,
      zero_add, add_zero, sub_zero]
  have hTdeg : (D ^ ((p ^ k - 1) / 3) * X ^ (b * p ^ k)).natDegree
      = d * ((p ^ k - 1) / 3) + b * p ^ k := by
    have hDq : (D ^ ((p ^ k - 1) / 3)).natDegree = d * ((p ^ k - 1) / 3) := by
      rw [Polynomial.natDegree_pow'
        (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hD0)), hD]
      ring
    rw [Polynomial.natDegree_mul (pow_ne_zero _ hD0) (pow_ne_zero _ X_ne_zero),
      hDq, Polynomial.natDegree_X_pow]
  rw [poleOrder, hnorm, Polynomial.natDegree_mul hD0 (pow_ne_zero 3 hTne),
    Polynomial.natDegree_pow'
      (pow_ne_zero 3 (Polynomial.leadingCoeff_ne_zero.mpr hTne)), hTdeg, hD]
  exact arith_B_gen d (p ^ k) ((p ^ k - 1) / 3) b hpk

/-- `C` 型单项式扭幂（任意 `d`）：`y²·x^c ↦ D^{2q}·x^{c·p^k}`，
极点阶精确为 `p^k·(2d+3c)`。 -/
theorem poleOrder_powFrob_monoC_gen {d : ℕ} (hD : D.natDegree = d) (hD0 : D ≠ 0)
    (he1 : 0 < p ^ k) (h3 : 3 ∣ p ^ k - 1) (c : ℕ) :
    poleOrder (powFrob p k (⟨0, 0, X ^ c⟩ : CFunc3 D)) = p ^ k * (2 * d + 3 * c) := by
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD0
  have he1' : p ^ k ≠ 0 := he1.ne'
  have hpk : p ^ k = 3 * ((p ^ k - 1) / 3) + 1 := by
    have h := Nat.div_mul_cancel h3
    omega
  have hpow : powFrob p k (⟨0, 0, X ^ c⟩ : CFunc3 D)
      = ⟨0, 0, D ^ (2 * ((p ^ k - 1) / 3)) * X ^ (c * p ^ k)⟩ := by
    unfold powFrob
    simp only [zero_pow he1', mul_zero]
    rw [← pow_mul]
  rw [hpow]
  have hTne : (D ^ (2 * ((p ^ k - 1) / 3)) * X ^ (c * p ^ k)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hD0) (pow_ne_zero _ X_ne_zero)
  have hnorm : normPoly (⟨0, 0, D ^ (2 * ((p ^ k - 1) / 3)) * X ^ (c * p ^ k)⟩ : CFunc3 D)
      = D ^ 2 * (D ^ (2 * ((p ^ k - 1) / 3)) * X ^ (c * p ^ k)) ^ 3 := by
    unfold normPoly
    simp only [pow_zero, zero_pow (by norm_num : (3 : ℕ) ≠ 0), mul_zero, zero_mul,
      zero_add, add_zero, sub_zero]
  have hTdeg : (D ^ (2 * ((p ^ k - 1) / 3)) * X ^ (c * p ^ k)).natDegree
      = 2 * d * ((p ^ k - 1) / 3) + c * p ^ k := by
    have hDq : (D ^ (2 * ((p ^ k - 1) / 3))).natDegree
        = 2 * d * ((p ^ k - 1) / 3) := by
      rw [Polynomial.natDegree_pow'
        (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hD0)), hD]
      ring
    rw [Polynomial.natDegree_mul (pow_ne_zero _ hD0) (pow_ne_zero _ X_ne_zero),
      hDq, Polynomial.natDegree_X_pow]
  have hDsq : (D ^ 2).natDegree = 2 * d := by
    rw [Polynomial.natDegree_pow'
      (pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hD0)), hD]
  rw [poleOrder, hnorm, Polynomial.natDegree_mul hD2 (pow_ne_zero 3 hTne),
    Polynomial.natDegree_pow'
      (pow_ne_zero 3 (Polynomial.leadingCoeff_ne_zero.mpr hTne)), hTdeg, hDsq]
  exact arith_C_gen d (p ^ k) ((p ^ k - 1) / 3) c hpk

end Monomial

/-- **单项式基扭幂的极点阶（任意 `d`）**：
`poleOrder (powFrob p k (smono3Gen d i)) = p^k · smonoWeightGen d i`。 -/
theorem poleOrder_powFrob_smono3Gen {d : ℕ} (hD : D.natDegree = d) (hd : d % 3 ≠ 0)
    {p k : ℕ} [Fact p.Prime] (he1 : 0 < p ^ k) (h3 : 3 ∣ p ^ k - 1) (i : ℕ) :
    poleOrder (powFrob p k (smono3Gen (D := D) d i)) = p ^ k * smonoWeightGen d i := by
  have hd0 : d ≠ 0 := by
    intro h0
    exact hd (by rw [h0])
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hD
    exact hd0 hD.symm
  set w := smonoWeightGen d i with hw
  have hgood : goodWeight d w := by rw [hw]; exact smonoWeightGen_good hd
  have hne : d % 3 ≠ (2 * d) % 3 := by
    intro h
    have h2 : (2 * d) % 3 = (2 * (d % 3)) % 3 := by rw [Nat.mul_mod]
    have : d % 3 = 0 := by omega
    exact hd this
  unfold smono3Gen
  by_cases h0 : w % 3 = 0
  · rw [if_pos h0, poleOrder_powFrob_monoA]
    have h3w : 3 * (w / 3) = w := by
      have h := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0)
      omega
    rw [← hw, h3w]
  · by_cases h1 : w % 3 = d % 3
    · rw [if_neg h0, if_pos h1, poleOrder_powFrob_monoB_gen (D := D) hD hD0 he1 h3]
      have hdw : d ≤ w := by
        rcases hgood with h | ⟨-, h⟩ | ⟨heq, -⟩
        · exact absurd h h0
        · exact h
        · exact absurd (h1.symm.trans heq) hne
      have hsub : (w - d) % 3 = 0 := by
        have hm1 : (w - d) % 3 < 3 := Nat.mod_lt _ (by norm_num)
        have hm2 : d % 3 < 3 := Nat.mod_lt _ (by norm_num)
        have heq := Nat.add_mod (w - d) d 3
        rw [Nat.sub_add_cancel hdw, h1] at heq
        omega
      have h3w : 3 * ((w - d) / 3) = w - d := by
        have h := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hsub)
        omega
      rw [← hw, h3w]
      congr 1
      omega
    · rw [if_neg h0, if_neg h1, poleOrder_powFrob_monoC_gen (D := D) hD hD0 he1 h3]
      have h2dw : 2 * d ≤ w := by
        rcases hgood with h | ⟨heq, -⟩ | ⟨-, h⟩
        · exact absurd h h0
        · exact absurd heq h1
        · exact h
      have hmod : w % 3 = (2 * d) % 3 := by
        rcases hgood with h | ⟨heq, -⟩ | ⟨heq, -⟩
        · exact absurd h h0
        · exact absurd heq h1
        · exact heq
      have hsub : (w - 2 * d) % 3 = 0 := by
        have hm1 : (w - 2 * d) % 3 < 3 := Nat.mod_lt _ (by norm_num)
        have hm2 : (2 * d) % 3 < 3 := Nat.mod_lt _ (by norm_num)
        have heq := Nat.add_mod (w - 2 * d) (2 * d) 3
        rw [Nat.sub_add_cancel h2dw, hmod] at heq
        omega
      have h3w : 3 * ((w - 2 * d) / 3) = w - 2 * d := by
        have h := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hsub)
        omega
      rw [← hw, h3w]
      congr 1
      omega

end CFunc3

end FormalDerivativeRiemann
