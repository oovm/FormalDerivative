import FormalDerivativeRiemann.BombieriEvenPrepare

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 偶数次超椭圆模型的单极点阶单项式序列

奇数次 `d = 2g+1` 的 Stepanov 用单项式 `1, x, x², …, y, xy, …`，极点阶
`min (2i) (i+g)` 严格递增（`HyperellipticBombieri.smonoG`）。偶数次 `d = 2g+2` 时

* 所有范数次数都是**偶数**（`y` 与 `x^{g+1}` 同为 `2g+2`），朴素序列的极点阶会**成对相等**，
  极点阶支配论证（`WofG_ne_zero`）随之失效；
* 修正办法：把“`y` 支”换成 `y − x^{g+1}`。它的范数是
  `x^{2k}·(X^{2g+2} − f)`，只要 `f` 的 `x^{2g+1}` 系数非零，
  `deg (f − X^{2g+2}) = 2g+1` 为**奇数**，于是极点阶

  `0, 2, 4, …, 2g, 2g+1, 2g+2, 2g+3, …`

  严格递增，且与奇数次完全同一公式 `min (2i) (i+g)`。该系数条件可由平移
  `x ↦ x + c` 归一化（`affCount_comp_X_add_C` 保证点数不变）。

本文件给出这条偶数次序列 `smonoE` 及其极点阶理论。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## 次数引理 -/

/-- **`deg (X^{2g+2} − f) = 2g+1`**：`f` 首一、`deg f = 2g+2`、`x^{2g+1}` 系数非零。 -/
theorem natDegree_X_pow_sub_even {f : F[X]} {g : ℕ} (hmonic : f.Monic)
    (hdeg : f.natDegree = 2 * g + 2) (hcoeff : f.coeff (2 * g + 1) ≠ 0) :
    (X ^ (2 * g + 2) - f).natDegree = 2 * g + 1 := by
  classical
  have key : ∀ n, (X ^ (2 * g + 2) - f).coeff n
      = (if n = 2 * g + 2 then (1 : F) else 0) - f.coeff n := by
    intro n
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [key m]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h | h
    · have hm2 : m = 2 * g + 2 := by omega
      rw [if_pos hm2, hm2, ← hdeg, hmonic.coeff_natDegree, sub_self]
    · rw [if_neg (by omega)]
      have hzero : f.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hzero, sub_zero]
  · rw [key (2 * g + 1), if_neg (by omega)]
    simpa using hcoeff

/-! ## 偶数次单项式序列 -/

/-- 偶数次的单项式序列：`x^i`（`i ≤ g`），以及 `i > g` 时的
`(y − x^{g+1})x^k`（`i − g` 奇）、`x^{(i+g)/2}`（`i − g` 偶）。

极点阶与奇数次同一公式 `min (2i) (i+g)`，且**严格递增**。 -/
noncomputable def smonoE (f : F[X]) (g : ℕ) (i : ℕ) : CFunc f :=
  if i ≤ g then ⟨X ^ i, 0⟩
  else if (i - g) % 2 = 1 then ⟨-X ^ (g + 1 + (i - g - 1) / 2), X ^ ((i - g - 1) / 2)⟩
  else ⟨X ^ ((i + g) / 2), 0⟩

/-- `y x^k − x^{g+1+k}` 的范数是 `x^{2k}·(X^{2g+2} − f)`。 -/
theorem CFunc.normPoly_shift {f : F[X]} (g k : ℕ) :
    CFunc.normPoly (⟨-X ^ (g + 1 + k), X ^ k⟩ : CFunc f)
      = X ^ (2 * k) * (X ^ (2 * g + 2) - f) := by
  have hnorm : CFunc.normPoly (⟨-X ^ (g + 1 + k), X ^ k⟩ : CFunc f)
      = (-X ^ (g + 1 + k)) ^ 2 - f * (X ^ k) ^ 2 := rfl
  rw [hnorm]
  have hA : ((-X ^ (g + 1 + k)) ^ 2 : F[X]) = X ^ (2 * k) * X ^ (2 * g + 2) := by
    have h1 : (-X ^ (g + 1 + k) : F[X]) ^ 2 = (X ^ (g + 1 + k)) ^ 2 := by
      rw [pow_two, neg_mul_neg, ← pow_two]
    rw [h1, ← pow_mul (X : F[X]) (g + 1 + k) 2,
      show (g + 1 + k) * 2 = 2 * k + (2 * g + 2) from by ring, pow_add]
  have hB : ((X ^ k) ^ 2 : F[X]) = X ^ (2 * k) := by
    rw [← pow_mul (X : F[X]) k 2, show k * 2 = 2 * k from by ring]
  rw [hA, hB, mul_sub]
  ring

namespace CFunc

variable {f : F[X]} {d g : ℕ}

/-- **偶数次单项式序列的极点阶**：`min (2i) (i+g)`（与奇数次同式，但值严格递增）。 -/
theorem poleOrder_smonoE (hmonic : f.Monic) (hdeg : f.natDegree = d) (hd : d = 2 * g + 2)
    (hcoeff : f.coeff (2 * g + 1) ≠ 0) (i : ℕ) :
    poleOrder (smonoE f g i) = min (2 * i) (i + g) := by
  classical
  have hdeg' : f.natDegree = 2 * g + 2 := by rw [hdeg, hd]
  have hE : (X ^ (2 * g + 2) - f).natDegree = 2 * g + 1 :=
    natDegree_X_pow_sub_even hmonic hdeg' hcoeff
  have hEne : (X ^ (2 * g + 2) - f) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hE
    omega
  by_cases hi : i ≤ g
  · rw [smonoE, if_pos hi, poleOrder_xpow, min_eq_left (by omega)]
  · rw [smonoE, if_neg hi]
    by_cases hpar : (i - g) % 2 = 1
    · have hmod : i - g = 2 * ((i - g) / 2) + 1 := by
        have h := Nat.div_add_mod (i - g) 2
        omega
      have hk : 2 * ((i - g - 1) / 2) = i - g - 1 :=
        Nat.mul_div_cancel' ⟨(i - g) / 2, by omega⟩
      rw [if_pos hpar, poleOrder, normPoly_shift]
      rw [Polynomial.natDegree_mul (pow_ne_zero _ X_ne_zero) hEne, Polynomial.natDegree_X_pow,
        hE, hk, min_eq_right (by omega)]
      omega
    · have hmod : i - g = 2 * ((i - g) / 2) := by
        have h := Nat.div_add_mod (i - g) 2
        omega
      have hdvd : 2 ∣ i + g := by
        have h1 : i + g = (i - g) + 2 * g := by omega
        rw [h1]
        exact Nat.dvd_add ⟨(i - g) / 2, by omega⟩ (dvd_mul_right 2 g)
      have hk : 2 * ((i + g) / 2) = i + g := Nat.mul_div_cancel' hdvd
      rw [if_neg hpar, poleOrder_xpow, hk, min_eq_right (by omega)]

/-- 偶数次单项式序列的极点阶**严格递增**。 -/
theorem poleOrder_smonoE_strictMono (hmonic : f.Monic) (hdeg : f.natDegree = d)
    (hd : d = 2 * g + 2) (hcoeff : f.coeff (2 * g + 1) ≠ 0) {i j : ℕ} (hij : i < j) :
    poleOrder (smonoE f g i) < poleOrder (smonoE f g j) := by
  rw [poleOrder_smonoE hmonic hdeg hd hcoeff, poleOrder_smonoE hmonic hdeg hd hcoeff]
  omega

/-- 偶数次单项式序列的范数非零。 -/
theorem normPoly_smonoE_ne_zero (hmonic : f.Monic) (hdeg : f.natDegree = d)
    (hd : d = 2 * g + 2) (hcoeff : f.coeff (2 * g + 1) ≠ 0) (i : ℕ) :
    normPoly (smonoE f g i) ≠ 0 := by
  classical
  have hdeg' : f.natDegree = 2 * g + 2 := by rw [hdeg, hd]
  have hE : (X ^ (2 * g + 2) - f).natDegree = 2 * g + 1 :=
    natDegree_X_pow_sub_even hmonic hdeg' hcoeff
  have hEne : (X ^ (2 * g + 2) - f) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hE
    omega
  by_cases hi : i ≤ g
  · rw [smonoE, if_pos hi, normPoly_xpow]
    exact pow_ne_zero _ X_ne_zero
  · rw [smonoE, if_neg hi]
    by_cases hpar : (i - g) % 2 = 1
    · rw [if_pos hpar, normPoly_shift]
      exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hEne
    · rw [if_neg hpar, normPoly_xpow]
      exact pow_ne_zero _ X_ne_zero

end CFunc

end FormalDerivativeRiemann
