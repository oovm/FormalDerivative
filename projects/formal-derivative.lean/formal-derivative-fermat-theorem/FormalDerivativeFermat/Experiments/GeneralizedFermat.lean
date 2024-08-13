import FormalDerivative.Algebra.FunctionField
import Mathlib.RingTheory.Radical.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum

/-!
# 广义费马方程（函数域）：`X^p + Y^q = Z^r`

在特征零、代数运算按 `A = X^p`、`B = Y^q`、`C = -(Z^r)` 走本项目的
Wronskian–根基链（`polynomial_abc_degree_of_wronskian_ne_zero`）。

对非常数情形（Wronskian 非零分支）得到

`H + 1 ≤ deg rad(ABC) ≤ deg X + deg Y + deg Z ≤ H (1/p + 1/q + 1/r)`，

其中 `H = max(deg A, deg B, deg C)`。当 `1/p + 1/q + 1/r ≤ 1` 时矛盾。
退化分支（`W = 0` 且互素）给出三个导数全为零，即全部常数。

因此只要 `1/p + 1/q + 1/r ≤ 1`（含 `(2,3,6)` 的等号情形，被 `-1` 排除），
本原非常数解不存在；`(2,2,2)` 不满足假设，确有勾股型解。

这不是整数广义费马或 Beal 猜想的陈述：全部工作在 `K[t]`。
-/

namespace FormalDerivative

open Polynomial UniqueFactorizationMonoid

set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

/-- 广义费马排除：指数 `≥ 2`、互素、`1/p + 1/q + 1/r ≤ 1` 时，
`X^p + Y^q = Z^r` 的本原解全是常数。 -/
theorem generalized_fermat_no_nonconstant
    {X Y Z : K[X]} {p q r : ℕ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (hcop : IsCoprime X Y)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hexp : (1 : ℚ) / p + (1 : ℚ) / q + (1 : ℚ) / r ≤ 1)
    (hF : X ^ p + Y ^ q = Z ^ r) :
    X.natDegree = 0 ∧ Y.natDegree = 0 ∧ Z.natDegree = 0 := by
  have hp0 : p ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  have hr0 : r ≠ 0 := by omega
  set A : K[X] := X ^ p with hAdef
  set B : K[X] := Y ^ q with hBdef
  set C : K[X] := -(Z ^ r) with hCdef
  have hAn : A ≠ 0 := pow_ne_zero p hX
  have hBn : B ≠ 0 := pow_ne_zero q hY
  have hCn : C ≠ 0 := neg_ne_zero.mpr (pow_ne_zero r hZ)
  have hsum0 : A + B + C = 0 := by
    rw [hAdef, hBdef, hCdef]
    rw [hF]
    abel
  have hsum1 : B + C + A = 0 := by
    rw [show B + C + A = A + B + C by abel, hsum0]
  have hsum2 : C + A + B = 0 := by
    rw [show C + A + B = A + B + C by abel, hsum0]
  have hZr : A + B = Z ^ r := by
    rw [hAdef, hBdef]
    exact hF
  have hcopAB : IsCoprime A B := hcop.pow_left.pow_right
  have hcopBC : IsCoprime B C := by
    have h : IsCoprime B (A + B * 1) := hcopAB.symm.add_mul_left_right 1
    have h' : IsCoprime B (A + B) := by simpa [mul_one] using h
    rw [hZr] at h'
    exact h'.neg_right
  have hcopCA : IsCoprime C A := by
    have h : IsCoprime A (B + A * 1) := hcopAB.add_mul_left_right 1
    have h' : IsCoprime A (B + A) := by simpa [mul_one] using h
    rw [show B + A = Z ^ r by rw [add_comm]; exact hZr] at h'
    exact h'.symm.neg_left
  have hrad_eq : radical (A * B * C) = radical (X * Y * Z) := by
    rw [hAdef, hBdef, hCdef]
    rw [show X ^ p * Y ^ q * -(Z ^ r) = -(X ^ p * Y ^ q * Z ^ r) by ring]
    rw [UniqueFactorizationDomain.radical_neg]
    rw [radical_eq_iff_primeFactors_eq]
    rw [primeFactors_mul_eq_union (mul_ne_zero (pow_ne_zero p hX) (pow_ne_zero q hY))
      (pow_ne_zero r hZ)]
    rw [primeFactors_mul_eq_union (pow_ne_zero p hX) (pow_ne_zero q hY)]
    rw [primeFactors_pow _ hp0, primeFactors_pow _ hq0, primeFactors_pow _ hr0]
    rw [primeFactors_mul_eq_union (mul_ne_zero hX hY) hZ]
    rw [primeFactors_mul_eq_union hX hY]
  have hradle : (radical (A * B * C)).natDegree ≤
      X.natDegree + Y.natDegree + Z.natDegree := by
    rw [hrad_eq]
    calc (radical (X * Y * Z)).natDegree ≤ (X * Y * Z).natDegree :=
          natDegree_radical_le
      _ = X.natDegree + Y.natDegree + Z.natDegree := by
          rw [Polynomial.natDegree_mul (mul_ne_zero hX hY) hZ,
            Polynomial.natDegree_mul hX hY]
  by_cases hw : Polynomial.wronskian A B = 0
  · -- 退化分支：互素 + Wronskian 为零 ⟹ 三个导数全为零 ⟹ 全常数
    obtain ⟨hAder, hBder⟩ := (IsCoprime.wronskian_eq_zero_iff hcopAB).mp hw
    have hXder : X.derivative = 0 := by
      rw [hAdef, Polynomial.derivative_pow] at hAder
      exact (mul_eq_zero.mp hAder).resolve_left
        (mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hp0))
          (pow_ne_zero (p - 1) hX))
    have hYder : Y.derivative = 0 := by
      rw [hBdef, Polynomial.derivative_pow] at hBder
      exact (mul_eq_zero.mp hBder).resolve_left
        (mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hq0))
          (pow_ne_zero (q - 1) hY))
    have hZder : Z.derivative = 0 := by
      have h : (Z ^ r).derivative = 0 := by
        rw [← hF, Polynomial.derivative_add, Polynomial.derivative_pow,
          Polynomial.derivative_pow, hXder, hYder]
        simp
      rw [Polynomial.derivative_pow] at h
      exact (mul_eq_zero.mp h).resolve_left
        (mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hr0))
          (pow_ne_zero (r - 1) hZ))
    exact ⟨Polynomial.derivative_eq_zero.mp hXder,
      Polynomial.derivative_eq_zero.mp hYder,
      Polynomial.derivative_eq_zero.mp hZder⟩
  · -- 定量分支：三个循环排列各给一条次数 + 1 下界
    have hw_bc : Polynomial.wronskian B C ≠ 0 := by
      rwa [← Polynomial.wronskian_eq_of_sum_zero hsum0]
    have hw_ca : Polynomial.wronskian C A ≠ 0 := by
      rwa [Polynomial.wronskian_eq_of_sum_zero hsum2]
    have hdegA : A.natDegree + 1 ≤ (radical (A * B * C)).natDegree := by
      have h := polynomial_abc_degree_of_wronskian_ne_zero
        hBn hCn hAn hcopBC hsum1 hw_bc
      have hprod : B * C * A = A * B * C := by ring
      rwa [hprod] at h
    have hdegB : B.natDegree + 1 ≤ (radical (A * B * C)).natDegree := by
      have h := polynomial_abc_degree_of_wronskian_ne_zero
        hCn hAn hBn hcopCA hsum2 hw_ca
      have hprod : C * A * B = A * B * C := by ring
      rwa [hprod] at h
    have hdegC : C.natDegree + 1 ≤ (radical (A * B * C)).natDegree :=
      polynomial_abc_degree_of_wronskian_ne_zero hAn hBn hCn hcopAB hsum0 hw
    set H : ℕ := max A.natDegree (max B.natDegree C.natDegree) with hHdef
    have hH : H + 1 ≤ (radical (A * B * C)).natDegree := by
      rw [hHdef]
      rcases max_choice A.natDegree (max B.natDegree C.natDegree) with h | h
      · rw [h]
        exact hdegA
      · rcases max_choice B.natDegree C.natDegree with h' | h'
        · rw [h, h']
          exact hdegB
        · rw [h, h']
          exact hdegC
    by_cases hH0 : H = 0
    · -- 全常数：结论直接成立
      have hAle : A.natDegree ≤ H := by
        rw [hHdef]
        exact le_max_left _ _
      have hBle : B.natDegree ≤ H := by
        rw [hHdef]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      have hCle : C.natDegree ≤ H := by
        rw [hHdef]
        exact le_trans (le_max_right _ _) (le_max_right _ _)
      have hdX : X.natDegree = 0 := by
        have : A.natDegree = 0 := by omega
        rw [hAdef, Polynomial.natDegree_pow] at this
        exact (Nat.mul_eq_zero.mp this).resolve_left hp0
      have hdY : Y.natDegree = 0 := by
        have : B.natDegree = 0 := by omega
        rw [hBdef, Polynomial.natDegree_pow] at this
        exact (Nat.mul_eq_zero.mp this).resolve_left hq0
      have hdZ : Z.natDegree = 0 := by
        have : C.natDegree = 0 := by omega
        rw [hCdef, Polynomial.natDegree_neg, Polynomial.natDegree_pow] at this
        exact (Nat.mul_eq_zero.mp this).resolve_left hr0
      exact ⟨hdX, hdY, hdZ⟩
    · have h1 : H + 1 ≤ X.natDegree + Y.natDegree + Z.natDegree :=
        hH.trans hradle
      have hpH : (p : ℚ) * X.natDegree ≤ (H : ℚ) := by
        have : A.natDegree ≤ H := by
          rw [hHdef]
          exact le_max_left _ _
        rw [hAdef, Polynomial.natDegree_pow] at this
        exact_mod_cast this
      have hqH : (q : ℚ) * Y.natDegree ≤ (H : ℚ) := by
        have : B.natDegree ≤ H := by
          rw [hHdef]
          exact le_trans (le_max_left _ _) (le_max_right _ _)
        rw [hBdef, Polynomial.natDegree_pow] at this
        exact_mod_cast this
      have hrH : (r : ℚ) * Z.natDegree ≤ (H : ℚ) := by
        have : C.natDegree ≤ H := by
          rw [hHdef]
          exact le_trans (le_max_right _ _) (le_max_right _ _)
        rw [hCdef, Polynomial.natDegree_neg, Polynomial.natDegree_pow] at this
        exact_mod_cast this
      have hXle : (X.natDegree : ℚ) ≤ (H : ℚ) / p := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < p)), mul_comm]
        exact hpH
      have hYle : (Y.natDegree : ℚ) ≤ (H : ℚ) / q := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < q)), mul_comm]
        exact hqH
      have hZle : (Z.natDegree : ℚ) ≤ (H : ℚ) / r := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < r)), mul_comm]
        exact hrH
      have hcontra : (H : ℚ) + 1 ≤
          (H : ℚ) * ((1 : ℚ) / p + (1 : ℚ) / q + (1 : ℚ) / r) := by
        calc (H : ℚ) + 1 ≤ (X.natDegree : ℚ) + (Y.natDegree : ℚ) + (Z.natDegree : ℚ) :=
              by exact_mod_cast h1
          _ ≤ (H : ℚ) / p + (H : ℚ) / q + (H : ℚ) / r :=
              add_le_add (add_le_add hXle hYle) hZle
          _ = (H : ℚ) * ((1 : ℚ) / p + (1 : ℚ) / q + (1 : ℚ) / r) := by ring
      have hle : (H : ℚ) * ((1 : ℚ) / p + (1 : ℚ) / q + (1 : ℚ) / r) ≤ (H : ℚ) := by
        refine (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)).trans ?_
        rw [mul_one]
      have : (H : ℚ) + 1 ≤ (H : ℚ) := le_trans hcontra hle
      linarith

/-! ## 验收样例

`(2,3,6)` 恰在等号处仍被 `+1` 排除；`(2,2,2)` 不满足指数预算，
其勾股型本原解说明“指数相同”本身不是障碍。 -/

/-- `(2,3,6)`：`1/2 + 1/3 + 1/6 = 1`，恰在等号处，仍满足定理的指数预算假设。 -/
example : (1 : ℚ) / 2 + 1 / 3 + 1 / 6 ≤ 1 := by
  norm_num

/-- `(2,2,2)`：`1/2 + 1/2 + 1/2 > 1`，不满足定理假设。 -/
example : ¬ ((1 : ℚ) / 2 + 1 / 2 + 1 / 2 ≤ 1) := by
  norm_num

/-- `(2,2,2)` 的勾股型本原解：`(t^2 - 1)^2 + (2t)^2 = (t^2 + 1)^2`。 -/
example : ((Polynomial.X ^ 2 - 1 : ℚ[X]) ^ 2 + ((2 : ℚ[X]) * Polynomial.X) ^ 2) =
    (Polynomial.X ^ 2 + 1) ^ 2 := by
  ring

end FormalDerivative
