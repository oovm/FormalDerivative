import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Wronskian

/-!
# Davenport–Stothers 平方立方差（函数域）

在特征零域 `K` 上取 `X, Y ∈ K[t]`，`deg X = 2m`、`deg Y = 3m`、`m > 0`，`F = X^3 - Y^2 ≠ 0`。
形式对数微分给出清分母量 `W = 3 X' Y - 2 X Y'`，并满足精确恒等式

`Y * W = X * F' - 3 X' * F`。

由次数估计得 `deg F ≥ m + 1`（`W ≠ 0` 分支）。`W = 0` 的退化分支给出 `deg F = 6m`。
-/

namespace FormalDerivative

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- 平方立方差的清分母 Wronskian 量 `W = 3 X' Y - 2 X Y'`。 -/
noncomputable def dsW (X Y : K[X]) : K[X] :=
  C 3 * X.derivative * Y - C 2 * X * Y.derivative

/-- 关键恒等式 `Y * W = X * F' - 3 X' * F`，`F = X^3 - Y^2`。 -/
theorem dsW_identity (X Y : K[X]) :
    Y * dsW X Y = X * (X ^ 3 - Y ^ 2).derivative - C 3 * X.derivative * (X ^ 3 - Y ^ 2) := by
  unfold dsW
  rw [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_pow]
  ring

/-- 主结果（`W ≠ 0` 分支）：`deg(X^3 - Y^2) ≥ m + 1`。 -/
theorem ds_deg_lower_of_W_ne_zero {X Y : K[X]} {m : ℕ}
    (hm : 0 < m) (hX : X.natDegree = 2 * m) (hY : Y.natDegree = 3 * m)
    (hW : dsW X Y ≠ 0) :
    m + 1 ≤ (X ^ 3 - Y ^ 2).natDegree := by
  set F : K[X] := X ^ 3 - Y ^ 2 with hFdef
  have hX0 : X ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hX; omega
  have hY0 : Y ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hY; omega
  have hF0 : F ≠ 0 := by
    intro hF
    apply hW
    have hid := dsW_identity X Y
    rw [← hFdef] at hid
    rw [hF] at hid
    simp only [derivative_zero, mul_zero, sub_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left hY0
  have hXd : X.derivative ≠ 0 := by
    rw [Polynomial.derivative_ne_zero]; rw [hX]; omega
  have hL : (Y * dsW X Y).natDegree = 3 * m + (dsW X Y).natDegree := by
    rw [Polynomial.natDegree_mul hY0 hW, hY]
  have hA : (X * F.derivative).natDegree ≤ 2 * m + F.natDegree - 1 := by
    by_cases hFd : F.derivative = 0
    · rw [hFd, mul_zero, Polynomial.natDegree_zero]
      omega
    · have hF1 : 1 ≤ F.natDegree := by
        have := Polynomial.derivative_ne_zero.mp hFd; omega
      rw [Polynomial.natDegree_mul hX0 hFd, hX]
      have hder := Polynomial.natDegree_derivative_le F
      omega
  have hB : (C 3 * X.derivative * F).natDegree ≤ 2 * m + F.natDegree - 1 := by
    rw [Polynomial.natDegree_mul
        (mul_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num)) hXd) hF0,
      Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (by norm_num)) hXd,
      Polynomial.natDegree_C, zero_add]
    have hder := Polynomial.natDegree_derivative_le X
    omega
  have hR : (X * F.derivative - C 3 * X.derivative * F).natDegree ≤
      2 * m + F.natDegree - 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [max_le_iff]
    exact ⟨hA, hB⟩
  have hid := dsW_identity X Y
  rw [← hFdef] at hid
  have heq : (Y * dsW X Y).natDegree =
      (X * F.derivative - C 3 * X.derivative * F).natDegree := by rw [hid]
  rw [hL] at heq
  omega

end FormalDerivative
