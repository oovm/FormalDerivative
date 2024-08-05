import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Denumerable
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Tactic.ComputeDegree

/-!
# Davenport–Stothers 平方立方差（函数域）

在特征零域 `K` 上取 `X, Y ∈ K[t]`，`deg X = 2m`、`deg Y = 3m`、`m > 0`，`F = X^3 - Y^2 ≠ 0`。
形式对数微分给出清分母量 `W = 3 X' Y - 2 X Y'`，并满足精确恒等式

`Y * W = X * F' - 3 X' * F`。

由次数估计得 `deg F ≥ m + 1`（`W ≠ 0` 分支）。`W = 0` 的退化分支给出 `deg F = 6m`。
两条分支合起来给出不假设 `W ≠ 0` 的统一闭命题 `ds_deg_lower`；
文末两个验收样例分别在 `m = 1` 处检验取等与退化端点。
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

/-- `W(A, B) = 0` 且 `A ≠ B` 时，差 `A - B` 的次数等于 `B` 的次数。

证明只用首项系数比较：`W(A,B) = 0` 双线性给出 `W(R,B) = 0`（`R = A - B`），
即 `R · B' = R' · B`。`R` 为常数时右零左非零矛盾；`deg R ≥ 1` 时比较首项系数
得 `deg B = deg R`。全程不碰 `gcd`，避免 `whnf` 展开超时。 -/
theorem natDegree_sub_eq_of_wronskian_eq_zero {A B : K[X]}
    (hR0 : A - B ≠ 0) (hB1 : 1 ≤ B.natDegree)
    (hw : Polynomial.wronskian A B = 0) :
    (A - B).natDegree = B.natDegree := by
  set R : K[X] := A - B with hRdef
  have hRB : Polynomial.wronskian R B = 0 := by
    have hAeq : A = R + B := by rw [hRdef]; ring
    rw [hAeq, Polynomial.wronskian_add_left,
      Polynomial.wronskian_self_eq_zero, add_zero] at hw
    exact hw
  rw [Polynomial.wronskian] at hRB
  have hB0 : B ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hB1; omega
  have hB' : B.derivative ≠ 0 := by
    rw [Polynomial.derivative_ne_zero]; omega
  by_cases hRc : R.natDegree = 0
  · rw [Polynomial.derivative_eq_zero.mpr hRc, zero_mul, sub_zero] at hRB
    exact absurd hRB (mul_ne_zero hR0 hB')
  · have hR' : R.derivative ≠ 0 := by
      rw [Polynomial.derivative_ne_zero]; omega
    have heq : R * B.derivative = R.derivative * B := eq_of_sub_eq_zero hRB
    have hlc := congrArg leadingCoeff heq
    simp [hR0, hB', hR', hB0, Polynomial.leadingCoeff_derivative] at hlc
    have hlcR : leadingCoeff R ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR0
    have hlcB : leadingCoeff B ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB0
    rw [mul_assoc (leadingCoeff R) (R.natDegree : K) (leadingCoeff B),
      mul_comm (R.natDegree : K) (leadingCoeff B)] at hlc
    have h2 : leadingCoeff B * (B.natDegree : K) =
        leadingCoeff B * (R.natDegree : K) := mul_left_cancel₀ hlcR hlc
    have h3 : (B.natDegree : K) = (R.natDegree : K) := mul_left_cancel₀ hlcB h2
    rw [Nat.cast_inj (R := K)] at h3
    exact h3.symm

/-- 退化分支（`W = 0`）：非零余项的次数恰为 `6m`。 -/
theorem ds_deg_of_W_eq_zero {X Y : K[X]} {m : ℕ}
    (hm : 0 < m) (hY : Y.natDegree = 3 * m)
    (hW : dsW X Y = 0) (hF : X ^ 3 - Y ^ 2 ≠ 0) :
    (X ^ 3 - Y ^ 2).natDegree = 6 * m := by
  have hY0 : Y ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hY; omega
  have hrel : Polynomial.wronskian (X ^ 3) (Y ^ 2) = -(X ^ 2 * Y) * dsW X Y := by
    unfold dsW Polynomial.wronskian
    rw [Polynomial.derivative_pow, Polynomial.derivative_pow]
    ring_nf
  have hwr : Polynomial.wronskian (X ^ 3) (Y ^ 2) = 0 := by
    rw [hrel, hW, mul_zero]
  have hB1 : 1 ≤ (Y ^ 2).natDegree := by
    rw [Polynomial.natDegree_pow, hY]
    omega
  have h := natDegree_sub_eq_of_wronskian_eq_zero hF hB1 hwr
  rw [Polynomial.natDegree_pow, hY] at h
  omega

/-- 闭合形式：余项非零即给出统一下界 `deg(X^3 - Y^2) ≥ m + 1`，
两条分支（`W ≠ 0` 的定量下界、`W = 0` 的 `6m` 次数）合起来覆盖全部情形，
不需要把 `W ≠ 0` 作为假设。 -/
theorem ds_deg_lower {X Y : K[X]} {m : ℕ}
    (hm : 0 < m) (hX : X.natDegree = 2 * m) (hY : Y.natDegree = 3 * m)
    (hF : X ^ 3 - Y ^ 2 ≠ 0) :
    m + 1 ≤ (X ^ 3 - Y ^ 2).natDegree := by
  by_cases hW : dsW X Y = 0
  · rw [ds_deg_of_W_eq_zero hm hY hW hF]
    omega
  · exact ds_deg_lower_of_W_ne_zero hm hX hY hW

/-! ## 验收样例

两个样例分别检验下界的两个端点：
`m = 1` 的取等情形，以及 `W = 0` 时余项仍非零的退化情形。
有理系数的多项式恒等式通过在无穷域 `ℚ` 上逐点求值（`Polynomial.funext`）证明，
避免 `C (3/2)` 这类系数在环规范化中被当作原子。 -/

/-- 验收样例 1（取等）：`X = t^2 + 1`、`Y = t^3 + (3/2) t`，余项为 `1 + (3/4) t^2`。 -/
example :
    (Polynomial.X ^ 2 + 1 : ℚ[X]) ^ 3 -
        (Polynomial.X ^ 3 + Polynomial.C (3 / 2) * Polynomial.X) ^ 2 =
      Polynomial.C (3 / 4) * Polynomial.X ^ 2 + 1 := by
  apply Polynomial.funext
  intro x
  simp
  ring

/-- 验收样例 1：同一对多项式的 `W = -3 ≠ 0`。 -/
example : dsW (Polynomial.X ^ 2 + 1 : ℚ[X])
    (Polynomial.X ^ 3 + Polynomial.C (3 / 2) * Polynomial.X) = Polynomial.C (-3) := by
  unfold dsW
  simp
  apply Polynomial.funext
  intro x
  simp
  ring

/-- 验收样例 1：`deg(X^3 - Y^2) = 2 = m + 1`，即 `m = 1` 处下界取等。 -/
example : ((Polynomial.X ^ 2 + 1 : ℚ[X]) ^ 3 -
    (Polynomial.X ^ 3 + Polynomial.C (3 / 2) * Polynomial.X) ^ 2).natDegree = 2 := by
  have h : (Polynomial.X ^ 2 + 1 : ℚ[X]) ^ 3 -
      (Polynomial.X ^ 3 + Polynomial.C (3 / 2) * Polynomial.X) ^ 2 =
      Polynomial.C (3 / 4) * Polynomial.X ^ 2 + 1 := by
    apply Polynomial.funext
    intro x
    simp
    ring
  rw [h]
  compute_degree!

/-- 验收样例 2（退化）：`X = t^2`、`Y = 2 t^3`，`W = 0` 但余项 `-3 t^6` 非零，
说明“余项非零”本身不是微分非退化证书。 -/
example : dsW (Polynomial.X ^ 2 : ℚ[X]) ((2 : ℚ[X]) * Polynomial.X ^ 3) = 0 := by
  unfold dsW
  simp
  apply Polynomial.funext
  intro x
  simp
  ring

example : (Polynomial.X ^ 2 : ℚ[X]) ^ 3 - ((2 : ℚ[X]) * Polynomial.X ^ 3) ^ 2 =
    (-3 : ℚ[X]) * Polynomial.X ^ 6 := by
  apply Polynomial.funext
  intro x
  simp
  ring

/-- 验收样例 2：`deg(X^3 - Y^2) = 6 = 6 m`（`m = 1`），落在 `W = 0` 分支。 -/
example : ((Polynomial.X ^ 2 : ℚ[X]) ^ 3 -
    ((2 : ℚ[X]) * Polynomial.X ^ 3) ^ 2).natDegree = 6 := by
  have h : (Polynomial.X ^ 2 : ℚ[X]) ^ 3 - ((2 : ℚ[X]) * Polynomial.X ^ 3) ^ 2 =
      (-3 : ℚ[X]) * Polynomial.X ^ 6 := by
    apply Polynomial.funext
    intro x
    simp
    ring
  rw [h]
  compute_degree!

end FormalDerivative
