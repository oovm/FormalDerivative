import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

import FormalDerivativeRiemann.QuadraticFamily

/-!
# `𝔽₅` 判别例：一次素元平方项是否带因子 2

本文件实现验收意见的第 2 项。取 `𝔽₅` 与模 `M = T(T-1)(T-2)`，特征为三个取值处的
二次特征乘积。五个一次素元中三个特征为零，另两个特征均为 `+1`，故

* `r₁ = Σ_{deg 1} χ = 2`；
* `Σ_{deg 1} χ² = 2`。

正确的第二读数是 `r₂ = 2·Σ_{deg 2}χ + Σ_{deg 1}χ² = 2·2 + 2 = 6`；
错误公式 `2·Σ_{deg 2}χ + 2·Σ_{deg 1}χ² = 8`。另一方面，直接枚举全部 25 个首一二次式
给出 `c₂ = Σ_{deg 2}χ = 5`，于是 `2c₂ - r₁² = 10 - 4 = 6`。错误公式与直接和不相容，
这正是本判别例的用途。

同时给出 `L = 1 + 2u + 5u²` 的零点结论：若 `u = 5^{-s}` 是根，则 `Re s = 1/2`。
与 `𝔽₃` 单例不同，这里不把 `L` 的全部系数当作假设：一次、二次系数由直接枚举给出；
三次以上的整体抵消与 `F3Closed` 相同的余类论证尚未在本文件形式化，见文末边界。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial
open scoped BigOperators

/-! ## 可计算的 `𝔽₅` 二次特征 -/

/-- `𝔽₅` 的二次特征：平方剩余为 `1, 4`。 -/
def eta5Z (x : ZMod 5) : ℤ :=
  if x = 0 then 0 else if x = 1 ∨ x = 4 then 1 else -1

/-- `T - t` 在 `j` 处的取值。 -/
def linEval (t j : ZMod 5) : ZMod 5 :=
  j - t

/-- 一次多项式的特征。 -/
def lin5 (t : ZMod 5) : ℤ :=
  eta5Z (linEval t 0) * eta5Z (linEval t 1) * eta5Z (linEval t 2)

/-- 首一二次式 `T² + bT + c` 在 `j` 处的取值。 -/
def quadEval (c b j : ZMod 5) : ZMod 5 :=
  j ^ 2 + b * j + c

/-- 首一二次式的特征。 -/
def quad5 (c b : ZMod 5) : ℤ :=
  eta5Z (quadEval c b 0) * eta5Z (quadEval c b 1) * eta5Z (quadEval c b 2)

/-- 一次读数 `r₁`。 -/
def linSum5 : ℤ :=
  ∑ t : ZMod 5, lin5 t

/-- 一次素元的平方和 `Σ χ²`。 -/
def linSqSum5 : ℤ :=
  ∑ t : ZMod 5, (lin5 t) ^ 2

/-- 不可约二次式上的特征和 `Σ_{deg 2} χ`。 -/
def irrSum5 : ℤ :=
  ∑ p : ZMod 5 × ZMod 5,
    if (∀ j : ZMod 5, quadEval p.1 p.2 j ≠ 0) then quad5 p.1 p.2 else 0

/-- 全部首一二次式上的特征和，即 `L` 的二次系数 `c₂`。 -/
def quadSum5 : ℤ :=
  ∑ p : ZMod 5 × ZMod 5, quad5 p.1 p.2

/-! ## 数值 -/

/-- `r₁ = 2`。 -/
theorem linSum5_eq : linSum5 = 2 := by
  decide

/-- `Σ_{deg 1} χ² = 2`。 -/
theorem linSqSum5_eq : linSqSum5 = 2 := by
  decide

/-- `Σ_{deg 2} χ = 2`（仅不可约二次式）。 -/
theorem irrSum5_eq : irrSum5 = 2 := by
  decide

/-- 直接枚举全部 25 个首一二次式：`c₂ = 5`。 -/
theorem quadSum5_eq : quadSum5 = 5 := by
  decide

/-- 正确的第二读数：`2·Σ_{deg 2}χ + Σ_{deg 1}χ² = 6`。 -/
theorem r2_correct : 2 * irrSum5 + linSqSum5 = 6 := by
  decide

/-- 错误公式 `2·Σ_{deg 2}χ + 2·Σ_{deg 1}χ²` 会得到 `8`。 -/
theorem r2_wrong : 2 * irrSum5 + 2 * linSqSum5 = 8 := by
  decide

/-- 读数与直接系数和相容：`2c₂ − r₁² = r₂`。 -/
theorem readings_agree :
    2 * quadSum5 - linSum5 ^ 2 = 2 * irrSum5 + linSqSum5 := by
  decide

/-- 错误公式与直接系数和不相容。 -/
theorem wrong_formula_contradicts :
    2 * quadSum5 - linSum5 ^ 2 ≠ 2 * irrSum5 + 2 * linSqSum5 := by
  decide

/-! ## 与多项式特征和对接 -/

/-- 模 `M = T(T-1)(T-2)` 的二次特征（多项式层）。 -/
noncomputable def chi5 (f : (ZMod 5)[X]) : ℤ :=
  eta5Z (f.eval 0) * eta5Z (f.eval 1) * eta5Z (f.eval 2)

/-- 首一二次多项式 `T² + bT + c`。 -/
noncomputable def monicQuad5 (c b : ZMod 5) : (ZMod 5)[X] :=
  X ^ 2 + C b * X + C c

/-- `chi5` 在一次多项式上等于 `lin5`。 -/
theorem chi5_linear (t : ZMod 5) : chi5 (X - C t) = lin5 t := by
  unfold chi5 lin5 linEval
  simp

/-- `chi5` 在首一二次式上等于 `quad5`。 -/
theorem chi5_monicQuad (c b : ZMod 5) : chi5 (monicQuad5 c b) = quad5 c b := by
  unfold chi5 monicQuad5 quad5 quadEval
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]

/-- 模 `M = T(T-1)(T-2)`。 -/
noncomputable def modulus5 : (ZMod 5)[X] :=
  X * (X - C 1) * (X - C 2)

/-- `M(0) = M(1) = M(2) = 0`。 -/
theorem modulus5_eval_zero : modulus5.eval 0 = 0 := by
  simp [modulus5]

theorem modulus5_eval_one : modulus5.eval 1 = 0 := by
  simp [modulus5]

theorem modulus5_eval_two : modulus5.eval 2 = 0 := by
  simp [modulus5]

/-! ## 判别例的 `L` 与临界线 -/

/-- 由直接枚举确定的 `L = 1 + r₁u + c₂u²`。 -/
noncomputable def L5 (u : ℂ) : ℂ :=
  1 + 2 * u + 5 * u ^ 2

/-- `L5` 与整族结构层的 `1 - a u + q u²` 一致（`q = 5`，`a = -2`）。 -/
theorem L5_eq_family (u : ℂ) : L5 u = familyL 5 (-2) u := by
  unfold L5 familyL
  push_cast
  ring

/-- `𝔽₅` 判别例的临界线：`u = 5^{-s}` 是 `L5` 的根则 `Re s = 1/2`。 -/
theorem critical_line_F5 {u s : ℂ} (hu : L5 u = 0)
    (hs : u = (5 : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  have h : familyL 5 (-2 : ℝ) u = 0 := by
    rw [← L5_eq_family u]
    exact hu
  exact familyL_critical_line (q := 5) (a := -2) (by norm_num) (by norm_num) h hs

end FormalDerivativeRiemann
