import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

import FormalDerivativeRiemann.F3Quadratic
import FormalDerivativeRiemann.F3LFunction

/-!
# 𝔽₃ 例子的导数读数与 `L = 1 + 3u²`

本文件实现 [10 计划](../../../../规划设计/formal-derivative/10-RH从有限域二次特征起步.md)
第二步“导数给出读数”：

* 第一读数：`[u]δL/L = Σ_{deg P = 1} χ(P)`。三个一次首一素元 `T - j` 都整除模
  `T³ - T`，在 `j` 处取零，特征全为零，故第一读数为 `0`（`firstReading`）。
* 第二读数：`[u²]δL/L = 2·Σ_{二次素元}χ(P) + Σ_{一次素元}χ(P)²`。
  一次素元的平方项来自局部因子的 `k = 2` 项，权重为 `deg(P) = 1`，不带因子 2。
  九个首一二次式中恰三个无根（不可约，`irreducible_monicQuad`）：
  `T² + 1`、`T² + T + 2`、`T² + 2T + 2`，特征值都是 `+1`（`quadReading_eq_three`）；
  一次项的平方特征和为零。故第二读数为 `6`（`secondReading_eq_six`）。
* 系数比较：对 `L = 1 + aX + bX²`，`L·(r₁X + r₂X²)` 与 `X·L'` 在一、二次项一致
  给出 `r₁ = a`、`r₂ = 2b − a²`（`logDeriv_coeff`）。读数 `(0, 6)` 迫使
  `a = 0`、`b = 3`（`L_coeff_from_readings`）。

边界：`L(u)` 作为形式幂级数的整体构造（Euler 乘积、逐项求导的解析合法性）不在本文件；
这里交付的是每一阶系数上的可检验恒等式。根的临界线结论归 `F3CriticalLine`。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial

/-! ## 一次素元：特征全为零 -/

/-- 一次首一素元 `T - j` 的特征为零：它在 `j` 处取零，而 `j` 是模的三个根之一。 -/
theorem quadChar_linear (j : ZMod 3) : quadChar (X - C j) = 0 := by
  have h3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h3 j with rfl | rfl | rfl
  · simp [quadChar, eval_sub, eval_X, eval_C, eta3_zero]
  · simp [quadChar, eval_sub, eval_X, eval_C, eta3_zero]
  · simp [quadChar, eval_sub, eval_X, eval_C, eta3_zero]

/-- 第一读数：`Σ_{deg P = 1} χ(P) = 0`。 -/
theorem firstReading : ∑ j : ZMod 3, quadChar (X - C j) = 0 := by
  refine Finset.sum_eq_zero (fun j _ => ?_)
  exact quadChar_linear j

/-! ## 二次素元：三个无根首一二次式，特征各为 `+1` -/

/-- 首一二次多项式 `T² + a₁ T + a₀`。 -/
noncomputable def monicQuad (a₀ a₁ : ZMod 3) : (ZMod 3)[X] :=
  X ^ 2 + C a₁ * X + C a₀

theorem eval_monicQuad (a₀ a₁ j : ZMod 3) :
    (monicQuad a₀ a₁).eval j = j ^ 2 + a₁ * j + a₀ := by
  unfold monicQuad
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]

theorem natDegree_monicQuad (a₀ a₁ : ZMod 3) : (monicQuad a₀ a₁).natDegree = 2 := by
  unfold monicQuad
  have h1 : (C a₁ * X : (ZMod 3)[X]).natDegree ≤ 1 := by
    simpa using (Polynomial.natDegree_C_mul_X_pow_le a₁ 1)
  have h2 : (X ^ 2 + C a₁ * X : (ZMod 3)[X]).natDegree = 2 := by
    have hlt : (C a₁ * X).natDegree < (X ^ 2 : (ZMod 3)[X]).natDegree := by
      rw [natDegree_X_pow]
      omega
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have h3 : (C a₀ : (ZMod 3)[X]).natDegree < (X ^ 2 + C a₁ * X).natDegree := by
    rw [h2]
    exact (natDegree_C a₀).trans_lt (by omega : (0 : ℕ) < 2)
  rw [natDegree_add_eq_left_of_natDegree_lt h3, h2]

/-- 域上二次首一多项式不可约当且仅当在 `𝔽₃` 中无根。 -/
theorem irreducible_monicQuad (a₀ a₁ : ZMod 3) :
    Irreducible (monicQuad a₀ a₁) ↔
      ∀ j : ZMod 3, (monicQuad a₀ a₁).eval j ≠ 0 := by
  constructor
  · intro h j hj
    have hdvd : (X - C j) ∣ monicQuad a₀ a₁ := by
      rw [← modByMonic_eq_zero_iff_dvd (monic_X_sub_C j)]
      rw [modByMonic_X_sub_C_eq_C_eval, hj]
      simp
    obtain ⟨q, hq⟩ := hdvd
    have hne : monicQuad a₀ a₁ ≠ 0 := by
      intro hc
      have h1 := congrArg Polynomial.natDegree hc
      rw [natDegree_monicQuad, natDegree_zero] at h1
      omega
    have hXne : (X - C j) ≠ 0 := by
      intro hc
      have h1 := congrArg Polynomial.natDegree hc
      rw [natDegree_X_sub_C, natDegree_zero] at h1
      omega
    have hq1 : q.natDegree = 1 := by
      have h2 := congrArg Polynomial.natDegree hq
      rw [natDegree_monicQuad] at h2
      rw [natDegree_mul hXne (by
        intro hq0
        rw [hq0, mul_zero] at hq
        exact hne hq)] at h2
      rw [natDegree_X_sub_C] at h2
      omega
    have hq0 : q ≠ 0 := by
      intro hc
      rw [hc] at hq1
      simp at hq1
    rcases h.2 hq with hu | hu
    · rw [isUnit_iff_degree_eq_zero] at hu
      rw [degree_X_sub_C] at hu
      exact absurd hu (by decide)
    · rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hq0, hq1] at hu
      exact absurd hu (by decide)
  · intro h
    refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
    · rw [Finset.mem_Icc, natDegree_monicQuad]
      omega
    · intro x hx
      exact h x (by simpa [IsRoot] using hx)

/-- 二次素元上的带权读数 `Σ χ(P)`（无根判据）。 -/
noncomputable def quadReading : ℂ :=
  ∑ t : ZMod 3 × ZMod 3,
    if h : ∀ j : ZMod 3, (monicQuad t.1 t.2).eval j ≠ 0
    then quadChar (monicQuad t.1 t.2) else 0

/-- `monicQuad` 的特征闭式。 -/
theorem quadChar_monicQuad (a₀ a₁ : ZMod 3) :
    quadChar (monicQuad a₀ a₁) =
      eta3 a₀ * eta3 (1 + a₁ + a₀) * eta3 (1 + 2 * a₁ + a₀) := by
  unfold quadChar
  rw [eval_monicQuad, eval_monicQuad, eval_monicQuad]
  have h0 : (0 : ZMod 3) ^ 2 + a₁ * 0 + a₀ = a₀ := by simp
  have h1 : (1 : ZMod 3) ^ 2 + a₁ * 1 + a₀ = 1 + a₁ + a₀ := by simp
  have h2 : (2 : ZMod 3) ^ 2 + a₁ * 2 + a₀ = 1 + 2 * a₁ + a₀ := by
    have h : ((2 : ZMod 3) ^ 2) = 1 := by decide
    rw [h]
    ring
  rw [h0, h1, h2]

/-- 无根判据的显式形式。 -/
theorem monicQuad_noRoot_iff (a₀ a₁ : ZMod 3) :
    (∀ j : ZMod 3, (monicQuad a₀ a₁).eval j ≠ 0) ↔
      a₀ ≠ 0 ∧ 1 + a₁ + a₀ ≠ 0 ∧ 1 + a₁ * 2 + a₀ ≠ 0 := by
  have h3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [eval_monicQuad] using h 0
    · simpa [eval_monicQuad] using h 1
    · simpa [eval_monicQuad, show ((2 : ZMod 3) ^ 2) = 1 by decide] using h 2
  · intro h j
    rcases h3 j with rfl | rfl | rfl
    · simpa [eval_monicQuad] using h.1
    · simpa [eval_monicQuad] using h.2.1
    · simpa [eval_monicQuad, show ((2 : ZMod 3) ^ 2) = 1 by decide] using h.2.2

/-- 九个首一二次式中，无根者恰为 `(1,0)`、`(2,1)`、`(2,2)`，特征各为 `1`。 -/
theorem quadReading_eq_three : quadReading = 3 := by
  classical
  unfold quadReading
  have hcase : ∀ t : ZMod 3 × ZMod 3,
      (if h : ∀ j : ZMod 3, (monicQuad t.1 t.2).eval j ≠ 0
        then quadChar (monicQuad t.1 t.2) else 0)
      = if t ∈ ({(1, 0), (2, 1), (2, 2)} : Finset (ZMod 3 × ZMod 3)) then 1 else 0 := by
    intro t
    rcases t with ⟨a₀, a₁⟩
    have h3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases h3 a₀ with rfl | rfl | rfl
    · -- 常数项为零：`0` 是根
      rcases h3 a₁ with rfl | rfl | rfl <;>
        rw [dif_neg (by
          intro hh
          have := hh 0
          simpa (config := {decide := true}) [eval_monicQuad] using this)] <;>
        simp (config := {decide := true}) [Finset.mem_insert, Finset.mem_singleton]
    · -- 常数项为一：仅 `a₁ = 0` 无根
      rcases h3 a₁ with rfl | rfl | rfl
      · rw [dif_pos (by
          intro j
          rcases h3 j with rfl | rfl | rfl
          · simpa (config := {decide := true}) [eval_monicQuad]
          · simpa (config := {decide := true}) [eval_monicQuad]
          · simpa (config := {decide := true}) [eval_monicQuad])]
        rw [quadChar_monicQuad]
        simp (config := {decide := true}) [Finset.mem_insert, Finset.mem_singleton,
          eta3_zero, eta3_one, eta3_two]
        norm_num
      · rw [dif_neg (by
          intro hh
          have := hh 1
          simpa (config := {decide := true}) [eval_monicQuad] using this)]
        simp (config := {decide := true}) [Finset.mem_insert, Finset.mem_singleton]
      · rw [dif_neg (by
          intro hh
          have := hh 2
          simpa (config := {decide := true}) [eval_monicQuad] using this)]
        simp (config := {decide := true}) [Finset.mem_insert, Finset.mem_singleton]
    · -- 常数项为二：`a₁ = 0` 有根，`a₁ = 1, 2` 无根
      rcases h3 a₁ with rfl | rfl | rfl
      · rw [dif_neg (by
          intro hh
          have := hh 1
          simpa (config := {decide := true}) [eval_monicQuad] using this)]
        simp (config := {decide := true}) [Finset.mem_insert, Finset.mem_singleton]
      · rw [dif_pos (by
          intro j
          rcases h3 j with rfl | rfl | rfl
          · simpa (config := {decide := true}) [eval_monicQuad]
          · simpa (config := {decide := true}) [eval_monicQuad]
          · simpa (config := {decide := true}) [eval_monicQuad])]
        rw [quadChar_monicQuad]
        simp (config := {decide := true}) [Finset.mem_insert, Finset.mem_singleton, eta3]
      · rw [dif_pos (by
          intro j
          rcases h3 j with rfl | rfl | rfl
          · simpa (config := {decide := true}) [eval_monicQuad]
          · simpa (config := {decide := true}) [eval_monicQuad]
          · simpa (config := {decide := true}) [eval_monicQuad])]
        rw [quadChar_monicQuad]
        simp (config := {decide := true}) [Finset.mem_insert, Finset.mem_singleton, eta3]
  calc ∑ t : ZMod 3 × ZMod 3,
      (if h : ∀ j : ZMod 3, (monicQuad t.1 t.2).eval j ≠ 0
        then quadChar (monicQuad t.1 t.2) else 0)
      = ∑ t : ZMod 3 × ZMod 3,
          (if t ∈ ({(1, 0), (2, 1), (2, 2)} : Finset (ZMod 3 × ZMod 3))
            then (1 : ℂ) else 0) :=
        Finset.sum_congr rfl (fun x _ => hcase x)
    _ = 3 := by
      rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      norm_cast

/-- 第二读数：`2·Σ_{二次素元}χ + Σ_{一次素元}χ² = 6`。

一次素元的平方项来自 `k = 2` 的局部项，权重是 `deg(P) = 1`，不再乘 2。
本例中该项为零，所以错误的 `2·Σχ²` 写法也碰巧同值；`F5Quadratic` 用 `𝔽₅` 否决它。 -/
theorem secondReading_eq_six :
    2 * quadReading + ∑ j : ZMod 3, quadChar (X - C j) ^ 2 = 6 := by
  have h : ∑ j : ZMod 3, quadChar (X - C j) ^ 2 = 0 := by
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [quadChar_linear, zero_pow]
    norm_num
  rw [quadReading_eq_three, h]
  norm_num

/-! ## 读数确定 `L` -/

/-- 候选 `L = 1 + aX + bX²`。 -/
noncomputable def Lpoly (a b : ℂ) : ℂ[X] :=
  1 + C a * X + C b * X ^ 2

/-- 读数多项式 `R = r₁X + r₂X²`。 -/
noncomputable def Rpoly (r₁ r₂ : ℂ) : ℂ[X] :=
  C r₁ * X + C r₂ * X ^ 2

/-- 一次项：`(L·R).coeff 1 = r₁`。 -/
theorem coeff_one_mul (a b r₁ r₂ : ℂ) : (Lpoly a b * Rpoly r₁ r₂).coeff 1 = r₁ := by
  unfold Lpoly Rpoly
  rw [mul_coeff_one]
  simp [coeff_add, coeff_one, coeff_C_mul_X_pow, coeff_C_mul_X]

/-- 二次项：`(L·R).coeff 2 = r₂ + a·r₁`。 -/
theorem coeff_two_mul (a b r₁ r₂ : ℂ) :
    (Lpoly a b * Rpoly r₁ r₂).coeff 2 = r₂ + a * r₁ := by
  unfold Lpoly Rpoly
  rw [coeff_mul]
  have h2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [h2]
  simp (config := {decide := true}) [coeff_add, coeff_one, coeff_C_mul_X_pow,
    coeff_C_mul_X, coeff_X_pow, coeff_X]

/-- `X·L'` 的导数闭式。 -/
theorem deriv_Lpoly (a b : ℂ) : derivative (Lpoly a b) = C a + C (2 * b) * X := by
  unfold Lpoly
  rw [derivative_add, derivative_add, derivative_one, zero_add,
    derivative_C_mul_X, derivative_C_mul_X_pow]
  simp [mul_comm]

/-- `X·L'` 的一次项：`a`。 -/
theorem coeff_X_deriv_one (a b : ℂ) : (X * derivative (Lpoly a b)).coeff 1 = a := by
  rw [deriv_Lpoly, mul_add, mul_comm X (C a), mul_comm X (C (2 * b) * X),
    mul_assoc, ← pow_two]
  rw [coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow]
  simp

/-- `X·L'` 的二次项：`2b`。 -/
theorem coeff_X_deriv_two (a b : ℂ) : (X * derivative (Lpoly a b)).coeff 2 = 2 * b := by
  rw [deriv_Lpoly, mul_add, mul_comm X (C a), mul_comm X (C (2 * b) * X),
    mul_assoc, ← pow_two]
  rw [coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow]
  simp

/-- 读数 `(0, 6)` 与 `L = 1 + aX + bX²` 相容迫使 `a = 0`、`b = 3`。 -/
theorem L_coeff_from_readings (a b : ℂ)
    (h1 : (Lpoly a b * Rpoly 0 6).coeff 1 = (X * derivative (Lpoly a b)).coeff 1)
    (h2 : (Lpoly a b * Rpoly 0 6).coeff 2 = (X * derivative (Lpoly a b)).coeff 2) :
    a = 0 ∧ b = 3 := by
  rw [coeff_one_mul, coeff_X_deriv_one] at h1
  rw [coeff_two_mul, coeff_X_deriv_two] at h2
  refine ⟨h1.symm, ?_⟩
  subst h1
  simp at h2
  have hb : b = 3 := by
    apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
    rw [h2.symm]
    norm_num
  exact hb

end FormalDerivativeRiemann
