import FormalDerivativeRiemann.F3Closed
import FormalDerivativeRiemann.F5Quadratic

/-!
# 截断 Euler 恒等式：从素元读数推出二次系数

本文件实现验收意见第 1 项要求的可复用引理。对首一多项式的乘法特征，模 `u³` 的
Euler 乘积只需三类首一二次式：

* 不可约二次式；
* 两个不同一次因子的乘积；
* 一次因子的平方。

记一次读数 `r₁ = Σ_{deg 1} χ`，二次读数
`r₂ = 2·Σ_{deg 2, 不可约} χ + Σ_{deg 1} χ²`，全部首一二次式的特征和 `c₂`。
若三类分解给出 `c₂ = irr + pair + diag`，双计数给出 `r₁² = 2·pair + diag`，
则 `2c₂ − r₁² = r₂`（`euler_second_from_split`）。这就是截断 Euler 恒等式的代数核。

两个实例：

* `𝔽₃`：一次特征全为零，所有可约二次式特征为零，故 `c₂ = irr` 是结构性的；
  由 `r₂ = 6` 推出 `c₂ = 3`。
* `𝔽₅`：三类分解由有限枚举核验（`class5`、`pair5`），由 `r₁ = 2`、`r₂ = 6`
  推出 `c₂ = 5`。枚举值 `quadSum5_eq` 保留为独立核对。

边界：本文件不构造解析 Euler 乘积；`class5` 的有限核验对应“三类分解”这一有限事实，
`c₂` 不作为数值输入进入最终定理。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial
open scoped BigOperators

/-! ## 通用代数核 -/

/-- 三类分解与双计数给出读数-系数关系。 -/
theorem euler_second_from_split {c₂ r₁ r₂ irr pair diag : ℂ}
    (hc₂ : c₂ = irr + pair + diag)
    (hpair : r₁ ^ 2 = 2 * pair + diag)
    (hr₂ : r₂ = 2 * irr + diag) :
    2 * c₂ - r₁ ^ 2 = r₂ := by
  rw [hc₂, hpair, hr₂]
  ring

/-! ## `𝔽₃` 实例 -/

/-- 一次素元的特征。 -/
noncomputable def linChar3 (a : ZMod 3) : ℂ :=
  quadChar (X - C a)

/-- 可约二次式的特征为零：它在 `0,1,2` 中某点取零。 -/
theorem quadChar_reducible3 (q : ZMod 3 × ZMod 3)
    (hq : ¬ ∀ j : ZMod 3, (monicQuad q.1 q.2).eval j ≠ 0) :
    quadChar (monicQuad q.1 q.2) = 0 := by
  push_neg at hq
  rcases hq with ⟨j, hj⟩
  have h3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h3 j with rfl | rfl | rfl
  · simp [quadChar, hj]
  · simp [quadChar, hj]
  · simp [quadChar, hj]

/-- 全部首一二次式的特征和等于不可约部分之和。 -/
theorem c2_3_eq_irr :
    (∑ q : ZMod 3 × ZMod 3, quadChar (monicQuad q.1 q.2)) = quadReading := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun q : ZMod 3 × ZMod 3 => ∀ j : ZMod 3, (monicQuad q.1 q.2).eval j ≠ 0)]
  have hzero : (∑ q ∈ Finset.univ.filter (fun q : ZMod 3 × ZMod 3 =>
      ¬ ∀ j : ZMod 3, (monicQuad q.1 q.2).eval j ≠ 0),
      quadChar (monicQuad q.1 q.2)) = 0 := by
    apply Finset.sum_eq_zero
    intro q hq
    rw [Finset.mem_filter] at hq
    exact quadChar_reducible3 q hq.2
  rw [hzero, add_zero]
  rw [Finset.sum_filter]
  unfold quadReading
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : ∀ j : ZMod 3, (monicQuad q.1 q.2).eval j ≠ 0 <;> simp [h]

/-- 两个不同一次因子的乘积的特征和（按 `val` 序取无序对）。 -/
noncomputable def pairSum3 : ℂ :=
  ∑ p : ZMod 3 × ZMod 3,
    if p.1.val < p.2.val then linChar3 p.1 * linChar3 p.2 else 0

/-- 一次因子平方的特征和。 -/
noncomputable def diagSum3 : ℂ :=
  ∑ t : ZMod 3, (linChar3 t) ^ 2

/-- `𝔽₃` 中一次特征全为零，故不同因子的乘积和为零。 -/
theorem pairSum3_eq : pairSum3 = 0 := by
  unfold pairSum3
  apply Finset.sum_eq_zero
  intro p _
  simp [linChar3, quadChar_linear]

/-- `𝔽₃` 中一次特征全为零，故平方和为零。 -/
theorem diagSum3_eq : diagSum3 = 0 := by
  unfold diagSum3 linChar3
  exact primeReading1sq_eq

/-- `𝔽₃` 的三类分解。 -/
theorem class3 :
    ((∑ q : ZMod 3 × ZMod 3, quadChar (monicQuad q.1 q.2)) : ℂ) =
      quadReading + pairSum3 + diagSum3 := by
  rw [c2_3_eq_irr, pairSum3_eq, diagSum3_eq, add_zero, add_zero]

/-- `𝔽₃` 的双计数：`r₁² = 2·pair + diag`。 -/
theorem pair3 : primeReading1 ^ 2 = 2 * pairSum3 + diagSum3 := by
  rw [primeReading1_eq, pairSum3_eq, diagSum3_eq]
  norm_num

/-- `𝔽₃` 的第二读数写成三类和。 -/
theorem reading2_3 : primeReading2 = 2 * quadReading + diagSum3 := by
  unfold primeReading2 diagSum3 linChar3
  rfl

/-- **`𝔽₃` 的推导**：不输入枚举的 `c₂`，由 `r₂ = 6` 推出 `c₂ = 3`。 -/
theorem c2_3_from_readings :
    ((∑ q : ZMod 3 × ZMod 3, quadChar (monicQuad q.1 q.2)) : ℂ) = 3 := by
  have h := euler_second_from_split
    (c₂ := ((∑ q : ZMod 3 × ZMod 3, quadChar (monicQuad q.1 q.2)) : ℂ))
    (r₁ := primeReading1) (r₂ := primeReading2) (irr := quadReading)
    (pair := pairSum3) (diag := diagSum3) class3 pair3 reading2_3
  rw [primeReading1_eq, primeReading2_eq] at h
  have h2 : (2 : ℂ) *
      ((∑ q : ZMod 3 × ZMod 3, quadChar (monicQuad q.1 q.2)) : ℂ) = 6 := by
    simpa using h
  have h3 : (2 : ℂ) *
      ((∑ q : ZMod 3 × ZMod 3, quadChar (monicQuad q.1 q.2)) : ℂ) = 2 * 3 := by
    rw [h2]
    norm_num
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h3

/-! ## `𝔽₅` 实例 -/

/-- 不同一次因子的乘积的特征和（按 `val` 序取无序对）。 -/
def pairSum5 : ℤ :=
  ∑ p : ZMod 5 × ZMod 5,
    if p.1.val < p.2.val then lin5 p.1 * lin5 p.2 else 0

/-- 一次因子平方的特征和。 -/
def diagSum5 : ℤ :=
  linSqSum5

/-- `𝔽₅` 的三类分解（有限核验：不可约、不同因子乘积、平方）。 -/
theorem class5 : quadSum5 = irrSum5 + pairSum5 + diagSum5 := by
  decide

/-- `𝔽₅` 的双计数：`r₁² = 2·pair + diag`。 -/
theorem pair5 : linSum5 ^ 2 = 2 * pairSum5 + diagSum5 := by
  decide

/-- 复值三类分解。 -/
theorem class5C : (quadSum5 : ℂ) =
    (irrSum5 : ℂ) + (pairSum5 : ℂ) + (diagSum5 : ℂ) := by
  have h := congrArg (fun z : ℤ => (z : ℂ)) class5
  push_cast at h ⊢
  exact h

/-- 复值双计数。 -/
theorem pair5C : ((linSum5 : ℂ)) ^ 2 =
    2 * (pairSum5 : ℂ) + (diagSum5 : ℂ) := by
  have h := congrArg (fun z : ℤ => (z : ℂ)) pair5
  push_cast at h ⊢
  exact h

/-- 复值第二读数写成三类和。 -/
theorem reading2_5 :
    (2 * irrSum5 + linSqSum5 : ℂ) =
      2 * (irrSum5 : ℂ) + (diagSum5 : ℂ) := by
  unfold diagSum5
  push_cast
  ring

/-- **`𝔽₅` 的推导**：不输入枚举的 `c₂`，由 `r₁ = 2`、`r₂ = 6` 推出 `c₂ = 5`。 -/
theorem c2_5_from_readings : (quadSum5 : ℂ) = 5 := by
  have h := euler_second_from_split
    (c₂ := (quadSum5 : ℂ)) (r₁ := (linSum5 : ℂ))
    (r₂ := (2 * irrSum5 + linSqSum5 : ℂ)) (irr := (irrSum5 : ℂ))
    (pair := (pairSum5 : ℂ)) (diag := (diagSum5 : ℂ))
    class5C pair5C reading2_5
  have hr1 : (linSum5 : ℂ) = 2 := by
    have h' := congrArg (fun z : ℤ => (z : ℂ)) linSum5_eq
    simpa using h'
  have hr2 : (2 * irrSum5 + linSqSum5 : ℂ) = 6 := by
    have h' := congrArg (fun z : ℤ => (z : ℂ)) r2_correct
    simpa using h'
  rw [hr1, hr2] at h
  have h2 : (2 : ℂ) * (quadSum5 : ℂ) = 10 := by
    linear_combination h
  have h3 : (2 : ℂ) * (quadSum5 : ℂ) = 2 * 5 := by
    rw [h2]
    norm_num
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h3

end FormalDerivativeRiemann
