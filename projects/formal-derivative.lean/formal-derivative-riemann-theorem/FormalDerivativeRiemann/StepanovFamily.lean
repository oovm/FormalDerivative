import FormalDerivativeRiemann.StepanovBaseline

/-!
# Stepanov 参数族的预算记账与基线族的失败证明

对 `F=A+yB`，记 `d_A=deg A`、`d_B=deg B`、`m` 为受控消失重数。
本文件只做预算记账：

* `poleBudgetOf p = max (2 d_A) (3 + 2 d_B)`；
* `dimSpace p = (d_A+1)+(d_B+1)`；
* `conditions p N = m N`；
* 若 `m N ≤ poleBudget`，则 `N ≤ poleBudget / m`。

对基线族 `F=yB`（`d_A=0`、`d_B=Q-3`、`m=1`），证明
`poleBudget = 2Q-3`，因此它只能饱和基准界，不能严格改进。
这不是 `Q+O(√Q)` 的构造；它把“当前参数空间达不到改进”形式化。
-/

namespace FormalDerivativeRiemann

/-- 辅助函数族的参数。 -/
structure FamilyParams where
  dA : ℕ
  dB : ℕ
  m : ℕ

/-- 极点预算 `max(2 d_A, 3 + 2 d_B)`。 -/
def poleBudgetOf (p : FamilyParams) : ℕ :=
  max (2 * p.dA) (3 + 2 * p.dB)

/-- 系数空间维数 `(d_A+1)+(d_B+1)`。 -/
def dimSpace (p : FamilyParams) : ℕ :=
  (p.dA + 1) + (p.dB + 1)

/-- 受控条件数 `m N`。 -/
def conditions (p : FamilyParams) (N : ℕ) : ℕ :=
  p.m * N

/-- 零点多于极点预算时，`N ≤ poleBudget / m`。 -/
theorem family_count_bound (p : FamilyParams) (N : ℕ) (hm : 0 < p.m)
    (h : p.m * N ≤ poleBudgetOf p) :
    N ≤ poleBudgetOf p / p.m := by
  rw [Nat.le_div_iff_mul_le hm]
  simpa [Nat.mul_comm] using h

/-- 基线族参数：`d_A=0`、`d_B=Q-3`、`m=1`。 -/
def baselineParams (Q : ℕ) : FamilyParams :=
  ⟨0, Q - 3, 1⟩

/-- 基线族的极点预算为 `2Q-3`。 -/
theorem baseline_poleBudget {Q : ℕ} (hQ : 3 ≤ Q) :
    poleBudgetOf (baselineParams Q) = 2 * Q - 3 := by
  simp [poleBudgetOf, baselineParams]
  omega

/-- 基线族只能饱和 `2Q-3`，不能严格改进。 -/
theorem baseline_no_strict_improvement {Q : ℕ} (hQ : 3 ≤ Q) :
    ¬ (poleBudgetOf (baselineParams Q) / (baselineParams Q).m < 2 * Q - 3) := by
  rw [baseline_poleBudget hQ]
  simp [baselineParams]

/-- 基线族的系数空间维数。 -/
theorem baseline_dimSpace {Q : ℕ} (hQ : 3 ≤ Q) :
    dimSpace (baselineParams Q) = Q - 1 := by
  simp [dimSpace, baselineParams]
  omega

/-- 基线族的条件数（`m=1`）。 -/
theorem baseline_conditions (Q N : ℕ) :
    conditions (baselineParams Q) N = N := by
  simp [conditions, baselineParams]

end FormalDerivativeRiemann
