import FormalDerivativeRiemann.StepanovBound
import FormalDerivativeRiemann.OddCharEuler

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# Stepanov 路线的一般三次曲线点数界

`StepanovBound.stepanov_character_sum_bound` 对任意非零三次 `f` 给出
`|Σ_x η(f(x))| ≤ 20√q`（当 `√q ≤ ringChar F`）。本文件把它与点数读数
`card_pts_eq`（`#aff = q + Σ_x η(f(x))`）组装成曲线

`C_f : y² = f(x)`

的点数界：

* `cubic_affine_pointCount_bound`：`|N_aff − q| ≤ 20√q`；
* `cubic_projective_pointCount_bound`：`|#C_f(F) − (q+1)| ≤ 20√q`（加唯一无穷远点）。

这给出一般三次曲线的函数域 RH 阶误差 `O(√q)`。常数 `20` 是初等 Stepanov 路线的
产物，不是 Weil 界 `2`；本文件的曲线 `y² = x(x−1)(x−2)` 的尖锐 `2√q` 与临界线由
`FunctionFieldRH.functionField_RH` 独立给出。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 曲线 `y² = f(x)` 的仿射点数：`|N_aff − q| ≤ 20√q`（`f` 非零三次）。 -/
theorem cubic_affine_pointCount_bound {f : F[X]} (hf : f ≠ 0)
    (hfdeg : f.natDegree = 3) (hF : ringChar F ≠ 2)
    (hmring : Nat.sqrt (Fintype.card F) ≤ ringChar F) :
    |((univ.filter (fun p : F × F => p.2 ^ 2 = f.eval p.1)).card : ℝ)
        - (Fintype.card F : ℝ)|
      ≤ 20 * Real.sqrt (Fintype.card F : ℝ) := by
  have hcount := card_pts_eq (K := F) hF (fun x : F => f.eval x)
  have hsum := stepanov_character_sum_bound (F := F) hf hfdeg hF hmring
  have hcast : ((univ.filter (fun p : F × F => p.2 ^ 2 = f.eval p.1)).card : ℝ)
      - (Fintype.card F : ℝ)
      = ((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hcount
    push_cast at h ⊢
    linarith
  rw [hcast]
  exact hsum

/-- 曲线 `y² = f(x)` 的射影点数：`|#C_f(F) − (q+1)| ≤ 20√q`。 -/
theorem cubic_projective_pointCount_bound {f : F[X]} (hf : f ≠ 0)
    (hfdeg : f.natDegree = 3) (hF : ringChar F ≠ 2)
    (hmring : Nat.sqrt (Fintype.card F) ≤ ringChar F) :
    |(((univ.filter (fun p : F × F => p.2 ^ 2 = f.eval p.1)).card + 1 : ℕ) : ℝ)
        - ((Fintype.card F : ℝ) + 1)|
      ≤ 20 * Real.sqrt (Fintype.card F : ℝ) := by
  have h := cubic_affine_pointCount_bound (F := F) hf hfdeg hF hmring
  convert h using 2 <;> push_cast <;> ring

end FormalDerivativeRiemann
