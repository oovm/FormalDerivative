import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `F₇` 上 `y³ = x⁴ − 1` 的点数实算锚点（逻辑块 F2-a）

蓝图 F2 的第一道核对：`F₇` 上对角曲线 `C : y³ = x⁴ − 1`（射影模型
`Y³Z = X⁴ − Z⁴`，亏格 3）共有 12 个点。本文件把仿射部分用穷举验证。
手算表：

| `x` | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| `x⁴` | 0 | 1 | 2 | 4 | 4 | 2 | 1 |
| `x⁴−1` | 6 | 0 | 1 | 3 | 3 | 1 | 0 |
| 是否立方 | 是 | 0 | 是 | 否 | 否 | 是 | 0 |
| `y` 的解数 | 3 | 1 | 3 | 0 | 0 | 3 | 1 |

合计 11 个仿射点；加唯一无穷远点 `(0:1:0)` 得 12。

本文件只做 `F₇` 的实算核对，不涉及一般层或 Weil 界（那属 F2-b/F2-c）。
-/

namespace FormalDerivativeRiemann
namespace DiagonalF7

/-- `F₇` 的立方剩余集：`{y³ : y ∈ F₇} = {0, 1, 6}`。 -/
theorem cube_set_F7 : (Finset.univ.image (fun y : ZMod 7 => y ^ 3)) = ({0, 1, 6} : Finset (ZMod 7)) := by
  decide

/-- 逐 `x` 的纤维数：`y³ = x⁴ − 1`。 -/
theorem fiber_cube_F7 (x : ZMod 7) :
    (Finset.univ.filter (fun y : ZMod 7 => y ^ 3 = x ^ 4 - 1)).card
      = if x ^ 4 - 1 = 0 then 1 else if ∃ z : ZMod 7, z ^ 3 = x ^ 4 - 1 then 3 else 0 := by
  revert x
  decide

/-- **仿射点数**：`#{(x,y) ∈ F₇² : y³ = x⁴ − 1} = 11`。 -/
theorem card_affine_F7 :
    (Finset.univ.filter (fun p : ZMod 7 × ZMod 7 => p.2 ^ 3 = p.1 ^ 4 - 1)).card = 11 := by
  decide

/-- **射影点数**：`F₇` 上 `Y³Z = X⁴ − Z⁴` 共 12 点（仿射 11 + 无穷远 1）。 -/
theorem card_projective_F7 :
    (Finset.univ.filter (fun p : ZMod 7 × ZMod 7 => p.2 ^ 3 = p.1 ^ 4 - 1)).card + 1 = 12 := by
  rw [card_affine_F7]

end DiagonalF7
end FormalDerivativeRiemann
