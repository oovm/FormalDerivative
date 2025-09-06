import FormalDerivativeRiemann.EvenRHUncond
import FormalDerivativeRiemann.FunctionFieldRHGen

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 超椭圆函数域 RH：全次数无条件（逻辑块 E）

`FunctionFieldRHGen`（奇数次 `d = 2g+1`）与 `EvenRHUncond`（偶数次 `d = 2g+2`）
的合并出口。设 `F` 是奇特征有限域，`D ∈ F[X]` 首一、平方自由、
`deg D ∈ {2g+1, 2g+2}`（`g ≥ 1`）。则 `L_D` 的每个零点（偶数次时除 `u = 1`）满足

* `‖u‖² = q⁻¹`（`normSq_LPoly_root_hyperelliptic`）；
* 写作 `u = q^{-s}` 时 `Re s = 1/2`（`LPoly_critical_line_hyperelliptic`）。

偶数次的平凡零点 `u = 1` 对应 `R_D` 的根 `1`（亏格 `g` 的偶次模型比非平凡
部分多这一个根，`EvenCriticalLine` 已证其重数恰为 1）。
-/

namespace FormalDerivativeRiemann

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p m : ℕ} [Fact p.Prime] [CharP F p]

/-- **超椭圆函数域 RH（零点模长，全次数，无条件）**：
`deg D ∈ {2g+1, 2g+2}`，`g ≥ 1`，奇特征。偶数次时排除平凡零点 `u = 1`。 -/
theorem normSq_LPoly_root_hyperelliptic {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hsf : Squarefree D) (hg : 1 ≤ g)
    (hdeg : d = 2 * g + 1 ∨ d = 2 * g + 2)
    {u : ℂ} (hu : (LPoly D d).eval u = 0) (hu1 : d = 2 * g + 2 → u ≠ 1) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  rcases hdeg with h | h
  · exact normSq_LPoly_root_general hp2 hD hd h hg hsf hu
  · exact normSq_LPoly_root_uncond_even hp2 hD hd h hg hsf hu (hu1 h)

/-- **超椭圆函数域 RH（临界线，全次数，无条件）**。 -/
theorem LPoly_critical_line_hyperelliptic {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hsf : Squarefree D) (hg : 1 ≤ g)
    (hdeg : d = 2 * g + 1 ∨ d = 2 * g + 2)
    {u s : ℂ} (hu : (LPoly D d).eval u = 0) (hu1 : d = 2 * g + 2 → u ≠ 1)
    (hs : u = (Fintype.card F : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  rcases hdeg with h | h
  · exact LPoly_critical_line_general hp2 hD hd h hg hsf hu hs
  · exact LPoly_critical_line_uncond_even hp2 hD hd h hg hsf hu (hu1 h) hs

end FormalDerivativeRiemann
