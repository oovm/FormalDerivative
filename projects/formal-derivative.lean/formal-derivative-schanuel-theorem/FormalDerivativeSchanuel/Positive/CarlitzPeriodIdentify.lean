import FormalDerivativeSchanuel.Positive.CarlitzPeriodLog
import FormalDerivativeSchanuel.Positive.CarlitzComposeAnalytic

/-!
# 周期识别 `e_C(π̃) = 0`（25 号 · 第 3 步·周期识别，q = 2）

由周期–对数恒等式 `π̃ = θ·log_C θ` 与一般 `q` 的函数方程

`e_C(θu) = θ·e_C(u) + e_C(u)^q`

在 `q = 2` 处得

`e_C(π̃) = e_C(θ·log_C θ) = θ·e_C(log_C θ) + e_C(log_C θ)²`。

闭球右逆给出 `e_C(log_C θ) = θ`（`v θ = exp 1`），于是

`e_C(π̃) = θ·θ + θ² = 0`（特征 2 下 `x + x = 0`）。

这里把 `q = 2` 专用层 `Omega.expCarlitzEval` 与一般层 `OmegaGen.expCarlitzEvalG (ZMod 2)`
用桥接引理对齐。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter
open scoped Topology WithZeroTopology

local instance factPrimeTwo'' : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- **指数桥接**：`q = 2` 专用层与一般层在 `F = ZMod 2` 上一致。 -/
theorem expCarlitzEvalG_zmod_two_eq (z : KInf) :
    OmegaGen.expCarlitzEvalG (ZMod 2) z = expCarlitzEval z := by
  unfold OmegaGen.expCarlitzEvalG expCarlitzEval
  apply tsum_congr
  intro n
  rw [card_zmod_two, thetaG_zmod_two_eq, CarlitzGen.carlitzDGen_two_eq]

/-- **函数方程（`q = 2` 一般层）**：`e_C(θu) = θ·e_C(u) + e_C(u)²`。 -/
theorem expCarlitzEvalG_zmod_two_theta_mul (u : KInf) :
    OmegaGen.expCarlitzEvalG (ZMod 2) (OmegaGen.thetaG (ZMod 2) * u)
      = OmegaGen.thetaG (ZMod 2) * OmegaGen.expCarlitzEvalG (ZMod 2) u
        + (OmegaGen.expCarlitzEvalG (ZMod 2) u) ^ 2 := by
  have hcard : Fintype.card (ZMod 2) = 2 ^ 1 := by
    rw [card_zmod_two]
    norm_num
  have h := OmegaGen.expCarlitzEvalG_thetaG_mul (F := ZMod 2) 2 1 hcard u
  simpa [card_zmod_two] using h

/-- **闭球右逆于 `θ`**：`e_C(log_C θ) = θ`。 -/
theorem expCarlitzEvalG_zmod_two_log_theta :
    OmegaGen.expCarlitzEvalG (ZMod 2)
        (OmegaGen.logCarlitzEval (ZMod 2) (OmegaGen.thetaG (ZMod 2)))
      = OmegaGen.thetaG (ZMod 2) := by
  have hcard : Fintype.card (ZMod 2) = 2 ^ 1 := by
    rw [card_zmod_two]
    norm_num
  have hθ : Valued.v (OmegaGen.thetaG (ZMod 2)) ≤ WithZero.exp 1 := by
    rw [OmegaGen.v_thetaG]
  exact OmegaGen.expCarlitzEvalG_logCarlitzEval (F := ZMod 2) (p := 2) (f := 1)
    (by norm_num) hcard hθ

/-- **周期识别**：`carlitzPeriod = 1/Ω(θ)` 是 Carlitz 指数的零点。 -/
theorem periodIdentification : PeriodIdentification := by
  show expCarlitzEval carlitzPeriod = 0
  rw [carlitzPeriod_eq_thetaInf_mul_logCarlitzEval]
  rw [← expCarlitzEvalG_zmod_two_eq]
  rw [← thetaG_zmod_two_eq]
  rw [expCarlitzEvalG_zmod_two_theta_mul]
  rw [expCarlitzEvalG_zmod_two_log_theta]
  rw [show OmegaGen.thetaG (ZMod 2) * OmegaGen.thetaG (ZMod 2)
      + (OmegaGen.thetaG (ZMod 2)) ^ 2 = 0 from by
    rw [pow_two, CharTwo.add_self_eq_zero]]

/-! ## 无条件推论 -/

/-- **无条件部分周期求值趋零**：`e_C(π_N) → 0`。

此前登记的 `PartialPeriodKernelLimit` 现由 `periodIdentification` 无条件推出。 -/
theorem partialPeriodKernelLimit : PartialPeriodKernelLimit :=
  partialPeriodKernelLimit_of_periodIdentification periodIdentification

/-- **无条件周期格入核**：整个 `A`-格 `π̃·F₂[θ]` 落在 `e_C` 的核中。 -/
theorem carlitzLattice_mem_ker_unconditional :
    ∀ x ∈ carlitzLattice, expCarlitzEval x = 0 :=
  carlitzLattice_mem_ker periodIdentification

end Omega
end Positive
end FormalDerivativeSchanuel
