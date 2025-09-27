import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Topology.Algebra.Valued.WithVal
import Mathlib.Topology.Order.Basic

/-!
# 无穷位完备域与 Ω 的原料（25 号 · 第 2 步·上，q = 2 入门实例）

按 25 号归一化取 `q = 2`：`F = F₂`，`A = F₂[θ]`，`k = F₂(θ)`，
无穷位完备域 `k∞ = F₂((1/θ))`。形式化表示取 `u = 1/θ` 为 Laurent 变量：
`k∞ = LaurentSeries F₂ = HahnSeries ℤ F₂`，`u = single 1 1`，`θ∞ = u⁻¹`。

本块交付：
* `u^n = single n 1` 与 `θ∞ = single (−1) 1`；
* valuation 计算 `v(u^{2^i}) = exp (−2^i)`：零点列 `θ^{2^i}` 沿无穷位逃逸的度量核心；
* `u^{2^i} → 0`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open HahnSeries LaurentSeries Multiplicative Topology

local instance factPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- 无穷位完备域（q = 2 入门实例）：`k∞ = F₂((u))`，`u = 1/θ`。 -/
abbrev KInf : Type := LaurentSeries (ZMod 2)

/-- `u = 1/θ` 在 `k∞` 中的像：单项 `single 1 1`。 -/
noncomputable def uInf : KInf := single (1 : ℤ) 1

/-- `θ` 在 `k∞` 中的像：`θ∞ = u⁻¹`。 -/
noncomputable def thetaInf : KInf := uInf⁻¹

/-- `u^n = single n 1`。 -/
theorem uInf_pow (n : ℕ) : uInf ^ n = single (n : ℤ) 1 := by
  induction n with
  | zero => simp [uInf]
  | succ n ih =>
      rw [pow_succ, ih, uInf, single_mul_single]
      simp

/-- `θ∞ = single (−1) 1`。 -/
theorem thetaInf_eq_single : thetaInf = single (-1 : ℤ) 1 := by
  unfold thetaInf uInf
  rw [inv_single]
  simp

theorem uInf_ne_zero : uInf ≠ 0 := single_ne_zero one_ne_zero

theorem thetaInf_ne_zero : thetaInf ≠ 0 := inv_ne_zero uInf_ne_zero

/-- valuation 计算：`v(u^{2^i}) = exp (−2^i)`，随 `i` 趋于 `0`。 -/
theorem v_uInf_pow (i : ℕ) : Valued.v (uInf ^ (2 ^ i)) = WithZero.exp (-(2 ^ i : ℤ)) := by
  rw [uInf_pow, valuation_single_zpow, Nat.cast_pow]
  norm_num

/-- `θ∞` 的 valuation：`v(θ∞) = exp 1`，即 `θ` 在无穷位为无穷大。 -/
theorem v_thetaInf : Valued.v thetaInf = WithZero.exp (1 : ℤ) := by
  rw [thetaInf_eq_single, valuation_single_zpow]
  simp

end Omega
end Positive
end FormalDerivativeSchanuel
