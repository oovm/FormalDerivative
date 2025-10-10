import FormalDerivativeSchanuel.Positive.OmegaLimit

/-!
# Carlitz 周期 π̃ 的归一化定义（25 号 · 第 3 步·对象）

Anderson–Thakur 函数在 `t = θ` 处（q = 2）为

`Ω(θ) = θ^{−2} · ∏_{i≥1} (1 − θ·u^{2^i}) = θ^{−2} · lim_N ω_N`，

（因为 `(−θ)^{−q/(q−1)} = θ^{−2}`，且 `θ·u^{2^i} = u^{2^i−1}`）。本文件：

* 用 `omegaAtTheta` 定义 `omegaValue := u² · Ω(θ) = θ^{−2}·lim ω_N` 的对应物；
* 定义 **Carlitz 周期** `π̃ := 1 / Ω(θ)`（blueprint 第 3 步的归一化，换生成元允许非零 `F_q` 标量）；
* 证明两者非零；
* 把 blueprint 首个点值验收目标登记为具名命题
  `CarlitzPeriodTranscendental`（在 `k = F₂(θ)` 上超越），供 ABP 专门化块使用。

按 25 号：ABP 是第一版允许的外部数学输入；本文件只固定对象与目标陈述，不含 `sorry`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter
open scoped Topology WithZeroTopology

/-- `Ω(θ) = θ^{−2} · lim ω_N`（`θ^{−2} = u²`）。 -/
noncomputable def omegaValue : KInf := uInf ^ 2 * omegaAtTheta

/-- 归一化因子非零：`u² ≠ 0`。 -/
theorem uInf_sq_ne_zero : uInf ^ 2 ≠ (0 : KInf) := pow_ne_zero 2 uInf_ne_zero

/-- `Ω(θ) ≠ 0`。 -/
theorem omegaValue_ne_zero : omegaValue ≠ 0 :=
  mul_ne_zero uInf_sq_ne_zero omegaAtTheta_ne_zero

/-- **Carlitz 周期**：`π̃ := 1 / Ω(θ)`（选定归一化）。 -/
noncomputable def carlitzPeriod : KInf := omegaValue⁻¹

/-- `π̃ ≠ 0`，且 `π̃ · Ω(θ) = 1`。 -/
theorem carlitzPeriod_mul_omegaValue : carlitzPeriod * omegaValue = 1 :=
  inv_mul_cancel₀ omegaValue_ne_zero

theorem carlitzPeriod_ne_zero : carlitzPeriod ≠ 0 :=
  inv_ne_zero omegaValue_ne_zero

/-- 换算：`lim ω_N = θ² · Ω(θ)`（与 `Ω(θ) = θ^{−2}·lim ω_N` 互逆）。 -/
theorem omegaAtTheta_eq : omegaAtTheta = thetaInf ^ 2 * omegaValue := by
  unfold omegaValue thetaInf
  rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 uInf_ne_zero), one_mul]

/-- blueprint 首个点值验收目标：**Carlitz 周期在 `k = F₂(θ)` 上超越**。

`k` 取为 `k∞` 内由 `θ` 在 `F₂` 上生成的子代数 `F₂(θ)`。按 25 号，证明将经
ABP 提升判据（外部数学输入）完成，届时本命题转为定理。 -/
def CarlitzPeriodTranscendental : Prop :=
  Transcendental (Algebra.adjoin (ZMod 2) {thetaInf}) carlitzPeriod

end Omega
end Positive
end FormalDerivativeSchanuel
