import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import FormalDerivativeSchanuel.Positive.Omega

/-!
# Ω 的部分乘积与 Carlitz 分子（25 号 · 第 2 步·中，q = 2）

Anderson–Thakur 函数在 `t = θ` 处的截断为

`ω_N = ∏_{i=1}^{N} (1 − θ·u^{2^i})`，其中 `u = 1/θ`。

利用 `θ·u = 1`，每个因子可改写为 `1 − θ·u^{2^i} = (θ^{2^i} − θ)·u^{2^i}`，
于是

`ω_N = (∏_{i=1}^{N} (θ^{2^i} − θ)) · u^{Σ_{i=1}^{N} 2^i}`
`    = carlitzProd N · u^{2^{N+1} − 2}`。

这是 Carlitz 周期识别的有限层骨干：`carlitzProd` 随 `N` 增长如 `θ^{2^{N+1}}`，
`u^{2^{N+1}−2}` 衰减如 `θ^{−(2^{N+1}−2)}`，两者之积趋向 `θ²·Ω(θ)`，
而 `π̃ = 1/Ω(θ)`。本文件只交付有限层恒等式与指数和公式；极限另列。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Finset

/-- 部分乘积 `ω_N = ∏_{i=1}^{N} (1 − θ·u^{2^i})`，即 Ω 在 `t = θ` 处的第 `N` 截断。 -/
noncomputable def omegaPart (N : ℕ) : KInf :=
  ∏ j ∈ Finset.range N, (1 - thetaInf * uInf ^ (2 ^ (j + 1)))

/-- 对应的 Carlitz 分子乘积 `∏_{i=1}^{N} (θ^{2^i} − θ)`。 -/
noncomputable def carlitzProd (N : ℕ) : KInf :=
  ∏ j ∈ Finset.range N, (thetaInf ^ (2 ^ (j + 1)) - thetaInf)

/-- `θ·u = 1`：`u = 1/θ`。 -/
@[simp]
theorem thetaInf_mul_uInf : thetaInf * uInf = 1 := by
  rw [thetaInf, inv_mul_cancel₀ uInf_ne_zero]

/-- 单因子改写：`1 − θ·u^m = (θ^m − θ)·u^m`。 -/
theorem one_sub_theta_mul_uInf_pow (m : ℕ) :
    1 - thetaInf * uInf ^ m = (thetaInf ^ m - thetaInf) * uInf ^ m := by
  rw [sub_mul]
  have h : thetaInf ^ m * uInf ^ m = 1 := by
    rw [← mul_pow, thetaInf_mul_uInf, one_pow]
  rw [h]

/-- 指数和：`Σ_{i=1}^{N} 2^i = 2^{N+1} − 2`。 -/
theorem sum_two_pow_range (N : ℕ) :
    (∑ j ∈ Finset.range N, 2 ^ (j + 1)) = 2 ^ (N + 1) - 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, show N + 1 + 1 = N + 1 + 1 by rfl]
      have h1 : 2 ≤ 2 ^ (N + 1) := Nat.one_lt_pow (by omega) (by norm_num)
      rw [pow_succ]
      omega

/-- **有限层周期骨干**：`ω_N = carlitzProd N · u^{2^{N+1}−2}`。 -/
theorem omegaPart_eq_prod (N : ℕ) :
    omegaPart N = carlitzProd N * uInf ^ (∑ j ∈ Finset.range N, 2 ^ (j + 1)) := by
  induction N with
  | zero => simp [omegaPart, carlitzProd]
  | succ N ih =>
      have hS : (∑ j ∈ Finset.range (N + 1), 2 ^ (j + 1))
          = (∑ j ∈ Finset.range N, 2 ^ (j + 1)) + 2 ^ (N + 1) :=
        Finset.sum_range_succ _ _
      rw [omegaPart, Finset.prod_range_succ, ← omegaPart, ih]
      simp only [carlitzProd]
      rw [Finset.prod_range_succ, hS, one_sub_theta_mul_uInf_pow]
      ring

/-- **有限层周期骨干（闭式指数）**：`ω_N = carlitzProd N · u^{2^{N+1}−2}`。 -/
theorem omegaPart_eq (N : ℕ) :
    omegaPart N = carlitzProd N * uInf ^ (2 ^ (N + 1) - 2) := by
  rw [omegaPart_eq_prod, sum_two_pow_range]

end Omega
end Positive
end FormalDerivativeSchanuel
