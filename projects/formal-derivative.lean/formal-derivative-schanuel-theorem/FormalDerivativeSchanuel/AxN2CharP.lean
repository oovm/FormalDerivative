import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

import FormalDerivativeSchanuel.RatFuncDerivation

/-!
# 正特征边界：`n = 1` 证明最后一步的失效点

特征零证明在最后一步使用：极小多项式次数 `m > 0`，故 `(m : C) ≠ 0`，
于是 `m/X` 没有有理原函数（`RatFuncResidue.no_ratFunc_antiderivative_recip`）。
在特征 `p` 中，`m = p` 时整数 `p` 在常数域中的像是零，障碍消失：
`p/X = 0` 有原函数 `0`。

同时 `X^p` 的导数为零，说明常数域严格大于系数域，`t^p` 方向不能再被
“次数/留数”计数看到。本文件只记录这两个边界事实，不声称正特征有替代定理。
-/

namespace FormalDerivativeSchanuel

namespace AxN2CharP

variable (p : ℕ) [hp : Fact p.Prime]

/-- 正特征下，整数 `p` 在 `RatFunc (ZMod p)` 中的像为零。 -/
theorem natCast_prime_eq_zero :
    ((p : ℕ) : RatFunc (ZMod p)) = 0 := by
  simp [ZMod.natCast_self]

/-- 正特征边界：`p/X` 有原函数（即 `0`），留数障碍在 `p ∣ m` 时失效。 -/
theorem exists_antiderivative_prime_over_X :
    ∃ R : RatFunc (ZMod p),
      RatFuncDeriv.ratFuncDerivation R =
        RatFunc.C ((p : ℕ) : ZMod p) * (RatFunc.X (K := ZMod p))⁻¹ := by
  refine ⟨0, ?_⟩
  rw [map_zero, ZMod.natCast_self, map_zero, zero_mul]

/-- 正特征下 `X^p` 的导数为零：常数域严格大于系数域。 -/
theorem ratFuncDerivation_X_pow_eq_zero :
    RatFuncDeriv.ratFuncDerivation ((RatFunc.X (K := ZMod p)) ^ p) = 0 := by
  have h := Derivation.leibniz_pow (RatFuncDeriv.ratFuncDerivation (K := ZMod p))
    (RatFunc.X (K := ZMod p)) p
  rw [RatFuncDeriv.ratFuncDerivation_X] at h
  rw [h, smul_eq_mul, mul_one, nsmul_eq_mul, natCast_prime_eq_zero p, zero_mul]

end AxN2CharP

end FormalDerivativeSchanuel
