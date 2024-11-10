import FormalDerivativeSchanuel.AxN2Norm
import FormalDerivativeSchanuel.RatFuncDerivation

/-!
# `k(T)` 上零点阶的整数幂与单位分解

留数消去所需的第一个代数事实：`RatFunc` 上 `ord₀` 是整数赋值。
本文件把 [AxN2Norm.ordZero](./AxN2Norm.lean) 从自然数次幂推广到整数次幂，
并给出任意非零有理函数的单位分解

```
R = X ^ ord₀ R · u,     ord₀ u = 0.
```

`u` 是零点处的单位；下一步用它证明 `u′ / u` 在零点正则，
从而 `R′` 在零点不会出现一阶极点（留数为零的唯一障碍）。
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

noncomputable section

namespace FormalDerivativeSchanuel

namespace AxResidueOrder

open Polynomial
open AxN2Norm

variable {k : Type*} [Field k]

/-- `ord₀` 在逆处取负。 -/
theorem ordZero_inv {f : RatFunc k} (hf : f ≠ 0) :
    ordZero k f⁻¹ = -ordZero k f := by
  have h := ordZero_mul k (inv_ne_zero hf) hf
  rw [inv_mul_cancel₀ hf, ordZero_one] at h
  exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h.symm)

/-- `ord₀ (X ^ n) = n`，整数指数版本。 -/
theorem ordZero_X_zpow (n : ℤ) :
    ordZero k ((RatFunc.X (K := k)) ^ n) = n := by
  induction n using Int.induction_on with
  | zero => simpa using ordZero_one k
  | succ n ih =>
      rw [zpow_add_one₀ RatFunc.X_ne_zero (n : ℤ), ordZero_mul k
        (zpow_ne_zero _ RatFunc.X_ne_zero) RatFunc.X_ne_zero, ih, ordZero_X]
  | pred n ih =>
      rw [zpow_sub_one₀ RatFunc.X_ne_zero (-(n : ℤ)), ordZero_mul k
        (zpow_ne_zero _ RatFunc.X_ne_zero) (inv_ne_zero RatFunc.X_ne_zero),
        ih, ordZero_inv RatFunc.X_ne_zero, ordZero_X]
      ring

/-- **单位分解**：任意非零有理函数写成 `X ^ ord₀ R` 乘一个零点处的单位。 -/
theorem exists_unit_factor {R : RatFunc k} (hR : R ≠ 0) :
    ∃ u : RatFunc k,
      R = (RatFunc.X (K := k)) ^ ordZero k R * u ∧ ordZero k u = 0 := by
  refine ⟨R * ((RatFunc.X (K := k)) ^ ordZero k R)⁻¹, by
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ RatFunc.X_ne_zero), mul_one], ?_⟩
  rw [ordZero_mul k hR (inv_ne_zero (zpow_ne_zero _ RatFunc.X_ne_zero)),
    ordZero_inv (zpow_ne_zero _ RatFunc.X_ne_zero), ordZero_X_zpow]
  ring

/-- 单位的逆也是单位。 -/
theorem ordZero_inv_eq_zero {u : RatFunc k} (hu : u ≠ 0) (h : ordZero k u = 0) :
    ordZero k u⁻¹ = 0 := by
  rw [ordZero_inv hu, h, neg_zero]

end AxResidueOrder

end FormalDerivativeSchanuel
